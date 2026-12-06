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

import Mathlib.Probability.Kernel.Composition.MapComap
public import Papers.arxiv_2108_01771.ExpectedUtilityDP

import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Augmented Policies, Invariant Cost-to-Go State Space, and Trajectory Measures

This module formalizes the augmented state-space framework for Conditional Value-at-Risk (CVaR)
optimal control (Section II-B, Section III-B2 Steps 1–2, and Supplementary Material Proof of
Theorem 1 Part 2) from Smith and Chapman (2021), arXiv:2108.01771:

1. **Augmented Trajectory Space and Cost-to-Go** (`main.tex` line 348, `supp_material.tex` lines
   105, 108, 113–116):
   defines `AugTrajectory S A N := (Fin N → S × ℝ × A) × S × ℝ`, projection `augToTrajectory`,
   the forward-invariant target box `cvarStateSet M dBar` ($\mathcal{Z} = [-\bar{a}, \bar{a}]$),
   and forward invariance along trajectories initialized in $[0, \bar{a}]$.
2. **History-Dependent Augmented Policies $\Pi$ and Markov Embedding** (`main.tex` lines 213, 349;
   `supp_material.tex` line 106):
   defines `AugPolicy S A := ℕ → Kernel (S × ℝ) A`, `IsMeasurableAugPolicy`, the deterministic
   Markov embedding `toAugPolicy : Π' → Π`, and threshold-shift equivariance `shiftAugPolicy`.
3. **Augmented Trajectory Probability Measures $P_{x, s}^\pi$** (`supp_material.tex`
   Eq. (42), lines 108–118):
   constructs `augTrajFromEndKernel` and `augTrajMeasure` ($P_{x, s}^\pi$), proves recursive
   Lebesgue and Bochner expectation laws, proves `map_augToTrajectory_augTrajMeasure_toAugPolicy`
   and `map_augToTrajectory_augTrajMeasure_shiftAugPolicy`.

## Main declarations

* `Papers.arxiv_2108_01771.AugTrajectory`, `augTrajSuccEquiv`, `augToTrajectory`: augmented
  trajectory sample space and projection onto `Trajectory S A k`.
* `Papers.arxiv_2108_01771.ControlSystemModel.cvarStateSet`: compact invariant threshold box
  $\mathcal{Z} = [-\bar{a}, \bar{a}]$.
* `Papers.arxiv_2108_01771.AugPolicy`, `IsMeasurableAugPolicy`, `toAugPolicy`,
  `shiftAugPolicy`: history-dependent kernel policies $\Pi$, Markov policy embedding, and shifts.
* `Papers.arxiv_2108_01771.augTrajFromEndKernel`, `augTrajMeasure`: augmented trajectory
  Markov kernel and probability measure $P_{x, s}^\pi$ (Eq. (42)).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2108_01771

/-! ## Section III-B2: Augmented Trajectory Space, Projections, and Invariant Box -/

section AugmentedTrajectory

/-- Augmented trajectory sample space `(S × ℝ × A)^N × S × ℝ` containing
`(S × \mathcal{Z} × A)^N × S × \mathcal{Z}` (`supp_material.tex` line 108). -/
abbrev AugTrajectory (S A : Type*) (N : ℕ) : Type _ :=
  (Fin N → S × ℝ × A) × S × ℝ

/-- Canonical measurable equivalence splitting off the initial `(x₀, s₀, u₀)` triple of an
`(k + 1)`-step augmented trajectory. -/
@[expose]
def augTrajSuccEquiv (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] (k : ℕ) :
    AugTrajectory S A (k + 1) ≃ᵐ (S × ℝ × A) × AugTrajectory S A k where
  toFun ω := (ω.1 0, (Fin.tail ω.1, ω.2))
  invFun p := (Fin.cons p.1 p.2.1, p.2.2)
  left_inv ω := Prod.ext (Fin.cons_self_tail ω.1) rfl
  right_inv p := by
    rcases p with ⟨xsu, tail, xrN⟩
    simp only [Fin.cons_zero, Fin.tail_cons]
  measurable_toFun := by
    refine ((measurable_pi_apply (0 : Fin (k + 1))).comp measurable_fst).prodMk ?_
    exact (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i.succ).comp measurable_fst).prodMk measurable_snd
  measurable_invFun := by
    refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk (measurable_snd.comp measurable_snd)
    refine Fin.cases measurable_fst (fun j ↦ ?_) i
    exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)

@[simp, grind =]
theorem augTrajSuccEquiv_apply {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (k : ℕ) (ω : AugTrajectory S A (k + 1)) :
    augTrajSuccEquiv S A k ω = (ω.1 0, (Fin.tail ω.1, ω.2)) := by rfl

@[simp, grind =]
theorem augTrajSuccEquiv_symm_apply {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (k : ℕ) (p : (S × ℝ × A) × AugTrajectory S A k) :
    (augTrajSuccEquiv S A k).symm p = (Fin.cons p.1 p.2.1, p.2.2) := by rfl

/-- Canonical projection forgetting the auxiliary cost-to-go coordinates $S_t$ to obtain a
state-control trajectory in `Trajectory S A k`. -/
@[expose]
def augToTrajectory {S A : Type*} (k : ℕ) (ω : AugTrajectory S A k) : Trajectory S A k :=
  (fun t ↦ ((ω.1 t).1, (ω.1 t).2.2), ω.2.1)

@[grind =]
theorem augToTrajectory_def {S A : Type*} (k : ℕ) (ω : AugTrajectory S A k) :
    augToTrajectory k ω = (fun t ↦ ((ω.1 t).1, (ω.1 t).2.2), ω.2.1) := by rfl

/-- Borel measurability of `augToTrajectory k`. -/
theorem measurable_augToTrajectory {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] (k : ℕ) :
    Measurable (augToTrajectory (S := S) (A := A) k) := by
  refine (measurable_pi_iff.mpr fun t ↦ ?_).prodMk (measurable_fst.comp measurable_snd)
  have h1 : Measurable (fun ω : AugTrajectory S A k ↦ ω.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  exact h1.fst.prodMk h1.snd.snd

/-- Compatibility of `augToTrajectory` with `augTrajSuccEquiv.symm` and `trajSuccEquiv.symm`. -/
theorem augToTrajectory_symm {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (k : ℕ) (x : S) (s : ℝ) (u : A) (ω' : AugTrajectory S A k) :
    augToTrajectory (k + 1) ((augTrajSuccEquiv S A k).symm ((x, s, u), ω')) =
      (trajSuccEquiv S A k).symm ((x, u), augToTrajectory k ω') := by
  refine Prod.ext (funext fun t ↦ Fin.cases ?_ (fun j ↦ ?_) t) rfl
  · simp [augToTrajectory_def, augTrajSuccEquiv_symm_apply, trajSuccEquiv_symm_apply]
  · simp [augToTrajectory_def, augTrajSuccEquiv_symm_apply, trajSuccEquiv_symm_apply]

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Translated tail cost-to-go $Y_t := c_N'(x_N) + \sum_{i=t}^{N-1} c'(x_i, u_i)$ over the final
`k = N - t` steps of an augmented trajectory (`supp_material.tex` lines 113–116). -/
@[expose]
def ControlSystemModel.augTailCostToGo (M : ControlSystemModel S A D) (k : ℕ)
    (ω : AugTrajectory S A k) : ℝ :=
  M.tailTranslatedCost k (augToTrajectory k ω)

theorem ControlSystemModel.augTailCostToGo_def (M : ControlSystemModel S A D) (k : ℕ)
    (ω : AugTrajectory S A k) :
    M.augTailCostToGo k ω = M.tailTranslatedCost k (augToTrajectory k ω) := by rfl

/-- Decomposition of `augTailCostToGo (k + 1)` along `(augTrajSuccEquiv S A k).symm`. -/
theorem ControlSystemModel.augTailCostToGo_succ (M : ControlSystemModel S A D)
    (k : ℕ) (x : S) (s : ℝ) (u : A) (ω' : AugTrajectory S A k) :
    M.augTailCostToGo (k + 1) ((augTrajSuccEquiv S A k).symm ((x, s, u), ω')) =
      M.translatedStageCost x u + M.augTailCostToGo k ω' := by
  rw [augTailCostToGo_def, augToTrajectory_symm, M.tailTranslatedCost_succ]
  rfl

/-- Translated cumulative cost $Z'$ evaluated on an augmented trajectory
(`main.tex` Eq. (4), line 208; `supp_material.tex` line 102). -/
@[expose]
def ControlSystemModel.augTranslatedCumulativeCost (M : ControlSystemModel S A D)
    (ω : AugTrajectory S A M.horizon) : ℝ :=
  M.translatedCumulativeCost (augToTrajectory M.horizon ω)

theorem ControlSystemModel.augTranslatedCumulativeCost_def (M : ControlSystemModel S A D)
    (ω : AugTrajectory S A M.horizon) :
    M.augTranslatedCumulativeCost ω =
      M.translatedCumulativeCost (augToTrajectory M.horizon ω) := by rfl

/-- Cumulative cost $Z$ evaluated on an augmented trajectory (`main.tex` Eq. (3), line 204). -/
@[expose]
def ControlSystemModel.augCumulativeCost (M : ControlSystemModel S A D)
    (ω : AugTrajectory S A M.horizon) : ℝ :=
  M.cumulativeCost (augToTrajectory M.horizon ω)

theorem ControlSystemModel.augCumulativeCost_def (M : ControlSystemModel S A D)
    (ω : AugTrajectory S A M.horizon) :
    M.augCumulativeCost ω = M.cumulativeCost (augToTrajectory M.horizon ω) := by rfl

/-- Identity $Z = \underline{b} + Z'$ on augmented trajectories. -/
theorem ControlSystemModel.augCumulativeCost_eq (M : ControlSystemModel S A D)
    (ω : AugTrajectory S A M.horizon) :
    M.augCumulativeCost ω = M.cumCostLowerBound + M.augTranslatedCumulativeCost ω :=
  M.cumulativeCost_eq (augToTrajectory M.horizon ω)

/-- Non-negativity of $Z'$ on augmented trajectories. -/
theorem ControlSystemModel.augTranslatedCumulativeCost_nonneg (M : ControlSystemModel S A D)
    (ω : AugTrajectory S A M.horizon) :
    0 ≤ M.augTranslatedCumulativeCost ω :=
  M.translatedCumulativeCost_nonneg (augToTrajectory M.horizon ω)

/-- Borel measurability of `M.augTailCostToGo k`. -/
theorem ControlSystemModel.measurable_augTailCostToGo (M : ControlSystemModel S A D) (k : ℕ) :
    Measurable (M.augTailCostToGo k) :=
  (M.measurable_tailTranslatedCost k).comp (measurable_augToTrajectory k)

/-- Borel measurability of `M.augTranslatedCumulativeCost`. -/
theorem ControlSystemModel.measurable_augTranslatedCumulativeCost (M : ControlSystemModel S A D) :
    Measurable M.augTranslatedCumulativeCost :=
  M.measurable_augTailCostToGo M.horizon

/-- Borel measurability of `M.augCumulativeCost`. -/
theorem ControlSystemModel.measurable_augCumulativeCost (M : ControlSystemModel S A D) :
    Measurable M.augCumulativeCost :=
  M.measurable_cumulativeCost.comp (measurable_augToTrajectory M.horizon)

/-- Under `M.HasUpperCostBound dBar`, every augmented trajectory satisfies
$0 \le Z'(\omega) \le \bar{a}$. -/
theorem ControlSystemModel.augTranslatedCumulativeCost_bounds (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (ω : AugTrajectory S A M.horizon) :
    0 ≤ M.augTranslatedCumulativeCost ω ∧ M.augTranslatedCumulativeCost ω ≤ M.cumCostSpan dBar :=
  ⟨M.augTranslatedCumulativeCost_nonneg ω,
    M.translatedCumulativeCost_le_cumCostSpan hM (augToTrajectory M.horizon ω)⟩

/-- Under `M.HasUpperCostBound dBar`, every augmented trajectory satisfies
$\underline{b} \le Z(\omega) \le (N + 1)\bar{d}$. -/
theorem ControlSystemModel.augCumulativeCost_bounds (M : ControlSystemModel S A D)
    {dBar : ℝ} (hM : M.HasUpperCostBound dBar) (ω : AugTrajectory S A M.horizon) :
    M.cumCostLowerBound ≤ M.augCumulativeCost ω ∧
      M.augCumulativeCost ω ≤ ((M.horizon : ℝ) + 1) * dBar :=
  ⟨M.cumCostLowerBound_le_cumulativeCost _, M.cumulativeCost_le hM _⟩

/-- Compact target interval $\mathcal{Z} := [-\bar{a}, \bar{a}] \subseteq \mathbb{R}$ for the
auxiliary cost-to-go state $S_t$ (`main.tex` line 348, `supp_material.tex` line 105). -/
@[expose]
def ControlSystemModel.cvarStateSet (M : ControlSystemModel S A D) (dBar : ℝ) : Set ℝ :=
  Set.Icc (-M.cumCostSpan dBar) (M.cumCostSpan dBar)

theorem ControlSystemModel.cvarStateSet_def (M : ControlSystemModel S A D) (dBar : ℝ) :
    M.cvarStateSet dBar = Set.Icc (-M.cumCostSpan dBar) (M.cumCostSpan dBar) := by rfl

/-- Compactness of $\mathcal{Z} = [-\bar{a}, \bar{a}]$. -/
theorem ControlSystemModel.isCompact_cvarStateSet (M : ControlSystemModel S A D) (dBar : ℝ) :
    IsCompact (M.cvarStateSet dBar) := by
  rw [M.cvarStateSet_def]
  exact isCompact_Icc

/-- Forward invariance of $\mathcal{Z} = [-\bar{a}, \bar{a}]$ (`main.tex` lines 348, 395):
starting from $s_0 \in [0, \bar{a}]$ and subtracting any sequence of $t \le N$ translated stage
costs $c'(x_i, u_i)$ yields $s_t = s_0 - \sum_{i < t} c'(x_i, u_i) \in [-\bar{a}, \bar{a}]$. -/
theorem ControlSystemModel.cvarState_mem_cvarStateSet_of_init_Icc (M : ControlSystemModel S A D)
    [Nonempty S] {dBar : ℝ} (hM : M.HasUpperCostBound dBar) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Icc 0 (M.cumCostSpan dBar)) {t : ℕ} (ht : t ≤ M.horizon)
    (xu : Fin t → S × A) :
    s₀ - ∑ i : Fin t, M.translatedStageCost (xu i).1 (xu i).2 ∈ M.cvarStateSet dBar := by
  have h_nn : 0 ≤ ∑ i : Fin t, M.translatedStageCost (xu i).1 (xu i).2 :=
    Finset.sum_nonneg fun i _ ↦ M.translatedStageCost_nonneg _ _
  have hd : 0 ≤ dBar - M.costLowerBound :=
    sub_nonneg.mpr (M.costLowerBound_le_of_hasUpperCostBound hM)
  have h_up : ∑ i : Fin t, M.translatedStageCost (xu i).1 (xu i).2 ≤ M.cumCostSpan dBar := by
    calc ∑ i : Fin t, M.translatedStageCost (xu i).1 (xu i).2
        ≤ ∑ _i : Fin t, (dBar - M.costLowerBound) :=
          Finset.sum_le_sum fun i _ ↦ M.translatedStageCost_le hM _ _
      _ = (dBar - M.costLowerBound) * (t : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (dBar - M.costLowerBound) * ((M.horizon : ℝ) + 1) := by
          gcongr
          have htR : (t : ℝ) ≤ (M.horizon : ℝ) := Nat.cast_le.mpr ht
          linarith
  exact ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩

end AugmentedTrajectory

/-! ## Section III-B2: Augmented History-Dependent Policies and Trajectory Measures -/

section AugmentedPolicyAndMeasure

/-- History-dependent stochastic policies $\pi = (\pi_0, \pi_1, \dots)$ acting on the augmented
state $(X_t, S_t) \in S \times \mathbb{R}$ (`main.tex` lines 213, 349; `supp_material.tex`
line 106). -/
abbrev AugPolicy (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] : Type _ :=
  ℕ → Kernel (S × ℝ) A

/-- Class $\Pi$ of Borel-measurable stochastic kernel policies on horizon $N$: each
$\pi_t(\cdot \mid x_t, s_t)$ is a Markov kernel on $A$ given $S \times \mathbb{R}$ for $t < N$. -/
@[expose]
def IsMeasurableAugPolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (N : ℕ) (π : AugPolicy S A) : Prop :=
  ∀ t < N, IsMarkovKernel (π t)

theorem isMeasurableAugPolicy_iff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (N : ℕ) (π : AugPolicy S A) :
    IsMeasurableAugPolicy N π ↔ ∀ t < N, IsMarkovKernel (π t) :=
  Iff.rfl

instance instNonemptySubtypeIsMeasurableAugPolicy {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (N : ℕ) :
    Nonempty {π : AugPolicy S A // IsMeasurableAugPolicy N π} :=
  let ⟨u₀⟩ := ‹Nonempty A›
  ⟨⟨fun _ ↦ Kernel.const (S × ℝ) (Measure.dirac u₀), fun _ _ ↦ inferInstance⟩⟩

variable {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]

/-- Embedding $\Pi' \hookrightarrow \Pi$ realizing a deterministic Borel-measurable Markov policy
$\mu \in \Pi'$ as a Dirac stochastic kernel on $S \times \mathbb{R}$ ignoring the threshold
coordinate (`main.tex` lines 213, 415). -/
@[expose]
noncomputable def toAugPolicy (M : ControlSystemModel S A D) [Nonempty A]
    (μ : MarkovPolicy S A) (hμ : IsMeasurableMarkovPolicy M.horizon μ) : AugPolicy S A :=
  fun t ↦
    if ht : t < M.horizon then
      Kernel.deterministic (fun q : S × ℝ ↦ μ t q.1) ((hμ t ht).comp measurable_fst)
    else Kernel.const (S × ℝ) (Measure.dirac (Classical.arbitrary A))

/-- `toAugPolicy M μ hμ` belongs to the measurable augmented policy class $\Pi$. -/
theorem isMeasurableAugPolicy_toAugPolicy (M : ControlSystemModel S A D) [Nonempty A]
    (μ : MarkovPolicy S A) (hμ : IsMeasurableMarkovPolicy M.horizon μ) :
    IsMeasurableAugPolicy M.horizon (toAugPolicy M μ hμ) := by
  intro t (ht : t < M.horizon)
  simp only [toAugPolicy, ht, ↓reduceDIte]
  infer_instance

/-- Evaluation of `toAugPolicy M μ hμ t` for $t < N$. -/
theorem toAugPolicy_apply_of_lt (M : ControlSystemModel S A D) [Nonempty A]
    (μ : MarkovPolicy S A) (hμ : IsMeasurableMarkovPolicy M.horizon μ)
    {t : ℕ} (ht : t < M.horizon) (x : S) (s : ℝ) :
    toAugPolicy M μ hμ t (x, s) = Measure.dirac (μ t x) := by
  simp only [toAugPolicy, (ht : t < M.horizon), ↓reduceDIte]
  exact Kernel.deterministic_apply ((hμ t ht).comp measurable_fst) (x, s)

/-- Threshold-coordinate shift $(\mathrm{shiftAugPolicy}\,\Delta\,\pi)_t(\cdot \mid x, r) :=
\pi_t(\cdot \mid x, r - \Delta)$ on `AugPolicy S A`. -/
@[expose]
noncomputable def shiftAugPolicy (Δ : ℝ) (π : AugPolicy S A) : AugPolicy S A :=
  fun t ↦ (π t).comap (fun q : S × ℝ ↦ (q.1, q.2 - Δ))
    (measurable_fst.prodMk (measurable_snd.sub measurable_const))

@[simp]
theorem shiftAugPolicy_apply (Δ : ℝ) (π : AugPolicy S A) (t : ℕ) (x : S) (s : ℝ) :
    shiftAugPolicy Δ π t (x, s) = π t (x, s - Δ) := by rfl

/-- Threshold shift on policies preserves `IsMeasurableAugPolicy N`. -/
theorem isMeasurableAugPolicy_shiftAugPolicy {N : ℕ} (Δ : ℝ) {π : AugPolicy S A}
    (hπ : IsMeasurableAugPolicy N π) :
    IsMeasurableAugPolicy N (shiftAugPolicy Δ π) := fun t ht ↦ by
  let _ : IsMarkovKernel (π t) := hπ t ht
  exact Kernel.IsMarkovKernel.comap (π t) _

/-- Threshold-coordinate shift $\omega \mapsto ((x_t, s_t + \Delta, u_t)_t, (x_N, s_N + \Delta))$
on `AugTrajectory S A k`. -/
@[expose]
def shiftAugTraj (Δ : ℝ) (k : ℕ) (ω : AugTrajectory S A k) : AugTrajectory S A k :=
  (fun t ↦ ((ω.1 t).1, (ω.1 t).2.1 + Δ, (ω.1 t).2.2), (ω.2.1, ω.2.2 + Δ))

theorem measurable_shiftAugTraj (Δ : ℝ) (k : ℕ) :
    Measurable (shiftAugTraj (S := S) (A := A) Δ k) := by
  refine (measurable_pi_iff.mpr fun t ↦ ?_).prodMk
    (measurable_fst.comp measurable_snd |>.prodMk
      ((measurable_snd.comp measurable_snd).add measurable_const))
  have ht : Measurable (fun ω : AugTrajectory S A k ↦ ω.1 t) :=
    (measurable_pi_apply t).comp measurable_fst
  exact ht.fst.prodMk ((ht.snd.fst.add measurable_const).prodMk ht.snd.snd)

omit [MeasurableSpace S] [MeasurableSpace A] in
@[simp]
theorem augToTrajectory_shiftAugTraj (Δ : ℝ) (k : ℕ) (ω : AugTrajectory S A k) :
    augToTrajectory k (shiftAugTraj Δ k ω) = augToTrajectory k ω := by rfl

theorem shiftAugTraj_symm (Δ : ℝ) (k : ℕ) (x : S) (s : ℝ) (u : A) (ω' : AugTrajectory S A k) :
    shiftAugTraj Δ (k + 1) ((augTrajSuccEquiv S A k).symm ((x, s, u), ω')) =
      (augTrajSuccEquiv S A k).symm ((x, s + Δ, u), shiftAugTraj Δ k ω') := by
  refine Prod.ext (funext fun t ↦ Fin.cases ?_ (fun j ↦ ?_) t) rfl
  · simp [shiftAugTraj, augTrajSuccEquiv_symm_apply]
  · simp [shiftAugTraj, augTrajSuccEquiv_symm_apply]

/-- One-step augmented-state Markov kernel mapping `((x, s), u)` to the distribution of
`(f(x, u, W), s - c'(x, u))` under `W ~ p(· | x, u)` (`main.tex` line 348, `supp_material.tex`
line 115). -/
@[expose]
noncomputable def ControlSystemModel.augNextStateKernel (M : ControlSystemModel S A D) :
    Kernel ((S × ℝ) × A) (S × ℝ) where
  toFun q := (M.disturbanceKernel (q.1.1, q.2)).map
    (fun w ↦ (M.dynamics q.1.1 q.2 w, q.1.2 - M.translatedStageCost q.1.1 q.2))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
    let η : Kernel ((S × ℝ) × A) D := M.disturbanceKernel.comap
      (fun q : (S × ℝ) × A ↦ (q.1.1, q.2)) ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)
    have hdyn : Measurable (fun p : ((S × ℝ) × A) × D ↦
        M.dynamics p.1.1.1 p.1.2 p.2) :=
      M.measurable_dynamics.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hcost : Measurable (fun p : ((S × ℝ) × A) × D ↦
        p.1.1.2 - M.translatedStageCost p.1.1.1 p.1.2) :=
      (measurable_snd.comp (measurable_fst.comp measurable_fst)).sub
        (M.measurable_translatedStageCost.comp
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)))
    have hstep := hdyn.prodMk hcost
    have heq : (fun q : (S × ℝ) × A ↦ ((M.disturbanceKernel (q.1.1, q.2)).map
        (fun w ↦ (M.dynamics q.1.1 q.2 w, q.1.2 - M.translatedStageCost q.1.1 q.2))) U) =
        fun q ↦ η q (Prod.mk q ⁻¹' {p : ((S × ℝ) × A) × D |
          (M.dynamics p.1.1.1 p.1.2 p.2,
            p.1.1.2 - M.translatedStageCost p.1.1.1 p.1.2) ∈ U}) := by
      ext q
      have hm : Measurable (fun w : D ↦
          (M.dynamics q.1.1 q.2 w, q.1.2 - M.translatedStageCost q.1.1 q.2)) :=
        (M.measurable_dynamics_right q.1.1 q.2).prodMk measurable_const
      rw [Measure.map_apply hm hU]
      rfl
    rw [heq]
    exact Kernel.measurable_kernel_prodMk_left (hstep hU)

@[simp]
theorem ControlSystemModel.augNextStateKernel_apply (M : ControlSystemModel S A D)
    (x : S) (s : ℝ) (u : A) :
    M.augNextStateKernel ((x, s), u) =
      (M.disturbanceKernel (x, u)).map
        (fun w ↦ (M.dynamics x u w, s - M.translatedStageCost x u)) := by rfl

instance ControlSystemModel.isMarkovKernel_augNextStateKernel (M : ControlSystemModel S A D) :
    IsMarkovKernel M.augNextStateKernel where
  isProbabilityMeasure q := by
    have hm : Measurable (fun w : D ↦
        (M.dynamics q.1.1 q.2 w, q.1.2 - M.translatedStageCost q.1.1 q.2)) :=
      (M.measurable_dynamics_right q.1.1 q.2).prodMk measurable_const
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- One-step augmented trajectory Markov kernel lifting a tail kernel `K_tail` through a policy
kernel `μ : Kernel (S × ℝ) A` and disturbance kernel `M.augNextStateKernel`. -/
@[expose]
noncomputable def augTrajStepKernel (M : ControlSystemModel S A D) (μ : Kernel (S × ℝ) A)
    [IsMarkovKernel μ] {k : ℕ} (K_tail : Kernel (S × ℝ) (AugTrajectory S A k))
    [IsMarkovKernel K_tail] :
    {κ : Kernel (S × ℝ) (AugTrajectory S A (k + 1)) // IsMarkovKernel κ} := by
  let K_comp : Kernel (S × ℝ) (A × AugTrajectory S A k) :=
    μ ⊗ₖ (K_tail ∘ₖ M.augNextStateKernel)
  let φ : (S × ℝ) × (A × AugTrajectory S A k) → AugTrajectory S A (k + 1) :=
    fun p ↦ (augTrajSuccEquiv S A k).symm ((p.1.1, p.1.2, p.2.1), p.2.2)
  have hφ : Measurable φ :=
    (augTrajSuccEquiv S A k).symm.measurable.comp
      (((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd))
  let κ : Kernel (S × ℝ) (AugTrajectory S A (k + 1)) :=
    { toFun := fun q ↦ (K_comp q).map (fun p ↦ φ (q, p))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
        have heq : (fun q : S × ℝ ↦ ((K_comp q).map (fun p ↦ φ (q, p))) U) =
            fun q ↦ K_comp q (Prod.mk q ⁻¹' (φ ⁻¹' U)) := by
          ext q
          exact Measure.map_apply (hφ.comp measurable_prodMk_left) hU
        rw [heq]
        exact Kernel.measurable_kernel_prodMk_left (hφ hU) }
  have hκ : IsMarkovKernel κ :=
    ⟨fun q ↦ (Measure.isProbabilityMeasure_map_iff
      (hφ.comp measurable_prodMk_left).aemeasurable).mpr (IsMarkovKernel.isProbabilityMeasure q)⟩
  exact ⟨κ, hκ⟩

/-- Inductive Markov kernel bundle constructing the last `k ≤ M.horizon` steps of an augmented
policy trajectory kernel together with its `IsMarkovKernel` proof. -/
@[expose]
noncomputable def augTrajFromEndBundle (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) :
    (k : ℕ) → k ≤ M.horizon →
      {κ : Kernel (S × ℝ) (AugTrajectory S A k) // IsMarkovKernel κ}
  | 0, _ =>
    ⟨Kernel.deterministic (fun q : S × ℝ ↦ (Fin.elim0, q))
      (measurable_const.prodMk measurable_id), inferInstance⟩
  | k + 1, hk =>
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have ht : M.horizon - (k + 1) < M.horizon := by omega
    let prev := augTrajFromEndBundle M π hπ k hk_le
    let _ : IsMarkovKernel (π (M.horizon - (k + 1))) := hπ _ ht
    let _ : IsMarkovKernel prev.1 := prev.2
    augTrajStepKernel M (π (M.horizon - (k + 1))) prev.1

/-- Augmented trajectory Markov kernel `(x, s) ↦ P_{x, s}^\pi` on the final `k ≤ N` time steps
under policy `π ∈ Π`. -/
@[expose]
noncomputable def augTrajFromEndKernel (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (k : ℕ) (hk : k ≤ M.horizon) : Kernel (S × ℝ) (AugTrajectory S A k) :=
  (augTrajFromEndBundle M π hπ k hk).1

instance isMarkovKernel_augTrajFromEndKernel (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    (k : ℕ) (hk : k ≤ M.horizon) :
    IsMarkovKernel (augTrajFromEndKernel M π hπ k hk) :=
  (augTrajFromEndBundle M π hπ k hk).2

/-- Augmented trajectory probability measure `P_{x, s}^\pi` on
`((S × ℝ × A)^N × S × ℝ, \mathcal{B}_{\Omega})` (`supp_material.tex`, Eq. (42),
lines 113–116). -/
@[expose]
noncomputable def augTrajMeasure (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s : ℝ) :
    Measure (AugTrajectory S A M.horizon) :=
  augTrajFromEndKernel M π hπ M.horizon le_rfl (x, s)

instance isProbabilityMeasure_augTrajMeasure (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s : ℝ) :
    IsProbabilityMeasure (augTrajMeasure M π hπ x s) :=
  IsMarkovKernel.isProbabilityMeasure (x, s)

private theorem lintegral_augTrajStepKernel (M : ControlSystemModel S A D)
    (μ : Kernel (S × ℝ) A) [IsMarkovKernel μ] {k : ℕ}
    (K_tail : Kernel (S × ℝ) (AugTrajectory S A k)) [IsMarkovKernel K_tail]
    {g : AugTrajectory S A (k + 1) → ℝ≥0∞} (hg : Measurable g) (x : S) (s : ℝ) :
    ∫⁻ ω, g ω ∂((augTrajStepKernel M μ K_tail).1 (x, s)) =
      ∫⁻ u, ∫⁻ w, ∫⁻ ω', g ((augTrajSuccEquiv S A k).symm ((x, s, u), ω'))
        ∂(K_tail (M.dynamics x u w, s - M.translatedStageCost x u))
        ∂(M.disturbanceKernel (x, u)) ∂(μ (x, s)) := by
  let L : Kernel ((S × ℝ) × A) (AugTrajectory S A k) := K_tail ∘ₖ M.augNextStateKernel
  let φ : A × AugTrajectory S A k → AugTrajectory S A (k + 1) :=
    fun p ↦ (augTrajSuccEquiv S A k).symm ((x, s, p.1), p.2)
  have hφ : Measurable φ :=
    (augTrajSuccEquiv S A k).symm.measurable.comp
      ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  change ∫⁻ ω, g ω ∂(((μ ⊗ₖ L) (x, s)).map φ) = _
  rw [MeasureTheory.lintegral_map hg hφ]
  have hcomp : Measurable (fun p : A × AugTrajectory S A k ↦ g (φ p)) := hg.comp hφ
  rw [ProbabilityTheory.Kernel.lintegral_compProd μ L (x, s) hcomp]
  refine lintegral_congr fun u ↦ ?_
  have hψ : Measurable (fun ω' : AugTrajectory S A k ↦ g (φ (u, ω'))) :=
    hg.comp (hφ.comp measurable_prodMk_left)
  rw [Kernel.lintegral_comp K_tail M.augNextStateKernel ((x, s), u) hψ,
    ControlSystemModel.augNextStateKernel_apply]
  have hm : Measurable (fun w : D ↦ (M.dynamics x u w, s - M.translatedStageCost x u)) :=
    (M.measurable_dynamics_right x u).prodMk measurable_const
  exact MeasureTheory.lintegral_map hψ.lintegral_kernel hm

/-- Recursive one-step Lebesgue integral formula for `augTrajFromEndKernel`
(`supp_material.tex`, Eq. (42), lines 113–116). -/
theorem lintegral_augTrajFromEndKernel_succ (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    {k : ℕ} (hk : k + 1 ≤ M.horizon)
    {g : AugTrajectory S A (k + 1) → ℝ≥0∞} (hg : Measurable g) (x : S) (s : ℝ) :
    ∫⁻ ω, g ω ∂(augTrajFromEndKernel M π hπ (k + 1) hk (x, s)) =
      ∫⁻ u, ∫⁻ w, ∫⁻ ω', g ((augTrajSuccEquiv S A k).symm ((x, s, u), ω'))
        ∂(augTrajFromEndKernel M π hπ k (Nat.le_of_succ_le hk)
          (M.dynamics x u w, s - M.translatedStageCost x u))
        ∂(M.disturbanceKernel (x, u)) ∂(π (M.horizon - (k + 1)) (x, s)) := by
  have ht : M.horizon - (k + 1) < M.horizon := by omega
  let hk_le := Nat.le_of_succ_le hk
  have : IsMarkovKernel (π (M.horizon - (k + 1))) := hπ _ ht
  have : IsMarkovKernel (augTrajFromEndKernel M π hπ k hk_le) :=
    isMarkovKernel_augTrajFromEndKernel M π hπ k hk_le
  exact lintegral_augTrajStepKernel M (π (M.horizon - (k + 1)))
    (augTrajFromEndKernel M π hπ k hk_le) hg x s

/-- Zero-step Lebesgue integral formula for `augTrajFromEndKernel`. -/
theorem lintegral_augTrajFromEndKernel_zero (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    {g : AugTrajectory S A 0 → ℝ≥0∞} (hg : Measurable g) (x : S) (s : ℝ) :
    ∫⁻ ω, g ω ∂(augTrajFromEndKernel M π hπ 0 (Nat.zero_le _) (x, s)) =
      g (Fin.elim0, (x, s)) := by
  rw [show augTrajFromEndKernel M π hπ 0 (Nat.zero_le _) (x, s) =
      Measure.dirac (Fin.elim0, (x, s)) by
    dsimp only [augTrajFromEndKernel, augTrajFromEndBundle]
    rw [Kernel.deterministic_apply]]
  exact lintegral_dirac' _ hg

private theorem integral_augTrajStepKernel (M : ControlSystemModel S A D)
    (μ : Kernel (S × ℝ) A) [IsMarkovKernel μ] {k : ℕ}
    (K_tail : Kernel (S × ℝ) (AugTrajectory S A k)) [IsMarkovKernel K_tail]
    {g : AugTrajectory S A (k + 1) → ℝ} (hg : Measurable g)
    (hbdd : ∃ C : ℝ, ∀ ω, |g ω| ≤ C) (x : S) (s : ℝ) :
    ∫ ω, g ω ∂((augTrajStepKernel M μ K_tail).1 (x, s)) =
      ∫ u, ∫ w, ∫ ω', g ((augTrajSuccEquiv S A k).symm ((x, s, u), ω'))
        ∂(K_tail (M.dynamics x u w, s - M.translatedStageCost x u))
        ∂(M.disturbanceKernel (x, u)) ∂(μ (x, s)) := by
  rcases hbdd with ⟨C, hC⟩
  let L : Kernel ((S × ℝ) × A) (AugTrajectory S A k) := K_tail ∘ₖ M.augNextStateKernel
  let φ : A × AugTrajectory S A k → AugTrajectory S A (k + 1) :=
    fun p ↦ (augTrajSuccEquiv S A k).symm ((x, s, p.1), p.2)
  have hφ : Measurable φ :=
    (augTrajSuccEquiv S A k).symm.measurable.comp
      ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  change ∫ ω, g ω ∂(((μ ⊗ₖ L) (x, s)).map φ) = _
  rw [integral_map hφ.aemeasurable hg.aestronglyMeasurable]
  have hint_comp : Integrable (fun p ↦ g (φ p)) ((μ ⊗ₖ L) (x, s)) :=
    Integrable.of_mem_Icc (-C) C (hg.comp hφ).aemeasurable
      (Eventually.of_forall fun p ↦ abs_le.mp (hC (φ p)))
  rw [ProbabilityTheory.integral_compProd hint_comp]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hψ : Measurable (fun ω' : AugTrajectory S A k ↦ g (φ (u, ω'))) :=
    hg.comp (hφ.comp measurable_prodMk_left)
  have hint_L : Integrable (fun ω' ↦ g (φ (u, ω'))) (L ((x, s), u)) :=
    Integrable.of_mem_Icc (-C) C hψ.aemeasurable
      (Eventually.of_forall fun ω' ↦ abs_le.mp (hC (φ (u, ω'))))
  rw [show L ((x, s), u) = (K_tail ∘ₖ M.augNextStateKernel) ((x, s), u) from rfl,
    Kernel.integral_comp hint_L, ControlSystemModel.augNextStateKernel_apply]
  have hm : Measurable (fun w : D ↦ (M.dynamics x u w, s - M.translatedStageCost x u)) :=
    (M.measurable_dynamics_right x u).prodMk measurable_const
  let G : (S × ℝ) → AugTrajectory S A k → ℝ := fun _ ω' ↦ g (φ (u, ω'))
  have hG : StronglyMeasurable (Function.uncurry G) :=
    (hψ.comp measurable_snd).stronglyMeasurable
  have h_inner_meas : Measurable (fun q : S × ℝ ↦ ∫ ω', g (φ (u, ω')) ∂(K_tail q)) :=
    hG.integral_kernel_prod_right.measurable
  exact integral_map hm.aemeasurable h_inner_meas.aestronglyMeasurable

/-- Recursive one-step Bochner integral formula for bounded measurable functionals under
`augTrajFromEndKernel` (`supp_material.tex` lines 113–116). -/
theorem integral_augTrajFromEndKernel_succ (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    {k : ℕ} (hk : k + 1 ≤ M.horizon)
    {g : AugTrajectory S A (k + 1) → ℝ} (hg : Measurable g)
    (hbdd : ∃ C : ℝ, ∀ ω, |g ω| ≤ C) (x : S) (s : ℝ) :
    ∫ ω, g ω ∂(augTrajFromEndKernel M π hπ (k + 1) hk (x, s)) =
      ∫ u, ∫ w, ∫ ω', g ((augTrajSuccEquiv S A k).symm ((x, s, u), ω'))
        ∂(augTrajFromEndKernel M π hπ k (Nat.le_of_succ_le hk)
          (M.dynamics x u w, s - M.translatedStageCost x u))
        ∂(M.disturbanceKernel (x, u)) ∂(π (M.horizon - (k + 1)) (x, s)) := by
  have ht : M.horizon - (k + 1) < M.horizon := by omega
  let hk_le := Nat.le_of_succ_le hk
  have : IsMarkovKernel (π (M.horizon - (k + 1))) := hπ _ ht
  have : IsMarkovKernel (augTrajFromEndKernel M π hπ k hk_le) :=
    isMarkovKernel_augTrajFromEndKernel M π hπ k hk_le
  exact integral_augTrajStepKernel M (π (M.horizon - (k + 1)))
    (augTrajFromEndKernel M π hπ k hk_le) hg hbdd x s

/-- Zero-step Bochner integral formula for `augTrajFromEndKernel`. -/
theorem integral_augTrajFromEndKernel_zero (M : ControlSystemModel S A D)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π)
    {g : AugTrajectory S A 0 → ℝ} (hg : Measurable g) (x : S) (s : ℝ) :
    ∫ ω, g ω ∂(augTrajFromEndKernel M π hπ 0 (Nat.zero_le _) (x, s)) =
      g (Fin.elim0, (x, s)) := by
  rw [show augTrajFromEndKernel M π hπ 0 (Nat.zero_le _) =
      Kernel.deterministic (fun q : S × ℝ ↦ ((Fin.elim0 : Fin 0 → S × ℝ × A), q))
        (measurable_const.prodMk measurable_id) from rfl]
  exact Kernel.integral_deterministic' _ hg.stronglyMeasurable

private theorem lintegral_markovTrajStepKernel (M : ControlSystemModel S A D)
    (μ : S → A) (hμ : Measurable μ) {k : ℕ}
    (K_tail : Kernel S (Trajectory S A k)) [IsMarkovKernel K_tail]
    {g : Trajectory S A (k + 1) → ℝ≥0∞} (hg : Measurable g) (x : S) :
    ∫⁻ ω, g ω ∂((markovTrajStepKernel M μ hμ K_tail).1 x) =
      ∫⁻ w, ∫⁻ ω', g ((trajSuccEquiv S A k).symm ((x, μ x), ω'))
        ∂(K_tail (M.dynamics x (μ x) w)) ∂(M.disturbanceKernel (x, μ x)) := by
  let K_comp : Kernel S (Trajectory S A k) := K_tail ∘ₖ M.nextStateKernel μ hμ
  let ψ : Trajectory S A k → Trajectory S A (k + 1) :=
    fun ω' ↦ (trajSuccEquiv S A k).symm ((x, μ x), ω')
  have hψ : Measurable ψ :=
    (trajSuccEquiv S A k).symm.measurable.comp (measurable_const.prodMk measurable_id)
  change ∫⁻ ω, g ω ∂((K_comp x).map ψ) = _
  rw [MeasureTheory.lintegral_map hg hψ, show K_comp x = (K_tail ∘ₖ M.nextStateKernel μ hμ) x
    from rfl]
  have hcomp : Measurable (fun ω' : Trajectory S A k ↦ g (ψ ω')) := hg.comp hψ
  rw [Kernel.lintegral_comp K_tail (M.nextStateKernel μ hμ) x hcomp, M.nextStateKernel_apply]
  exact MeasureTheory.lintegral_map hcomp.lintegral_kernel (M.measurable_dynamics_right x (μ x))

/-- Pushing forward the augmented trajectory measure of `toAugPolicy M μ hμ` along
`augToTrajectory` recovers the Markov trajectory measure `markovTrajFromEndKernel M μ hμ`. -/
theorem map_augToTrajectory_augTrajFromEndKernel_toAugPolicy (M : ControlSystemModel S A D)
    [Nonempty A] (μ : MarkovPolicy S A) (hμ : IsMeasurableMarkovPolicy M.horizon μ) :
    ∀ {k : ℕ} (hk : k ≤ M.horizon) (x : S) (s : ℝ),
      (augTrajFromEndKernel M (toAugPolicy M μ hμ)
        (isMeasurableAugPolicy_toAugPolicy M μ hμ) k hk (x, s)).map (augToTrajectory k) =
        markovTrajFromEndKernel M μ hμ k hk x
  | 0, hk, x, s => by
    dsimp only [augTrajFromEndKernel, augTrajFromEndBundle, markovTrajFromEndKernel,
      markovTrajFromEndBundle]
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
      Measure.map_dirac' (measurable_augToTrajectory 0)]
    congr 1
    exact Prod.ext (funext fun t ↦ t.elim0) rfl
  | k + 1, hk, x, s => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    have ht : M.horizon - (k + 1) < M.horizon := by omega
    ext U hU
    let f : Trajectory S A (k + 1) → ℝ≥0∞ := U.indicator 1
    have hf : Measurable f := measurable_const.indicator hU
    rw [Measure.map_apply (measurable_augToTrajectory (k + 1)) hU,
      ← lintegral_indicator_one (measurable_augToTrajectory (k + 1) hU),
      ← lintegral_indicator_one hU]
    have h_ind_eq : ((augToTrajectory (k + 1)) ⁻¹' U).indicator
        (1 : AugTrajectory S A (k + 1) → ℝ≥0∞) =
        fun ω ↦ f (augToTrajectory (k + 1) ω) := by
      ext ω
      dsimp only [f, Set.indicator, Pi.one_apply, Set.mem_preimage]
      rfl
    have hf_comp : Measurable (fun ω : AugTrajectory S A (k + 1) ↦
        f (augToTrajectory (k + 1) ω)) := hf.comp (measurable_augToTrajectory (k + 1))
    change ∫⁻ ω, ((augToTrajectory (k + 1)) ⁻¹' U).indicator 1 ω ∂_ = ∫⁻ ω, f ω ∂_
    rw [h_ind_eq, lintegral_augTrajFromEndKernel_succ M (toAugPolicy M μ hμ)
      (isMeasurableAugPolicy_toAugPolicy M μ hμ) hk hf_comp,
      toAugPolicy_apply_of_lt M μ hμ ht x s, lintegral_dirac']
    swap
    · let K_dist : Kernel A D :=
        M.disturbanceKernel.comap (fun u : A ↦ (x, u)) (measurable_const.prodMk measurable_id)
      have hq_meas : Measurable (fun q : A × D ↦ ∫⁻ ω',
          f (augToTrajectory (k + 1) ((augTrajSuccEquiv S A k).symm ((x, s, q.1), ω')))
          ∂(augTrajFromEndKernel M (toAugPolicy M μ hμ)
            (isMeasurableAugPolicy_toAugPolicy M μ hμ) k hk_le
            (M.dynamics x q.1 q.2, s - M.translatedStageCost x q.1))) := by
        have hg_all : Measurable (fun p : (A × D) × AugTrajectory S A k ↦
            f (augToTrajectory (k + 1) ((augTrajSuccEquiv S A k).symm ((x, s, p.1.1), p.2)))) := by
          refine hf.comp ((measurable_augToTrajectory (k + 1)).comp
            ((augTrajSuccEquiv S A k).symm.measurable.comp ?_))
          exact (measurable_const.prodMk (measurable_const.prodMk
            (measurable_fst.comp measurable_fst))).prodMk measurable_snd
        let K_map : Kernel (A × D) (AugTrajectory S A k) :=
          (augTrajFromEndKernel M (toAugPolicy M μ hμ)
            (isMeasurableAugPolicy_toAugPolicy M μ hμ) k hk_le).comap
            (fun p : A × D ↦ (M.dynamics x p.1 p.2, s - M.translatedStageCost x p.1))
            ((M.measurable_dynamics.comp (measurable_const.prodMk
              (measurable_fst.prodMk measurable_snd))).prodMk
              (measurable_const.sub (M.measurable_translatedStageCost.comp
                (measurable_const.prodMk measurable_fst))))
        exact hg_all.lintegral_kernel_prod_right' (κ := K_map)
      exact hq_meas.lintegral_kernel_prod_right' (κ := K_dist)
    · have : IsMarkovKernel (markovTrajFromEndKernel M μ hμ k hk_le) :=
        isMarkovKernel_markovTrajFromEndKernel M μ hμ k hk_le
      have hrhs := lintegral_markovTrajStepKernel M (μ (M.horizon - (k + 1))) (hμ _ ht)
        (markovTrajFromEndKernel M μ hμ k hk_le) hf x
      change _ = ∫⁻ ω, f ω ∂((markovTrajStepKernel M (μ (M.horizon - (k + 1))) (hμ _ ht)
        (markovTrajFromEndKernel M μ hμ k hk_le)).1 x)
      rw [hrhs]
      refine lintegral_congr fun w ↦ ?_
      have h_ih := map_augToTrajectory_augTrajFromEndKernel_toAugPolicy M μ hμ hk_le
        (M.dynamics x (μ (M.horizon - (k + 1)) x) w)
        (s - M.translatedStageCost x (μ (M.horizon - (k + 1)) x))
      have h_inner_eq : (fun ω' : AugTrajectory S A k ↦
          f (augToTrajectory (k + 1) ((augTrajSuccEquiv S A k).symm
            ((x, s, μ (M.horizon - (k + 1)) x), ω')))) =
          fun ω' : AugTrajectory S A k ↦
            f ((trajSuccEquiv S A k).symm
              ((x, μ (M.horizon - (k + 1)) x), augToTrajectory k ω')) := by
        ext ω'
        rw [augToTrajectory_symm]
      let g_step : Trajectory S A k → ℝ≥0∞ := fun ω' ↦
        f ((trajSuccEquiv S A k).symm ((x, μ (M.horizon - (k + 1)) x), ω'))
      have hg_step : Measurable g_step := hf.comp
        ((trajSuccEquiv S A k).symm.measurable.comp (measurable_const.prodMk measurable_id))
      rw [h_inner_eq]
      change ∫⁻ ω', g_step (augToTrajectory k ω') ∂_ = ∫⁻ ω', g_step ω' ∂_
      rw [← MeasureTheory.lintegral_map hg_step (measurable_augToTrajectory k), h_ih]

/-- At `k = M.horizon`, pushing forward `augTrajMeasure M (toAugPolicy M μ hμ) _ x s` along
`augToTrajectory M.horizon` yields `markovTrajMeasure M μ hμ x`. -/
theorem map_augToTrajectory_augTrajMeasure_toAugPolicy (M : ControlSystemModel S A D) [Nonempty A]
    (μ : MarkovPolicy S A) (hμ : IsMeasurableMarkovPolicy M.horizon μ) (x : S) (s : ℝ) :
    (augTrajMeasure M (toAugPolicy M μ hμ)
      (isMeasurableAugPolicy_toAugPolicy M μ hμ) x s).map (augToTrajectory M.horizon) =
      markovTrajMeasure M μ hμ x :=
  map_augToTrajectory_augTrajFromEndKernel_toAugPolicy M μ hμ le_rfl x s

/-- Shift equivariance of `augTrajFromEndKernel`: shifting the policy's $s$-coordinate by `Δ` and
the initial threshold to `s + Δ` equals the pushforward of `augTrajFromEndKernel` along
`shiftAugTraj Δ k`. -/
theorem augTrajFromEndKernel_shiftAugPolicy (M : ControlSystemModel S A D) (Δ : ℝ)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) :
    ∀ {k : ℕ} (hk : k ≤ M.horizon) (x : S) (s : ℝ),
      augTrajFromEndKernel M (shiftAugPolicy Δ π)
          (isMeasurableAugPolicy_shiftAugPolicy Δ hπ) k hk (x, s + Δ) =
        (augTrajFromEndKernel M π hπ k hk (x, s)).map (shiftAugTraj Δ k)
  | 0, hk, x, s => by
    dsimp only [augTrajFromEndKernel, augTrajFromEndBundle]
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
      Measure.map_dirac' (measurable_shiftAugTraj Δ 0)]
    congr 1
    exact Prod.ext (funext fun t ↦ t.elim0) rfl
  | k + 1, hk, x, s => by
    have hk_le : k ≤ M.horizon := Nat.le_of_succ_le hk
    ext U hU
    let f : AugTrajectory S A (k + 1) → ℝ≥0∞ := U.indicator 1
    have hf : Measurable f := measurable_const.indicator hU
    rw [← lintegral_indicator_one hU, Measure.map_apply (measurable_shiftAugTraj Δ (k + 1)) hU,
      ← lintegral_indicator_one (measurable_shiftAugTraj Δ (k + 1) hU)]
    have h_ind : ((shiftAugTraj Δ (k + 1)) ⁻¹' U).indicator
        (1 : AugTrajectory S A (k + 1) → ℝ≥0∞) =
        fun ω ↦ f (shiftAugTraj Δ (k + 1) ω) := by
      ext ω
      dsimp only [f, Set.indicator, Pi.one_apply, Set.mem_preimage]
      rfl
    have hf_comp : Measurable (fun ω : AugTrajectory S A (k + 1) ↦
        f (shiftAugTraj Δ (k + 1) ω)) := hf.comp (measurable_shiftAugTraj Δ (k + 1))
    change ∫⁻ ω, f ω ∂_ = ∫⁻ ω, ((shiftAugTraj Δ (k + 1)) ⁻¹' U).indicator 1 ω ∂_
    rw [h_ind, lintegral_augTrajFromEndKernel_succ M (shiftAugPolicy Δ π)
      (isMeasurableAugPolicy_shiftAugPolicy Δ hπ) hk hf x (s + Δ),
      lintegral_augTrajFromEndKernel_succ M π hπ hk hf_comp x s]
    simp only [shiftAugPolicy_apply, add_sub_cancel_right]
    refine lintegral_congr fun u ↦ lintegral_congr fun w ↦ ?_
    have h_ih := augTrajFromEndKernel_shiftAugPolicy M Δ π hπ hk_le
      (M.dynamics x u w) (s - M.translatedStageCost x u)
    have hsub : s + Δ - M.translatedStageCost x u = s - M.translatedStageCost x u + Δ := by ring
    let g_step : AugTrajectory S A k → ℝ≥0∞ :=
      fun ω' ↦ f ((augTrajSuccEquiv S A k).symm ((x, s + Δ, u), ω'))
    have hg_step : Measurable g_step := hf.comp
      ((augTrajSuccEquiv S A k).symm.measurable.comp (measurable_const.prodMk measurable_id))
    rw [hsub, h_ih]
    change ∫⁻ ω', g_step ω' ∂(Measure.map (shiftAugTraj Δ k) _) =
      ∫⁻ ω', f (shiftAugTraj Δ (k + 1) ((augTrajSuccEquiv S A k).symm ((x, s, u), ω'))) ∂_
    rw [MeasureTheory.lintegral_map hg_step (measurable_shiftAugTraj Δ k)]
    refine lintegral_congr fun ω' ↦ ?_
    dsimp only [g_step]
    rw [shiftAugTraj_symm]

/-- Trajectory marginal invariance under initial-threshold shifts:
`P_{x, s + Δ}^{\mathrm{shift}\;\Delta\;\pi}` has the exact same state-control trajectory
marginal on `Trajectory S A M.horizon` as `P_{x, s}^\pi`. -/
theorem map_augToTrajectory_augTrajMeasure_shiftAugPolicy (M : ControlSystemModel S A D) (Δ : ℝ)
    (π : AugPolicy S A) (hπ : IsMeasurableAugPolicy M.horizon π) (x : S) (s : ℝ) :
    (augTrajMeasure M (shiftAugPolicy Δ π)
      (isMeasurableAugPolicy_shiftAugPolicy Δ hπ) x (s + Δ)).map (augToTrajectory M.horizon) =
      (augTrajMeasure M π hπ x s).map (augToTrajectory M.horizon) := by
  change (augTrajFromEndKernel M (shiftAugPolicy Δ π)
    (isMeasurableAugPolicy_shiftAugPolicy Δ hπ) M.horizon le_rfl (x, s + Δ)).map
    (augToTrajectory M.horizon) = _
  rw [augTrajFromEndKernel_shiftAugPolicy M Δ π hπ le_rfl x s,
    Measure.map_map (measurable_augToTrajectory M.horizon) (measurable_shiftAugTraj Δ M.horizon)]
  congr 1

end AugmentedPolicyAndMeasure

end Papers.arxiv_2108_01771
