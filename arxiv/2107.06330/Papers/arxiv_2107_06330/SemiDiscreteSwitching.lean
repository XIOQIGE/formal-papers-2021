module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import Papers.arxiv_2107_06330.DiscreteSwitching
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

import PaperLib.Probability.LinearQuadraticGaussian.Picard
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeIntegral
import TauCeti.Probability.Process.TimeMeasure

/-!
# Semi-Discrete Switching Interpolation and Constant-State Formula (Subsection 4.1)

Formalizes the continuous-time semi-discrete Euler interpolation as a vector $L^2$ multi-Brownian
Itô process and the closed-form constant-state coordinate expansion on `ReLDSpace d` with
`reLDGridFiltration d r η`, proved under standard Lean axioms.

## Main declarations

* **Semi-discrete interpolation & Itô process**: `discSwitchState`, `discDriftPred`,
  `discDiffColPred`, `discSwitchingBeta`, `discSwitchingBeta_zero`, `discSwitchingBeta_gridTime`,
  `continuous_discSwitchingBeta`, `isStronglyPredictable_discSwitchState`,
  `isStronglyPredictable_discDriftPred`, `isStronglyPredictable_discDiffColPred`,
  `memLp_discGridBeta`, `brownianIntegrable_discDiffColPred`,
  `isVectorMultiItoProcess_discSwitchingBeta`, `memLp_sSup_norm_discSwitchingBeta`.
* **Constant-state coordinate formula**: `discGridBeta_coord_succ`,
  `discGridBeta_coord_constState`.

## Source correspondence

* `main26.tex`:
  Subsection 4.1, eq. (12)–(13) (`\label{full_discretization}`, `\label{semi_discretization}`,
  lines 356–370).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 2. Semi-Discrete Continuous-Time Interpolation (`eq. (13)`) -/

section SemiDiscreteInterpolation

/-- Left-continuous semi-discrete switching state `z_{⌈t/η⌉ - 1}` for eq. (13). -/
def discSwitchState {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (t : ℝ≥0) (ω : ReLDSpace d) : Fin 2 :=
  discGridState η τ₁ τ₂ r β₀ (gridPrevIdx η t) ω

/-- Definitional unfolding of `discSwitchState`. -/
theorem discSwitchState_def {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (t : ℝ≥0) (ω : ReLDSpace d) :
    discSwitchState η τ₁ τ₂ r β₀ t ω = discGridState η τ₁ τ₂ r β₀ (gridPrevIdx η t) ω := by rfl

/-- At `t = 0`, `discSwitchState` equals `0`. -/
@[simp]
theorem discSwitchState_zero {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (ω : ReLDSpace d) :
    discSwitchState η τ₁ τ₂ r β₀ 0 ω = 0 := by
  rw [discSwitchState_def, gridPrevIdx_zero, discGridState_zero]

/-- Left-continuous semi-discrete piecewise-constant drift `twoChainDrift (harmonicEnergy d)`
evaluated at the grid point `gridPrevIdx η t`. -/
def discDriftPred {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (t : ℝ≥0) (ω : ReLDSpace d) : EuclideanSpace ℝ (Fin 2 × Fin d) :=
  twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ (gridPrevIdx η t) ω)

/-- Definitional unfolding of `discDriftPred`. -/
theorem discDriftPred_def {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (t : ℝ≥0) (ω : ReLDSpace d) :
    discDriftPred η τ₁ τ₂ r β₀ t ω =
      twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ (gridPrevIdx η t) ω) := by rfl

/-- Left-continuous predictable diffusion column `twoChainDiffCol` evaluated at
`discSwitchState`. -/
def discDiffColPred {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (j : Fin 2 × Fin d) (t : ℝ≥0) (ω : ReLDSpace d) : EuclideanSpace ℝ (Fin 2 × Fin d) :=
  twoChainDiffCol d τ₁ τ₂ (discSwitchState η τ₁ τ₂ r β₀ t ω) j

/-- Definitional unfolding of `discDiffColPred`. -/
theorem discDiffColPred_def {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (j : Fin 2 × Fin d) (t : ℝ≥0) (ω : ReLDSpace d) :
    discDiffColPred η τ₁ τ₂ r β₀ j t ω =
      twoChainDiffCol d τ₁ τ₂ (discSwitchState η τ₁ τ₂ r β₀ t ω) j := by rfl

/-- Continuous-time Euler interpolation of the discrete switching scheme (`eq. (13)`). -/
def discSwitchingBeta {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (t : ℝ≥0) (ω : ReLDSpace d) : EuclideanSpace ℝ (Fin 2 × Fin d) :=
  let k := gridFloorIdx η t
  discGridBeta η τ₁ τ₂ r β₀ k ω +
    ((t : ℝ) - (gridTime η k : ℝ)) •
      twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ k ω) +
    ∑ j : Fin 2 × Fin d,
      (reLDBrownian d j t ω - reLDBrownian d j (gridTime η k) ω) •
        twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j

/-- Definitional unfolding of `discSwitchingBeta`. -/
theorem discSwitchingBeta_def {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (t : ℝ≥0) (ω : ReLDSpace d) :
    discSwitchingBeta η τ₁ τ₂ r β₀ t ω =
      let k := gridFloorIdx η t
      discGridBeta η τ₁ τ₂ r β₀ k ω +
        ((t : ℝ) - (gridTime η k : ℝ)) •
          twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ k ω) +
        ∑ j : Fin 2 × Fin d,
          (reLDBrownian d j t ω - reLDBrownian d j (gridTime η k) ω) •
            twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j := by rfl

/-- At `t = 0`, `discSwitchingBeta` equals `β₀`. -/
@[simp]
theorem discSwitchingBeta_zero {d : ℕ} (η τ₁ τ₂ r : ℝ) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d))
    (ω : ReLDSpace d) :
    discSwitchingBeta η τ₁ τ₂ r β₀ 0 ω = β₀ := by
  have hk : gridFloorIdx η 0 = 0 := by simp [gridFloorIdx_def]
  simp [discSwitchingBeta_def, hk]

private lemma gridFloorIdx_gridTime {η : ℝ} (hη : 0 < η) (k : ℕ) :
    gridFloorIdx η (gridTime η k) = k := by
  rw [gridFloorIdx_def, gridTime_coe_of_nonneg hη.le, mul_div_cancel_right₀ _ hη.ne',
    Nat.floor_natCast]

/-- At each grid time `gridTime η k`, `discSwitchingBeta` agrees with `discGridBeta ... k` when
`0 < η`. -/
theorem discSwitchingBeta_gridTime {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) (ω : ReLDSpace d) :
    discSwitchingBeta η τ₁ τ₂ r β₀ (gridTime η k) ω = discGridBeta η τ₁ τ₂ r β₀ k ω := by
  rw [discSwitchingBeta_def]
  dsimp only
  rw [gridFloorIdx_gridTime hη k]
  simp

private lemma gridFloorIdx_eq_of_mem_Ico {η : ℝ} (hη : 0 < η) {k : ℕ} {t : ℝ≥0}
    (h1 : gridTime η k ≤ t) (h2 : t < gridTime η (k + 1)) :
    gridFloorIdx η t = k := by
  rw [gridFloorIdx_def, Nat.floor_eq_iff (div_nonneg t.coe_nonneg hη.le)]
  rw [← NNReal.coe_le_coe, gridTime_coe_of_nonneg hη.le k] at h1
  rw [← NNReal.coe_lt_coe, gridTime_coe_of_nonneg hη.le (k + 1)] at h2
  exact ⟨(le_div_iff₀ hη).mpr h1, (div_lt_iff₀ hη).mpr (by exact_mod_cast h2)⟩

/-- Every sample path `t ↦ discSwitchingBeta η τ₁ τ₂ r β₀ t ω` is continuous on `ℝ≥0` when `0 < η`.
-/
theorem continuous_discSwitchingBeta {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (ω : ReLDSpace d) :
    Continuous (fun t ↦ discSwitchingBeta η τ₁ τ₂ r β₀ t ω) := by
  let branch (m : ℕ) (t : ℝ≥0) : EuclideanSpace ℝ (Fin 2 × Fin d) :=
    discGridBeta η τ₁ τ₂ r β₀ m ω +
      ((t : ℝ) - (gridTime η m : ℝ)) •
        twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ m ω) +
      ∑ j : Fin 2 × Fin d,
        (reLDBrownian d j t ω - reLDBrownian d j (gridTime η m) ω) •
          twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ m ω) j
  have hbranch_cont (m : ℕ) : Continuous (branch m) := by
    have hsum_cont : Continuous (fun t : ℝ≥0 ↦ ∑ j : Fin 2 × Fin d,
        (reLDBrownian d j t ω - reLDBrownian d j (gridTime η m) ω) •
          twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ m ω) j) := by
      classical
      suffices ∀ s : Finset (Fin 2 × Fin d), Continuous (fun t : ℝ≥0 ↦ ∑ j ∈ s,
          (reLDBrownian d j t ω - reLDBrownian d j (gridTime η m) ω) •
            twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ m ω) j) from this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (((continuous_reLDBrownian d j ω).sub continuous_const).smul continuous_const).add ih
    refine Continuous.add (Continuous.add continuous_const ?_) hsum_cont
    exact (NNReal.continuous_coe.sub continuous_const).smul continuous_const
  have hbranch_eq (m : ℕ) {t : ℝ≥0} (ht : t ∈ Set.Icc (gridTime η m) (gridTime η (m + 1))) :
      discSwitchingBeta η τ₁ τ₂ r β₀ t ω = branch m t := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [discSwitchingBeta_gridTime hη, discGridBeta_succ]
    · rw [discSwitchingBeta_def]; dsimp only
      rw [gridFloorIdx_eq_of_mem_Ico hη ht.1 hlt]
  rw [continuous_iff_continuousAt]
  intro t
  have hlo : gridTime η (gridFloorIdx η t) ≤ t := gridTime_gridFloorIdx_le hη t
  have hhi : t < gridTime η (gridFloorIdx η t + 1) := lt_gridTime_gridFloorIdx_succ hη t
  generalize hm : gridFloorIdx η t = m at hlo hhi
  rcases lt_or_eq_of_le hlo with hlt | heq
  · have hev : (fun s ↦ discSwitchingBeta η τ₁ τ₂ r β₀ s ω) =ᶠ[𝓝 t] branch m := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hlt, hhi⟩] with s hs
      exact hbranch_eq m ⟨hs.1.le, hs.2.le⟩
    exact (hbranch_cont m).continuousAt.congr hev.symm
  · cases m with
    | zero =>
      have ht0 : t = 0 := by simpa only [gridTime_zero] using heq.symm
      subst ht0
      have hpos1 : (0 : ℝ≥0) < gridTime η 1 := by
        simpa only [gridTime_zero] using strictMono_gridTime hη zero_lt_one
      have hev : (fun s ↦ discSwitchingBeta η τ₁ τ₂ r β₀ s ω) =ᶠ[𝓝 0] branch 0 := by
        filter_upwards [Iio_mem_nhds hpos1] with s hs
        exact hbranch_eq 0 ⟨by rw [gridTime_zero]; exact bot_le, hs.le⟩
      exact (hbranch_cont 0).continuousAt.congr hev.symm
    | succ m' =>
      have hprev : gridTime η m' < t := by
        rw [← heq]; exact strictMono_gridTime hη (Nat.lt_succ_self m')
      have hleft : ContinuousWithinAt (fun s ↦ discSwitchingBeta η τ₁ τ₂ r β₀ s ω)
          (Set.Iic t) t := by
        have hnhds : Set.Icc (gridTime η m') t ∈ 𝓝[Set.Iic t] t :=
          mem_nhdsWithin.mpr ⟨Set.Ioi (gridTime η m'), isOpen_Ioi, hprev,
            fun s ⟨hs1, hs2⟩ ↦ ⟨hs1.le, hs2⟩⟩
        refine ((hbranch_cont m').continuousAt.continuousWithinAt).congr_of_eventuallyEq
          (eventually_of_mem hnhds fun s hs ↦ hbranch_eq m' ⟨hs.1, hs.2.trans heq.symm.le⟩)
          (hbranch_eq m' ⟨hprev.le, heq.symm.le⟩)
      have hright : ContinuousWithinAt (fun s ↦ discSwitchingBeta η τ₁ τ₂ r β₀ s ω)
          (Set.Ici t) t := by
        have hnhds : Set.Icc t (gridTime η (m' + 1 + 1)) ∈ 𝓝[Set.Ici t] t :=
          mem_nhdsWithin.mpr ⟨Set.Iio (gridTime η (m' + 1 + 1)), isOpen_Iio, hhi,
            fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
        refine ((hbranch_cont (m' + 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq
          (eventually_of_mem hnhds fun s hs ↦ hbranch_eq (m' + 1) ⟨heq.le.trans hs.1, hs.2⟩)
          (hbranch_eq (m' + 1) ⟨heq.le, hhi.le⟩)
      rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := t)]
      exact hleft.union hright

private lemma isLeftContinuous_gridPrevIdx_const {α : Type*} [TopologicalSpace α]
    {η : ℝ} (hη : 0 < η) (f : ℕ → α) :
    IsLeftContinuous (fun t : ℝ≥0 ↦ f (gridPrevIdx η t)) := by
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousWithinAt, show Set.Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]
    exact tendsto_bot
  · have hpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hlt := gridTime_gridPrevIdx_lt hη hpos
    have hle := le_gridTime_gridPrevIdx_succ hη hpos
    have hmem : Set.Ioo (gridTime η (gridPrevIdx η t)) t ∈ 𝓝[<] t :=
      mem_nhdsWithin.mpr ⟨Set.Ioi (gridTime η (gridPrevIdx η t)), isOpen_Ioi, hlt,
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs1, hs2⟩⟩
    have hev : (fun s : ℝ≥0 ↦ f (gridPrevIdx η s)) =ᶠ[𝓝[<] t] fun _ ↦ f (gridPrevIdx η t) :=
      eventually_of_mem hmem fun s hs ↦
        congrArg f (gridPrevIdx_eq_of_mem_Ioc hη hs.1 (hs.2.le.trans hle))
    exact tendsto_const_nhds.congr' hev.symm

private lemma stronglyAdapted_discSwitchState {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    StronglyAdapted (reLDGridFiltration d r η) (discSwitchState η τ₁ τ₂ r β₀) := by
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [show discSwitchState η τ₁ τ₂ r β₀ 0 = fun _ ↦ (0 : Fin 2) from
      funext (discSwitchState_zero η τ₁ τ₂ r β₀)]
    exact stronglyMeasurable_const
  · have hlt := (gridTime_gridPrevIdx_lt hη (pos_iff_ne_zero.mpr ht)).le
    have hm : Measurable[reLDGridFiltration d r η t] (discSwitchState η τ₁ τ₂ r β₀ t) :=
      (measurable_discGridState hη τ₁ τ₂ hr β₀ (gridPrevIdx η t)).mono
        ((reLDGridFiltration d r η).mono hlt) le_rfl
    exact hm.stronglyMeasurable

/-- Under `0 < η` and `0 < r`, `discSwitchState` is strongly predictable relative to
`reLDGridFiltration d r η`. -/
theorem isStronglyPredictable_discSwitchState {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    IsStronglyPredictable (reLDGridFiltration d r η) (discSwitchState η τ₁ τ₂ r β₀) :=
  (stronglyAdapted_discSwitchState hη τ₁ τ₂ hr β₀).isStronglyPredictable_of_isLeftContinuous
    fun ω ↦ isLeftContinuous_gridPrevIdx_const hη
      (fun k ↦ discGridState η τ₁ τ₂ r β₀ k ω)

private lemma stronglyAdapted_discDriftPred {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    StronglyAdapted (reLDGridFiltration d r η) (discDriftPred η τ₁ τ₂ r β₀) := by
  intro t
  have hle : gridTime η (gridPrevIdx η t) ≤ t := by
    by_cases ht : t = 0
    · subst ht; simp
    · exact (gridTime_gridPrevIdx_lt hη (pos_iff_ne_zero.mpr ht)).le
  have hm_beta : Measurable[reLDGridFiltration d r η t]
      (fun ω ↦ discGridBeta η τ₁ τ₂ r β₀ (gridPrevIdx η t) ω) :=
    (measurable_discGridBeta hη τ₁ τ₂ hr β₀ (gridPrevIdx η t)).mono
      ((reLDGridFiltration d r η).mono hle) le_rfl
  rw [show discDriftPred η τ₁ τ₂ r β₀ t =
      fun ω ↦ -(discGridBeta η τ₁ τ₂ r β₀ (gridPrevIdx η t) ω) from funext fun ω ↦ by
        rw [discDriftPred_def, twoChainDrift_harmonicEnergy]]
  exact hm_beta.neg.stronglyMeasurable

/-- Under `0 < η` and `0 < r`, `discDriftPred` is strongly predictable relative to
`reLDGridFiltration d r η`. -/
theorem isStronglyPredictable_discDriftPred {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    IsStronglyPredictable (reLDGridFiltration d r η) (discDriftPred η τ₁ τ₂ r β₀) :=
  (stronglyAdapted_discDriftPred hη τ₁ τ₂ hr β₀).isStronglyPredictable_of_isLeftContinuous
    fun ω ↦ isLeftContinuous_gridPrevIdx_const hη
      (fun k ↦ twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ k ω))

/-- Under `0 < η` and `0 < r`, each diffusion column `discDiffColPred ... j` is strongly
predictable relative to `reLDGridFiltration d r η`. -/
theorem isStronglyPredictable_discDiffColPred {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (j : Fin 2 × Fin d) :
    IsStronglyPredictable (reLDGridFiltration d r η) (discDiffColPred η τ₁ τ₂ r β₀ j) :=
  (continuous_of_discreteTopology (α := Fin 2) (f := fun z ↦ twoChainDiffCol d τ₁ τ₂ z j))
    |>.comp_stronglyMeasurable (isStronglyPredictable_discSwitchState hη τ₁ τ₂ hr β₀)

private lemma memLp_reLDBrownian_sub {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (fun ω : ReLDSpace d ↦ reLDBrownian d j t ω - reLDBrownian d j s ω) 2
      (reLDMeasure d) := by
  have hmp : MeasurePreserving (Prod.fst : ReLDSpace d → MultiWienerSpace (Fin 2 × Fin d))
      (reLDMeasure d) (multiWienerMeasure (Fin 2 × Fin d)) := by
    rw [reLDMeasure_def]; exact measurePreserving_fst
  have h := (memLp_sub_multiWienerCoord j hst 2).comp_measurePreserving hmp
  simpa only [reLDBrownian_def, Function.comp_def, ENNReal.coe_ofNat] using h

/-- Under `0 < η` and `0 < r`, `discGridBeta ... k` belongs to `L²(reLDMeasure d)` for all `k`. -/
theorem memLp_discGridBeta {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) :
    MemLp (discGridBeta η τ₁ τ₂ r β₀ k) 2 (reLDMeasure d) := by
  induction k with
  | zero =>
    rw [show discGridBeta η τ₁ τ₂ r β₀ 0 = fun _ ↦ β₀ from funext (discGridBeta_zero η τ₁ τ₂ r β₀)]
    exact memLp_const β₀
  | succ k ih =>
    have hmain : MemLp (fun ω ↦
        (1 - ((gridTime η (k + 1) : ℝ) - (gridTime η k : ℝ))) •
          discGridBeta η τ₁ τ₂ r β₀ k ω) 2 (reLDMeasure d) :=
      ih.const_smul (1 - ((gridTime η (k + 1) : ℝ) - (gridTime η k : ℝ)))
    have hterm (j : Fin 2 × Fin d) : MemLp (fun ω ↦
        (reLDBrownian d j (gridTime η (k + 1)) ω - reLDBrownian d j (gridTime η k) ω) •
          twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j) 2 (reLDMeasure d) := by
      let M : ℝ := max ‖twoChainDiffCol d τ₁ τ₂ 0 j‖ ‖twoChainDiffCol d τ₁ τ₂ 1 j‖
      have hW_lp := (memLp_reLDBrownian_sub j (monotone_gridTime hη.le (Nat.le_succ k))).const_mul M
      have hterm_m : Measurable (fun ω : ReLDSpace d ↦
          (reLDBrownian d j (gridTime η (k + 1)) ω - reLDBrownian d j (gridTime η k) ω) •
            twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j) := by
        have hW1 := ((isFilteredIndepPreBrownian_reLDGrid d r η).2.2.1 j (gridTime η (k + 1))).mono
          ((reLDGridFiltration d r η).le _) le_rfl
        have hW0 := ((isFilteredIndepPreBrownian_reLDGrid d r η).2.2.1 j (gridTime η k)).mono
          ((reLDGridFiltration d r η).le _) le_rfl
        have hz := (measurable_discGridState hη τ₁ τ₂ hr β₀ k).mono
          ((reLDGridFiltration d r η).le _) le_rfl
        exact (hW1.sub hW0).smul
          ((measurable_of_countable (f := fun z : Fin 2 ↦ twoChainDiffCol d τ₁ τ₂ z j)).comp hz)
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
      refine hW_lp.mono hterm_m.stronglyMeasurable.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hM0, mul_comm M]
      exact mul_le_mul_of_nonneg_left (by
        generalize discGridState η τ₁ τ₂ r β₀ k ω = z
        fin_cases z
        · exact le_max_left _ _
        · exact le_max_right _ _) (abs_nonneg _)
    have hsum_lp := memLp_finsetSum Finset.univ fun j _ ↦ hterm j
    have heq : discGridBeta η τ₁ τ₂ r β₀ (k + 1) =
        (fun ω ↦ (1 - ((gridTime η (k + 1) : ℝ) - (gridTime η k : ℝ))) •
          discGridBeta η τ₁ τ₂ r β₀ k ω) +
        fun ω ↦ ∑ j : Fin 2 × Fin d,
          (reLDBrownian d j (gridTime η (k + 1)) ω - reLDBrownian d j (gridTime η k) ω) •
            twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j := by
      ext ω i
      rw [discGridBeta_succ, twoChainDrift_harmonicEnergy]
      simp [sub_smul, one_smul]
      ring
    rw [heq]
    exact hmain.add hsum_lp

/-- Each coordinate of `discDiffColPred` is `BrownianIntegrable` under `reLDGridFiltration d r η`
and `reLDMeasure d` when `0 < η` and `0 < r`. -/
theorem brownianIntegrable_discDiffColPred {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (j i : Fin 2 × Fin d) :
    BrownianIntegrable (reLDGridFiltration d r η) (reLDMeasure d)
      (fun t ω ↦ (discDiffColPred η τ₁ τ₂ r β₀ j t ω).ofLp i) := by
  have hpred : IsStronglyPredictable (reLDGridFiltration d r η)
      (fun t ω ↦ (discDiffColPred η τ₁ τ₂ r β₀ j t ω).ofLp i) :=
    (isStronglyPredictable_euclidean_iff.mp
      (isStronglyPredictable_discDiffColPred hη τ₁ τ₂ hr β₀ j)) i
  refine brownianIntegrable_of_bound hpred (K := |Real.sqrt (2 * τ₁)| + |Real.sqrt (2 * τ₂)|)
    fun t ω ↦ ?_
  rw [discDiffColPred_def, twoChainDiffCol_apply]
  split_ifs
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · simp only [abs_zero]
    positivity

private lemma brownianIntegrable_discDriftPred {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (i : Fin 2 × Fin d) :
    BrownianIntegrable (reLDGridFiltration d r η) (reLDMeasure d)
      (fun t ω ↦ (discDriftPred η τ₁ τ₂ r β₀ t ω).ofLp i) := by
  have hpred : IsStronglyPredictable (reLDGridFiltration d r η)
      (fun t ω ↦ (discDriftPred η τ₁ τ₂ r β₀ t ω).ofLp i) :=
    (isStronglyPredictable_euclidean_iff.mp
      (isStronglyPredictable_discDriftPred hη τ₁ τ₂ hr β₀)) i
  refine ⟨hpred, fun T ↦ ?_⟩
  let N := gridPrevIdx η T + 1
  let dom : ReLDSpace d → ℝ := fun ω ↦ ∑ m ∈ Finset.range N, ‖discGridBeta η τ₁ τ₂ r β₀ m ω‖
  have hdom_lp : MemLp dom 2 (reLDMeasure d) :=
    memLp_finsetSum (Finset.range N) fun m _ ↦ (memLp_discGridBeta hη τ₁ τ₂ hr β₀ m).norm
  have hdom_prod : MemLp (fun p : ℝ≥0 × ReLDSpace d ↦ dom p.2) 2
      (((volume.restrict (Set.Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod (reLDMeasure d)) :=
    hdom_lp.comp_snd _
  have hnull : (((volume.restrict (Set.Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod
      (reLDMeasure d)) ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set (ReLDSpace d))) = 0 := by
    rw [Measure.prod_prod, NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, timeMeasure_def,
      Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty,
      zero_mul]
  refine hdom_prod.mono
    ((hpred.mono (reLDGridFiltration d r η).predictable_le_prod).aestronglyMeasurable)
    ?_
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  have hpIoc : p.1 ∈ Set.Ioc 0 T := by simpa using hp
  have hidx : gridPrevIdx η p.1 < N := Nat.lt_succ_of_le (monotone_gridPrevIdx hη hpIoc.2)
  have hle_norm : ‖(discDriftPred η τ₁ τ₂ r β₀ p.1 p.2).ofLp i‖ ≤
      ‖discGridBeta η τ₁ τ₂ r β₀ (gridPrevIdx η p.1) p.2‖ := by
    rw [discDriftPred_def, twoChainDrift_harmonicEnergy, PiLp.neg_apply, norm_neg,
      Real.norm_eq_abs]
    have hsq : |(discGridBeta η τ₁ τ₂ r β₀ (gridPrevIdx η p.1) p.2).ofLp i| ^ 2 ≤
        ‖discGridBeta η τ₁ τ₂ r β₀ (gridPrevIdx η p.1) p.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Real.norm_eq_abs] using
        Finset.single_le_sum (f := fun j ↦
            |(discGridBeta η τ₁ τ₂ r β₀ (gridPrevIdx η p.1) p.2).ofLp j| ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    simpa only [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt hsq
  have hle_sum : ‖discGridBeta η τ₁ τ₂ r β₀ (gridPrevIdx η p.1) p.2‖ ≤ dom p.2 :=
    Finset.single_le_sum (fun m _ ↦ norm_nonneg (discGridBeta η τ₁ τ₂ r β₀ m p.2))
      (Finset.mem_range.mpr hidx)
  dsimp only [Function.uncurry]
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact hle_norm.trans hle_sum

/-- Under `0 < η` and `0 < r`, the continuous-time Euler interpolation `discSwitchingBeta` is a
vector $L^2$ multi-Brownian Itô process relative to `reLDGridFiltration d r η`,
`reLDBrownian d`, and `reLDMeasure d`. -/
theorem isVectorMultiItoProcess_discSwitchingBeta {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    IsVectorMultiItoProcess (reLDGridFiltration d r η) (reLDBrownian d) (reLDMeasure d)
      (fun j ↦ (isFilteredIndepPreBrownian_reLDGrid d r η).coord_isFilteredPreBrownianReal j)
      (discSwitchingBeta η τ₁ τ₂ r β₀) (fun _ ↦ β₀)
      (discDriftPred η τ₁ τ₂ r β₀) (discDiffColPred η τ₁ τ₂ r β₀) := by
  let P := reLDMeasure d
  let ℱ := reLDGridFiltration d r η
  let hW := fun j ↦ (isFilteredIndepPreBrownian_reLDGrid d r η).coord_isFilteredPreBrownianReal j
  have hW_cont (j : Fin 2 × Fin d) : ∀ᵐ ω ∂P, Continuous (fun t ↦ reLDBrownian d j t ω) :=
    .of_forall (continuous_reLDBrownian d j)
  have hX_adapt : StronglyAdapted ℱ (discSwitchingBeta η τ₁ τ₂ r β₀) := by
    intro t
    let k := gridFloorIdx η t
    have hle : gridTime η k ≤ t := gridTime_gridFloorIdx_le hη t
    have hβ_m : Measurable[ℱ t] (fun ω ↦ discGridBeta η τ₁ τ₂ r β₀ k ω) :=
      (measurable_discGridBeta hη τ₁ τ₂ hr β₀ k).mono (ℱ.mono hle) le_rfl
    have hz_m : Measurable[ℱ t] (fun ω ↦ discGridState η τ₁ τ₂ r β₀ k ω) :=
      (measurable_discGridState hη τ₁ τ₂ hr β₀ k).mono (ℱ.mono hle) le_rfl
    have hW_m (j : Fin 2 × Fin d) (s : ℝ≥0) (hs : s ≤ t) : Measurable[ℱ t] (reLDBrownian d j s) :=
      ((isFilteredIndepPreBrownian_reLDGrid d r η).2.2.1 j s).mono (ℱ.mono hs) le_rfl
    have hm : Measurable[ℱ t] (discSwitchingBeta η τ₁ τ₂ r β₀ t) := by
      let _ : MeasurableSpace (ReLDSpace d) := ℱ t
      rw [show discSwitchingBeta η τ₁ τ₂ r β₀ t = fun ω ↦
          discGridBeta η τ₁ τ₂ r β₀ k ω +
            ((t : ℝ) - (gridTime η k : ℝ)) •
              twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ k ω) +
            ∑ j : Fin 2 × Fin d,
              (reLDBrownian d j t ω - reLDBrownian d j (gridTime η k) ω) •
                twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j from
          funext (discSwitchingBeta_def η τ₁ τ₂ r β₀ t)]
      have hdr_m : Measurable[ℱ t]
          (fun ω ↦ ((t : ℝ) - (gridTime η k : ℝ)) •
            twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ k ω)) := by
        simp_rw [twoChainDrift_harmonicEnergy]
        exact (measurable_const (a := (t : ℝ) - (gridTime η k : ℝ))).smul hβ_m.neg
      have hdf_m (j : Fin 2 × Fin d) : Measurable[ℱ t]
          (fun ω ↦ (reLDBrownian d j t ω - reLDBrownian d j (gridTime η k) ω) •
            twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j) :=
        ((hW_m j t le_rfl).sub (hW_m j (gridTime η k) hle)).smul
          ((measurable_of_countable (f := fun z : Fin 2 ↦ twoChainDiffCol d τ₁ τ₂ z j)).comp hz_m)
      exact (hβ_m.add hdr_m).add (Finset.measurable_fun_sum Finset.univ fun j _ ↦ hdf_m j)
    exact hm.stronglyMeasurable
  have hX_pred : IsStronglyPredictable ℱ (discSwitchingBeta η τ₁ τ₂ r β₀) :=
    hX_adapt.isStronglyPredictable_of_continuous (continuous_discSwitchingBeta hη τ₁ τ₂ r β₀)
  have hX_lp (t : ℝ≥0) : MemLp (discSwitchingBeta η τ₁ τ₂ r β₀ t) 2 P := by
    let k := gridFloorIdx η t
    have hle : gridTime η k ≤ t := gridTime_gridFloorIdx_le hη t
    have hmain : MemLp (fun ω ↦ (1 - ((t : ℝ) - (gridTime η k : ℝ))) •
        discGridBeta η τ₁ τ₂ r β₀ k ω) 2 P :=
      (memLp_discGridBeta hη τ₁ τ₂ hr β₀ k).const_smul (1 - ((t : ℝ) - (gridTime η k : ℝ)))
    have hterm (j : Fin 2 × Fin d) : MemLp (fun ω ↦
        (reLDBrownian d j t ω - reLDBrownian d j (gridTime η k) ω) •
          twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j) 2 P := by
      let M : ℝ := max ‖twoChainDiffCol d τ₁ τ₂ 0 j‖ ‖twoChainDiffCol d τ₁ τ₂ 1 j‖
      have hW_lp := (memLp_reLDBrownian_sub j hle).const_mul M
      have hterm_m : Measurable (fun ω : ReLDSpace d ↦
          (reLDBrownian d j t ω - reLDBrownian d j (gridTime η k) ω) •
            twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j) := by
        have h1 := ((isFilteredIndepPreBrownian_reLDGrid d r η).2.2.1 j t).mono (ℱ.le t) le_rfl
        have h0 := ((isFilteredIndepPreBrownian_reLDGrid d r η).2.2.1 j (gridTime η k)).mono
          (ℱ.le _) le_rfl
        have hz := (measurable_discGridState hη τ₁ τ₂ hr β₀ k).mono (ℱ.le _) le_rfl
        exact (h1.sub h0).smul
          ((measurable_of_countable (f := fun z : Fin 2 ↦ twoChainDiffCol d τ₁ τ₂ z j)).comp hz)
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
      refine hW_lp.mono hterm_m.stronglyMeasurable.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hM0, mul_comm M]
      exact mul_le_mul_of_nonneg_left (by
        generalize discGridState η τ₁ τ₂ r β₀ k ω = z
        fin_cases z
        · exact le_max_left _ _
        · exact le_max_right _ _) (abs_nonneg _)
    have heq : discSwitchingBeta η τ₁ τ₂ r β₀ t =
        (fun ω ↦ (1 - ((t : ℝ) - (gridTime η k : ℝ))) • discGridBeta η τ₁ τ₂ r β₀ k ω) +
        fun ω ↦ ∑ j : Fin 2 × Fin d,
          (reLDBrownian d j t ω - reLDBrownian d j (gridTime η k) ω) •
            twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j := by
      ext ω i
      rw [discSwitchingBeta_def]
      dsimp only [k]
      rw [twoChainDrift_harmonicEnergy]
      simp [sub_smul, one_smul]
      ring
    rw [heq]
    exact hmain.add (memLp_finsetSum Finset.univ fun j _ ↦ hterm j)
  rw [isVectorMultiItoProcess_iff]
  intro i
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const _, (isStronglyPredictable_euclidean_iff.mp
      hX_pred) i,
    .of_forall fun ω ↦ ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
      (continuous_discSwitchingBeta hη τ₁ τ₂ r β₀ ω),
    fun t ↦ (memLp_two_euclidean_iff.mp (hX_lp t)) i,
    brownianIntegrable_discDriftPred hη τ₁ τ₂ hr β₀ i,
    fun j ↦ brownianIntegrable_discDiffColPred hη τ₁ τ₂ hr β₀ j i,
    fun t ↦ ?_⟩
  let N := gridFloorIdx η t
  let τ : ℕ → ℝ≥0 := fun m ↦ min (gridTime η m) t
  have hτ_mono : MonotoneOn τ (Set.Iic (N + 1)) :=
    (monotone_gridTime hη.le).monotoneOn _ |>.min monotoneOn_const
  have hτ_zero : τ 0 = 0 := by simp [τ]
  have hτ_end : τ (N + 1) = t := min_eq_right (lt_gridTime_gridFloorIdx_succ hη t).le
  have hτ_le_t (m : ℕ) : τ m ≤ t := min_le_right _ _
  have hτ_eq {m : ℕ} (hm : m ≤ N) : τ m = gridTime η m :=
    min_eq_left ((monotone_gridTime hη.le hm).trans (gridTime_gridFloorIdx_le hη t))
  have hprev_eq {m : ℕ} (hm : m ≤ N) {s : ℝ≥0} (hs : s ∈ Set.Ioc (τ m) (τ (m + 1))) :
      gridPrevIdx η s = m := by
    refine gridPrevIdx_eq_of_mem_Ioc hη ?_ ?_
    · rw [← hτ_eq hm]; exact hs.1
    · exact hs.2.trans (min_le_left _ _)
  have hsub_cov : ∀ n ≤ N + 1,
      Set.Ioc 0 (τ n) ⊆ ⋃ m ∈ Finset.range n, Set.Ioc (τ m) (τ (m + 1)) := by
    intro n hn s hs
    induction n with
    | zero => simp [hτ_zero] at hs
    | succ k ihk =>
      rcases le_or_gt s (τ k) with hsk | hsk
      · obtain ⟨m, hm, hsm⟩ := Set.mem_iUnion₂.mp (ihk (Nat.le_of_lt hn) ⟨hs.1, hsk⟩)
        exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)), hsm⟩
      · exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ⟨hsk, hs.2⟩⟩
  have hdrift_int (ω : ReLDSpace d) :
      ∫ s in Set.Ioc 0 t, (discDriftPred η τ₁ τ₂ r β₀ s ω).ofLp i ∂nnvolume =
        ∑ m ∈ Finset.range (N + 1),
          ((τ (m + 1) : ℝ) - (τ m : ℝ)) *
            (twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ m ω)).ofLp i := by
    have hrec : ∀ n ≤ N + 1,
        ∫ s in Set.Ioc 0 (τ n), (discDriftPred η τ₁ τ₂ r β₀ s ω).ofLp i ∂nnvolume =
          ∑ m ∈ Finset.range n,
            ((τ (m + 1) : ℝ) - (τ m : ℝ)) *
              (twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ m ω)).ofLp i := by
      intro n hn
      induction n with
      | zero => simp [hτ_zero]
      | succ n ih =>
        have hnN : n ≤ N := Nat.le_of_lt_succ hn
        have hmono_n : τ n ≤ τ (n + 1) :=
          hτ_mono (Set.mem_Iic.mpr (Nat.le_trans hnN (Nat.le_succ N))) (Set.mem_Iic.mpr hn)
            (Nat.le_succ n)
        have hzero_n : (0 : ℝ≥0) ≤ τ n := bot_le
        have hunion : Set.Ioc 0 (τ (n + 1)) = Set.Ioc 0 (τ n) ∪ Set.Ioc (τ n) (τ (n + 1)) :=
          (Set.Ioc_union_Ioc_eq_Ioc hzero_n hmono_n).symm
        have hdisj : Disjoint (Set.Ioc 0 (τ n)) (Set.Ioc (τ n) (τ (n + 1))) :=
          Set.Ioc_disjoint_Ioc_of_le le_rfl
        have hcongr : Set.EqOn (fun s ↦ (discDriftPred η τ₁ τ₂ r β₀ s ω).ofLp i)
            (fun _ ↦ (twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ n ω)).ofLp i)
            (Set.Ioc (τ n) (τ (n + 1))) := fun s hs ↦ by
          dsimp only; rw [discDriftPred_def, hprev_eq hnN hs]
        have hint2 : IntegrableOn (fun s ↦ (discDriftPred η τ₁ τ₂ r β₀ s ω).ofLp i)
            (Set.Ioc (τ n) (τ (n + 1))) nnvolume := by
          refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
          exact integrableOn_const
            (C := (twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ n ω)).ofLp i)
            (hs := (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
        have hint1 : IntegrableOn (fun s ↦ (discDriftPred η τ₁ τ₂ r β₀ s ω).ofLp i)
            (Set.Ioc 0 (τ n)) nnvolume := by
          have hs_le : ∀ m ∈ Finset.range n,
              IntegrableOn (fun s ↦ (discDriftPred η τ₁ τ₂ r β₀ s ω).ofLp i)
                (Set.Ioc (τ m) (τ (m + 1))) nnvolume := fun m hm ↦ by
            have hm_lt : m < n := Finset.mem_range.mp hm
            refine IntegrableOn.congr_fun
              (integrableOn_const
                (C := (twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ m ω)).ofLp i)
                (hs := (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)))
              (fun s hs ↦ by
                dsimp only; rw [discDriftPred_def, hprev_eq (Nat.le_of_lt (hm_lt.trans_le hnN)) hs])
              measurableSet_Ioc
          exact (integrableOn_finset_iUnion.mpr hs_le).mono_set
            (hsub_cov n (Nat.le_trans hnN (Nat.le_succ N)))
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2, ih (Nat.le_of_lt hn),
          setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
          Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hmono_n,
          Finset.sum_range_succ]
    simpa only [hτ_end] using hrec (N + 1) le_rfl
  let a : (Fin 2 × Fin d) → ℕ → ReLDSpace d → ℝ := fun j m ω ↦
    (twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ m ω) j).ofLp i
  have ha_m (j : Fin 2 × Fin d) (m : ℕ) (hm : m < N + 1) :
      StronglyMeasurable[ℱ (τ m)] (a j m) := by
    rw [hτ_eq (Nat.lt_succ_iff.mp hm)]
    exact ((measurable_of_countable
      (f := fun z : Fin 2 ↦ (twoChainDiffCol d τ₁ τ₂ z j).ofLp i)).comp
      (measurable_discGridState hη τ₁ τ₂ hr β₀ m)).stronglyMeasurable
  have ha_lp (j : Fin 2 × Fin d) (m : ℕ) (hm : m < N + 1) : MemLp (a j m) 2 P := by
    have ha_amb : Measurable (a j m) :=
      ((ha_m j m hm).measurable).mono (ℱ.le _) le_rfl
    refine MemLp.of_bound ha_amb.stronglyMeasurable.aestronglyMeasurable
      (|Real.sqrt (2 * τ₁)| + |Real.sqrt (2 * τ₂)|) (.of_forall fun ω ↦ ?_)
    dsimp only [a]; rw [Real.norm_eq_abs, twoChainDiffCol_apply]
    split_ifs
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · simp only [abs_zero]
      positivity
  have hito_eq (j : Fin 2 × Fin d) :
      (hW j).itoIntegral (fun s ω' ↦ (discDiffColPred η τ₁ τ₂ r β₀ j s ω').ofLp i) t =ᵐ[P]
        simpleGains τ (N + 1) (a j) (reLDBrownian d j) t := by
    have hdiff_j := brownianIntegrable_discDiffColPred hη τ₁ τ₂ hr β₀ j i
    have hcut := ((hW j).itoIntegral_indicator_Iic_indist (hW_cont j) hdiff_j t).ae_eq_eval t
    simp only [min_self] at hcut
    have heq_tm : ∀ T : ℝ≥0,
        Function.uncurry (fun s ω ↦
            if s ≤ t then (discDiffColPred η τ₁ τ₂ r β₀ j s ω).ofLp i else 0) =ᵐ[
              (timeMeasure T).prod P]
          Function.uncurry (simpleHolding τ (N + 1) (a j)) := by
      intro T
      have hnull : ((timeMeasure T).prod P)
          ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set (ReLDSpace d))) = 0 := by
        rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
          Set.compl_inter_self, measure_empty, zero_mul]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hp
      have hsIoc : s ∈ Set.Ioc 0 T := by simpa using hp
      dsimp only [Function.uncurry]
      by_cases hst : s ≤ t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hst h]
        let m := gridPrevIdx η s
        have hm_lt : m < N + 1 := by
          by_contra hnot
          have hge : N + 1 ≤ m := not_lt.mp hnot
          have hlt_s : gridTime η (N + 1) < s :=
            (monotone_gridTime hη.le hge).trans_lt (gridTime_gridPrevIdx_lt hη hsIoc.1)
          exact absurd (hlt_s.trans_le (hst.trans (lt_gridTime_gridFloorIdx_succ hη t).le))
            (lt_irrefl _)
        have hsm : s ∈ Set.Ioc (τ m) (τ (m + 1)) := by
          refine ⟨?_, le_min (le_gridTime_gridPrevIdx_succ hη hsIoc.1) hst⟩
          rw [hτ_eq (Nat.lt_succ_iff.mp hm_lt)]
          exact gridTime_gridPrevIdx_lt hη hsIoc.1
        rw [simpleHolding_of_mem_Ioc hτ_mono hm_lt hsm ω]
        rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst]
        have hnot : s ∉ Set.Ioc (τ 0) (τ (N + 1)) := by
          rw [hτ_zero, hτ_end]; exact fun h ↦ hst h.2
        exact (simpleHolding_of_notMem_Ioc hτ_mono hnot ω).symm
    have hcongr := ((hW j).itoIntegral_congr_indist (hW_cont j) (hdiff_j.ite_le_const t)
      (isStronglyPredictable_simpleHolding (ha_m j)) heq_tm).ae_eq_eval t
    have hsimp := ((hW j).itoIntegral_simpleHolding_indist (hW_cont j) hτ_mono (ha_m j)
      (ha_lp j)).ae_eq_eval t
    filter_upwards [hcut, hcongr, hsimp] with ω h1 h2 h3
    exact h1.symm.trans (h2.trans h3)
  filter_upwards [ae_all_iff.mpr hito_eq] with ω hito
  have htel : ∀ n ≤ N,
      discGridBeta η τ₁ τ₂ r β₀ n ω =
        β₀ +
          ∑ m ∈ Finset.range n, ((τ (m + 1) : ℝ) - (τ m : ℝ)) •
            twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ m ω) +
          ∑ m ∈ Finset.range n, ∑ j : Fin 2 × Fin d,
            (reLDBrownian d j (τ (m + 1)) ω - reLDBrownian d j (τ m) ω) •
              twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ m ω) j := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [discGridBeta_succ, ← hτ_eq (Nat.le_of_lt hn), ← hτ_eq hn]
      nth_rw 1 [ih (Nat.le_of_lt hn)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      abel
  have hfinal : discSwitchingBeta η τ₁ τ₂ r β₀ t ω =
      β₀ +
        ∑ m ∈ Finset.range (N + 1), ((τ (m + 1) : ℝ) - (τ m : ℝ)) •
          twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ m ω) +
        ∑ m ∈ Finset.range (N + 1), ∑ j : Fin 2 × Fin d,
          (reLDBrownian d j (τ (m + 1)) ω - reLDBrownian d j (τ m) ω) •
            twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ m ω) j := by
    have hτN : gridTime η N = τ N := (hτ_eq le_rfl).symm
    have hτN1 : t = τ (N + 1) := hτ_end.symm
    calc discSwitchingBeta η τ₁ τ₂ r β₀ t ω
        = discGridBeta η τ₁ τ₂ r β₀ N ω +
            ((t : ℝ) - (gridTime η N : ℝ)) •
              twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ N ω) +
            ∑ j : Fin 2 × Fin d,
              (reLDBrownian d j t ω - reLDBrownian d j (gridTime η N) ω) •
                twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ N ω) j :=
          discSwitchingBeta_def η τ₁ τ₂ r β₀ t ω
      _ = (β₀ +
            ∑ m ∈ Finset.range N, ((τ (m + 1) : ℝ) - (τ m : ℝ)) •
              twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ m ω) +
            ∑ m ∈ Finset.range N, ∑ j : Fin 2 × Fin d,
              (reLDBrownian d j (τ (m + 1)) ω - reLDBrownian d j (τ m) ω) •
                twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ m ω) j) +
            ((τ (N + 1) : ℝ) - (τ N : ℝ)) •
              twoChainDrift (harmonicEnergy d) (discGridBeta η τ₁ τ₂ r β₀ N ω) +
            ∑ j : Fin 2 × Fin d,
              (reLDBrownian d j (τ (N + 1)) ω - reLDBrownian d j (τ N) ω) •
                twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ N ω) j := by
          rw [htel N le_rfl, hτN, ← hτN1]
      _ = _ := by rw [Finset.sum_range_succ, Finset.sum_range_succ]; abel
  have hsum_comm :
      (∑ m ∈ Finset.range (N + 1), ∑ j : Fin 2 × Fin d,
        (reLDBrownian d j (τ (m + 1)) ω - reLDBrownian d j (τ m) ω) *
          (twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ m ω) j).ofLp i) =
      ∑ j : Fin 2 × Fin d, (hW j).itoIntegral
        (fun s ω' ↦ (discDiffColPred η τ₁ τ₂ r β₀ j s ω').ofLp i) t ω := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hito j, simpleGains_def]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : m + 1 ≤ N + 1 := Finset.mem_range.mp hm
    have hm0 : m ≤ N + 1 := Nat.le_of_lt (Finset.mem_range.mp hm)
    rw [min_eq_left (hτ_le_t (m + 1)), min_eq_left (hτ_le_t m)]
    dsimp only [a]; ring
  rw [hfinal, hdrift_int ω]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hsum_comm]

/-- On every compact horizon `[0, T]`, the running supremum norm of `discSwitchingBeta` belongs
to `L²(reLDMeasure d)` when `0 < η` and `0 < r`. -/
theorem memLp_sSup_norm_discSwitchingBeta {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (T : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun t ↦ ‖discSwitchingBeta η τ₁ τ₂ r β₀ t ω‖) '' Set.Icc 0 T)) 2
      (reLDMeasure d) :=
  (isVectorMultiItoProcess_discSwitchingBeta hη τ₁ τ₂ hr β₀).memLp_sSup_norm_Icc
    (fun j ↦ .of_forall (continuous_reLDBrownian d j)) T

end SemiDiscreteInterpolation

/-! ### 3. Constant-State Coordinate Formula -/

section ConstantStateFormula

/-- One-step coordinate expansion of `discGridBeta` for `0 ≤ η`. -/
theorem discGridBeta_coord_succ {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) (ω : ReLDSpace d)
    (i : Fin 2 × Fin d) :
    (discGridBeta η τ₁ τ₂ r β₀ (k + 1) ω).ofLp i =
      (1 - η) * (discGridBeta η τ₁ τ₂ r β₀ k ω).ofLp i +
        (twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) i).ofLp i *
          (reLDBrownian d i (gridTime η (k + 1)) ω -
            reLDBrownian d i (gridTime η k) ω) := by
  rw [discGridBeta_succ, twoChainDrift_harmonicEnergy, gridTime_succ hη k]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    PiLp.neg_apply, smul_eq_mul]
  have hsum : (∑ j : Fin 2 × Fin d,
      (reLDBrownian d j (gridTime η (k + 1)) ω - reLDBrownian d j (gridTime η k) ω) *
        (twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) j).ofLp i) =
      (reLDBrownian d i (gridTime η (k + 1)) ω - reLDBrownian d i (gridTime η k) ω) *
        (twoChainDiffCol d τ₁ τ₂ (discGridState η τ₁ τ₂ r β₀ k ω) i).ofLp i := by
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [twoChainDiffCol_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, mul_zero]
  rw [hsum]
  ring

/-- Closed-form coordinate expansion of `discGridBeta` over any discrete interval `[k₀, K]` on
which `discGridState` remains constant at `z`. -/
theorem discGridBeta_coord_constState {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) {k₀ K : ℕ} (hk : k₀ ≤ K)
    {ω : ReLDSpace d} {z : Fin 2}
    (hconst : ∀ k, k₀ ≤ k → k < K → discGridState η τ₁ τ₂ r β₀ k ω = z)
    (i : Fin 2 × Fin d) :
    (discGridBeta η τ₁ τ₂ r β₀ K ω).ofLp i =
      (1 - η) ^ (K - k₀) * (discGridBeta η τ₁ τ₂ r β₀ k₀ ω).ofLp i +
        (twoChainDiffCol d τ₁ τ₂ z i).ofLp i *
          ∑ m ∈ Finset.range (K - k₀),
            (1 - η) ^ (K - k₀ - 1 - m) *
              (reLDBrownian d i (gridTime η (k₀ + m + 1)) ω -
                reLDBrownian d i (gridTime η (k₀ + m)) ω) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  simp only [Nat.add_sub_cancel_left]
  induction n with
  | zero => simp
  | succ n ih =>
    have hconst' : ∀ k, k₀ ≤ k → k < k₀ + n → discGridState η τ₁ τ₂ r β₀ k ω = z :=
      fun k hk1 hk2 ↦ hconst k hk1 (Nat.lt_succ_of_lt hk2)
    have hz_last : discGridState η τ₁ τ₂ r β₀ (k₀ + n) ω = z :=
      hconst (k₀ + n) (Nat.le_add_right k₀ n) (Nat.lt_succ_self (k₀ + n))
    rw [← Nat.add_assoc, discGridBeta_coord_succ hη, hz_last, ih hconst', Finset.sum_range_succ]
    have hsum_shift :
        (1 - η) *
            ∑ m ∈ Finset.range n,
              (1 - η) ^ (n - 1 - m) *
                (reLDBrownian d i (gridTime η (k₀ + m + 1)) ω -
                  reLDBrownian d i (gridTime η (k₀ + m)) ω) =
          ∑ m ∈ Finset.range n,
            (1 - η) ^ (n + 1 - 1 - m) *
              (reLDBrownian d i (gridTime η (k₀ + m + 1)) ω -
                reLDBrownian d i (gridTime η (k₀ + m)) ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hexp : n + 1 - 1 - m = (n - 1 - m) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    have hpow_last : n + 1 - 1 - n = 0 := by omega
    rw [mul_add, ← mul_assoc, ← pow_succ', mul_left_comm (1 - η), hsum_shift, hpow_last, pow_zero,
      one_mul]
    ring

end ConstantStateFormula

end

end

end Papers.arxiv_2107_06330
