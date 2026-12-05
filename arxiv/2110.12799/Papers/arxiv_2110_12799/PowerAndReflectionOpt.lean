module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Qingqing Wu, Chau Yuen,
   "Scalable Channel Estimation and Reflection Optimization for Reconfigurable Intelligent
   Surface-Enhanced OFDM Systems", arXiv:2110.12799 (v1), https://arxiv.org/abs/2110.12799.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ParallelGaussianWaterfilling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2110_12799.SystemModel

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Transmit Power Allocation, RIS Reflection Selection, Complexity, and Effective Rate

This module formalizes the transmit power allocation at the access point (AP), passive reflection
selection at the reconfigurable intelligent surface (RIS), computational complexity comparison, and
system-level effective achievable rate, Rician line-of-sight (LoS) proportion, and path-loss
parameterizations for RIS-enhanced orthogonal frequency division multiplexing (OFDM) systems
(`arXiv:2110.12799v1`, Sections III-B, III-C, IV-A, and V).

## Main declarations

* **Transmit power allocation at the AP**:
  - `slotWaterfillThreshold`, `slotWaterfillPower`, `slotWaterfillThreshold_def`,
    `slotWaterfillPower_def`, `slotWaterfillPower_apply`, `slotWaterfillPower_nonneg`,
    `sum_slotWaterfillPower_le`, `isFeasiblePower_slotWaterfillPower`, `sum_slotWaterfillPower_eq`,
    `slotWaterfillPower_eq_max`, `slotWaterfillPower_eq_zero_of_gain_zero`,
    `achievableRate_le_slotWaterfill`, `eq_slotWaterfillPower_of_isMax`: water-filling cut-off
    threshold, optimal subcarrier power allocation, feasibility, closed-form max expression, global
    rate optimality, and uniqueness on positive-gain subcarriers.
  - `channelSubcarrierGain`, `channelAchievableRate`, `channelWaterfillThreshold`,
    `channelWaterfillPower`, `slotExpectedRate`, `channelAchievableRate_le_waterfill`,
    `slotExpectedRate_eq_achievableRate_of_exact`: estimated-channel counterparts and exact-CSI
    specialization.
* **Reflection optimization at the RIS**:
  - `optimalSlotIndex`, `le_optimalSlotIndex`, `proposedReflectionOpt`, `proposedPowerOpt`,
    `isUnitModulus_proposedReflectionOpt`, `isFeasiblePower_proposedPowerOpt`,
    `isJointFeasible_proposedOpt`, `proposedOpt_isMax_trainingSet`, `proposedOpt_monotone_prefix`,
    `optimalSlotIndex_eq_zero_of_one`, `proposedReflectionOpt_eq_zero_of_one`: candidate training
    slot selection, joint feasibility, training-set optimality, prefix monotonicity across slot
    counts, and degeneration to random phase shift at a single training slot.
* **Computational complexity analysis**:
  - `convChannelEstComplexity`, `propChannelEstComplexity`, `aoReflectionOptComplexity`,
    `propReflectionOptComplexity`, `propChannelEstComplexity_le_conv_iff`,
    `propChannelEstComplexity_lt_conv_iff`, `propReflectionOptComplexity_lt_ao`,
    `section5_complexity_benchmark`: multiplication counts for channel estimation and reflection
    optimization, strict complexity reduction over alternating optimization (AO), and exact
    benchmark values.
* **System parameters and effective achievable rate**:
  - `effectiveAchievableRate`, `effectiveAchievableRate_nonneg`,
    `effectiveAchievableRate_eq_zero_of_eq`, `effectiveAchievableRate_antitone_overhead`,
    `effectiveAchievableRate_mono_coherenceTime`,
    `effectiveAchievableRate_prop_gt_ao_at_ao_threshold`: overhead-adjusted effective achievable
    rate, monotonicity properties, and strict advantage at the AO training threshold.
  - `ricianLosProportion`, `ricianLosProportion_nonneg`, `ricianLosProportion_le_one`,
    `ricianLosProportion_of_one`, `tendsto_ricianLosProportion_atTop`, `pathLoss`, `pathLoss_pos`,
    `pathLoss_antitone_distance`: multi-path Rician LoS proportion and distance-dependent path loss.

## Source correspondence

* `bare_jrnl_comsoc.tex` (`arXiv:2110.12799v1`):
  - Section III-B (``, Eqs. (5)–(7), ``): `slotWaterfillThreshold`,
    `slotWaterfillPower`, `slotWaterfillPower_eq_max`, `achievableRate_le_slotWaterfill`,
    `eq_slotWaterfillPower_of_isMax`, `channelSubcarrierGain`, `channelAchievableRate`,
    `channelWaterfillThreshold`, `channelWaterfillPower`, `slotExpectedRate`,
    `channelAchievableRate_le_waterfill`, `slotExpectedRate_eq_achievableRate_of_exact`.
  - Section III-C (``, Eq. (8), Fig. 2): `optimalSlotIndex`,
    `le_optimalSlotIndex`, `proposedReflectionOpt`, `proposedPowerOpt`,
    `isUnitModulus_proposedReflectionOpt`, `isFeasiblePower_proposedPowerOpt`,
    `isJointFeasible_proposedOpt`, `proposedOpt_isMax_trainingSet`, `proposedOpt_monotone_prefix`,
    `optimalSlotIndex_eq_zero_of_one`, `proposedReflectionOpt_eq_zero_of_one`.
  - Section IV-A (Fig. 4(b)): `convChannelEstComplexity`, `propChannelEstComplexity`,
    `aoReflectionOptComplexity`, `propReflectionOptComplexity`,
    `propChannelEstComplexity_le_conv_iff`, `propChannelEstComplexity_lt_conv_iff`,
    `propReflectionOptComplexity_lt_ao`, `section5_complexity_benchmark`.
  - Section V (``, Fig. 4(a)): `effectiveAchievableRate`,
    `effectiveAchievableRate_nonneg`, `effectiveAchievableRate_eq_zero_of_eq`,
    `effectiveAchievableRate_antitone_overhead`, `effectiveAchievableRate_mono_coherenceTime`,
    `effectiveAchievableRate_prop_gt_ao_at_ao_threshold`, `ricianLosProportion`,
    `ricianLosProportion_nonneg`, `ricianLosProportion_le_one`, `ricianLosProportion_of_one`,
    `tendsto_ricianLosProportion_atTop`, `pathLoss`, `pathLoss_pos`, `pathLoss_antitone_distance`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2110_12799

/-! ### Transmit Power Allocation at the AP -/

section TransmitPowerAllocation

private lemma sum_waterfillAlloc_waterfillThreshold_le {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P) :
    ∑ i : ι, InformationTheory.waterfillAlloc g σSq
      (InformationTheory.waterfillThreshold g σSq P) i ≤ P := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · have hthr0 : InformationTheory.waterfillThreshold g σSq 0 = 0 :=
      InformationTheory.waterfillThreshold_eq_zero_of_nonpos g σSq le_rfl
    rw [hthr0]
    exact (Finset.sum_eq_zero fun i _ ↦
      InformationTheory.waterfillAlloc_eq_zero_of_nonpos g hσ le_rfl i).le
  · by_cases hg_pos : ∃ i : ι, 0 < g i
    · exact (InformationTheory.sum_waterfillAlloc_waterfillThreshold_eq hσ hP_pos hg_pos).le
    · push Not at hg_pos
      have hsum0 : ∑ i : ι, InformationTheory.waterfillAlloc g σSq
          (InformationTheory.waterfillThreshold g σSq P) i = 0 :=
        Finset.sum_eq_zero fun i _ ↦
          InformationTheory.waterfillAlloc_eq_zero_of_gain_nonpos (hg_pos i) σSq _
      linarith

private lemma sum_waterfillAlloc_waterfillThreshold_eq_of_nonneg {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P) (hg : ∃ i : ι, 0 < g i) :
    ∑ i : ι, InformationTheory.waterfillAlloc g σSq
      (InformationTheory.waterfillThreshold g σSq P) i = P := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · have hthr0 : InformationTheory.waterfillThreshold g σSq 0 = 0 :=
      InformationTheory.waterfillThreshold_eq_zero_of_nonpos g σSq le_rfl
    rw [hthr0]
    exact Finset.sum_eq_zero fun i _ ↦
      InformationTheory.waterfillAlloc_eq_zero_of_nonpos g hσ le_rfl i
  · exact InformationTheory.sum_waterfillAlloc_waterfillThreshold_eq hσ hP_pos hg

private lemma eq_waterfillAlloc_of_isMax_nonneg {ι : Type*} [Fintype ι]
    {g : ι → ℝ} {σSq P : ℝ} (hσ : 0 < σSq) (hP : 0 ≤ P) (hg_nonneg : ∀ i : ι, 0 ≤ g i)
    {p : ι → ℝ} (hp_nonneg : ∀ i : ι, 0 ≤ p i) (hp_sum : ∑ i : ι, p i ≤ P)
    (hmax : InformationTheory.parallelGaussianSumRate g σSq
      (InformationTheory.waterfillAlloc g σSq (InformationTheory.waterfillThreshold g σSq P)) ≤
      InformationTheory.parallelGaussianSumRate g σSq p)
    {i : ι} (hi : 0 < g i) :
    p i = InformationTheory.waterfillAlloc g σSq
      (InformationTheory.waterfillThreshold g σSq P) i := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · have hpi : p i = 0 := by
      have hsum0 : ∑ j : ι, p j = 0 :=
        le_antisymm hp_sum (Finset.sum_nonneg fun j _ ↦ hp_nonneg j)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp_nonneg j).mp hsum0 i (Finset.mem_univ i)
    have hthr0 : InformationTheory.waterfillThreshold g σSq 0 = 0 :=
      InformationTheory.waterfillThreshold_eq_zero_of_nonpos g σSq le_rfl
    rw [hpi, hthr0, InformationTheory.waterfillAlloc_eq_zero_of_nonpos g hσ le_rfl i]
  · exact InformationTheory.eq_waterfillAlloc_of_isMax_parallelGaussianSumRate
      hσ hP_pos hg_nonneg ⟨i, hi⟩ hp_nonneg hp_sum hmax hi

/-- Cut-off water-filling power threshold at the AP for a given RIS reflection vector `φ`,
subcarrier noise power `σwSq`, downlink power budget `P_DL`, direct channel `d`, and cascaded
reflected channel matrix `R`. -/
noncomputable def slotWaterfillThreshold (N M : ℕ) (σwSq P_DL : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) : ℝ :=
  InformationTheory.waterfillThreshold (subcarrierGain d R φ) σwSq P_DL

/-- Definitional formula for `slotWaterfillThreshold`. -/
theorem slotWaterfillThreshold_def (N M : ℕ) (σwSq P_DL : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    slotWaterfillThreshold N M σwSq P_DL d R φ =
      InformationTheory.waterfillThreshold (subcarrierGain d R φ) σwSq P_DL := by
  rfl

/-- Water-filling transmit power allocation across the `N` OFDM subcarriers at the AP for a given
RIS reflection vector `φ`. -/
noncomputable def slotWaterfillPower (N M : ℕ) (σwSq P_DL : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) : Fin N → ℝ :=
  InformationTheory.waterfillAlloc (subcarrierGain d R φ) σwSq
    (slotWaterfillThreshold N M σwSq P_DL d R φ)

/-- Definitional function-level formula for `slotWaterfillPower`. -/
theorem slotWaterfillPower_def (N M : ℕ) (σwSq P_DL : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    slotWaterfillPower N M σwSq P_DL d R φ =
      InformationTheory.waterfillAlloc (subcarrierGain d R φ) σwSq
        (slotWaterfillThreshold N M σwSq P_DL d R φ) := by
  rfl

/-- Pointwise evaluation of `slotWaterfillPower`. -/
@[simp, grind =]
theorem slotWaterfillPower_apply (N M : ℕ) (σwSq P_DL : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) (n : Fin N) :
    slotWaterfillPower N M σwSq P_DL d R φ n =
      InformationTheory.waterfillAlloc (subcarrierGain d R φ) σwSq
        (slotWaterfillThreshold N M σwSq P_DL d R φ) n := by
  rfl

/-- Positivity of the water-filling threshold whenever `0 < σwSq`, `0 < P_DL`, and at least one
subcarrier has strictly positive effective channel gain. -/
theorem slotWaterfillThreshold_pos {N M : ℕ} {σwSq P_DL : ℝ} (hσ : 0 < σwSq) (hP : 0 < P_DL)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ)
    (hg : ∃ n : Fin N, 0 < subcarrierGain d R φ n) :
    0 < slotWaterfillThreshold N M σwSq P_DL d R φ :=
  InformationTheory.waterfillThreshold_pos hσ hP hg

/-- Nonnegativity of `slotWaterfillPower` on every subcarrier. -/
theorem slotWaterfillPower_nonneg (N M : ℕ) (σwSq P_DL : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) (n : Fin N) :
    0 ≤ slotWaterfillPower N M σwSq P_DL d R φ n :=
  InformationTheory.waterfillAlloc_waterfillThreshold_nonneg (subcarrierGain d R φ) σwSq P_DL n

/-- Total allocated water-filling power never exceeds the downlink power budget `P_DL` when
`0 < σwSq` and `0 ≤ P_DL`. -/
theorem sum_slotWaterfillPower_le {N M : ℕ} {σwSq P_DL : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    ∑ n : Fin N, slotWaterfillPower N M σwSq P_DL d R φ n ≤ P_DL :=
  sum_waterfillAlloc_waterfillThreshold_le hσ hP

/-- Feasibility of `slotWaterfillPower` under the downlink power constraint `P_DL` whenever
`0 < σwSq` and `0 ≤ P_DL`. -/
theorem isFeasiblePower_slotWaterfillPower {N M : ℕ} {σwSq P_DL : ℝ} (hσ : 0 < σwSq)
    (hP : 0 ≤ P_DL) (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    IsFeasiblePower P_DL (slotWaterfillPower N M σwSq P_DL d R φ) :=
  (isFeasiblePower_iff P_DL _).mpr
    ⟨slotWaterfillPower_nonneg N M σwSq P_DL d R φ, sum_slotWaterfillPower_le hσ hP d R φ⟩

/-- Exact saturation of the total downlink power budget `P_DL` by `slotWaterfillPower` whenever
`0 < σwSq`, `0 ≤ P_DL`, and at least one subcarrier has strictly positive gain. -/
theorem sum_slotWaterfillPower_eq {N M : ℕ} {σwSq P_DL : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ)
    (hg : ∃ n : Fin N, 0 < subcarrierGain d R φ n) :
    ∑ n : Fin N, slotWaterfillPower N M σwSq P_DL d R φ n = P_DL :=
  sum_waterfillAlloc_waterfillThreshold_eq_of_nonneg hσ hP hg

/-- Closed-form water-filling formula on any active subcarrier with `0 < subcarrierGain d R φ n`:
`slotWaterfillPower` equals `max (c - σwSq / subcarrierGain d R φ n) 0`. -/
theorem slotWaterfillPower_eq_max {N M : ℕ} {σwSq P_DL : ℝ} {d : Fin N → ℂ}
    {R : Matrix (Fin N) (Fin M) ℂ} {φ : Fin M → ℂ} {n : Fin N}
    (hg : 0 < subcarrierGain d R φ n) :
    slotWaterfillPower N M σwSq P_DL d R φ n =
      max (slotWaterfillThreshold N M σwSq P_DL d R φ - σwSq / subcarrierGain d R φ n) 0 := by
  rw [slotWaterfillPower_apply, InformationTheory.waterfillAlloc_apply, slotWaterfillThreshold_def]
  split_ifs
  rfl

/-- Vanishing of `slotWaterfillPower` on any subcarrier whose effective channel gain is zero. -/
theorem slotWaterfillPower_eq_zero_of_gain_zero {N M : ℕ} {σwSq P_DL : ℝ} {d : Fin N → ℂ}
    {R : Matrix (Fin N) (Fin M) ℂ} {φ : Fin M → ℂ} {n : Fin N}
    (hg : subcarrierGain d R φ n = 0) :
    slotWaterfillPower N M σwSq P_DL d R φ n = 0 := by
  rw [slotWaterfillPower_apply]
  exact InformationTheory.waterfillAlloc_eq_zero_of_gain_nonpos hg.le σwSq _

/-- Bridge relating `achievableRate` to `InformationTheory.parallelGaussianSumRate`. -/
theorem achievableRate_eq_mul_parallelGaussianSumRate {M : ℕ} (N N_CP : ℕ) (σwSq : ℝ)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (p : Fin N → ℝ) (φ : Fin M → ℂ) :
    achievableRate N N_CP σwSq d R p φ =
      ((N + N_CP : ℕ) : ℝ)⁻¹ *
        InformationTheory.parallelGaussianSumRate (subcarrierGain d R φ) σwSq p := by
  rw [achievableRate_apply, InformationTheory.parallelGaussianSumRate_apply]

/-- Global optimality of water-filling transmit power allocation for a fixed RIS reflection vector
`φ`: for any feasible power allocation `p`, `achievableRate` at `p` is bounded above by
`achievableRate` at `slotWaterfillPower`. -/
theorem achievableRate_le_slotWaterfill {N M : ℕ} (N_CP : ℕ) {σwSq P_DL : ℝ} (hσ : 0 < σwSq)
    (hP : 0 ≤ P_DL) (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ)
    {p : Fin N → ℝ} (hp : IsFeasiblePower P_DL p) :
    achievableRate N N_CP σwSq d R p φ ≤
      achievableRate N N_CP σwSq d R (slotWaterfillPower N M σwSq P_DL d R φ) φ := by
  rw [achievableRate_eq_mul_parallelGaussianSumRate, achievableRate_eq_mul_parallelGaussianSumRate]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact InformationTheory.parallelGaussianSumRate_le_waterfill
    hσ hP (subcarrierGain_nonneg d R φ) hp.1 hp.2

/-- Uniqueness of the optimal transmit power allocation on active subcarriers: any feasible power
allocation achieving at least the water-filling rate agrees with `slotWaterfillPower` on every
subcarrier with strictly positive gain `0 < subcarrierGain d R φ n`. -/
theorem eq_slotWaterfillPower_of_isMax {N M : ℕ} (N_CP : ℕ) {σwSq P_DL : ℝ} (hσ : 0 < σwSq)
    (hP : 0 ≤ P_DL) (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ)
    {p : Fin N → ℝ} (hp : IsFeasiblePower P_DL p)
    (hmax : achievableRate N N_CP σwSq d R (slotWaterfillPower N M σwSq P_DL d R φ) φ ≤
      achievableRate N N_CP σwSq d R p φ)
    {n : Fin N} (hn : 0 < subcarrierGain d R φ n) :
    p n = slotWaterfillPower N M σwSq P_DL d R φ n := by
  have hN_pos : 0 < N + N_CP := Nat.add_pos_left n.pos N_CP
  have hinv_pos : (0 : ℝ) < ((N + N_CP : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr hN_pos)
  rw [achievableRate_eq_mul_parallelGaussianSumRate,
    achievableRate_eq_mul_parallelGaussianSumRate] at hmax
  have hrate_le :
      InformationTheory.parallelGaussianSumRate (subcarrierGain d R φ) σwSq
        (slotWaterfillPower N M σwSq P_DL d R φ) ≤
      InformationTheory.parallelGaussianSumRate (subcarrierGain d R φ) σwSq p :=
    (mul_le_mul_iff_right₀ hinv_pos).mp hmax
  exact eq_waterfillAlloc_of_isMax_nonneg
    hσ hP (subcarrierGain_nonneg d R φ) hp.1 hp.2 hrate_le hn

/-- Effective subcarrier channel power gain $|(\mathbf{F}\hat{\mathbf{h}})_n|^2$ computed from
an estimated (or general) $N$-tap composite baseband channel $\hat{\mathbf{h}} \in \mathbb{C}^N$. -/
noncomputable def channelSubcarrierGain {N : ℕ} (h : Fin N → ℂ) (n : Fin N) : ℝ :=
  ‖((dftMatrix N).mulVec h) n‖ ^ 2

/-- Definitional function-level formula for `channelSubcarrierGain`. -/
theorem channelSubcarrierGain_def {N : ℕ} (h : Fin N → ℂ) :
    channelSubcarrierGain h = fun n : Fin N ↦ ‖((dftMatrix N).mulVec h) n‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `channelSubcarrierGain`. -/
@[simp, grind =]
theorem channelSubcarrierGain_apply {N : ℕ} (h : Fin N → ℂ) (n : Fin N) :
    channelSubcarrierGain h n = ‖((dftMatrix N).mulVec h) n‖ ^ 2 := by
  rfl

/-- Nonnegativity of `channelSubcarrierGain`. -/
theorem channelSubcarrierGain_nonneg {N : ℕ} (h : Fin N → ℂ) (n : Fin N) :
    0 ≤ channelSubcarrierGain h n :=
  sq_nonneg _

/-- Fourier inner-product representation `‖star (dftVector N n) ⬝ᵥ h‖ ^ 2` of
`channelSubcarrierGain`. -/
theorem channelSubcarrierGain_eq_norm_star_dotProduct {N : ℕ} (h : Fin N → ℂ) (n : Fin N) :
    channelSubcarrierGain h n = ‖star (dftVector N n) ⬝ᵥ h‖ ^ 2 := by
  rw [channelSubcarrierGain_apply, star_dftVector_dotProduct]

/-- Coincidence of `channelSubcarrierGain` on the exact composite channel `compositeChannel d R φ`
with `subcarrierGain d R φ`. -/
theorem channelSubcarrierGain_compositeChannel {N M : ℕ} (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    channelSubcarrierGain (compositeChannel d R φ) = subcarrierGain d R φ := by
  ext n
  rw [channelSubcarrierGain_apply, subcarrierGain_apply]

/-- Achievable spectral efficiency computed from a composite channel vector `h : Fin N → ℂ` and
subcarrier power allocation `p : Fin N → ℝ`. -/
noncomputable def channelAchievableRate (N N_CP : ℕ) (σwSq : ℝ) (h : Fin N → ℂ)
    (p : Fin N → ℝ) : ℝ :=
  ((N + N_CP : ℕ) : ℝ)⁻¹ *
    ∑ n : Fin N, Real.logb 2 (1 + channelSubcarrierGain h n * p n / σwSq)

/-- Definitional function-level formula for `channelAchievableRate`. -/
theorem channelAchievableRate_def (N N_CP : ℕ) (σwSq : ℝ) (h : Fin N → ℂ) :
    channelAchievableRate N N_CP σwSq h = fun p : Fin N → ℝ ↦
      ((N + N_CP : ℕ) : ℝ)⁻¹ *
        ∑ n : Fin N, Real.logb 2 (1 + channelSubcarrierGain h n * p n / σwSq) := by
  rfl

/-- Pointwise evaluation of `channelAchievableRate`. -/
@[simp, grind =]
theorem channelAchievableRate_apply (N N_CP : ℕ) (σwSq : ℝ) (h : Fin N → ℂ) (p : Fin N → ℝ) :
    channelAchievableRate N N_CP σwSq h p =
      ((N + N_CP : ℕ) : ℝ)⁻¹ *
        ∑ n : Fin N, Real.logb 2 (1 + channelSubcarrierGain h n * p n / σwSq) := by
  rfl

/-- Coincidence of `channelAchievableRate` on `compositeChannel d R φ` with `achievableRate`. -/
theorem channelAchievableRate_compositeChannel {M : ℕ} (N N_CP : ℕ) (σwSq : ℝ)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (p : Fin N → ℝ) (φ : Fin M → ℂ) :
    channelAchievableRate N N_CP σwSq (compositeChannel d R φ) p =
      achievableRate N N_CP σwSq d R p φ := by
  rw [channelAchievableRate_apply, achievableRate_apply, channelSubcarrierGain_compositeChannel]

/-- Water-filling cut-off threshold computed from a composite channel vector `h : Fin N → ℂ`. -/
noncomputable def channelWaterfillThreshold (N : ℕ) (σwSq P_DL : ℝ) (h : Fin N → ℂ) : ℝ :=
  InformationTheory.waterfillThreshold (channelSubcarrierGain h) σwSq P_DL

/-- Definitional formula for `channelWaterfillThreshold`. -/
theorem channelWaterfillThreshold_def (N : ℕ) (σwSq P_DL : ℝ) (h : Fin N → ℂ) :
    channelWaterfillThreshold N σwSq P_DL h =
      InformationTheory.waterfillThreshold (channelSubcarrierGain h) σwSq P_DL := by
  rfl

/-- Coincidence of `channelWaterfillThreshold` on `compositeChannel d R φ` with
`slotWaterfillThreshold`. -/
theorem channelWaterfillThreshold_compositeChannel {N M : ℕ} (σwSq P_DL : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    channelWaterfillThreshold N σwSq P_DL (compositeChannel d R φ) =
      slotWaterfillThreshold N M σwSq P_DL d R φ := by
  rw [channelWaterfillThreshold_def, slotWaterfillThreshold_def,
    channelSubcarrierGain_compositeChannel]

/-- Water-filling transmit power allocation computed from an estimated composite channel vector
`h : Fin N → ℂ`. -/
noncomputable def channelWaterfillPower (N : ℕ) (σwSq P_DL : ℝ) (h : Fin N → ℂ) : Fin N → ℝ :=
  InformationTheory.waterfillAlloc (channelSubcarrierGain h) σwSq
    (channelWaterfillThreshold N σwSq P_DL h)

/-- Definitional function-level formula for `channelWaterfillPower`. -/
theorem channelWaterfillPower_def (N : ℕ) (σwSq P_DL : ℝ) (h : Fin N → ℂ) :
    channelWaterfillPower N σwSq P_DL h =
      InformationTheory.waterfillAlloc (channelSubcarrierGain h) σwSq
        (channelWaterfillThreshold N σwSq P_DL h) := by
  rfl

/-- Pointwise evaluation of `channelWaterfillPower`. -/
@[simp, grind =]
theorem channelWaterfillPower_apply (N : ℕ) (σwSq P_DL : ℝ) (h : Fin N → ℂ) (n : Fin N) :
    channelWaterfillPower N σwSq P_DL h n =
      InformationTheory.waterfillAlloc (channelSubcarrierGain h) σwSq
        (channelWaterfillThreshold N σwSq P_DL h) n := by
  rfl

/-- Nonnegativity of `channelWaterfillPower`. -/
theorem channelWaterfillPower_nonneg (N : ℕ) (σwSq P_DL : ℝ) (h : Fin N → ℂ) (n : Fin N) :
    0 ≤ channelWaterfillPower N σwSq P_DL h n :=
  InformationTheory.waterfillAlloc_waterfillThreshold_nonneg (channelSubcarrierGain h) σwSq P_DL n

/-- Total allocated power of `channelWaterfillPower` never exceeds `P_DL` when `0 < σwSq` and
`0 ≤ P_DL`. -/
theorem sum_channelWaterfillPower_le {N : ℕ} {σwSq P_DL : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL)
    (h : Fin N → ℂ) :
    ∑ n : Fin N, channelWaterfillPower N σwSq P_DL h n ≤ P_DL :=
  sum_waterfillAlloc_waterfillThreshold_le hσ hP

/-- Feasibility of `channelWaterfillPower` under budget `P_DL` when `0 < σwSq` and `0 ≤ P_DL`. -/
theorem isFeasiblePower_channelWaterfillPower {N : ℕ} {σwSq P_DL : ℝ} (hσ : 0 < σwSq)
    (hP : 0 ≤ P_DL) (h : Fin N → ℂ) :
    IsFeasiblePower P_DL (channelWaterfillPower N σwSq P_DL h) :=
  (isFeasiblePower_iff P_DL _).mpr
    ⟨channelWaterfillPower_nonneg N σwSq P_DL h, sum_channelWaterfillPower_le hσ hP h⟩

/-- Exact saturation of the power budget `P_DL` by `channelWaterfillPower` whenever `0 < σwSq`,
`0 ≤ P_DL`, and at least one subcarrier has strictly positive estimated channel gain. -/
theorem sum_channelWaterfillPower_eq {N : ℕ} {σwSq P_DL : ℝ} (hσ : 0 < σwSq) (hP : 0 ≤ P_DL)
    (h : Fin N → ℂ) (hg : ∃ n : Fin N, 0 < channelSubcarrierGain h n) :
    ∑ n : Fin N, channelWaterfillPower N σwSq P_DL h n = P_DL :=
  sum_waterfillAlloc_waterfillThreshold_eq_of_nonneg hσ hP hg

/-- Closed-form water-filling formula for `channelWaterfillPower` on any active subcarrier
`0 < channelSubcarrierGain h n`. -/
theorem channelWaterfillPower_eq_max {N : ℕ} {σwSq P_DL : ℝ} {h : Fin N → ℂ} {n : Fin N}
    (hg : 0 < channelSubcarrierGain h n) :
    channelWaterfillPower N σwSq P_DL h n =
      max (channelWaterfillThreshold N σwSq P_DL h - σwSq / channelSubcarrierGain h n) 0 := by
  rw [channelWaterfillPower_apply, InformationTheory.waterfillAlloc_apply,
    channelWaterfillThreshold_def]
  split_ifs
  rfl

/-- Coincidence of `channelWaterfillPower` on `compositeChannel d R φ` with
`slotWaterfillPower`. -/
theorem channelWaterfillPower_compositeChannel {N M : ℕ} (σwSq P_DL : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    channelWaterfillPower N σwSq P_DL (compositeChannel d R φ) =
      slotWaterfillPower N M σwSq P_DL d R φ := by
  ext n
  rw [channelWaterfillPower_apply, slotWaterfillPower_apply,
    channelSubcarrierGain_compositeChannel, channelWaterfillThreshold_compositeChannel]

/-- Expected achievable rate evaluated at a training slot from its estimated composite channel
$\hat{\mathbf{h}}_q$ and corresponding water-filling power allocation $\mathbf{p}_q$. -/
noncomputable def slotExpectedRate (N N_CP : ℕ) (σwSq P_DL : ℝ) (h_hat : Fin N → ℂ) : ℝ :=
  channelAchievableRate N N_CP σwSq h_hat (channelWaterfillPower N σwSq P_DL h_hat)

/-- Definitional formula for `slotExpectedRate`. -/
theorem slotExpectedRate_def (N N_CP : ℕ) (σwSq P_DL : ℝ) (h_hat : Fin N → ℂ) :
    slotExpectedRate N N_CP σwSq P_DL h_hat =
      channelAchievableRate N N_CP σwSq h_hat (channelWaterfillPower N σwSq P_DL h_hat) := by
  rfl

/-- Optimality of `channelWaterfillPower` for any composite channel estimate `h_hat`: every feasible
power allocation achieves rate at most `slotExpectedRate N N_CP σwSq P_DL h_hat`. -/
theorem channelAchievableRate_le_waterfill {N : ℕ} (N_CP : ℕ) {σwSq P_DL : ℝ} (hσ : 0 < σwSq)
    (hP : 0 ≤ P_DL) (h_hat : Fin N → ℂ) {p : Fin N → ℝ} (hp : IsFeasiblePower P_DL p) :
    channelAchievableRate N N_CP σwSq h_hat p ≤ slotExpectedRate N N_CP σwSq P_DL h_hat := by
  rw [slotExpectedRate_def, channelAchievableRate_apply, channelAchievableRate_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hwf := InformationTheory.parallelGaussianSumRate_le_waterfill
    hσ hP (channelSubcarrierGain_nonneg h_hat) hp.1 hp.2
  rw [InformationTheory.parallelGaussianSumRate_apply,
    InformationTheory.parallelGaussianSumRate_apply] at hwf
  exact hwf

/-- When the composite channel estimate is exact (`h_hat = compositeChannel d R φ`),
`slotExpectedRate` coincides with `achievableRate` at `slotWaterfillPower`. -/
theorem slotExpectedRate_eq_achievableRate_of_exact {N M : ℕ} (N_CP : ℕ) (σwSq P_DL : ℝ)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    slotExpectedRate N N_CP σwSq P_DL (compositeChannel d R φ) =
      achievableRate N N_CP σwSq d R (slotWaterfillPower N M σwSq P_DL d R φ) φ := by
  rw [slotExpectedRate_def, channelAchievableRate_compositeChannel,
    channelWaterfillPower_compositeChannel]

end TransmitPowerAllocation

/-! ### Reflection Optimization at the RIS -/

section ReflectionOptimization

/-- Optimal training slot index $\hat{q} \in \arg\max_{q \in \{0, \dots, Q-1\}} R_q$ maximizing
the slot achievable rate over a nonempty finite training set of size `Q`. -/
noncomputable def optimalSlotIndex {Q : ℕ} [NeZero Q] (R_slot : Fin Q → ℝ) : Fin Q :=
  (Finset.exists_max_image Finset.univ R_slot Finset.univ_nonempty).choose

/-- Definitional characterization of `optimalSlotIndex`. -/
theorem optimalSlotIndex_def {Q : ℕ} [NeZero Q] (R_slot : Fin Q → ℝ) :
    optimalSlotIndex R_slot =
      (Finset.exists_max_image Finset.univ R_slot Finset.univ_nonempty).choose := by
  rfl

/-- Maximality of `optimalSlotIndex`: every training slot `q` has rate at most
`R_slot (optimalSlotIndex R_slot)`. -/
theorem le_optimalSlotIndex {Q : ℕ} [NeZero Q] (R_slot : Fin Q → ℝ) (q : Fin Q) :
    R_slot q ≤ R_slot (optimalSlotIndex R_slot) :=
  (Finset.exists_max_image Finset.univ R_slot Finset.univ_nonempty).choose_spec.2
    q (Finset.mem_univ q)

/-- Selected RIS reflection coefficient vector $\boldsymbol{\phi}^o = \boldsymbol{\phi}_{\hat{q}}$
from the pre-designed training set `Φ`. -/
noncomputable def proposedReflectionOpt {Q M : ℕ} [NeZero Q] (Φ : Fin Q → Fin M → ℂ)
    (R_slot : Fin Q → ℝ) : Fin M → ℂ :=
  Φ (optimalSlotIndex R_slot)

/-- Definitional formula for `proposedReflectionOpt`. -/
theorem proposedReflectionOpt_def {Q M : ℕ} [NeZero Q] (Φ : Fin Q → Fin M → ℂ)
    (R_slot : Fin Q → ℝ) :
    proposedReflectionOpt Φ R_slot = Φ (optimalSlotIndex R_slot) := by
  rfl

/-- Pointwise evaluation of `proposedReflectionOpt`. -/
@[simp, grind =]
theorem proposedReflectionOpt_apply {Q M : ℕ} [NeZero Q] (Φ : Fin Q → Fin M → ℂ)
    (R_slot : Fin Q → ℝ) (m : Fin M) :
    proposedReflectionOpt Φ R_slot m = Φ (optimalSlotIndex R_slot) m := by
  rfl

/-- Selected transmit power allocation $\mathbf{p}^o = \mathbf{p}_{\hat{q}}$ across the `Q`
training slots. -/
noncomputable def proposedPowerOpt {Q N : ℕ} [NeZero Q] (P_slot : Fin Q → Fin N → ℝ)
    (R_slot : Fin Q → ℝ) : Fin N → ℝ :=
  P_slot (optimalSlotIndex R_slot)

/-- Definitional formula for `proposedPowerOpt`. -/
theorem proposedPowerOpt_def {Q N : ℕ} [NeZero Q] (P_slot : Fin Q → Fin N → ℝ)
    (R_slot : Fin Q → ℝ) :
    proposedPowerOpt P_slot R_slot = P_slot (optimalSlotIndex R_slot) := by
  rfl

/-- Pointwise evaluation of `proposedPowerOpt`. -/
@[simp, grind =]
theorem proposedPowerOpt_apply {Q N : ℕ} [NeZero Q] (P_slot : Fin Q → Fin N → ℝ)
    (R_slot : Fin Q → ℝ) (n : Fin N) :
    proposedPowerOpt P_slot R_slot n = P_slot (optimalSlotIndex R_slot) n := by
  rfl

/-- Preservation of the unit-modulus RIS constraint by `proposedReflectionOpt` whenever every
candidate reflection vector in `Φ` is unit-modulus. -/
theorem isUnitModulus_proposedReflectionOpt {Q M : ℕ} [NeZero Q] {Φ : Fin Q → Fin M → ℂ}
    (hΦ : ∀ q : Fin Q, IsUnitModulus (Φ q)) (R_slot : Fin Q → ℝ) :
    IsUnitModulus (proposedReflectionOpt Φ R_slot) :=
  hΦ (optimalSlotIndex R_slot)

/-- Preservation of transmit power feasibility by `proposedPowerOpt` whenever every slot power
allocation in `P_slot` is feasible for budget `P_DL`. -/
theorem isFeasiblePower_proposedPowerOpt {Q N : ℕ} [NeZero Q] {P_DL : ℝ}
    {P_slot : Fin Q → Fin N → ℝ} (hP : ∀ q : Fin Q, IsFeasiblePower P_DL (P_slot q))
    (R_slot : Fin Q → ℝ) :
    IsFeasiblePower P_DL (proposedPowerOpt P_slot R_slot) :=
  hP (optimalSlotIndex R_slot)

/-- Joint feasibility of `(proposedPowerOpt P_slot R_slot, proposedReflectionOpt Φ R_slot)`
whenever every slot power allocation is feasible for `P_DL` and every candidate reflection vector
is unit-modulus. -/
theorem isJointFeasible_proposedOpt {Q N M : ℕ} [NeZero Q] {P_DL : ℝ}
    {P_slot : Fin Q → Fin N → ℝ} {Φ : Fin Q → Fin M → ℂ}
    (hP : ∀ q : Fin Q, IsFeasiblePower P_DL (P_slot q))
    (hΦ : ∀ q : Fin Q, IsUnitModulus (Φ q)) (R_slot : Fin Q → ℝ) :
    IsJointFeasible P_DL (proposedPowerOpt P_slot R_slot, proposedReflectionOpt Φ R_slot) :=
  (isJointFeasible_iff P_DL _).mpr
    ⟨isFeasiblePower_proposedPowerOpt hP R_slot, isUnitModulus_proposedReflectionOpt hΦ R_slot⟩

/-- Optimality of `(proposedPowerOpt, proposedReflectionOpt)` over all pairs `(p, Φ q)` with
feasible power allocation `p` and training-set reflection vector `Φ q`. -/
theorem proposedOpt_isMax_trainingSet {Q N M : ℕ} [NeZero Q] (N_CP : ℕ) {σwSq P_DL : ℝ}
    (hσ : 0 < σwSq) (hP : 0 ≤ P_DL) (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ)
    (Φ : Fin Q → Fin M → ℂ) (q : Fin Q) {p : Fin N → ℝ} (hp : IsFeasiblePower P_DL p) :
    achievableRate N N_CP σwSq d R p (Φ q) ≤
      achievableRate N N_CP σwSq d R
        (proposedPowerOpt (fun k ↦ slotWaterfillPower N M σwSq P_DL d R (Φ k))
          (fun k ↦ achievableRate N N_CP σwSq d R
            (slotWaterfillPower N M σwSq P_DL d R (Φ k)) (Φ k)))
        (proposedReflectionOpt Φ
          (fun k ↦ achievableRate N N_CP σwSq d R
            (slotWaterfillPower N M σwSq P_DL d R (Φ k)) (Φ k))) := by
  let P_slot : Fin Q → Fin N → ℝ := fun k ↦ slotWaterfillPower N M σwSq P_DL d R (Φ k)
  let R_slot : Fin Q → ℝ := fun k ↦ achievableRate N N_CP σwSq d R (P_slot k) (Φ k)
  calc achievableRate N N_CP σwSq d R p (Φ q)
      ≤ achievableRate N N_CP σwSq d R (P_slot q) (Φ q) :=
          achievableRate_le_slotWaterfill N_CP hσ hP d R (Φ q) hp
    _ = R_slot q := rfl
    _ ≤ R_slot (optimalSlotIndex R_slot) := le_optimalSlotIndex R_slot q
    _ = achievableRate N N_CP σwSq d R
          (proposedPowerOpt P_slot R_slot) (proposedReflectionOpt Φ R_slot) := rfl

/-- Prefix monotonicity of the maximum slot rate: restricting a training schedule `R_slot` on
`Fin Q₂` to a prefix of length `Q₁ ≤ Q₂` via `Fin.castLEEmb` cannot increase the optimal rate. -/
theorem optimalSlotIndex_rate_mono_prefix {Q₁ Q₂ : ℕ} [NeZero Q₁] [NeZero Q₂]
    (hQ : Q₁ ≤ Q₂) (R_slot : Fin Q₂ → ℝ) :
    R_slot (Fin.castLEEmb hQ (optimalSlotIndex (R_slot ∘ Fin.castLEEmb hQ))) ≤
      R_slot (optimalSlotIndex R_slot) :=
  le_optimalSlotIndex R_slot (Fin.castLEEmb hQ (optimalSlotIndex (R_slot ∘ Fin.castLEEmb hQ)))

/-- Prefix monotonicity of the proposed reflection and power optimization: enlarging the training
set from `Q₁` slots to `Q₂` slots (`Q₁ ≤ Q₂`) via `Fin.castLEEmb` never decreases the optimal
achieved rate. -/
theorem proposedOpt_monotone_prefix {Q₁ Q₂ M N : ℕ} [NeZero Q₁] [NeZero Q₂]
    (hQ : Q₁ ≤ Q₂) (N_CP : ℕ) (σwSq P_DL : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (Φ : Fin Q₂ → Fin M → ℂ) :
    achievableRate N N_CP σwSq d R
      (proposedPowerOpt
        (fun k ↦ slotWaterfillPower N M σwSq P_DL d R (Φ (Fin.castLEEmb hQ k)))
        (fun k ↦ achievableRate N N_CP σwSq d R
          (slotWaterfillPower N M σwSq P_DL d R (Φ (Fin.castLEEmb hQ k)))
          (Φ (Fin.castLEEmb hQ k))))
      (proposedReflectionOpt (Φ ∘ Fin.castLEEmb hQ)
        (fun k ↦ achievableRate N N_CP σwSq d R
          (slotWaterfillPower N M σwSq P_DL d R (Φ (Fin.castLEEmb hQ k)))
          (Φ (Fin.castLEEmb hQ k)))) ≤
    achievableRate N N_CP σwSq d R
      (proposedPowerOpt (fun k ↦ slotWaterfillPower N M σwSq P_DL d R (Φ k))
        (fun k ↦ achievableRate N N_CP σwSq d R
          (slotWaterfillPower N M σwSq P_DL d R (Φ k)) (Φ k)))
      (proposedReflectionOpt Φ
        (fun k ↦ achievableRate N N_CP σwSq d R
          (slotWaterfillPower N M σwSq P_DL d R (Φ k)) (Φ k))) := by
  let R_slot : Fin Q₂ → ℝ := fun k ↦
    achievableRate N N_CP σwSq d R (slotWaterfillPower N M σwSq P_DL d R (Φ k)) (Φ k)
  exact optimalSlotIndex_rate_mono_prefix hQ R_slot

/-- At a single training slot (`Q = 1`), `optimalSlotIndex` necessarily selects slot `0`. -/
theorem optimalSlotIndex_eq_zero_of_one (R_slot : Fin 1 → ℝ) :
    optimalSlotIndex R_slot = 0 :=
  Fin.eq_zero _

/-- Degeneration to random phase shift at `Q = 1`: when only one training slot is used,
`proposedReflectionOpt` returns the single candidate reflection vector `Φ 0`. -/
theorem proposedReflectionOpt_eq_zero_of_one {M : ℕ} (Φ : Fin 1 → Fin M → ℂ)
    (R_slot : Fin 1 → ℝ) :
    proposedReflectionOpt Φ R_slot = Φ 0 := by
  rw [proposedReflectionOpt_def, optimalSlotIndex_eq_zero_of_one]

/-- At `Q = 1`, `proposedPowerOpt` returns the single slot power allocation `P_slot 0`. -/
theorem proposedPowerOpt_eq_zero_of_one {N : ℕ} (P_slot : Fin 1 → Fin N → ℝ)
    (R_slot : Fin 1 → ℝ) :
    proposedPowerOpt P_slot R_slot = P_slot 0 := by
  rw [proposedPowerOpt_def, optimalSlotIndex_eq_zero_of_one]

end ReflectionOptimization

/-! ### Computational Complexity Analysis -/

section ComputationalComplexity

/-- Computational complexity (in real-valued multiplications) of conventional separate channel
estimation for `1` direct channel and `M` reflected channels over `N` subcarriers:
`2 * N * (M + 1)`. -/
def convChannelEstComplexity (N M : ℕ) : ℕ :=
  2 * N * (M + 1)

/-- Definitional formula for `convChannelEstComplexity`. -/
theorem convChannelEstComplexity_def (N M : ℕ) :
    convChannelEstComplexity N M = 2 * N * (M + 1) := by
  rfl

/-- Evaluation lemma for `convChannelEstComplexity`. -/
@[simp, grind =]
theorem convChannelEstComplexity_apply (N M : ℕ) :
    convChannelEstComplexity N M = 2 * N * (M + 1) := by
  rfl

/-- Computational complexity (in real-valued multiplications) of the proposed composite channel
estimation across `Q` training slots over `N` subcarriers: `2 * N * Q`. -/
def propChannelEstComplexity (N Q : ℕ) : ℕ :=
  2 * N * Q

/-- Definitional formula for `propChannelEstComplexity`. -/
theorem propChannelEstComplexity_def (N Q : ℕ) :
    propChannelEstComplexity N Q = 2 * N * Q := by
  rfl

/-- Evaluation lemma for `propChannelEstComplexity`. -/
@[simp, grind =]
theorem propChannelEstComplexity_apply (N Q : ℕ) :
    propChannelEstComplexity N Q = 2 * N * Q := by
  rfl

/-- Computational complexity (in real-valued multiplications) of the benchmark alternating
optimization (AO) algorithm for joint transmit power allocation and RIS reflection optimization
with `N_i` iterations, `M` RIS elements, `L_r` reflected taps, and `N` subcarriers:
`N_i * M * (4 * M * L_r + N * (6 * L_r + 2) + 4)` (matching the compiled summary formula in
Section IV-A, `bare_jrnl_comsoc.tex` line 108, where the term-by-term breakdown writes
`N * (6 * L_r + 1)` for power allocation while the summary includes the `+ N` rate calculation;
Section V line 170 also writes "RIS elements $N$" for `M`). -/
def aoReflectionOptComplexity (N_i M L_r N : ℕ) : ℕ :=
  N_i * M * (4 * M * L_r + N * (6 * L_r + 2) + 4)

/-- Definitional formula for `aoReflectionOptComplexity`. -/
theorem aoReflectionOptComplexity_def (N_i M L_r N : ℕ) :
    aoReflectionOptComplexity N_i M L_r N =
      N_i * M * (4 * M * L_r + N * (6 * L_r + 2) + 4) := by
  rfl

/-- Evaluation lemma for `aoReflectionOptComplexity`. -/
@[simp, grind =]
theorem aoReflectionOptComplexity_apply (N_i M L_r N : ℕ) :
    aoReflectionOptComplexity N_i M L_r N =
      N_i * M * (4 * M * L_r + N * (6 * L_r + 2) + 4) := by
  rfl

/-- Computational complexity (in real-valued multiplications) of the proposed reflection
optimization across `Q` training slots with `N` subcarriers and `L_r` reflected channel taps:
`Q * N * (6 * L_r + 2)`. -/
def propReflectionOptComplexity (Q N L_r : ℕ) : ℕ :=
  Q * N * (6 * L_r + 2)

/-- Definitional formula for `propReflectionOptComplexity`. -/
theorem propReflectionOptComplexity_def (Q N L_r : ℕ) :
    propReflectionOptComplexity Q N L_r = Q * N * (6 * L_r + 2) := by
  rfl

/-- Evaluation lemma for `propReflectionOptComplexity`. -/
@[simp, grind =]
theorem propReflectionOptComplexity_apply (Q N L_r : ℕ) :
    propReflectionOptComplexity Q N L_r = Q * N * (6 * L_r + 2) := by
  rfl

/-- Equivalence characterization for when the proposed composite channel estimation has at most the
complexity of conventional separate channel estimation (`0 < N`): `Q ≤ M + 1`. -/
theorem propChannelEstComplexity_le_conv_iff {N : ℕ} (hN : 0 < N) (Q M : ℕ) :
    propChannelEstComplexity N Q ≤ convChannelEstComplexity N M ↔ Q ≤ M + 1 := by
  rw [propChannelEstComplexity_apply, convChannelEstComplexity_apply]
  exact Nat.mul_le_mul_left_iff (by omega)

/-- Strict complexity reduction characterization for channel estimation when `0 < N`:
`propChannelEstComplexity N Q < convChannelEstComplexity N M ↔ Q < M + 1`. -/
theorem propChannelEstComplexity_lt_conv_iff {N : ℕ} (hN : 0 < N) (Q M : ℕ) :
    propChannelEstComplexity N Q < convChannelEstComplexity N M ↔ Q < M + 1 := by
  rw [propChannelEstComplexity_apply, convChannelEstComplexity_apply]
  exact Nat.mul_lt_mul_left (by omega)

/-- Strict computational complexity reduction of the proposed reflection optimization over the
alternating optimization (AO) method whenever `1 ≤ N_i`, `1 ≤ M`, and `Q ≤ N_i * M`. -/
theorem propReflectionOptComplexity_lt_ao {Q N_i M L_r N : ℕ} (hNi : 1 ≤ N_i) (hM : 1 ≤ M)
    (hQ : Q ≤ N_i * M) :
    propReflectionOptComplexity Q N L_r < aoReflectionOptComplexity N_i M L_r N := by
  rw [propReflectionOptComplexity_apply, aoReflectionOptComplexity_apply]
  have hNiM : 0 < N_i * M := Nat.mul_pos hNi hM
  have h1 : Q * (N * (6 * L_r + 2)) ≤ (N_i * M) * (N * (6 * L_r + 2)) :=
    Nat.mul_le_mul_right _ hQ
  have h2 : N * (6 * L_r + 2) < 4 * M * L_r + N * (6 * L_r + 2) + 4 := by omega
  have h3 : (N_i * M) * (N * (6 * L_r + 2)) <
      (N_i * M) * (4 * M * L_r + N * (6 * L_r + 2) + 4) :=
    Nat.mul_lt_mul_of_pos_left h2 hNiM
  calc Q * N * (6 * L_r + 2)
      = Q * (N * (6 * L_r + 2)) := Nat.mul_assoc Q N _
    _ < (N_i * M) * (4 * M * L_r + N * (6 * L_r + 2) + 4) := lt_of_le_of_lt h1 h3
    _ = N_i * M * (4 * M * L_r + N * (6 * L_r + 2) + 4) := rfl

/-- Exact numerical benchmark verifying the computational complexity counts for `N = 128`,
`L_r = 5`, `N_i = 3`, `M ∈ {100, 200}`, and `Q ∈ {20, 50, 100}`. -/
theorem section5_complexity_benchmark :
    convChannelEstComplexity 128 100 = 25856 ∧
      convChannelEstComplexity 128 200 = 51456 ∧
      propChannelEstComplexity 128 20 = 5120 ∧
      propChannelEstComplexity 128 50 = 12800 ∧
      propChannelEstComplexity 128 100 = 25600 ∧
      aoReflectionOptComplexity 3 100 5 128 = 1830000 ∧
      aoReflectionOptComplexity 3 200 5 128 = 4860000 ∧
      propReflectionOptComplexity 20 128 5 = 81920 ∧
      propReflectionOptComplexity 50 128 5 = 204800 ∧
      propReflectionOptComplexity 100 128 5 = 409600 := by
  simp only [convChannelEstComplexity_apply, propChannelEstComplexity_apply,
    aoReflectionOptComplexity_apply, propReflectionOptComplexity_apply]
  norm_num

end ComputationalComplexity

/-! ### System Parameters and Effective Achievable Rate -/

section SystemParametersAndEffectiveRate

/-- Effective achievable rate $R_e = (1 - \tau / T) R$ accounting for the training overhead of
$\tau$ pilot slots within a channel coherence block of $T$ symbols. -/
noncomputable def effectiveAchievableRate (τ T : ℕ) (R : ℝ) : ℝ :=
  (1 - (τ : ℝ) / (T : ℝ)) * R

/-- Definitional formula for `effectiveAchievableRate`. -/
theorem effectiveAchievableRate_def (τ T : ℕ) (R : ℝ) :
    effectiveAchievableRate τ T R = (1 - (τ : ℝ) / (T : ℝ)) * R := by
  rfl

/-- Pointwise evaluation of `effectiveAchievableRate`. -/
@[simp, grind =]
theorem effectiveAchievableRate_apply (τ T : ℕ) (R : ℝ) :
    effectiveAchievableRate τ T R = (1 - (τ : ℝ) / (T : ℝ)) * R := by
  rfl

/-- Nonnegativity of `effectiveAchievableRate` whenever the training overhead does not exceed the
channel coherence time (`τ ≤ T`) and `0 ≤ R`. -/
theorem effectiveAchievableRate_nonneg {τ T : ℕ} (hτT : τ ≤ T) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ effectiveAchievableRate τ T R := by
  rw [effectiveAchievableRate_apply]
  have hdiv : (τ : ℝ) / (T : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr hτT) (Nat.cast_nonneg T)
  exact mul_nonneg (sub_nonneg.mpr hdiv) hR

/-- Vanishing of `effectiveAchievableRate` when the training overhead consumes the entire positive
channel coherence block (`τ = T` with `0 < T`). -/
theorem effectiveAchievableRate_eq_zero_of_eq {T : ℕ} (hT : 0 < T) (R : ℝ) :
    effectiveAchievableRate T T R = 0 := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [effectiveAchievableRate_apply, div_self hT_ne, sub_self, zero_mul]

/-- Antitonicity of `effectiveAchievableRate` in the training overhead `τ` for fixed coherence
time `T` and nonnegative rate `R`. -/
theorem effectiveAchievableRate_antitone_overhead {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) (T : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    effectiveAchievableRate τ₂ T R ≤ effectiveAchievableRate τ₁ T R := by
  rw [effectiveAchievableRate_apply, effectiveAchievableRate_apply]
  have hdiv : (τ₁ : ℝ) / (T : ℝ) ≤ (τ₂ : ℝ) / (T : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hτ) (Nat.cast_nonneg T)
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hdiv 1) hR

/-- Monotonicity of `effectiveAchievableRate` in the positive channel coherence time `T` for fixed
training overhead `τ` and nonnegative rate `R`. -/
theorem effectiveAchievableRate_mono_coherenceTime (τ : ℕ) {T₁ T₂ : ℕ} (hT₁ : 0 < T₁)
    (hT : T₁ ≤ T₂) {R : ℝ} (hR : 0 ≤ R) :
    effectiveAchievableRate τ T₁ R ≤ effectiveAchievableRate τ T₂ R := by
  rw [effectiveAchievableRate_apply, effectiveAchievableRate_apply]
  have hdiv : (τ : ℝ) / (T₂ : ℝ) ≤ (τ : ℝ) / (T₁ : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg τ) (Nat.cast_pos.mpr hT₁) (Nat.cast_le.mpr hT)
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hdiv 1) hR

/-- Strict effective-rate superiority of the proposed scheme over the AO benchmark at the AO
training threshold `T = M + 1` whenever `Q ≤ M` and `0 < R_prop`. -/
theorem effectiveAchievableRate_prop_gt_ao_at_ao_threshold {Q M : ℕ} (hQM : Q ≤ M)
    {R_prop : ℝ} (hR : 0 < R_prop) (R_ao : ℝ) :
    effectiveAchievableRate (M + 1) (M + 1) R_ao <
      effectiveAchievableRate Q (M + 1) R_prop := by
  rw [effectiveAchievableRate_eq_zero_of_eq (Nat.succ_pos M) R_ao, effectiveAchievableRate_apply]
  have hT_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  have hlt : (Q : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_of_le hQM)
  have hdiv : (Q : ℝ) / ((M + 1 : ℕ) : ℝ) < 1 := (div_lt_one hT_pos).mpr hlt
  exact mul_pos (sub_pos.mpr hdiv) hR

/-- Multi-path Rician line-of-sight (LoS) power proportion
$\kappa = \gamma / (\gamma + L - 1)$ for linear Rician factor $\gamma$ and `L` channel taps. -/
noncomputable def ricianLosProportion (γ : ℝ) (L : ℕ) : ℝ :=
  γ / (γ + (L : ℝ) - 1)

/-- Definitional formula for `ricianLosProportion`. -/
theorem ricianLosProportion_def (γ : ℝ) (L : ℕ) :
    ricianLosProportion γ L = γ / (γ + (L : ℝ) - 1) := by
  rfl

/-- Pointwise evaluation of `ricianLosProportion`. -/
@[simp, grind =]
theorem ricianLosProportion_apply (γ : ℝ) (L : ℕ) :
    ricianLosProportion γ L = γ / (γ + (L : ℝ) - 1) := by
  rfl

/-- Nonnegativity of `ricianLosProportion` when `0 ≤ γ` and `1 ≤ L`. -/
theorem ricianLosProportion_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {L : ℕ} (hL : 1 ≤ L) :
    0 ≤ ricianLosProportion γ L := by
  rw [ricianLosProportion_apply]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  exact div_nonneg hγ (by linarith)

/-- Upper bound `ricianLosProportion γ L ≤ 1` when `0 ≤ γ` and `1 ≤ L`. -/
theorem ricianLosProportion_le_one {γ : ℝ} (hγ : 0 ≤ γ) {L : ℕ} (hL : 1 ≤ L) :
    ricianLosProportion γ L ≤ 1 := by
  rw [ricianLosProportion_apply]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- For a single-tap link (`L = 1`) with nonzero Rician factor `γ ≠ 0`, the LoS proportion equals
`1`. -/
theorem ricianLosProportion_of_one {γ : ℝ} (hγ : γ ≠ 0) :
    ricianLosProportion γ 1 = 1 := by
  rw [ricianLosProportion_apply, Nat.cast_one, add_sub_cancel_right, div_self hγ]

/-- High-Rician-factor limit: for any fixed tap count `L`, `ricianLosProportion γ L → 1` as
`γ → atTop`. -/
theorem tendsto_ricianLosProportion_atTop (L : ℕ) :
    Tendsto (fun γ : ℝ ↦ ricianLosProportion γ L) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun γ : ℝ ↦ ((L : ℝ) - 1) / γ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun γ : ℝ ↦ 1 + ((L : ℝ) - 1) / γ) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at hden
  have hlim : Tendsto (fun γ : ℝ ↦ 1 / (1 + ((L : ℝ) - 1) / γ)) atTop (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max (0 : ℝ) (1 - (L : ℝ)))] with γ hγ
  have hγ_pos : 0 < γ := lt_of_le_of_lt (le_max_left _ _) hγ
  have h1 : 1 + ((L : ℝ) - 1) / γ = (γ + (L : ℝ) - 1) / γ := by
    field_simp [hγ_pos.ne']
    ring
  rw [ricianLosProportion_apply, h1, one_div_div]

/-- Distance-dependent large-scale path loss $\rho^2 = C_0 d^{-\alpha}$ with reference path loss
`C₀` at $1\text{ m}$, transmission distance `d`, and path-loss exponent `α`. -/
noncomputable def pathLoss (C₀ d α : ℝ) : ℝ :=
  C₀ * d ^ (-α)

/-- Definitional formula for `pathLoss`. -/
theorem pathLoss_def (C₀ d α : ℝ) :
    pathLoss C₀ d α = C₀ * d ^ (-α) := by
  rfl

/-- Pointwise evaluation of `pathLoss`. -/
@[simp, grind =]
theorem pathLoss_apply (C₀ d α : ℝ) :
    pathLoss C₀ d α = C₀ * d ^ (-α) := by
  rfl

/-- Strict positivity of `pathLoss` whenever `0 < C₀` and `0 < d`. -/
theorem pathLoss_pos {C₀ d : ℝ} (hC₀ : 0 < C₀) (hd : 0 < d) (α : ℝ) :
    0 < pathLoss C₀ d α := by
  rw [pathLoss_apply]
  exact mul_pos hC₀ (Real.rpow_pos_of_pos hd (-α))

/-- At the reference distance `d = 1`, `pathLoss C₀ 1 α` reduces to `C₀`. -/
theorem pathLoss_at_one (C₀ α : ℝ) :
    pathLoss C₀ 1 α = C₀ := by
  rw [pathLoss_apply, Real.one_rpow, mul_one]

/-- Antitonicity of `pathLoss` in the positive transmission distance `d` whenever `0 ≤ C₀` and
`0 ≤ α`. -/
theorem pathLoss_antitone_distance {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁)
    (hd₁₂ : d₁ ≤ d₂) {α : ℝ} (hα : 0 ≤ α) :
    pathLoss C₀ d₂ α ≤ pathLoss C₀ d₁ α := by
  rw [pathLoss_apply, pathLoss_apply]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hd₁ hd₁₂ (neg_nonpos.mpr hα)) hC₀

/-- Concrete witness evaluating `ricianLosProportion`, `pathLoss`, and `effectiveAchievableRate`
on representative link parameters (`L_u = 1`, `L_d = 3`, `γ_d = 1`, `C₀ = 1 / 1000`, `d = 10`,
`α = 2`, `M = 100`, `Q = 20`, `T = 101`). -/
theorem section5_parameters_witness :
    ricianLosProportion 1 1 = 1 ∧
      ricianLosProportion 1 3 = 1 / 3 ∧
      pathLoss (1 / 1000) 10 2 = 1 / 100000 ∧
      effectiveAchievableRate 101 101 2 = 0 ∧
      effectiveAchievableRate 101 101 2 < effectiveAchievableRate 20 101 (3 / 2) := by
  refine ⟨ricianLosProportion_of_one one_ne_zero, ?_, ?_, ?_, ?_⟩
  · rw [ricianLosProportion_apply]
    norm_num
  · rw [pathLoss_apply]
    have hpow : (10 : ℝ) ^ (-2 : ℝ) = ((10 : ℝ) ^ (2 : ℕ))⁻¹ := by
      have h2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [h2, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [hpow]
    norm_num
  · exact effectiveAchievableRate_eq_zero_of_eq (by norm_num) 2
  · exact effectiveAchievableRate_prop_gt_ao_at_ao_threshold (by omega) (by norm_num) 2

end SystemParametersAndEffectiveRate

end Papers.arxiv_2110_12799
