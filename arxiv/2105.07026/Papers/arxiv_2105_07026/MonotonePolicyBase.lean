module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Asadi, Sarah Nurre Pinkley, "A
   Monotone Approximate Dynamic Programming Approach for the Stochastic Scheduling, Allocation,
   and Inventory Replenishment Problem: Applications to Drone and Electric Vehicle Battery Swap
   Stations", arXiv:2105.07026, https://arxiv.org/abs/2105.07026, DOI:
   https://doi.org/10.1287/trsc.2021.1108. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07026.Defs
public import PaperLib.Probability.Decision.FiniteHorizonMDP.SubadditivePolicy

import Mathlib.Tactic.Positivity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Positive Capacity Transition Structure and Repaired Monotone Policy (Section 4.1 & Appendix A)

Positive definitions, capacity transition lemmas, Puterman's Conditions 1, 2, 3, and 5, exact
unrounded and discretized absorbing thresholds, and repaired monotone optimal policy theorems on
operational states for the stochastic SAIRP (`arXiv:2105.07026v1`).

## Main declarations

- `Papers.arxiv_2105_07026.BatterySwapStation.roundGridIndex_eq_iff`,
  `Papers.arxiv_2105_07026.BatterySwapStation.nextCap_eq_zero_iff`,
  `Papers.arxiv_2105_07026.BatterySwapStation.nextCap_eq_succ_iff`: exact rounding thresholds for
  `roundGridIndex` and `nextCap`.
- `Papers.arxiv_2105_07026.BatterySwapStation.capMarginalPMF`,
  `Papers.arxiv_2105_07026.BatterySwapStation.capMarginalPMF_apply_nextCap_eq_one`,
  `Papers.arxiv_2105_07026.BatterySwapStation.lema3_upperTailKernel_eq`: deterministic
  second-dimension marginal transition distribution and upper-tail kernel.
- `Papers.arxiv_2105_07026.BatterySwapStation.lema1_raw`,
  `Papers.arxiv_2105_07026.BatterySwapStation.lema1_nextCap`: monotonicity of capacity
  transitions in $s^2_t$.
- `Papers.arxiv_2105_07026.BatterySwapStation.absorbingRealBound`,
  `Papers.arxiv_2105_07026.BatterySwapStation.absorbingThreshold`,
  `Papers.arxiv_2105_07026.BatterySwapStation.absorbingThresholdCeil`,
  `Papers.arxiv_2105_07026.BatterySwapStation.lema2_raw_lt_threshold_iff_lt_ceil`,
  `Papers.arxiv_2105_07026.BatterySwapStation.lema2`,
  `Papers.arxiv_2105_07026.BatterySwapStation.discretizedAbsorbingRealBound`,
  `Papers.arxiv_2105_07026.BatterySwapStation.lema2_nextCap_eq_zero_iff`: unrounded and
  discretized absorbing thresholds.
- `Papers.arxiv_2105_07026.BatterySwapStation.capCornerVals`,
  `Papers.arxiv_2105_07026.BatterySwapStation.nextCapCorner`,
  `Papers.arxiv_2105_07026.BatterySwapStation.lema4_raw`,
  `Papers.arxiv_2105_07026.BatterySwapStation.lema4_nextCap`: corner capacity ordering.
- `Papers.arxiv_2105_07026.BatterySwapStation.puterman_cond1_reward_mono`,
  `Papers.arxiv_2105_07026.BatterySwapStation.puterman_cond2_upperTail_mono`,
  `Papers.arxiv_2105_07026.BatterySwapStation.puterman_cond3_reward_subadditive`,
  `Papers.arxiv_2105_07026.BatterySwapStation.puterman_cond5_terminal_mono`: Puterman Conditions
  1, 2, 3, and 5.
- `Papers.arxiv_2105_07026.BatterySwapStation.opCapKernel`,
  `Papers.arxiv_2105_07026.BatterySwapStation.thm2_repaired_of_nextCap_invariant`,
  `Papers.arxiv_2105_07026.BatterySwapStation.nextCap_zeroCharge_eq_self`,
  `Papers.arxiv_2105_07026.BatterySwapStation.thm2_repaired_zeroChargeAction`: operational-slice
  transition kernel, grid invariance, and repaired Theorem 1.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2105_07026

namespace BatterySwapStation

variable (st : BatterySwapStation)

/-! ### Exact Rounding Thresholds for `roundGridIndex` and `nextCap` -/

/-- Exact interval characterization of `roundGridIndex x = k` on the $\varepsilon$-grid. -/
lemma roundGridIndex_eq_iff (x : ℝ) (k : ℤ) :
    st.roundGridIndex x = k ↔
      st.threshold + ((k : ℝ) - 1 / 2) * st.eps ≤ x ∧
        x < st.threshold + ((k : ℝ) + 1 / 2) * st.eps := by
  rw [roundGridIndex_def, round_eq, Int.floor_eq_iff]
  have heps : 0 < st.eps := st.eps_pos
  constructor <;> rintro ⟨hlo, hhi⟩
  · have h1 := (le_div_iff₀ heps).mp
      (by linarith : (k : ℝ) - 1 / 2 ≤ (x - st.threshold) / st.eps)
    have h2 := (div_lt_iff₀ heps).mp
      (by linarith : (x - st.threshold) / st.eps < (k : ℝ) + 1 / 2)
    exact ⟨by linarith, by linarith⟩
  · have h1 := (le_div_iff₀ heps).mpr
      (by linarith : ((k : ℝ) - 1 / 2) * st.eps ≤ x - st.threshold)
    have h2 := (div_lt_iff₀ heps).mpr
      (by linarith : x - st.threshold < ((k : ℝ) + 1 / 2) * st.eps)
    exact ⟨by linarith, by linarith⟩

/-- Exact threshold for `roundGridIndex x < 0` (entering the absorbing state). -/
lemma roundGridIndex_lt_zero_iff (x : ℝ) :
    st.roundGridIndex x < 0 ↔ x < st.threshold - st.eps / 2 := by
  rw [roundGridIndex_def, round_eq, Int.floor_lt, Int.cast_zero]
  have heps : 0 < st.eps := st.eps_pos
  constructor <;> intro h
  · have h1 := (div_lt_iff₀ heps).mp
      (by linarith : (x - st.threshold) / st.eps < -(1 / 2 : ℝ))
    linarith
  · have h1 := (div_lt_iff₀ heps).mpr
      (by linarith : x - st.threshold < (-(1 / 2 : ℝ)) * st.eps)
    linarith

/-- Exact threshold for `0 ≤ roundGridIndex x` (remaining in operational states). -/
lemma roundGridIndex_nonneg_iff (x : ℝ) :
    0 ≤ st.roundGridIndex x ↔ st.threshold - st.eps / 2 ≤ x := by
  rw [← not_lt, st.roundGridIndex_lt_zero_iff, not_lt]

/-- Exact threshold for `nextCap s2 a = 0` from an operational state `s2 ≠ 0`. -/
lemma nextCap_eq_zero_iff {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0) (a : ℤ × ℕ) :
    st.nextCap s2 a = 0 ↔ st.rawNextCap s2 a < st.threshold - st.eps / 2 := by
  simp only [nextCap_def, hs2, ↓reduceIte]
  rw [← st.roundGridIndex_lt_zero_iff]
  split_ifs with h
  · have hne : (⟨min (st.roundGridIndex (st.rawNextCap s2 a)).toNat st.gridSteps + 1,
        by omega⟩ : Fin (st.gridSteps + 2)) ≠ 0 := by
      simp [Fin.ext_iff]
    exact ⟨fun heq ↦ absurd heq hne, fun hlt ↦ absurd h (not_le.mpr hlt)⟩
  · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩

/-- Helper reducing `nextCap` to `⟨k + 1, _⟩` when `roundGridIndex = k` and `k ≤ gridSteps`. -/
lemma nextCap_eq_succ_of_roundGridIndex {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0)
    {a : ℤ × ℕ} {k : ℕ} (hk : k ≤ st.gridSteps)
    (hidx : st.roundGridIndex (st.rawNextCap s2 a) = (k : ℤ)) :
    st.nextCap s2 a = ⟨k + 1, by omega⟩ := by
  simp only [nextCap_def, hs2, ↓reduceIte, hidx]
  have h0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  simp only [h0, ↓reduceIte, Int.toNat_natCast, min_eq_left hk]

/-- Exact characterization of interior operational `nextCap` outputs (`k < gridSteps`). -/
lemma nextCap_eq_succ_iff {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0) (a : ℤ × ℕ)
    {k : ℕ} (hk : k < st.gridSteps) :
    st.nextCap s2 a = ⟨k + 1, by omega⟩ ↔
      st.roundGridIndex (st.rawNextCap s2 a) = (k : ℤ) := by
  constructor
  · intro heq
    simp only [nextCap_def, hs2, ↓reduceIte] at heq
    split_ifs at heq with h0
    · have hval : min (st.roundGridIndex (st.rawNextCap s2 a)).toNat st.gridSteps + 1 = k + 1 :=
        congrArg Fin.val heq
      omega
    · exact False.elim (Nat.succ_ne_zero k (congrArg Fin.val heq).symm)
  · exact fun hidx ↦ st.nextCap_eq_succ_of_roundGridIndex hs2 hk.le hidx

/-! ### Marginal Capacity Kernel and Compiled Lemma 4 -/

/-- Marginal capacity transition PMF on $S^2$ for fixed charge state $s^1_t$ and
recharging/discharging action $a^1_t$. -/
def capMarginalPMF (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (t : ℕ)
    (s2 : Fin (st.gridSteps + 2)) (a2 : ℕ) : PMF (Fin (st.gridSteps + 2)) :=
  (st.transitionPMF t (s1, s2) (a1, a2)).map Prod.snd

lemma capMarginalPMF_def (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (t : ℕ)
    (s2 : Fin (st.gridSteps + 2)) (a2 : ℕ) :
    st.capMarginalPMF s1 a1 t s2 a2 =
      (st.transitionPMF t (s1, s2) (a1, a2)).map Prod.snd := (rfl)

/-- On the second coordinate $S^2$, `capMarginalPMF` collapses to a point mass at `nextCap`. -/
@[simp, grind =]
lemma capMarginalPMF_eq_pure (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (t : ℕ)
    (s2 : Fin (st.gridSteps + 2)) (a2 : ℕ) :
    st.capMarginalPMF s1 a1 t s2 a2 = PMF.pure (st.nextCap s2 (a1, a2)) := by
  rw [capMarginalPMF_def, transitionPMF_def, ProbabilityTheory.fhDisturbanceKernel_def,
    PMF.map_comp]
  exact PMF.map_const (st.cappedDemand t) (st.nextCap s2 (a1, a2))

/-- Point-mass concentration of `capMarginalPMF`: the marginal transition kernel
places probability mass `1` on `st.nextCap s2 (a1, a2)`. -/
theorem capMarginalPMF_apply_nextCap_eq_one (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (t : ℕ)
    (s2 : Fin (st.gridSteps + 2)) (a2 : ℕ) :
    (st.capMarginalPMF s1 a1 t s2 a2 (st.nextCap s2 (a1, a2))).toReal = 1 := by
  rw [st.capMarginalPMF_eq_pure, PMF.pure_apply_self, ENNReal.toReal_one]

/-- Compiled Lemma 4 (`\label{lema3}`, `TS_Manuscript.tex:1147`): the upper-tail kernel
$q_t(k \mid s^2_t, a^2_t)$ on $S^2$ is the $\{0, 1\}$-valued indicator of
$k \le f^2(s^2_t, a^1_t, a^2_t)$. -/
theorem lema3_upperTailKernel_eq (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (t : ℕ)
    (k s2 : Fin (st.gridSteps + 2)) (a2 : ℕ) :
    ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k s2 a2 =
      if k ≤ st.nextCap s2 (a1, a2) then 1 else 0 := by
  rw [ProbabilityTheory.upperTailKernel_apply, ProbabilityTheory.pmfUpperTail_def,
    st.capMarginalPMF_eq_pure, Finset.sum_filter]
  rw [Finset.sum_eq_single (st.nextCap s2 (a1, a2))]
  · by_cases hk : k ≤ st.nextCap s2 (a1, a2) <;> simp [hk]
  · intro j _ hj
    split_ifs <;> simp [PMF.pure_apply, hj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-! ### Compiled Lemma 2 -/

/-- Compiled Lemma 2, unrounded form (`\label{lema1}`, `TS_Manuscript.tex:1063`): for $a^2_t \le M$
and fixed $(s^1_t, a^1_t, a^2_t)$, `rawNextCap` is monotone non-decreasing in $s^2_t$. -/
theorem lema1_raw {s2' s2 : Fin (st.gridSteps + 2)} (hs : s2' ≤ s2)
    (a1 : ℤ) {a2 : ℕ} (ha2 : a2 ≤ st.batteries) :
    st.rawNextCap s2' (a1, a2) ≤ st.rawNextCap s2 (a1, a2) := by
  rw [rawNextCap_eq_simplified, rawNextCap_eq_simplified]
  have hM : (0 : ℝ) < st.batteries := Nat.cast_pos.mpr st.batteries_pos
  have hMa2 : 0 ≤ (st.batteries : ℝ) - (a2 : ℝ) := by
    have : (a2 : ℝ) ≤ st.batteries := by exact_mod_cast ha2
    linarith
  have hcap : st.capVal s2' ≤ st.capVal s2 := st.capVal_mono hs
  gcongr

/-- Compiled Lemma 2, rounded form (`\label{lema1}`, `TS_Manuscript.tex:1063`): for $a^2_t \le M$
and fixed $(s^1_t, a^1_t, a^2_t)$, `nextCap` is monotone non-decreasing in $s^2_t$. -/
theorem lema1_nextCap {s2' s2 : Fin (st.gridSteps + 2)} (hs : s2' ≤ s2)
    (a1 : ℤ) {a2 : ℕ} (ha2 : a2 ≤ st.batteries) :
    st.nextCap s2' (a1, a2) ≤ st.nextCap s2 (a1, a2) :=
  st.nextCap_mono_s2 ha2 hs

/-! ### Compiled Lemma 3 -/

/-- Continuous replacement threshold
$\frac{\delta^C (a^{1+}_t + a^{1-}_t) - M(s^2_t - \theta)}{1 - s^2_t}$ from compiled Lemma 3. -/
def absorbingRealBound (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) : ℝ :=
  (st.degradation * ((posAction a1 : ℝ) + (negAction a1 : ℝ)) -
      (st.batteries : ℝ) * (st.capVal s2 - st.threshold)) /
    (1 - st.capVal s2)

lemma absorbingRealBound_def (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) :
    st.absorbingRealBound s2 a1 =
      (st.degradation * ((posAction a1 : ℝ) + (negAction a1 : ℝ)) -
          (st.batteries : ℝ) * (st.capVal s2 - st.threshold)) /
        (1 - st.capVal s2) := (rfl)

/-- Floor threshold $\xi = \lfloor \cdot \rfloor$ stated in compiled Lemma 3. -/
def absorbingThreshold (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) : ℤ :=
  Int.floor (st.absorbingRealBound s2 a1)

lemma absorbingThreshold_def (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) :
    st.absorbingThreshold s2 a1 = Int.floor (st.absorbingRealBound s2 a1) := (rfl)

/-- Ceiling threshold $\lceil \cdot \rceil$ giving the exact equivalence for `< threshold`. -/
def absorbingThresholdCeil (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) : ℤ :=
  Int.ceil (st.absorbingRealBound s2 a1)

lemma absorbingThresholdCeil_def (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) :
    st.absorbingThresholdCeil s2 a1 = Int.ceil (st.absorbingRealBound s2 a1) := (rfl)

/-- Sharp equivalence for unrounded capacity falling below $\theta$ when $s^2_t < 1$. -/
theorem lema2_raw_lt_threshold_iff_lt_ceil {s2 : Fin (st.gridSteps + 2)}
    (hs2 : s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩) (a1 : ℤ) (a2 : ℕ) :
    st.rawNextCap s2 (a1, a2) < st.threshold ↔ (a2 : ℤ) < ⌈st.absorbingRealBound s2 a1⌉ := by
  have hM : (0 : ℝ) < st.batteries := Nat.cast_pos.mpr st.batteries_pos
  have hcap : st.capVal s2 < 1 := (st.capVal_strictMono hs2).trans_eq st.capVal_top
  have hden : 0 < 1 - st.capVal s2 := sub_pos.mpr hcap
  have hreal : st.rawNextCap s2 (a1, a2) < st.threshold ↔
      (a2 : ℝ) < st.absorbingRealBound s2 a1 := by
    rw [rawNextCap_eq_simplified, absorbingRealBound_def, div_lt_iff₀ hM, lt_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  rw [hreal, Int.lt_ceil]
  norm_cast

/-- Compiled Lemma 3 (`\label{lema2}`, `TS_Manuscript.tex:1109`): replacing fewer than
$\xi = \lfloor \cdot \rfloor$ batteries causes unrounded next capacity `rawNextCap` to fall below
$\theta$ (when $s^2_t < 1$). -/
theorem lema2 {s2 : Fin (st.gridSteps + 2)}
    (hs2 : s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩) (a1 : ℤ) (a2 : ℕ)
    (ha2 : (a2 : ℤ) < st.absorbingThreshold s2 a1) :
    st.rawNextCap s2 (a1, a2) < st.threshold := by
  have hceil : st.absorbingThreshold s2 a1 ≤ ⌈st.absorbingRealBound s2 a1⌉ := by
    rw [absorbingThreshold_def]
    exact Int.floor_le_ceil _
  exact (st.lema2_raw_lt_threshold_iff_lt_ceil hs2 a1 a2).mpr (ha2.trans_le hceil)

/-- Discretized continuous replacement threshold
$\frac{\delta^C (a^{1+}_t + a^{1-}_t) - M(s^2_t - (\theta - \varepsilon/2))}{1 - s^2_t}$
for rounded grid absorption (`nextCap = 0`). -/
def discretizedAbsorbingRealBound (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) : ℝ :=
  (st.degradation * ((posAction a1 : ℝ) + (negAction a1 : ℝ)) -
      (st.batteries : ℝ) * (st.capVal s2 - (st.threshold - st.eps / 2))) /
    (1 - st.capVal s2)

lemma discretizedAbsorbingRealBound_def (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) :
    st.discretizedAbsorbingRealBound s2 a1 =
      (st.degradation * ((posAction a1 : ℝ) + (negAction a1 : ℝ)) -
          (st.batteries : ℝ) * (st.capVal s2 - (st.threshold - st.eps / 2))) /
        (1 - st.capVal s2) := (rfl)

/-- Sharp discretized Lemma 3: from an operational state $s^2_t \in [\theta, 1)$,
the rounded next capacity `nextCap s2 (a1, a2)` enters the absorbing state $0$ if and only if
$a^2_t < \lceil \mathrm{discretizedAbsorbingRealBound}(s^2_t, a^1_t) \rceil$. -/
theorem lema2_nextCap_eq_zero_iff {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0)
    (hs2lt : s2 < ⟨st.gridSteps + 1, Nat.lt_succ_self _⟩) (a1 : ℤ) (a2 : ℕ) :
    st.nextCap s2 (a1, a2) = 0 ↔ (a2 : ℤ) < ⌈st.discretizedAbsorbingRealBound s2 a1⌉ := by
  have hM : (0 : ℝ) < st.batteries := Nat.cast_pos.mpr st.batteries_pos
  have hcap : st.capVal s2 < 1 := (st.capVal_strictMono hs2lt).trans_eq st.capVal_top
  have hden : 0 < 1 - st.capVal s2 := sub_pos.mpr hcap
  rw [st.nextCap_eq_zero_iff hs2 (a1, a2)]
  have hreal : st.rawNextCap s2 (a1, a2) < st.threshold - st.eps / 2 ↔
      (a2 : ℝ) < st.discretizedAbsorbingRealBound s2 a1 := by
    rw [rawNextCap_eq_simplified, discretizedAbsorbingRealBound_def,
      div_lt_iff₀ hM, lt_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  rw [hreal, Int.lt_ceil]
  norm_cast

/-! ### Definition 1 & Compiled Lemma 5 -/

private lemma rawNextCap_mono_a2 (s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) {a2' a2 : ℕ}
    (ha : a2' ≤ a2) :
    st.rawNextCap s2 (a1, a2') ≤ st.rawNextCap s2 (a1, a2) := by
  rw [rawNextCap_eq_simplified, rawNextCap_eq_simplified]
  have hM : (0 : ℝ) < st.batteries := Nat.cast_pos.mpr st.batteries_pos
  have hs1 : st.capVal s2 ≤ 1 := st.capVal_le_one s2
  have ha' : (a2' : ℝ) ≤ a2 := by exact_mod_cast ha
  refine div_le_div_of_nonneg_right ?_ hM.le
  nlinarith

/-- The four unrounded corner capacity values $(j^2_A, j^2_B, j^2_C, j^2_D)$ from Definition 1
(`\label{Def1}`, `TS_Manuscript.tex:1185`) for $\widetilde{s^2_t} \le s^2_t$ and
$\widetilde{a^2_t} \le a^2_t$. -/
def capCornerVals (s2' s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2' a2 : ℕ) :
    ℝ × ℝ × ℝ × ℝ :=
  (st.rawNextCap s2 (a1, a2), st.rawNextCap s2' (a1, a2),
    st.rawNextCap s2 (a1, a2'), st.rawNextCap s2' (a1, a2'))

lemma capCornerVals_def (s2' s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2' a2 : ℕ) :
    st.capCornerVals s2' s2 a1 a2' a2 =
      (st.rawNextCap s2 (a1, a2), st.rawNextCap s2' (a1, a2),
        st.rawNextCap s2 (a1, a2'), st.rawNextCap s2' (a1, a2')) := (rfl)

/-- The four discretized grid corner capacity states $(j^2_A, j^2_B, j^2_C, j^2_D)$ under
`nextCap` (`\label{Def1}`, `TS_Manuscript.tex:1185`). -/
def nextCapCorner (s2' s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2' a2 : ℕ) :
    Fin (st.gridSteps + 2) × Fin (st.gridSteps + 2) ×
      Fin (st.gridSteps + 2) × Fin (st.gridSteps + 2) :=
  (st.nextCap s2 (a1, a2), st.nextCap s2' (a1, a2),
    st.nextCap s2 (a1, a2'), st.nextCap s2' (a1, a2'))

lemma nextCapCorner_def (s2' s2 : Fin (st.gridSteps + 2)) (a1 : ℤ) (a2' a2 : ℕ) :
    st.nextCapCorner s2' s2 a1 a2' a2 =
      (st.nextCap s2 (a1, a2), st.nextCap s2' (a1, a2),
        st.nextCap s2 (a1, a2'), st.nextCap s2' (a1, a2')) := (rfl)

/-- Compiled Lemma 5, unrounded form (`\label{lema4}`, `TS_Manuscript.tex:1205`):
$j^2_A \ge \max(j^2_B, j^2_C) \ge \min(j^2_B, j^2_C) \ge j^2_D$ for $a^2_t \le M$. -/
theorem lema4_raw {s2' s2 : Fin (st.gridSteps + 2)} (hs : s2' ≤ s2)
    (a1 : ℤ) {a2' a2 : ℕ} (ha : a2' ≤ a2) (ha2 : a2 ≤ st.batteries) :
    let (j2A, j2B, j2C, j2D) := st.capCornerVals s2' s2 a1 a2' a2
    max j2B j2C ≤ j2A ∧ min j2B j2C ≤ max j2B j2C ∧ j2D ≤ min j2B j2C := by
  dsimp only [capCornerVals]
  exact ⟨max_le (st.lema1_raw hs a1 ha2) (st.rawNextCap_mono_a2 s2 a1 ha), min_le_max,
    le_min (st.rawNextCap_mono_a2 s2' a1 ha) (st.lema1_raw hs a1 (ha.trans ha2))⟩

/-- Compiled Lemma 5, discretized form (`\label{lema4}`, `TS_Manuscript.tex:1205`):
$j^2_A \ge \max(j^2_B, j^2_C) \ge \min(j^2_B, j^2_C) \ge j^2_D$ on the capacity grid. -/
theorem lema4_nextCap {s2' s2 : Fin (st.gridSteps + 2)} (hs : s2' ≤ s2)
    (a1 : ℤ) {a2' a2 : ℕ} (ha : a2' ≤ a2) (ha2 : a2 ≤ st.batteries) :
    let (j2A, j2B, j2C, j2D) := st.nextCapCorner s2' s2 a1 a2' a2
    max j2B j2C ≤ j2A ∧ min j2B j2C ≤ max j2B j2C ∧ j2D ≤ min j2B j2C := by
  dsimp only [nextCapCorner]
  exact ⟨max_le (st.lema1_nextCap hs a1 ha2) (st.nextCap_mono_a2 s2 a1 ha), min_le_max,
    le_min (st.nextCap_mono_a2 s2' a1 ha) (st.lema1_nextCap hs a1 (ha.trans ha2))⟩

/-! ### Puterman's Conditions 1, 2, 3, and 5 -/

/-- Puterman Condition 1 (`TS_Manuscript.tex:1294`): on operational states $s^2_t \neq 0$,
`expectedReward` is monotone non-decreasing in $s^2_t$. -/
theorem puterman_cond1_reward_mono (t : ℕ) (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (a2 : ℕ)
    {s2' s2 : Fin (st.gridSteps + 2)} (hs2' : s2' ≠ 0) (hs : s2' ≤ s2) :
    st.expectedReward t (s1, s2') (a1, a2) ≤ st.expectedReward t (s1, s2) (a1, a2) := by
  have hs2 : s2 ≠ 0 := fun h ↦ hs2' (Fin.le_zero_iff.mp (h ▸ hs))
  rw [expectedReward_def, expectedReward_def, ProbabilityTheory.fhDisturbanceReward_def,
    ProbabilityTheory.fhDisturbanceReward_def]
  refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [realizedReward_def, hs2', hs2, ↓reduceIte]
  have hswap : st.swapRate s2' ≤ st.swapRate s2 := st.swapRate_mono hs
  gcongr

/-- Puterman Condition 2 (`TS_Manuscript.tex:1309`): the upper-tail kernel
$q_t(k \mid s^2_t, a^2_t)$ is monotone non-decreasing in $s^2_t$ when $a^2_t \le M$. -/
theorem puterman_cond2_upperTail_mono (s1 : Fin (st.batteries + 1)) (a1 : ℤ) (t : ℕ)
    (k : Fin (st.gridSteps + 2)) {a2 : ℕ} (ha2 : a2 ≤ st.batteries) :
    Monotone (fun s2 ↦
      ProbabilityTheory.upperTailKernel (st.capMarginalPMF s1 a1 t) k s2 a2) := by
  intro s2' s2 hs
  dsimp only
  rw [st.lema3_upperTailKernel_eq, st.lema3_upperTailKernel_eq]
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 (h1.trans (st.lema1_nextCap hs a1 ha2)))
  · exact zero_le_one
  · exact le_rfl

private lemma expectedReward_eq_sep (t : ℕ) (s1 : Fin (st.batteries + 1)) (a1 : ℤ)
    {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0) (a2 : ℕ) :
    st.expectedReward t (s1, s2) (a1, a2) =
      (∑ d : Fin (st.batteries + 1), (st.cappedDemand t d).toReal *
        (st.swapRate s2 * ((min d.1 (s1.1 - negAction a1) : ℕ) : ℝ) -
          st.chargeCost t * (posAction a1 : ℝ) +
          st.dischargeRev t * (negAction a1 : ℝ))) -
        st.replaceCost t * (a2 : ℝ) := by
  rw [expectedReward_def, ProbabilityTheory.fhDisturbanceReward_def]
  simp only [realizedReward_def, hs2, ↓reduceIte, sub_eq_add_neg, mul_add]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Puterman Condition 3 (`TS_Manuscript.tex:1316`): on operational states $s^2_t \neq 0$,
`expectedReward` is separable and hence subadditive on $S^2_{>0} \times A'$. -/
theorem puterman_cond3_reward_subadditive (t : ℕ) (s1 : Fin (st.batteries + 1)) (a1 : ℤ)
    (A' : Set ℕ) :
    ProbabilityTheory.IsSubadditiveOn A'
      (fun s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} ↦
        fun a2 : ℕ ↦ st.expectedReward t (s1, s2.1) (a1, a2)) := by
  intro s2' s2 _ a2' _ a2 _ _
  simp only [st.expectedReward_eq_sep t s1 a1 s2'.2, st.expectedReward_eq_sep t s1 a1 s2.2]
  linarith

/-- Puterman Condition 5 (`TS_Manuscript.tex:1377`): `terminalReward` is monotone non-decreasing
in $s^2_N$ across all of $S^2$. -/
theorem puterman_cond5_terminal_mono (s1 : Fin (st.batteries + 1)) :
    Monotone (fun s2 ↦ st.terminalReward (s1, s2)) := by
  intro s2' s2 hs
  dsimp only
  by_cases hs2' : s2' = 0
  · subst hs2'
    rw [st.terminalReward_absorbing]
    exact st.terminalReward_nonneg (s1, s2)
  · have hs2 : s2 ≠ 0 := fun h ↦ hs2' (Fin.le_zero_iff.mp (h ▸ hs))
    simp only [terminalReward_def, hs2', hs2, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (st.swapRate_mono hs) (Nat.cast_nonneg _)

/-! ### Operational-Slice Kernel and Repaired Theorem 1 -/

/-- Operational-state transition kernel on `{s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}` at fixed
$a^1_t$, matching `capMarginalPMF` whenever `nextCap s2.1 (a1, a2) ≠ 0`. -/
def opCapKernel (a1 : ℤ) (s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}) (a2 : ℕ) :
    PMF {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} :=
  if h : st.nextCap s2.1 (a1, a2) ≠ 0 then
    PMF.pure ⟨st.nextCap s2.1 (a1, a2), h⟩
  else
    PMF.pure ⟨⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩,
      fun h0 ↦ absurd (congrArg Fin.val h0) (by simp)⟩

lemma opCapKernel_def (a1 : ℤ) (s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}) (a2 : ℕ) :
    st.opCapKernel a1 s2 a2 =
      if h : st.nextCap s2.1 (a1, a2) ≠ 0 then
        PMF.pure ⟨st.nextCap s2.1 (a1, a2), h⟩
      else
        PMF.pure ⟨⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩,
          fun h0 ↦ absurd (congrArg Fin.val h0) (by simp)⟩ := (rfl)

lemma opCapKernel_eq_pure {a1 : ℤ} {s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}} {a2 : ℕ}
    (h : st.nextCap s2.1 (a1, a2) ≠ 0) :
    st.opCapKernel a1 s2 a2 = PMF.pure ⟨st.nextCap s2.1 (a1, a2), h⟩ := by
  rw [opCapKernel_def]
  split_ifs
  rfl

/-- Under `nextCap s2.1 (a1, a2) ≠ 0`, pushing `opCapKernel` forward along `Subtype.val` recovers
`capMarginalPMF` identically. -/
lemma opCapKernel_map_val_eq (s1 : Fin (st.batteries + 1)) {a1 : ℤ} (t : ℕ)
    {s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}} {a2 : ℕ}
    (h : st.nextCap s2.1 (a1, a2) ≠ 0) :
    (st.opCapKernel a1 s2 a2).map Subtype.val = st.capMarginalPMF s1 a1 t s2.1 a2 := by
  rw [st.opCapKernel_eq_pure h, PMF.pure_map, st.capMarginalPMF_eq_pure]

private lemma upperTailKernel_opCapKernel_eq {a1 : ℤ}
    {s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}} {a2 : ℕ}
    (h : st.nextCap s2.1 (a1, a2) ≠ 0)
    (k : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0}) :
    ProbabilityTheory.upperTailKernel (st.opCapKernel a1) k s2 a2 =
      if k.1 ≤ st.nextCap s2.1 (a1, a2) then 1 else 0 := by
  rw [ProbabilityTheory.upperTailKernel_apply, ProbabilityTheory.pmfUpperTail_def,
    st.opCapKernel_eq_pure h, Finset.sum_filter]
  let dst : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} := ⟨st.nextCap s2.1 (a1, a2), h⟩
  rw [Finset.sum_eq_single dst]
  · have hkd : k ≤ dst ↔ k.1 ≤ st.nextCap s2.1 (a1, a2) := Iff.rfl
    by_cases hk : k.1 ≤ st.nextCap s2.1 (a1, a2) <;> simp [dst, hk, hkd]
  · intro j _ hj
    have hne : j ≠ ⟨st.nextCap s2.1 (a1, a2), h⟩ := hj
    split_ifs <;> simp [PMF.pure_apply, hne]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Repaired Theorem 1, conditional on operational closure and exact `nextCap`
grid invariance across $A' = \{0, \dots, U\}$: Puterman's five conditions hold on the operational
slice, so `topkisMaxRule` and `topkisMinRule` are Bellman-greedy optimal and antitone in $s^2_t$. -/
theorem thm2_repaired_of_nextCap_invariant (s1 : Fin (st.batteries + 1)) (a1 : ℤ)
    (U : ℕ) (hU : U ≤ st.batteries - s1.1)
    (hnonabs : ∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
      ∀ a2 ∈ Finset.range (U + 1), st.nextCap s2.1 (a1, a2) ≠ 0)
    (hinv : ∀ s2 : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0},
      ∀ a2 ∈ Finset.range (U + 1), ∀ a2' ∈ Finset.range (U + 1),
        st.nextCap s2.1 (a1, a2) = st.nextCap s2.1 (a1, a2')) :
    let A' : Finset ℕ := Finset.range (U + 1)
    let hA' : A'.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos U)⟩
    let hfeas : ℕ → {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → A'.Nonempty := fun _ _ ↦ hA'
    let P : ℕ → {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ →
        PMF {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} := fun _ ↦ st.opCapKernel a1
    let r : ℕ → {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ → ℝ :=
      fun k s2 a2 ↦ st.expectedReward k (s1, s2.1) (a1, a2)
    let rN : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℝ :=
      fun s2 ↦ st.terminalReward (s1, s2.1)
    let VStar := ProbabilityTheory.fhOptValue (fun _ _ ↦ A') hfeas P r rN st.horizon
    let πMax := fun t ↦ ProbabilityTheory.topkisMaxRule A' hA'
      (ProbabilityTheory.fhActionVal P r t (VStar (t + 1)))
    let πMin := fun t ↦ ProbabilityTheory.topkisMinRule A' hA'
      (ProbabilityTheory.fhActionVal P r t (VStar (t + 1)))
    (∀ t ≤ st.horizon, Monotone (VStar t)) ∧
      (∀ t < st.horizon, ProbabilityTheory.IsSubadditiveOn (A' : Set ℕ)
        (ProbabilityTheory.fhActionVal P r t (VStar (t + 1)))) ∧
      ProbabilityTheory.IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN st.horizon πMax ∧
      ProbabilityTheory.IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN st.horizon πMin ∧
      (∀ t ≤ st.horizon,
        ProbabilityTheory.fhPolicyValue P r rN st.horizon πMax t = VStar t ∧
        ProbabilityTheory.fhPolicyValue P r rN st.horizon πMin t = VStar t) ∧
      (∀ t < st.horizon, Antitone (πMax t) ∧ Antitone (πMin t)) := by
  have : Nonempty {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} :=
    ⟨⟨⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩, fun h0 ↦ absurd (congrArg Fin.val h0) (by simp)⟩⟩
  intro A' hA' hfeas P r rN VStar πMax πMin
  refine ProbabilityTheory.puterman_antitone_optimal_policy A' hA' P r rN st.horizon
    ?_ ?_ ?_ ?_ ?_
  · exact fun t _ a2 _ s2' s2 hs ↦ st.puterman_cond1_reward_mono t s1 a1 a2 s2'.2 hs
  · intro t _ k a2 ha2 s2' s2 hs
    have ha2M : a2 ≤ st.batteries := by
      have ha2U : a2 ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2); omega
    dsimp only [P]
    rw [st.upperTailKernel_opCapKernel_eq (hnonabs s2' a2 ha2) k,
      st.upperTailKernel_opCapKernel_eq (hnonabs s2 a2 ha2) k]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (h1.trans (st.lema1_nextCap hs a1 ha2M)))
    · exact zero_le_one
    · exact le_rfl
  · exact fun t _ ↦ st.puterman_cond3_reward_subadditive t s1 a1 (A' : Set ℕ)
  · intro t _ k s2' s2 hs a2' ha2' a2 ha2 ha
    dsimp only [P]
    rw [st.upperTailKernel_opCapKernel_eq (hnonabs s2 a2 ha2) k,
      st.upperTailKernel_opCapKernel_eq (hnonabs s2' a2' ha2') k,
      st.upperTailKernel_opCapKernel_eq (hnonabs s2 a2' ha2') k,
      st.upperTailKernel_opCapKernel_eq (hnonabs s2' a2 ha2) k,
      hinv s2 a2 ha2 a2' ha2', hinv s2' a2' ha2' a2 ha2]
  · exact fun s2' s2 hs ↦ st.puterman_cond5_terminal_mono s1 hs

/-- Grid-invariance lemma for zero charge action (`a1 = 0`): on every operational state
$s^2 \neq 0$, replacing strictly fewer than $\frac{M \varepsilon}{2(1 - \theta)}$ batteries keeps
`nextCap` equal to `s2` without crossing any half-integer rounding midpoint. -/
theorem nextCap_zeroCharge_eq_self {s2 : Fin (st.gridSteps + 2)} (hs2 : s2 ≠ 0)
    {a2 : ℕ} (ha2 : (a2 : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold))) :
    st.nextCap s2 (0, a2) = s2 := by
  have hs2_pos : 0 < s2.1 := Nat.pos_of_ne_zero (fun h0 ↦ hs2 (Fin.ext h0))
  let k : ℕ := s2.1 - 1
  have hk_lt : k + 1 < st.gridSteps + 2 := by have := s2.2; omega
  have hk : s2 = ⟨k + 1, hk_lt⟩ := Fin.ext (by simp [k]; omega)
  have hk_le : k ≤ st.gridSteps := Nat.lt_succ_iff.mp (Nat.lt_succ_iff.mp hk_lt)
  have hcap : st.capVal s2 = st.threshold + (k : ℝ) * st.eps := by rw [hk, st.capVal_succ]
  have hM : (0 : ℝ) < st.batteries := Nat.cast_pos.mpr st.batteries_pos
  have hraw : st.rawNextCap s2 (0, a2) =
      st.capVal s2 + (a2 : ℝ) * (1 - st.capVal s2) / (st.batteries : ℝ) := by
    rw [rawNextCap_eq_simplified]
    simp only [posAction_zero, negAction_zero, Nat.cast_zero, add_zero, mul_zero, sub_zero]
    field_simp; ring
  have hlo : st.capVal s2 ≤ st.rawNextCap s2 (0, a2) := by
    rw [hraw]
    linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg a2)
      (sub_nonneg.mpr (st.capVal_le_one s2))) hM.le]
  have hhi : st.rawNextCap s2 (0, a2) < st.capVal s2 + st.eps / 2 := by
    rw [hraw]
    have hth1 : 0 < 1 - st.threshold := sub_pos.mpr st.threshold_lt_one
    have hcap_ge : st.threshold ≤ st.capVal s2 := (st.threshold_le_capVal_iff s2).mpr hs2
    have hnum_le := mul_le_mul_of_nonneg_left (show 1 - st.capVal s2 ≤ 1 - st.threshold by linarith)
      (Nat.cast_nonneg a2)
    have hmul := mul_lt_mul_of_pos_right ha2 hth1
    have hrhs : (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) * (1 - st.threshold) =
        (st.batteries : ℝ) * st.eps / 2 := by field_simp
    have hfrac_lt : (a2 : ℝ) * (1 - st.capVal s2) / (st.batteries : ℝ) < st.eps / 2 :=
      (div_lt_iff₀ hM).mpr (by nlinarith)
    linarith
  have hidx : st.roundGridIndex (st.rawNextCap s2 (0, a2)) = (k : ℤ) := by
    refine (st.roundGridIndex_eq_iff _ k).mpr ⟨?_, ?_⟩
    · have : st.threshold + (((k : ℤ) : ℝ) - 1 / 2) * st.eps ≤ st.capVal s2 := by
        rw [hcap, Int.cast_natCast]; nlinarith [st.eps_pos]
      exact this.trans hlo
    · have : st.capVal s2 + st.eps / 2 = st.threshold + (((k : ℤ) : ℝ) + 1 / 2) * st.eps := by
        rw [hcap, Int.cast_natCast]; ring
      linarith
  rw [st.nextCap_eq_succ_of_roundGridIndex hs2 hk_le hidx, ← hk]

/-- Repaired Theorem 1 for zero recharging/discharging ($a^1_t = 0$): under the
strict uniform replacement bound $(U : \mathbb{R}) < \frac{M \varepsilon}{2(1 - \theta)}$, every
replacement action $a^2 \in \{0, \dots, U\}$ preserves the capacity grid state and yields
antitone Bellman-greedy optimal decision rules `topkisMaxRule`/`topkisMinRule` on operational
states. -/
theorem thm2_repaired_zeroChargeAction (s1 : Fin (st.batteries + 1)) (U : ℕ)
    (hU : U ≤ st.batteries - s1.1)
    (hUbound : (U : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold))) :
    let A' : Finset ℕ := Finset.range (U + 1)
    let hA' : A'.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos U)⟩
    let hfeas : ℕ → {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → A'.Nonempty := fun _ _ ↦ hA'
    let P : ℕ → {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ →
        PMF {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} := fun _ ↦ st.opCapKernel 0
    let r : ℕ → {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℕ → ℝ :=
      fun k s2 a2 ↦ st.expectedReward k (s1, s2.1) (0, a2)
    let rN : {s2 : Fin (st.gridSteps + 2) // s2 ≠ 0} → ℝ :=
      fun s2 ↦ st.terminalReward (s1, s2.1)
    let VStar := ProbabilityTheory.fhOptValue (fun _ _ ↦ A') hfeas P r rN st.horizon
    let πMax := fun t ↦ ProbabilityTheory.topkisMaxRule A' hA'
      (ProbabilityTheory.fhActionVal P r t (VStar (t + 1)))
    let πMin := fun t ↦ ProbabilityTheory.topkisMinRule A' hA'
      (ProbabilityTheory.fhActionVal P r t (VStar (t + 1)))
    (∀ t ≤ st.horizon, Monotone (VStar t)) ∧
      (∀ t < st.horizon, ProbabilityTheory.IsSubadditiveOn (A' : Set ℕ)
        (ProbabilityTheory.fhActionVal P r t (VStar (t + 1)))) ∧
      ProbabilityTheory.IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN st.horizon πMax ∧
      ProbabilityTheory.IsFhGreedyPolicy (fun _ _ ↦ A') hfeas P r rN st.horizon πMin ∧
      (∀ t ≤ st.horizon,
        ProbabilityTheory.fhPolicyValue P r rN st.horizon πMax t = VStar t ∧
        ProbabilityTheory.fhPolicyValue P r rN st.horizon πMin t = VStar t) ∧
      (∀ t < st.horizon, Antitone (πMax t) ∧ Antitone (πMin t)) := by
  have ha_lt : ∀ a2 ∈ Finset.range (U + 1),
      (a2 : ℝ) < (st.batteries : ℝ) * st.eps / (2 * (1 - st.threshold)) := fun a2 ha2 ↦
    (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2) : (a2 : ℝ) ≤ U).trans_lt
      hUbound
  exact st.thm2_repaired_of_nextCap_invariant s1 0 U hU
    (fun s2 a2 ha2 ↦ by rw [st.nextCap_zeroCharge_eq_self s2.2 (ha_lt a2 ha2)]; exact s2.2)
    (fun s2 a2 ha2 a2' ha2' ↦ by
      rw [st.nextCap_zeroCharge_eq_self s2.2 (ha_lt a2 ha2),
        st.nextCap_zeroCharge_eq_self s2.2 (ha_lt a2' ha2')])

end BatterySwapStation

end Papers.arxiv_2105_07026

end
end
