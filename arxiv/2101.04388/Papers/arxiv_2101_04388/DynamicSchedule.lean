module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bande, Akshayaa Magesh, Venugopal
   V. Veeravalli, "Dynamic Spectrum Access using Stochastic Multi-User Bandits",
   arXiv:2101.04388 (v1), https://arxiv.org/abs/2101.04388. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Dynamic Super-Epoch Schedule and Time-Varying Regret Primitives (Section V)

This module formalizes the continuous and discrete super-epoch schedules of Algorithm 4, horizon
count bounds $r \le \sqrt{2T}$, Section V dynamic regret constants and upper-bound expressions,
time-varying expected regret functionals, and the changing super-epoch regret bound from Section V
of Meghana Bande, Akshayaa Magesh, and Venugopal V. Veeravalli, *Dynamic Spectrum Access using
Stochastic Multi-User Bandits* (`arXiv:2101.04388v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».superEpochDuration`,
  `Papers.«arxiv-2101.04388».cumulativeSuperEpochTime`,
  `Papers.«arxiv-2101.04388».cumulativeSuperEpochTime_eq`, and
  `Papers.«arxiv-2101.04388».superEpochCount_le_sqrt_two_mul`: continuous super-epoch lengths
  $i \tau$, elapsed time $\tau \frac{r(r+1)}{2}$, and the bound $r \le \sqrt{2T}$.
* `Papers.«arxiv-2101.04388».superEpochOffsetNat`,
  `Papers.«arxiv-2101.04388».superEpochSlotsSet`,
  `Papers.«arxiv-2101.04388».completedSuperEpochs`, and
  `Papers.«arxiv-2101.04388».exists_superEpoch_range_of_le`: discrete super-epoch slot intervals
  $[t_{i-1}, t_i)$ and horizon-free super-epoch indexing.
* `Papers.«arxiv-2101.04388».superEpochEstimationBound`,
  `Papers.«arxiv-2101.04388».dynamicConstC`,
  `Papers.«arxiv-2101.04388».one_div_exp_one_sub_two_lt`,
  `Papers.«arxiv-2101.04388».dynamicStationaryBound`,
  `Papers.«arxiv-2101.04388».dynamicRegretBoundWithTau`,
  `Papers.«arxiv-2101.04388».dynamicRegretBoundDisplay`, and
  `Papers.«arxiv-2101.04388».dynamicRegretBoundTwoSidedLog2`: Section V dynamic regret constants
  and upper-bound formulas (both the display omitting $\tau$ and the proof bounds retaining $\tau$).
* `Papers.«arxiv-2101.04388».dynamicStochasticIntervalRegret`,
  `Papers.«arxiv-2101.04388».dynamicStochasticExpectedRegret`,
  `Papers.«arxiv-2101.04388».dynamicStochasticIntervalRegret_le_mul_cap_mul_card`, and
  `Papers.«arxiv-2101.04388».sum_changingSuperEpoch_stochasticRegret_le_sqrt`: time-varying
  multi-user expected regret and changing super-epoch bound $M N \kappa_T \sqrt{2T}\,\tau$.

## Source correspondence

* Section V (`ref.tex`, `\label{sec:dynm}`, Algorithm 4 `\label{sto:dyn}`, lines 191–246).

## Formalization notes

* In Section V (`ref.tex`, line 218 vs. lines 230 and 245), `dynamicRegretBoundDisplay` omits the
  super-epoch base duration factor $\tau$ derived in lines 230 and 245 (`dynamicRegretBoundWithTau`
  and `dynamicRegretBoundTwoSidedLog2`).
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory

/-! ### Super-Epoch Schedule, Discrete Slot Partition, and Horizon Count Bounds -/

/-- Duration $i \tau$ of the $i$-th super-epoch in Algorithm 4 (`ref.tex`, line 195). -/
def superEpochDuration (τ : ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) * τ

lemma superEpochDuration_def (τ : ℝ) (i : ℕ) :
    superEpochDuration τ i = (i : ℝ) * τ := by rfl

@[simp]
lemma superEpochDuration_zero (τ : ℝ) : superEpochDuration τ 0 = 0 := by
  simp [superEpochDuration_def]

@[simp]
lemma superEpochDuration_one (τ : ℝ) : superEpochDuration τ 1 = τ := by
  simp [superEpochDuration_def]

lemma superEpochDuration_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (i : ℕ) :
    0 ≤ superEpochDuration τ i :=
  mul_nonneg (Nat.cast_nonneg i) hτ

lemma superEpochDuration_le_of_le {τ : ℝ} (hτ : 0 ≤ τ) {i r : ℕ} (hir : i ≤ r) :
    superEpochDuration τ i ≤ (r : ℝ) * τ := by
  rw [superEpochDuration_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hir) hτ

/-- Cumulative time $\tau \sum_{i=1}^r i$ elapsed after completing $r$ super-epochs. -/
def cumulativeSuperEpochTime (τ : ℝ) (r : ℕ) : ℝ :=
  τ * ∑ i ∈ Finset.Icc 1 r, (i : ℝ)

lemma cumulativeSuperEpochTime_def (τ : ℝ) (r : ℕ) :
    cumulativeSuperEpochTime τ r = τ * ∑ i ∈ Finset.Icc 1 r, (i : ℝ) := by rfl

private lemma sum_Icc_one_cast_eq (r : ℕ) :
    (∑ i ∈ Finset.Icc 1 r, (i : ℝ)) = (r : ℝ) * ((r : ℝ) + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos r), ih]
    push_cast
    ring

/-- Closed-form arithmetic series identity $\tau \sum_{i=1}^r i = \tau \frac{r(r+1)}{2}$. -/
theorem cumulativeSuperEpochTime_eq (τ : ℝ) (r : ℕ) :
    cumulativeSuperEpochTime τ r = τ * ((r : ℝ) * ((r : ℝ) + 1) / 2) := by
  rw [cumulativeSuperEpochTime_def, sum_Icc_one_cast_eq]

lemma cumulativeSuperEpochTime_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (r : ℕ) :
    0 ≤ cumulativeSuperEpochTime τ r := by
  rw [cumulativeSuperEpochTime_eq]
  positivity

lemma one_le_cumulativeSuperEpochTime {τ : ℝ} {r : ℕ} (hr : 1 ≤ r) (hτ : 1 ≤ τ) :
    1 ≤ cumulativeSuperEpochTime τ r := by
  rw [cumulativeSuperEpochTime_eq]
  have hr' : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hsum : (1 : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) / 2 := by nlinarith
  nlinarith

/-- Whenever $\tau > 0$ and $\tau \sum_{i=1}^r i \le T$, we have $r^2 \le \frac{2T}{\tau}$. -/
theorem superEpochCount_sq_le_two_mul_div {τ T : ℝ} {r : ℕ}
    (hτ : 0 < τ) (hT : cumulativeSuperEpochTime τ r ≤ T) :
    (r : ℝ) ^ 2 ≤ 2 * T / τ := by
  rw [cumulativeSuperEpochTime_eq] at hT
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hmul : τ * ((r : ℝ) ^ 2 / 2) ≤ T :=
    (mul_le_mul_of_nonneg_left (by nlinarith) hτ.le).trans hT
  rw [le_div_iff₀ hτ]
  linarith

/-- Whenever $\tau > 0$ and $\tau \sum_{i=1}^r i \le T$, we have $r \le \sqrt{2T / \tau}$. -/
theorem superEpochCount_le_sqrt_two_mul_div {τ T : ℝ} {r : ℕ}
    (hτ : 0 < τ) (hT : cumulativeSuperEpochTime τ r ≤ T) :
    (r : ℝ) ≤ Real.sqrt (2 * T / τ) := by
  rw [← Real.sqrt_sq (Nat.cast_nonneg r)]
  exact Real.sqrt_le_sqrt (superEpochCount_sq_le_two_mul_div hτ hT)

/-- Whenever $\tau \ge 1$ and $\tau \sum_{i=1}^r i \le T$, we have $r \le \sqrt{2T}$
(`ref.tex`, line 222). -/
theorem superEpochCount_le_sqrt_two_mul {τ T : ℝ} {r : ℕ}
    (hτ : 1 ≤ τ) (hT : cumulativeSuperEpochTime τ r ≤ T) :
    (r : ℝ) ≤ Real.sqrt (2 * T) := by
  have hτ_pos : 0 < τ := by linarith
  have hT_nonneg : 0 ≤ T := (cumulativeSuperEpochTime_nonneg hτ_pos.le r).trans hT
  exact (superEpochCount_le_sqrt_two_mul_div hτ_pos hT).trans
    (Real.sqrt_le_sqrt (div_le_self (by positivity) hτ))

/-- Discrete cumulative slot offset $\sum_{i=1}^r i \tau_{\mathrm{Nat}}$ after $r$ super-epochs. -/
def superEpochOffsetNat (τNat r : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 r, i * τNat

lemma superEpochOffsetNat_def (τNat r : ℕ) :
    superEpochOffsetNat τNat r = ∑ i ∈ Finset.Icc 1 r, i * τNat := by rfl

@[simp]
lemma superEpochOffsetNat_zero (τNat : ℕ) : superEpochOffsetNat τNat 0 = 0 := by
  simp [superEpochOffsetNat_def]

@[simp]
lemma superEpochOffsetNat_one (τNat : ℕ) : superEpochOffsetNat τNat 1 = τNat := by
  simp [superEpochOffsetNat_def]

lemma superEpochOffsetNat_succ (τNat r : ℕ) :
    superEpochOffsetNat τNat (r + 1) = superEpochOffsetNat τNat r + (r + 1) * τNat := by
  rw [superEpochOffsetNat_def, superEpochOffsetNat_def, Finset.sum_Icc_succ_top (Nat.succ_pos r)]

lemma superEpochOffsetNat_mono (τNat : ℕ) : Monotone (superEpochOffsetNat τNat) :=
  monotone_nat_of_le_succ (fun r ↦ by rw [superEpochOffsetNat_succ]; exact Nat.le_add_right _ _)

theorem cast_superEpochOffsetNat (τNat r : ℕ) :
    (superEpochOffsetNat τNat r : ℝ) = cumulativeSuperEpochTime (τNat : ℝ) r := by
  rw [superEpochOffsetNat_def, cumulativeSuperEpochTime_def, Finset.mul_sum]
  push_cast
  exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)

/-- Discrete slot interval $[t_{i-1}, t_i)$ of the $i$-th super-epoch ($i \ge 1$). -/
def superEpochSlotsSet (τNat i : ℕ) : Finset ℕ :=
  Finset.Ico (superEpochOffsetNat τNat (i - 1)) (superEpochOffsetNat τNat i)

lemma superEpochSlotsSet_def (τNat i : ℕ) :
    superEpochSlotsSet τNat i =
      Finset.Ico (superEpochOffsetNat τNat (i - 1)) (superEpochOffsetNat τNat i) := by rfl

lemma superEpochSlotsSet_eq_Ico_add {τNat i : ℕ} (hi : 1 ≤ i) :
    superEpochSlotsSet τNat i =
      Finset.Ico (superEpochOffsetNat τNat (i - 1))
        (superEpochOffsetNat τNat (i - 1) + i * τNat) := by
  rw [superEpochSlotsSet_def]
  congr 1
  have hi_eq : i = i - 1 + 1 := by omega
  conv_lhs => rw [hi_eq, superEpochOffsetNat_succ]
  rw [← hi_eq]

theorem card_superEpochSlotsSet {τNat i : ℕ} (hi : 1 ≤ i) :
    (superEpochSlotsSet τNat i).card = i * τNat := by
  rw [superEpochSlotsSet_eq_Ico_add hi, Nat.card_Ico, Nat.add_sub_cancel_left]

theorem pairwiseDisjoint_superEpochSlotsSet (τNat r : ℕ) :
    (Finset.Icc 1 r : Set ℕ).PairwiseDisjoint (superEpochSlotsSet τNat) := by
  intro i _ j _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro t hti htj
  rw [superEpochSlotsSet_def, Finset.mem_Ico] at hti htj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := superEpochOffsetNat_mono τNat (show i ≤ j - 1 by omega)
    omega
  · have hle := superEpochOffsetNat_mono τNat (show j ≤ i - 1 by omega)
    omega

theorem biUnion_superEpochSlotsSet (τNat r : ℕ) :
    (Finset.Icc 1 r).biUnion (superEpochSlotsSet τNat) =
      Finset.range (superEpochOffsetNat τNat r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.biUnion_insert, ih]
    ext t
    simp only [Finset.mem_union, superEpochSlotsSet_def, Finset.mem_Ico, Finset.mem_range,
      Nat.add_sub_cancel, superEpochOffsetNat_succ]
    omega

/-- Number of completed super-epochs at slot $t$, defined without knowledge of horizon $T$. -/
def completedSuperEpochs (τNat t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun r ↦ superEpochOffsetNat τNat r ≤ t)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), by simp⟩⟩

private lemma le_superEpochOffsetNat {τNat : ℕ} (hτ : 1 ≤ τNat) (r : ℕ) :
    r ≤ superEpochOffsetNat τNat r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [superEpochOffsetNat_succ]
    have hpos : 1 ≤ (r + 1) * τNat := Nat.mul_pos (Nat.succ_pos r) hτ
    omega

theorem superEpochOffsetNat_completedSuperEpochs_le (τNat t : ℕ) :
    superEpochOffsetNat τNat (completedSuperEpochs τNat t) ≤ t := by
  have hmem := Finset.max'_mem
    ((Finset.range (t + 1)).filter (fun r ↦ superEpochOffsetNat τNat r ≤ t))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos t), by simp⟩⟩
  exact (Finset.mem_filter.mp hmem).2

theorem lt_superEpochOffsetNat_completedSuperEpochs_succ {τNat : ℕ} (hτ : 1 ≤ τNat) (t : ℕ) :
    t < superEpochOffsetNat τNat (completedSuperEpochs τNat t + 1) := by
  by_contra hge
  push Not at hge
  set m := completedSuperEpochs τNat t
  have hm1 : m + 1 ≤ t := (le_superEpochOffsetNat hτ (m + 1)).trans hge
  have hmem : m + 1 ∈ (Finset.range (t + 1)).filter (fun r ↦ superEpochOffsetNat τNat r ≤ t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
  have hle : m + 1 ≤ m := Finset.le_max' _ _ hmem
  omega

theorem one_le_completedSuperEpochs {τNat T : ℕ} (hτ : 1 ≤ τNat) (hT : τNat ≤ T) :
    1 ≤ completedSuperEpochs τNat T := by
  have hmem : 1 ∈ (Finset.range (T + 1)).filter (fun r ↦ superEpochOffsetNat τNat r ≤ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa⟩
  exact Finset.le_max' _ _ hmem

/-- For any horizon $T \ge \tau_{\mathrm{Nat}} \ge 1$, `completedSuperEpochs τNat T ≥ 1` brackets
$T$ inside $[t_r, t_{r+1}]$. -/
theorem exists_superEpoch_range_of_le {τNat T : ℕ} (hτ : 1 ≤ τNat) (hT : τNat ≤ T) :
    ∃ r : ℕ, 1 ≤ r ∧ superEpochOffsetNat τNat r ≤ T ∧ T ≤ superEpochOffsetNat τNat (r + 1) :=
  ⟨completedSuperEpochs τNat T, one_le_completedSuperEpochs hτ hT,
    superEpochOffsetNat_completedSuperEpochs_le τNat T,
    (lt_superEpochOffsetNat_completedSuperEpochs_succ hτ T).le⟩

theorem completedSuperEpochs_eq_of_mem_superEpochSlotsSet {τNat i t : ℕ}
    (hτ : 1 ≤ τNat) (hi : 1 ≤ i) (ht : t ∈ superEpochSlotsSet τNat i) :
    completedSuperEpochs τNat t = i - 1 := by
  rw [superEpochSlotsSet_def, Finset.mem_Ico] at ht
  set m := completedSuperEpochs τNat t
  have hm_le := superEpochOffsetNat_completedSuperEpochs_le τNat t
  have hm_lt := lt_superEpochOffsetNat_completedSuperEpochs_succ hτ t
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · have hMono := superEpochOffsetNat_mono τNat (show m + 1 ≤ i - 1 by omega)
    dsimp only [m] at hMono
    omega
  · have hMono := superEpochOffsetNat_mono τNat (show i ≤ m by omega)
    dsimp only [m] at hMono
    omega

/-! ### Dynamic Regret Constants and Upper-Bound Functions -/

/-- Estimation duration bound $\frac{(M N)^3}{2\Delta^2} \log \tau$ (`ref.tex`, line 195). -/
noncomputable def superEpochEstimationBound (M N : ℕ) (τ Δ : ℝ) : ℝ :=
  ((M : ℝ) * (N : ℝ)) ^ 3 / (2 * Δ ^ 2) * Real.log τ

lemma superEpochEstimationBound_def (M N : ℕ) (τ Δ : ℝ) :
    superEpochEstimationBound M N τ Δ =
      ((M : ℝ) * (N : ℝ)) ^ 3 / (2 * Δ ^ 2) * Real.log τ := by rfl

/-- Base-$2$ estimation duration bound $\frac{(M N)^3}{2\Delta^2} \log_2 \tau$. -/
noncomputable def superEpochEstimationBoundLog2 (M N : ℕ) (τ Δ : ℝ) : ℝ :=
  ((M : ℝ) * (N : ℝ)) ^ 3 / (2 * Δ ^ 2) * Real.logb 2 τ

lemma superEpochEstimationBoundLog2_def (M N : ℕ) (τ Δ : ℝ) :
    superEpochEstimationBoundLog2 M N τ Δ =
      ((M : ℝ) * (N : ℝ)) ^ 3 / (2 * Δ ^ 2) * Real.logb 2 τ := by rfl

/-- Dynamic regret constant $C = \frac{\log \tau}{2\Delta^2} + 1.4$ (`ref.tex`, line 219). -/
noncomputable def dynamicConstC (τ Δ : ℝ) : ℝ :=
  Real.log τ / (2 * Δ ^ 2) + 7 / 5

lemma dynamicConstC_def (τ Δ : ℝ) :
    dynamicConstC τ Δ = Real.log τ / (2 * Δ ^ 2) + 7 / 5 := by rfl

lemma exp_one_sub_two_pos : (0 : ℝ) < Real.exp 1 - 2 := by
  have h := Real.exp_one_gt_d9
  linarith

/-- Exact numerical inequality $\frac{1}{e - 2} < \frac{7}{5} = 1.4$ (`ref.tex`, lines 237–240). -/
theorem one_div_exp_one_sub_two_lt : 1 / (Real.exp 1 - 2) < (7 / 5 : ℝ) := by
  have hexp := Real.exp_one_gt_d9
  rw [div_lt_iff₀ exp_one_sub_two_pos]
  linarith

lemma dynamicConstC_nonneg {τ : ℝ} (hτ : 1 ≤ τ) (Δ : ℝ) : 0 ≤ dynamicConstC τ Δ := by
  rw [dynamicConstC_def]
  have hlog : 0 ≤ Real.log τ := Real.log_nonneg hτ
  positivity

/-- Stationary super-epoch contribution
$(M N)^3 [\sqrt{2T}\,C + \frac{(\sqrt{2T}+1)\log(2T)}{4\Delta^2}]$. -/
noncomputable def dynamicStationaryBound (M N : ℕ) (τ Δ T : ℝ) : ℝ :=
  ((M : ℝ) * (N : ℝ)) ^ 3 *
    (Real.sqrt (2 * T) * dynamicConstC τ Δ +
      (Real.sqrt (2 * T) + 1) * Real.log (2 * T) / (4 * Δ ^ 2))

lemma dynamicStationaryBound_def (M N : ℕ) (τ Δ T : ℝ) :
    dynamicStationaryBound M N τ Δ T =
      ((M : ℝ) * (N : ℝ)) ^ 3 *
        (Real.sqrt (2 * T) * dynamicConstC τ Δ +
          (Real.sqrt (2 * T) + 1) * Real.log (2 * T) / (4 * Δ ^ 2)) := by rfl

/-- Section V proof bound including the factor $\tau$ on the user-change term (`ref.tex`, line
245): $(M N)^3 [\sqrt{2T}\,C + \frac{(\sqrt{2T}+1)\log(2T)}{4\Delta^2}] +
M N \kappa_T \sqrt{2T}\,\tau$. -/
noncomputable def dynamicRegretBoundWithTau (M N : ℕ) (τ Δ T κT : ℝ) : ℝ :=
  dynamicStationaryBound M N τ Δ T + (M : ℝ) * (N : ℝ) * κT * Real.sqrt (2 * T) * τ

lemma dynamicRegretBoundWithTau_def (M N : ℕ) (τ Δ T κT : ℝ) :
    dynamicRegretBoundWithTau M N τ Δ T κT =
      dynamicStationaryBound M N τ Δ T + (M : ℝ) * (N : ℝ) * κT * Real.sqrt (2 * T) * τ := by rfl

/-- Unscaled Theorem 2 display omitting the factor $\tau$ (`ref.tex`, line 218). -/
noncomputable def dynamicRegretBoundDisplay (M N : ℕ) (τ Δ T κT : ℝ) : ℝ :=
  dynamicStationaryBound M N τ Δ T + (M : ℝ) * (N : ℝ) * κT * Real.sqrt (2 * T)

lemma dynamicRegretBoundDisplay_def (M N : ℕ) (τ Δ T κT : ℝ) :
    dynamicRegretBoundDisplay M N τ Δ T κT =
      dynamicStationaryBound M N τ Δ T + (M : ℝ) * (N : ℝ) * κT * Real.sqrt (2 * T) := by rfl

@[simp]
theorem dynamicRegretBoundWithTau_one (M N : ℕ) (Δ T κT : ℝ) :
    dynamicRegretBoundWithTau M N 1 Δ T κT = dynamicRegretBoundDisplay M N 1 Δ T κT := by
  simp [dynamicRegretBoundWithTau_def, dynamicRegretBoundDisplay_def]

/-- Whenever $M, N, \kappa_T, T > 0$ and $\tau > 1$, the unscaled display omitting $\tau$ is
strictly smaller than the proof's bound `dynamicRegretBoundWithTau`. -/
theorem dynamicRegretBoundDisplay_lt_withTau {M N : ℕ} {τ Δ T κT : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hτ : 1 < τ) (hT : 0 < T) (hκ : 0 < κT) :
    dynamicRegretBoundDisplay M N τ Δ T κT < dynamicRegretBoundWithTau M N τ Δ T κT := by
  rw [dynamicRegretBoundDisplay_def, dynamicRegretBoundWithTau_def, add_lt_add_iff_left]
  have hcoeff : 0 < (M : ℝ) * (N : ℝ) * κT * Real.sqrt (2 * T) := by
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqrt : 0 < Real.sqrt (2 * T) := Real.sqrt_pos.mpr (by linarith)
    positivity
  simpa using mul_lt_mul_of_pos_left hτ hcoeff

/-- Base-$2$ two-sided end-to-end dynamic regret upper-bound function:
$(M N)^3 [\sqrt{2T}(S_0 \log_2 \tau + \frac{4}{e-2}) + \frac{(\sqrt{2T}+1) S_0 \log_2(2T)}{2}] +
M N \kappa_T \sqrt{2T}\,\tau$. -/
noncomputable def dynamicRegretBoundTwoSidedLog2 (M N : ℕ) (τ S0 T κT : ℝ) : ℝ :=
  ((M : ℝ) * (N : ℝ)) ^ 3 *
      (Real.sqrt (2 * T) * (S0 * Real.logb 2 τ + 4 / (Real.exp 1 - 2)) +
        (Real.sqrt (2 * T) + 1) * S0 * Real.logb 2 (2 * T) / 2) +
    (M : ℝ) * (N : ℝ) * κT * Real.sqrt (2 * T) * τ

lemma dynamicRegretBoundTwoSidedLog2_def (M N : ℕ) (τ S0 T κT : ℝ) :
    dynamicRegretBoundTwoSidedLog2 M N τ S0 T κT =
      ((M : ℝ) * (N : ℝ)) ^ 3 *
          (Real.sqrt (2 * T) * (S0 * Real.logb 2 τ + 4 / (Real.exp 1 - 2)) +
            (Real.sqrt (2 * T) + 1) * S0 * Real.logb 2 (2 * T) / 2) +
        (M : ℝ) * (N : ℝ) * κT * Real.sqrt (2 * T) * τ := by rfl

/-! ### Time-Varying Multi-User Regret and Changing Super-Epoch Bound -/

/-- Expected system regret on $(\Omega, P)$ over a finite slot set $S$ with time-varying active user
counts $K_t$ and reference optimal configurations $k^*_t$. -/
noncomputable def dynamicStochasticIntervalRegret {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (μ : Fin M → ℕ → ℝ) (K_seq : ℕ → ℕ) (kStar_seq : ℕ → Fin M → ℕ) (S : Finset ℕ)
    (r : (t : ℕ) → Fin (K_seq t) → Ω → ℝ) : ℝ :=
  ∑ t ∈ S, (systemReward μ (kStar_seq t) - ∑ j : Fin (K_seq t), ∫ ω, r t j ω ∂P)

lemma dynamicStochasticIntervalRegret_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (μ : Fin M → ℕ → ℝ) (K_seq : ℕ → ℕ) (kStar_seq : ℕ → Fin M → ℕ) (S : Finset ℕ)
    (r : (t : ℕ) → Fin (K_seq t) → Ω → ℝ) :
    dynamicStochasticIntervalRegret P μ K_seq kStar_seq S r =
      ∑ t ∈ S, (systemReward μ (kStar_seq t) - ∑ j : Fin (K_seq t), ∫ ω, r t j ω ∂P) := by rfl

/-- Expected dynamic system regret over horizon $T$ (`Finset.range T`). -/
noncomputable def dynamicStochasticExpectedRegret {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (μ : Fin M → ℕ → ℝ) (K_seq : ℕ → ℕ) (kStar_seq : ℕ → Fin M → ℕ) (T : ℕ)
    (r : (t : ℕ) → Fin (K_seq t) → Ω → ℝ) : ℝ :=
  dynamicStochasticIntervalRegret P μ K_seq kStar_seq (Finset.range T) r

lemma dynamicStochasticExpectedRegret_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (μ : Fin M → ℕ → ℝ) (K_seq : ℕ → ℕ) (kStar_seq : ℕ → Fin M → ℕ) (T : ℕ)
    (r : (t : ℕ) → Fin (K_seq t) → Ω → ℝ) :
    dynamicStochasticExpectedRegret P μ K_seq kStar_seq T r =
      dynamicStochasticIntervalRegret P μ K_seq kStar_seq (Finset.range T) r := by rfl

lemma dynamicStochasticIntervalRegret_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (μ : Fin M → ℕ → ℝ) (K_seq : ℕ → ℕ) (kStar_seq : ℕ → Fin M → ℕ)
    {S₁ S₂ : Finset ℕ} (hDisj : Disjoint S₁ S₂) (r : (t : ℕ) → Fin (K_seq t) → Ω → ℝ) :
    dynamicStochasticIntervalRegret P μ K_seq kStar_seq (S₁ ∪ S₂) r =
      dynamicStochasticIntervalRegret P μ K_seq kStar_seq S₁ r +
        dynamicStochasticIntervalRegret P μ K_seq kStar_seq S₂ r := by
  rw [dynamicStochasticIntervalRegret_def, Finset.sum_union hDisj,
    ← dynamicStochasticIntervalRegret_def, ← dynamicStochasticIntervalRegret_def]

lemma dynamicStochasticIntervalRegret_biUnion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} (μ : Fin M → ℕ → ℝ) (K_seq : ℕ → ℕ) (kStar_seq : ℕ → Fin M → ℕ)
    {ι : Type*} (I : Finset ι) (S : ι → Finset ℕ) (hDisj : (I : Set ι).PairwiseDisjoint S)
    (r : (t : ℕ) → Fin (K_seq t) → Ω → ℝ) :
    dynamicStochasticIntervalRegret P μ K_seq kStar_seq (I.biUnion S) r =
      ∑ i ∈ I, dynamicStochasticIntervalRegret P μ K_seq kStar_seq (S i) r := by
  rw [dynamicStochasticIntervalRegret_def, Finset.sum_biUnion hDisj]
  rfl

/-- **Direct changing-slot regret bound**: whenever $K_t \le M N$, $k^*_t$ is feasible for $K_t$,
and expected user rewards are non-negative on $S$, dynamic regret on $S$ is at most $M N |S|$. -/
theorem dynamicStochasticIntervalRegret_le_mul_cap_mul_card
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {K_seq : ℕ → ℕ} {kStar_seq : ℕ → Fin M → ℕ} {S : Finset ℕ}
    {r : (t : ℕ) → Fin (K_seq t) → Ω → ℝ}
    (hK_le : ∀ t ∈ S, K_seq t ≤ M * N)
    (hkStar : ∀ t ∈ S, IsFeasibleConfig (K_seq t) (kStar_seq t))
    (hr_nonneg : ∀ t ∈ S, ∀ j : Fin (K_seq t), 0 ≤ ∫ ω, r t j ω ∂P) :
    dynamicStochasticIntervalRegret P μ K_seq kStar_seq S r ≤
      (M : ℝ) * (N : ℝ) * (S.card : ℝ) := by
  rw [dynamicStochasticIntervalRegret_def]
  calc
    ∑ t ∈ S, (systemReward μ (kStar_seq t) - ∑ j : Fin (K_seq t), ∫ ω, r t j ω ∂P)
        ≤ ∑ _t ∈ S, (M : ℝ) * (N : ℝ) := by
          refine Finset.sum_le_sum (fun t ht ↦ ?_)
          have h1 := systemReward_le_mul_cap hμ (hK_le t ht) (hkStar t ht)
          have h2 : 0 ≤ ∑ j : Fin (K_seq t), ∫ ω, r t j ω ∂P :=
            Finset.sum_nonneg (fun j _ ↦ hr_nonneg t ht j)
          linarith
    _ = (M : ℝ) * (N : ℝ) * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Changing super-epoch regret bound** (`ref.tex`, lines 227–231): for $\mathcal{E}_r \subseteq
\{1, \dots, r\}$ with $|\mathcal{E}_r| \le \kappa_T$ and $\sum_{i=1}^r i \tau_{\mathrm{Nat}} \le T$
($\tau_{\mathrm{Nat}} \ge 1$), regret over $\mathcal{E}_r$ is at most
$M N \kappa_T \sqrt{2T}\,\tau_{\mathrm{Nat}}$. -/
theorem sum_changingSuperEpoch_stochasticRegret_le_sqrt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} (τNat r : ℕ) {T κT : ℝ}
    (hτ : 1 ≤ τNat) (hT : cumulativeSuperEpochTime (τNat : ℝ) r ≤ T)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {K_seq : ℕ → ℕ} {kStar_seq : ℕ → Fin M → ℕ}
    {Er : Finset ℕ} (hEr : Er ⊆ Finset.Icc 1 r) (hκ : (Er.card : ℝ) ≤ κT)
    {rAct : (t : ℕ) → Fin (K_seq t) → Ω → ℝ}
    (hK_le : ∀ i ∈ Er, ∀ t ∈ superEpochSlotsSet τNat i, K_seq t ≤ M * N)
    (hkStar : ∀ i ∈ Er, ∀ t ∈ superEpochSlotsSet τNat i,
      IsFeasibleConfig (K_seq t) (kStar_seq t))
    (hr_nonneg : ∀ i ∈ Er, ∀ t ∈ superEpochSlotsSet τNat i, ∀ j : Fin (K_seq t),
      0 ≤ ∫ ω, rAct t j ω ∂P) :
    ∑ i ∈ Er, dynamicStochasticIntervalRegret P μ K_seq kStar_seq (superEpochSlotsSet τNat i) rAct ≤
      (M : ℝ) * (N : ℝ) * κT * Real.sqrt (2 * T) * (τNat : ℝ) := by
  have hτ_real : (1 : ℝ) ≤ (τNat : ℝ) := Nat.one_le_cast.mpr hτ
  have hr_sqrt : (r : ℝ) ≤ Real.sqrt (2 * T) := superEpochCount_le_sqrt_two_mul hτ_real hT
  have hκ0 : 0 ≤ κT := (Nat.cast_nonneg Er.card).trans hκ
  calc
    ∑ i ∈ Er, dynamicStochasticIntervalRegret P μ K_seq kStar_seq (superEpochSlotsSet τNat i) rAct
        ≤ ∑ _i ∈ Er, (M : ℝ) * (N : ℝ) * ((r : ℝ) * (τNat : ℝ)) := by
          refine Finset.sum_le_sum (fun i hi ↦ ?_)
          rcases Finset.mem_Icc.mp (hEr hi) with ⟨hi1, hir⟩
          have hSlot := dynamicStochasticIntervalRegret_le_mul_cap_mul_card P hμ
            (hK_le i hi) (hkStar i hi) (hr_nonneg i hi)
          rw [card_superEpochSlotsSet hi1, Nat.cast_mul] at hSlot
          exact hSlot.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hir) (Nat.cast_nonneg τNat))
            (by positivity))
    _ = (M : ℝ) * (N : ℝ) * (Er.card : ℝ) * (r : ℝ) * (τNat : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (M : ℝ) * (N : ℝ) * κT * Real.sqrt (2 * T) * (τNat : ℝ) := by
          have h1 : (Er.card : ℝ) * (r : ℝ) ≤ κT * Real.sqrt (2 * T) :=
            mul_le_mul hκ hr_sqrt (Nat.cast_nonneg r) hκ0
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (M : ℝ) * (N : ℝ) by positivity)
          have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg τNat)
          linarith

end Papers.arxiv_2101_04388
