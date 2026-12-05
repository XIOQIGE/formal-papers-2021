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
public import Papers.arxiv_2101_04388.AllocationPhase
public import Papers.arxiv_2101_04388.Concentration
public import Papers.arxiv_2101_04388.DecentralizedPolicy
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Tactic

/-!
# Epoch Schedule and Stochastic Execution of Algorithms 1–3

This module formalizes the epoch boundary schedule, base-$2$ logarithm epoch-count bounds, geometric
allocation-failure series, static regret upper-bound functions, and explicit measurable stochastic
execution of Algorithms 1–3 on a probability space $(\Omega, P)$ for Sections III and IV of Meghana
Bande, Akshayaa Magesh, and Venugopal V. Veeravalli, *Dynamic Spectrum Access using Stochastic
Multi-User Bandits* (`arXiv:2101.04388v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».epochOffset`, `Papers.«arxiv-2101.04388».completedEpochs`,
  `Papers.«arxiv-2101.04388».completedEpochs_lt_logb_two`, and
  `Papers.«arxiv-2101.04388».completedEpochs_succ_le_logb_two`: epoch boundary offsets
  $\sum_{\ell=1}^L (\mathrm{estSlots} + 2^\ell) = L \cdot \mathrm{estSlots} + (2^{L+1} - 2)$ and
  schedule-derived base-$2$ logarithm bounds $L < \log_2 T$ and $L + 1 \le \log_2 T$.
* `Papers.«arxiv-2101.04388».sum_two_div_exp_one_pow_le`,
  `Papers.«arxiv-2101.04388».staticTotalRegretBound`,
  `Papers.«arxiv-2101.04388».staticTotalRegretBoundLog2`, and
  `Papers.«arxiv-2101.04388».staticTotalRegretBoundTwoSidedLog2`: geometric series bound
  $\sum_{\ell=1}^L (2/e)^\ell \le \frac{2}{e-2}$ and logarithmic regret upper-bound functions.
* `Papers.«arxiv-2101.04388».activeEstBlocks`, `Papers.«arxiv-2101.04388».activeEstSlots`,
  `Papers.«arxiv-2101.04388».policyEmpiricalMean`,
  `Papers.«arxiv-2101.04388».decentralizedPolicyAction`, and
  `Papers.«arxiv-2101.04388».decentralizedPolicyReward`: explicit stochastic execution of
  Algorithms 1–3 on $(\Omega, P)$ together with null-measurability, $[0, 1]$-boundedness, and
  integrability.

## Source correspondence

* Section III (`ref.tex`, Algorithms 1–3, lines 106–150) and Section IV (`ref.tex`, lines 167–189).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory

/-! ### Epoch Schedule and Base-2 Logarithm Horizon Bounds -/

/-- Cumulative number of time slots $\sum_{\ell=1}^L (\mathrm{estSlots} + 2^\ell)$ elapsed after $L$
complete epochs when each epoch runs `estSlots` estimation slots followed by $2^\ell$ allocation
slots. -/
def epochOffset (estSlots L : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.Icc 1 L, (estSlots + 2 ^ ℓ)

lemma epochOffset_def (estSlots L : ℕ) :
    epochOffset estSlots L = ∑ ℓ ∈ Finset.Icc 1 L, (estSlots + 2 ^ ℓ) := by rfl

@[simp]
lemma epochOffset_zero (estSlots : ℕ) : epochOffset estSlots 0 = 0 := by
  simp [epochOffset_def]

lemma epochOffset_succ (estSlots L : ℕ) :
    epochOffset estSlots (L + 1) = epochOffset estSlots L + (estSlots + 2 ^ (L + 1)) := by
  rw [epochOffset_def, epochOffset_def, Finset.sum_Icc_succ_top (Nat.succ_pos L)]

/-- Exact closed form $\sum_{\ell=1}^L 2^\ell = 2^{L+1} - 2$ for the cumulative allocation-phase
duration across $L$ epochs. -/
theorem sum_pow_two_Icc (L : ℕ) : ∑ ℓ ∈ Finset.Icc 1 L, 2 ^ ℓ = 2 ^ (L + 1) - 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos L), ih]
    have hge : 2 ≤ 2 ^ (L + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos L)
    have hpow : 2 ^ (L + 2) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
    omega

/-- Closed-form identity for `epochOffset`:
$\sum_{\ell=1}^L (\mathrm{estSlots} + 2^\ell) = L \cdot \mathrm{estSlots} + (2^{L+1} - 2)$. -/
theorem epochOffset_eq (estSlots L : ℕ) :
    epochOffset estSlots L = L * estSlots + (2 ^ (L + 1) - 2) := by
  rw [epochOffset_def, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, smul_eq_mul, sum_pow_two_Icc]

lemma epochOffset_strictMono (estSlots : ℕ) : StrictMono (epochOffset estSlots) := by
  refine strictMono_nat_of_lt_succ (fun L ↦ ?_)
  rw [epochOffset_succ]
  have hpos : 0 < 2 ^ (L + 1) := Nat.pos_of_ne_zero (by positivity)
  omega

lemma epochOffset_mono (estSlots : ℕ) : Monotone (epochOffset estSlots) :=
  (epochOffset_strictMono estSlots).monotone

/-- Number of complete epochs $L$ fitting within $T$ time slots, defined as the largest $L \le T$
satisfying `epochOffset estSlots L ≤ T`. -/
def completedEpochs (estSlots T : ℕ) : ℕ :=
  ((Finset.range (T + 1)).filter (fun L ↦ epochOffset estSlots L ≤ T)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos T), by simp⟩⟩

lemma epochOffset_le_self_of_ge (estSlots L : ℕ) : L ≤ epochOffset estSlots L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [epochOffset_succ]
    have hpos : 2 ≤ 2 ^ (L + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos L)
    omega

/-- `epochOffset estSlots (completedEpochs estSlots T) ≤ T` holds for every horizon $T$. -/
theorem epochOffset_completedEpochs_le (estSlots T : ℕ) :
    epochOffset estSlots (completedEpochs estSlots T) ≤ T := by
  have hmem := Finset.max'_mem
    ((Finset.range (T + 1)).filter (fun L ↦ epochOffset estSlots L ≤ T))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos T), by simp⟩⟩
  exact (Finset.mem_filter.mp hmem).2

/-- `T < epochOffset estSlots (completedEpochs estSlots T + 1)` holds for every horizon $T$. -/
theorem lt_epochOffset_completedEpochs_succ (estSlots T : ℕ) :
    T < epochOffset estSlots (completedEpochs estSlots T + 1) := by
  by_contra hge
  push Not at hge
  set L := completedEpochs estSlots T
  have hL1_le_T : L + 1 ≤ T := (epochOffset_le_self_of_ge estSlots (L + 1)).trans hge
  have hmem : L + 1 ∈ (Finset.range (T + 1)).filter (fun k ↦ epochOffset estSlots k ≤ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
  have hle : L + 1 ≤ L := Finset.le_max' _ _ hmem
  omega

/-- Exact characterization of `completedEpochs`: `completedEpochs estSlots T = L` iff
`epochOffset estSlots L ≤ T < epochOffset estSlots (L + 1)`. -/
theorem completedEpochs_eq_iff {estSlots T L : ℕ} :
    completedEpochs estSlots T = L ↔
      epochOffset estSlots L ≤ T ∧ T < epochOffset estSlots (L + 1) := by
  constructor
  · rintro rfl
    exact ⟨epochOffset_completedEpochs_le estSlots T,
      lt_epochOffset_completedEpochs_succ estSlots T⟩
  · rintro ⟨hle, hlt⟩
    set C := completedEpochs estSlots T
    have hC_le : epochOffset estSlots C ≤ T := epochOffset_completedEpochs_le estSlots T
    have hC_lt : T < epochOffset estSlots (C + 1) := lt_epochOffset_completedEpochs_succ estSlots T
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have hMono : epochOffset estSlots (C + 1) ≤ epochOffset estSlots L :=
        epochOffset_mono estSlots (Nat.succ_le_of_lt h1)
      omega
    · have hMono : epochOffset estSlots (L + 1) ≤ epochOffset estSlots C :=
        epochOffset_mono estSlots (Nat.succ_le_of_lt h2)
      omega

lemma completedEpochs_offset_add {estSlots m v : ℕ} (hv : v < estSlots + 2 ^ (m + 1)) :
    completedEpochs estSlots (epochOffset estSlots m + v) = m := by
  rw [completedEpochs_eq_iff, epochOffset_succ]
  exact ⟨Nat.le_add_right _ _, by omega⟩

/-- **Schedule-derived strict base-2 logarithm bound**: whenever `1 ≤ estSlots` and at least one
epoch completes (`1 ≤ completedEpochs estSlots T`), `completedEpochs estSlots T < Real.logb 2 T`. -/
theorem completedEpochs_lt_logb_two {estSlots T : ℕ} (hEst : 1 ≤ estSlots)
    (hL : 1 ≤ completedEpochs estSlots T) :
    (completedEpochs estSlots T : ℝ) < Real.logb 2 (T : ℝ) := by
  set L := completedEpochs estSlots T
  have hOff : epochOffset estSlots L ≤ T := epochOffset_completedEpochs_le estSlots T
  rw [epochOffset_eq] at hOff
  have hL_est : 1 ≤ L * estSlots := Nat.mul_pos hL hEst
  have hPow2 : 2 ≤ 2 ^ L := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hL
  have hPowSucc : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
  have hStrictNat : 2 ^ L < T := by omega
  have hStrictReal : (2 : ℝ) ^ (L : ℝ) < (T : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hStrictNat
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (by omega) hStrictNat)
  exact (Real.lt_logb_iff_rpow_lt (by norm_num) hT_pos).mpr hStrictReal

/-- **Schedule-derived base-2 logarithm bound including a partial epoch**: whenever `2 ≤ estSlots`
and `2 ≤ T`, `(completedEpochs estSlots T : ℝ) + 1 ≤ Real.logb 2 (T : ℝ)`. -/
theorem completedEpochs_succ_le_logb_two {estSlots T : ℕ} (hEst : 2 ≤ estSlots) (hT : 2 ≤ T) :
    (completedEpochs estSlots T : ℝ) + 1 ≤ Real.logb 2 (T : ℝ) := by
  set L := completedEpochs estSlots T
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.le_logb_iff_rpow_le (by norm_num) hT_pos]
  have hCast : (2 : ℝ) ^ ((L : ℝ) + 1) = ((2 ^ (L + 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [hCast]
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · rw [hL0]; exact_mod_cast hT
  · have hOff : epochOffset estSlots L ≤ T := epochOffset_completedEpochs_le estSlots T
    rw [epochOffset_eq] at hOff
    have h2 : 2 ≤ L * estSlots := (show 2 ≤ 1 * 2 by decide).trans (Nat.mul_le_mul hLpos hEst)
    have hPow : 2 ≤ 2 ^ (L + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos L)
    exact_mod_cast (show 2 ^ (L + 1) ≤ T by omega)

/-! ### Geometric Series and Static Regret Upper-Bound Functions -/

private lemma one_sub_mul_sum_Icc_pow (r : ℝ) (L : ℕ) :
    (1 - r) * ∑ ℓ ∈ Finset.Icc 1 L, r ^ ℓ = r * (1 - r ^ L) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos L), mul_add, ih, pow_succ]; ring

/-- **Geometric series bound for allocation-phase regret**: since $2 < e$, for every $L \in
\mathbb{N}$, $\sum_{\ell=1}^L (2 / e)^\ell \le \frac{2}{e - 2}$. -/
theorem sum_two_div_exp_one_pow_le (L : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 L, (2 / Real.exp 1) ^ ℓ ≤ 2 / (Real.exp 1 - 2) := by
  set r : ℝ := 2 / Real.exp 1
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hr_pos : 0 < r := div_pos (by norm_num) he_pos
  have h1r_pos : 0 < 1 - r := by dsimp [r]; rw [sub_pos, div_lt_iff₀ he_pos]; linarith
  have hTel := one_sub_mul_sum_Icc_pow r L
  have hPow_nonneg : 0 ≤ r ^ L := pow_nonneg hr_pos.le L
  have hDiv : ∑ ℓ ∈ Finset.Icc 1 L, r ^ ℓ ≤ r / (1 - r) :=
    (le_div_iff₀' h1r_pos).mpr (by rw [hTel]; nlinarith)
  have hEq : r / (1 - r) = 2 / (Real.exp 1 - 2) := by
    dsimp [r]; field_simp [ne_of_gt he_pos, sub_ne_zero.mpr (ne_of_gt he2)]
  rwa [hEq] at hDiv

/-- Display expression from Theorem 1 (`ref.tex`, eq. `\eqref{regret}`, line 170) written with
natural logarithm `Real.log T`: $\frac{K^2 M N}{2\Delta^2}\ln T + \frac{2 K^2 M N}{e - 2}$. -/
noncomputable def staticTotalRegretBound (K M N : ℕ) (Δ T : ℝ) : ℝ :=
  (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (2 * Δ ^ 2) * Real.log T +
    2 * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2)

lemma staticTotalRegretBound_def (K M N : ℕ) (Δ T : ℝ) :
    staticTotalRegretBound K M N Δ T =
      (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (2 * Δ ^ 2) * Real.log T +
        2 * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2) := by rfl

/-- Base-$2$ logarithm static regret upper bound matching the $2^\ell$ allocation schedule:
$\frac{K^2 M N}{2\Delta^2}\log_2 T + \frac{2 K^2 M N}{e - 2}$. -/
noncomputable def staticTotalRegretBoundLog2 (K M N : ℕ) (Δ T : ℝ) : ℝ :=
  (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (2 * Δ ^ 2) * Real.logb 2 T +
    2 * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2)

lemma staticTotalRegretBoundLog2_def (K M N : ℕ) (Δ T : ℝ) :
    staticTotalRegretBoundLog2 K M N Δ T =
      (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (2 * Δ ^ 2) * Real.logb 2 T +
        2 * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2) := by rfl

/-- Base-$2$ logarithm static regret upper bound for per-epoch sample count $S_0$ and two-sided
cumulative Hoeffding concentration ($2 K M N e^{-\ell}$ failure bound):
$K^2 M N S_0 \log_2 T + \frac{4 K^2 M N}{e - 2}$. -/
noncomputable def staticTotalRegretBoundTwoSidedLog2 (K M N : ℕ) (S0 T : ℝ) : ℝ :=
  (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * S0 * Real.logb 2 T +
    4 * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2)

lemma staticTotalRegretBoundTwoSidedLog2_def (K M N : ℕ) (S0 T : ℝ) :
    staticTotalRegretBoundTwoSidedLog2 K M N S0 T =
      (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * S0 * Real.logb 2 T +
        4 * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2) := by rfl

/-! ### Explicit Stochastic Execution of Algorithms 1–3 on $(\Omega, P)$ -/

/-- Constructive list of active estimation triples `(n, g, m)` executed in each epoch of
Algorithm 2 (`ref.tex`, lines 130–138), covering occupancy levels
$n + 1 \in \{1, \dots, \min(N, K)\}$, groups $g \in \mathrm{Fin}\,\lceil K / (n + 1) \rceil$, and
channels $m \in \mathrm{Fin}\,M$. -/
def activeEstBlocks (K M N : ℕ) :
    List (Σ n : Fin (min N K), Fin (estimationGroupCount K (n.1 + 1)) × Fin M) :=
  (List.finRange (min N K)).flatMap fun n ↦
    (List.finRange (estimationGroupCount K (n.1 + 1))).flatMap fun g ↦
      (List.finRange M).map fun m ↦ ⟨n, (g, m)⟩

private lemma length_flatMap_le_mul {α β : Type*} (l : List α) (f : α → List β) (C : ℕ)
    (hC : ∀ x ∈ l, (f x).length ≤ C) :
    (l.flatMap f).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := hC hd List.mem_cons_self
    have := ih (fun x hx ↦ hC x (List.mem_cons_of_mem hd hx))
    omega

private lemma le_length_flatMap_of_mem {α β : Type*} {l : List α} {f : α → List β} {x : α}
    (hx : x ∈ l) : (f x).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | htl
    · omega
    · have := ih htl; omega

lemma mem_activeEstBlocks (K M N : ℕ)
    (b : Σ n : Fin (min N K), Fin (estimationGroupCount K (n.1 + 1)) × Fin M) :
    b ∈ activeEstBlocks K M N := by
  rcases b with ⟨n, ⟨g, m⟩⟩
  simp only [activeEstBlocks, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨n, g, m, rfl⟩

lemma activeEstBlocks_length_le (K M N : ℕ) :
    (activeEstBlocks K M N).length ≤ K * M * N := by
  have h1 : (activeEstBlocks K M N).length ≤ (min N K) * (K * M) := by
    simpa [activeEstBlocks] using
      length_flatMap_le_mul (List.finRange (min N K))
        (fun n ↦ (List.finRange (estimationGroupCount K (n.1 + 1))).flatMap
          fun g ↦ (List.finRange M).map fun m ↦ (⟨n, (g, m)⟩ :
            Σ i : Fin (min N K), Fin (estimationGroupCount K (i.1 + 1)) × Fin M))
        (K * M) (fun n _ ↦ by
          refine (length_flatMap_le_mul _ _ M (fun _ _ ↦ by simp)).trans ?_
          rw [List.length_finRange]
          exact Nat.mul_le_mul_right M (estimationGroupCount_le_users K (Nat.succ_pos n.1)))
  calc (activeEstBlocks K M N).length ≤ (min N K) * (K * M) := h1
    _ ≤ N * (K * M) := Nat.mul_le_mul_right (K * M) (Nat.min_le_left N K)
    _ = K * M * N := by ring

lemma mul_le_activeEstBlocks_length {K M N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    K * M ≤ (activeEstBlocks K M N).length := by
  let n0 : Fin (min N K) := ⟨0, lt_min hN hK⟩
  have h1 := le_length_flatMap_of_mem (l := List.finRange (min N K))
    (f := fun n ↦ (List.finRange (estimationGroupCount K (n.1 + 1))).flatMap
      fun g ↦ (List.finRange M).map fun m ↦ (⟨n, (g, m)⟩ :
        Σ i : Fin (min N K), Fin (estimationGroupCount K (i.1 + 1)) × Fin M))
    (List.mem_finRange n0)
  have hInner : ((List.finRange (estimationGroupCount K 1)).flatMap
      fun g ↦ (List.finRange M).map fun m ↦ (⟨n0, (g, m)⟩ :
        Σ i : Fin (min N K), Fin (estimationGroupCount K (i.1 + 1)) × Fin M)).length = K * M := by
    rw [List.length_flatMap]
    simp [estimationGroupCount_one_right]
  exact hInner.symm.trans_le h1

/-- Number of time slots per epoch spent in the estimation phase of Algorithm 1 when each
group-channel block is sampled for $S_0$ slots. -/
def activeEstSlots (K M N S0 : ℕ) : ℕ :=
  (activeEstBlocks K M N).length * S0

lemma activeEstSlots_def (K M N S0 : ℕ) :
    activeEstSlots K M N S0 = (activeEstBlocks K M N).length * S0 := by rfl

theorem activeEstSlots_le (K M N S0 : ℕ) :
    activeEstSlots K M N S0 ≤ K * M * N * S0 := by
  rw [activeEstSlots_def]
  exact Nat.mul_le_mul_right S0 (activeEstBlocks_length_le K M N)

theorem two_le_activeEstSlots {K M N S0 : ℕ} (hK : 1 ≤ K) (hM : 2 ≤ M) (hN : 1 ≤ N)
    (hS0 : 1 ≤ S0) :
    2 ≤ activeEstSlots K M N S0 := by
  rw [activeEstSlots_def]
  have hlen : 2 ≤ (activeEstBlocks K M N).length :=
    (show 2 ≤ K * M by nlinarith).trans (mul_le_activeEstBlocks_length hK hN)
  exact (show 2 ≤ 2 * 1 by decide).trans (Nat.mul_le_mul hlen hS0)

private def memIdx {α : Type*} [DecidableEq α] (x : α) : (l : List α) → x ∈ l → Fin l.length
  | [], h => False.elim (List.not_mem_nil h)
  | hd :: tl, h =>
    if hEq : hd = x then ⟨0, Nat.succ_pos _⟩
    else
      let sub := memIdx x tl ((List.mem_cons.mp h).resolve_left (Ne.symm hEq))
      ⟨sub.1 + 1, Nat.succ_lt_succ sub.2⟩

private lemma getElem_memIdx {α : Type*} [DecidableEq α] (x : α) :
    ∀ (l : List α) (h : x ∈ l), l[(memIdx x l h).1] = x
  | [], h => False.elim (List.not_mem_nil h)
  | hd :: tl, h => by
    dsimp only [memIdx]
    split_ifs with hEq
    · exact hEq
    · exact getElem_memIdx x tl _

/-- Canonical block index in `activeEstBlocks K M N` where user `j` tests channel `m` at occupancy
level `n.1 + 1`. -/
def userEstBlockIdx {K M N : ℕ} (j : Fin K) (m : Fin M) (n : Fin (min N K)) :
    Fin (activeEstBlocks K M N).length :=
  have hn1 : 1 ≤ n.1 + 1 := Nat.succ_pos _
  have hg : j.1 / (n.1 + 1) < estimationGroupCount K (n.1 + 1) :=
    (lt_estimationGroupCount_iff hn1).mpr (by
      have hdiv : (j.1 / (n.1 + 1)) * (n.1 + 1) ≤ j.1 := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le j.1 (n.1 + 1)
      exact lt_of_le_of_lt hdiv j.2)
  let b : Σ i : Fin (min N K), Fin (estimationGroupCount K (i.1 + 1)) × Fin M :=
    ⟨n, (⟨j.1 / (n.1 + 1), hg⟩, m)⟩
  memIdx b (activeEstBlocks K M N) (mem_activeEstBlocks K M N b)

lemma userEstBlockIdx_spec {K M N : ℕ} (j : Fin K) (m : Fin M) (n : Fin (min N K)) :
    ∃ (g : Fin (estimationGroupCount K (n.1 + 1))) (idx : Fin (n.1 + 1)),
      (activeEstBlocks K M N)[(userEstBlockIdx (M := M) (N := N) j m n).1] = ⟨n, (g, m)⟩ ∧
        estimationGroupUser K (n.1 + 1) (Nat.succ_pos _)
          ((Nat.succ_le_of_lt n.2).trans (Nat.min_le_right N K)) g idx = j := by
  have hn1 : 1 ≤ n.1 + 1 := Nat.succ_pos _
  have hdiv : (j.1 / (n.1 + 1)) * (n.1 + 1) + j.1 % (n.1 + 1) = j.1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod j.1 (n.1 + 1)
  let g : Fin (estimationGroupCount K (n.1 + 1)) :=
    ⟨j.1 / (n.1 + 1), (lt_estimationGroupCount_iff hn1).mpr (by have := j.2; omega)⟩
  let idx : Fin (n.1 + 1) := ⟨j.1 % (n.1 + 1), Nat.mod_lt j.1 hn1⟩
  refine ⟨g, idx, getElem_memIdx _ _ _, ?_⟩
  ext; rw [estimationGroupUser_val]
  exact (ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (hdiv.symm ▸ j.2)))).trans hdiv

/-- Time slot at which sample $s \in \mathbb{N}$ of estimation block `blkIdx` occurs when
Algorithm 1 starts at slot $t_0$ with per-epoch estimation length `estSlots` and block sample size
$S_0$. -/
def policySampleSlot (t₀ estSlots blkIdx S0 s : ℕ) : ℕ :=
  t₀ + epochOffset estSlots (s / S0) + (blkIdx * S0 + s % S0)

lemma policySampleSlot_def (t₀ estSlots blkIdx S0 s : ℕ) :
    policySampleSlot t₀ estSlots blkIdx S0 s =
      t₀ + epochOffset estSlots (s / S0) + (blkIdx * S0 + s % S0) := by rfl

lemma policySampleSlot_strictMono {t₀ estSlots blkIdx S0 : ℕ} (hS0 : 1 ≤ S0)
    (hBlk : (blkIdx + 1) * S0 ≤ estSlots) :
    StrictMono (policySampleSlot t₀ estSlots blkIdx S0) := by
  intro s₁ s₂ hlt
  dsimp only [policySampleSlot]
  have hmod1 : s₁ % S0 < S0 := Nat.mod_lt s₁ hS0
  have hmod2 : s₂ % S0 < S0 := Nat.mod_lt s₂ hS0
  have hdiv1 : (s₁ / S0) * S0 + s₁ % S0 = s₁ := by rw [Nat.mul_comm]; exact Nat.div_add_mod s₁ S0
  have hdiv2 : (s₂ / S0) * S0 + s₂ % S0 = s₂ := by rw [Nat.mul_comm]; exact Nat.div_add_mod s₂ S0
  have hdiv_le : s₁ / S0 ≤ s₂ / S0 := Nat.div_le_div_right hlt.le
  rcases eq_or_lt_of_le hdiv_le with hEq | hStrict
  · have hmod_lt : s₁ % S0 < s₂ % S0 := by rw [hEq] at hdiv1; omega
    rw [hEq]; omega
  · have hOff1 : epochOffset estSlots (s₁ / S0) + estSlots ≤ epochOffset estSlots (s₂ / S0) := by
      refine (Nat.le_add_right _ (2 ^ (s₁ / S0 + 1))).trans ?_
      rw [Nat.add_assoc, ← epochOffset_succ]
      exact epochOffset_mono estSlots (Nat.succ_le_of_lt hStrict)
    have hInEst : blkIdx * S0 + s₁ % S0 < estSlots := by
      have hexp : (blkIdx + 1) * S0 = blkIdx * S0 + S0 := Nat.succ_mul blkIdx S0
      omega
    omega

/-- Cumulative empirical mean table $\hat{\mu}^{(j, \ell)}(\omega)(m, n)$ formed by user $j$ across
the first $\ell$ estimation phases ($\ell \cdot S_0$ observations per active $(m, n)$). -/
noncomputable def policyEmpiricalMean {Ω : Type*} {K M : ℕ}
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (t₀ N S0 : ℕ) (j : Fin K) (ℓ : ℕ) (ω : Ω) (m : Fin M) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n ∧ n ≤ min N K then
    let nFin : Fin (min N K) := ⟨n - 1, by omega⟩
    let blk := (userEstBlockIdx (M := M) (N := N) j m nFin).1
    empiricalMeanReward
      (fun s ω' ↦ Y (policySampleSlot t₀ (activeEstSlots K M N S0) blk S0 s) j m n ω')
      (ℓ * S0) ω
  else 0

lemma policyEmpiricalMean_def {Ω : Type*} {K M : ℕ}
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (t₀ N S0 : ℕ) (j : Fin K) (ℓ : ℕ) (ω : Ω) (m : Fin M) (n : ℕ) :
    policyEmpiricalMean Y t₀ N S0 j ℓ ω m n =
      if hn : 1 ≤ n ∧ n ≤ min N K then
        let nFin : Fin (min N K) := ⟨n - 1, by omega⟩
        let blk := (userEstBlockIdx (M := M) (N := N) j m nFin).1
        empiricalMeanReward
          (fun s ω' ↦ Y (policySampleSlot t₀ (activeEstSlots K M N S0) blk S0 s) j m n ω')
          (ℓ * S0) ω
      else 0 := by rfl

/-- Action profile executed by all $K$ users at time slot $t$ under Algorithms 1–3 starting at slot
$t_0$: deterministic group exploration during each epoch's estimation phase, and round-robin
switching on each user's `chooseOptimalConfig` during each epoch's allocation phase. -/
noncomputable def decentralizedPolicyAction {Ω : Type*} {K M : ℕ}
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (t₀ N S0 Tx : ℕ) (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (ω : Ω) (j : Fin K) : Fin M :=
  let estSlots := activeEstSlots K M N S0
  let u := t - t₀
  let mEp := completedEpochs estSlots u
  let v := u - epochOffset estSlots mEp
  if hv : v < estSlots then
    let q : Fin (activeEstBlocks K M N).length :=
      ⟨v / S0, (Nat.div_lt_iff_lt_mul hS0).mpr (by simpa [estSlots, activeEstSlots_def] using hv)⟩
    let blk := (activeEstBlocks K M N)[q.1]
    estimationGroupActionProfile hM (Nat.succ_pos _)
      ((Nat.succ_le_of_lt blk.1.2).trans (Nat.min_le_right N K)) blk.2.1 blk.2.2 j
  else
    let kHat := chooseOptimalConfig (N := N)
      (policyEmpiricalMean Y t₀ N S0 j (mEp + 1) ω) hK
    have hkSum : ∑ m : Fin M, kHat m = K :=
      (isOptimalConfig_chooseOptimalConfig (N := N)
        (policyEmpiricalMean Y t₀ N S0 j (mEp + 1) ω) hK).isFeasibleConfig.sum_eq
    roundRobinProfile (orderedActionProfile kHat hkSum) Tx (v - estSlots) j

lemma decentralizedPolicyAction_def {Ω : Type*} {K M : ℕ}
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (t₀ N S0 Tx : ℕ) (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (ω : Ω) (j : Fin K) :
    decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω j =
      let estSlots := activeEstSlots K M N S0
      let u := t - t₀
      let mEp := completedEpochs estSlots u
      let v := u - epochOffset estSlots mEp
      if hv : v < estSlots then
        let q : Fin (activeEstBlocks K M N).length :=
          ⟨v / S0,
            (Nat.div_lt_iff_lt_mul hS0).mpr (by simpa [estSlots, activeEstSlots_def] using hv)⟩
        let blk := (activeEstBlocks K M N)[q.1]
        estimationGroupActionProfile hM (Nat.succ_pos _)
          ((Nat.succ_le_of_lt blk.1.2).trans (Nat.min_le_right N K)) blk.2.1 blk.2.2 j
      else
        let kHat := chooseOptimalConfig (N := N)
          (policyEmpiricalMean Y t₀ N S0 j (mEp + 1) ω) hK
        have hkSum : ∑ m : Fin M, kHat m = K :=
          (isOptimalConfig_chooseOptimalConfig (N := N)
            (policyEmpiricalMean Y t₀ N S0 j (mEp + 1) ω) hK).isFeasibleConfig.sum_eq
        roundRobinProfile (orderedActionProfile kHat hkSum) Tx (v - estSlots) j := by rfl

/-- Instantaneous stochastic reward $r_{t, j}(\omega)$ received by user $j$ at slot $t$ when all
users execute `decentralizedPolicyAction` in environment `Y`. -/
noncomputable def decentralizedPolicyReward {Ω : Type*} {K M : ℕ}
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (t₀ N S0 Tx : ℕ) (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin K) (ω : Ω) : ℝ :=
  let act := decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω
  Y t j (act j) (channelOccupancy act (act j)) ω

lemma decentralizedPolicyReward_def {Ω : Type*} {K M : ℕ}
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (t₀ N S0 Tx : ℕ) (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin K) (ω : Ω) :
    decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0 t j ω =
      let act := decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω
      Y t j (act j) (channelOccupancy act (act j)) ω := by rfl

lemma decentralizedPolicyReward_mem_Icc {Ω : Type*} {K M N : ℕ}
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (t₀ S0 Tx : ℕ) (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin K) (ω : Ω) :
    decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0 t j ω ∈ Set.Icc (0 : ℝ) 1 :=
  hBdd t j _ _ ω

lemma aemeasurable_policyEmpiricalMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K M N : ℕ} (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (t₀ S0 : ℕ) (j : Fin K) (ℓ : ℕ) (m : Fin M) (n : ℕ) :
    AEMeasurable (fun ω ↦ policyEmpiricalMean Y t₀ N S0 j ℓ ω m n) P := by
  dsimp only [policyEmpiricalMean]
  split_ifs with hn
  · have hEq : (fun ω ↦ empiricalMeanReward
        (fun s ω' ↦ Y (policySampleSlot t₀ (activeEstSlots K M N S0)
          (userEstBlockIdx (M := M) (N := N) j m ⟨n - 1, by omega⟩).1 S0 s) j m n ω')
        (ℓ * S0) ω) =
        fun ω ↦ ((ℓ * S0 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.range (ℓ * S0),
          Y (policySampleSlot t₀ (activeEstSlots K M N S0)
            (userEstBlockIdx (M := M) (N := N) j m ⟨n - 1, by omega⟩).1 S0 s) j m n ω := by
      ext ω; rw [empiricalMeanReward_def]
    rw [hEq]
    exact (Finset.aemeasurable_fun_sum (Finset.range (ℓ * S0))
      (fun s _ ↦ hMeas _ j m n)).const_mul _
  · exact aemeasurable_const

lemma nullMeasurableSet_decentralizedPolicyAction_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K M N : ℕ} (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (t₀ S0 Tx : ℕ) (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (a : Fin K → Fin M) :
    NullMeasurableSet {ω | decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω = a} P := by
  classical
  set estSlots := activeEstSlots K M N S0
  set u := t - t₀
  set mEp := completedEpochs estSlots u
  set v := u - epochOffset estSlots mEp
  by_cases hv : v < estSlots
  · let q : Fin (activeEstBlocks K M N).length :=
      ⟨v / S0, (Nat.div_lt_iff_lt_mul hS0).mpr (by simpa [estSlots, activeEstSlots_def] using hv)⟩
    let blk := (activeEstBlocks K M N)[q.1]
    let a₀ : Fin K → Fin M := estimationGroupActionProfile hM (Nat.succ_pos _)
      ((Nat.succ_le_of_lt blk.1.2).trans (Nat.min_le_right N K)) blk.2.1 blk.2.2
    have hEq : {ω | decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω = a} =
        {ω : Ω | a₀ = a} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [show decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω = a₀ by
        ext j; dsimp only [decentralizedPolicyAction]; simp [estSlots, u, mEp, v, hv, q, blk, a₀]]
    rw [hEq]
    exact NullMeasurableSet.const _
  · have hFactor : {ω | decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω = a} =
        ⋂ j : Fin K, ⋃ k₀ ∈ (feasibleConfigFinset M K).filter (fun k₀ : Fin M → ℕ ↦
          ∃ hkSum : ∑ m : Fin M, k₀ m = K,
            roundRobinProfile (orderedActionProfile k₀ hkSum) Tx (v - estSlots) j = a j),
          {ω | chooseOptimalConfig (N := N)
            (policyEmpiricalMean Y t₀ N S0 j (mEp + 1) ω) hK = k₀} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Finset.mem_filter,
        mem_feasibleConfigFinset_iff]
      rw [funext_iff]
      refine forall_congr' (fun j ↦ ?_)
      let kHat := chooseOptimalConfig (N := N)
        (policyEmpiricalMean Y t₀ N S0 j (mEp + 1) ω) hK
      have hkFeas : IsFeasibleConfig K kHat :=
        (isOptimalConfig_chooseOptimalConfig (N := N) _ hK).isFeasibleConfig
      have hActJ : decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω j =
          roundRobinProfile (orderedActionProfile kHat hkFeas.sum_eq) Tx (v - estSlots) j := by
        dsimp only [decentralizedPolicyAction]; simp [estSlots, u, mEp, v, hv, kHat]
      rw [hActJ]
      constructor
      · intro hAj; exact ⟨kHat, ⟨hkFeas, ⟨hkFeas.sum_eq, hAj⟩⟩, rfl⟩
      · rintro ⟨k₀, ⟨_, ⟨hk₀Sum, hAj⟩⟩, hEqK⟩; cases hEqK; exact hAj
    rw [hFactor]
    refine NullMeasurableSet.iInter (fun j ↦ Finset.nullMeasurableSet_biUnion _ (fun k₀ _ ↦ ?_))
    exact nullMeasurableSet_chooseOptimalConfig_eq hK _
      (fun m n _ _ ↦ aemeasurable_policyEmpiricalMean Y hMeas t₀ S0 j (mEp + 1) m n) k₀

lemma aemeasurable_decentralizedPolicyReward
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K M N : ℕ} (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (t₀ S0 Tx : ℕ) (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin K) :
    AEMeasurable (decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0 t j) P := by
  classical
  have hDecomp : decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0 t j =
      fun ω ↦ ∑ a : Fin K → Fin M,
        ({ω' | decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω' = a}).indicator
          (Y t j (a j) (channelOccupancy a (a j))) ω := by
    ext ω
    rw [Finset.sum_eq_single (decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω)]
    · simp [decentralizedPolicyReward]
    · intro b _ hb
      exact Set.indicator_of_notMem (fun (hEq : _ = b) ↦ hb (Eq.symm hEq)) _
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hDecomp]
  refine Finset.aemeasurable_fun_sum Finset.univ (fun a _ ↦ ?_)
  set s := {ω | decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω = a}
  have hs := nullMeasurableSet_decentralizedPolicyAction_eq Y hMeas t₀ S0 Tx hK hM hS0 t a
  have hInd : AEMeasurable
      ((toMeasurable P s).indicator (Y t j (a j) (channelOccupancy a (a j)))) P :=
    (hMeas t j (a j) (channelOccupancy a (a j))).indicator (measurableSet_toMeasurable P s)
  refine hInd.congr ?_
  filter_upwards [NullMeasurableSet.toMeasurable_ae_eq hs] with ω hω
  have hiff : ω ∈ toMeasurable P s ↔ ω ∈ s := hω
  change ((toMeasurable P s).indicator _) ω = (s.indicator _) ω
  by_cases h : ω ∈ s
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

end Papers.arxiv_2101_04388
