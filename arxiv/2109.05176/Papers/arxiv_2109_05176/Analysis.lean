module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esam Nsour, Mohammad Fasha, "Implementing
   Parallel Quick Sort Algorithm on OTIS Hyper Hexa-Cell (OHHC) Interconnection Network",
   arXiv:2109.05176, https://arxiv.org/abs/2109.05176. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2109_05176.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Performance Assessment: Theorems 1, 4, 5, 6 and Table 4.1

Formalization of Sections 4.1, 4.3, 4.4, 4.5, and Table 4.1 of Esam Nsour and Mohammad Fasha,
*"Implementing Parallel Quick Sort Algorithm on OTIS Hyper Hexa-Cell (OHHC) Interconnection
Network"* (`arXiv:2109.05176`, Section 4 and Table 4.1).

## Main definitions

* `Papers.arxiv_2109_05176.quicksortAvgComparisons`, `quicksortAvgReal`: exact classical
  average-case sequential QuickSort comparison count recurrence
  $C(0) = 0$, $C(n+1) = n + \frac{1}{n+1} \sum_{k=0}^n (C(k) + C(n - k))$, grounding the
  $\Theta(n \log n)$ baseline of Section 4.1 without abstract oracle hypotheses.
* `Papers.arxiv_2109_05176.storeAndForwardDelay`: store-and-forward message transfer cost
  $t \cdot L$ for chunk size $t$ across $L$ links (Section 4.5).

## Main results

* `quicksortAvgComparisons_eq`: exact closed form $C(n) = 2(n + 1) H_n - 4n$.
* `quicksortAvgComparisons_isTheta_mul_log`, `quicksortAvgReal_isTheta_mul_log`: unconditional
  two-sided $\Theta(n \log n)$ asymptotics for average-case sequential QuickSort.
* `theorem_1_parallel_time_complexity`, `theorem_1_parallel_time_complexity_fixed_P`,
  `theorem_1_quicksort_fullOHHC`, `theorem_1_quicksort_halfOHHC`: **Theorem 1** (Section 4.1,
  Table 4.1),
  $T_P = \Theta((n/P) \log(n/P))$.
* `speedup_model_eq`, `theorem_4_speedup`, `theorem_4_speedup_fixed_P`,
  `theorem_4_quicksort_fullOHHC`, `theorem_4_quicksort_halfOHHC`: **Theorem 4** (Section 4.3,
  Table 4.1),
  $S_P = T_S / T_P = \Theta(P \log n / (\log n - \log P))$.
* `efficiency_model_eq`, `theorem_5_efficiency`, `theorem_5_efficiency_fixed_P`,
  `theorem_5_quicksort_fullOHHC`, `theorem_5_quicksort_halfOHHC`: **Theorem 5** (Section 4.4,
  Table 4.1),
  $E_P = T_S / (P T_P) = \Theta(\log n / (\log n - \log P))$.
* `theorem_6_message_delay_average`, `theorem_6_message_delay_worst`,
  `theorem_6_literal_additive_not_isBigO`, `theorem_6_literal_additive_not_isTheta`:
  **Theorem 6** and Table 4.1 (Section 4.5, Table 4.1), proving multiplicative
  store-and-forward delay $\Theta((n/P)(2 d_h + 3))$ (average) and $\Theta(n(2 d_h + 3))$ (worst)
  wired directly to `diam_fullOHHCGraph`, together with a formal disproof of asymptotic equivalence
  with the additive `+` formula appearing in the literal statement of Theorem 6 (Section 4.5).
-/

public section

namespace Papers.arxiv_2109_05176

open Filter Asymptotics

/-! ### Classical Sequential QuickSort Average-Case Comparison Recurrence -/

/-- Exact average number of key comparisons performed by sequential QuickSort on a uniformly
random permutation of `n` distinct keys:
$C(0) = 0$ and $C(n + 1) = n + \frac{1}{n + 1} \sum_{k=0}^{n} (C(k) + C(n - k))$. -/
noncomputable def quicksortAvgComparisons : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun m rec ↦
    match m with
    | 0 => 0
    | k + 1 =>
      (k : ℝ) + (1 / (k + 1 : ℝ)) *
        ∑ j : Fin (k + 1), (rec j.val j.isLt + rec (k - j.val) (Nat.sub_lt_succ k j.val))

/-- Base case `quicksortAvgComparisons 0 = 0`. -/
@[simp] theorem quicksortAvgComparisons_zero : quicksortAvgComparisons 0 = 0 := by
  rw [quicksortAvgComparisons, WellFounded.fix_eq]

/-- Recurrence equation for `quicksortAvgComparisons (n + 1)`. -/
theorem quicksortAvgComparisons_succ (n : ℕ) :
    quicksortAvgComparisons (n + 1) =
      (n : ℝ) + (1 / (n + 1 : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (quicksortAvgComparisons k + quicksortAvgComparisons (n - k)) := by
  have hunfold : quicksortAvgComparisons (n + 1) =
      (n : ℝ) + (1 / (n + 1 : ℝ)) *
        ∑ j : Fin (n + 1),
          (quicksortAvgComparisons j.val + quicksortAvgComparisons (n - j.val)) := by
    conv_lhs => rw [quicksortAvgComparisons, WellFounded.fix_eq]
    rfl
  rw [hunfold]
  congr 2
  refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr j.isLt
  · intro _ _ _ _ h; exact Fin.ext h
  · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

private theorem quicksortAvgComparisons_mul_succ (n : ℕ) :
    ((n + 1 : ℝ)) * quicksortAvgComparisons (n + 1) =
      (n : ℝ) * (n + 1 : ℝ) + 2 * ∑ k ∈ Finset.range (n + 1), quicksortAvgComparisons k := by
  rw [quicksortAvgComparisons_succ]
  have hne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hrefl : ∑ k ∈ Finset.range (n + 1), quicksortAvgComparisons (n - k) =
      ∑ k ∈ Finset.range (n + 1), quicksortAvgComparisons k :=
    Finset.sum_range_reflect quicksortAvgComparisons (n + 1)
  rw [Finset.sum_add_distrib, hrefl, ← two_mul]
  field_simp [hne]

/-- **Exact closed form for average-case sequential QuickSort comparisons**:
$C(n) = 2 (n + 1) H_n - 4 n$ for all $n \in \mathbb{N}$. -/
theorem quicksortAvgComparisons_eq (n : ℕ) :
    quicksortAvgComparisons n = 2 * (n + 1 : ℝ) * (harmonic n : ℝ) - 4 * (n : ℝ) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rcases n with _ | m
    · rw [quicksortAvgComparisons_succ]
      simp only [harmonic, Nat.cast_zero, zero_add, one_div, inv_one, Finset.range_one,
        Finset.sum_singleton, tsub_self, quicksortAvgComparisons_zero, add_zero, mul_zero]
      norm_num
    · have h1 := quicksortAvgComparisons_mul_succ (m + 1)
      have h0 := quicksortAvgComparisons_mul_succ m
      rw [Finset.sum_range_succ] at h1
      have hstep : ((m + 1 + 1 : ℕ) : ℝ) * quicksortAvgComparisons (m + 2) =
          ((m + 1 : ℕ) + 2 : ℝ) * quicksortAvgComparisons (m + 1) + 2 * ((m + 1 : ℕ) : ℝ) := by
        push_cast at h1 h0 ⊢
        linarith
      rw [ih] at hstep
      have hharm : (harmonic (m + 2) : ℝ) = (harmonic (m + 1) : ℝ) + ((m + 2 : ℝ))⁻¹ := by
        rw [harmonic_succ]
        push_cast
        ring
      have hne : (m + 2 : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      rw [hharm]
      push_cast at hstep ⊢
      calc
        (m + 2 : ℝ) * quicksortAvgComparisons (m + 2)
            = (m + 1 + 2 : ℝ) * (2 * ((m + 1 : ℝ) + 1) * (harmonic (m + 1) : ℝ) -
                4 * (m + 1 : ℝ)) + 2 * (m + 1 : ℝ) := by
              linarith
        _ = (m + 2 : ℝ) * (2 * ((m + 1 + 1 : ℝ) + 1) * ((harmonic (m + 1) : ℝ) + (m + 2 : ℝ)⁻¹) -
              4 * (m + 1 + 1 : ℝ)) := by
              field_simp [hne]
              ring

/-- Elementary lower bound $\log(n + 1) \le H_n$ proved directly from $\log x \le x - 1$. -/
theorem log_add_one_le_harmonic_real (n : ℕ) :
    Real.log (n + 1 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    have hpos1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hdiv_pos : (0 : ℝ) < (n + 2 : ℝ) / (n + 1 : ℝ) := div_pos hpos2 hpos1
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
    have hdiff : (n + 2 : ℝ) / (n + 1 : ℝ) - 1 = ((n + 1 : ℝ))⁻¹ := by
      field_simp [hpos1.ne']
      ring
    rw [hdiff] at hlog
    have hharm : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n + 1 : ℝ))⁻¹ := by
      rw [harmonic_succ]
      push_cast
      rfl
    rw [hharm]
    push_cast
    have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [h2]
    linarith

/-- Elementary upper bound $H_n \le 1 + \log n$ for $n \ge 1$ proved directly from
$\log x \le x - 1$. -/
theorem harmonic_real_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp [harmonic]
  | succ n hn ih =>
    have hpos1 : (0 : ℝ) < (n : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hdiv_pos : (0 : ℝ) < (n : ℝ) / (n + 1 : ℝ) := div_pos hpos1 hpos2
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
    have hdiff : (n : ℝ) / (n + 1 : ℝ) - 1 = -(((n + 1 : ℝ))⁻¹) := by
      field_simp [hpos2.ne']
      ring
    rw [hdiff] at hlog
    have hharm : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + ((n + 1 : ℝ))⁻¹ := by
      rw [harmonic_succ]
      push_cast
      rfl
    rw [hharm]
    push_cast
    linarith

/-- **Unconditional average-case sequential QuickSort complexity** (Section 4.1):
`quicksortAvgComparisons n = Θ(n log n)` as `n → ∞`. -/
theorem quicksortAvgComparisons_isTheta_mul_log :
    (fun n : ℕ ↦ quicksortAvgComparisons n) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  have hev_log : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4)
  have hev_one : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hboth := hev_log.and hev_one
  refine ⟨IsBigO.of_bound 8 ?_, IsBigO.of_bound 1 ?_⟩
  · filter_upwards [hboth] with n ⟨hlog, hn1⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hC_eq := quicksortAvgComparisons_eq n
    have hlo : (n : ℝ) * Real.log (n : ℝ) ≤ quicksortAvgComparisons n := by
      rw [hC_eq]
      have h1 := log_add_one_le_harmonic_real n
      have h2 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log hn_pos (by linarith)
      nlinarith
    have hhi : quicksortAvgComparisons n ≤ 8 * ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [hC_eq]
      have h1 := harmonic_real_le_one_add_log hn1
      nlinarith
    have hnonneg : 0 ≤ quicksortAvgComparisons n := by nlinarith
    have hnonneg_rhs : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hnonneg_rhs]
    exact hhi
  · filter_upwards [hboth] with n ⟨hlog, hn1⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hC_eq := quicksortAvgComparisons_eq n
    have hlo : (n : ℝ) * Real.log (n : ℝ) ≤ quicksortAvgComparisons n := by
      rw [hC_eq]
      have h1 := log_add_one_le_harmonic_real n
      have h2 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log hn_pos (by linarith)
      nlinarith
    have hnonneg : 0 ≤ quicksortAvgComparisons n := by nlinarith
    have hnonneg_rhs : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hnonneg_rhs, one_mul]
    exact hlo

/-- Real-argument extension of average-case sequential QuickSort comparison count via `⌊x⌋₊`. -/
noncomputable def quicksortAvgReal (x : ℝ) : ℝ := quicksortAvgComparisons ⌊x⌋₊

/-- `quicksortAvgReal x = Θ(x log x)` as `x → ∞`. -/
theorem quicksortAvgReal_isTheta_mul_log :
    quicksortAvgReal =Θ[atTop] (fun x : ℝ ↦ x * Real.log x) := by
  have hcomp : quicksortAvgReal =Θ[atTop]
      (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) :=
    quicksortAvgComparisons_isTheta_mul_log.comp_tendsto tendsto_nat_floor_atTop
  refine hcomp.trans ?_
  have hev : ∀ᶠ x : ℝ in atTop, Real.exp 4 ≤ x := eventually_ge_atTop (Real.exp 4)
  refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound 4 ?_⟩
  · filter_upwards [hev] with x hx
    have hexp4 : (4 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ)
      linarith
    have hx_pos : 0 < x := by linarith
    have hfl_ge : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      have h1 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      linarith
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
      Real.log_le_log (by linarith) hfl_le
    have hlog_pos : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by linarith)
    have hlogx_pos : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) hlog_pos),
      Real.norm_of_nonneg (mul_nonneg hx_pos.le hlogx_pos), one_mul]
    exact mul_le_mul hfl_le hlog_le hlog_pos hx_pos.le
  · filter_upwards [hev] with x hx
    have hexp4 : (4 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ)
      linarith
    have hx_pos : 0 < x := by linarith
    have hfl_gt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    have hhalf_x : x / 2 ≤ (⌊x⌋₊ : ℝ) := by linarith
    have hfl_ge2 : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by linarith
    have hlogx_ge4 : (4 : ℝ) ≤ Real.log x := by
      calc
        (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 4) hx
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hlog_half : Real.log x / 2 ≤ Real.log (⌊x⌋₊ : ℝ) := by
      have h1 : Real.log (x / 2) ≤ Real.log (⌊x⌋₊ : ℝ) :=
        Real.log_le_log (by linarith) hhalf_x
      rw [Real.log_div hx_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h1
      linarith
    have hlog_pos : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by linarith)
    have hlogx_pos : 0 ≤ Real.log x := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg hx_pos.le hlogx_pos),
      Real.norm_of_nonneg (mul_nonneg (by linarith) hlog_pos)]
    have hprod : (x / 2) * (Real.log x / 2) ≤ (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) :=
      mul_le_mul hhalf_x hlog_half (by linarith) (by linarith)
    linarith

/-! ### Section 4.1: Theorem 1 — Parallel Time Complexity -/

/-- **Theorem 1 (Section 4.1, Table 4.1, general filter form)**:
given any sequential QuickSort average-case time function $T_S(m) = \Theta(m \log m)$ and any
balanced chunk-size scaling $t = n / P \to \infty$ along a filter `l`, the parallel sorting time
$T_P = T_S(n / P)$ satisfies $T_P = \Theta((n / P) \log(n / P))$. -/
theorem theorem_1_parallel_time_complexity {ι : Type*} {l : Filter ι}
    {T_S : ℝ → ℝ} {n P : ι → ℝ}
    (hTS : T_S =Θ[atTop] (fun x : ℝ ↦ x * Real.log x))
    (hdiv : Tendsto (fun i ↦ n i / P i) l atTop) :
    (fun i ↦ T_S (n i / P i)) =Θ[l] (fun i ↦ (n i / P i) * Real.log (n i / P i)) :=
  hTS.comp_tendsto hdiv

/-- **Theorem 1 (fixed processor count `P > 0`)**: as $n \to \infty$,
$T_S(n / P) = \Theta((n / P) \log(n / P))$. -/
theorem theorem_1_parallel_time_complexity_fixed_P {T_S : ℝ → ℝ} {P : ℝ}
    (hTS : T_S =Θ[atTop] (fun x : ℝ ↦ x * Real.log x)) (hP : 0 < P) :
    (fun n : ℝ ↦ T_S (n / P)) =Θ[atTop] (fun n : ℝ ↦ (n / P) * Real.log (n / P)) :=
  theorem_1_parallel_time_complexity hTS (tendsto_id.atTop_div_const hP)

/-- **Unconditional QuickSort OHHC instantiation of Theorem 1**: on a $d_h$-dimensional full OHHC
with $P = 36 \cdot 4^{d_h - 1}$ processors, the exact average-case comparison count
`quicksortAvgReal (n / P)` satisfies $\Theta((n / P) \log(n / P))$. -/
theorem theorem_1_quicksort_fullOHHC (dh : ℕ) :
    let P : ℝ := (Fintype.card (HHCVertex dh × HHCVertex dh) : ℝ)
    (fun n : ℝ ↦ quicksortAvgReal (n / P)) =Θ[atTop]
      (fun n : ℝ ↦ (n / P) * Real.log (n / P)) := by
  intro P
  have hP : 0 < P := by
    change 0 < (Fintype.card (HHCVertex dh × HHCVertex dh) : ℝ)
    rw [fullOHHC_processor_count]
    positivity
  exact theorem_1_parallel_time_complexity_fixed_P quicksortAvgReal_isTheta_mul_log hP

/-- **Unconditional QuickSort half-OHHC instantiation of Theorem 1**: on a $d_h$-dimensional half
OHHC with $P = 18 \cdot 4^{d_h - 1}$ processors, `quicksortAvgReal (n / P)` satisfies
$\Theta((n / P) \log(n / P))$. -/
theorem theorem_1_quicksort_halfOHHC (dh : ℕ) :
    let P : ℝ := (Fintype.card (Fin (3 * 2 ^ (dh - 1)) × HHCVertex dh) : ℝ)
    (fun n : ℝ ↦ quicksortAvgReal (n / P)) =Θ[atTop]
      (fun n : ℝ ↦ (n / P) * Real.log (n / P)) := by
  intro P
  have hP : 0 < P := by
    change 0 < (Fintype.card (Fin (3 * 2 ^ (dh - 1)) × HHCVertex dh) : ℝ)
    rw [halfOHHC_processor_count]
    positivity
  exact theorem_1_parallel_time_complexity_fixed_P quicksortAvgReal_isTheta_mul_log hP

/-! ### Section 4.3: Theorem 4 — Speedup -/

/-- Exact algebraic speedup identity (Section 4.3): for $0 < P < n$,
$$\frac{n \log n}{(n / P) \log(n / P)} = \frac{P \log n}{\log n - \log P}.$$ -/
theorem speedup_model_eq {n P : ℝ} (hP : 0 < P) (hPn : P < n) :
    (n * Real.log n) / ((n / P) * Real.log (n / P)) =
      P * Real.log n / (Real.log n - Real.log P) := by
  have hn : 0 < n := lt_trans hP hPn
  rw [Real.log_div hn.ne' hP.ne']
  field_simp [hn.ne', hP.ne']

/-- **Theorem 4 (Section 4.3, Table 4.1, general filter form)**:
if $T_S = \Theta_l(n \log n)$ and $T_P = \Theta_l((n/P)\log(n/P))$ with $0 < P < n$ eventually
along `l`, then the speedup $S_P = T_S / T_P$ satisfies
$S_P = \Theta_l(P \log n / (\log n - \log P))$. -/
theorem theorem_4_speedup {ι : Type*} {l : Filter ι}
    {T_S T_P n P : ι → ℝ}
    (hTS : T_S =Θ[l] (fun i ↦ n i * Real.log (n i)))
    (hTP : T_P =Θ[l] (fun i ↦ (n i / P i) * Real.log (n i / P i)))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hPn : ∀ᶠ i in l, P i < n i) :
    (fun i ↦ T_S i / T_P i) =Θ[l]
      (fun i ↦ P i * Real.log (n i) / (Real.log (n i) - Real.log (P i))) := by
  have hdiv := hTS.div hTP
  refine hdiv.trans (EventuallyEq.isTheta ?_)
  filter_upwards [hP, hPn] with i hPi hPni
  exact speedup_model_eq hPi hPni

/-- **Theorem 4 (fixed processor count `P > 0`)**: as $n \to \infty$,
$T_S(n) / T_S(n / P) = \Theta(P \log n / (\log n - \log P))$. -/
theorem theorem_4_speedup_fixed_P {T_S : ℝ → ℝ} {P : ℝ}
    (hTS : T_S =Θ[atTop] (fun x : ℝ ↦ x * Real.log x)) (hP : 0 < P) :
    (fun n : ℝ ↦ T_S n / T_S (n / P)) =Θ[atTop]
      (fun n : ℝ ↦ P * Real.log n / (Real.log n - Real.log P)) :=
  theorem_4_speedup hTS (theorem_1_parallel_time_complexity_fixed_P hTS hP)
    (Eventually.of_forall fun _ ↦ hP) (eventually_gt_atTop P)

/-- **Unconditional QuickSort OHHC instantiation of Theorem 4** on a $d_h$-dimensional full OHHC. -/
theorem theorem_4_quicksort_fullOHHC (dh : ℕ) :
    let P : ℝ := (Fintype.card (HHCVertex dh × HHCVertex dh) : ℝ)
    (fun n : ℝ ↦ quicksortAvgReal n / quicksortAvgReal (n / P)) =Θ[atTop]
      (fun n : ℝ ↦ P * Real.log n / (Real.log n - Real.log P)) := by
  intro P
  have hP : 0 < P := by
    change 0 < (Fintype.card (HHCVertex dh × HHCVertex dh) : ℝ)
    rw [fullOHHC_processor_count]
    positivity
  exact theorem_4_speedup_fixed_P quicksortAvgReal_isTheta_mul_log hP

/-- **Unconditional QuickSort half-OHHC instantiation of Theorem 4** on a $d_h$-dimensional half
OHHC. -/
theorem theorem_4_quicksort_halfOHHC (dh : ℕ) :
    let P : ℝ := (Fintype.card (Fin (3 * 2 ^ (dh - 1)) × HHCVertex dh) : ℝ)
    (fun n : ℝ ↦ quicksortAvgReal n / quicksortAvgReal (n / P)) =Θ[atTop]
      (fun n : ℝ ↦ P * Real.log n / (Real.log n - Real.log P)) := by
  intro P
  have hP : 0 < P := by
    change 0 < (Fintype.card (Fin (3 * 2 ^ (dh - 1)) × HHCVertex dh) : ℝ)
    rw [halfOHHC_processor_count]
    positivity
  exact theorem_4_speedup_fixed_P quicksortAvgReal_isTheta_mul_log hP

/-! ### Section 4.4: Theorem 5 — Efficiency -/

/-- Exact algebraic efficiency identity (Section 4.4): for $0 < P < n$,
$$\frac{n \log n}{P \cdot ((n / P) \log(n / P))} = \frac{\log n}{\log n - \log P}.$$ -/
theorem efficiency_model_eq {n P : ℝ} (hP : 0 < P) (hPn : P < n) :
    (n * Real.log n) / (P * ((n / P) * Real.log (n / P))) =
      Real.log n / (Real.log n - Real.log P) := by
  have hn : 0 < n := lt_trans hP hPn
  rw [Real.log_div hn.ne' hP.ne']
  field_simp [hn.ne', hP.ne']

/-- **Theorem 5 (Section 4.4, Table 4.1, general filter form)**:
if $T_S = \Theta_l(n \log n)$ and $T_P = \Theta_l((n/P)\log(n/P))$ with $0 < P < n$ eventually
along `l`, then the efficiency $E_P = T_S / (P \cdot T_P)$ satisfies
$E_P = \Theta_l(\log n / (\log n - \log P))$. -/
theorem theorem_5_efficiency {ι : Type*} {l : Filter ι}
    {T_S T_P n P : ι → ℝ}
    (hTS : T_S =Θ[l] (fun i ↦ n i * Real.log (n i)))
    (hTP : T_P =Θ[l] (fun i ↦ (n i / P i) * Real.log (n i / P i)))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hPn : ∀ᶠ i in l, P i < n i) :
    (fun i ↦ T_S i / (P i * T_P i)) =Θ[l]
      (fun i ↦ Real.log (n i) / (Real.log (n i) - Real.log (P i))) := by
  have hmul : (fun i ↦ P i * T_P i) =Θ[l]
      (fun i ↦ P i * ((n i / P i) * Real.log (n i / P i))) :=
    (isTheta_refl P l).mul hTP
  have hdiv := hTS.div hmul
  refine hdiv.trans (EventuallyEq.isTheta ?_)
  filter_upwards [hP, hPn] with i hPi hPni
  exact efficiency_model_eq hPi hPni

/-- **Theorem 5 (fixed processor count `P > 0`)**: as $n \to \infty$,
$T_S(n) / (P \cdot T_S(n / P)) = \Theta(\log n / (\log n - \log P))$. -/
theorem theorem_5_efficiency_fixed_P {T_S : ℝ → ℝ} {P : ℝ}
    (hTS : T_S =Θ[atTop] (fun x : ℝ ↦ x * Real.log x)) (hP : 0 < P) :
    (fun n : ℝ ↦ T_S n / (P * T_S (n / P))) =Θ[atTop]
      (fun n : ℝ ↦ Real.log n / (Real.log n - Real.log P)) :=
  theorem_5_efficiency hTS (theorem_1_parallel_time_complexity_fixed_P hTS hP)
    (Eventually.of_forall fun _ ↦ hP) (eventually_gt_atTop P)

/-- **Unconditional QuickSort OHHC instantiation of Theorem 5** on a $d_h$-dimensional full OHHC. -/
theorem theorem_5_quicksort_fullOHHC (dh : ℕ) :
    let P : ℝ := (Fintype.card (HHCVertex dh × HHCVertex dh) : ℝ)
    (fun n : ℝ ↦ quicksortAvgReal n / (P * quicksortAvgReal (n / P))) =Θ[atTop]
      (fun n : ℝ ↦ Real.log n / (Real.log n - Real.log P)) := by
  intro P
  have hP : 0 < P := by
    change 0 < (Fintype.card (HHCVertex dh × HHCVertex dh) : ℝ)
    rw [fullOHHC_processor_count]
    positivity
  exact theorem_5_efficiency_fixed_P quicksortAvgReal_isTheta_mul_log hP

/-- **Unconditional QuickSort half-OHHC instantiation of Theorem 5** on a $d_h$-dimensional half
OHHC. -/
theorem theorem_5_quicksort_halfOHHC (dh : ℕ) :
    let P : ℝ := (Fintype.card (Fin (3 * 2 ^ (dh - 1)) × HHCVertex dh) : ℝ)
    (fun n : ℝ ↦ quicksortAvgReal n / (P * quicksortAvgReal (n / P))) =Θ[atTop]
      (fun n : ℝ ↦ Real.log n / (Real.log n - Real.log P)) := by
  intro P
  have hP : 0 < P := by
    change 0 < (Fintype.card (Fin (3 * 2 ^ (dh - 1)) × HHCVertex dh) : ℝ)
    rw [halfOHHC_processor_count]
    positivity
  exact theorem_5_efficiency_fixed_P quicksortAvgReal_isTheta_mul_log hP

/-! ### Section 4.5 & Table 4.1: Theorem 6 — Message Delay -/

/-- Store-and-forward message delay cost for a message of size `t` traversing `L` communication
links (Section 4.5, proof of Theorem 6: `Θ(t * L)`). -/
@[expose] def storeAndForwardDelay (t L : ℝ) : ℝ := t * L

/-- **Theorem 6 — Average case (Section 4.5, proof of Theorem 6 & Table 4.1)**:
wired directly to the exact OHHC diameter `(fullOHHCGraph dh).diam = 2 * dh + 3`, any
store-and-forward delay $D = \Theta_l(t \cdot \mathrm{diam}(\mathrm{OHHC}_{d_h}))$ with average
chunk size $t = n / P$ satisfies $D = \Theta_l((n / P) \cdot (2 d_h + 3))$. -/
theorem theorem_6_message_delay_average {ι : Type*} {l : Filter ι}
    {D n P : ι → ℝ} {dh : ι → ℕ}
    (hdh : ∀ᶠ i in l, 1 ≤ dh i)
    (hD : D =Θ[l] (fun i ↦ storeAndForwardDelay (n i / P i)
      ((fullOHHCGraph (dh i)).diam : ℝ))) :
    D =Θ[l] (fun i ↦ (n i / P i) * (2 * (dh i : ℝ) + 3)) := by
  refine hD.trans (EventuallyEq.isTheta ?_)
  filter_upwards [hdh] with i hi
  unfold storeAndForwardDelay
  rw [diam_fullOHHCGraph hi]
  push_cast
  rfl

/-- **Theorem 6 — Worst case (Section 4.5, proof of Theorem 6 & Table 4.1)**:
wired directly to `(fullOHHCGraph dh).diam = 2 * dh + 3`, any store-and-forward delay
$D = \Theta_l(n \cdot \mathrm{diam}(\mathrm{OHHC}_{d_h}))$ in the worst-case partitioning
regime ($t \approx n$) satisfies $D = \Theta_l(n \cdot (2 d_h + 3))$. -/
theorem theorem_6_message_delay_worst {ι : Type*} {l : Filter ι}
    {D n : ι → ℝ} {dh : ι → ℕ}
    (hdh : ∀ᶠ i in l, 1 ≤ dh i)
    (hD : D =Θ[l] (fun i ↦ storeAndForwardDelay (n i) ((fullOHHCGraph (dh i)).diam : ℝ))) :
    D =Θ[l] (fun i ↦ n i * (2 * (dh i : ℝ) + 3)) := by
  refine hD.trans (EventuallyEq.isTheta ?_)
  filter_upwards [hdh] with i hi
  unfold storeAndForwardDelay
  rw [diam_fullOHHCGraph hi]
  push_cast
  rfl

/-- **Discrepancy witness for literal Theorem 6 statement (Section 4.5, Theorem 6 statement vs.
proof and
Table 4.1)**: when message size `t` and OHHC dimension `dh` grow jointly (e.g. `t = dh = k + 1`),
the multiplicative store-and-forward delay `t * (2 * dh + 3)` proved in Section 4.5 and
tabulated in Table 4.1 is NOT `O(t + (2 * dh + 3))` (the additive formula written in the literal
statement of Theorem 6). -/
theorem theorem_6_literal_additive_not_isBigO :
    ¬ ((fun k : ℕ ↦ storeAndForwardDelay ((k + 1 : ℕ) : ℝ)
          ((fullOHHCGraph (k + 1)).diam : ℝ))
        =O[atTop]
        (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) + (2 * ((k + 1 : ℕ) : ℝ) + 3))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  let k : ℕ := max N (Nat.ceil (max C 0) * 3 + 10)
  have hkN : N ≤ k := le_max_left _ _
  have hspec := hN k hkN
  have hdiam : (fullOHHCGraph (k + 1)).diam = 2 * (k + 1) + 3 :=
    diam_fullOHHCGraph (by omega)
  unfold storeAndForwardDelay at hspec
  rw [hdiam] at hspec
  have hpos_lhs : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1) + 3 : ℕ) : ℝ) := by positivity
  have hpos_rhs : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + (2 * ((k + 1 : ℕ) : ℝ) + 3) := by positivity
  rw [Real.norm_of_nonneg hpos_lhs, Real.norm_of_nonneg hpos_rhs] at hspec
  have hC_le : C ≤ (Nat.ceil (max C 0) : ℝ) :=
    le_trans (le_max_left C 0) (Nat.le_ceil (max C 0))
  have hk_ge : (Nat.ceil (max C 0) : ℝ) * 3 + 10 ≤ (k : ℝ) := by
    have hnat : Nat.ceil (max C 0) * 3 + 10 ≤ k := le_max_right _ _
    exact_mod_cast hnat
  push_cast at hspec
  have hC_nonneg : (0 : ℝ) ≤ (Nat.ceil (max C 0) : ℝ) := by positivity
  nlinarith

/-- Consequently, store-and-forward message delay on OHHC is NOT `Θ(t + (2 * dh + 3))` in the
jointly scaling `(t, dh)` regime. -/
theorem theorem_6_literal_additive_not_isTheta :
    ¬ ((fun k : ℕ ↦ storeAndForwardDelay ((k + 1 : ℕ) : ℝ)
          ((fullOHHCGraph (k + 1)).diam : ℝ))
        =Θ[atTop]
        (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) + (2 * ((k + 1 : ℕ) : ℝ) + 3))) :=
  fun hΘ ↦ theorem_6_literal_additive_not_isBigO hΘ.isBigO

/-- Unconditional intended-domain witness for Theorem 6 on growing full OHHC networks
(`dh k = k + 1`, processor count `P k = 36 * 4 ^ k`, input size `n k = (k + 1) * P k`):
average-case delay is `Θ((n/P) * (2 * dh + 3))` and worst-case delay is `Θ(n * (2 * dh + 3))`. -/
theorem theorem_6_fullOHHC_scaling_witness :
    let dh : ℕ → ℕ := fun k ↦ k + 1
    let P : ℕ → ℝ := fun k ↦ (Fintype.card (HHCVertex (dh k) × HHCVertex (dh k)) : ℝ)
    let n : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * P k
    ((fun k ↦ storeAndForwardDelay (n k / P k) ((fullOHHCGraph (dh k)).diam : ℝ)) =Θ[atTop]
      (fun k ↦ (n k / P k) * (2 * (dh k : ℝ) + 3))) ∧
    ((fun k ↦ storeAndForwardDelay (n k) ((fullOHHCGraph (dh k)).diam : ℝ)) =Θ[atTop]
      (fun k ↦ n k * (2 * (dh k : ℝ) + 3))) := by
  refine ⟨theorem_6_message_delay_average (Eventually.of_forall fun k ↦ by omega)
      (isTheta_refl _ atTop),
    theorem_6_message_delay_worst (Eventually.of_forall fun k ↦ by omega)
      (isTheta_refl _ atTop)⟩

end Papers.arxiv_2109_05176
