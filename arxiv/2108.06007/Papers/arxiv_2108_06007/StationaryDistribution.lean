module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2108_06007.MarkovChainAnalysis

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stationary Distribution and Markov Kernel Invariance

Formalization of closed-form stationary weights `\pi_j` (Appendix K, Eq. (50) `\label{eq:pi_j}`),
stationary probability mass function `stationaryPMF`, balance equation `\pi P = \pi`, and
`ProbabilityTheory.Kernel.Invariant` invariance for `ThresholdPolicy` in
`AgeVSenergy.tex` (`arXiv:2108.06007v1`) under standard Lean
axioms.

## Main declarations

- **Stationary weights**: `stationaryWeight`, `stationaryWeight_def`, `stationaryWeight_zero`,
  `stationaryWeight_of_le_θT`, `stationaryWeight_of_gt_θT_le_θR`, `stationaryWeight_of_gt_θR`,
  `stationaryWeight_nonneg`, `stationaryDenom_pos`, `summable_stationaryWeight_succ_mul_linear`,
  `summable_stationaryWeight_succ`, `tsum_stationaryWeight_succ_eq_one`.
- **Stationary PMF and kernel invariance**: `stationaryPMF`, `stationaryPMF_apply`,
  `stationaryPMF_def`, `stationaryPMF_toReal_apply`, `tsum_stationaryPMF_toReal_mul`,
  `summable_stationaryPMF_mul_linear`, `stationaryPMF_bind_eq`, `policyKernel`,
  `policyKernel_def`, `policyKernel_apply`, `stationaryPMF_kernel_invariant`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section V
`\label{sec:solve}` and Appendix K `\label{proof:closed}`, Eq. (50)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Stationary Weights `\pi_j` (Eq. (50)) -/

/-- Stationary probability weight `\pi_j` of the `j`-th state in `\tilde{\mathcal{A}}`
(Eq. (50)). -/
noncomputable def stationaryWeight (p : ℝ) (θT θR j : ℕ) : ℝ :=
  let denom := (θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT
  if j = 0 then 0 else if j ≤ θT then (1 - p ^ j) / denom
  else if j ≤ θR then (1 - p ^ θT) / denom else p ^ (j - θR) * ((1 - p ^ θT) / denom)

theorem stationaryWeight_def (p : ℝ) (θT θR j : ℕ) :
    stationaryWeight p θT θR j =
      let denom := (θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT
      if j = 0 then 0 else if j ≤ θT then (1 - p ^ j) / denom
      else if j ≤ θR then (1 - p ^ θT) / denom else p ^ (j - θR) * ((1 - p ^ θT) / denom) := by
  unfold stationaryWeight; rfl

@[simp]
theorem stationaryWeight_zero (p : ℝ) (θT θR : ℕ) : stationaryWeight p θT θR 0 = 0 := by
  rw [stationaryWeight_def]; simp

theorem stationaryWeight_of_le_θT {p : ℝ} {θT θR j : ℕ} (hj1 : 1 ≤ j) (hjT : j ≤ θT) :
    stationaryWeight p θT θR j =
      (1 - p ^ j) / ((θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT) := by
  rw [stationaryWeight_def]; simp only [show j ≠ 0 by omega, ↓reduceIte, hjT]

theorem stationaryWeight_of_gt_θT_le_θR {p : ℝ} {θT θR j : ℕ} (hjT : θT < j) (hjR : j ≤ θR) :
    stationaryWeight p θT θR j =
      (1 - p ^ θT) / ((θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT) := by
  rw [stationaryWeight_def]; simp only [show j ≠ 0 by omega, ↓reduceIte, not_le.mpr hjT, hjR]

theorem stationaryWeight_of_gt_θR {p : ℝ} {θT θR j : ℕ} (hTR : θT ≤ θR) (hjR : θR < j) :
    stationaryWeight p θT θR j =
      p ^ (j - θR) * ((1 - p ^ θT) / ((θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT)) := by
  rw [stationaryWeight_def]
  simp only [show j ≠ 0 by omega, ↓reduceIte, show ¬ j ≤ θT by omega, not_le.mpr hjR]

/-- Positivity of the normalizing denominator `θR * (1 - p^θT) + θT * p^θT`. -/
theorem stationaryDenom_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {θT θR : ℕ} (hT : 1 ≤ θT) (hTR : θT ≤ θR) :
    0 < (θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT := by
  have := pow_lt_one₀ hp0.le hp1 (show θT ≠ 0 by omega); have := pow_pos hp0 θT
  have : (0 : ℝ) < θR := by exact_mod_cast (lt_of_lt_of_le hT hTR)
  have : (0 : ℝ) < θT := by exact_mod_cast hT
  nlinarith

theorem stationaryWeight_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {θT θR : ℕ} (hT : 1 ≤ θT) (hTR : θT ≤ θR) (j : ℕ) :
    0 ≤ stationaryWeight p θT θR j := by
  have hD := (stationaryDenom_pos hp0 hp1 hT hTR).le
  have hnum : ∀ m : ℕ, 0 ≤ 1 - p ^ m := fun _ ↦ sub_nonneg.mpr (pow_le_one₀ hp0.le hp1.le)
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · by_cases hjT : j ≤ θT
    · rw [stationaryWeight_of_le_θT (Nat.one_le_iff_ne_zero.mpr hj0) hjT]
      exact div_nonneg (hnum j) hD
    · by_cases hjR : j ≤ θR
      · rw [stationaryWeight_of_gt_θT_le_θR (not_le.mp hjT) hjR]; exact div_nonneg (hnum θT) hD
      · rw [stationaryWeight_of_gt_θR hTR (not_le.mp hjR)]
        exact mul_nonneg (pow_nonneg hp0.le _) (div_nonneg (hnum θT) hD)

/-- Summability of linearly weighted stationary weights `π_{n+1} * (A * (n + 1) + B)`. -/
theorem summable_stationaryWeight_succ_mul_linear {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {θT θR : ℕ} (hTR : θT ≤ θR) (A B : ℝ) :
    Summable (fun n : ℕ ↦ stationaryWeight p θT θR (n + 1) * (A * ((n + 1 : ℕ) : ℝ) + B)) := by
  set pi0 := (1 - p ^ θT) / ((θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT)
  rw [← summable_nat_add_iff θR, show (fun n : ℕ ↦
      stationaryWeight p θT θR (n + θR + 1) * (A * ((n + θR + 1 : ℕ) : ℝ) + B)) =
      fun n : ℕ ↦ (p * pi0 * A) * ((n : ℝ) * p ^ n) +
        (p * pi0 * (A * ((θR + 1 : ℕ) : ℝ) + B)) * p ^ n from funext fun n ↦ by
    rw [stationaryWeight_of_gt_θR hTR (by omega), show n + θR + 1 - θR = n + 1 by omega, pow_succ']
    push_cast; ring]
  have hnorm : ‖p‖ < 1 := by rwa [Real.norm_of_nonneg hp0.le]
  simpa only [pow_one] using ((summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).mul_left _).add
    ((summable_geometric_of_lt_one hp0.le hp1).mul_left _)

/-- Summability of the stationary weights `π_{n+1}`. -/
theorem summable_stationaryWeight_succ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {θT θR : ℕ} (hTR : θT ≤ θR) : Summable (fun n : ℕ ↦ stationaryWeight p θT θR (n + 1)) := by
  simpa only [zero_mul, zero_add, mul_one] using
    summable_stationaryWeight_succ_mul_linear hp0 hp1 hTR 0 1

/-- Total mass of the stationary weights `∑_{n=0}^∞ π_{n+1}` equals `1`. -/
theorem tsum_stationaryWeight_succ_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {θT θR : ℕ} (hT : 1 ≤ θT) (hTR : θT ≤ θR) :
    ∑' n : ℕ, stationaryWeight p θT θR (n + 1) = 1 := by
  have hsum := summable_stationaryWeight_succ hp0 hp1 hTR
  set D := (θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT
  have hD : D ≠ 0 := (stationaryDenom_pos hp0 hp1 hT hTR).ne'
  have hpne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  rw [← hsum.sum_add_tsum_nat_add θR, ← Finset.sum_range_add_sum_Ico _ hTR]
  have hs1 : (∑ n ∈ Finset.range θT, stationaryWeight p θT θR (n + 1)) =
      ((θT : ℝ) - p * (1 - p ^ θT) / (1 - p)) / D := by
    have hgp : (∑ n ∈ Finset.range θT, p ^ (n + 1)) = p * (1 - p ^ θT) / (1 - p) := by
      rw [show (∑ n ∈ Finset.range θT, p ^ (n + 1)) = p * ∑ n ∈ Finset.range θT, p ^ n by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ pow_succ' p n, geom_sum_eq hp1.ne]
      have : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne; field_simp; ring
    rw [Finset.sum_congr rfl fun n hn ↦ stationaryWeight_of_le_θT (Nat.succ_pos n)
      (Finset.mem_range.mp hn), ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hgp]
  have hs2 : (∑ n ∈ Finset.Ico θT θR, stationaryWeight p θT θR (n + 1)) =
      ((θR : ℝ) - (θT : ℝ)) * (1 - p ^ θT) / D := by
    rw [Finset.sum_congr rfl fun n hn ↦ stationaryWeight_of_gt_θT_le_θR
      (by rw [Finset.mem_Ico] at hn; omega) (Finset.mem_Ico.mp hn).2, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hTR, mul_div_assoc']
  have htail : (∑' n : ℕ, stationaryWeight p θT θR (n + θR + 1)) =
      (p * (1 - p ^ θT) / (1 - p)) / D := by
    rw [show (fun n : ℕ ↦ stationaryWeight p θT θR (n + θR + 1)) =
        fun n : ℕ ↦ (p * ((1 - p ^ θT) / D)) * p ^ n from funext fun n ↦ by
      rw [stationaryWeight_of_gt_θR hTR (by omega),
        show n + θR + 1 - θR = n + 1 by omega, pow_succ']
      ring, tsum_mul_left, tsum_geometric_of_lt_one hp0.le hp1]; field_simp
  rw [hs1, hs2, htail]; field_simp; ring

/-! ### Stationary PMF and Markov Kernel Invariance -/

private noncomputable def recurrentStateEquiv (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR) :
    ℕ ≃ recurrentStates θT θR where
  toFun n := ⟨recurrentStateAt θT θR hT hTR (n + 1) (Nat.succ_pos n),
    recurrentStateAt_mem θT θR hT hTR (n + 1) (Nat.succ_pos n)⟩
  invFun x := x.1.aoiR - 1
  left_inv n := by simp
  right_inv x := Subtype.ext <| by
    have h1 : x.1.aoiR - 1 + 1 = x.1.aoiR := Nat.sub_add_cancel x.1.one_le_aoiR
    calc recurrentStateAt θT θR hT hTR (x.1.aoiR - 1 + 1) (Nat.succ_pos _)
        = recurrentStateAt θT θR hT hTR x.1.aoiR x.1.one_le_aoiR := by congr 1
      _ = x.1 := (eq_recurrentStateAt_of_mem θT θR hT hTR x.2).symm

@[simp]
private lemma recurrentStateEquiv_apply (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR) (n : ℕ) :
    ((recurrentStateEquiv θT θR hT hTR n : recurrentStates θT θR) : AoIState) =
      recurrentStateAt θT θR hT hTR (n + 1) (Nat.succ_pos n) := rfl

/-- Stationary probability mass function `\pi` on `AoIState` supported on `\tilde{\mathcal{A}}`. -/
noncomputable def stationaryPMF (params : StatusUpdateParams) (θT θR : ℕ)
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) : PMF AoIState := by
  classical
  refine ⟨fun x ↦ if x ∈ recurrentStates θT θR
    then ENNReal.ofReal (stationaryWeight params.p θT θR x.aoiR) else 0, ?_⟩
  have hsum_e : ∑' n : ℕ, ENNReal.ofReal (stationaryWeight params.p θT θR (n + 1)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ stationaryWeight_nonneg params.hp0 params.hp1 hT hTR (n + 1))
      (summable_stationaryWeight_succ params.hp0 params.hp1 hTR),
      tsum_stationaryWeight_succ_eq_one params.hp0 params.hp1 hT hTR, ENNReal.ofReal_one]
  have h2 : HasSum (fun x : recurrentStates θT θR ↦
      ENNReal.ofReal (stationaryWeight params.p θT θR x.1.aoiR)) 1 := by
    rw [← (recurrentStateEquiv θT θR hT hTR).hasSum_iff]
    exact (CompleteLattice.summable.hasSum_iff.mpr hsum_e).congr_fun fun n ↦ by simp
  refine (hasSum_subtype_iff_of_support_subset (s := recurrentStates θT θR) fun x hx ↦ by
    by_contra hmem
    rw [Function.mem_support, ite_eq_right_iff.mpr fun h ↦ absurd h hmem] at hx; exact hx rfl).mp ?_
  exact h2.congr_fun fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd x.2 h

@[simp]
theorem stationaryPMF_apply (params : StatusUpdateParams) (θT θR : ℕ)
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) (x : AoIState) [Decidable (x ∈ recurrentStates θT θR)] :
    stationaryPMF params θT θR hT hTR x =
      if x ∈ recurrentStates θT θR
      then ENNReal.ofReal (stationaryWeight params.p θT θR x.aoiR) else 0 := by
  classical
  unfold stationaryPMF; dsimp only [DFunLike.coe]; split_ifs <;> rfl

theorem stationaryPMF_def (params : StatusUpdateParams) (θT θR : ℕ)
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) [DecidablePred (· ∈ recurrentStates θT θR)] :
    (stationaryPMF params θT θR hT hTR : AoIState → ℝ≥0∞) = fun x ↦
      if x ∈ recurrentStates θT θR
      then ENNReal.ofReal (stationaryWeight params.p θT θR x.aoiR) else 0 :=
  funext fun x ↦ stationaryPMF_apply params θT θR hT hTR x

/-- Real-valued stationary probability `(stationaryPMF ... x).toReal` of state `x`. -/
theorem stationaryPMF_toReal_apply (params : StatusUpdateParams) (θT θR : ℕ)
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) (x : AoIState) [Decidable (x ∈ recurrentStates θT θR)] :
    (stationaryPMF params θT θR hT hTR x).toReal =
      if x ∈ recurrentStates θT θR then stationaryWeight params.p θT θR x.aoiR else 0 := by
  rw [stationaryPMF_apply]; split_ifs
  · exact ENNReal.toReal_ofReal (stationaryWeight_nonneg params.hp0 params.hp1 hT hTR x.aoiR)
  · simp

/-- Rewrites any `stationaryPMF`-weighted expectation as an infinite series over `n : ℕ`. -/
theorem tsum_stationaryPMF_toReal_mul (params : StatusUpdateParams) (θT θR : ℕ)
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) (f : AoIState → ℝ) :
    (∑' x : AoIState, (stationaryPMF params θT θR hT hTR x).toReal * f x) =
      ∑' n : ℕ, stationaryWeight params.p θT θR (n + 1) *
        f (recurrentStateAt θT θR hT hTR (n + 1) (Nat.succ_pos n)) := by
  classical
  have hsub : (∑' x : AoIState, (stationaryPMF params θT θR hT hTR x).toReal * f x) =
      ∑' x : recurrentStates θT θR, stationaryWeight params.p θT θR x.1.aoiR * f x.1 := by
    rw [← tsum_subtype_eq_of_support_subset (s := recurrentStates θT θR)]
    · exact tsum_congr fun x ↦ by
        rw [stationaryPMF_toReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd x.2 h]
    · intro x hx; by_contra hxmem
      rw [Function.mem_support, stationaryPMF_toReal_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hxmem, zero_mul] at hx; exact hx rfl
  rw [hsub, ← (recurrentStateEquiv θT θR hT hTR).tsum_eq]
  exact tsum_congr fun n ↦ by simp

/-- Summability of `stationaryPMF`-weighted expectations of linearly bounded observables. -/
theorem summable_stationaryPMF_mul_linear (params : StatusUpdateParams)
    (tp : ThresholdPolicy) {g : AoIState → ℝ} {A B : ℝ}
    (hg : ∀ x : AoIState, |g x| ≤ A * (x.aoiR : ℝ) + B) :
    Summable (fun x : AoIState ↦
      (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR x).toReal * g x) := by
  classical
  set π := stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR
  set A' := max 0 A; set B' := max 0 B
  have hmaj : Summable (fun x : AoIState ↦ (π x).toReal * (A' * (x.aoiR : ℝ) + B')) := by
    have hnat := summable_stationaryWeight_succ_mul_linear params.hp0 params.hp1 tp.θT_le_θR A' B'
    have hsub : HasSum (fun x : recurrentStates tp.θT tp.θR ↦
        stationaryWeight params.p tp.θT tp.θR x.1.aoiR * (A' * (x.1.aoiR : ℝ) + B'))
        (∑' n : ℕ, stationaryWeight params.p tp.θT tp.θR (n + 1) *
          (A' * ((n + 1 : ℕ) : ℝ) + B')) := by
      rw [← (recurrentStateEquiv tp.θT tp.θR tp.one_le_θT tp.θT_le_θR).hasSum_iff]
      exact hnat.hasSum.congr_fun fun n ↦ by simp
    have hsub2 := hsub.congr_fun
      (g := (fun x : AoIState ↦ (π x).toReal * (A' * (x.aoiR : ℝ) + B')) ∘
        (Subtype.val : recurrentStates tp.θT tp.θR → AoIState)) fun x ↦ by
      simp only [Function.comp_apply]
      rw [stationaryPMF_toReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd x.2 h]
    exact ((hasSum_subtype_iff_of_support_subset (s := recurrentStates tp.θT tp.θR) fun x hx ↦ by
      by_contra hxmem
      rw [Function.mem_support, stationaryPMF_toReal_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hxmem, zero_mul] at hx; exact hx rfl).mp
      hsub2).summable
  refine Summable.of_norm_bounded hmaj fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have := mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) A) (Nat.cast_nonneg (α := ℝ) x.aoiR)
  linarith [hg x, le_max_right (0 : ℝ) B]

private lemma tsum_stationaryWeight_hit (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {θT θR r : ℕ} (hT : 1 ≤ θT) (hTR : θT ≤ θR) (_hr : r < θT) :
    (∑' n : ℕ, by classical exact if ∃ m : ℕ, n + 1 = θR + m * θT + r
      then (1 - p) * stationaryWeight p θT θR (n + 1) else 0) =
      (1 - p) * p ^ r / ((θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT) := by
  classical
  set D := (θR : ℝ) * (1 - p ^ θT) + (θT : ℝ) * p ^ θT
  have hD : D ≠ 0 := (stationaryDenom_pos hp0 hp1 hT hTR).ne'
  have hpT_ne : 1 - p ^ θT ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hp0.le hp1 (by omega)).ne'
  let g : ℕ → ℕ := fun m ↦ θR + m * θT + r - 1
  have hg_inj : Function.Injective g := fun m₁ m₂ hm ↦ by
    exact Nat.eq_of_mul_eq_mul_right hT (Nat.add_left_cancel (Nat.add_right_cancel
      (show θR + m₁ * θT + r = θR + m₂ * θT + r by simp [g] at hm; omega)))
  have hsupp : Function.support (fun n : ℕ ↦ if ∃ m : ℕ, n + 1 = θR + m * θT + r
      then (1 - p) * stationaryWeight p θT θR (n + 1) else 0) ⊆ Set.range g := by
    intro n hn; rw [Function.mem_support] at hn; split_ifs at hn with h
    · obtain ⟨m, hm⟩ := h; exact ⟨m, by simp [g, ← hm]⟩
    · exact False.elim (hn rfl)
  rw [← Function.Injective.tsum_eq hg_inj hsupp, show (fun m : ℕ ↦
      if ∃ m' : ℕ, g m + 1 = θR + m' * θT + r
      then (1 - p) * stationaryWeight p θT θR (g m + 1) else 0) =
      fun m : ℕ ↦ ((1 - p) * p ^ r * ((1 - p ^ θT) / D)) * (p ^ θT) ^ m from funext fun m ↦ by
    have hg1 : g m + 1 = θR + m * θT + r := Nat.sub_add_cancel (by have := le_trans hT hTR; omega)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, hg1⟩ h, hg1]
    rcases Nat.eq_zero_or_pos (m * θT + r) with hmr | hmr
    · have hm0 : m = 0 := by
        by_contra hmn; have : 1 ≤ m * θT := Nat.mul_pos (Nat.pos_of_ne_zero hmn) hT; omega
      have hr0 : r = 0 := by omega
      simp only [hm0, hr0, zero_mul, add_zero, pow_zero, mul_one]
      rcases eq_or_lt_of_le hTR with hTR_eq | hTR_lt
      · rw [stationaryWeight_of_le_θT (hTR_eq ▸ hT) hTR_eq.symm.le, hTR_eq,
          show D = (θR : ℝ) * (1 - p ^ θR) + (θR : ℝ) * p ^ θR by simp [D, hTR_eq]]
      · rw [stationaryWeight_of_gt_θT_le_θR hTR_lt le_rfl]
    · rw [stationaryWeight_of_gt_θR hTR (by omega),
        show θR + m * θT + r - θR = m * θT + r by omega, pow_add, mul_comm m θT, pow_mul]; ring,
    tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hp0.le θT)
      (pow_lt_one₀ hp0.le hp1 (by omega))]
  field_simp

private lemma transitionPMF_recurrentStateAt (params : StatusUpdateParams) (tp : ThresholdPolicy)
    (n j : ℕ) :
    let hT := tp.one_le_θT; let hTR := tp.θT_le_θR
    let X := fun m : ℕ ↦ recurrentStateAt tp.θT tp.θR hT hTR (m + 1) (Nat.succ_pos m)
    let r := if n + 1 < tp.θR then 0 else if tp.θT ≤ (X n).aoiT then 0 else (X n).aoiT
    (transitionPMF params.p params.hp0.le params.hp1.le (X n) (tp.toPolicy (X n)) (X j)).toReal =
      if n + 1 < tp.θR then (if n + 1 = j then 1 else 0)
      else (if r = j then 1 - params.p else 0) + (if n + 1 = j then params.p else 0) := by
  classical
  intro hT hTR X r
  have hXinj : ∀ a b, X a = X b ↔ a = b := fun a b ↦
    ⟨fun h ↦ by have := congrArg AoIState.aoiR h; simp [X] at this; omega, congrArg X⟩
  have hinit : AoIState.init = X 0 := by
    ext <;> simp [X, recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (by omega) (le_trans hT hTR)]
  have hsleep_lt : ∀ m, m + 1 < tp.θR → (X m).stepSleep = X (m + 1) := fun m hm ↦ by
    ext <;> simp [X,
      recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (by omega) (by omega : m + 1 ≤ tp.θR),
      recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (by omega) (by omega : m + 2 ≤ tp.θR)]
  by_cases hR : n + 1 < tp.θR
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hR h]
    have hxaR : (X n).aoiR < tp.θR := by simp [X, hR]
    have hxaT : (X n).aoiT = n + 1 :=
      recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (by omega) hR.le
    have hret : (X n).stepRetransmitSucc = X (n + 1) := by
      ext <;> simp [X, hxaT, recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (by omega) hR]
    by_cases hTs : (X n).aoiT < tp.θSub (X n).aoiR
    · rw [tp.toPolicy_retransmit_of_lt hxaR hTs, transitionPMF_apply_retransmit,
        hret, hsleep_lt n hR]; simp [hXinj, eq_comm]; split_ifs <;> ring
    · rw [tp.toPolicy_sleep_of_lt hxaR (not_lt.mp hTs), transitionPMF_apply_sleep,
        hsleep_lt n hR]; simp [hXinj, eq_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hR]
    have hr_def : r = if tp.θT ≤ (X n).aoiT then 0 else (X n).aoiT := by simp [r, hR]
    have hxaR : tp.θR ≤ (X n).aoiR := by simp [X]; omega
    have hgt1 : tp.θR < n + 2 := by omega
    by_cases hTl : (X n).aoiT < tp.θT
    · have hr_eq : r = (X n).aoiT := by simp [hr_def, not_le.mpr hTl]
      have hgt0 : tp.θR < n + 1 := by
        rcases eq_or_lt_of_le (not_lt.mp hR) with heq | hlt
        · have := recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (by omega) heq.symm.le
          change (X n).aoiT = n + 1 at this; omega
        · exact hlt
      have hTmod : (n + 1 - tp.θR - 1) % tp.θT + 1 < tp.θT := by
        simpa [X, recurrentStateAt_aoiT_of_gt tp.θT tp.θR hT hTR (by omega) hgt0] using hTl
      have hdiv := Nat.div_add_mod (n + 1 - tp.θR - 1) tp.θT
      have hsucc : (X (n + 1)).aoiT = (X n).aoiT + 1 := by
        rw [show (X (n + 1)).aoiT = (n + 2 - tp.θR - 1) % tp.θT + 1 from
            recurrentStateAt_aoiT_of_gt tp.θT tp.θR hT hTR (by omega) hgt1,
          show (X n).aoiT = (n + 1 - tp.θR - 1) % tp.θT + 1 from
            recurrentStateAt_aoiT_of_gt tp.θT tp.θR hT hTR (by omega) hgt0,
          show n + 2 - tp.θR - 1 = ((n + 1 - tp.θR - 1) % tp.θT + 1) +
            (n + 1 - tp.θR - 1) / tp.θT * tp.θT by rw [mul_comm]; omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hTmod]
      have hsleep : (X n).stepSleep = X (n + 1) := by ext <;> simp [X, hsucc]
      have hret : (X n).stepRetransmitSucc = X (X n).aoiT := by
        have h1 := (X n).one_le_aoiT
        ext <;> simp [X, recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (by omega)
          (by omega : (X n).aoiT + 1 ≤ tp.θR)]
      rw [tp.toPolicy_retransmit_of_ge hxaR hTl, transitionPMF_apply_retransmit,
        hret, hsleep, hr_eq]; simp [hXinj, eq_comm]
    · have hgeT := not_lt.mp hTl; have hr0 : r = 0 := by simp [hr_def, hgeT]
      have hsucc : (X (n + 1)).aoiT = 1 := by
        rw [show (X (n + 1)).aoiT = (n + 2 - tp.θR - 1) % tp.θT + 1 from
          recurrentStateAt_aoiT_of_gt tp.θT tp.θR hT hTR (by omega) hgt1]
        rcases eq_or_lt_of_le (not_lt.mp hR) with heq | hgt0
        · simp [show n + 2 - tp.θR - 1 = 0 by omega]
        · have hmem := recurrentStateAt_mem tp.θT tp.θR hT hTR (n + 1) (Nat.succ_pos n)
          rw [mem_recurrentStates_iff] at hmem
          rcases hmem with ⟨hbad, _⟩ | ⟨_, hleT, _, _⟩
          · simp only [recurrentStateAt_aoiR] at hbad; omega
          · have hTeq : (X n).aoiT = tp.θT := le_antisymm hleT hgeT
            have hdiv := Nat.div_add_mod (n + 1 - tp.θR - 1) tp.θT
            have hmod : (n + 1 - tp.θR - 1) % tp.θT + 1 = tp.θT := by
              simpa [X, recurrentStateAt_aoiT_of_gt tp.θT tp.θR hT hTR (by omega) hgt0] using hTeq
            rw [show n + 2 - tp.θR - 1 = ((n + 1 - tp.θR - 1) / tp.θT + 1) * tp.θT by
              rw [add_mul, one_mul, mul_comm _ tp.θT]; omega, Nat.mul_mod_left]
      have hsense : (X n).stepSenseOnly = X (n + 1) := by ext <;> simp [X, hsucc]
      rw [tp.toPolicy_senseTransmit_of_ge hxaR hgeT, transitionPMF_apply_senseTransmit,
        hinit, hsense, hr0]; simp [hXinj, eq_comm]

/-- Stationarity balance equation `\pi P = \pi` for `stationaryPMF` under any `ThresholdPolicy`. -/
theorem stationaryPMF_bind_eq (params : StatusUpdateParams) (tp : ThresholdPolicy) :
    (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR).bind
      (fun x ↦ transitionPMF params.p params.hp0.le params.hp1.le x (tp.toPolicy x)) =
    stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR := by
  classical
  set π := stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR
  have hT := tp.one_le_θT; have hTR := tp.θT_le_θR
  have hp0 := params.hp0; have hp1 := params.hp1
  let X : ℕ → AoIState := fun n ↦ recurrentStateAt tp.θT tp.θR hT hTR (n + 1) (Nat.succ_pos n)
  let P : AoIState → AoIState → ℝ := fun x z ↦
    (transitionPMF params.p hp0.le hp1.le x (tp.toPolicy x) z).toReal
  let r : ℕ → ℕ := fun n ↦
    if n + 1 < tp.θR then 0 else if tp.θT ≤ (X n).aoiT then 0 else (X n).aoiT
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' ((π.bind _).apply_ne_top y) (π.apply_ne_top y),
    PMF.bind_apply, ENNReal.tsum_toReal_eq fun x ↦ ENNReal.mul_ne_top (π.apply_ne_top x)
      ((transitionPMF params.p hp0.le hp1.le x (tp.toPolicy x)).apply_ne_top y)]
  simp_rw [ENNReal.toReal_mul]
  rw [tsum_stationaryPMF_toReal_mul params tp.θT tp.θR hT hTR (fun x ↦ P x y),
    stationaryPMF_toReal_apply]
  by_cases hy : y ∈ recurrentStates tp.θT tp.θR
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    set j := y.aoiR - 1
    have hj1 : j + 1 = y.aoiR := Nat.sub_add_cancel y.one_le_aoiR
    have hy_eq : y = X j := by
      rw [eq_recurrentStateAt_of_mem tp.θT tp.θR hT hTR hy]; congr 1; exact hj1.symm
    have hD : (tp.θR : ℝ) * (1 - params.p ^ tp.θT) + (tp.θT : ℝ) * params.p ^ tp.θT ≠ 0 :=
      (stationaryDenom_pos hp0 hp1 hT hTR).ne'
    have hP_rw : ∀ n, P (X n) (X j) =
        (if n + 1 = j then (if j < tp.θR then 1 else params.p) else 0) +
        (if n + 1 < tp.θR then 0 else if r n = j then 1 - params.p else 0) := by
      intro n; dsimp only [P, r, X]; rw [transitionPMF_recurrentStateAt params tp n j]
      split_ifs <;> first | (exfalso; omega) | rfl | ring
    have hr_iff : ∀ n k, k < tp.θT →
        ((tp.θR ≤ n + 1 ∧ r n = k) ↔ ∃ m, n + 1 = tp.θR + m * tp.θT + k) := by
      intro n k hkT; rcases eq_or_ne k 0 with rfl | hk0
      · constructor
        · rintro ⟨hge, hr0⟩
          have hgeT : tp.θT ≤ (X n).aoiT := by
            by_contra hlt; have hlt' := not_le.mp hlt; have := (X n).one_le_aoiT
            simp only [r, not_lt.mpr hge, ↓reduceIte, not_le.mpr hlt'] at hr0; omega
          rcases eq_or_lt_of_le hge with heq | hgt
          · exact ⟨0, by simp [heq]⟩
          · have hmem := recurrentStateAt_mem tp.θT tp.θR hT hTR (n + 1) (Nat.succ_pos n)
            rw [mem_recurrentStates_iff] at hmem
            rcases hmem with ⟨hbad, _⟩ | ⟨_, hle, m, hm⟩
            · simp only [recurrentStateAt_aoiR] at hbad; omega
            · have : (X n).aoiT = tp.θT := le_antisymm hle hgeT
              change (X n).aoiR = tp.θR + m * tp.θT + (X n).aoiT at hm
              have hR_eq : (X n).aoiR = n + 1 := by simp [X]
              exact ⟨m + 1, by rw [add_mul, one_mul]; omega⟩
        · rintro ⟨m, hm⟩
          have hge : tp.θR ≤ n + 1 := by omega
          refine ⟨hge, ?_⟩
          have hgeT : tp.θT ≤ (X n).aoiT := by
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · rw [show X n = recurrentStateAt tp.θT tp.θR hT hTR (n + 1) (Nat.succ_pos n) from rfl,
                recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (by omega) (by omega)]; omega
            · have hgt : tp.θR < n + 1 := by have : 1 ≤ m * tp.θT := Nat.mul_pos hmpos hT; omega
              exact le_of_eq ((recurrentStateAt_aoiT_eq_iff hT hTR hgt hT le_rfl).mpr ⟨m - 1, by
                have : m * tp.θT = (m - 1) * tp.θT + tp.θT := by
                  cases m with | zero => omega | succ q => simp [Nat.succ_mul]
                omega⟩).symm
          dsimp only [r]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      · constructor
        · rintro ⟨hge, hrk⟩
          have hltT : (X n).aoiT < tp.θT := by
            by_contra hgeT; simp [r, not_lt.mpr hge, not_lt.mp hgeT] at hrk; exact hk0 hrk.symm
          have hgt : tp.θR < n + 1 := by
            rcases eq_or_lt_of_le hge with heq | hgt
            · have := recurrentStateAt_aoiT_of_le tp.θT tp.θR hT hTR (by omega) heq.symm.le
              change (X n).aoiT = n + 1 at this; omega
            · exact hgt
          have heq : (X n).aoiT = k := by
            simp only [r, not_lt.mpr hge, ↓reduceIte, not_le.mpr hltT] at hrk; exact hrk
          exact (recurrentStateAt_aoiT_eq_iff hT hTR hgt
            (Nat.one_le_iff_ne_zero.mpr hk0) hkT.le).mp heq
        · rintro ⟨m, hm⟩; have hgt : tp.θR < n + 1 := by omega
          have heq := (recurrentStateAt_aoiT_eq_iff hT hTR hgt
            (Nat.one_le_iff_ne_zero.mpr hk0) hkT.le).mpr ⟨m, hm⟩
          change (X n).aoiT = k at heq
          refine ⟨hgt.le, ?_⟩; dsimp only [r]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), heq]
    have h1p : 0 ≤ 1 - params.p := sub_nonneg.mpr hp1.le
    have hw0 : ∀ n, 0 ≤ stationaryWeight params.p tp.θT tp.θR (n + 1) :=
      fun n ↦ stationaryWeight_nonneg hp0 hp1 hT hTR _
    have hsum1 : Summable (fun n ↦ stationaryWeight params.p tp.θT tp.θR (n + 1) *
        (if n + 1 = j then (if j < tp.θR then 1 else params.p) else 0)) :=
      summable_of_ne_finset_zero (s := {j - 1}) fun n hn ↦ by
        rw [Finset.mem_singleton] at hn; simp [show n + 1 ≠ j by omega]
    have hsum2 : Summable (fun n ↦ stationaryWeight params.p tp.θT tp.θR (n + 1) *
        (if n + 1 < tp.θR then 0 else if r n = j then 1 - params.p else 0)) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw0 n) (by split_ifs <;> linarith))
        (fun n ↦ mul_le_mul_of_nonneg_left (by split_ifs <;> linarith) (hw0 n))
        ((summable_stationaryWeight_succ hp0 hp1 hTR).mul_right 1)
    have hsplit : (∑' n, stationaryWeight params.p tp.θT tp.θR (n + 1) * P (X n) (X j)) =
        (∑' n, stationaryWeight params.p tp.θT tp.θR (n + 1) *
          (if n + 1 = j then (if j < tp.θR then 1 else params.p) else 0)) +
        (∑' n, stationaryWeight params.p tp.θT tp.θR (n + 1) *
          (if n + 1 < tp.θR then 0 else if r n = j then 1 - params.p else 0)) := by
      rw [← Summable.tsum_add hsum1 hsum2]; exact tsum_congr fun n ↦ by rw [hP_rw n, mul_add]
    have ht1 : (∑' n, stationaryWeight params.p tp.θT tp.θR (n + 1) *
        (if n + 1 = j then (if j < tp.θR then 1 else params.p) else 0)) =
        if j = 0 then 0 else stationaryWeight params.p tp.θT tp.θR j *
          (if j < tp.θR then 1 else params.p) := by
      rw [tsum_eq_single (j - 1) fun n hn ↦ by simp [show n + 1 ≠ j by omega]]
      rcases eq_or_ne j 0 with hj_eq0 | hj0
      · simp [hj_eq0]
      · simp [hj0, show j - 1 + 1 = j by omega]
    have ht2 : (∑' n, stationaryWeight params.p tp.θT tp.θR (n + 1) *
        (if n + 1 < tp.θR then 0 else if r n = j then 1 - params.p else 0)) =
        if j < tp.θT then (1 - params.p) * params.p ^ j /
          ((tp.θR : ℝ) * (1 - params.p ^ tp.θT) + (tp.θT : ℝ) * params.p ^ tp.θT) else 0 := by
      by_cases hjT : j < tp.θT
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjT h,
          ← tsum_stationaryWeight_hit params.p hp0 hp1 hT hTR hjT]
        refine tsum_congr fun n ↦ ?_
        by_cases hR : n + 1 < tp.θR
        · have hne : ¬ ∃ m, n + 1 = tp.θR + m * tp.θT + j := by rintro ⟨m, hm⟩; omega
          simp [hR, hne]
        · have hge := not_lt.mp hR
          by_cases hrj : r n = j
          · have hex : ∃ m, n + 1 = tp.θR + m * tp.θT + j := (hr_iff n j hjT).mp ⟨hge, hrj⟩
            simp [hR, hrj, hex]; ring
          · have hnex : ¬ ∃ m, n + 1 = tp.θR + m * tp.θT + j :=
              fun h ↦ hrj ((hr_iff n j hjT).mpr h).2
            simp [hR, hrj, hnex]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjT]
        have hr_ne : ∀ n, r n ≠ j := fun n hrj ↦ by
          dsimp only [r] at hrj; split_ifs at hrj <;> omega
        rw [tsum_congr (g := fun _ : ℕ ↦ (0 : ℝ)) (fun n ↦ by simp [hr_ne n]), tsum_zero]
    rw [hy_eq, show (X j).aoiR = j + 1 from recurrentStateAt_aoiR _ _ _ _ _ _, hsplit, ht1, ht2]
    rcases eq_or_ne j 0 with hj_eq0 | hj0
    · simp only [hj_eq0, ↓reduceIte, show (0 : ℕ) < tp.θT from hT, zero_add, pow_zero, mul_one,
        stationaryWeight_of_le_θT le_rfl hT, pow_one]
    · by_cases hjT : j < tp.θT
      · simp only [hj0, ↓reduceIte, hjT, show j < tp.θR by omega]
        rw [stationaryWeight_of_le_θT (Nat.one_le_iff_ne_zero.mpr hj0) hjT.le,
          stationaryWeight_of_le_θT (by omega) (by omega), pow_succ']; field_simp; ring
      · have hgeT := not_lt.mp hjT; simp only [hj0, ↓reduceIte, hjT, add_zero]
        by_cases hjR : j < tp.θR
        · simp only [hjR, ↓reduceIte, mul_one]
          rcases eq_or_lt_of_le hgeT with heq | hgt
          · rw [← heq, stationaryWeight_of_le_θT hT le_rfl,
              stationaryWeight_of_gt_θT_le_θR (Nat.lt_succ_self _) (by omega)]
          · rw [stationaryWeight_of_gt_θT_le_θR hgt hjR.le,
              stationaryWeight_of_gt_θT_le_θR (by omega) hjR]
        · have hgeR := not_lt.mp hjR; simp only [hjR, ↓reduceIte]
          rcases eq_or_lt_of_le hgeR with heqR | hgtR
          · rcases eq_or_lt_of_le hTR with heqTR | hltTR
            · rw [← heqR, ← heqTR, stationaryWeight_of_le_θT hT le_rfl,
                stationaryWeight_of_gt_θR (θR := tp.θT) le_rfl (by omega),
                show tp.θT + 1 - tp.θT = 1 by omega, pow_one]; ring
            · rw [← heqR, stationaryWeight_of_gt_θT_le_θR hltTR le_rfl,
                stationaryWeight_of_gt_θR hTR (by omega),
                show tp.θR + 1 - tp.θR = 1 by omega, pow_one]; ring
          · rw [stationaryWeight_of_gt_θR hTR hgtR, stationaryWeight_of_gt_θR hTR (by omega),
              show j + 1 - tp.θR = (j - tp.θR) + 1 by omega, pow_succ']; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    rw [tsum_congr (g := fun _ : ℕ ↦ (0 : ℝ)) (fun n ↦ by
      have htr : transitionPMF params.p hp0.le hp1.le (X n) (tp.toPolicy (X n)) y = 0 := by
        by_contra hne
        exact hy (recurrentStates_closed params tp
          (recurrentStateAt_mem tp.θT tp.θR hT hTR _ _) hne)
      rw [show P (X n) y = 0 by simp [P, htr], mul_zero]), tsum_zero]

/-- Discrete measurable space structure on `AoIState`. -/
instance : MeasurableSpace AoIState := ⊤

/-- All singleton sets in `AoIState` are measurable. -/
instance : MeasurableSingletonClass AoIState := ⟨fun _ ↦ trivial⟩

/-- Markov transition kernel `AoIState → AoIState` induced by deterministic policy `μ`. -/
noncomputable def policyKernel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) : Kernel AoIState AoIState :=
  Kernel.ofFunOfCountable fun x ↦ (transitionPMF p hp0 hp1 x (μ x)).toMeasure

theorem policyKernel_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : DeterministicPolicy) :
    policyKernel p hp0 hp1 μ =
      Kernel.ofFunOfCountable fun x ↦ (transitionPMF p hp0 hp1 x (μ x)).toMeasure := by
  unfold policyKernel; rfl

@[simp]
theorem policyKernel_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : DeterministicPolicy) (x : AoIState) :
    policyKernel p hp0 hp1 μ x = (transitionPMF p hp0 hp1 x (μ x)).toMeasure := by
  rw [policyKernel_def]; rfl

/-- `stationaryPMF` is an invariant measure for `policyKernel` under any `ThresholdPolicy`. -/
theorem stationaryPMF_kernel_invariant (params : StatusUpdateParams) (tp : ThresholdPolicy) :
    Kernel.Invariant (policyKernel params.p params.hp0.le params.hp1.le tp.toPolicy)
      (stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR).toMeasure := by
  set π := stationaryPMF params tp.θT tp.θR tp.one_le_θT tp.θT_le_θR
  set κ := policyKernel params.p params.hp0.le params.hp1.le tp.toPolicy
  rw [Kernel.Invariant]; ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable κ), lintegral_countable',
    show π.toMeasure s = ((π.bind fun x ↦
      transitionPMF params.p params.hp0.le params.hp1.le x (tp.toPolicy x)).toMeasure s) from
      congrArg (fun q : PMF AoIState ↦ q.toMeasure s) (stationaryPMF_bind_eq params tp).symm,
    PMF.toMeasure_bind_apply _ _ s hs]
  exact tsum_congr fun x ↦ by
    rw [PMF.toMeasure_apply_singleton π x (measurableSet_singleton x), policyKernel_apply, mul_comm]

end Papers.arxiv_2108_06007
