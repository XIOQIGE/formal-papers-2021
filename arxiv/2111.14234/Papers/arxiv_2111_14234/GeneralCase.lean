module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Luis Varona, "On the Solution of the
   Equation $n = ak + bp_k$ by Means of an Iterative Method", arXiv:2111.14234,
   https://arxiv.org/abs/2111.14234. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2111_14234.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# General Equation $n = a k + b p_k$ ($a \neq 0$, $b \ge 1$)

This module formalizes Section 3 of Juan Luis Varona, "On the Solution of the Equation
$n = ak + bp_k$ by Means of an Iterative Method" (`arXiv:2111.14234`, *Journal of Integer
Sequences*, Vol. 24 (2021), Art. 21.10.5), analyzing the iterative method
$$k_0 = \pi(n / b), \qquad k_{j+1} = \pi((n - a k_j) / b)$$
for $n = a k + b p_k$ with $a \in \mathbb{Z} \setminus \{0\}$ and $b \in \mathbb{Z}^+$.

## Main declarations

- `iterSeq_one_le_zero_of_pos`, `iterSeq_zero_le_one_of_neg`: initial comparison between $k_0$ and
  $k_1$ for $a > 0$ and $a < 0$.
- `strictMonoOn_linearPrime_of_pos`, `unique_eqSol_of_pos`: strict monotonicity of $a k + b p_k$ and
  uniqueness of solutions when $a > 0$, $b > 0$.
- `isEquivalent_iterSeq_zero_pnt`, `isEquivalent_iterSeq_one_pnt`,
  `eventually_one_le_iterSeq_one`, `one_le_iterSeq_one_iff_four_le`: prime number theorem
  asymptotics for $k_0, k_1 \sim n / (b \log n)$ and the admissibility condition $k_1 \ge 1$.
- `iterSeq_pos_even_antitone`, `iterSeq_pos_odd_monotone`, `one_le_iterSeq_of_pos`,
  `iterSeq_le_zero_of_pos`, `iterSeq_pos_convergence`: alternating monotonicity and eventual
  stabilization to a fixed point $k^* \ge 1$ or a $2$-cycle $\{k', k''\}$ for $a > 0$, $b > 0$.
- `fixedPoint_pos_isGreatest`, `cycle_gap_bound_of_pos`, `cycle_gap_lt_div_of_lt_two_mul`,
  `cycle_succ_of_le`, `no_fixedPoint_of_cycle_of_le`, `no_eqSol_of_cycle_of_le`,
  `eqSol_between_cycle_of_pos`, `theo_sol_pos_of_le`: solution characterization, the $2$-cycle gap
  bound $(2b - a)(k'' - k') < 2b$, complete detection when $a \le b$, and bracketing of missed
  solutions when $a > b$.
- `strictMonoOn_linearPrime_of_neg_lt`, `unique_eqSol_of_neg_lt`: strict monotonicity and
  uniqueness of solutions when $-b < a$.
- `isEquivalent_nthPrime1_mul_log`, `isEquivalent_linearPrime`, `tendsto_linearPrime_atTop`,
  `linearPrimeSearchBound`, `linearPrimeSearchBound_spec`, `finite_eqSol`: prime asymptotics
  $p_k \sim k \log k$ and $a k + b p_k \sim (a + b \log k) k$, divergence to $+\infty$, explicit
  Chebyshev search bound, and finiteness of the solution set.
- `iterSeq_monotone_of_neg`, `exists_post_fixed_bound_of_neg`, `iterSeq_le_of_post_fixed_bound`,
  `iterSeq_neg_converges`, `iterSeq_neg_lt_eqSol`, `iterSeq_neg_fixedPoint_not_eqSol`: monotone
  convergence of $(k_j)$ to a fixed point $k^*$ for $a < 0$, $b > 0$, and proof that $k^*$ lies
  strictly below every solution and is never a solution.

## Source correspondence

- `main.tex`:
  - : `iterSeq_one_le_zero_of_pos`, `iterSeq_zero_le_one_of_neg`.
  - : `strictMonoOn_linearPrime_of_pos`, `unique_eqSol_of_pos`,
    `isEquivalent_iterSeq_zero_pnt`, `isEquivalent_iterSeq_one_pnt`,
    `eventually_one_le_iterSeq_one`, `iterSeq_pos_convergence`, `fixedPoint_pos_isGreatest`,
    `cycle_succ_of_le`, `no_fixedPoint_of_cycle_of_le`, `no_eqSol_of_cycle_of_le`,
    `eqSol_between_cycle_of_pos`, `theo_sol_pos_of_le`.
  - : `eventually_one_le_iterSeq_one`, `one_le_iterSeq_one_iff_four_le`.
  - : `cycle_gap_bound_of_pos`.
  - : `cycle_gap_bound_of_pos`.
  - : `cycle_gap_lt_div_of_lt_two_mul`.
  - : `strictMonoOn_linearPrime_of_neg_lt`, `unique_eqSol_of_neg_lt`,
    `isEquivalent_nthPrime1_mul_log`, `isEquivalent_linearPrime`, `tendsto_linearPrime_atTop`,
    `linearPrimeSearchBound`, `linearPrimeSearchBound_spec`, `finite_eqSol`,
    `iterSeq_monotone_of_neg`, `iterSeq_neg_converges`, `iterSeq_neg_lt_eqSol`,
    `iterSeq_neg_fixedPoint_not_eqSol`.
  - : `exists_post_fixed_bound_of_neg`, `iterSeq_le_of_post_fixed_bound`.

## Formalization Notes

Section 3.2 remarks that $a k + b p_k \sim (a + b \log k) k$ implies $a k + b p_k$ is eventually
increasing for $k$ large enough; that remark is not valid in general when $a < 0$, and is tracked
in the errata module. This module instead formalizes the valid asymptotic divergence
$a k + b p_k \to +\infty$, an explicit Chebyshev search bound, and finiteness of the solution set.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2111_14234

/-! ### Initial comparison for $a > 0$ and $a < 0$ -/

/-- When $a > 0$ and $b > 0$, the first two iterates satisfy $k_1 \le k_0$. -/
theorem iterSeq_one_le_zero_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (n : ℤ) :
    iterSeq n a b 1 ≤ iterSeq n a b 0 := by
  rw [iterSeq_succ, iterSeq_zero_eq_iterStep]
  exact iterStep_antitone_of_pos ha hb n (Nat.zero_le _)

/-- When $a < 0$ and $b > 0$, the first two iterates satisfy $k_0 \le k_1$. -/
theorem iterSeq_zero_le_one_of_neg {a b : ℤ} (ha : a < 0) (hb : 0 < b) (n : ℤ) :
    iterSeq n a b 0 ≤ iterSeq n a b 1 := by
  rw [iterSeq_succ, iterSeq_zero_eq_iterStep]
  exact iterStep_monotone_of_neg ha hb n (Nat.zero_le _)

/-! ### Section 3.1: Case $a > 0$ — monotonicity, uniqueness, and PNT asymptotics -/

/-- When $a > 0$ and $b > 0$, the function $k \mapsto a k + b p_k$ is strictly increasing on
$k \ge 1$. -/
theorem strictMonoOn_linearPrime_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (fun k : ℕ ↦ a * (k : ℤ) + b * (nthPrime1 k : ℤ)) (Set.Ici 1) := by
  intro k hk l hl hkl
  have hp : nthPrime1 k < nthPrime1 l := nthPrime1_strictMonoOn hk hl hkl
  have hk' : (k : ℤ) < (l : ℤ) := Int.ofNat_lt.mpr hkl
  have hp' : (nthPrime1 k : ℤ) < (nthPrime1 l : ℤ) := Int.ofNat_lt.mpr hp
  nlinarith

/-- When $a > 0$ and $b > 0$, the equation $n = a k + b p_k$ has at most one solution $k \ge 1$. -/
theorem unique_eqSol_of_pos {n a b : ℤ} (ha : 0 < a) (hb : 0 < b) {k₁ k₂ : ℕ}
    (h₁ : EqSol n a b k₁) (h₂ : EqSol n a b k₂) : k₁ = k₂ := by
  rw [eqSol_iff] at h₁ h₂
  exact (strictMonoOn_linearPrime_of_pos ha hb).injOn
    (Set.mem_Ici.mpr h₁.1) (Set.mem_Ici.mpr h₂.1) (h₁.2.symm.trans h₂.2)

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hsqrt_tend : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
      rw [Real.log_sqrt hx_pos.le] at h1
      linarith
    have hdiv_eq : (2 * Real.sqrt x) / x = 2 / Real.sqrt x := by
      rw [div_eq_div_iff hx_pos.ne' hs_pos.ne', mul_comm (2 * Real.sqrt x), ← mul_assoc,
        mul_comm _ (2 : ℝ), mul_assoc, Real.mul_self_sqrt hx_pos.le]
    calc
      Real.log x / x ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hlog_le hx_pos.le
      _ = 2 / Real.sqrt x := hdiv_eq

private lemma tendsto_div_log_atTop :
    Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  have hhalf_sqrt : Tendsto (fun x : ℝ ↦ Real.sqrt x / 2) atTop atTop :=
    Real.tendsto_sqrt_atTop.atTop_div_const two_pos
  refine tendsto_atTop_mono' atTop ?_ hhalf_sqrt
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
    rw [Real.log_sqrt hx_pos.le] at h1
    linarith
  have hdiv_eq : Real.sqrt x / 2 = x / (2 * Real.sqrt x) := by
    rw [div_eq_div_iff two_ne_zero (mul_ne_zero two_ne_zero hs_pos.ne'), ← mul_assoc,
      mul_comm (Real.sqrt x) 2, mul_assoc, Real.mul_self_sqrt hx_pos.le, mul_comm]
  calc
    Real.sqrt x / 2 = x / (2 * Real.sqrt x) := hdiv_eq
    _ ≤ x / Real.log x := div_le_div_of_nonneg_left hx_pos.le hlog_pos hlog_le

private lemma isEquivalent_log_div_const {b : ℝ} (hb : 0 < b) :
    (fun n : ℕ ↦ Real.log ((n : ℝ) / b)) ~[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  have hne : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  have hlim : Tendsto (fun n : ℕ ↦ 1 - Real.log b / Real.log (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  dsimp only [Pi.div_apply]
  rw [Real.log_div hn_pos.ne' hb.ne', sub_div, div_self hlog_ne]

/-- Prime number theorem asymptotic for the initial iterate:
$k_0(n) = \pi(n / b) \sim \frac{n}{b \log n}$ as $n \to \infty$ for $b > 0$. -/
theorem isEquivalent_iterSeq_zero_pnt (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (fun n : ℕ ↦ (iterSeq (n : ℤ) a b 0 : ℝ)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) / ((b : ℝ) * Real.log (n : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hu : Tendsto (fun n : ℕ ↦ (n : ℝ) / (b : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hb_pos
  have hpnt :
      (fun n : ℕ ↦ (Nat.primeCounting ⌊(n : ℝ) / (b : ℝ)⌋₊ : ℝ)) ~[atTop]
        fun n : ℕ ↦ ((n : ℝ) / (b : ℝ)) / Real.log ((n : ℝ) / (b : ℝ)) := by
    have hne : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) / (b : ℝ)) / Real.log ((n : ℝ) / (b : ℝ)) ≠ 0 := by
      filter_upwards [hu.eventually_gt_atTop 1] with n hn
      exact (_root_.div_pos (by linarith) (Real.log_pos hn)).ne'
    rw [isEquivalent_iff_tendsto_one hne]
    exact Nat.tendsto_primeCounting_floor_div_div_log.comp hu
  have hpnt' :
      (fun n : ℕ ↦ (iterSeq (n : ℤ) a b 0 : ℝ)) ~[atTop]
        fun n : ℕ ↦ ((n : ℝ) / (b : ℝ)) / Real.log ((n : ℝ) / (b : ℝ)) := by
    refine hpnt.congr_left (Eventually.of_forall fun n ↦ ?_)
    have heq : ⌊(n : ℝ) / (b : ℝ)⌋₊.primeCounting = iterSeq (n : ℤ) a b 0 := by
      rw [iterSeq_zero_eq_primeCountingReal (n : ℤ) a hb, primeCountingReal_def, Int.cast_natCast]
    exact congrArg Nat.cast heq
  have hden := (IsEquivalent.refl (l := atTop) (u := fun n : ℕ ↦ (n : ℝ) / (b : ℝ))).div
    (isEquivalent_log_div_const hb_pos)
  refine (hpnt'.trans hden).trans_eventuallyEq (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [div_div]

/-- Prime number theorem asymptotic for the first iterate:
$k_1(n) = \pi((n - a k_0(n)) / b) \sim \frac{n}{b \log n}$ as $n \to \infty$ for any
$a \in \mathbb{Z}$ and $b > 0$. -/
theorem isEquivalent_iterSeq_one_pnt (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (fun n : ℕ ↦ (iterSeq (n : ℤ) a b 1 : ℝ)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) / ((b : ℝ) * Real.log (n : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hk0_ratio : Tendsto (fun n : ℕ ↦ (iterSeq (n : ℤ) a b 0 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have heq := (isEquivalent_iterSeq_zero_pnt a hb).div
      (IsEquivalent.refl (l := atTop) (u := fun n : ℕ ↦ (n : ℝ)))
    have hsimp :
        (fun n : ℕ ↦ ((n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) / (n : ℝ)) =ᶠ[atTop]
          fun n : ℕ ↦ 1 / ((b : ℝ) * Real.log (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
    have hto0 : Tendsto (fun n : ℕ ↦ 1 / ((b : ℝ) * Real.log (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb_pos)
    exact (heq.trans_eventuallyEq hsimp).tendsto_nhds_iff.mpr hto0
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) - (a : ℝ) * (iterSeq (n : ℤ) a b 0 : ℝ)) / (b : ℝ)
  have hu_ratio : Tendsto (fun n : ℕ ↦ u n / ((n : ℝ) / (b : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (a : ℝ) * ((iterSeq (n : ℤ) a b 0 : ℝ) / (n : ℝ)))
        atTop (𝓝 (1 - (a : ℝ) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hk0_ratio)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp only [u]
    field_simp [hn0, hb_pos.ne']
  have hu_equiv : u ~[atTop] fun n : ℕ ↦ (n : ℝ) / (b : ℝ) := by
    have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) / (b : ℝ) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact (_root_.div_pos hn0 hb_pos).ne'
    exact (isEquivalent_iff_tendsto_one hne).mpr hu_ratio
  have hu_atTop : Tendsto u atTop atTop :=
    hu_equiv.symm.tendsto_atTop (tendsto_natCast_atTop_atTop.atTop_div_const hb_pos)
  have hlog_u : (fun n : ℕ ↦ Real.log (u n)) ~[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
    have hlog_ratio : Tendsto (fun n : ℕ ↦ Real.log (u n / ((n : ℝ) / (b : ℝ)))) atTop (𝓝 0) := by
      rw [← Real.log_one]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp hu_ratio
    have hlog_div_n :
        Tendsto (fun n : ℕ ↦ Real.log (u n) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      have h0 :
          Tendsto
            (fun n : ℕ ↦ Real.log (u n / ((n : ℝ) / (b : ℝ))) / Real.log (n : ℝ) +
              Real.log ((n : ℝ) / (b : ℝ)) / Real.log (n : ℝ))
            atTop (𝓝 (0 + 1)) := by
        refine (hlog_ratio.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add ?_
        have hne : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≠ 0 := by
          filter_upwards [eventually_ge_atTop 2] with n hn
          exact (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
        exact (isEquivalent_iff_tendsto_one hne).mp (isEquivalent_log_div_const hb_pos)
      rw [zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2, hu_atTop.eventually_gt_atTop 0] with n hn hu0
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hnb0 : (n : ℝ) / (b : ℝ) ≠ 0 := (_root_.div_pos (by positivity) hb_pos).ne'
      rw [Real.log_div hu0.ne' hnb0, sub_div, sub_add_cancel]
    have hne : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    exact (isEquivalent_iff_tendsto_one hne).mpr hlog_div_n
  have hpnt :
      (fun n : ℕ ↦ (Nat.primeCounting ⌊u n⌋₊ : ℝ)) ~[atTop]
        fun n : ℕ ↦ u n / Real.log (u n) := by
    have hne : ∀ᶠ n : ℕ in atTop, u n / Real.log (u n) ≠ 0 := by
      filter_upwards [hu_atTop.eventually_gt_atTop 1] with n hn
      exact (_root_.div_pos (by linarith) (Real.log_pos hn)).ne'
    rw [isEquivalent_iff_tendsto_one hne]
    exact Nat.tendsto_primeCounting_floor_div_div_log.comp hu_atTop
  have hpnt' :
      (fun n : ℕ ↦ (iterSeq (n : ℤ) a b 1 : ℝ)) ~[atTop]
        fun n : ℕ ↦ u n / Real.log (u n) := by
    refine hpnt.congr_left (Eventually.of_forall fun n ↦ ?_)
    have heq : ⌊u n⌋₊.primeCounting = iterSeq (n : ℤ) a b 1 := by
      rw [iterSeq_succ_eq_primeCountingReal (n : ℤ) a hb 0, primeCountingReal_def, Int.cast_natCast]
    exact congrArg Nat.cast heq
  refine (hpnt'.trans (hu_equiv.div hlog_u)).trans_eventuallyEq (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [div_div]

/-- For fixed $a \in \mathbb{Z}$ and $b > 0$, the admissibility condition $k_1(n) \ge 1$ holds for
all sufficiently large $n \in \mathbb{N}$. -/
theorem eventually_one_le_iterSeq_one (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ iterSeq (n : ℤ) a b 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmain : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((b : ℝ) * Real.log (n : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / Real.log (n : ℝ)) / (b : ℝ)) atTop atTop :=
      (tendsto_div_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hb_pos
    refine h1.congr fun n ↦ ?_
    rw [div_div, mul_comm (b : ℝ)]
  have hk1_atTop : Tendsto (fun n : ℕ ↦ (iterSeq (n : ℤ) a b 1 : ℝ)) atTop atTop :=
    (isEquivalent_iterSeq_one_pnt a hb).symm.tendsto_atTop hmain
  filter_upwards [hk1_atTop.eventually_ge_atTop 1] with n hn
  exact_mod_cast hn

/-- For $a = b = 1$ and $n \in \mathbb{N}$, the admissibility condition
$\pi(n - \pi(n)) \ge 1$ holds if and only if $n \ge 4$. -/
theorem one_le_iterSeq_one_iff_four_le (n : ℕ) :
    1 ≤ iterSeq (n : ℤ) 1 1 1 ↔ 4 ≤ n := by
  refine ⟨fun h ↦ ?_, one_le_iterSeq_one_one⟩
  by_contra! hlt
  have hpc0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_eq_zero_iff.mpr (by decide)
  have hpc1 : Nat.primeCounting 1 = 0 := Nat.primeCounting_eq_zero_iff.mpr (by decide)
  have hpc2 : Nat.primeCounting 2 = 1 := by
    simpa [nthPrime1_one] using primeCounting_nthPrime1 (k := 1) le_rfl
  have hpc3 : Nat.primeCounting 3 = 2 := by
    simpa [nthPrime1_two] using primeCounting_nthPrime1 (k := 2) (by decide)
  rw [iterSeq_succ_nat, iterSeq_zero_nat] at h
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp_all

/-! ### Section 3.1: Dynamics and solution characterization for $a > 0$ -/

/-- When $a > 0$ and $b > 0$, the even-indexed subsequence $j \mapsto k_{2j}$ is antitone. -/
theorem iterSeq_pos_even_antitone {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (n : ℤ) :
    Antitone (fun j ↦ iterSeq n a b (2 * j)) :=
  antitone_iter_even_antitone (iterStep_antitone_of_pos ha hb n)
    (iterSeq_zero_eq_iterStep _ _ _) (iterSeq_succ _ _ _)

/-- When $a > 0$ and $b > 0$, the odd-indexed subsequence $j \mapsto k_{2j+1}$ is monotone. -/
theorem iterSeq_pos_odd_monotone {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (n : ℤ) :
    Monotone (fun j ↦ iterSeq n a b (2 * j + 1)) :=
  antitone_iter_odd_monotone (iterStep_antitone_of_pos ha hb n)
    (iterSeq_zero_eq_iterStep _ _ _) (iterSeq_succ _ _ _)

/-- When $a > 0$, $b > 0$, and $k_1 \ge 1$, every iterate $k_j$ satisfies $1 \le k_j$. -/
theorem one_le_iterSeq_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) {n : ℤ}
    (hadmis : 1 ≤ iterSeq n a b 1) (j : ℕ) : 1 ≤ iterSeq n a b j :=
  hadmis.trans (antitone_iter_bounds (iterStep_antitone_of_pos ha hb n)
    (iterSeq_zero_eq_iterStep _ _ _) (iterSeq_succ _ _ _) j).1

/-- When $a > 0$ and $b > 0$, every iterate $k_j$ satisfies $k_j \le k_0$. -/
theorem iterSeq_le_zero_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (n : ℤ) (j : ℕ) :
    iterSeq n a b j ≤ iterSeq n a b 0 :=
  (antitone_iter_bounds (iterStep_antitone_of_pos ha hb n)
    (iterSeq_zero_eq_iterStep _ _ _) (iterSeq_succ _ _ _) j).2

/-- Alternating convergence of the iterative sequence for $a > 0$ and $b > 0$ under $k_1 \ge 1$:
$(k_{2j})$ is antitone, $(k_{2j+1})$ is monotone, and after finitely many steps either the
sequence stabilizes at a fixed point $k^* \ge 1$ or enters a $2$-cycle $\{k', k''\}$ with
$1 \le k' < k''$. -/
theorem iterSeq_pos_convergence {a b : ℤ} (ha : 0 < a) (hb : 0 < b) {n : ℤ}
    (hadmis : 1 ≤ iterSeq n a b 1) :
    Antitone (fun j ↦ iterSeq n a b (2 * j)) ∧
      Monotone (fun j ↦ iterSeq n a b (2 * j + 1)) ∧
      ((∃ kStar J : ℕ, 1 ≤ kStar ∧ iterStep n a b kStar = kStar ∧
          ∀ j, J ≤ j → iterSeq n a b j = kStar) ∨
        (∃ k' k'' J : ℕ, 1 ≤ k' ∧ k' < k'' ∧
          iterStep n a b k'' = k' ∧ iterStep n a b k' = k'' ∧
          ∀ j, J ≤ j → iterSeq n a b (2 * j) = k'' ∧
            iterSeq n a b (2 * j + 1) = k')) := by
  refine ⟨iterSeq_pos_even_antitone ha hb n, iterSeq_pos_odd_monotone ha hb n, ?_⟩
  obtain ⟨k', k'', J, hk_le, hu1_le, _, hcy1, hcy2, hstab⟩ :=
    antitone_iter_eventually_alternating (iterStep_antitone_of_pos ha hb n)
      (iterSeq_zero_eq_iterStep _ _ _) (iterSeq_succ _ _ _)
  have hk'1 : 1 ≤ k' := hadmis.trans hu1_le
  rcases hk_le.eq_or_lt with rfl | hlt
  · left
    refine ⟨k', 2 * J, hk'1, hcy1, fun m hm ↦ ?_⟩
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · exact (hstab j (by omega)).1
    · exact (hstab j (by omega)).2
  · right
    exact ⟨k', k'', J, hk'1, hlt, hcy1, hcy2, hstab⟩

/-- When $a > 0$ and $b > 0$, any fixed point $k^* \ge 1$ of `iterStep n a b` is the greatest
$j \ge 1$ satisfying $a j + b p_j \le n$; hence $n = a k + b p_k$ has a solution (uniquely
$k = k^*$) if and only if $a k^* + b p_{k^*} = n$. -/
theorem fixedPoint_pos_isGreatest {n a b : ℤ} (ha : 0 < a) (hb : 0 < b) {kStar : ℕ}
    (hk1 : 1 ≤ kStar) (hfix : iterStep n a b kStar = kStar) :
    IsGreatest {j : ℕ | 1 ≤ j ∧ a * (j : ℤ) + b * (nthPrime1 j : ℤ) ≤ n} kStar ∧
      ((∃ k : ℕ, EqSol n a b k) ↔ a * (kStar : ℤ) + b * (nthPrime1 kStar : ℤ) = n) ∧
      ∀ k : ℕ, EqSol n a b k → k = kStar := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hp_le_real :
      (nthPrime1 kStar : ℝ) ≤ ((n : ℝ) - (a : ℝ) * (kStar : ℝ)) / (b : ℝ) := by
    rw [← le_primeCountingReal_iff_nthPrime1_le hk1, ← iterStep_eq_primeCountingReal _ _ hb, hfix]
  have hle_n : a * (kStar : ℤ) + b * (nthPrime1 kStar : ℤ) ≤ n := by
    have hmul : (nthPrime1 kStar : ℝ) * (b : ℝ) ≤ (n : ℝ) - (a : ℝ) * (kStar : ℝ) :=
      (le_div_iff₀ hb_pos).mp hp_le_real
    have hmul_int : (nthPrime1 kStar : ℤ) * b ≤ n - a * (kStar : ℤ) := by exact_mod_cast hmul
    linarith
  have hgreatest :
      IsGreatest {j : ℕ | 1 ≤ j ∧ a * (j : ℤ) + b * (nthPrime1 j : ℤ) ≤ n} kStar := by
    refine ⟨⟨hk1, hle_n⟩, fun j hj ↦ ?_⟩
    rcases hj with ⟨hj1, hj_le⟩
    by_contra! hlt
    have hk_succ : kStar + 1 ≤ j := hlt
    have hlin :
        a * ((kStar + 1 : ℕ) : ℤ) + b * (nthPrime1 (kStar + 1) : ℤ) ≤
          a * (j : ℤ) + b * (nthPrime1 j : ℤ) :=
      (strictMonoOn_linearPrime_of_pos ha hb).monotoneOn
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hj1) hk_succ
    have hsub : b * (nthPrime1 (kStar + 1) : ℤ) ≤ n - a * (kStar : ℤ) := by
      have : a * (kStar : ℤ) ≤ a * ((kStar + 1 : ℕ) : ℤ) :=
        Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (Nat.le_succ kStar)) ha.le
      linarith
    have hdiv : (nthPrime1 (kStar + 1) : ℝ) ≤ ((n : ℝ) - (a : ℝ) * (kStar : ℝ)) / (b : ℝ) := by
      rw [le_div_iff₀ hb_pos]
      exact_mod_cast (by linarith : (nthPrime1 (kStar + 1) : ℤ) * b ≤ n - a * (kStar : ℤ))
    have hpc : kStar + 1 ≤ iterStep n a b kStar := by
      rw [iterStep_eq_primeCountingReal _ _ hb]
      exact (le_primeCountingReal_iff_nthPrime1_le (by omega)).mpr hdiv
    omega
  have heq_iff :
      (∃ k : ℕ, EqSol n a b k) ↔ a * (kStar : ℤ) + b * (nthPrime1 kStar : ℤ) = n := by
    constructor
    · rintro ⟨k, hk⟩
      rw [eqSol_iff] at hk
      have hle : k ≤ kStar := hgreatest.2 ⟨hk.1, hk.2.symm.le⟩
      have hlin :
          a * (k : ℤ) + b * (nthPrime1 k : ℤ) ≤ a * (kStar : ℤ) + b * (nthPrime1 kStar : ℤ) :=
        (strictMonoOn_linearPrime_of_pos ha hb).monotoneOn
          (Set.mem_Ici.mpr hk.1) (Set.mem_Ici.mpr hk1) hle
      linarith [hk.2, hle_n]
    · intro heq
      exact ⟨kStar, (eqSol_iff n a b kStar).mpr ⟨hk1, heq.symm⟩⟩
  refine ⟨hgreatest, heq_iff, fun k hk ↦ ?_⟩
  have hkstar_sol : EqSol n a b kStar :=
    (eqSol_iff n a b kStar).mpr ⟨hk1, (heq_iff.mp ⟨k, hk⟩).symm⟩
  exact unique_eqSol_of_pos ha hb hk hkstar_sol

/-- Cycle gap bound: if $b > 0$ and $\{k', k''\}$ is a $2$-cycle of `iterStep n a b` with
$1 \le k' < k''$, then $(2b - a)(k'' - k') < 2b$. -/
theorem cycle_gap_bound_of_pos {n a b : ℤ} (hb : 0 < b) {k' k'' : ℕ} (hk' : 1 ≤ k')
    (hlt : k' < k'') (hcy1 : iterStep n a b k'' = k') (hcy2 : iterStep n a b k' = k'') :
    (2 * b - a) * ((k'' : ℤ) - (k' : ℤ)) < 2 * b := by
  let u : ℕ := ((n - a * (k'' : ℤ)) / b).toNat
  let v : ℕ := ((n - a * (k' : ℤ)) / b).toNat
  have hpu : Nat.primeCounting u = k' := by simpa [iterStep_def] using hcy1
  have hpv : Nat.primeCounting v = k'' := by simpa [iterStep_def] using hcy2
  have hu2 : 2 ≤ u := by
    by_contra! hu_lt
    have h0 : Nat.primeCounting u = 0 := Nat.primeCounting_eq_zero_iff.mpr (by omega)
    omega
  have huv : u < v := by
    by_contra! hvu
    have hle : k'' ≤ k' := by
      rw [← hpv, ← hpu]
      exact Nat.monotone_primeCounting hvu
    omega
  have hu_eq : (u : ℤ) = (n - a * (k'' : ℤ)) / b := Int.toNat_of_nonneg (by omega)
  have hv_eq : (v : ℤ) = (n - a * (k' : ℤ)) / b := Int.toNat_of_nonneg (by omega)
  let P : Finset ℕ := (Finset.Ioc u v).filter Nat.Prime
  have hP_card : P.card = k'' - k' := by
    rw [Nat.card_primes_Ioc_eq_primeCounting_sub huv.le, hpu, hpv]
  have hP_ne : P.Nonempty := by
    rw [← Finset.card_pos, hP_card]
    omega
  let qmin : ℕ := P.min' hP_ne
  let qmax : ℕ := P.max' hP_ne
  have hqmin_mem : qmin ∈ P := P.min'_mem hP_ne
  have hqmax_mem : qmax ∈ P := P.max'_mem hP_ne
  have hqmin_gt : u < qmin := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqmin_mem).1).1
  have hqmax_gt : u < qmax := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqmax_mem).1).1
  have hqmax_le : qmax ≤ v := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqmax_mem).1).2
  have hP_inj : Set.InjOn (fun q : ℕ ↦ (q - 1) / 2) P := by
    intro q₁ hq₁ q₂ hq₂ heq
    dsimp only at heq
    have hp1 : q₁.Prime := (Finset.mem_filter.mp hq₁).2
    have hu1 : u < q₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1
    have hp2 : q₂.Prime := (Finset.mem_filter.mp hq₂).2
    have hu2' : u < q₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1
    have hodd1 : Odd q₁ := hp1.odd_of_ne_two (by omega)
    have hodd2 : Odd q₂ := hp2.odd_of_ne_two (by omega)
    rcases hodd1 with ⟨r₁, hr₁⟩
    rcases hodd2 with ⟨r₂, hr₂⟩
    rw [hr₁, hr₂] at heq
    have h1 : (2 * r₁ + 1 - 1) / 2 = r₁ := by omega
    have h2 : (2 * r₂ + 1 - 1) / 2 = r₂ := by omega
    omega
  have hP_sub : P.image (fun q : ℕ ↦ (q - 1) / 2) ⊆
      Finset.Icc ((qmin - 1) / 2) ((qmax - 1) / 2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    have hlo : qmin ≤ q := P.min'_le q hq
    have hhi : q ≤ qmax := P.le_max' q hq
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (Nat.sub_le_sub_right hlo 1),
      Nat.div_le_div_right (Nat.sub_le_sub_right hhi 1)⟩
  have hcard_le : P.card ≤ (qmax - 1) / 2 - (qmin - 1) / 2 + 1 := by
    calc
      P.card = (P.image (fun q : ℕ ↦ (q - 1) / 2)).card :=
        (Finset.card_image_of_injOn hP_inj).symm
      _ ≤ (Finset.Icc ((qmin - 1) / 2) ((qmax - 1) / 2)).card := Finset.card_le_card hP_sub
      _ = (qmax - 1) / 2 + 1 - (qmin - 1) / 2 := Nat.card_Icc _ _
      _ ≤ (qmax - 1) / 2 - (qmin - 1) / 2 + 1 := by omega
  have hodd_min : Odd qmin :=
    (Finset.mem_filter.mp hqmin_mem).2.odd_of_ne_two (by omega)
  have hodd_max : Odd qmax :=
    (Finset.mem_filter.mp hqmax_mem).2.odd_of_ne_two (by omega)
  have hqmin_le_qmax : qmin ≤ qmax := P.min'_le qmax hqmax_mem
  have hgap_nat : 2 * (k'' - k' - 1) ≤ qmax - qmin := by
    rcases hodd_min with ⟨r₁, hr₁⟩
    rcases hodd_max with ⟨r₂, hr₂⟩
    rw [hr₁, hr₂] at hcard_le
    have hdiv1 : (2 * r₁ + 1 - 1) / 2 = r₁ := by omega
    have hdiv2 : (2 * r₂ + 1 - 1) / 2 = r₂ := by omega
    rw [hdiv1, hdiv2] at hcard_le
    omega
  have hgap_int : 2 * ((k'' : ℤ) - (k' : ℤ) - 1) ≤ (qmax : ℤ) - (qmin : ℤ) := by
    have : 2 * ((k'' - k' - 1 : ℕ) : ℤ) ≤ ((qmax - qmin : ℕ) : ℤ) := Int.ofNat_le.mpr hgap_nat
    omega
  have hlt_qmin : n - a * (k'' : ℤ) < b * (qmin : ℤ) := by
    have h1 : (n - a * (k'' : ℤ)) / b < (qmin : ℤ) := by
      rw [← hu_eq]
      exact Int.ofNat_lt.mpr hqmin_gt
    have h2 : (n - a * (k'' : ℤ)) / b + 1 ≤ (qmin : ℤ) := by omega
    have hmul : ((n - a * (k'' : ℤ)) / b + 1) * b ≤ (qmin : ℤ) * b :=
      Int.mul_le_mul_of_nonneg_right h2 hb.le
    have hdiv := Int.mul_ediv_add_emod (n - a * (k'' : ℤ)) b
    have hmod := Int.emod_lt_of_pos (n - a * (k'' : ℤ)) hb
    nlinarith
  have hle_qmax : b * (qmax : ℤ) ≤ n - a * (k' : ℤ) := by
    have h1 : (qmax : ℤ) ≤ (n - a * (k' : ℤ)) / b := by
      rw [← hv_eq]
      exact Int.ofNat_le.mpr hqmax_le
    have hmul : (qmax : ℤ) * b ≤ ((n - a * (k' : ℤ)) / b) * b :=
      Int.mul_le_mul_of_nonneg_right h1 hb.le
    have hdiv := Int.mul_ediv_add_emod (n - a * (k' : ℤ)) b
    have hmod := Int.emod_nonneg (n - a * (k' : ℤ)) hb.ne'
    nlinarith
  have hmul_gap : 2 * b * ((k'' : ℤ) - (k' : ℤ) - 1) ≤ b * ((qmax : ℤ) - (qmin : ℤ)) := by
    have := Int.mul_le_mul_of_nonneg_left hgap_int hb.le
    linarith
  nlinarith

/-- Real-division form of the $2$-cycle gap bound when $a < 2b$:
$k'' - k' < \frac{2b}{2b - a}$. -/
theorem cycle_gap_lt_div_of_lt_two_mul {n a b : ℤ} (hb : 0 < b) (hab : a < 2 * b)
    {k' k'' : ℕ} (hk' : 1 ≤ k') (hlt : k' < k'')
    (hcy1 : iterStep n a b k'' = k') (hcy2 : iterStep n a b k' = k'') :
    ((k'' : ℝ) - (k' : ℝ)) < (2 * (b : ℝ)) / (2 * (b : ℝ) - (a : ℝ)) := by
  have hbound : ((2 * b - a) * ((k'' : ℤ) - (k' : ℤ)) : ℝ) < (2 * b : ℝ) := by
    exact_mod_cast cycle_gap_bound_of_pos hb hk' hlt hcy1 hcy2
  have hden : (0 : ℝ) < 2 * (b : ℝ) - (a : ℝ) := by
    have : (a : ℝ) < 2 * (b : ℝ) := by exact_mod_cast hab
    linarith
  rw [lt_div_iff₀ hden, mul_comm]
  push_cast at hbound
  exact hbound

/-- When $b > 0$ and $a \le b$, any $2$-cycle $\{k', k''\}$ with $1 \le k' < k''$ satisfies
$k'' = k' + 1$. -/
theorem cycle_succ_of_le {n a b : ℤ} (hb : 0 < b) (hab : a ≤ b) {k' k'' : ℕ} (hk' : 1 ≤ k')
    (hlt : k' < k'') (hcy1 : iterStep n a b k'' = k') (hcy2 : iterStep n a b k' = k'') :
    k'' = k' + 1 := by
  have hbound := cycle_gap_bound_of_pos hb hk' hlt hcy1 hcy2
  by_contra! hne
  have h2 : (2 : ℤ) ≤ (k'' : ℤ) - (k' : ℤ) := by omega
  have hba : b ≤ 2 * b - a := by omega
  nlinarith

private lemma pos_of_cycle {n a b : ℤ} (hb : 0 < b) {k' k'' : ℕ} (hlt : k' < k'')
    (hcy1 : iterStep n a b k'' = k') (hcy2 : iterStep n a b k' = k'') : 0 < a := by
  by_contra! ha0
  have hle : k'' ≤ k' := by
    rcases ha0.lt_or_eq with ha_neg | rfl
    · calc
        k'' = iterStep n a b k' := hcy2.symm
        _ ≤ iterStep n a b k'' := iterStep_monotone_of_neg ha_neg hb n hlt.le
        _ = k' := hcy1
    · have h1 : iterStep n 0 b k' = iterStep n 0 b k'' := by
        simp only [iterStep_def, zero_mul, sub_zero]
      exact le_of_eq (hcy2.symm.trans (h1.trans hcy1))
  omega

/-- When $b > 0$ and $a \le b$, the presence of a $2$-cycle $\{k', k''\}$ with $1 \le k' < k''$
rules out any fixed point $k \ge 1$ of `iterStep n a b`. -/
theorem no_fixedPoint_of_cycle_of_le {n a b : ℤ} (hb : 0 < b) (hab : a ≤ b) {k' k'' : ℕ}
    (hk' : 1 ≤ k') (hlt : k' < k'') (hcy1 : iterStep n a b k'' = k')
    (hcy2 : iterStep n a b k' = k'') : ¬ ∃ k : ℕ, 1 ≤ k ∧ iterStep n a b k = k := by
  have ha : 0 < a := pos_of_cycle hb hlt hcy1 hcy2
  have hstep : k'' = k' + 1 := cycle_succ_of_le hb hab hk' hlt hcy1 hcy2
  have hanti := iterStep_antitone_of_pos ha hb n
  rintro ⟨k, _, hfix⟩
  rcases le_or_gt k k' with hle | hgt
  · have hge : k'' ≤ k := by
      rw [← hcy2, ← hfix]
      exact hanti hle
    omega
  · have hle' : k'' ≤ k := by omega
    have hle : k ≤ k' := by
      rw [← hfix, ← hcy1]
      exact hanti hle'
    omega

/-- When $b > 0$ and $a \le b$, the presence of a $2$-cycle $\{k', k''\}$ with $1 \le k' < k''$
implies that $n = a k + b p_k$ has no solution. -/
theorem no_eqSol_of_cycle_of_le {n a b : ℤ} (hb : 0 < b) (hab : a ≤ b) {k' k'' : ℕ}
    (hk' : 1 ≤ k') (hlt : k' < k'') (hcy1 : iterStep n a b k'' = k')
    (hcy2 : iterStep n a b k' = k'') : ¬ ∃ k : ℕ, EqSol n a b k := by
  rintro ⟨k, hk⟩
  exact no_fixedPoint_of_cycle_of_le hb hab hk' hlt hcy1 hcy2
    ⟨k, (eqSol_iff n a b k).mp hk |>.1, iterStep_eq_self_of_eqSol hb hk⟩

/-- When $a > 0$ and $b > 0$, any solution $k$ of $n = a k + b p_k$ when the iteration has a
$2$-cycle $\{k', k''\}$ with $k' < k''$ must lie strictly between $k'$ and $k''$: $k' < k < k''$. -/
theorem eqSol_between_cycle_of_pos {n a b : ℤ} (ha : 0 < a) (hb : 0 < b) {k' k'' : ℕ}
    (hlt : k' < k'') (hcy1 : iterStep n a b k'' = k') (hcy2 : iterStep n a b k' = k'')
    {k : ℕ} (hk : EqSol n a b k) : k' < k ∧ k < k'' := by
  have hfix : iterStep n a b k = k := iterStep_eq_self_of_eqSol hb hk
  have hanti := iterStep_antitone_of_pos ha hb n
  constructor
  · by_contra! hle
    have hge : k'' ≤ k := by
      rw [← hcy2, ← hfix]
      exact hanti hle
    omega
  · by_contra! hge
    have hle : k ≤ k' := by
      rw [← hfix, ← hcy1]
      exact hanti hge
    omega

/-- Complete characterization of the iterative method when $0 < a \le b$ and $k_1 \ge 1$: either
the iteration converges to a fixed point $k^*$, which gives the unique solution iff
$a k^* + b p_{k^*} = n$, or it enters a $2$-cycle $\{k', k' + 1\}$ and no solution exists. -/
theorem theo_sol_pos_of_le {n a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (hadmis : 1 ≤ iterSeq n a b 1) :
    (∃ kStar J : ℕ, 1 ≤ kStar ∧ iterStep n a b kStar = kStar ∧
      (∀ j, J ≤ j → iterSeq n a b j = kStar) ∧
      IsGreatest {j : ℕ | 1 ≤ j ∧ a * (j : ℤ) + b * (nthPrime1 j : ℤ) ≤ n} kStar ∧
      ((∃ k : ℕ, EqSol n a b k) ↔ a * (kStar : ℤ) + b * (nthPrime1 kStar : ℤ) = n) ∧
      ∀ k : ℕ, EqSol n a b k → k = kStar) ∨
    (∃ k' k'' J : ℕ, 1 ≤ k' ∧ k'' = k' + 1 ∧
      iterStep n a b k'' = k' ∧ iterStep n a b k' = k'' ∧
      (∀ j, J ≤ j → iterSeq n a b (2 * j) = k'' ∧ iterSeq n a b (2 * j + 1) = k') ∧
      (¬ ∃ k : ℕ, EqSol n a b k) ∧ ¬ ∃ k : ℕ, 1 ≤ k ∧ iterStep n a b k = k) := by
  rcases (iterSeq_pos_convergence ha hb hadmis).2.2 with
    ⟨kStar, J, hk1, hfix, hJ⟩ | ⟨k', k'', J, hk', hlt, hcy1, hcy2, hJ⟩
  · obtain ⟨hg, heq, huniq⟩ := fixedPoint_pos_isGreatest ha hb hk1 hfix
    exact Or.inl ⟨kStar, J, hk1, hfix, hJ, hg, heq, huniq⟩
  · have hstep := cycle_succ_of_le hb hab hk' hlt hcy1 hcy2
    exact Or.inr ⟨k', k'', J, hk', hstep, hcy1, hcy2, hJ,
      no_eqSol_of_cycle_of_le hb hab hk' hlt hcy1 hcy2,
      no_fixedPoint_of_cycle_of_le hb hab hk' hlt hcy1 hcy2⟩

/-! ### Section 3.2: Case $a < 0$ — monotonicity threshold, PNT growth, and search bound -/

/-- When $b > 0$ and $-b < a$, the function $k \mapsto a k + b p_k$ is strictly increasing on
$k \ge 1$. -/
theorem strictMonoOn_linearPrime_of_neg_lt {a b : ℤ} (hb : 0 < b) (hba : -b < a) :
    StrictMonoOn (fun k : ℕ ↦ a * (k : ℤ) + b * (nthPrime1 k : ℤ)) (Set.Ici 1) := by
  intro k hk l hl hkl
  have hk1 : 1 ≤ k := hk
  have hdiff : l - k ≤ nthPrime1 l - nthPrime1 k := by
    have hlt_sub : ∀ m : ℕ, k ≤ m → m - k ≤ nthPrime1 m - nthPrime1 k := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hlt_p : nthPrime1 m < nthPrime1 (m + 1) :=
          nthPrime1_strictMonoOn (Set.mem_Ici.mpr (by omega))
            (Set.mem_Ici.mpr (by omega)) (Nat.lt_succ_self m)
        have hle_p : nthPrime1 k ≤ nthPrime1 m :=
          nthPrime1_monoOn hk (Set.mem_Ici.mpr (by omega)) hm
        omega
    exact hlt_sub l hkl.le
  have hle_p : nthPrime1 k ≤ nthPrime1 l :=
    nthPrime1_monoOn hk hl hkl.le
  have hdiff_int : (l : ℤ) - (k : ℤ) ≤ (nthPrime1 l : ℤ) - (nthPrime1 k : ℤ) := by
    have : ((l - k : ℕ) : ℤ) ≤ ((nthPrime1 l - nthPrime1 k : ℕ) : ℤ) := Int.ofNat_le.mpr hdiff
    omega
  nlinarith

/-- When $b > 0$ and $-b < a$, the equation $n = a k + b p_k$ has at most one solution $k \ge 1$. -/
theorem unique_eqSol_of_neg_lt {n a b : ℤ} (hb : 0 < b) (hba : -b < a) {k₁ k₂ : ℕ}
    (h₁ : EqSol n a b k₁) (h₂ : EqSol n a b k₂) : k₁ = k₂ := by
  rw [eqSol_iff] at h₁ h₂
  exact (strictMonoOn_linearPrime_of_neg_lt hb hba).injOn
    (Set.mem_Ici.mpr h₁.1) (Set.mem_Ici.mpr h₂.1) (h₁.2.symm.trans h₂.2)

/-- Prime number theorem asymptotic for the $k$-th prime: $p_k \sim k \log k$ as $k \to \infty$. -/
theorem isEquivalent_nthPrime1_mul_log :
    (fun k : ℕ ↦ (nthPrime1 k : ℝ)) ~[atTop] fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ) := by
  have hp_atTop : Tendsto (fun k : ℕ ↦ (nthPrime1 k : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact_mod_cast (le_nthPrime1 hk).trans' (Nat.le_succ k)
  have hcount :
      Tendsto
        (fun k : ℕ ↦ (k : ℝ) / ((nthPrime1 k : ℝ) / Real.log (nthPrime1 k : ℝ)))
        atTop (𝓝 1) := by
    have hcomp := Nat.tendsto_primeCounting_floor_div_div_log.comp hp_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp only [Function.comp_def]
    rw [Nat.floor_natCast, primeCounting_nthPrime1 hk]
  have hk_equiv :
      (fun k : ℕ ↦ (k : ℝ)) ~[atTop]
        fun k : ℕ ↦ (nthPrime1 k : ℝ) / Real.log (nthPrime1 k : ℝ) := by
    have hne : ∀ᶠ k : ℕ in atTop,
        (nthPrime1 k : ℝ) / Real.log (nthPrime1 k : ℝ) ≠ 0 := by
      filter_upwards [hp_atTop.eventually_gt_atTop 1] with k hk
      exact (_root_.div_pos (by linarith) (Real.log_pos hk)).ne'
    exact (isEquivalent_iff_tendsto_one hne).mpr hcount
  have hlog_div :
      Tendsto (fun k : ℕ ↦ Real.log (nthPrime1 k : ℝ) / Real.log (k : ℝ)) atTop (𝓝 1) := by
    have hratio :
        Tendsto
          (fun k : ℕ ↦ ((nthPrime1 k : ℝ) / Real.log (nthPrime1 k : ℝ)) / (k : ℝ))
          atTop (𝓝 1) := by
      have hne : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≠ 0 := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        exact_mod_cast (by omega : k ≠ 0)
      exact (isEquivalent_iff_tendsto_one hne).mp hk_equiv.symm
    have hlog_ratio :
        Tendsto
          (fun k : ℕ ↦ Real.log (((nthPrime1 k : ℝ) / Real.log (nthPrime1 k : ℝ)) / (k : ℝ)))
          atTop (𝓝 0) := by
      rw [← Real.log_one]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    have hnum :
        Tendsto
          (fun k : ℕ ↦ Real.log ((nthPrime1 k : ℝ) / Real.log (nthPrime1 k : ℝ)) / Real.log (k : ℝ))
          atTop (𝓝 1) := by
      have h0 :
          Tendsto
            (fun k : ℕ ↦
              Real.log (((nthPrime1 k : ℝ) / Real.log (nthPrime1 k : ℝ)) / (k : ℝ)) /
                Real.log (k : ℝ) + 1)
            atTop (𝓝 (0 + 1)) :=
        (hlog_ratio.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add tendsto_const_nhds
      rw [zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2, hp_atTop.eventually_gt_atTop 1] with k hk hp1
      have hlogk : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      have hdiv0 : (nthPrime1 k : ℝ) / Real.log (nthPrime1 k : ℝ) ≠ 0 :=
        (_root_.div_pos (by linarith) (Real.log_pos hp1)).ne'
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [Real.log_div hdiv0 hk0, sub_div, div_self hlogk, sub_add_cancel]
    have hden :
        Tendsto
          (fun k : ℕ ↦
            Real.log ((nthPrime1 k : ℝ) / Real.log (nthPrime1 k : ℝ)) / Real.log (nthPrime1 k : ℝ))
          atTop (𝓝 1) := by
      have hlog_p_atTop : Tendsto (fun k : ℕ ↦ Real.log (nthPrime1 k : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp hp_atTop
      have h0 :
          Tendsto
            (fun k : ℕ ↦ 1 - Real.log (Real.log (nthPrime1 k : ℝ)) / Real.log (nthPrime1 k : ℝ))
            atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_log_div_self_atTop.comp hlog_p_atTop)
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [hp_atTop.eventually_gt_atTop 1] with k hp1
      have hp0 : (nthPrime1 k : ℝ) ≠ 0 := by linarith
      have hlogp : Real.log (nthPrime1 k : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
      rw [Real.log_div hp0 hlogp, sub_div, div_self hlogp]
    have hquot := hnum.div hden one_ne_zero
    rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hp_atTop.eventually_gt_atTop (Real.exp 1)] with
      k hk hp_exp
    have hp1 : 1 < (nthPrime1 k : ℝ) := (Real.one_lt_exp_iff.mpr one_pos).trans hp_exp
    have hlogp_gt1 : 1 < Real.log (nthPrime1 k : ℝ) := by
      have h1 : Real.log (Real.exp 1) < Real.log (nthPrime1 k : ℝ) :=
        Real.log_lt_log (Real.exp_pos 1) hp_exp
      rwa [Real.log_exp] at h1
    have hnum_ne : Real.log ((nthPrime1 k : ℝ) / Real.log (nthPrime1 k : ℝ)) ≠ 0 := by
      have hp0 : (nthPrime1 k : ℝ) ≠ 0 := by linarith
      have hlogp0 : Real.log (nthPrime1 k : ℝ) ≠ 0 := by linarith
      rw [Real.log_div hp0 hlogp0]
      have hlt : Real.log (Real.log (nthPrime1 k : ℝ)) < Real.log (nthPrime1 k : ℝ) := by
        have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (nthPrime1 k : ℝ))
        linarith
      linarith
    have hlogp0 : Real.log (nthPrime1 k : ℝ) ≠ 0 := by linarith
    have hlogk0 : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    dsimp only [Pi.div_apply]
    field_simp [hnum_ne, hlogp0, hlogk0]
  have hlog_equiv :
      (fun k : ℕ ↦ Real.log (nthPrime1 k : ℝ)) ~[atTop] fun k : ℕ ↦ Real.log (k : ℝ) := by
    have hne : ∀ᶠ k : ℕ in atTop, Real.log (k : ℝ) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 2] with k hk
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    exact (isEquivalent_iff_tendsto_one hne).mpr hlog_div
  have hp_equiv :
      (fun k : ℕ ↦ (nthPrime1 k : ℝ)) ~[atTop]
        fun k : ℕ ↦ (k : ℝ) * Real.log (nthPrime1 k : ℝ) := by
    have hmul := hk_equiv.symm.mul (IsEquivalent.refl (l := atTop)
      (u := fun k : ℕ ↦ Real.log (nthPrime1 k : ℝ)))
    refine hmul.congr_left ?_
    filter_upwards [hp_atTop.eventually_gt_atTop 1] with k hp1
    have hlogp : Real.log (nthPrime1 k : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
    dsimp only [Pi.mul_apply]
    rw [div_mul_cancel₀ _ hlogp]
  exact hp_equiv.trans ((IsEquivalent.refl (l := atTop) (u := fun k : ℕ ↦ (k : ℝ))).mul hlog_equiv)

/-- Asymptotic equivalence $a k + b p_k \sim (a + b \log k) k$ as $k \to \infty$ for $b > 0$. -/
theorem isEquivalent_linearPrime (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (fun k : ℕ ↦ (a : ℝ) * (k : ℝ) + (b : ℝ) * (nthPrime1 k : ℝ)) ~[atTop]
      fun k : ℕ ↦ ((a : ℝ) + (b : ℝ) * Real.log (k : ℝ)) * (k : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlog_atTop : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hden_atTop : Tendsto (fun k : ℕ ↦ (a : ℝ) + (b : ℝ) * Real.log (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (a : ℝ) (hlog_atTop.const_mul_atTop hb_pos)
  have hne : ∀ᶠ k : ℕ in atTop, ((a : ℝ) + (b : ℝ) * Real.log (k : ℝ)) * (k : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1, hden_atTop.eventually_gt_atTop 0] with k hk hpos
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact (mul_pos hpos hk0).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  have hp_ratio :
      Tendsto (fun k : ℕ ↦ (nthPrime1 k : ℝ) / ((k : ℝ) * Real.log (k : ℝ))) atTop (𝓝 1) := by
    have hne_p : ∀ᶠ k : ℕ in atTop, (k : ℝ) * Real.log (k : ℝ) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlog0 : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      exact (mul_pos hk0 hlog0).ne'
    exact (isEquivalent_iff_tendsto_one hne_p).mp isEquivalent_nthPrime1_mul_log
  have hterm1 : Tendsto (fun k : ℕ ↦ (a : ℝ) / ((a : ℝ) + (b : ℝ) * Real.log (k : ℝ)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_atTop
  have hterm2 :
      Tendsto (fun k : ℕ ↦ ((b : ℝ) * Real.log (k : ℝ)) / ((a : ℝ) + (b : ℝ) * Real.log (k : ℝ)))
        atTop (𝓝 1) := by
    have h0 :
        Tendsto (fun k : ℕ ↦ 1 - (a : ℝ) / ((a : ℝ) + (b : ℝ) * Real.log (k : ℝ)))
          atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hterm1
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hden_atTop.eventually_gt_atTop 0] with k hk
    field_simp [hk.ne']
    ring
  have hcomb := hterm1.add (hterm2.mul hp_ratio)
  rw [zero_add, mul_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hden_atTop.eventually_gt_atTop 0] with k hk hden
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hlog0 : Real.log (k : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
  dsimp only [Pi.div_apply]
  field_simp [hk0, hlog0, hden.ne']

/-- For any $a \in \mathbb{Z}$ and $b > 0$, $a k + b p_k \to +\infty$ as $k \to \infty$. -/
theorem tendsto_linearPrime_atTop (a : ℤ) {b : ℤ} (hb : 0 < b) :
    Tendsto (fun k : ℕ ↦ a * (k : ℤ) + b * (nthPrime1 k : ℤ)) atTop atTop := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hden_atTop : Tendsto (fun k : ℕ ↦ (a : ℝ) + (b : ℝ) * Real.log (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (a : ℝ)
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb_pos)
  have hrhs : Tendsto (fun k : ℕ ↦ ((a : ℝ) + (b : ℝ) * Real.log (k : ℝ)) * (k : ℝ)) atTop atTop :=
    hden_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
  have hlhs : Tendsto (fun k : ℕ ↦ (a : ℝ) * (k : ℝ) + (b : ℝ) * (nthPrime1 k : ℝ)) atTop atTop :=
    (isEquivalent_linearPrime a hb).symm.tendsto_atTop hrhs
  rw [tendsto_atTop_atTop] at hlhs ⊢
  intro M
  obtain ⟨K, hK⟩ := hlhs (M : ℝ)
  refine ⟨K, fun k hk ↦ ?_⟩
  exact_mod_cast hK k hk

/-- Explicit Chebyshev-derived threshold beyond which $a k + b p_k > n$ for $b \ge 1$. -/
noncomputable def linearPrimeSearchBound (n a b : ℤ) : ℕ :=
  let d : ℕ := max 1 b.toNat
  let C : ℕ := a.natAbs / d + 2
  max (n.natAbs / d + 1)
    (max (5 * C)
      (Nat.ceil (Real.exp (4 * Real.log 4 * (C : ℝ))) + 1))

/-- Defining equation for `linearPrimeSearchBound`. -/
theorem linearPrimeSearchBound_def (n a b : ℤ) :
    linearPrimeSearchBound n a b =
      max (n.natAbs / max 1 b.toNat + 1)
        (max (5 * (a.natAbs / max 1 b.toNat + 2))
          (Nat.ceil
            (Real.exp (4 * Real.log 4 * ((a.natAbs / max 1 b.toNat + 2 : ℕ) : ℝ))) + 1)) :=
  rfl

private lemma linearPrimeSearchBound_abs_spec {n a b : ℤ} (hb : 0 < b) {k : ℕ}
    (hk : linearPrimeSearchBound n a b ≤ k) :
    n < -(a.natAbs : ℤ) * (k : ℤ) + b * (nthPrime1 k : ℤ) := by
  let d : ℕ := max 1 b.toNat
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 b.toNat)
  have hd_cast : (d : ℤ) = b := by
    have : d = b.toNat := max_eq_right (by omega)
    omega
  let C : ℕ := a.natAbs / d + 2
  have hC2 : 2 ≤ C := Nat.le_add_left 2 _
  rw [linearPrimeSearchBound_def] at hk
  have hn_le : n.natAbs / d + 1 ≤ k := (le_max_left _ _).trans hk
  have h5C : 5 * C ≤ k :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hexp_nat :
      Nat.ceil (Real.exp (4 * Real.log 4 * (C : ℝ))) + 1 ≤ k :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hk1 : 1 ≤ k := by omega
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let x : ℝ := (C : ℝ) * (k : ℝ)
  have hx_gt1 : 1 < x := by
    have : (1 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 1 < C)
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  have hk_le_x : (k : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : 1 ≤ C)
    nlinarith
  have hexp_le_k : Real.exp (4 * Real.log 4 * (C : ℝ)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
      Nat.ceil (Real.exp (4 * Real.log 4 * (C : ℝ))) ≤ k))
  have hlog_ge : 4 * Real.log 4 * (C : ℝ) ≤ Real.log x := by
    have h1 : Real.log (Real.exp (4 * Real.log 4 * (C : ℝ))) ≤ Real.log x :=
      Real.log_le_log (Real.exp_pos _) (hexp_le_k.trans hk_le_x)
    rwa [Real.log_exp] at h1
  have hlog_sqrt_ge : 2 * Real.log 4 * (C : ℝ) ≤ Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (by linarith : 0 ≤ x)]
    linarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog_sqrt_pos : 0 < Real.log (Real.sqrt x) := by
    have : 0 < 2 * Real.log 4 * (C : ℝ) := by positivity
    linarith
  have hterm1 : Real.log 4 * x / Real.log (Real.sqrt x) ≤ (k : ℝ) / 2 := by
    rw [div_le_iff₀ hlog_sqrt_pos]
    have hmul : (k : ℝ) / 2 * (2 * Real.log 4 * (C : ℝ)) = Real.log 4 * x := by
      dsimp only [x]
      ring
    calc
      Real.log 4 * x = (k : ℝ) / 2 * (2 * Real.log 4 * (C : ℝ)) := hmul.symm
      _ ≤ (k : ℝ) / 2 * Real.log (Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hlog_sqrt_ge (by positivity)
  have hterm2 : Real.sqrt x < (k : ℝ) / 2 := by
    have hx_lt : x < ((k : ℝ) / 2) ^ 2 := by
      have h5 : (5 : ℝ) * (C : ℝ) ≤ (k : ℝ) := by exact_mod_cast h5C
      have h4 : 4 * (C : ℝ) < (k : ℝ) := by linarith
      dsimp only [x]
      nlinarith
    have := Real.sqrt_lt_sqrt (by linarith : 0 ≤ x) hx_lt
    rwa [Real.sqrt_sq (by positivity)] at this
  have hcheb := Chebyshev.pi_le_log4_mul_div hx_gt1
  have hpc_lt : Nat.primeCounting ⌊x⌋₊ < k := by
    have : (Nat.primeCounting ⌊x⌋₊ : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  let m : ℕ := (a.natAbs * k + n.natAbs) / d
  have hm_le_floor : m ≤ ⌊x⌋₊ := by
    rw [Nat.le_floor_iff (by linarith : 0 ≤ x)]
    have hm_nat : m ≤ C * k := by
      refine Nat.div_le_of_le_mul ?_
      have ha_le : a.natAbs ≤ (a.natAbs / d + 1) * d := by
        have ha_mod := Nat.div_add_mod a.natAbs d
        have ha_rem := Nat.mod_lt a.natAbs hd_pos
        nlinarith
      have hn_le' : n.natAbs < (n.natAbs / d + 1) * d := by
        have hn_mod := Nat.div_add_mod n.natAbs d
        have hn_rem := Nat.mod_lt n.natAbs hd_pos
        nlinarith
      have ha_mul : a.natAbs * k ≤ d * ((a.natAbs / d + 1) * k) := by
        calc
          a.natAbs * k ≤ ((a.natAbs / d + 1) * d) * k := Nat.mul_le_mul_right k ha_le
          _ = d * ((a.natAbs / d + 1) * k) := by ring
      have hn_lt_dk : n.natAbs ≤ d * k :=
        hn_le'.le.trans (Nat.mul_le_mul_left d hn_le |>.trans_eq (mul_comm d k) |> fun h ↦ by
          nlinarith)
      calc
        a.natAbs * k + n.natAbs ≤ d * ((a.natAbs / d + 1) * k) + d * k :=
          Nat.add_le_add ha_mul hn_lt_dk
        _ = d * ((a.natAbs / d + 2) * k) := by ring
        _ = d * (C * k) := rfl
    dsimp only [x]
    exact_mod_cast hm_nat
  have hm_pc : Nat.primeCounting m < k :=
    (Nat.monotone_primeCounting hm_le_floor).trans_lt hpc_lt
  have hm_lt_p : m < nthPrime1 k := (primeCounting_lt_iff_lt_nthPrime1 hk1).mp hm_pc
  have hm_mul_lt : a.natAbs * k + n.natAbs < d * nthPrime1 k := by
    have hsum_mod := Nat.div_add_mod (a.natAbs * k + n.natAbs) d
    have hsum_rem := Nat.mod_lt (a.natAbs * k + n.natAbs) hd_pos
    have hmul_le : d * (m + 1) ≤ d * nthPrime1 k := Nat.mul_le_mul_left d hm_lt_p
    dsimp only [m] at hmul_le
    nlinarith
  have hm_int : (a.natAbs : ℤ) * (k : ℤ) + (n.natAbs : ℤ) < b * (nthPrime1 k : ℤ) := by
    rw [← hd_cast]
    exact_mod_cast hm_mul_lt
  have hn_abs : n ≤ (n.natAbs : ℤ) := Int.le_natAbs
  linarith

/-- For any $n, a \in \mathbb{Z}$, $b > 0$, and $k \ge \mathrm{linearPrimeSearchBound}(n, a, b)$,
we have $n < a k + b p_k$. -/
theorem linearPrimeSearchBound_spec {n a b : ℤ} (hb : 0 < b) {k : ℕ}
    (hk : linearPrimeSearchBound n a b ≤ k) :
    n < a * (k : ℤ) + b * (nthPrime1 k : ℤ) := by
  have hlt := linearPrimeSearchBound_abs_spec hb hk
  have ha_le : -(a.natAbs : ℤ) ≤ a := by
    rcases Int.natAbs_eq a with h | h <;> omega
  have hmul_a : -(a.natAbs : ℤ) * (k : ℤ) ≤ a * (k : ℤ) :=
    Int.mul_le_mul_of_nonneg_right ha_le (Int.natCast_nonneg k)
  linarith

/-- For fixed $n, a \in \mathbb{Z}$ and $b > 0$, the set of solutions $k \ge 1$ to
$n = a k + b p_k$ is finite. -/
theorem finite_eqSol (n a : ℤ) {b : ℤ} (hb : 0 < b) :
    {k : ℕ | EqSol n a b k}.Finite := by
  refine (Set.finite_Iio (linearPrimeSearchBound n a b)).subset fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq, eqSol_iff] at hk
  rw [Set.mem_Iio]
  by_contra! hge
  have hlt := linearPrimeSearchBound_spec hb hge
  linarith [hk.2]

/-! ### Section 3.2: Iterative sequence for $a < 0$ -/

/-- When $a < 0$ and $b > 0$, the iterative sequence $(k_j)_{j \ge 0}$ is monotone increasing. -/
theorem iterSeq_monotone_of_neg {a b : ℤ} (ha : a < 0) (hb : 0 < b) (n : ℤ) :
    Monotone (iterSeq n a b) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  induction j with
  | zero => exact iterSeq_zero_le_one_of_neg ha hb n
  | succ j ih =>
    rw [iterSeq_succ, iterSeq_succ]
    exact iterStep_monotone_of_neg ha hb n ih

/-- For any $n, a \in \mathbb{Z}$ and $b > 0$, there exists a threshold $s \in \mathbb{N}$
satisfying $\pi((n - a s) / b) \le s$. -/
theorem exists_post_fixed_bound_of_neg (n a : ℤ) {b : ℤ} (hb : 0 < b) :
    ∃ s : ℕ, iterStep n a b s ≤ s := by
  let s : ℕ := linearPrimeSearchBound n a b
  have hlt := linearPrimeSearchBound_abs_spec hb (n := n) (a := a) (k := s + 1) (Nat.le_succ s)
  have ha_le : -(a.natAbs : ℤ) ≤ a := by
    rcases Int.natAbs_eq a with h | h <;> omega
  have hmul_a : -(a.natAbs : ℤ) * ((s + 1 : ℕ) : ℤ) ≤ a * (s : ℤ) := by
    have h1 : -(a.natAbs : ℤ) * (s : ℤ) ≤ a * (s : ℤ) :=
      Int.mul_le_mul_of_nonneg_right ha_le (Int.natCast_nonneg s)
    have hle1 : -(a.natAbs : ℤ) * ((s : ℤ) + 1) ≤ -(a.natAbs : ℤ) * (s : ℤ) := by
      nlinarith [Int.natCast_nonneg a.natAbs]
    simpa [Nat.cast_add, Nat.cast_one] using hle1.trans h1
  have hlt_b : n - a * (s : ℤ) < b * (nthPrime1 (s + 1) : ℤ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiv : ((n : ℝ) - (a : ℝ) * (s : ℝ)) / (b : ℝ) < (nthPrime1 (s + 1) : ℝ) := by
    rw [div_lt_iff₀ hb_pos]
    exact_mod_cast (by linarith : n - a * (s : ℤ) < (nthPrime1 (s + 1) : ℤ) * b)
  have hstep_lt : iterStep n a b s < s + 1 := by
    rw [iterStep_eq_primeCountingReal _ _ hb]
    exact primeCountingReal_lt_of_lt_nthPrime1 (by omega) hdiv
  exact ⟨s, by omega⟩

/-- When $a < 0$ and $b > 0$, any post-fixed bound $\pi((n - a s) / b) \le s$ is an upper bound
for the entire iterative sequence $(k_j)_{j \ge 0}$. -/
theorem iterSeq_le_of_post_fixed_bound {n a b : ℤ} (ha : a < 0) (hb : 0 < b) {s : ℕ}
    (hs : iterStep n a b s ≤ s) (j : ℕ) : iterSeq n a b j ≤ s := by
  induction j with
  | zero =>
    rw [iterSeq_zero_eq_iterStep]
    exact (iterStep_monotone_of_neg ha hb n (Nat.zero_le s)).trans hs
  | succ j ih =>
    rw [iterSeq_succ]
    exact (iterStep_monotone_of_neg ha hb n ih).trans hs

/-- When $a < 0$ and $b > 0$, the iterative sequence $(k_j)$ is monotone increasing and
eventually stabilizes at a fixed point $k^*$ of `iterStep n a b`. -/
theorem iterSeq_neg_converges {a b : ℤ} (ha : a < 0) (hb : 0 < b) (n : ℤ) :
    Monotone (iterSeq n a b) ∧
      ∃ kStar J : ℕ, iterStep n a b kStar = kStar ∧ ∀ j, J ≤ j → iterSeq n a b j = kStar := by
  have hmono := iterSeq_monotone_of_neg ha hb n
  obtain ⟨s, hs⟩ := exists_post_fixed_bound_of_neg n a hb
  obtain ⟨kStar, J, hJ⟩ :=
    monotone_nat_bdd_eventually_const hmono (iterSeq_le_of_post_fixed_bound ha hb hs)
  have hfix : iterStep n a b kStar = kStar := by
    calc
      iterStep n a b kStar = iterStep n a b (iterSeq n a b J) := by rw [hJ J le_rfl]
      _ = iterSeq n a b (J + 1) := (iterSeq_succ _ _ _ _).symm
      _ = kStar := hJ (J + 1) (Nat.le_succ J)
  exact ⟨hmono, kStar, J, hfix, hJ⟩

/-- When $a < 0$ and $b > 0$, every iterate $k_j$ lies strictly below every solution $s$ of
$n = a k + b p_k$. -/
theorem iterSeq_neg_lt_eqSol {n a b : ℤ} (ha : a < 0) (hb : 0 < b) {s : ℕ}
    (hs : EqSol n a b s) (j : ℕ) : iterSeq n a b j < s := by
  rcases (eqSol_iff n a b s).mp hs with ⟨hs1, heq⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hstep_lt : ∀ k : ℕ, k < s → iterStep n a b k < s := by
    intro k hk
    have hlt_int : n - a * (k : ℤ) < b * (nthPrime1 s : ℤ) := by
      have : a * (s : ℤ) < a * (k : ℤ) := by
        have : (k : ℤ) < (s : ℤ) := Int.ofNat_lt.mpr hk
        nlinarith
      linarith
    have hdiv : ((n : ℝ) - (a : ℝ) * (k : ℝ)) / (b : ℝ) < (nthPrime1 s : ℝ) := by
      rw [div_lt_iff₀ hb_pos]
      exact_mod_cast (by linarith : n - a * (k : ℤ) < (nthPrime1 s : ℤ) * b)
    rw [iterStep_eq_primeCountingReal _ _ hb]
    exact primeCountingReal_lt_of_lt_nthPrime1 hs1 hdiv
  induction j with
  | zero =>
    rw [iterSeq_zero_eq_iterStep]
    exact hstep_lt 0 hs1
  | succ j ih =>
    rw [iterSeq_succ]
    exact hstep_lt (iterSeq n a b j) ih

/-- When $a < 0$ and $b > 0$, the limiting fixed point $k^*$ of the iterative method is never a
solution of $n = a k + b p_k$. -/
theorem iterSeq_neg_fixedPoint_not_eqSol {n a b : ℤ} (ha : a < 0) (hb : 0 < b) {kStar : ℕ}
    (hconv : ∃ J : ℕ, ∀ j, J ≤ j → iterSeq n a b j = kStar) : ¬ EqSol n a b kStar := by
  intro hk
  obtain ⟨J, hJ⟩ := hconv
  have hlt := iterSeq_neg_lt_eqSol ha hb hk J
  rw [hJ J le_rfl] at hlt
  exact lt_irrefl kStar hlt

end Papers.arxiv_2111_14234
