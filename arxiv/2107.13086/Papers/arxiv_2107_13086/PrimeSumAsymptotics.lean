module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martin Lind,
"A sharp estimate of the discrepancy of a certain numerical sequence",
arXiv:2107.13086v1, https://arxiv.org/abs/2107.13086.
Original paper copyright (c) 2021 Martin Lind, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.NumberTheory.CongruentPrimes.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import TauCeti.NumberTheory.PrimeCounting

/-!
# Prime-Sum Asymptotics and Block-Index Inversion

This module formalizes Section 3 ("Some asymptotic formulae") of Martin Lind,
*A sharp estimate of the discrepancy of a certain numerical sequence*
(`arXiv:2107.13086v1`, <https://arxiv.org/abs/2107.13086>), establishing:

- **Asymptotic formula for the $m$-th prime**: $p_m = m \ln(m) (1 + o(1))$ as $m \to \infty$
  (`tendsto_nthPrimeOne_div_mul_log`, `isEquivalent_nthPrimeOne_mul_log`), deduced unconditionally
  from the rational Prime Number Theorem `Nat.tendsto_primeCounting_floor_div_div_log`.
- **Cumulative block-length sum $P(m) = \sum_{k=1}^m (p_k - 1)$**: basic evaluation, strict
  monotonicity, linear lower bound, and the asymptotic formula
  $P(m) = \frac{m^2}{2} \ln(m) (1 + o(1))$ (`primePredSum`,
  `tendsto_primePredSum_div_half_sq_mul_log`, `isEquivalent_primePredSum_half_sq_mul_log`).
- **Principal Lambert $W$ branch identities and asymptotics**: the exponential quotient identity
  $e^{W(x)} = x / W(x)$ for $x \ge -e^{-1}$ with $x \ne 0$ (`exp_lambertW_eq_div`) and the
  scaled integer-argument limit $W(k N) / \ln(N) \to 1$ for $k \ge 1$
  (`tendsto_lambertW_nat_mul_div_log`).
- **Block-index inversion**: unique existence and properties of the natural number $m = m(N)$
  satisfying $P(m) \le N < P(m + 1)$ (`existsUnique_primePredSum_le_and_lt`, `primeBlockIndex`),
  the forward asymptotic $N = (\frac{1}{2} + o(1)) m^2 \ln(m)$
  (`tendsto_div_primeBlockIndex_sq_mul_log`), the Lambert-$W$ inverted asymptotic
  $m = (2 + o(1)) \sqrt{N / \ln(N)}$ (`tendsto_primeBlockIndex_div_sqrt_div_log`), and the
  companion ratio $\sqrt{N \ln(N)} / p_{m(N)+1} \to 1$
  (`tendsto_sqrt_mul_log_div_nthPrimeOne_primeBlockIndex_succ`).

## Main declarations

- `Papers.arxiv_2107_13086.tendsto_nthPrimeOne_div_mul_log`,
  `Papers.arxiv_2107_13086.isEquivalent_nthPrimeOne_mul_log`: $m$-th prime asymptotic
  $p_m \sim m \ln m$.
- `Papers.arxiv_2107_13086.primePredSum`,
  `Papers.arxiv_2107_13086.strictMono_primePredSum`,
  `Papers.arxiv_2107_13086.le_primePredSum`,
  `Papers.arxiv_2107_13086.tendsto_primePredSum_div_half_sq_mul_log`,
  `Papers.arxiv_2107_13086.isEquivalent_primePredSum_half_sq_mul_log`: block-length
  sum $P(m) = \sum_{k=1}^m (p_k - 1)$ and its asymptotic $\frac{m^2}{2} \ln m$.
- `Papers.arxiv_2107_13086.exp_lambertW_eq_div`,
  `Papers.arxiv_2107_13086.tendsto_lambertW_nat_mul_div_log`: Lambert $W$ exponential
  identity and scaled asymptotic formula.
- `Papers.arxiv_2107_13086.existsUnique_primePredSum_le_and_lt`,
  `Papers.arxiv_2107_13086.primeBlockIndex`,
  `Papers.arxiv_2107_13086.primeBlockIndex_spec`,
  `Papers.arxiv_2107_13086.primeBlockIndex_eq_iff`,
  `Papers.arxiv_2107_13086.monotone_primeBlockIndex`,
  `Papers.arxiv_2107_13086.tendsto_primeBlockIndex_atTop`,
  `Papers.arxiv_2107_13086.tendsto_div_primeBlockIndex_sq_mul_log`,
  `Papers.arxiv_2107_13086.tendsto_primeBlockIndex_div_sqrt_div_log`,
  `Papers.arxiv_2107_13086.tendsto_sqrt_mul_log_div_nthPrimeOne_primeBlockIndex_succ`:
  unique block index $m(N)$ with $P(m) \le N < P(m + 1)$ and its asymptotic relations with $N$.

## Source correspondence

`arXiv:2107.13086v1`, Section 3 (`main.tex`, lines 227–306) and Section 4 lower-bound step
(`main.tex`, lines 331–346):

- Equation `(10)` (`\label{primeNoThm}`): `tendsto_nthPrimeOne_div_mul_log`,
  `isEquivalent_nthPrimeOne_mul_log`.
- Definition of $P(m)$ and Equation `(11)` (`\label{sumPrimes}`): `primePredSum`,
  `primePredSum_def`, `primePredSum_zero`, `primePredSum_succ`, `primePredSum_one`,
  `primePredSum_two`, `primePredSum_three`, `strictMono_primePredSum`, `le_primePredSum`,
  `tendsto_primePredSum_div_half_sq_mul_log`, `isEquivalent_primePredSum_half_sq_mul_log`.
- Equations `(12)` and `(13)` (`\label{lambertIdentity}`, `\label{lambertAsymp}`):
  `exp_lambertW_eq_div`, `tendsto_lambertW_nat_mul_div_log`.
- Lemma 8 (`\label{mainLemma}`, `\label{mDefinition}`, `\label{mAsymptotic2}`,
  `\label{mAsymptotic}`): `existsUnique_primePredSum_le_and_lt`, `primeBlockIndex`,
  `primeBlockIndex_def`, `primeBlockIndex_spec`, `primeBlockIndex_eq_iff`, `primeBlockIndex_zero`,
  `one_le_primeBlockIndex`, `primeBlockIndex_primePredSum`, `monotone_primeBlockIndex`,
  `tendsto_primeBlockIndex_atTop`, `tendsto_div_primeBlockIndex_sq_mul_log`,
  `tendsto_primeBlockIndex_div_sqrt_div_log`.
- Companion prime-block ratio (`main.tex`, lines 331–346):
  `tendsto_sqrt_mul_log_div_nthPrimeOne_primeBlockIndex_succ`.

## Formalization notes

None.
-/

public section

open Asymptotics Filter Finset
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_13086

/-! ### Asymptotic formula for the $m$-th prime -/

private lemma tendsto_nthPrimeOne_cast_atTop :
    Tendsto (fun m : ℕ ↦ (Nat.nthPrimeOne m : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun m ↦ Nat.cast_le.mpr (Nat.le_nthPrimeOne m)) tendsto_natCast_atTop_atTop

private lemma primeCounting_nthPrimeOne {m : ℕ} (hm : 1 ≤ m) :
    Nat.primeCounting (Nat.nthPrimeOne m) = m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.nthPrimeOne_succ, Nat.primeCounting_nth_prime]

private lemma tendsto_mul_log_nthPrimeOne_div :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.log (Nat.nthPrimeOne m : ℝ) / (Nat.nthPrimeOne m : ℝ))
      atTop (nhds 1) := by
  have hcomp := Nat.tendsto_primeCounting_floor_div_div_log.comp tendsto_nthPrimeOne_cast_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp2 : (2 : ℝ) ≤ (Nat.nthPrimeOne m : ℝ) :=
    Nat.cast_le.mpr (Nat.two_le_nthPrimeOne m)
  have hp_pos : (0 : ℝ) < (Nat.nthPrimeOne m : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (Nat.nthPrimeOne m : ℝ) := Real.log_pos (by linarith)
  dsimp only [Function.comp_def]
  rw [Nat.floor_natCast, primeCounting_nthPrimeOne hm, div_div_eq_mul_div]

private lemma tendsto_log_div_log_nthPrimeOne :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / Real.log (Nat.nthPrimeOne m : ℝ)) atTop (nhds 1) := by
  let R : ℕ → ℝ :=
    fun m ↦ (m : ℝ) * Real.log (Nat.nthPrimeOne m : ℝ) / (Nat.nthPrimeOne m : ℝ)
  let L : ℕ → ℝ := fun m ↦ Real.log (Nat.nthPrimeOne m : ℝ)
  have hR : Tendsto R atTop (nhds 1) := tendsto_mul_log_nthPrimeOne_div
  have hL_top : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_nthPrimeOne_cast_atTop
  have hlogR : Tendsto (fun m ↦ Real.log (R m)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hR
  have hterm1 : Tendsto (fun m ↦ Real.log (R m) / L m) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hlogR.mul (tendsto_inv_atTop_zero.comp hL_top)
  have hterm2 : Tendsto (fun m ↦ Real.log (L m) / L m) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL_top
  have hcomb : Tendsto (fun m ↦ Real.log (R m) / L m + 1 - Real.log (L m) / L m)
      atTop (nhds 1) := by
    simpa using (hterm1.add tendsto_const_nhds).sub hterm2
  have hR_pos : ∀ᶠ m in atTop, 0 < R m := hR.eventually (Ioi_mem_nhds zero_lt_one)
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hR_pos] with m hm hRm
  have hp2 : (2 : ℝ) ≤ (Nat.nthPrimeOne m : ℝ) :=
    Nat.cast_le.mpr (Nat.two_le_nthPrimeOne m)
  have hp_pos : (0 : ℝ) < (Nat.nthPrimeOne m : ℝ) := by linarith
  have hLm_pos : 0 < L m := Real.log_pos (by linarith)
  have hm_eq : (m : ℝ) = R m * (Nat.nthPrimeOne m : ℝ) / L m := by
    dsimp only [R, L] at hLm_pos ⊢
    field_simp [hp_pos.ne', hLm_pos.ne']
  have hlogm : Real.log (m : ℝ) = Real.log (R m) + L m - Real.log (L m) := by
    rw [hm_eq, Real.log_div (mul_pos hRm hp_pos).ne' hLm_pos.ne',
      Real.log_mul hRm.ne' hp_pos.ne']
  rw [hlogm]
  dsimp only [L] at hLm_pos ⊢
  field_simp [hLm_pos.ne']

/-- The ratio of the $m$-th prime $p_m$ to $m \ln m$ tends to $1$ as $m \to \infty$. -/
theorem tendsto_nthPrimeOne_div_mul_log :
    Filter.Tendsto (fun m : ℕ ↦ (Nat.nthPrimeOne m : ℝ) / ((m : ℝ) * Real.log (m : ℝ)))
      Filter.atTop (nhds 1) := by
  have hprod := tendsto_mul_log_nthPrimeOne_div.mul tendsto_log_div_log_nthPrimeOne
  rw [mul_one] at hprod
  have hinv := hprod.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hp2 : (2 : ℝ) ≤ (Nat.nthPrimeOne m : ℝ) :=
    Nat.cast_le.mpr (Nat.two_le_nthPrimeOne m)
  have hp_ne : (Nat.nthPrimeOne m : ℝ) ≠ 0 := by linarith
  have hlogp_ne : Real.log (Nat.nthPrimeOne m : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [hm_ne, hlogm_ne, hp_ne, hlogp_ne]

/-- Asymptotic equivalence $p_m \sim m \ln m$ as $m \to \infty$ for the $1$-indexed prime
sequence `Nat.nthPrimeOne`. -/
theorem isEquivalent_nthPrimeOne_mul_log :
    Asymptotics.IsEquivalent Filter.atTop
      (fun m : ℕ ↦ (Nat.nthPrimeOne m : ℝ))
      (fun m : ℕ ↦ (m : ℝ) * Real.log (m : ℝ)) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_nthPrimeOne_div_mul_log

/-! ### Cumulative prime-minus-one block sum $P(m)$ -/

/-- The cumulative block-length sum $P(m) = \sum_{k=1}^m (p_k - 1)$, where $p_k$ is the $k$-th
prime number (`Nat.nthPrimeOne k`). -/
noncomputable def primePredSum (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 m, (Nat.nthPrimeOne k - 1)

/-- Definitional unfolding of `primePredSum`. -/
theorem primePredSum_def (m : ℕ) :
    primePredSum m = ∑ k ∈ Finset.Icc 1 m, (Nat.nthPrimeOne k - 1) := by rfl

@[simp, grind =]
theorem primePredSum_zero : primePredSum 0 = 0 := by
  rw [primePredSum_def]
  simp

/-- Step recurrence $P(m + 1) = P(m) + (p_{m+1} - 1)$ for `primePredSum`. -/
theorem primePredSum_succ (m : ℕ) :
    primePredSum (m + 1) = primePredSum m + (Nat.nthPrimeOne (m + 1) - 1) := by
  rw [primePredSum_def, primePredSum_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

/-- Evaluation $P(1) = p_1 - 1 = 1$. -/
theorem primePredSum_one : primePredSum 1 = 1 := by
  rw [primePredSum_succ 0, primePredSum_zero, zero_add, Nat.nthPrimeOne_one]

/-- Evaluation $P(2) = (p_1 - 1) + (p_2 - 1) = 3$. -/
theorem primePredSum_two : primePredSum 2 = 3 := by
  rw [primePredSum_succ 1, primePredSum_one, Nat.nthPrimeOne_two]

/-- Evaluation $P(3) = (p_1 - 1) + (p_2 - 1) + (p_3 - 1) = 7$. -/
theorem primePredSum_three : primePredSum 3 = 7 := by
  rw [primePredSum_succ 2, primePredSum_two, Nat.nthPrimeOne_three]

/-- `primePredSum` is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_primePredSum : StrictMono primePredSum := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hp : 2 ≤ Nat.nthPrimeOne (m + 1) := Nat.two_le_nthPrimeOne (m + 1)
  rw [primePredSum_succ]
  omega

/-- Every natural number $m$ satisfies $m \le P(m)$. -/
theorem le_primePredSum (m : ℕ) : m ≤ primePredSum m :=
  strictMono_primePredSum.id_le m

private lemma sum_Icc_one_cast (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, (k : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    push_cast
    ring

private lemma Icc_sdiff_Icc_eq_Ioc (M m : ℕ) :
    Finset.Icc 1 m \ Finset.Icc 1 M = Finset.Ioc M m := by
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
  omega

private lemma sum_Ioc_cast {M m : ℕ} (hM : M ≤ m) :
    (∑ k ∈ Finset.Ioc M m, (k : ℝ)) =
      ((m : ℝ) * ((m : ℝ) + 1) - (M : ℝ) * ((M : ℝ) + 1)) / 2 := by
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_right hM
  rw [← Icc_sdiff_Icc_eq_Ioc, Finset.sum_sdiff_eq_sub hsub, sum_Icc_one_cast, sum_Icc_one_cast]
  ring

private lemma tendsto_sum_Icc_mul_log_div_half_sq_mul_log :
    Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ)) /
          ((m : ℝ) ^ 2 / 2 * Real.log (m : ℝ)))
      atTop (nhds 1) := by
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_div :
      Tendsto (fun m : ℕ ↦ Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_top
  have hinv_log : Tendsto (fun m : ℕ ↦ 1 / Real.log (m : ℝ)) atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlog_top
  have hinv_m : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow_lim :
      Tendsto
        (fun m : ℕ ↦
          (1 - Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)) *
            (1 - 1 / Real.log (m : ℝ)))
        atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hloglog_div).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_log)
  have hhigh_lim : Tendsto (fun m : ℕ ↦ 1 + 1 / (m : ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with m hm
    have hm_pos : 0 < (m : ℝ) := (Real.exp_pos 1).trans_le hm
    have hlog_ge : 1 ≤ Real.log (m : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hm
    have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans_le hlog_ge
    have hq_ge : 1 ≤ (m : ℝ) / Real.log (m : ℝ) :=
      (one_le_div hlog_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hm_pos])
    have hq_le : (m : ℝ) / Real.log (m : ℝ) ≤ (m : ℝ) := div_le_self hm_pos.le hlog_ge
    let M : ℕ := ⌊(m : ℝ) / Real.log (m : ℝ)⌋₊
    have hM_le : M ≤ m := Nat.floor_le_of_le hq_le
    have hM_real : (M : ℝ) ≤ (m : ℝ) / Real.log (m : ℝ) := Nat.floor_le (by positivity)
    have hM1_le : (M : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hM_le 1
    have hsub_set : Finset.Ioc M m ⊆ Finset.Icc 1 m := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
    have hterm_nn : ∀ k ∈ Finset.Icc 1 m, 0 ≤ (k : ℝ) * Real.log (k : ℝ) := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
      exact mul_nonneg (by linarith) (Real.log_nonneg hk1)
    have hsum_ge1 :
        ∑ k ∈ Finset.Ioc M m, (k : ℝ) * Real.log (k : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun k hk _ ↦ hterm_nn k hk
    have hsum_ge2 :
        Real.log ((m : ℝ) / Real.log (m : ℝ)) * (∑ k ∈ Finset.Ioc M m, (k : ℝ)) ≤
          ∑ k ∈ Finset.Ioc M m, (k : ℝ) * Real.log (k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_gt : (m : ℝ) / Real.log (m : ℝ) < (k : ℝ) :=
        Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hk).1
      have hlog_le : Real.log ((m : ℝ) / Real.log (m : ℝ)) ≤ Real.log (k : ℝ) :=
        Real.log_le_log (zero_lt_one.trans_le hq_ge) hk_gt.le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hM_prod :
        (M : ℝ) * ((M : ℝ) + 1) ≤ ((m : ℝ) / Real.log (m : ℝ)) * ((m : ℝ) + 1) :=
      mul_le_mul hM_real hM1_le (by positivity) (by positivity)
    have hdiff_ge :
        (1 - 1 / Real.log (m : ℝ)) * (m : ℝ) ^ 2 ≤
          (m : ℝ) * ((m : ℝ) + 1) - (M : ℝ) * ((M : ℝ) + 1) := by
      have hfac_nn : 0 ≤ 1 - 1 / Real.log (m : ℝ) :=
        sub_nonneg.mpr (div_le_one_of_le₀ hlog_ge hlog_pos.le)
      have hsq_le : (m : ℝ) ^ 2 ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
      calc (1 - 1 / Real.log (m : ℝ)) * (m : ℝ) ^ 2
          ≤ (1 - 1 / Real.log (m : ℝ)) * ((m : ℝ) * ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsq_le hfac_nn
        _ = (m : ℝ) * ((m : ℝ) + 1) - ((m : ℝ) / Real.log (m : ℝ)) * ((m : ℝ) + 1) := by
            field_simp [hlog_pos.ne']
        _ ≤ (m : ℝ) * ((m : ℝ) + 1) - (M : ℝ) * ((M : ℝ) + 1) := by linarith
    have hlogq_nn : 0 ≤ Real.log ((m : ℝ) / Real.log (m : ℝ)) := Real.log_nonneg hq_ge
    have hlogq_eq :
        Real.log ((m : ℝ) / Real.log (m : ℝ)) =
          (1 - Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)) * Real.log (m : ℝ) := by
      rw [Real.log_div hm_pos.ne' hlog_pos.ne']
      field_simp [hlog_pos.ne']
    have hden_pos : 0 < (m : ℝ) ^ 2 / 2 * Real.log (m : ℝ) := by positivity
    rw [le_div_iff₀ hden_pos]
    calc (1 - Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)) *
          (1 - 1 / Real.log (m : ℝ)) * ((m : ℝ) ^ 2 / 2 * Real.log (m : ℝ))
        = Real.log ((m : ℝ) / Real.log (m : ℝ)) *
            (((1 - 1 / Real.log (m : ℝ)) * (m : ℝ) ^ 2) / 2) := by
            rw [hlogq_eq]; ring
      _ ≤ Real.log ((m : ℝ) / Real.log (m : ℝ)) *
            (((m : ℝ) * ((m : ℝ) + 1) - (M : ℝ) * ((M : ℝ) + 1)) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hlogq_nn
      _ = Real.log ((m : ℝ) / Real.log (m : ℝ)) * (∑ k ∈ Finset.Ioc M m, (k : ℝ)) := by
          rw [sum_Ioc_cast hM_le]
      _ ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ) := hsum_ge2.trans hsum_ge1
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hm_pos : 0 < (m : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hden_pos : 0 < (m : ℝ) ^ 2 / 2 * Real.log (m : ℝ) := by positivity
    have hsum_le :
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ) ≤
          (∑ k ∈ Finset.Icc 1 m, (k : ℝ)) * Real.log (m : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hk_pos (Nat.cast_le.mpr hkm)) hk_pos.le
    rw [div_le_iff₀ hden_pos]
    calc ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * Real.log (k : ℝ)
        ≤ (∑ k ∈ Finset.Icc 1 m, (k : ℝ)) * Real.log (m : ℝ) := hsum_le
      _ = ((m : ℝ) * ((m : ℝ) + 1) / 2) * Real.log (m : ℝ) := by rw [sum_Icc_one_cast]
      _ = (1 + 1 / (m : ℝ)) * ((m : ℝ) ^ 2 / 2 * Real.log (m : ℝ)) := by
          field_simp [hm_pos.ne']

private lemma tendsto_sum_Icc_div_of_tendsto_div {a b D : ℕ → ℝ}
    (hb_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ b k) (hb_pos : ∀ k : ℕ, 2 ≤ k → 0 < b k)
    (hab : Tendsto (fun k : ℕ ↦ a k / b k) atTop (nhds 1))
    (hD_top : Tendsto D atTop atTop)
    (hsum_b : Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Icc 1 m, b k) / D m) atTop (nhds 1)) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.Icc 1 m, a k) / D m) atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hab) δ hδ)
  let K₀ : ℕ := max 2 K₁
  let C : ℝ := |∑ k ∈ Finset.Icc 1 K₀, (a k - b k)|
  have hC_tend : Tendsto (fun m : ℕ ↦ C / D m) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hD_top)
  have hC_small : ∀ᶠ m : ℕ in atTop, C / D m < δ :=
    (Metric.tendsto_nhds.mp hC_tend δ hδ).mono fun m hm ↦ by
      rw [Real.dist_eq, sub_zero] at hm
      exact lt_of_le_of_lt (le_abs_self _) hm
  have hb_close : ∀ᶠ m : ℕ in atTop,
      dist ((∑ k ∈ Finset.Icc 1 m, b k) / D m) 1 < min δ 1 :=
    (Metric.tendsto_nhds.mp hsum_b) (min δ 1) (lt_min hδ zero_lt_one)
  filter_upwards [eventually_ge_atTop K₀, hD_top.eventually_gt_atTop 0, hC_small, hb_close]
    with m hm hDm hCm hbm
  rw [Real.dist_eq] at hbm ⊢
  have hbm_δ : |(∑ k ∈ Finset.Icc 1 m, b k) / D m - 1| < δ :=
    hbm.trans_le (min_le_left _ _)
  have hbm_2 : (∑ k ∈ Finset.Icc 1 m, b k) / D m < 2 := by
    have h1 : |(∑ k ∈ Finset.Icc 1 m, b k) / D m - 1| < 1 :=
      hbm.trans_le (min_le_right _ _)
    linarith [(abs_lt.mp h1).2]
  have hsub_K₀ : Finset.Icc 1 K₀ ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_right hm
  have hsplit :
      (∑ k ∈ Finset.Icc 1 m, a k) - (∑ k ∈ Finset.Icc 1 m, b k) =
        (∑ k ∈ Finset.Icc 1 K₀, (a k - b k)) + (∑ k ∈ Finset.Ioc K₀ m, (a k - b k)) := by
    rw [← Finset.sum_sub_distrib, ← Icc_sdiff_Icc_eq_Ioc, Finset.sum_sdiff_eq_sub hsub_K₀]
    ring
  have htail :
      |∑ k ∈ Finset.Ioc K₀ m, (a k - b k)| ≤ δ * (∑ k ∈ Finset.Icc 1 m, b k) := by
    have h1 : |∑ k ∈ Finset.Ioc K₀ m, (a k - b k)| ≤ ∑ k ∈ Finset.Ioc K₀ m, |a k - b k| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ k ∈ Finset.Ioc K₀ m, |a k - b k| ≤ ∑ k ∈ Finset.Ioc K₀ m, δ * b k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_gt : K₀ < k := (Finset.mem_Ioc.mp hk).1
      have hk2 : 2 ≤ k := (le_max_left 2 K₁).trans hk_gt.le
      have hkK₁ : K₁ ≤ k := (le_max_right 2 K₁).trans hk_gt.le
      have hbk_pos : 0 < b k := hb_pos k hk2
      have hdist := hK₁ k hkK₁
      rw [Real.dist_eq] at hdist
      have hquot : |a k - b k| / b k = |a k / b k - 1| := by
        calc |a k - b k| / b k = |(a k - b k) / b k| := by rw [abs_div, abs_of_pos hbk_pos]
          _ = |a k / b k - 1| := by rw [sub_div, div_self hbk_pos.ne']
      exact (div_le_iff₀ hbk_pos).mp (hquot.trans_lt hdist).le
    have h3 : ∑ k ∈ Finset.Ioc K₀ m, δ * b k ≤ ∑ k ∈ Finset.Icc 1 m, δ * b k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ ↦
        mul_nonneg hδ.le (hb_nn k (Finset.mem_Icc.mp hk).1)
      intro k hk
      rw [Finset.mem_Ioc] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
    calc |∑ k ∈ Finset.Ioc K₀ m, (a k - b k)|
        ≤ ∑ k ∈ Finset.Ioc K₀ m, |a k - b k| := h1
      _ ≤ ∑ k ∈ Finset.Ioc K₀ m, δ * b k := h2
      _ ≤ ∑ k ∈ Finset.Icc 1 m, δ * b k := h3
      _ = δ * (∑ k ∈ Finset.Icc 1 m, b k) := (Finset.mul_sum _ _ _).symm
  have hdiff_abs :
      |(∑ k ∈ Finset.Icc 1 m, a k) - (∑ k ∈ Finset.Icc 1 m, b k)| ≤
        C + δ * (∑ k ∈ Finset.Icc 1 m, b k) := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add le_rfl htail)
  have hdiff_div :
      |(∑ k ∈ Finset.Icc 1 m, a k) / D m - (∑ k ∈ Finset.Icc 1 m, b k) / D m| ≤
        C / D m + δ * ((∑ k ∈ Finset.Icc 1 m, b k) / D m) := by
    rw [← sub_div, abs_div, abs_of_pos hDm]
    calc |(∑ k ∈ Finset.Icc 1 m, a k) - (∑ k ∈ Finset.Icc 1 m, b k)| / D m
        ≤ (C + δ * (∑ k ∈ Finset.Icc 1 m, b k)) / D m :=
          div_le_div_of_nonneg_right hdiff_abs hDm.le
      _ = C / D m + δ * ((∑ k ∈ Finset.Icc 1 m, b k) / D m) := by
          rw [add_div, mul_div_assoc]
  have htri :
      |(∑ k ∈ Finset.Icc 1 m, a k) / D m - 1| ≤
        |(∑ k ∈ Finset.Icc 1 m, a k) / D m - (∑ k ∈ Finset.Icc 1 m, b k) / D m| +
          |(∑ k ∈ Finset.Icc 1 m, b k) / D m - 1| := by
    simpa using abs_add_le
      ((∑ k ∈ Finset.Icc 1 m, a k) / D m - (∑ k ∈ Finset.Icc 1 m, b k) / D m)
      ((∑ k ∈ Finset.Icc 1 m, b k) / D m - 1)
  have hmul_lt : δ * ((∑ k ∈ Finset.Icc 1 m, b k) / D m) < 2 * δ := by nlinarith
  dsimp only [δ] at hCm hbm_δ hmul_lt hdiff_div
  linarith

/-- The ratio of $P(m) = \sum_{k=1}^m (p_k - 1)$ to $\frac{m^2}{2} \ln m$ tends to $1$ as
$m \to \infty$. -/
theorem tendsto_primePredSum_div_half_sq_mul_log :
    Filter.Tendsto
      (fun m : ℕ ↦ (primePredSum m : ℝ) / ((m : ℝ) ^ 2 / 2 * Real.log (m : ℝ)))
      Filter.atTop (nhds 1) := by
  have hmul_log_top : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv_zero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) * Real.log (k : ℝ))) atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hmul_log_top
  have hterm_ratio :
      Tendsto
        (fun k : ℕ ↦
          (((Nat.nthPrimeOne k - 1 : ℕ) : ℝ)) / ((k : ℝ) * Real.log (k : ℝ)))
        atTop (nhds 1) := by
    have hsub := tendsto_nthPrimeOne_div_mul_log.sub hinv_zero
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    have hp1 : 1 ≤ Nat.nthPrimeOne k := (Nat.two_le_nthPrimeOne k).trans' (by decide)
    rw [Nat.cast_sub hp1, Nat.cast_one, sub_div]
  have hsq_top : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
      two_pos
  have hD_top : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 / 2 * Real.log (m : ℝ)) atTop atTop :=
    hsq_top.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum := tendsto_sum_Icc_div_of_tendsto_div
    (a := fun k : ℕ ↦ ((Nat.nthPrimeOne k - 1 : ℕ) : ℝ))
    (b := fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ))
    (D := fun m : ℕ ↦ (m : ℝ) ^ 2 / 2 * Real.log (m : ℝ))
    (fun k hk ↦ mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (Nat.one_le_cast.mpr hk)))
    (fun k hk ↦ mul_pos (Nat.cast_pos.mpr (by omega))
      (Real.log_pos (by exact_mod_cast (show 1 < k by omega))))
    hterm_ratio hD_top tendsto_sum_Icc_mul_log_div_half_sq_mul_log
  refine hsum.congr fun m ↦ ?_
  rw [primePredSum_def, Nat.cast_sum]

/-- Asymptotic equivalence $P(m) \sim \frac{m^2}{2} \ln m$ as $m \to \infty$ for
`primePredSum`. -/
theorem isEquivalent_primePredSum_half_sq_mul_log :
    Asymptotics.IsEquivalent Filter.atTop
      (fun m : ℕ ↦ (primePredSum m : ℝ))
      (fun m : ℕ ↦ (m : ℝ) ^ 2 / 2 * Real.log (m : ℝ)) :=
  Asymptotics.isEquivalent_of_tendsto_one tendsto_primePredSum_div_half_sq_mul_log

/-! ### Principal Lambert $W$ branch identities and integer-argument asymptotics -/

/-- Exponential quotient identity for the principal branch of the Lambert $W$ function: for every
$x \ge -e^{-1}$ with $x \ne 0$, $e^{W(x)} = x / W(x)$. -/
theorem exp_lambertW_eq_div {x : ℝ} (hx : -Real.exp (-1) ≤ x) (hx0 : x ≠ 0) :
    Real.exp (Real.lambertW x) = x / Real.lambertW x :=
  Real.exp_lambertW hx (mt (Real.lambertW_eq_zero_iff hx).mp hx0)

/-- Scaled integer-argument asymptotic for the principal Lambert $W$ branch: for every positive
natural number $k \ge 1$, $W(k N) / \ln N \to 1$ as $N \to \infty$. -/
theorem tendsto_lambertW_nat_mul_div_log {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun N : ℕ ↦ Real.lambertW ((k : ℝ) * (N : ℝ)) / Real.log (N : ℝ))
      Filter.atTop (nhds 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkN_top : Tendsto (fun N : ℕ ↦ (k : ℝ) * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hk_pos
  have hW :
      Tendsto
        (fun N : ℕ ↦ Real.lambertW ((k : ℝ) * (N : ℝ)) / Real.log ((k : ℝ) * (N : ℝ)))
        atTop (nhds 1) :=
    Real.tendsto_lambertW_div_log_atTop.comp hkN_top
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ratio :
      Tendsto (fun N : ℕ ↦ Real.log (k : ℝ) / Real.log (N : ℝ) + 1) atTop (nhds 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ Real.log (k : ℝ) / Real.log (N : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.log (k : ℝ))).mul (tendsto_inv_atTop_zero.comp hlog_top)
    simpa using h0.add tendsto_const_nhds
  have hprod := hW.mul hlog_ratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hkN_gt1 : (1 : ℝ) < (k : ℝ) * (N : ℝ) := by nlinarith
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogkN_ne : Real.log ((k : ℝ) * (N : ℝ)) ≠ 0 := (Real.log_pos hkN_gt1).ne'
  have hlog_eq :
      Real.log (k : ℝ) / Real.log (N : ℝ) + 1 =
        Real.log ((k : ℝ) * (N : ℝ)) / Real.log (N : ℝ) := by
    rw [Real.log_mul hk_pos.ne' hN_pos.ne']
    field_simp [hlogN_ne]
  rw [hlog_eq]
  field_simp [hlogN_ne, hlogkN_ne]

/-! ### Block-index inversion and asymptotic relations -/

/-- For every natural number $N$, there exists a unique natural number $m$ such that
$P(m) \le N < P(m + 1)$. -/
theorem existsUnique_primePredSum_le_and_lt (N : ℕ) :
    ∃! m : ℕ, primePredSum m ≤ N ∧ N < primePredSum (m + 1) := by
  have hex : ∃ m : ℕ, primePredSum m ≤ N ∧ N < primePredSum (m + 1) := by
    induction N with
    | zero =>
      exact ⟨0, by simp, by simp [primePredSum_one]⟩
    | succ n ih =>
      obtain ⟨m, hle, hlt⟩ := ih
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq
      · exact ⟨m, Nat.le_succ_of_le hle, hlt'⟩
      · refine ⟨m + 1, heq.symm.le, ?_⟩
        have hlt_succ : primePredSum (m + 1) < primePredSum (m + 1 + 1) :=
          strictMono_primePredSum (Nat.lt_succ_self (m + 1))
        omega
  obtain ⟨m, hm⟩ := hex
  refine ⟨m, hm, fun m' hm' ↦ ?_⟩
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · have hstep : primePredSum (m' + 1) ≤ primePredSum m :=
      strictMono_primePredSum.monotone (Nat.succ_le_of_lt hlt)
    omega
  · rfl
  · have hstep : primePredSum (m + 1) ≤ primePredSum m' :=
      strictMono_primePredSum.monotone (Nat.succ_le_of_lt hgt)
    omega

/-- The unique block index $m = m(N)$ satisfying $P(m) \le N < P(m + 1)$. -/
noncomputable def primeBlockIndex (N : ℕ) : ℕ :=
  (existsUnique_primePredSum_le_and_lt N).choose

/-- Definitional unfolding of `primeBlockIndex`. -/
theorem primeBlockIndex_def (N : ℕ) :
    primeBlockIndex N = (existsUnique_primePredSum_le_and_lt N).choose := by rfl

/-- Defining interval property $P(m(N)) \le N < P(m(N) + 1)$ of `primeBlockIndex`. -/
theorem primeBlockIndex_spec (N : ℕ) :
    primePredSum (primeBlockIndex N) ≤ N ∧ N < primePredSum (primeBlockIndex N + 1) :=
  (existsUnique_primePredSum_le_and_lt N).choose_spec.1

/-- Uniqueness characterization of `primeBlockIndex`: $m(N) = m$ if and only if
$P(m) \le N < P(m + 1)$. -/
theorem primeBlockIndex_eq_iff {N m : ℕ} :
    primeBlockIndex N = m ↔ primePredSum m ≤ N ∧ N < primePredSum (m + 1) := by
  constructor
  · rintro rfl
    exact primeBlockIndex_spec N
  · intro hm
    exact (existsUnique_primePredSum_le_and_lt N).unique (primeBlockIndex_spec N) hm

@[simp, grind =]
theorem primeBlockIndex_zero : primeBlockIndex 0 = 0 := by
  rw [primeBlockIndex_eq_iff]
  simp [primePredSum_one]

/-- For every $N \ge 1$, the block index satisfies $1 \le m(N)$. -/
theorem one_le_primeBlockIndex {N : ℕ} (hN : 1 ≤ N) : 1 ≤ primeBlockIndex N := by
  by_contra! hlt
  have hz : primeBlockIndex N = 0 := Nat.lt_one_iff.mp hlt
  have hspec := (primeBlockIndex_spec N).2
  rw [hz, zero_add, primePredSum_one] at hspec
  omega

@[simp]
theorem primeBlockIndex_primePredSum (m : ℕ) : primeBlockIndex (primePredSum m) = m := by
  rw [primeBlockIndex_eq_iff]
  exact ⟨le_rfl, strictMono_primePredSum (Nat.lt_succ_self m)⟩

/-- `primeBlockIndex` is monotone on $\mathbb{N}$. -/
theorem monotone_primeBlockIndex : Monotone primeBlockIndex := by
  intro N₁ N₂ hN
  by_contra! hlt
  have hstep : primePredSum (primeBlockIndex N₂ + 1) ≤ primePredSum (primeBlockIndex N₁) :=
    strictMono_primePredSum.monotone (Nat.succ_le_of_lt hlt)
  have h1 := (primeBlockIndex_spec N₁).1
  have h2 := (primeBlockIndex_spec N₂).2
  omega

/-- The block index $m(N)$ tends to $\infty$ as $N \to \infty$. -/
theorem tendsto_primeBlockIndex_atTop :
    Filter.Tendsto primeBlockIndex Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨primePredSum M, fun N hN ↦ ?_⟩
  simpa using monotone_primeBlockIndex hN

private lemma tendsto_add_one_div_cast :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (nhds 1) := by
  have hinv : Tendsto (fun m : ℕ ↦ 1 + (m : ℝ)⁻¹) atTop (nhds 1) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm_ne]

private lemma tendsto_log_add_one_div_log :
    Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / Real.log (m : ℝ)) atTop (nhds 1) := by
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun m : ℕ ↦ 1 + Real.log 2 / Real.log (m : ℝ)) atTop (nhds 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ Real.log 2 / Real.log (m : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.log 2)).mul (tendsto_inv_atTop_zero.comp hlog_top)
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    exact (one_le_div hlog_pos).mpr (Real.log_le_log (by linarith) (by linarith))
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hm_pos : 0 < (m : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hle : Real.log ((m : ℝ) + 1) ≤ Real.log 2 + Real.log (m : ℝ) := by
      rw [← Real.log_mul two_ne_zero hm_pos.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    rw [div_le_iff₀ hlog_pos]
    calc Real.log ((m : ℝ) + 1)
        ≤ Real.log 2 + Real.log (m : ℝ) := hle
      _ = (1 + Real.log 2 / Real.log (m : ℝ)) * Real.log (m : ℝ) := by
          field_simp [hlog_pos.ne']; ring

private lemma tendsto_primePredSum_succ_div_sq_mul_log :
    Tendsto
      (fun m : ℕ ↦ (primePredSum (m + 1) : ℝ) / ((m : ℝ) ^ 2 * Real.log (m : ℝ)))
      atTop (nhds (1 / 2)) := by
  have h1 :
      Tendsto
        (fun m : ℕ ↦
          (primePredSum (m + 1) : ℝ) /
            (((m + 1 : ℕ) : ℝ) ^ 2 / 2 * Real.log ((m + 1 : ℕ) : ℝ)))
        atTop (nhds 1) :=
    tendsto_primePredSum_div_half_sq_mul_log.comp (tendsto_add_atTop_nat 1)
  have hsq : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) / (m : ℝ)) ^ 2) atTop (nhds 1) := by
    simpa using tendsto_add_one_div_cast.pow 2
  have hprod :
      Tendsto
        (fun m : ℕ ↦
          (1 / 2 : ℝ) *
            ((primePredSum (m + 1) : ℝ) /
              (((m + 1 : ℕ) : ℝ) ^ 2 / 2 * Real.log ((m + 1 : ℕ) : ℝ))) *
            (((m : ℝ) + 1) / (m : ℝ)) ^ 2 *
            (Real.log ((m : ℝ) + 1) / Real.log (m : ℝ)))
        atTop (nhds (1 / 2)) := by
    simpa using ((tendsto_const_nhds.mul h1).mul hsq).mul tendsto_log_add_one_div_log
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogm1_ne : Real.log ((m : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  push_cast
  field_simp [hm_ne, hm1_ne, hlogm_ne, hlogm1_ne]

/-- Forward asymptotic relation between $N$ and $m = m(N)$:
$N / (m(N)^2 \ln m(N)) \to 1 / 2$ as $N \to \infty$. -/
theorem tendsto_div_primeBlockIndex_sq_mul_log :
    Filter.Tendsto
      (fun N : ℕ ↦
        (N : ℝ) / ((primeBlockIndex N : ℝ) ^ 2 * Real.log (primeBlockIndex N : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
  have hlow_m :
      Tendsto
        (fun m : ℕ ↦ (primePredSum m : ℝ) / ((m : ℝ) ^ 2 * Real.log (m : ℝ)))
        atTop (nhds (1 / 2)) := by
    have hmul :
        Tendsto
          (fun m : ℕ ↦
            (1 / 2 : ℝ) * ((primePredSum m : ℝ) / ((m : ℝ) ^ 2 / 2 * Real.log (m : ℝ))))
          atTop (nhds (1 / 2)) := by
      simpa using tendsto_const_nhds.mul tendsto_primePredSum_div_half_sq_mul_log
    refine hmul.congr fun m ↦ ?_
    ring
  have hlow := hlow_m.comp tendsto_primeBlockIndex_atTop
  have hhigh := tendsto_primePredSum_succ_div_sq_mul_log.comp tendsto_primeBlockIndex_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [tendsto_primeBlockIndex_atTop.eventually_ge_atTop 2] with N hN
    have hm_real : (2 : ℝ) ≤ (primeBlockIndex N : ℝ) := Nat.cast_le.mpr hN
    have hden_nn : 0 ≤ (primeBlockIndex N : ℝ) ^ 2 * Real.log (primeBlockIndex N : ℝ) :=
      mul_nonneg (sq_nonneg _) (Real.log_pos (by linarith)).le
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (primeBlockIndex_spec N).1) hden_nn
  · filter_upwards [tendsto_primeBlockIndex_atTop.eventually_ge_atTop 2] with N hN
    have hm_real : (2 : ℝ) ≤ (primeBlockIndex N : ℝ) := Nat.cast_le.mpr hN
    have hden_nn : 0 ≤ (primeBlockIndex N : ℝ) ^ 2 * Real.log (primeBlockIndex N : ℝ) :=
      mul_nonneg (sq_nonneg _) (Real.log_pos (by linarith)).le
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (primeBlockIndex_spec N).2.le) hden_nn

private lemma sqrt_four_div_eq (x : ℝ) : Real.sqrt (4 / x) = 2 / Real.sqrt x := by
  rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma sq_eq_four_mul_div_lambertW {x y c : ℝ} (hx : 0 < x) (hy : 1 < y) (hc : 0 < c)
    (heq : x = c * (y ^ 2 / 2 * Real.log y)) :
    y ^ 2 = 4 * x / (c * Real.lambertW (4 * x / c)) := by
  have hy_pos : 0 < y := zero_lt_one.trans hy
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy
  let t : ℝ := Real.log y
  have ht_ge : -1 ≤ 2 * t := by dsimp only [t]; linarith
  have hexp_2t : Real.exp (2 * t) = y ^ 2 := by
    dsimp only [t]
    rw [mul_comm, Real.exp_mul, Real.exp_log hy_pos, Real.rpow_two]
  have harg_eq : 4 * x / c = (2 * t) * Real.exp (2 * t) := by
    rw [hexp_2t, heq]
    dsimp only [t]
    field_simp [hc.ne']
    ring
  have hW_eq : Real.lambertW (4 * x / c) = 2 * t := by
    rw [harg_eq, Real.lambertW_mul_exp_self ht_ge]
  have harg_pos : 0 < 4 * x / c := by positivity
  have harg_dom : -Real.exp (-1) ≤ 4 * x / c :=
    (neg_nonpos.mpr (Real.exp_pos (-1)).le).trans harg_pos.le
  calc y ^ 2
      = Real.exp (2 * t) := hexp_2t.symm
    _ = Real.exp (Real.lambertW (4 * x / c)) := by rw [hW_eq]
    _ = (4 * x / c) / Real.lambertW (4 * x / c) := exp_lambertW_eq_div harg_dom harg_pos.ne'
    _ = 4 * x / (c * Real.lambertW (4 * x / c)) := div_div _ _ _

private lemma div_sqrt_div_log_bounds_of_sq_eq {x y c : ℝ} (hx : 2 ≤ x) (hy : 0 ≤ y)
    (hc_lo : 4 / 5 < c) (hc_hi : c < 4 / 3)
    (hsq : y ^ 2 = 4 * x / (c * Real.lambertW (4 * x / c))) :
    (2 / Real.sqrt c) * Real.sqrt ((Real.lambertW (5 * x) / Real.log x)⁻¹) ≤
        y / Real.sqrt (x / Real.log x) ∧
      y / Real.sqrt (x / Real.log x) ≤
        (2 / Real.sqrt c) * Real.sqrt ((Real.lambertW (3 * x) / Real.log x)⁻¹) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hc_pos : 0 < c := by linarith
  have hden_pos : 0 < x / Real.log x := div_pos hx_pos hlogx_pos
  have hquot_nn : 0 ≤ y / Real.sqrt (x / Real.log x) := div_nonneg hy (Real.sqrt_nonneg _)
  have hneg_le : -Real.exp (-1) ≤ 0 := neg_nonpos.mpr (Real.exp_pos (-1)).le
  have harg_pos : 0 < 4 * x / c := by positivity
  have h3x_pos : 0 < 3 * x := by positivity
  have h5x_pos : 0 < 5 * x := by positivity
  have hW_pos : 0 < Real.lambertW (4 * x / c) := Real.lambertW_pos harg_pos
  have hW3_pos : 0 < Real.lambertW (3 * x) := Real.lambertW_pos h3x_pos
  have hW5_pos : 0 < Real.lambertW (5 * x) := Real.lambertW_pos h5x_pos
  have hW_le : Real.lambertW (4 * x / c) ≤ Real.lambertW (5 * x) :=
    Real.lambertW_monoOn (hneg_le.trans harg_pos.le) (hneg_le.trans h5x_pos.le)
      ((div_le_iff₀ hc_pos).mpr (by nlinarith))
  have hW3_le : Real.lambertW (3 * x) ≤ Real.lambertW (4 * x / c) :=
    Real.lambertW_monoOn (hneg_le.trans h3x_pos.le) (hneg_le.trans harg_pos.le)
      ((le_div_iff₀ hc_pos).mpr (by nlinarith))
  constructor
  · have hsq_ge : 4 * x / (c * Real.lambertW (5 * x)) ≤ y ^ 2 := by
      rw [hsq]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos hW_pos)
        (mul_le_mul_of_nonneg_left hW_le hc_pos.le)
    have hquot_sq :
        (4 / c) * (Real.lambertW (5 * x) / Real.log x)⁻¹ ≤
          (y / Real.sqrt (x / Real.log x)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hden_pos.le]
      have hlhs :
          (4 / c) * (Real.lambertW (5 * x) / Real.log x)⁻¹ =
            (4 * x / (c * Real.lambertW (5 * x))) / (x / Real.log x) := by
        field_simp [hc_pos.ne', hW5_pos.ne', hx_pos.ne', hlogx_pos.ne']
      rw [hlhs]
      exact div_le_div_of_nonneg_right hsq_ge hden_pos.le
    have hsqrt_le := Real.sqrt_le_sqrt hquot_sq
    rw [Real.sqrt_sq hquot_nn, Real.sqrt_mul (by positivity), sqrt_four_div_eq] at hsqrt_le
    exact hsqrt_le
  · have hsq_le : y ^ 2 ≤ 4 * x / (c * Real.lambertW (3 * x)) := by
      rw [hsq]
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos hW3_pos)
        (mul_le_mul_of_nonneg_left hW3_le hc_pos.le)
    have hquot_sq :
        (y / Real.sqrt (x / Real.log x)) ^ 2 ≤
          (4 / c) * (Real.lambertW (3 * x) / Real.log x)⁻¹ := by
      rw [div_pow, Real.sq_sqrt hden_pos.le]
      have hrhs :
          (4 / c) * (Real.lambertW (3 * x) / Real.log x)⁻¹ =
            (4 * x / (c * Real.lambertW (3 * x))) / (x / Real.log x) := by
        field_simp [hc_pos.ne', hW3_pos.ne', hx_pos.ne', hlogx_pos.ne']
      rw [hrhs]
      exact div_le_div_of_nonneg_right hsq_le hden_pos.le
    have hsqrt_le := Real.sqrt_le_sqrt hquot_sq
    rw [Real.sqrt_sq hquot_nn, Real.sqrt_mul (by positivity), sqrt_four_div_eq] at hsqrt_le
    exact hsqrt_le

/-- Inverted asymptotic formula for the block index $m(N)$:
$m(N) / \sqrt{N / \ln N} \to 2$ as $N \to \infty$. -/
theorem tendsto_primeBlockIndex_div_sqrt_div_log :
    Filter.Tendsto
      (fun N : ℕ ↦ (primeBlockIndex N : ℝ) / Real.sqrt ((N : ℝ) / Real.log (N : ℝ)))
      Filter.atTop (nhds 2) := by
  let c : ℕ → ℝ :=
    fun N ↦ (N : ℝ) / ((primeBlockIndex N : ℝ) ^ 2 / 2 * Real.log (primeBlockIndex N : ℝ))
  have hc : Tendsto c atTop (nhds 1) := by
    have h2 :
        Tendsto
          (fun N : ℕ ↦
            2 * ((N : ℝ) / ((primeBlockIndex N : ℝ) ^ 2 * Real.log (primeBlockIndex N : ℝ))))
          atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_div_primeBlockIndex_sq_mul_log
    refine h2.congr fun N ↦ ?_
    dsimp only [c]
    ring
  have hsqrt_c : Tendsto (fun N : ℕ ↦ 2 / Real.sqrt (c N)) atTop (nhds 2) := by
    have hs : Tendsto (fun N : ℕ ↦ Real.sqrt (c N)) atTop (nhds 1) := by
      simpa [Function.comp_def, Real.sqrt_one] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hc
    have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hs one_ne_zero
    rwa [div_one] at hdiv
  have hW5 :
      Tendsto
        (fun N : ℕ ↦ Real.sqrt ((Real.lambertW ((5 : ℝ) * (N : ℝ)) / Real.log (N : ℝ))⁻¹))
        atTop (nhds 1) := by
    have hinv := (tendsto_lambertW_nat_mul_div_log (k := 5) (by decide)).inv₀ one_ne_zero
    rw [inv_one] at hinv
    simpa [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hinv
  have hW3 :
      Tendsto
        (fun N : ℕ ↦ Real.sqrt ((Real.lambertW ((3 : ℝ) * (N : ℝ)) / Real.log (N : ℝ))⁻¹))
        atTop (nhds 1) := by
    have hinv := (tendsto_lambertW_nat_mul_div_log (k := 3) (by decide)).inv₀ one_ne_zero
    rw [inv_one] at hinv
    simpa [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hinv
  have hlow_lim :
      Tendsto
        (fun N : ℕ ↦
          (2 / Real.sqrt (c N)) *
            Real.sqrt ((Real.lambertW ((5 : ℝ) * (N : ℝ)) / Real.log (N : ℝ))⁻¹))
        atTop (nhds 2) := by
    simpa using hsqrt_c.mul hW5
  have hhigh_lim :
      Tendsto
        (fun N : ℕ ↦
          (2 / Real.sqrt (c N)) *
            Real.sqrt ((Real.lambertW ((3 : ℝ) * (N : ℝ)) / Real.log (N : ℝ))⁻¹))
        atTop (nhds 2) := by
    simpa using hsqrt_c.mul hW3
  have hc_lo : ∀ᶠ N : ℕ in atTop, 4 / 5 < c N :=
    hc.eventually (Ioi_mem_nhds (by norm_num : (4 / 5 : ℝ) < 1))
  have hc_hi : ∀ᶠ N : ℕ in atTop, c N < 4 / 3 :=
    hc.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 4 / 3))
  have hsq_eq :
      ∀ᶠ N : ℕ in atTop,
        (primeBlockIndex N : ℝ) ^ 2 =
          4 * (N : ℝ) / (c N * Real.lambertW (4 * (N : ℝ) / c N)) := by
    filter_upwards [eventually_ge_atTop 2,
      tendsto_primeBlockIndex_atTop.eventually_ge_atTop 2, hc_lo] with N hN hm hcN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_real : (2 : ℝ) ≤ (primeBlockIndex N : ℝ) := Nat.cast_le.mpr hm
    have hm_pos : (0 : ℝ) < (primeBlockIndex N : ℝ) := by linarith
    have hlogm_pos : 0 < Real.log (primeBlockIndex N : ℝ) := Real.log_pos (by linarith)
    have hc_pos : 0 < c N := by linarith
    have hden_ne : (primeBlockIndex N : ℝ) ^ 2 / 2 * Real.log (primeBlockIndex N : ℝ) ≠ 0 :=
      (mul_pos (div_pos (sq_pos_of_pos hm_pos) two_pos) hlogm_pos).ne'
    exact sq_eq_four_mul_div_lambertW hN_pos (by linarith) hc_pos
      (div_mul_cancel₀ _ hden_ne).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hc_lo, hc_hi, hsq_eq] with N hN hcN_lo hcN_hi hsq
    exact (div_sqrt_div_log_bounds_of_sq_eq (Nat.cast_le.mpr hN) (Nat.cast_nonneg _)
      hcN_lo hcN_hi hsq).1
  · filter_upwards [eventually_ge_atTop 2, hc_lo, hc_hi, hsq_eq] with N hN hcN_lo hcN_hi hsq
    exact (div_sqrt_div_log_bounds_of_sq_eq (Nat.cast_le.mpr hN) (Nat.cast_nonneg _)
      hcN_lo hcN_hi hsq).2

private lemma tendsto_nthPrimeOne_succ_div_mul_log :
    Tendsto
      (fun m : ℕ ↦ (Nat.nthPrimeOne (m + 1) : ℝ) / ((m : ℝ) * Real.log (m : ℝ)))
      atTop (nhds 1) := by
  have h1 :
      Tendsto
        (fun m : ℕ ↦
          (Nat.nthPrimeOne (m + 1) : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)))
        atTop (nhds 1) :=
    tendsto_nthPrimeOne_div_mul_log.comp (tendsto_add_atTop_nat 1)
  have hprod :
      Tendsto
        (fun m : ℕ ↦
          ((Nat.nthPrimeOne (m + 1) : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) *
            (((m : ℝ) + 1) / (m : ℝ)) *
            (Real.log ((m : ℝ) + 1) / Real.log (m : ℝ)))
        atTop (nhds 1) := by
    simpa using (h1.mul tendsto_add_one_div_cast).mul tendsto_log_add_one_div_log
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogm1_ne : Real.log ((m : ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  push_cast
  field_simp [hm_ne, hm1_ne, hlogm_ne, hlogm1_ne]

/-- Companion asymptotic ratio for the next prime block:
$\sqrt{N \ln N} / p_{m(N) + 1} \to 1$ as $N \to \infty$. -/
theorem tendsto_sqrt_mul_log_div_nthPrimeOne_primeBlockIndex_succ :
    Filter.Tendsto
      (fun N : ℕ ↦
        Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) / (Nat.nthPrimeOne (primeBlockIndex N + 1) : ℝ))
      Filter.atTop (nhds 1) := by
  have hp :
      Tendsto
        (fun N : ℕ ↦
          (Nat.nthPrimeOne (primeBlockIndex N + 1) : ℝ) /
            ((primeBlockIndex N : ℝ) * Real.log (primeBlockIndex N : ℝ)))
        atTop (nhds 1) :=
    tendsto_nthPrimeOne_succ_div_mul_log.comp tendsto_primeBlockIndex_atTop
  have hcomb :
      Tendsto
        (fun N : ℕ ↦
          ((N : ℝ) / ((primeBlockIndex N : ℝ) ^ 2 * Real.log (primeBlockIndex N : ℝ))) *
            ((primeBlockIndex N : ℝ) / Real.sqrt ((N : ℝ) / Real.log (N : ℝ))) /
            ((Nat.nthPrimeOne (primeBlockIndex N + 1) : ℝ) /
              ((primeBlockIndex N : ℝ) * Real.log (primeBlockIndex N : ℝ))))
        atTop (nhds 1) := by
    have hnum :
        Tendsto
          (fun N : ℕ ↦
            ((N : ℝ) / ((primeBlockIndex N : ℝ) ^ 2 * Real.log (primeBlockIndex N : ℝ))) *
              ((primeBlockIndex N : ℝ) / Real.sqrt ((N : ℝ) / Real.log (N : ℝ))))
          atTop (nhds 1) := by
      simpa using
        tendsto_div_primeBlockIndex_sq_mul_log.mul tendsto_primeBlockIndex_div_sqrt_div_log
    have hdiv := hnum.div hp one_ne_zero
    rwa [div_one] at hdiv
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    tendsto_primeBlockIndex_atTop.eventually_ge_atTop 2] with N hN hm
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hm_real : (2 : ℝ) ≤ (primeBlockIndex N : ℝ) := Nat.cast_le.mpr hm
  have hm_ne : (primeBlockIndex N : ℝ) ≠ 0 := by linarith
  have hlogm_ne : Real.log (primeBlockIndex N : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hp_ne : (Nat.nthPrimeOne (primeBlockIndex N + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.nthPrimeOne_pos _).ne'
  have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hsL_ne : Real.sqrt (Real.log (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogN_pos).ne'
  rw [Real.sqrt_mul hN_pos.le, Real.sqrt_div hN_pos.le]
  nth_rw 1 [← Real.mul_self_sqrt hN_pos.le]
  field_simp [hm_ne, hlogm_ne, hp_ne, hsN_ne, hsL_ne]

end Papers.arxiv_2107_13086
