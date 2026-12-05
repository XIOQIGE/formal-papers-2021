module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Shang and Min Wu,
"On the exponent of convergence of Engel series", arXiv:2104.13006 (v1),
https://arxiv.org/abs/2104.13006. Original paper copyright (c) 2021 Lei Shang and Min Wu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2104_13006.Exponent

import Papers.arxiv_2104_13006.WindowDimension

/-!
# Regularization Lower Bound and Exact $\phi$-Growth Comparison for Engel Series

This module formalizes under standard Lean axioms the regularization lower-bound argument for
super-logarithmic Engel digit level sets and the companion exact-limit Hausdorff dimension formula
and strict-inequality separation in Section 4 of Lei Shang and Min Wu, *On the exponent of
convergence of Engel series* (`arXiv:2104.13006v1`):

1. **Regularization lower bound for $\Lambda_\phi$**: For any positive non-decreasing function
   $\phi : \mathbb{N} \to \mathbb{R}$ satisfying $\phi(n) / \log n \to \infty$, regularizing $\phi$
   via $T_j = \sup_{n \ge j} \exp(\phi(n)(A + \varepsilon)^{j - n})$ yields a non-decreasing window
   sequence whose digit window set lies in $\Lambda_\phi$ and has Hausdorff dimension at least
   $(A + \varepsilon)^{-1}$, proving $(\mathrm{engelPhiExpBase}(\phi))^{-1} \le \dim_{\mathrm{H}}
   \Lambda_\phi$.
2. **Exact $\phi$-growth set and Hausdorff dimension**: Definition of the exact-limit set
   $\{x \in (0, 1) : \lim_{n \to \infty} (\log d_n(x)) / \phi(n) = 1\}$ and ratio parameter
   $\xi = \limsup_{n \to \infty} \phi(n + 1) / \sum_{k = 1}^n \phi(k)$, together with the formula
   $\dim_{\mathrm{H}}(\mathrm{engelExactPhiSet}(\phi)) = (1 + \xi)^{-1}$.
3. **Strict inequality between $A$ and $1 + \xi$**: Explicit witness
   $\phi(n) = 2^{2^{\lfloor \log_2 n \rfloor}}$ satisfying $\mathrm{engelPhiExpBase}(\phi) <
   1 + \mathrm{engelPhiXi}(\phi)$.

## Main declarations (in `Papers.arxiv_2104_13006`)

- `inv_engelPhiExpBase_le_dimH_engelPhiLevelSet`: Regularization lower bound
  $(\mathrm{engelPhiExpBase}(\phi))^{-1} \le \dim_{\mathrm{H}}(\mathrm{engelPhiLevelSet}(\phi))$.
- `engelExactPhiSet`, `engelExactPhiSet_def`, `mem_engelExactPhiSet_iff`,
  `engelExactPhiSet_subset_Ioo`, `engelExactPhiSet_subset_engelPhiLevelSet`.
- `engelPhiXi`, `engelPhiXi_def`.
- `dimH_engelExactPhiSet`: Exact-limit Hausdorff dimension formula
  $\dim_{\mathrm{H}}(\mathrm{engelExactPhiSet}(\phi)) = (1 + \mathrm{engelPhiXi}(\phi))^{-1}$.
- `exists_engelPhiExpBase_lt_one_add_engelPhiXi`: Witness with
  $\mathrm{engelPhiExpBase}(\phi) < 1 + \mathrm{engelPhiXi}(\phi)$.

## Source correspondence

- `main.tex` (`arXiv:2104.13006v1`), Section 4, Lower-bound proof
  of Theorem 4.4 (lines 886–973, including Eqs. (14) and (15)):
  `inv_engelPhiExpBase_le_dimH_engelPhiLevelSet`.
- `main.tex` (`arXiv:2104.13006v1`), Section 4, Remark 4.5
  (`[SW2, Theorem 3.1]` and strict-inequality remark, lines 840–850):
  `engelExactPhiSet`, `engelPhiXi`, `dimH_engelExactPhiSet`,
  `exists_engelPhiExpBase_lt_one_add_engelPhiXi`.
-/

@[expose] public section

open Real
open scoped NNReal ENNReal MeasureTheory Topology

namespace Papers.arxiv_2104_13006

/-! ### 1. Super-logarithmic growth and exponential window helpers -/

private lemma factorial_le_pow_self : ∀ m : ℕ, m.factorial ≤ m ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Nat.factorial_succ, Nat.pow_succ']
    exact (Nat.mul_le_mul_left _ (factorial_le_pow_self m)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) m))

private lemma tendsto_atTop_of_div_log_atTop {u : ℕ → ℝ} (hu_pos : ∀ n ≥ 1, 0 < u n)
    (hu_super : Filter.Tendsto (fun n : ℕ ↦ u n / Real.log (n : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto u Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono' Filter.atTop (by
    filter_upwards [Filter.eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n hn1 hln using div_le_self (hu_pos n hn1).le hln) hu_super

private lemma tendsto_log_two_mul_succ_div_zero {ϕ : ℕ → ℝ} (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    (hϕ_super : Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (2 * ((n + 1 : ℕ) : ℝ)) / ϕ n) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ)) / ϕ n) Filter.atTop (nhds 0) := by
  have h3 : Filter.Tendsto (fun n : ℕ ↦ 3 * (Real.log (n : ℝ) / ϕ n)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp hϕ_super).congr fun _ ↦ inv_div _ _).const_mul 3
  have hhi : Filter.Tendsto (fun n : ℕ ↦ Real.log (2 * ((n + 1 : ℕ) : ℝ)) / ϕ n)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
      exact div_nonneg (Real.log_nonneg (by linarith)) (hϕ_pos n hn).le
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hcub : 2 * (n + 1) ≤ n ^ 3 := by
        have : 4 * n ≤ n ^ 3 := by
          rw [pow_three, Nat.mul_comm 4 n]; exact Nat.mul_le_mul_left n (Nat.mul_le_mul hn hn)
        omega
      have hlog_le : Real.log (2 * ((n + 1 : ℕ) : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity)
          (by exact_mod_cast hcub : 2 * ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3)
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog_le (hϕ_pos n (by omega)).le
  refine ⟨hhi, squeeze_zero' ?_ ?_ hhi⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg (by linarith)) (hϕ_pos n hn).le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hle : 2 * (n : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by gcongr; exact_mod_cast Nat.le_succ n
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hle) (hϕ_pos n hn).le

private lemma tendsto_mul_log_div_sum_zero {u : ℕ → ℝ} (hu_pos : ∀ k ≥ 1, 0 < u k)
    (hu_super : Filter.Tendsto (fun n : ℕ ↦ u n / Real.log (n : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log (n : ℝ)) / ∑ k ∈ Finset.Icc 1 n, u k)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hu_super.eventually_ge_atTop (8 / ε))
  filter_upwards [Filter.eventually_ge_atTop (max (2 * max 2 K₀) 6)] with n hn
  have hS_pos : 0 < ∑ k ∈ Finset.Icc 1 n, u k :=
    Finset.sum_pos (fun k hk ↦ hu_pos k (Finset.mem_Icc.mp hk).1)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) hS_pos.le),
    div_lt_iff₀ hS_pos]
  set m := n / 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsq_nat : n ≤ m ^ 2 := by
    have : 3 * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right m (by omega : 3 ≤ m)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log hn_pos (by exact_mod_cast hsq_nat : (n : ℝ) ≤ m ^ 2)
  have hterm_ge : ∀ k ∈ Finset.Icc m n, (4 / ε) * Real.log (n : ℝ) ≤ u k := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hmk, _⟩
    have hlog_k_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    exact ((mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 4 / ε)).trans_eq
      (by ring : (4 / ε) * (2 * Real.log (m : ℝ)) = (8 / ε) * Real.log (m : ℝ))).trans
      ((mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos (by exact_mod_cast hmk))
        (by positivity)).trans ((le_div_iff₀ hlog_k_pos).mp (hK₀ k (by omega))))
  have hsum_ge : ((Finset.Icc m n).card : ℝ) * ((4 / ε) * Real.log (n : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 n, u k :=
    (by simp : ((Finset.Icc m n).card : ℝ) * ((4 / ε) * Real.log (n : ℝ)) =
        ∑ _k ∈ Finset.Icc m n, (4 / ε) * Real.log (n : ℝ)).le.trans
      ((Finset.sum_le_sum hterm_ge).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
          fun k hk _ ↦ (hu_pos k (Finset.mem_Icc.mp hk).1).le))
  have hcard : (n : ℝ) ≤ 2 * ((Finset.Icc m n).card : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : n ≤ 2 * (Finset.Icc m n).card)
  have hmul := mul_le_mul_of_nonneg_right hsum_ge hε.le
  have hsimp : ((Finset.Icc m n).card : ℝ) * ((4 / ε) * Real.log (n : ℝ)) * ε =
      4 * ((Finset.Icc m n).card : ℝ) * Real.log (n : ℝ) := by field_simp
  have hpos_card : (0 : ℝ) < ((Finset.Icc m n).card : ℝ) * Real.log (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Finset.nonempty_Icc.mpr (Nat.div_le_self n 2)).card_pos) hlog_n_pos
  nlinarith

private lemma tendsto_log_factorial_add_const_div_sum_zero {u : ℕ → ℝ} (hu_pos : ∀ k ≥ 1, 0 < u k)
    (hu_super : Filter.Tendsto (fun n : ℕ ↦ u n / Real.log (n : ℝ)) Filter.atTop Filter.atTop)
    (C : ℝ) : Filter.Tendsto
      (fun n : ℕ ↦ (Real.log ((n + 1).factorial : ℝ) + C) / ∑ k ∈ Finset.Icc 1 n, u k)
      Filter.atTop (nhds 0) := by
  have hbase := tendsto_mul_log_div_sum_zero hu_pos hu_super
  have hS_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, u k := fun {n} hn ↦
    Finset.sum_pos (fun k hk ↦ hu_pos k (Finset.mem_Icc.mp hk).1)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hfac : Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((n + 1).factorial : ℝ) / ∑ k ∈ Finset.Icc 1 n, u k)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hbase.const_mul 4 : Filter.Tendsto
      (fun n : ℕ ↦ 4 * (((n : ℝ) * Real.log (n : ℝ)) / ∑ k ∈ Finset.Icc 1 n, u k))
      Filter.atTop (nhds 0))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (n + 1)))
        (hS_pos hn).le
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hsq_nat : n + 1 ≤ n ^ 2 := by
        have : 2 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
        omega
      have h2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
      have hlog_succ : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity)
          (by exact_mod_cast hsq_nat : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2)
      have h1 : Real.log ((n + 1).factorial : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast Nat.factorial_pos (n + 1))
          (by exact_mod_cast factorial_le_pow_self (n + 1) :
            ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1))
      have hln_nn := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))
      have hls_nn := Real.log_nonneg
        (by exact_mod_cast Nat.le_add_left 1 n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) (hS_pos (by omega)).le
  have hone : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ∑ k ∈ Finset.Icc 1 n, u k)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hbase.div_const (Real.log 2) : Filter.Tendsto
      (fun n : ℕ ↦ (((n : ℝ) * Real.log (n : ℝ)) / ∑ k ∈ Finset.Icc 1 n, u k) / Real.log 2)
      Filter.atTop (nhds 0))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact div_nonneg zero_le_one (hS_pos hn).le
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hln : Real.log 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h2 := Real.log_le_log zero_lt_two (by exact_mod_cast hn : (2 : ℝ) ≤ (n : ℝ))
        have h2p := Real.log_pos one_lt_two; nlinarith
      rw [div_div, mul_comm _ (Real.log 2), ← div_div]
      exact div_le_div_of_nonneg_right ((one_le_div (Real.log_pos one_lt_two)).mpr hln)
        (hS_pos (by omega)).le
  exact (by simpa using hfac.add (hone.const_mul C) : Filter.Tendsto
    (fun n : ℕ ↦ Real.log ((n + 1).factorial : ℝ) / ∑ k ∈ Finset.Icc 1 n, u k +
      C * ((1 : ℝ) / ∑ k ∈ Finset.Icc 1 n, u k)) Filter.atTop (nhds 0)).congr fun _ ↦ by
    rw [add_div, mul_one_div]

private lemma tendsto_inv_succ_zero :
    Filter.Tendsto (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
  (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).congr
    fun _ ↦ (one_div _).symm

private lemma limsup_ofReal_le_of_eventually_le_add {a e b : ℕ → ℝ}
    (he_zero : Filter.Tendsto e Filter.atTop (nhds 0))
    (hle : ∀ᶠ n : ℕ in Filter.atTop, a n ≤ e n + b n) :
    Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (a n)) Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (b n)) Filter.atTop := by
  set L := Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (b n)) Filter.atTop
  rcases eq_top_or_lt_top L with htop | hlt_top
  · exact htop ▸ le_top
  · set B : ℝ := L.toReal
    have hB_nonneg : 0 ≤ B := ENNReal.toReal_nonneg
    have hB_eq : ENNReal.ofReal B = L := ENNReal.ofReal_toReal hlt_top.ne
    have htend : Filter.Tendsto
        (fun m : ℕ ↦ ENNReal.ofReal (B + 1 / ((m + 1 : ℕ) : ℝ))) Filter.atTop (nhds L) := by
      rw [← hB_eq]
      exact (ENNReal.continuous_ofReal.tendsto B).comp
        (by simpa using tendsto_const_nhds.add tendsto_inv_succ_zero)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun m ↦ ?_)
    set ε : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hL_lt : L < ENNReal.ofReal (B + ε / 2) :=
      hB_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hle, Filter.eventually_lt_of_limsup_lt hL_lt (by isBoundedDefault),
      he_zero.eventually (gt_mem_nhds (half_pos hε))] with n han hbn hen
    have hbn_real : b n < B + ε / 2 := by
      by_contra! hge; exact hbn.not_ge (ENNReal.ofReal_le_ofReal hge)
    exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma log_engelDigit_bounds_of_mem_window_two_mul_exp {u : ℕ → ℝ} {x : ℝ}
    (hx : x ∈ engelWindowSet (fun n ↦ 2 * Real.exp (u n))) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (2 * (n : ℝ)) + u n < Real.log (engelDigit n x : ℝ) ∧
      Real.log (engelDigit n x : ℝ) ≤ Real.log (2 * ((n + 1 : ℕ) : ℝ)) + u n := by
  rcases (mem_engelWindowSet_iff.mp hx).2 n hn with ⟨hlo, hhi⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlo_pos : 0 < (n : ℝ) * (2 * Real.exp (u n)) := by positivity
  refine ⟨?_, ?_⟩
  · have hlt := Real.log_lt_log hlo_pos hlo
    rwa [show (n : ℝ) * (2 * Real.exp (u n)) = (2 * (n : ℝ)) * Real.exp (u n) by ring,
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hlt
  · have hle := Real.log_le_log (hlo_pos.trans hlo) hhi
    rwa [show ((n + 1 : ℕ) : ℝ) * (2 * Real.exp (u n)) =
        (2 * ((n + 1 : ℕ) : ℝ)) * Real.exp (u n) by ring,
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at hle

private lemma inv_one_add_limsup_le_dimH_window_two_mul_exp {u r : ℕ → ℝ} {C : ℝ}
    (hu_pos : ∀ k ≥ 1, 0 < u k) (hu_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → u m ≤ u n)
    (hu_super : Filter.Tendsto (fun n : ℕ ↦ u n / Real.log (n : ℝ)) Filter.atTop Filter.atTop)
    (hstep : ∀ n ≥ 1, u (n + 1) ≤ C + r n * ∑ k ∈ Finset.Icc 1 n, u k) :
    (1 + Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (r n)) Filter.atTop)⁻¹ ≤
      dimH (engelWindowSet (fun n ↦ 2 * Real.exp (u n))) := by
  let t : ℕ → ℝ := fun n ↦ 2 * Real.exp (u n)
  have ht_two : 2 ≤ t 1 := by dsimp [t]; linarith [Real.one_le_exp (hu_pos 1 le_rfl).le]
  have ht_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → t m ≤ t n := fun _ _ hm hmn ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu_mono hm hmn)) zero_le_two
  have ht_tend : Filter.Tendsto t Filter.atTop Filter.atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_atTop_of_div_log_atTop hu_pos hu_super)).const_mul_atTop
      zero_lt_two
  have heta_le :
      engelWindowEta t ≤ Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (r n)) Filter.atTop := by
    rw [engelWindowEta_eq_limsup_sum_log (fun _ _ ↦ by dsimp [t]; positivity)]
    refine limsup_ofReal_le_of_eventually_le_add
      (tendsto_log_factorial_add_const_div_sum_zero hu_pos hu_super (Real.log 2 + C)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    set S := ∑ k ∈ Finset.Icc 1 n, u k
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun k hk ↦ hu_pos k (Finset.mem_Icc.mp hk).1)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    have hD_ge : S ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (t k) := Finset.sum_le_sum fun _ _ ↦ by
      dsimp [t]; rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
      linarith [Real.log_pos one_lt_two]
    have hnum_nn : 0 ≤ Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1)) := by
      dsimp [t]; rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
      exact add_nonneg (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (n + 1)))
        (add_nonneg (Real.log_nonneg one_le_two) (hu_pos (n + 1) (by omega)).le)
    have hnum_le : Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1)) ≤
        (Real.log ((n + 1).factorial : ℝ) + (Real.log 2 + C)) + r n * S := by
      dsimp [t]; rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
      linarith [hstep n hn]
    exact (div_le_div_of_nonneg_left hnum_nn hS_pos hD_ge).trans
      ((div_le_div_of_nonneg_right hnum_le hS_pos.le).trans_eq
        (by rw [add_div, mul_div_cancel_right₀ _ hS_pos.ne']))
  rw [dimH_engelWindowSet ht_two ht_mono ht_tend]
  exact ENNReal.inv_le_inv.mpr (by gcongr)

private lemma dimH_le_of_forall_ofReal_lt {S : Set ℝ} (hS : S ⊆ Set.Ioo (0 : ℝ) 1) {ξ : ℝ≥0∞}
    (hstep : ∀ {s ξ' : ℝ}, 0 < s → s < 1 → (1 - s) / s < ξ' → ENNReal.ofReal ξ' < ξ →
      dimH S ≤ ENNReal.ofReal s) : dimH S ≤ (1 + ξ)⁻¹ := by
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  rcases le_or_gt 1 z with hz1 | hz1
  · have hseg := Real.dimH_segment (x := (0 : ℝ)) (y := 1) zero_ne_one
    rw [segment_eq_Icc zero_le_one] at hseg
    exact (dimH_mono fun _ hx ↦ Set.Ioo_subset_Icc_self (hS hx)).trans (hseg.le.trans hz1)
  · have hz_ne : z ≠ ⊤ := (hz1.trans ENNReal.one_lt_top).ne
    set s : ℝ := z.toReal
    have hs0 : 0 < s := ENNReal.toReal_pos (lt_of_le_of_lt zero_le hz).ne' hz_ne
    have hs1 : s < 1 := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hz1
    rw [← ENNReal.ofReal_toReal hz_ne]
    rcases eq_top_or_lt_top ξ with htop | hlt_top
    · exact hstep hs0 hs1 (lt_add_one ((1 - s) / s)) (htop ▸ ENNReal.ofReal_lt_top)
    · set e : ℝ := ξ.toReal
      have he_ofReal : ENNReal.ofReal e = ξ := ENNReal.ofReal_toReal hlt_top.ne
      have hinv_eq : (1 + ξ)⁻¹ = ENNReal.ofReal ((1 + e)⁻¹) := by
        rw [← he_ofReal, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
          ENNReal.ofReal_inv_of_pos (by linarith [ENNReal.toReal_nonneg (a := ξ)])]
      have hus : (1 + e)⁻¹ < s :=
        (ENNReal.ofReal_lt_ofReal_iff hs0).mp (hinv_eq ▸ ENNReal.ofReal_toReal hz_ne ▸ hz)
      have h1 := mul_lt_mul_of_pos_right hus
        (by linarith [ENNReal.toReal_nonneg (a := ξ)] : (0 : ℝ) < 1 + e)
      rw [inv_mul_cancel₀ (by linarith [ENNReal.toReal_nonneg (a := ξ)])] at h1
      have hlt_e : (1 - s) / s < e := (div_lt_iff₀ hs0).mpr (by linarith)
      set ξ' : ℝ := ((1 - s) / s + e) / 2
      exact hstep (ξ' := ξ') hs0 hs1 (by dsimp [ξ']; linarith)
        (he_ofReal ▸ (ENNReal.ofReal_lt_ofReal_iff
          ((div_pos (by linarith) hs0).trans hlt_e)).mpr (by dsimp [ξ']; linarith))

/-! ### 2. Regularization lower bound for $\Lambda_\phi$ -/

section Regularization

private noncomputable def regTerm (ϕ : ℕ → ℝ) (b : ℝ) (j n : ℕ) : ℝ := ϕ n / b ^ (n - j)

private lemma exists_regTerm_max {ϕ : ℕ → ℝ} {b b' : ℝ} (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    (hb'_pos : 0 < b') (hbb' : b' < b) (hϕ_lt : ∀ᶠ n : ℕ in Filter.atTop, ϕ n < b' ^ n)
    {j : ℕ} (hj : 1 ≤ j) : ∃ k ≥ j, ∀ m ≥ j, regTerm ϕ b j m ≤ regTerm ϕ b j k := by
  have hb_pos : 0 < b := hb'_pos.trans hbb'
  have htend : Filter.Tendsto (fun n : ℕ ↦ regTerm ϕ b j n) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) ((div_lt_one hb_pos).mpr hbb')).const_mul (b ^ j) :
        Filter.Tendsto (fun n : ℕ ↦ b ^ j * (b' / b) ^ n) Filter.atTop (nhds 0))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact div_nonneg (hϕ_pos n hn).le (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop j, hϕ_lt] with n hjn hϕn
      dsimp [regTerm]
      have hpow : b ^ j * (b' / b) ^ n = b' ^ n / b ^ (n - j) := by
        rw [div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero n hb_pos.ne')
          (pow_ne_zero (n - j) hb_pos.ne'), mul_right_comm (b ^ j), ← pow_add,
          Nat.add_sub_of_le hjn, mul_comm]
      rw [hpow]; exact div_le_div_of_nonneg_right hϕn.le (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (hϕ_pos j hj)))
  set M := max j N
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.Icc j M) (regTerm ϕ b j)
    ⟨j, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left j N⟩⟩
  have hϕj_le : ϕ j ≤ regTerm ϕ b j k₀ := by
    simpa [regTerm] using hk₀_max j (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left j N⟩)
  refine ⟨k₀, (Finset.mem_Icc.mp hk₀_mem).1, fun m hm ↦ ?_⟩
  rcases le_or_gt m M with hmM | hmM
  · exact hk₀_max m (Finset.mem_Icc.mpr ⟨hm, hmM⟩)
  · exact (hN m ((le_max_right j N).trans hmM.le)).le.trans hϕj_le

private lemma inv_add_le_dimH_engelPhiLevelSet {ϕ : ℕ → ℝ}
    (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n) (hϕ_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → ϕ m ≤ ϕ n)
    (hϕ_super : Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ)) Filter.atTop Filter.atTop)
    {a ε : ℝ} (ha1 : 1 ≤ a) (ha_eq : ENNReal.ofReal a = engelPhiExpBase ϕ) (hε : 0 < ε) :
    ENNReal.ofReal ((a + ε)⁻¹) ≤ dimH (engelPhiLevelSet ϕ) := by
  classical
  set b : ℝ := a + ε
  set b' : ℝ := a + ε / 2
  have hb'_pos : 0 < b' := by dsimp [b']; linarith
  have hbb' : b' < b := by dsimp [b, b']; linarith
  have hb_pos : 0 < b := hb'_pos.trans hbb'
  have hϕ_lt : ∀ᶠ n : ℕ in Filter.atTop, ϕ n < b' ^ n := by
    have hlog_lt : Filter.limsup (fun n : ℕ ↦ ((Real.log (ϕ n) / (n : ℝ) : ℝ) : EReal))
        Filter.atTop < (Real.log b' : EReal) := by
      rw [← log_engelPhiExpBase, ← ENNReal.log_ofReal_of_pos hb'_pos]
      exact ENNReal.log_strictMono
        (ha_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hb'_pos).mpr (by dsimp [b']; linarith))
    filter_upwards [Filter.eventually_ge_atTop 1,
      Filter.eventually_lt_of_limsup_lt hlog_lt (by isBoundedDefault)] with n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    refine (Real.log_lt_log_iff (hϕ_pos n hn) (by positivity)).mp ?_
    rw [Real.log_pow, mul_comm]; exact (div_lt_iff₀ hn_pos).mp (EReal.coe_lt_coe_iff.mp hlt)
  have hatt : ∀ j : ℕ, 1 ≤ j → ∃ k ≥ j, ∀ m ≥ j, regTerm ϕ b j m ≤ regTerm ϕ b j k :=
    fun _ hj ↦ exists_regTerm_max hϕ_pos hb'_pos hbb' hϕ_lt hj
  let kmin : ℕ → ℕ := fun j ↦ if hj : 1 ≤ j then Nat.find (hatt j hj) else 0
  let u : ℕ → ℝ := fun j ↦ regTerm ϕ b j (kmin j)
  have hkmin_spec : ∀ {j : ℕ}, 1 ≤ j → j ≤ kmin j ∧ ∀ m ≥ j, regTerm ϕ b j m ≤ u j :=
    fun {j} hj ↦ by simpa [u, kmin, hj] using Nat.find_spec (hatt j hj)
  have hkmin_lt : ∀ {j ℓ : ℕ}, 1 ≤ j → j ≤ ℓ → ℓ < kmin j → regTerm ϕ b j ℓ < u j :=
    fun hj hjℓ hℓ ↦ lt_of_le_of_ne ((hkmin_spec hj).2 _ hjℓ) fun heq ↦
      Nat.find_min (hatt _ hj) (by simpa [kmin, hj] using hℓ)
        ⟨hjℓ, fun m hm ↦ ((hkmin_spec hj).2 m hm).trans_eq heq.symm⟩
  have hϕ_le_u : ∀ {j : ℕ}, 1 ≤ j → ϕ j ≤ u j := fun hj ↦ by
    simpa [regTerm] using (hkmin_spec hj).2 _ le_rfl
  have hu_pos : ∀ j ≥ 1, 0 < u j := fun j hj ↦ (hϕ_pos j hj).trans_le (hϕ_le_u hj)
  have hreg_succ : ∀ {j m : ℕ}, j + 1 ≤ m → regTerm ϕ b (j + 1) m = b * regTerm ϕ b j m := by
    intro j m hm; dsimp [regTerm]
    rw [show m - j = m - (j + 1) + 1 by omega, pow_succ', mul_div_assoc',
      mul_div_mul_left _ _ hb_pos.ne']
  have hu_step_mono : ∀ {j : ℕ}, 1 ≤ j → u j ≤ u (j + 1) := fun {j} hj ↦ by
    have hkj := (hkmin_spec hj).1
    have h1 : regTerm ϕ b j (kmin j) ≤ regTerm ϕ b (j + 1) (kmin j + 1) := by
      dsimp [regTerm]; rw [Nat.add_sub_add_right]
      exact div_le_div_of_nonneg_right (hϕ_mono (hj.trans hkj) (Nat.le_succ _)) (by positivity)
    exact h1.trans ((hkmin_spec (by omega : 1 ≤ j + 1)).2 _ (Nat.add_le_add_right hkj 1))
  have hu_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → u m ≤ u n := fun m n hm hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hmk ih => exact ih.trans (hu_step_mono (hm.trans hmk))
  have hu_step_mul : ∀ {j : ℕ}, 1 ≤ j → u (j + 1) ≤ b * u j := fun {j} hj ↦ by
    have hk_ge := (hkmin_spec (by omega : 1 ≤ j + 1)).1
    change regTerm ϕ b (j + 1) (kmin (j + 1)) ≤ b * u j; rw [hreg_succ hk_ge]
    exact mul_le_mul_of_nonneg_left ((hkmin_spec hj).2 _ (by omega)) hb_pos.le
  have hu_telescope : ∀ n : ℕ, u (n + 1) ≤ u 1 + (b - 1) * ∑ k ∈ Finset.Icc 1 n, u k := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) u, mul_add]
      linarith [hu_step_mul (Nat.le_add_left 1 m)]
  have hkmin_succ_eq : ∀ {j : ℕ}, 1 ≤ j → j < kmin j → kmin (j + 1) = kmin j := by
    intro j hj hlt; have hj1 : 1 ≤ j + 1 := by omega
    have hmax : ∀ m ≥ j + 1, regTerm ϕ b (j + 1) m ≤ regTerm ϕ b (j + 1) (kmin j) := fun m hm ↦ by
      rw [hreg_succ hm, hreg_succ hlt]
      exact mul_le_mul_of_nonneg_left ((hkmin_spec hj).2 m (by omega)) hb_pos.le
    refine le_antisymm (by simpa [kmin, hj1] using Nat.find_min' (hatt (j + 1) hj1) ⟨hlt, hmax⟩) ?_
    by_contra hlt'; have hge_j1 := (hkmin_spec hj1).1
    have hstrict : regTerm ϕ b (j + 1) (kmin (j + 1)) < regTerm ϕ b (j + 1) (kmin j) := by
      rw [hreg_succ hge_j1, hreg_succ hlt]
      exact mul_lt_mul_of_pos_left (hkmin_lt hj (by omega) (Nat.lt_of_not_ge hlt')) hb_pos
    exact hstrict.not_ge ((hkmin_spec hj1).2 (kmin j) hlt)
  have hkmin_idem_aux : ∀ d j : ℕ, 1 ≤ j → kmin j - j = d → kmin (kmin j) = kmin j := by
    intro d; induction d with
    | zero =>
      intro j hj _; have := (hkmin_spec hj).1; exact congrArg kmin (by omega : kmin j = j)
    | succ d ih =>
      intro j hj _; have hstep := hkmin_succ_eq hj (by omega)
      simpa [hstep] using ih (j + 1) (by omega) (by omega)
  have hu_freq : ∀ N : ℕ, ∃ p ≥ N, 1 ≤ p ∧ u p = ϕ p := fun N ↦ by
    set j := max 1 N; have hj1 : 1 ≤ j := le_max_left 1 N; have hp_ge := (hkmin_spec hj1).1
    exact ⟨kmin j, (le_max_right 1 N).trans hp_ge, hj1.trans hp_ge,
      by simp [u, hkmin_idem_aux (kmin j - j) j hj1 rfl, regTerm]⟩
  have hu_super :
      Filter.Tendsto (fun n : ℕ ↦ u n / Real.log (n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hϕ_super
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact div_le_div_of_nonneg_right (hϕ_le_u (by omega))
      (Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn)).le
  let t : ℕ → ℝ := fun n ↦ 2 * Real.exp (u n)
  have hsub : engelWindowSet t ⊆ engelPhiLevelSet ϕ := by
    intro x hx; rw [mem_engelPhiLevelSet_iff]
    refine ⟨engelWindowSet_subset_Ioo t hx, le_antisymm ?_ ?_⟩
    · have herr := (tendsto_log_two_mul_succ_div_zero hϕ_pos hϕ_super).1
      refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
      rcases eq_top_or_lt_top z with rfl | hz_top
      · exact le_top
      · have hs1 : 1 < z.toReal := by simpa using ENNReal.toReal_strict_mono hz_top.ne hz
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
          (herr.eventually (gt_mem_nhds (sub_pos.mpr hs1)))
        refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun N ↦ ?_)
        obtain ⟨p, hpN, hp1, hup⟩ := hu_freq (max N N₀)
        refine ⟨p, (le_max_left N N₀).trans hpN, ?_⟩
        have hhi := hup ▸ (log_engelDigit_bounds_of_mem_window_two_mul_exp hx hp1).2
        have h1 := (div_le_div_of_nonneg_right hhi (hϕ_pos p hp1).le).trans_eq
          (by rw [add_div, div_self (hϕ_pos p hp1).ne'])
        rw [← ENNReal.ofReal_toReal hz_top.ne]
        exact ENNReal.ofReal_le_ofReal (by linarith [hN₀ p ((le_max_right N N₀).trans hpN)])
    · refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hlo := (log_engelDigit_bounds_of_mem_window_two_mul_exp hx hn).1
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog2n_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_div (hϕ_pos n hn)).mpr (by linarith [hϕ_le_u hn]))
  have hwin := inv_one_add_limsup_le_dimH_window_two_mul_exp (r := fun _ ↦ b - 1)
    hu_pos hu_mono hu_super (fun n _ ↦ hu_telescope n)
  rw [Filter.limsup_const] at hwin
  have hinv_eq : ENNReal.ofReal (b⁻¹) = (1 + ENNReal.ofReal (b - 1))⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by dsimp [b]; linarith),
      show 1 + (b - 1) = b by ring, ENNReal.ofReal_inv_of_pos hb_pos]
  exact (hinv_eq.trans_le hwin).trans (dimH_mono hsub)

/-- For any positive non-decreasing function $\phi : \mathbb{N} \to \mathbb{R}$ satisfying
$\phi(n) / \log n \to \infty$ as $n \to \infty$, the Hausdorff dimension of $\Lambda_\phi$ is at
least $(\mathrm{engelPhiExpBase}(\phi))^{-1}$. -/
theorem inv_engelPhiExpBase_le_dimH_engelPhiLevelSet {ϕ : ℕ → ℝ}
    (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    (hϕ_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → ϕ m ≤ ϕ n)
    (hϕ_super : Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ))
      Filter.atTop Filter.atTop) :
    (engelPhiExpBase ϕ)⁻¹ ≤ dimH (engelPhiLevelSet ϕ) := by
  rcases eq_top_or_lt_top (engelPhiExpBase ϕ) with htop | hlt_top
  · simp [htop]
  · have h1_le : 1 ≤ engelPhiExpBase ϕ := one_le_engelPhiExpBase
      ((tendsto_atTop_of_div_log_atTop hϕ_pos hϕ_super).eventually_ge_atTop 1)
    set a : ℝ := (engelPhiExpBase ϕ).toReal
    have ha1 : 1 ≤ a := by simpa using ENNReal.toReal_mono hlt_top.ne h1_le
    have ha_pos : 0 < a := by linarith
    have ha_eq : ENNReal.ofReal a = engelPhiExpBase ϕ := ENNReal.ofReal_toReal hlt_top.ne
    have htend : Filter.Tendsto
        (fun m : ℕ ↦ ENNReal.ofReal ((a + 1 / ((m + 1 : ℕ) : ℝ))⁻¹))
        Filter.atTop (nhds ((engelPhiExpBase ϕ)⁻¹)) := by
      rw [← ha_eq, ← ENNReal.ofReal_inv_of_pos ha_pos]
      exact (ENNReal.continuous_ofReal.tendsto (a⁻¹)).comp
        ((by simpa using tendsto_const_nhds.add tendsto_inv_succ_zero :
          Filter.Tendsto _ Filter.atTop (nhds a)).inv₀ ha_pos.ne')
    exact le_of_tendsto_of_tendsto htend tendsto_const_nhds
      (Filter.Eventually.of_forall fun _ ↦
        inv_add_le_dimH_engelPhiLevelSet hϕ_pos hϕ_mono hϕ_super ha1 ha_eq (by positivity))

end Regularization

/-! ### 3. Exact $\phi$-growth set and Hausdorff dimension formula -/

/-- The exact $\phi$-growth Engel digit set
$\{x \in (0, 1) : \lim_{n \to \infty} (\log d_n(x)) / \phi(n) = 1\}$
associated with $\phi : \mathbb{N} \to \mathbb{R}$. -/
def engelExactPhiSet (ϕ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 |
    Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x : ℝ) / ϕ n))
      Filter.atTop (nhds 1)}

/-- Definitional unfolding of `Real.engelExactPhiSet`. -/
theorem engelExactPhiSet_def (ϕ : ℕ → ℝ) :
    engelExactPhiSet ϕ =
      {x ∈ Set.Ioo (0 : ℝ) 1 |
        Filter.Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x : ℝ) / ϕ n))
          Filter.atTop (nhds 1)} := rfl

/-- Membership characterization for `Real.engelExactPhiSet`. -/
@[simp, grind =]
theorem mem_engelExactPhiSet_iff {ϕ : ℕ → ℝ} {x : ℝ} :
    x ∈ engelExactPhiSet ϕ ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal (Real.log (engelDigit n x : ℝ) / ϕ n))
          Filter.atTop (nhds 1) := Iff.rfl

/-- Every point of `Real.engelExactPhiSet ϕ` lies in $(0, 1)$. -/
theorem engelExactPhiSet_subset_Ioo (ϕ : ℕ → ℝ) :
    engelExactPhiSet ϕ ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦ hx.1

/-- The exact $\phi$-growth set `Real.engelExactPhiSet ϕ` is contained in the lower-growth level
set `Real.engelPhiLevelSet ϕ`. -/
theorem engelExactPhiSet_subset_engelPhiLevelSet (ϕ : ℕ → ℝ) :
    engelExactPhiSet ϕ ⊆ engelPhiLevelSet ϕ :=
  fun _ hx ↦ mem_engelPhiLevelSet_iff.mpr ⟨hx.1, hx.2.liminf_eq⟩

/-- The upper-limit ratio parameter
$\xi = \limsup_{n \to \infty} \phi(n + 1) / \sum_{k = 1}^n \phi(k)$ in `ℝ≥0∞`
associated with $\phi : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def engelPhiXi (ϕ : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun n : ℕ ↦ ENNReal.ofReal (ϕ (n + 1) / ∑ k ∈ Finset.Icc 1 n, ϕ k))
    Filter.atTop

/-- Definitional unfolding of `Real.engelPhiXi`. -/
theorem engelPhiXi_def (ϕ : ℕ → ℝ) :
    engelPhiXi ϕ =
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal (ϕ (n + 1) / ∑ k ∈ Finset.Icc 1 n, ϕ k))
        Filter.atTop := rfl

section ExactPhiDimension

private lemma irrational_of_mem_engelExactPhiSet {ϕ : ℕ → ℝ} {x : ℝ}
    (hx : x ∈ engelExactPhiSet ϕ) : Irrational x := by
  by_contra hrat
  obtain ⟨k, _, hk0⟩ :=
    hasFiniteEngelExpansion_iff.mp ((hasFiniteEngelExpansion_iff_not_irrational hx.1).mpr hrat)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ENNReal.ofReal (Real.log (engelDigit n x : ℝ) / ϕ n) = 0 := by
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have hzero := engelMap_iterate_eq_zero_of_eq_zero hk0 (by omega : k ≤ n - 1)
    have hd0 : engelDigit n x = 0 := by
      by_contra hne; exact (hzero ▸ (engelDigit_ne_zero_iff (by omega : 1 ≤ n)).mp hne).1.false
    simp [hd0]
  exact zero_ne_one
    (tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) hx.2)

private noncomputable def exactPhiPiece (ϕ : ℕ → ℝ) (ε : ℝ) (N : ℕ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ ∀ n ≥ N,
    Real.exp ((1 - ε) * ϕ n) ≤ (engelDigit n x : ℝ) ∧
      (engelDigit n x : ℝ) ≤ Real.exp ((1 + ε) * ϕ n)}

private noncomputable def exactPhiTuples (ϕ : ℕ → ℝ) (ε : ℝ) (N n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i : Fin n ↦ Finset.Icc
    (if N ≤ i.1 + 1 then ⌈Real.exp ((1 - ε) * ϕ (i.1 + 1))⌉₊ else 2)
    ⌊Real.exp ((1 + ε) * ϕ (max N (i.1 + 1)))⌋₊

private noncomputable def exactPhiCoverInterval (ϕ : ℕ → ℝ) (ε : ℝ) (n : ℕ) (σ : Fin n → ℕ) :
    Set ℝ :=
  Set.Ioo (engelCylinderLeft n σ)
    (engelCylinderLeft n σ +
      ((∏ i : Fin n, (σ i : ℝ)) * ((⌈Real.exp ((1 - ε) * ϕ (n + 1))⌉₊ : ℝ) - 1))⁻¹)

private lemma sum_fin_succ_eq_sum_Icc (f : ℕ → ℝ) :
    ∀ n : ℕ, (∑ i : Fin n, f (i.1 + 1)) = ∑ j ∈ Finset.Icc 1 n, f j
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) f,
      ← sum_fin_succ_eq_sum_Icc f m]; rfl

private lemma sum_fin_ite_lt_le_mul {n N : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (∑ i : Fin n, if i.1 < N then c else 0) ≤ (N : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have hinj : Function.Injective (fun x : {i : Fin n // i.1 < N} ↦ (⟨x.1.1, x.2⟩ : Fin N)) :=
    fun _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ i.1 < N)).card ≤ N := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_fin N)
  exact_mod_cast hcard

private lemma three_le_ceil_of_three_le {x : ℝ} (hx : 3 ≤ x) : 3 ≤ ⌈x⌉₊ :=
  Nat.cast_le.mp ((by norm_num : ((3 : ℕ) : ℝ) = 3).trans_le (hx.trans (Nat.le_ceil x)))

private lemma exactPhiPiece_subset_cover {ϕ : ℕ → ℝ} {ε : ℝ} {N n : ℕ}
    (hN1 : 1 ≤ N) (hNn : N ≤ n) (hN_three : ∀ m ≥ N, 3 ≤ Real.exp ((1 - ε) * ϕ m)) :
    exactPhiPiece ϕ ε N ⊆ ⋃ σ ∈ exactPhiTuples ϕ ε N n, exactPhiCoverInterval ϕ ε n σ := by
  intro x ⟨hx, hirr, hbds⟩
  have hn_pos : 0 < n := by omega
  have hd2 := (irrational_iff_forall_two_le_engelDigit hx).mp hirr
  have hd_mono := engelDigit_mono_of_irrational hx hirr
  let σ : Fin n → ℕ := fun i ↦ engelDigit (i.1 + 1) x
  have hσ2 : ∀ i : Fin n, 2 ≤ σ i := fun i ↦ hd2 (i.1 + 1) (Nat.le_add_left 1 i.1)
  have hσ_mono : Monotone σ := fun _ _ hij ↦
    hd_mono (Nat.le_add_left 1 _) (Nat.add_le_add_right hij 1)
  have hσ_mem : σ ∈ exactPhiTuples ϕ ε N n := by
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · split_ifs with hiN
      · exact Nat.ceil_le.mpr (hbds (i.1 + 1) hiN).1
      · exact hσ2 i
    · rcases le_or_gt N (i.1 + 1) with hiN | hiN
      · rw [max_eq_right hiN]; exact Nat.le_floor (hbds (i.1 + 1) hiN).2
      · rw [max_eq_left hiN.le]
        exact (hd_mono (Nat.le_add_left 1 i.1) hiN.le).trans (Nat.le_floor (hbds N le_rfl).2)
  set M_lo : ℕ := ⌈Real.exp ((1 - ε) * ϕ (n + 1))⌉₊
  have hM_lo3 : 3 ≤ M_lo := three_le_ceil_of_three_le (hN_three (n + 1) (by omega))
  set M : ℕ := max (σ ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩) M_lo
  have hM2 : 2 ≤ M := (by decide : 2 ≤ 3).trans (hM_lo3.trans (le_max_right _ _))
  have hσM : ∀ i : Fin n, σ i ≤ M := fun i ↦
    (hσ_mono (Fin.le_def.mpr (by omega : i.1 ≤ n - 1))).trans (le_max_left _ _)
  have hd_ge_M : M ≤ engelDigit (n + 1) x := by
    refine max_le ?_ (Nat.ceil_le.mpr (hbds (n + 1) (by omega)).1)
    change engelDigit (n - 1 + 1) x ≤ engelDigit (n + 1) x
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact hd_mono (by omega) (Nat.le_succ n)
  refine Set.mem_biUnion hσ_mem ?_
  have hx_sub : x ∈ Set.Ioo (engelCylinderLeft n σ)
      (engelCylinderLeft n σ + ((∏ i : Fin n, (σ i : ℝ)) * ((M : ℝ) - 1))⁻¹) := by
    rw [← biUnion_engelCylinder_snoc hσ2 hσ_mono hM2 hσM]
    let τ : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) σ (engelDigit (n + 1) x)
    refine Set.mem_iUnion₂.mpr ⟨engelDigit (n + 1) x, hd_ge_M, ?_⟩
    have h1 : ∀ j : Fin (n + 1), 1 ≤ τ j := fun j ↦
      Fin.lastCases (by simp only [τ, Fin.snoc_last]; omega)
        (fun i ↦ by simp only [τ, Fin.snoc_castSucc]; exact (by decide : 1 ≤ 2).trans (hσ2 i)) j
    exact (mem_engelCylinder_iff_of_one_le h1).mpr
      ⟨hx, fun j ↦ Fin.lastCases (by simp [τ]) (fun i ↦ by simp [τ, σ]) j⟩
  have hP_pos : 0 < ∏ i : Fin n, (σ i : ℝ) := Finset.prod_pos fun i _ ↦ by have := hσ2 i; positivity
  have hM_lo1_pos : (0 : ℝ) < (M_lo : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (M_lo : ℝ) := by exact_mod_cast hM_lo3
    linarith
  have hM_ge : (M_lo : ℝ) - 1 ≤ (M : ℝ) - 1 := by
    have : (M_lo : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  exact ⟨hx_sub.1, hx_sub.2.trans_le (add_le_add_right
    (inv_anti₀ (mul_pos hP_pos hM_lo1_pos) (mul_le_mul_of_nonneg_left hM_ge hP_pos.le)) _)⟩

private lemma card_exactPhiTuples_le {ϕ : ℕ → ℝ} (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    {ε : ℝ} (hε_pos : 0 < ε) {N n : ℕ} (hN1 : 1 ≤ N)
    (hN_three : ∀ m ≥ N, 3 ≤ Real.exp ((1 - ε) * ϕ m)) :
    ((exactPhiTuples ϕ ε N n).card : ℝ) ≤
      Real.exp ((1 + ε) * (N : ℝ) * ϕ N) * Real.exp ((1 + ε) * ∑ j ∈ Finset.Icc 1 n, ϕ j) := by
  rw [exactPhiTuples, Fintype.card_piFinset, Nat.cast_prod]
  have hprod_le :
      (∏ i : Fin n, ((Finset.Icc
          (if N ≤ i.1 + 1 then ⌈Real.exp ((1 - ε) * ϕ (i.1 + 1))⌉₊ else 2)
          ⌊Real.exp ((1 + ε) * ϕ (max N (i.1 + 1)))⌋₊).card : ℝ)) ≤
        ∏ i : Fin n, Real.exp ((1 + ε) * ((if i.1 < N then ϕ N else 0) + ϕ (i.1 + 1))) := by
    gcongr with i
    set a := if N ≤ i.1 + 1 then ⌈Real.exp ((1 - ε) * ϕ (i.1 + 1))⌉₊ else 2
    set b := ⌊Real.exp ((1 + ε) * ϕ (max N (i.1 + 1)))⌋₊
    have ha2 : 2 ≤ a := by
      dsimp [a]; split_ifs with hiN
      · exact (by decide : 2 ≤ 3).trans (three_le_ceil_of_three_le (hN_three _ hiN))
      · exact le_rfl
    have hcard_le : (Finset.Icc a b).card ≤ b := by rw [Nat.card_Icc]; omega
    have hmax_le : ϕ (max N (i.1 + 1)) ≤ (if i.1 < N then ϕ N else 0) + ϕ (i.1 + 1) := by
      split_ifs with hiN
      · rw [max_eq_left (by omega)]; linarith [hϕ_pos (i.1 + 1) (Nat.le_add_left 1 i.1)]
      · rw [max_eq_right (by omega), zero_add]
    exact ((Nat.cast_le.mpr hcard_le).trans (Nat.floor_le (Real.exp_nonneg _))).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax_le (by linarith)))
  refine hprod_le.trans ?_
  rw [← Real.exp_sum, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_fin_succ_eq_sum_Icc, mul_add]
  nlinarith [sum_fin_ite_lt_le_mul (n := n) (N := N) (hϕ_pos N hN1).le]

private lemma ediam_exactPhiCoverInterval_le {ϕ : ℕ → ℝ} (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    (hϕ_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → ϕ m ≤ ϕ n)
    {ε : ℝ} (hε_lt : ε < 1) {N n : ℕ} (hN1 : 1 ≤ N) (hNn : N ≤ n)
    (hN_three : ∀ m ≥ N, 3 ≤ Real.exp ((1 - ε) * ϕ m))
    {σ : Fin n → ℕ} (hσ : σ ∈ exactPhiTuples ϕ ε N n) :
    Metric.ediam (exactPhiCoverInterval ϕ ε n σ) ≤
      ENNReal.ofReal
        (2 * Real.exp ((N : ℝ) * ((1 - ε) * ϕ N)) *
          Real.exp (-(1 - ε) * ((∑ j ∈ Finset.Icc 1 n, ϕ j) + ϕ (n + 1)))) := by
  rw [exactPhiCoverInterval, Real.ediam_Ioo, add_sub_cancel_left]
  refine ENNReal.ofReal_le_ofReal ?_
  have hprod_ge :
      Real.exp ((1 - ε) * (∑ j ∈ Finset.Icc 1 n, ϕ j) - (N : ℝ) * ((1 - ε) * ϕ N)) ≤
        ∏ i : Fin n, (σ i : ℝ) := by
    have hstep_prod :
        (∏ i : Fin n, Real.exp ((1 - ε) * ϕ (i.1 + 1) - (if i.1 < N then (1 - ε) * ϕ N else 0))) ≤
          ∏ i : Fin n, (σ i : ℝ) := by
      gcongr with i
      have hi_lo := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hσ) i)).1
      split_ifs with hiN
      · have hle_ϕ := hϕ_mono (Nat.le_add_left 1 i.1) (by omega : i.1 + 1 ≤ N)
        have hexp_le : Real.exp ((1 - ε) * ϕ (i.1 + 1) - (1 - ε) * ϕ N) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hσ_ge2 : (2 : ℝ) ≤ (σ i : ℝ) := by
          split_ifs at hi_lo with hiN'
          · have h3 := (three_le_ceil_of_three_le (hN_three _ hiN')).trans hi_lo
            exact_mod_cast (by omega : 2 ≤ σ i)
          · exact_mod_cast hi_lo
        linarith
      · rw [sub_zero]
        have hiN' : N ≤ i.1 + 1 := by omega
        simp only [hiN', ↓reduceIte] at hi_lo
        exact (Nat.le_ceil _).trans (by exact_mod_cast hi_lo)
    refine (Real.exp_le_exp.mpr ?_).trans ((Real.exp_sum Finset.univ _).le.trans hstep_prod)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fin_succ_eq_sum_Icc]
    have hc_nn : 0 ≤ (1 - ε) * ϕ N := mul_nonneg (by linarith) (hϕ_pos N hN1).le
    linarith [sum_fin_ite_lt_le_mul (n := n) (N := N) hc_nn]
  set X := Real.exp ((1 - ε) * ϕ (n + 1))
  have hX3 : 3 ≤ X := hN_three (n + 1) (by omega)
  have hmul := mul_le_mul hprod_ge
    (by linarith [Nat.le_ceil X] : X / 2 ≤ (⌈X⌉₊ : ℝ) - 1) (by positivity) (by positivity)
  have heq_den :
      2⁻¹ * Real.exp (-(N : ℝ) * ((1 - ε) * ϕ N)) *
          Real.exp ((1 - ε) * ((∑ j ∈ Finset.Icc 1 n, ϕ j) + ϕ (n + 1))) =
        Real.exp ((1 - ε) * (∑ j ∈ Finset.Icc 1 n, ϕ j) - (N : ℝ) * ((1 - ε) * ϕ N)) * (X / 2) := by
    have hprod_exp :
        Real.exp (-(N : ℝ) * ((1 - ε) * ϕ N)) *
            Real.exp ((1 - ε) * ((∑ j ∈ Finset.Icc 1 n, ϕ j) + ϕ (n + 1))) =
          Real.exp ((1 - ε) * (∑ j ∈ Finset.Icc 1 n, ϕ j) - (N : ℝ) * ((1 - ε) * ϕ N)) * X := by
      dsimp [X]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hprod_exp]; ring
  refine (inv_anti₀ (by positivity) (heq_den.le.trans hmul)).trans_eq ?_
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← Real.exp_neg, ← Real.exp_neg]; ring_nf

private lemma dimH_exactPhiPiece_le {ϕ : ℕ → ℝ} (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    (hϕ_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → ϕ m ≤ ϕ n)
    {s ξ' ε δ₀ : ℝ} (hs0 : 0 < s) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ₀ : 0 < δ₀)
    (hexp_neg : (1 + ε) - s * (1 - ε) * (1 + ξ') ≤ -δ₀)
    (hξ'_lt : ENNReal.ofReal ξ' < engelPhiXi ϕ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN_three : ∀ m ≥ N, 3 ≤ Real.exp ((1 - ε) * ϕ m)) :
    dimH (exactPhiPiece ϕ ε N) ≤ ENNReal.ofReal s := by
  rw [engelPhiXi_def] at hξ'_lt
  have hfreq := Filter.frequently_atTop.mp
    (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hξ'_lt)
  let seq : ℕ → ℕ := fun k ↦ (hfreq (N + k)).choose
  have hseq_ge : ∀ k : ℕ, N + k ≤ seq k := fun k ↦ (hfreq (N + k)).choose_spec.1
  have hseq_xi : ∀ k : ℕ, ξ' < ϕ (seq k + 1) / ∑ j ∈ Finset.Icc 1 (seq k), ϕ j := fun k ↦ by
    by_contra! hle; exact (hfreq (N + k)).choose_spec.2.not_ge (ENNReal.ofReal_le_ofReal hle)
  set C_N : ℝ := Real.exp ((1 + ε) * (N : ℝ) * ϕ N)
  set D_N : ℝ := 2 * Real.exp ((N : ℝ) * ((1 - ε) * ϕ N))
  let δ : ℕ → ℝ := fun k ↦
    D_N * Real.exp (-(1 - ε) * ((∑ j ∈ Finset.Icc 1 (seq k), ϕ j) + ϕ (seq k + 1)))
  have hδ_nonneg : ∀ k : ℕ, 0 ≤ δ k := fun _ ↦ by dsimp [δ, D_N]; positivity
  have hS_ge_mul : ∀ k : ℕ, (seq k : ℝ) * ϕ 1 ≤ ∑ j ∈ Finset.Icc 1 (seq k), ϕ j := fun k ↦
    (by simp [Nat.card_Icc] : (seq k : ℝ) * ϕ 1 = ∑ _j ∈ Finset.Icc 1 (seq k), ϕ 1).le.trans
      (Finset.sum_le_sum fun j hj ↦ hϕ_mono le_rfl (Finset.mem_Icc.mp hj).1)
  have hr_zero : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (δ k)) Filter.atTop (nhds 0) := by
    set α := (1 - ε) * ϕ 1
    have hα_pos : 0 < α := mul_pos (by linarith) (hϕ_pos 1 le_rfl)
    have hreal : Filter.Tendsto δ Filter.atTop (nhds 0) := by
      refine squeeze_zero hδ_nonneg (fun k ↦ ?_) (by simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
          (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα_pos))).const_mul D_N :
          Filter.Tendsto (fun k : ℕ ↦ D_N * (Real.exp (-α)) ^ k) Filter.atTop (nhds 0))
      dsimp [δ]; rw [← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by dsimp [D_N]; positivity)
      have hk_le : (k : ℝ) * ϕ 1 ≤ ∑ j ∈ Finset.Icc 1 (seq k), ϕ j :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_left k N).trans (hseq_ge k))
          (hϕ_pos 1 le_rfl).le).trans (hS_ge_mul k)
      have hϕ_next_pos : 0 < ϕ (seq k + 1) := hϕ_pos _ (Nat.le_add_left 1 _)
      have : -(1 - ε) * ((k : ℝ) * ϕ 1) = (k : ℝ) * -α := by dsimp [α]; ring
      nlinarith
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  let ι : ℕ → Type := fun k ↦ {σ : Fin (seq k) → ℕ // σ ∈ exactPhiTuples ϕ ε N (seq k)}
  let cov : ∀ k : ℕ, ι k → Set ℝ := fun k i ↦ exactPhiCoverInterval ϕ ε (seq k) i.1
  have hediam : ∀ k : ℕ, ∀ i : ι k, Metric.ediam (cov k i) ≤ ENNReal.ofReal (δ k) :=
    fun k i ↦ ediam_exactPhiCoverInterval_le hϕ_pos hϕ_mono hε1 hN1
      ((Nat.le_add_right N k).trans (hseq_ge k)) hN_three i.2
  have hmeas_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum s (exactPhiPiece ϕ ε N) _
    hr_zero cov (Filter.Eventually.of_forall hediam)
    (Filter.Eventually.of_forall fun k x hx ↦ by
      rcases Set.mem_iUnion₂.mp
        (exactPhiPiece_subset_cover hN1 ((Nat.le_add_right N k).trans (hseq_ge k)) hN_three hx)
        with ⟨σ, hσ, hxσ⟩
      exact Set.mem_iUnion.mpr ⟨⟨σ, hσ⟩, hxσ⟩)
  have htsum_le : ∀ k : ℕ, (∑' i : ι k, Metric.ediam (cov k i) ^ s) ≤
      ENNReal.ofReal (((exactPhiTuples ϕ ε N (seq k)).card : ℝ) * (δ k) ^ s) := fun k ↦ by
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun i _ ↦
      (ENNReal.rpow_le_rpow (hediam k i) hs0.le).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg (hδ_nonneg k) hs0.le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hsum_zero : Filter.Tendsto
      (fun k : ℕ ↦ ((exactPhiTuples ϕ ε N (seq k)).card : ℝ) * (δ k) ^ s)
      Filter.atTop (nhds 0) := by
    set β := δ₀ * ϕ 1
    have hβ_pos : 0 < β := mul_pos hδ₀ (hϕ_pos 1 le_rfl)
    refine squeeze_zero
      (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hδ_nonneg k) _)) (fun k ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hβ_pos))).const_mul (C_N * D_N ^ s) :
        Filter.Tendsto (fun k : ℕ ↦ (C_N * D_N ^ s) * (Real.exp (-β)) ^ k) Filter.atTop (nhds 0))
    set S := ∑ j ∈ Finset.Icc 1 (seq k), ϕ j
    have hS_pos : 0 < S :=
      (mul_pos (by exact_mod_cast hN1.trans ((Nat.le_add_right N k).trans (hseq_ge k)))
        (hϕ_pos 1 le_rfl)).trans_le (hS_ge_mul k)
    have hϕ_gt : ξ' * S < ϕ (seq k + 1) := (lt_div_iff₀ hS_pos).mp (hseq_xi k)
    have hcard : ((exactPhiTuples ϕ ε N (seq k)).card : ℝ) ≤ C_N * Real.exp ((1 + ε) * S) :=
      card_exactPhiTuples_le hϕ_pos hε0 hN1 hN_three (n := seq k)
    have hδ_pow : (δ k) ^ s = D_N ^ s * Real.exp (-s * (1 - ε) * (S + ϕ (seq k + 1))) := by
      dsimp [δ]; rw [Real.mul_rpow (by dsimp [D_N]; positivity) (Real.exp_nonneg _), ← Real.exp_mul]
      congr 2; ring
    rw [hδ_pow, ← Real.exp_nat_mul]
    have hstep1 := (mul_le_mul_of_nonneg_right hcard
      (by dsimp [D_N]; positivity : 0 ≤ D_N ^ s * Real.exp (-s * (1 - ε) * (S + ϕ (seq k + 1)))))
    rw [mul_mul_mul_comm, ← Real.exp_add] at hstep1
    refine hstep1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by dsimp [C_N, D_N]; positivity))
    have hs1e_pos : 0 < s * (1 - ε) := mul_pos hs0 (by linarith)
    have hlt_mul := mul_lt_mul_of_pos_left (add_lt_add_left hϕ_gt S) hs1e_pos
    have heq1 : s * (1 - ε) * (S + ξ' * S) = s * (1 - ε) * ((1 + ξ') * S) := by ring
    have h2 := mul_le_mul_of_nonneg_right hexp_neg hS_pos.le
    have hk_le : (k : ℝ) * ϕ 1 ≤ S :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_left k N).trans (hseq_ge k))
        (hϕ_pos 1 le_rfl).le).trans (hS_ge_mul k)
    have h3 := mul_le_mul_of_nonpos_left hk_le (neg_nonpos.mpr hδ₀.le)
    have : -δ₀ * ((k : ℝ) * ϕ 1) = (k : ℝ) * -β := by dsimp [β]; ring
    linarith
  have hennreal_zero : Filter.Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal (((exactPhiTuples ϕ ε N (seq k)).card : ℝ) * (δ k) ^ s))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hsum_zero
  have hH_zero : μH[s] (exactPhiPiece ϕ ε N) = 0 :=
    le_antisymm (hmeas_le.trans ((Filter.liminf_le_liminf
      (Filter.Eventually.of_forall htsum_le)).trans_eq hennreal_zero.liminf_eq)) zero_le
  let snn : ℝ≥0 := ⟨s, hs0.le⟩
  have hsnn : (snn : ℝ≥0∞) = ENNReal.ofReal s := ENNReal.ofReal_coe_nnreal.symm
  rw [← hsnn]; refine dimH_le_of_hausdorffMeasure_ne_top ?_
  rw [show (snn : ℝ) = s from rfl, hH_zero]; exact ENNReal.zero_ne_top

private lemma dimH_engelExactPhiSet_le_ofReal_of_lt {ϕ : ℕ → ℝ}
    (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n) (hϕ_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → ϕ m ≤ ϕ n)
    (hϕ_super : Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ)) Filter.atTop Filter.atTop)
    {s ξ' : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hξ'_gt : (1 - s) / s < ξ')
    (hξ'_lt : ENNReal.ofReal ξ' < engelPhiXi ϕ) :
    dimH (engelExactPhiSet ϕ) ≤ ENNReal.ofReal s := by
  have hξ'_pos : 0 < ξ' := (div_pos (sub_pos.mpr hs1) hs0).trans hξ'_gt
  set c₀ : ℝ := s * (1 + ξ') - 1
  have hc₀_pos : 0 < c₀ := by have := (div_lt_iff₀ hs0).mp hξ'_gt; dsimp [c₀]; linarith
  set ε : ℝ := min (1 / 4) (c₀ / (2 * (1 + s * (1 + ξ'))))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hc₀_pos (by positivity))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hexp_neg : (1 + ε) - s * (1 - ε) * (1 + ξ') ≤ -(c₀ / 2) := by
    have h := mul_le_mul_of_nonneg_right (min_le_right _ _ : ε ≤ _)
      (by positivity : 0 ≤ 1 + s * (1 + ξ'))
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)] at h
    have hid : (1 + ε) - s * (1 - ε) * (1 + ξ') = -c₀ + ε * (1 + s * (1 + ξ')) := by
      dsimp [c₀]; ring
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((tendsto_atTop_of_div_log_atTop hϕ_pos hϕ_super).const_mul_atTop
      (sub_pos.mpr hε1)).eventually_ge_atTop (Real.log 3))
  set N_base := max 1 N₀
  have hsub : engelExactPhiSet ϕ ⊆ ⋃ N : {N : ℕ // N_base ≤ N}, exactPhiPiece ϕ ε N.1 := by
    intro x hx
    have hirr := irrational_of_mem_engelExactPhiSet hx
    have hd2 := (irrational_iff_forall_two_le_engelDigit hx.1).mp hirr
    have hlo_one : ENNReal.ofReal (1 - ε) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
    have hhi_one : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + ε) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨N_x, hN_x⟩ := Filter.eventually_atTop.mp
      (hx.2.eventually (Ioo_mem_nhds hlo_one hhi_one))
    refine Set.mem_iUnion.mpr ⟨⟨max N_base N_x, le_max_left _ _⟩, hx.1, hirr, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans ((le_max_left N_base N_x).trans hn)
    rcases hN_x n ((le_max_right N_base N_x).trans hn) with ⟨hgt_lo, hlt_hi⟩
    have hdiv_gt : 1 - ε < Real.log (engelDigit n x : ℝ) / ϕ n := by
      by_contra! hle; exact hgt_lo.not_ge (ENNReal.ofReal_le_ofReal hle)
    have hdiv_lt : Real.log (engelDigit n x : ℝ) / ϕ n < 1 + ε := by
      by_contra! hge; exact hlt_hi.not_ge (ENNReal.ofReal_le_ofReal hge)
    have hϕn_pos := hϕ_pos n hn1
    have hdn_pos : (0 : ℝ) < (engelDigit n x : ℝ) := by have := hd2 n hn1; positivity
    exact ⟨(Real.exp_le_exp.mpr ((lt_div_iff₀ hϕn_pos).mp hdiv_gt).le).trans_eq
        (Real.exp_log hdn_pos),
      (Real.exp_log hdn_pos).symm.le.trans
        (Real.exp_le_exp.mpr ((div_lt_iff₀ hϕn_pos).mp hdiv_lt).le)⟩
  refine (dimH_mono hsub).trans ((dimH_iUnion _).trans_le (iSup_le fun N ↦ ?_))
  refine dimH_exactPhiPiece_le hϕ_pos hϕ_mono hs0 hε0 hε1 (half_pos hc₀_pos) hexp_neg hξ'_lt
    ((le_max_left 1 N₀).trans N.2) fun m hm ↦ ?_
  have hlog : Real.log 3 ≤ (1 - ε) * ϕ m := hN₀ m ((le_max_right 1 N₀).trans (N.2.trans hm))
  exact (Real.exp_log (by positivity : (0 : ℝ) < 3)).symm.le.trans (Real.exp_le_exp.mpr hlog)

/-- For any positive non-decreasing function $\phi : \mathbb{N} \to \mathbb{R}$ satisfying
$\phi(n) / \log n \to \infty$ as $n \to \infty$, the Hausdorff dimension of the exact
$\phi$-growth set `Real.engelExactPhiSet ϕ` equals $(1 + \mathrm{engelPhiXi}(\phi))^{-1}$. -/
theorem dimH_engelExactPhiSet {ϕ : ℕ → ℝ}
    (hϕ_pos : ∀ n ≥ 1, 0 < ϕ n)
    (hϕ_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → ϕ m ≤ ϕ n)
    (hϕ_super : Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ))
      Filter.atTop Filter.atTop) :
    dimH (engelExactPhiSet ϕ) = (1 + engelPhiXi ϕ)⁻¹ := by
  refine le_antisymm
    (dimH_le_of_forall_ofReal_lt (engelExactPhiSet_subset_Ioo ϕ)
      (dimH_engelExactPhiSet_le_ofReal_of_lt hϕ_pos hϕ_mono hϕ_super)) ?_
  let t : ℕ → ℝ := fun n ↦ 2 * Real.exp (ϕ n)
  have hsub : engelWindowSet t ⊆ engelExactPhiSet ϕ := by
    intro x hx; rw [mem_engelExactPhiSet_iff]
    refine ⟨engelWindowSet_subset_Ioo t hx, ?_⟩
    rcases tendsto_log_two_mul_succ_div_zero hϕ_pos hϕ_super with ⟨hhi_zero, hlo_zero⟩
    have hlo_one : Filter.Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ)) / ϕ n + 1)
        Filter.atTop (nhds 1) := by
      simpa only [zero_add] using hlo_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
    have hhi_one : Filter.Tendsto (fun n : ℕ ↦ Real.log (2 * ((n + 1 : ℕ) : ℝ)) / ϕ n + 1)
        Filter.atTop (nhds 1) := by
      simpa only [zero_add] using hhi_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
    have hreal : Filter.Tendsto (fun n : ℕ ↦ Real.log (engelDigit n x : ℝ) / ϕ n)
        Filter.atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_one hhi_one ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact ((by rw [add_div, div_self (hϕ_pos n hn).ne'] :
          Real.log (2 * (n : ℝ)) / ϕ n + 1 = _)).le.trans (div_le_div_of_nonneg_right
            (log_engelDigit_bounds_of_mem_window_two_mul_exp hx hn).1.le (hϕ_pos n hn).le)
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact (div_le_div_of_nonneg_right
          (log_engelDigit_bounds_of_mem_window_two_mul_exp hx hn).2 (hϕ_pos n hn).le).trans_eq
            (by rw [add_div, div_self (hϕ_pos n hn).ne'])
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  have hwin := inv_one_add_limsup_le_dimH_window_two_mul_exp
    (r := fun n ↦ ϕ (n + 1) / ∑ k ∈ Finset.Icc 1 n, ϕ k) (C := 0)
    hϕ_pos hϕ_mono hϕ_super fun n hn ↦ by
      have hS_pos : 0 < ∑ k ∈ Finset.Icc 1 n, ϕ k :=
        Finset.sum_pos (fun k hk ↦ hϕ_pos k (Finset.mem_Icc.mp hk).1)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      rw [zero_add, div_mul_cancel₀ _ hS_pos.ne']
  rw [← engelPhiXi_def] at hwin
  exact hwin.trans (dimH_mono hsub)

end ExactPhiDimension

/-! ### 4. Strict inequality between `engelPhiExpBase` and `1 + engelPhiXi` -/

private lemma sq_le_four_mul_two_pow : ∀ m : ℕ, m ^ 2 ≤ 4 * 2 ^ m
  | 0 | 1 | 2 | 3 => by decide
  | m + 4 => by
    have h1 : (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := by
      have : (m + 4) ^ 2 = (m + 3) ^ 2 + (2 * m + 7) := by ring
      have : 2 * m + 7 ≤ (m + 3) ^ 2 := by nlinarith
      omega
    exact h1.trans ((Nat.mul_le_mul_left 2 (sq_le_four_mul_two_pow (m + 3))).trans_eq
      (by rw [Nat.pow_succ']; ring))

private lemma two_mul_le_two_pow_pred : ∀ k : ℕ, 5 ≤ k → 2 * k ≤ 2 ^ (k - 1)
  | 0, hk | 1, hk | 2, hk | 3, hk | 4, hk => by omega
  | 5, _ => by decide
  | k + 6, _ => by
    have ih := two_mul_le_two_pow_pred (k + 5) (by omega)
    change 2 * (k + 6) ≤ 2 ^ (k + 5); rw [Nat.pow_succ']
    change 2 * (k + 5) ≤ 2 ^ (k + 4) at ih; omega

/-- There exists a positive, non-decreasing, super-logarithmic function $\phi : \mathbb{N} \to
\mathbb{R}$ for which $\mathrm{engelPhiExpBase}(\phi) < 1 + \mathrm{engelPhiXi}(\phi)$. -/
theorem exists_engelPhiExpBase_lt_one_add_engelPhiXi :
    ∃ ϕ : ℕ → ℝ, (∀ n ≥ 1, 0 < ϕ n) ∧
      (∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → ϕ m ≤ ϕ n) ∧
      Filter.Tendsto (fun n : ℕ ↦ ϕ n / Real.log (n : ℝ)) Filter.atTop Filter.atTop ∧
      engelPhiExpBase ϕ < 1 + engelPhiXi ϕ := by
  let ϕ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (2 ^ Nat.log 2 n)
  refine ⟨ϕ, fun _ _ ↦ by dsimp [ϕ]; positivity,
    fun _ _ _ hmn ↦ pow_le_pow_right₀ one_le_two
      (Nat.pow_le_pow_right zero_lt_two (Nat.log_mono_right hmn)), ?_, ?_⟩
  · refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 16))
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    set m := 2 ^ Nat.log 2 n
    have hn_lt : n < 2 * m := by
      simpa [m, Nat.pow_succ'] using Nat.lt_pow_succ_log_self one_lt_two n
    have hsq_nat : n ^ 2 ≤ 16 * 2 ^ m :=
      (Nat.pow_le_pow_left hn_lt.le 2).trans ((by ring : (2 * m) ^ 2 = 4 * m ^ 2).le.trans
        ((Nat.mul_le_mul_left 4 (sq_le_four_mul_two_pow m)).trans_eq (by ring)))
    have hϕ_ge : (n : ℝ) ^ 2 / 16 ≤ ϕ n := by
      have : (n : ℝ) ^ 2 ≤ 16 * ϕ n := by dsimp [ϕ, m]; exact_mod_cast hsq_nat
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le one_lt_two hn)
    exact ((by field_simp : (n : ℝ) / 16 = ((n : ℝ) ^ 2 / 16) / (n : ℝ))).le.trans
      ((div_le_div_of_nonneg_right hϕ_ge hn_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hlog_pos
          ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))))
  · have hbase_lt_top : engelPhiExpBase ϕ < ⊤ := by
      rw [engelPhiExpBase_def]
      have hev : ∀ᶠ n : ℕ in Filter.atTop,
          ((Real.log (ϕ n) / (n : ℝ) : ℝ) : EReal) ≤ (Real.log 2 : EReal) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hpow_le : (2 ^ Nat.log 2 n : ℕ) ≤ n := Nat.pow_log_le_self 2 (by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hreal : Real.log (ϕ n) / (n : ℝ) ≤ Real.log 2 := by
          dsimp [ϕ]; rw [Real.log_pow, div_le_iff₀ hn_pos, mul_comm (Real.log 2)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow_le) (Real.log_nonneg one_le_two)
        exact_mod_cast hreal
      refine (EReal.expOrderIso.monotone
        (Filter.limsup_le_of_le (by isBoundedDefault) hev)).trans_lt ?_
      simp [EReal.exp_coe, ENNReal.ofReal_lt_top]
    have hxi_top : engelPhiXi ϕ = ⊤ := by
      rw [engelPhiXi_def, eq_top_iff]
      refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
      refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ ?_)
        (by isBoundedDefault)
      set k := max 5 (max (N + 1) (⌈z.toReal⌉₊ + 1))
      have hk5 : 5 ≤ k := le_max_left _ _
      have hkN : N + 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
      have hkM : ⌈z.toReal⌉₊ + 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
      set n := 2 ^ k - 1
      have hk_lt_pow : k < 2 ^ k := k.lt_two_pow_self
      refine ⟨n, by omega, ?_⟩
      have hnum : ϕ (n + 1) = (2 : ℝ) ^ (2 ^ k) := by
        dsimp [ϕ]; rw [show n + 1 = 2 ^ k by omega, Nat.log_pow one_lt_two]
      have hsum_le : (∑ j ∈ Finset.Icc 1 n, ϕ j) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (2 ^ (k - 1)) := by
        calc (∑ j ∈ Finset.Icc 1 n, ϕ j)
            ≤ ∑ _j ∈ Finset.Icc 1 n, (2 : ℝ) ^ (2 ^ (k - 1)) := Finset.sum_le_sum fun j hj ↦ by
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
              have hlt := (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mpr (by omega : j < 2 ^ k)
              exact pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right zero_lt_two (by omega))
          _ = (n : ℝ) * (2 : ℝ) ^ (2 ^ (k - 1)) := by simp [Nat.card_Icc]
          _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (2 ^ (k - 1)) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.sub_le (2 ^ k) 1) (by positivity)
      have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 n, ϕ j :=
        Finset.sum_pos (fun _ _ ↦ by dsimp [ϕ]; positivity)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      have h1 : (2 : ℝ) ^ (2 ^ k) / ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 ^ (k - 1))) =
          (2 : ℝ) ^ (2 ^ (k - 1)) / (2 : ℝ) ^ k := by
        have hpow2 : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
          omega
        rw [hpow2, pow_add, mul_div_mul_right _ _ (by positivity)]
      have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ (k - 1)) / (2 : ℝ) ^ k := by
        rw [le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ one_le_two (by simpa [two_mul] using two_mul_le_two_pow_pred k hk5)
      have hdiv_ge : (k : ℝ) ≤ ϕ (n + 1) / ∑ j ∈ Finset.Icc 1 n, ϕ j :=
        (by exact_mod_cast hk_lt_pow.le : (k : ℝ) ≤ (2 : ℝ) ^ k).trans
          (h2.trans (h1 ▸ (hnum ▸ div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_le)))
      have hM_le_k : z.toReal ≤ (k : ℝ) :=
        (Nat.le_ceil z.toReal).trans (by exact_mod_cast (Nat.le_succ _).trans hkM)
      rw [← ENNReal.ofReal_toReal hz.ne]
      exact ENNReal.ofReal_le_ofReal (hM_le_k.trans hdiv_ge)
    simp [hxi_top, hbase_lt_top]

end Papers.arxiv_2104_13006

end
