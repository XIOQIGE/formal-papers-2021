module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.CouplingAndAbundance
public import Papers.arxiv_2105_11431.EnumerationBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Lower Bound for the $n$-Queens Problem

Combines dynamic concentration (`RGAConcentration`), absorber abundance (`CouplingAndAbundance`),
and the trajectory overcounting and factorial estimates (`EnumerationBounds`) to prove Theorem
`` of Luria and Simkin (`arXiv:2105.11431v2`), together with the strong form of the
Rivin--Vardi--Zimmerman conjecture and the `liminf` lower bound from the concluding remarks.

## Source correspondence

* `torus.tex`:
  - Section 1 (`torus.tex:147-157`):
    - Theorem `` (`torus.tex:147-152`, `thm_main`, `thm_main_eventually`).
    - Rivin--Vardi--Zimmerman conjecture consequence (`torus.tex:154-157`,
      `cor_rivin_vardi_zimmerman`).
  - Section 5 (`torus.tex:608-642`): proof of Theorem ``.
  - Section 6 (`torus.tex:647`): concluding remark lower bound
    $\liminf_{n \to \infty} \mathcal{Q}(n)^{1/n} / n \ge e^{-3}$ (`cor_root_ratio_eventually_ge`,
    `cor_liminf_root_ratio_ge`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

open MeasureTheory Filter
open scoped Topology

/-! ### Base-Case Non-Vacuity Checks -/

/-- The empty board is the unique $0$-queens configuration, so $\mathcal{Q}(0) = 1$. -/
theorem queenCount_zero : queenCount 0 = 1 := by
  classical
  rw [queenCount_def]
  have : Unique { Q : Finset (Board 0) // IsNQueensConfig 0 Q } :=
    { default := ⟨∅, isNQueensConfig_iff.mpr ⟨isPartialNQueens_empty 0, by simp⟩⟩
      uniq := fun ⟨Q, _⟩ => Subtype.ext (Finset.eq_empty_of_isEmpty Q) }
  exact Fintype.card_unique

/-- Concrete $4$-queens configuration $\{(0,1), (1,3), (2,0), (3,2)\}$ witnessing
$\mathcal{Q}(4) > 0$. -/
theorem queenCount_four_pos : 0 < queenCount 4 := by
  classical
  let Q : Finset (Board 4) := {((0 : Fin 4), (1 : Fin 4)), (1, 3), (2, 0), (3, 2)}
  have hQ : IsNQueensConfig 4 Q := by
    rw [isNQueensConfig_iff]
    refine ⟨?_, by decide⟩
    rw [isPartialNQueens_iff]
    intro p hp q hq hne
    have : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ShareNonToroidalLine p q := by decide
    exact this p hp q hq hne
  rw [queenCount_def]
  exact Fintype.card_pos_iff.mpr ⟨⟨Q, hQ⟩⟩

/-! ### High-Probability Existence of Concentrated Absorbing Trajectories -/

private theorem eventually_good_trajs_bound :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n ≥ N₁,
      (enumCorrectionFactor n) ^ n * ((n : ℝ) / Real.exp 3) ^ n ≤ (queenCount n : ℝ) := by
  obtain ⟨N_conc, hconc⟩ := prop_dynamic_concentration
  obtain ⟨c_abs, hc_abs, N_abs, habs⟩ := lem_an_abundance_of_absorbers_exp
  obtain ⟨N_beta, hbeta⟩ := eventually_ten_mul_sub_rgaHorizon_le_beta
  have hlim1 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100)))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop)
  have hlim2 : Tendsto (fun n : ℕ => Real.exp (-c_abs * (n : ℝ))) atTop (nhds 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc_abs)
  have hlim_sum :
      Tendsto (fun n : ℕ =>
        Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100))) + Real.exp (-c_abs * (n : ℝ))) atTop (nhds 0) := by
    simpa using hlim1.add hlim2
  obtain ⟨N_half, hhalf⟩ :=
    eventually_atTop.mp (hlim_sum.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N₁ : ℕ := max 2 (max (max N_conc N_abs) (max N_beta N_half))
  refine ⟨N₁, le_max_left _ _, fun n hn => ?_⟩
  classical
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_rest := (le_max_right 2 _).trans hn
  have hn_conc : N_conc ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn_rest)
  have hn_abs : N_abs ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn_rest)
  have hn_beta : N_beta ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn_rest)
  have hn_half : N_half ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn_rest)
  let T := rgaHorizon n
  let G : Finset (RGATraj n T) := Finset.univ.filter fun ω =>
    IsConcentratedRGATraj ω ∧ IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω T)
  have hG : ∀ ω ∈ G, IsConcentratedRGATraj ω ∧
      IsAbsorbing n (10 * ((n - T : ℕ) : ℝ)) (rgaBoard ω T) := by
    intro ω hω
    obtain ⟨hω_conc, hω_abs⟩ := (Finset.mem_filter.mp hω).2
    refine ⟨hω_conc, ?_⟩
    rw [isAbsorbing_iff] at hω_abs ⊢
    intro rc
    exact (hbeta n hn_beta).trans (hω_abs rc)
  have hprob : (1 / 2 : ℝ) ≤ (rgaMeasure n T).real (G : Set (RGATraj n T)) := by
    have _ := discreteMeasurableSpace_rgaTraj n T
    have hcompl :
        (rgaMeasure n T).real (G : Set (RGATraj n T)) =
          1 - (rgaMeasure n T).real (G : Set (RGATraj n T))ᶜ := by
      have h1 := probReal_compl_eq_one_sub (μ := rgaMeasure n T)
        (s := (G : Set (RGATraj n T))) MeasurableSet.of_discrete
      linarith
    have hsub : (G : Set (RGATraj n T))ᶜ ⊆
        {ω | ¬IsConcentratedRGATraj ω} ∪
          {ω | ¬IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω T)} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Finset.mem_coe, G, Finset.mem_filter, Finset.mem_univ,
        true_and, not_and_or] at hω
      exact hω
    have hbad : (rgaMeasure n T).real (G : Set (RGATraj n T))ᶜ ≤ 1 / 2 := by
      calc (rgaMeasure n T).real (G : Set (RGATraj n T))ᶜ
          ≤ (rgaMeasure n T).real ({ω | ¬IsConcentratedRGATraj ω} ∪
              {ω | ¬IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω T)}) :=
            measureReal_mono hsub
        _ ≤ (rgaMeasure n T).real {ω | ¬IsConcentratedRGATraj ω} +
              (rgaMeasure n T).real {ω | ¬IsAbsorbing n (safeAbsorberBeta * n) (rgaBoard ω T)} :=
            measureReal_union_le _ _
        _ ≤ Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 100))) + Real.exp (-c_abs * (n : ℝ)) :=
            add_le_add (hconc n hn_conc) (habs n hn_abs)
        _ ≤ 1 / 2 := hhalf n hn_half
    linarith
  have hbound := queenCount_ge_of_good_trajs hn2 G hG hprob
  rwa [enumCorrectionFactor_pow_eq hn2]

/-! ### Theorem 1.1 (`thm:main`) and Asymptotic Corollaries -/

/-- Theorem `` (`torus.tex:147-152`): there exists a sequence $o(n) \to 0$ such
that for every natural number $n$,
$\mathcal{Q}(n) \ge ((1 - o(n)) n / e^3)^n$. -/
theorem thm_main :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ n : ℕ, (((1 - o n) * (n : ℝ)) / Real.exp 3) ^ n ≤ (queenCount n : ℝ) := by
  obtain ⟨N₁, _, hN₁⟩ := eventually_good_trajs_bound
  refine ⟨fun n => if n < N₁ then 1 else 1 - enumCorrectionFactor n, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => 1 - enumCorrectionFactor n) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_enumCorrectionFactor_one
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N₁] with n hn
    simp [not_lt.mpr hn]
  · intro n
    by_cases hlt : n < N₁
    · simp only [hlt, ↓reduceIte, sub_self, zero_mul, zero_div]
      cases n with
      | zero => simp [queenCount_zero]
      | succ m =>
        rw [zero_pow (Nat.succ_ne_zero m)]
        exact Nat.cast_nonneg _
    · have hge : N₁ ≤ n := le_of_not_gt hlt
      simp only [hlt, ↓reduceIte, sub_sub_cancel]
      calc (enumCorrectionFactor n * (n : ℝ) / Real.exp 3) ^ n
          = (enumCorrectionFactor n) ^ n * ((n : ℝ) / Real.exp 3) ^ n := by
            rw [mul_div_assoc, mul_pow]
        _ ≤ (queenCount n : ℝ) := hN₁ n hge

/-- Eventual $\varepsilon$-form of Theorem `` (`torus.tex:147-152`): for every
$\varepsilon \in (0, 1]$, all sufficiently large $n$ satisfy
$\mathcal{Q}(n) \ge ((1 - \varepsilon) n / e^3)^n$. -/
theorem thm_main_eventually {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (((1 - ε) * (n : ℝ)) / Real.exp 3) ^ n ≤ (queenCount n : ℝ) := by
  obtain ⟨N₁, _, hN₁⟩ := eventually_good_trajs_bound
  have hev : ∀ᶠ n : ℕ in atTop, 1 - ε ≤ enumCorrectionFactor n :=
    tendsto_enumCorrectionFactor_one.eventually (Ici_mem_nhds (by linarith))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  have hpow : (1 - ε) ^ n ≤ (enumCorrectionFactor n) ^ n :=
    pow_le_pow_left₀ (by linarith) (hN₂ n hn2) n
  calc (((1 - ε) * (n : ℝ)) / Real.exp 3) ^ n
      = (1 - ε) ^ n * ((n : ℝ) / Real.exp 3) ^ n := by rw [mul_div_assoc, mul_pow]
    _ ≤ (enumCorrectionFactor n) ^ n * ((n : ℝ) / Real.exp 3) ^ n :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ (queenCount n : ℝ) := hN₁ n hn1

/-- Strong form of the Rivin--Vardi--Zimmerman conjecture (`torus.tex:154-157`):
$\lim_{n \to \infty} \frac{\log \mathcal{Q}(n)}{n \log n} = 1$. -/
theorem cor_rivin_vardi_zimmerman :
    Tendsto (fun n : ℕ => Real.log (queenCount n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (nhds 1) := by
  obtain ⟨N₀, hN₀⟩ := thm_main_eventually (ε := 1 / 2) (by norm_num) (by norm_num)
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlower_lim :
      Tendsto (fun n : ℕ => 1 - Real.log (2 * Real.exp 3) / Real.log (n : ℝ)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun n : ℕ => Real.log (2 * Real.exp 3) / Real.log (n : ℝ))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 2 N₀)] with n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hn0 : N₀ ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hbase_pos : 0 < ((1 - (1 / 2 : ℝ)) * (n : ℝ)) / Real.exp 3 := by positivity
    have hq_lb := hN₀ n hn0
    have hq_pos : 0 < (queenCount n : ℝ) := lt_of_lt_of_le (pow_pos hbase_pos n) hq_lb
    have hlog_lb :
        (n : ℝ) * (Real.log (n : ℝ) - Real.log (2 * Real.exp 3)) ≤ Real.log (queenCount n : ℝ) := by
      have h1 : Real.log ((((1 - (1 / 2 : ℝ)) * (n : ℝ)) / Real.exp 3) ^ n) ≤
          Real.log (queenCount n : ℝ) :=
        Real.log_le_log (pow_pos hbase_pos n) hq_lb
      rw [Real.log_pow] at h1
      have hrew : ((1 - (1 / 2 : ℝ)) * (n : ℝ)) / Real.exp 3 = (n : ℝ) / (2 * Real.exp 3) := by
        ring
      rw [hrew, Real.log_div hn_pos.ne' (by positivity)] at h1
      exact h1
    have hdiv_le :
        ((n : ℝ) * (Real.log (n : ℝ) - Real.log (2 * Real.exp 3))) / ((n : ℝ) * Real.log (n : ℝ)) ≤
          Real.log (queenCount n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_right hlog_lb (by positivity)
    have hsimp :
        ((n : ℝ) * (Real.log (n : ℝ) - Real.log (2 * Real.exp 3))) / ((n : ℝ) * Real.log (n : ℝ)) =
          1 - Real.log (2 * Real.exp 3) / Real.log (n : ℝ) := by
      field_simp [hn_pos.ne', hlogn_pos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop (max 2 N₀)] with n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hn0 : N₀ ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hbase_pos : 0 < ((1 - (1 / 2 : ℝ)) * (n : ℝ)) / Real.exp 3 := by positivity
    have hq_pos : 0 < (queenCount n : ℝ) := lt_of_lt_of_le (pow_pos hbase_pos n) (hN₀ n hn0)
    have hq_le : (queenCount n : ℝ) ≤ (n : ℝ) ^ n := by
      have h1 : queenCount n ≤ n ^ n :=
        (queenCount_le_factorial n).trans (Nat.factorial_le_pow n)
      exact_mod_cast h1
    have hlog_ub : Real.log (queenCount n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have h := Real.log_le_log hq_pos hq_le
      rwa [Real.log_pow] at h
    exact (div_le_one (by positivity)).mpr hlog_ub

/-- Concluding-remark lower bound (`torus.tex:647`): for every $\varepsilon > 0$, all sufficiently
large $n$ satisfy $\mathcal{Q}(n)^{1/n} / n \ge e^{-3} - \varepsilon$. -/
theorem cor_root_ratio_eventually_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Real.exp (-3) - ε ≤ ((queenCount n : ℝ) ^ ((1 : ℝ) / n)) / (n : ℝ) := by
  let δ : ℝ := min 1 (ε * Real.exp 3)
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  obtain ⟨N₀, hN₀⟩ := thm_main_eventually hδ0 hδ1
  refine ⟨max 1 N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : N₀ ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbase_nonneg : 0 ≤ ((1 - δ) * (n : ℝ)) / Real.exp 3 := by
    exact div_nonneg (mul_nonneg (by linarith) hn_pos.le) (Real.exp_pos 3).le
  have hroot : ((1 - δ) * (n : ℝ)) / Real.exp 3 ≤ (queenCount n : ℝ) ^ ((1 : ℝ) / n) := by
    have hpow := Real.rpow_le_rpow (pow_nonneg hbase_nonneg n) (hN₀ n hn0)
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / n)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg,
      mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hdiv : (1 - δ) / Real.exp 3 ≤ ((queenCount n : ℝ) ^ ((1 : ℝ) / n)) / (n : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hroot hn_pos.le
    have h2 : (((1 - δ) * (n : ℝ)) / Real.exp 3) / (n : ℝ) = (1 - δ) / Real.exp 3 := by
      field_simp [hn_pos.ne']
    linarith
  have hδ_le : δ ≤ ε * Real.exp 3 := min_le_right _ _
  have htarget : Real.exp (-3) - ε ≤ (1 - δ) / Real.exp 3 := by
    rw [Real.exp_neg, le_div_iff₀ (Real.exp_pos 3), sub_mul, inv_mul_cancel₀ (Real.exp_pos 3).ne']
    linarith
  exact htarget.trans hdiv

/-- Concluding-remark `liminf` form (`torus.tex:647`):
$\liminf_{n \to \infty} \frac{\mathcal{Q}(n)^{1/n}}{n} \ge e^{-3}$. -/
theorem cor_liminf_root_ratio_ge :
    Real.exp (-3) ≤
      liminf (fun n : ℕ => ((queenCount n : ℝ) ^ ((1 : ℝ) / n)) / (n : ℝ)) atTop := by
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ => ((queenCount n : ℝ) ^ ((1 : ℝ) / n)) / (n : ℝ)) := by
    refine ⟨1, ?_⟩
    intro b hb
    obtain ⟨N, hN⟩ := eventually_atTop.mp hb
    have hle1 : ((queenCount (max 1 N) : ℝ) ^ ((1 : ℝ) / (max 1 N : ℕ))) /
        ((max 1 N : ℕ) : ℝ) ≤ 1 := by
      set m := max 1 N
      have hm1 : 1 ≤ m := le_max_left _ _
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hq_le : (queenCount m : ℝ) ≤ (m : ℝ) ^ m := by
        exact_mod_cast (queenCount_le_factorial m).trans (Nat.factorial_le_pow m)
      have hroot : (queenCount m : ℝ) ^ ((1 : ℝ) / m) ≤ (m : ℝ) := by
        have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hq_le
          (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
          mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h
        exact h
      exact (div_le_one hm_pos).mpr hroot
    exact (hN (max 1 N) (le_max_right _ _)).trans hle1
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  refine le_liminf_of_le hcobdd ?_
  obtain ⟨N₀, hN₀⟩ := cor_root_ratio_eventually_ge (sub_pos.mpr hb)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  linarith [hN₀ n hn]

end Papers.arxiv_2105_11431
