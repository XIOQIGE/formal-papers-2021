module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, "On
   Two-Pass Streaming Algorithms for Maximum Bipartite Matching", arXiv:2107.07841,
   https://arxiv.org/abs/2107.07841. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Moments.Azuma

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability Tools: Wald's Inequality, Azuma-Hoeffding, and Self-Bounding Concentration

Probabilistic lemmas from Section 2 (`lem:walds_eq`) and Appendix A (`lem:Azuma-Hoeffding`) of
Christian Konrad and Kheeran K. Naidu, *On Two-Pass Streaming Algorithms for Maximum Bipartite
Matching* (`arXiv:2107.07841`), together with the Boucheron–Lugosi–Massart lower-tail
concentration inequality for `(1, 0)`-self-bounding functions on finite Boolean product spaces
used to establish Lemma `lem:main_highp` unconditionally.

## Main results

- `walds_inequality`, `walds_inequality_of_condExp`, `walds_inequality_pmf`: Lemma 3
  (`lem:walds_eq`, main.tex:249–254).
- `azuma_hoeffding`: Azuma-Hoeffding's Inequality (`lem:Azuma-Hoeffding`, main.tex:643–646),
  derived from `TauCeti.Probability.Moments.Azuma`.
- `selfBounding_lower_tail`: lower-tail exponential concentration
  `Pr[Z ≤ E[Z] - t] ≤ exp (-t² / (2 E[Z]))` for `(1, 0)`-self-bounding functions on finite
  product PMFs.
-/

public section

namespace Papers.arxiv_2107_07841

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

/-! ### 1. Wald's Inequality (Lemma 3, `lem:walds_eq`) -/

section WaldsInequality

/-- **Lemma 3 (`lem:walds_eq`, main.tex:249–254)**: Wald's inequality for a sequence of
nonnegative measurable random variables `X₁, X₂, …` and a stopping time `T` with finite
expectation, under the stopping-time expectation bound
`∫_{T ≥ i} X_i dμ ≤ τ · μ(T ≥ i)` for every `i ≥ 1`. -/
theorem walds_inequality {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {T : Ω → WithTop ℕ} {τ : ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω)
    (hT_meas : ∀ n : ℕ, MeasurableSet {ω | (n : WithTop ℕ) ≤ T ω})
    (hT_fin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hT_int : Integrable (fun ω => (((T ω).untopD 0 : ℕ) : ℝ)) μ)
    (hτ : 0 ≤ τ)
    (hbound : ∀ i : ℕ, 1 ≤ i →
      ∫⁻ ω in {ω | (i : WithTop ℕ) ≤ T ω}, ENNReal.ofReal (X i ω) ∂μ ≤
        ENNReal.ofReal τ * μ {ω | (i : WithTop ℕ) ≤ T ω}) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.Icc 1 ((T ω).untopD 0), X i ω) ∂μ ≤
      ENNReal.ofReal τ * ∫⁻ ω, ENNReal.ofReal (((T ω).untopD 0 : ℕ) : ℝ) ∂μ := by
  have hsum_eq : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (∑ i ∈ Finset.Icc 1 ((T ω).untopD 0), X i ω) =
        ∑' k : ℕ, ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω'}.indicator
          (fun ω' => ENNReal.ofReal (X (k + 1) ω')) ω) := by
    filter_upwards [hT_fin] with ω hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω
    have huntop : (T ω).untopD 0 = n := by rw [← hn]; rfl
    rw [huntop, ENNReal.ofReal_sum_of_nonneg (fun i _ => hX_nonneg i ω)]
    rw [tsum_eq_sum (s := Finset.range n)]
    · symm
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ h; omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        have hle : ω ∈ {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω'} := by
          simp only [Set.mem_ofPred_eq, ← hn]
          exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
        exact Set.indicator_of_mem hle _
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      have hlt : ω ∉ {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω'} := by
        simp only [Set.mem_ofPred_eq, ← hn]
        exact mt Nat.cast_le.mp (Nat.not_le.mpr (Nat.lt_succ_of_le hk))
      exact Set.indicator_of_notMem hlt _
  have hT_eq : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (((T ω).untopD 0 : ℕ) : ℝ) =
        ∑' k : ℕ, ({ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
    filter_upwards [hT_fin] with ω hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω
    have huntop : (T ω).untopD 0 = n := by rw [← hn]; rfl
    rw [huntop, ENNReal.ofReal_natCast]
    rw [tsum_eq_sum (s := Finset.range n)]
    · have : ∑ k ∈ Finset.range n,
          {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω'}.indicator (fun _ => (1 : ℝ≥0∞)) ω =
          ∑ _k ∈ Finset.range n, (1 : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : ω ∈ {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω'} := by
          simp only [Set.mem_ofPred_eq, ← hn]
          exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
        exact Set.indicator_of_mem hle _
      rw [this]
      simp
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      have hlt : ω ∉ {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω'} := by
        simp only [Set.mem_ofPred_eq, ← hn]
        exact mt Nat.cast_le.mp (Nat.not_le.mpr (Nat.lt_succ_of_le hk))
      exact Set.indicator_of_notMem hlt _
  have _ := hT_int
  have _ := hτ
  rw [lintegral_congr_ae hsum_eq, lintegral_congr_ae hT_eq]
  rw [lintegral_tsum
    (fun k => ((hX_meas (k + 1)).ennreal_ofReal.indicator (hT_meas (k + 1))).aemeasurable)]
  rw [lintegral_tsum (fun k => (measurable_const.indicator (hT_meas (k + 1))).aemeasurable)]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum (fun k => ?_)
  rw [lintegral_indicator (hT_meas (k + 1)), lintegral_indicator (hT_meas (k + 1)),
    setLIntegral_one]
  exact hbound (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- Real-valued Bochner integral form of **Lemma 3 (`lem:walds_eq`)** under conditional
expectation bounds `μ[X i | ℱ (i - 1)] ≤ τ` on `{T ≥ i}` for a filtration `ℱ` and stopping time
`T`. -/
theorem walds_inequality_of_condExp {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {T : Ω → WithTop ℕ} {τ : ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_nonneg : ∀ i ω, 0 ≤ X i ω)
    (hX_int : ∀ i, Integrable (X i) μ)
    (hT_stop : IsStoppingTime ℱ T)
    (hT_fin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hT_int : Integrable (fun ω => (((T ω).untopD 0 : ℕ) : ℝ)) μ)
    (hτ : 0 ≤ τ)
    (hcond : ∀ i : ℕ, 1 ≤ i →
      μ[X i | ℱ (i - 1)] ≤ᵐ[μ.restrict {ω | (i : WithTop ℕ) ≤ T ω}] fun _ => τ) :
    ∫ ω, (∑ i ∈ Finset.Icc 1 ((T ω).untopD 0), X i ω) ∂μ ≤
      τ * ∫ ω, (((T ω).untopD 0 : ℕ) : ℝ) ∂μ := by
  have hT_meas_le : ∀ n : ℕ, MeasurableSet[ℱ n] {ω | T ω ≤ (n : WithTop ℕ)} :=
    fun n => hT_stop n
  have hT_meas_ge : ∀ i : ℕ, 1 ≤ i →
      MeasurableSet[ℱ (i - 1)] {ω | (i : WithTop ℕ) ≤ T ω} := by
    intro i hi
    have heq : {ω | (i : WithTop ℕ) ≤ T ω} = {ω | T ω ≤ ((i - 1 : ℕ) : WithTop ℕ)}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      cases h : T ω with
      | top => simp
      | coe k =>
        change ((i : ℕ) : WithTop ℕ) ≤ ((k : ℕ) : WithTop ℕ) ↔
          ¬((k : ℕ) : WithTop ℕ) ≤ ((i - 1 : ℕ) : WithTop ℕ)
        simp only [Nat.cast_le]
        omega
    rw [heq]
    exact (hT_meas_le (i - 1)).compl
  have hT_meas : ∀ n : ℕ, MeasurableSet {ω | (n : WithTop ℕ) ≤ T ω} := by
    intro n
    rcases n with _ | n
    · have huniv : {ω | ((0 : ℕ) : WithTop ℕ) ≤ T ω} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        cases h : T ω with
        | top => exact le_top
        | coe k => exact WithTop.coe_le_coe.mpr (Nat.zero_le k)
      rw [huniv]
      exact MeasurableSet.univ
    · exact ℱ.le n _ (hT_meas_ge (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
  have hbound : ∀ i : ℕ, 1 ≤ i →
      ∫⁻ ω in {ω | (i : WithTop ℕ) ≤ T ω}, ENNReal.ofReal (X i ω) ∂μ ≤
        ENNReal.ofReal τ * μ {ω | (i : WithTop ℕ) ≤ T ω} := by
    intro i hi
    let s := {ω | (i : WithTop ℕ) ≤ T ω}
    have hs_F : MeasurableSet[ℱ (i - 1)] s := hT_meas_ge i hi
    have h1 : ∫ ω in s, X i ω ∂μ = ∫ ω in s, μ[X i | ℱ (i - 1)] ω ∂μ :=
      (setIntegral_condExp (ℱ.le (i - 1)) (hX_int i) hs_F).symm
    have h2 : ∫ ω in s, μ[X i | ℱ (i - 1)] ω ∂μ ≤ ∫ _ω in s, τ ∂μ :=
      integral_mono_ae (integrable_condExp.integrableOn) (integrableOn_const) (hcond i hi)
    have h3 : ∫ _ω in s, τ ∂μ = τ * μ.real s := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hle_real : ∫ ω in s, X i ω ∂μ ≤ τ * μ.real s := by linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hX_int i).integrableOn
      (ae_of_all _ fun ω => hX_nonneg i ω)]
    calc ENNReal.ofReal (∫ ω in s, X i ω ∂μ)
        ≤ ENNReal.ofReal (τ * μ.real s) := ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal τ * ENNReal.ofReal (μ.real s) := ENNReal.ofReal_mul hτ
      _ = ENNReal.ofReal τ * μ s := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ s)]
  have hlin := walds_inequality hX_meas hX_nonneg hT_meas hT_fin hT_int hτ hbound
  have hT_nn : ∀ ω, 0 ≤ (((T ω).untopD 0 : ℕ) : ℝ) := fun ω => Nat.cast_nonneg _
  have hsum_nn : ∀ ω, 0 ≤ ∑ i ∈ Finset.Icc 1 ((T ω).untopD 0), X i ω :=
    fun ω => Finset.sum_nonneg fun i _ => hX_nonneg i ω
  have hT_eq_lin :
      ENNReal.ofReal (∫ ω, (((T ω).untopD 0 : ℕ) : ℝ) ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (((T ω).untopD 0 : ℕ) : ℝ) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hT_int (ae_of_all _ hT_nn)
  have hsum_meas : Measurable (fun ω => ∑ i ∈ Finset.Icc 1 ((T ω).untopD 0), X i ω) := by
    have hT_untop_meas : Measurable (fun ω => (T ω).untopD 0) := by
      intro s _
      rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion (Set.to_countable s) fun k _ => ?_
      rcases k with _ | k
      · have : (fun ω => (T ω).untopD 0) ⁻¹' {0} =
            {ω | T ω ≤ (0 : WithTop ℕ)} ∪ (⋂ n : ℕ, {ω | (n : WithTop ℕ) ≤ T ω}) := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
            Set.mem_iInter]
          cases h : T ω with
          | top =>
            simp only [WithTop.untopD_top, le_top, implies_true, or_true]
          | coe m =>
            change m = 0 ↔ ((m : ℕ) : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ) ∨
              ∀ n : ℕ, ((n : ℕ) : WithTop ℕ) ≤ ((m : ℕ) : WithTop ℕ)
            simp only [Nat.cast_le]
            constructor
            · intro hm; left; omega
            · rintro (hm | hall)
              · omega
              · have := hall (m + 1); omega
        rw [this]
        exact (ℱ.le 0 _ (hT_meas_le 0)).union (MeasurableSet.iInter hT_meas)
      · have : (fun ω => (T ω).untopD 0) ⁻¹' {k + 1} =
            {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω} ∩ {ω | T ω ≤ ((k + 1 : ℕ) : WithTop ℕ)} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
          cases h : T ω with
          | top =>
            simp
          | coe m =>
            change m = k + 1 ↔ ((k + 1 : ℕ) : WithTop ℕ) ≤ ((m : ℕ) : WithTop ℕ) ∧
              ((m : ℕ) : WithTop ℕ) ≤ ((k + 1 : ℕ) : WithTop ℕ)
            simp only [Nat.cast_le]
            omega
        rw [this]
        exact (hT_meas (k + 1)).inter (ℱ.le (k + 1) _ (hT_meas_le (k + 1)))
    have hpair : Measurable (fun p : ℕ × Ω => ∑ i ∈ Finset.Icc 1 p.1, X i p.2) :=
      measurable_from_prod_countable_right fun n => by
        simpa using Finset.measurable_sum (Finset.Icc 1 n) fun i _ => hX_meas i
    exact hpair.comp (hT_untop_meas.prodMk measurable_id)
  have hsum_int : Integrable (fun ω => ∑ i ∈ Finset.Icc 1 ((T ω).untopD 0), X i ω) μ := by
    refine ⟨hsum_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∫⁻ ω, ‖∑ i ∈ Finset.Icc 1 ((T ω).untopD 0), X i ω‖ₑ ∂μ =
        ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.Icc 1 ((T ω).untopD 0), X i ω) ∂μ := by
      refine lintegral_congr fun ω => ?_
      rw [Real.eNorm_eq_ofReal (hsum_nn ω)]
    rw [h1]
    refine lt_of_le_of_lt hlin ?_
    rw [← hT_eq_lin]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hsum_int (ae_of_all _ hsum_nn), ← hT_eq_lin,
    ← ENNReal.ofReal_mul hτ] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hτ (integral_nonneg hT_nn))).mp hlin

/-- Finite-`PMF` version of **Lemma 3 (`lem:walds_eq`)** used directly in the analysis of
`Greedy_d` on finite bipartite graphs. -/
theorem walds_inequality_pmf {Ω : Type*} [Fintype Ω] (P : PMF Ω) (X : ℕ → Ω → ℝ) (T : Ω → ℕ)
    {N : ℕ} {τ : ℝ} (hTN : ∀ ω, T ω ≤ N)
    (hbound : ∀ i < N,
      (∑ ω, if i < T ω then (P ω).toReal * X i ω else 0) ≤
        τ * ∑ ω, if i < T ω then (P ω).toReal else 0) :
    (∑ ω, (P ω).toReal * ∑ i ∈ Finset.range (T ω), X i ω) ≤
      τ * ∑ ω, (P ω).toReal * (T ω : ℝ) := by
  have hL : (∑ ω, (P ω).toReal * ∑ i ∈ Finset.range (T ω), X i ω) =
      ∑ i ∈ Finset.range N, ∑ ω, if i < T ω then (P ω).toReal * X i ω else 0 := by
    calc (∑ ω, (P ω).toReal * ∑ i ∈ Finset.range (T ω), X i ω)
        = ∑ ω, ∑ i ∈ Finset.range (T ω), (P ω).toReal * X i ω := by
            refine Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
      _ = ∑ ω, ∑ i ∈ Finset.range N, if i < T ω then (P ω).toReal * X i ω else 0 := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i
            simp only [Finset.mem_range, Finset.mem_filter]
            exact ⟨fun h => ⟨lt_of_lt_of_le h (hTN ω), h⟩, fun h => h.2⟩
      _ = ∑ i ∈ Finset.range N, ∑ ω, if i < T ω then (P ω).toReal * X i ω else 0 :=
            Finset.sum_comm
  have hR : (∑ ω, (P ω).toReal * (T ω : ℝ)) =
      ∑ i ∈ Finset.range N, ∑ ω, if i < T ω then (P ω).toReal else 0 := by
    calc (∑ ω, (P ω).toReal * (T ω : ℝ))
        = ∑ ω, ∑ _i ∈ Finset.range (T ω), (P ω).toReal := by
            refine Finset.sum_congr rfl fun ω _ => by simp [mul_comm]
      _ = ∑ ω, ∑ i ∈ Finset.range N, if i < T ω then (P ω).toReal else 0 := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i
            simp only [Finset.mem_range, Finset.mem_filter]
            exact ⟨fun h => ⟨lt_of_lt_of_le h (hTN ω), h⟩, fun h => h.2⟩
      _ = ∑ i ∈ Finset.range N, ∑ ω, if i < T ω then (P ω).toReal else 0 :=
            Finset.sum_comm
  rw [hL, hR, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hbound i (Finset.mem_range.mp hi)

end WaldsInequality

/-! ### 2. Azuma-Hoeffding's Inequality (Appendix A, `lem:Azuma-Hoeffding`) -/

section AzumaHoeffding

/-- **Lemma (`lem:Azuma-Hoeffding`, main.tex:643–646)**: Azuma-Hoeffding's inequality for a
discrete-time martingale `Z₀, Z₁, …` with almost-surely bounded differences
`|Z_{k+1} - Z_k| ≤ c_k`, proved via `TauCeti.Probability.Moments.Azuma`. -/
theorem azuma_hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {c : ℕ → ℝ≥0}
    (hM : Martingale Z ℱ μ) (t : ℕ)
    (hdiff : ∀ k < t, ∀ᵐ ω ∂μ, |Z (k + 1) ω - Z k ω| ≤ (c k : ℝ))
    {lam : ℝ} (hlam : 0 < lam) :
    μ.real {ω | lam ≤ |Z t ω - Z 0 ω|} ≤
      2 * Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range t, (c k : ℝ) ^ 2)) := by
  let Y : ℕ → Ω → ℝ := fun i =>
    match i with
    | 0 => fun _ => 0
    | k + 1 => fun ω => Z (k + 1) ω - Z k ω
  let b : ℕ → ℝ≥0 := fun i =>
    match i with
    | 0 => 0
    | k + 1 => c k
  have h_adapted : StronglyAdapted ℱ Y := by
    intro i
    cases i with
    | zero => exact stronglyMeasurable_const
    | succ k => exact (hM.1 (k + 1)).sub ((hM.1 k).mono (ℱ.mono (Nat.le_succ k)))
  have hbound : ∀ i < t + 1, ∀ᵐ ω ∂μ, |Y i ω| ≤ (b i : ℝ) := by
    intro i hi
    cases i with
    | zero => exact ae_of_all _ fun _ => by simp [Y, b]
    | succ k => exact hdiff k (Nat.lt_of_succ_lt_succ hi)
  have hmean0 : ∫ ω, Y 0 ω ∂μ = 0 := by simp [Y]
  have hmean : ∀ i < (t + 1) - 1, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0 := by
    intro i _
    have hsub : μ[fun ω => Z (i + 1) ω - Z i ω | ℱ i] =ᵐ[μ]
        μ[Z (i + 1) | ℱ i] - μ[Z i | ℱ i] :=
      condExp_sub (hM.integrable (i + 1)) (hM.integrable i) (ℱ i)
    have hcond1 : μ[Z (i + 1) | ℱ i] =ᵐ[μ] Z i := hM.2 i (i + 1) (Nat.le_succ i)
    have hcond2 : μ[Z i | ℱ i] =ᵐ[μ] Z i :=
      Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le i) (hM.1 i) (hM.integrable i))
    filter_upwards [hsub, hcond1, hcond2] with ω h1 h2 h3
    simp only [Y, Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    linarith
  have hAz :=
    TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
      h_adapted (t + 1) hbound hmean0 hmean hlam.le
  have hsumY : ∀ ω, ∑ i ∈ Finset.range (t + 1), Y i ω = Z t ω - Z 0 ω := by
    intro ω
    rw [Finset.sum_range_succ']
    simp only [Y, add_zero]
    exact Finset.sum_range_sub (fun k => Z k ω) t
  have hsumb : ∑ i ∈ Finset.range (t + 1), (b i : ℝ) ^ 2 =
      ∑ k ∈ Finset.range t, (c k : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp [b]
  simpa only [hsumY, hsumb] using hAz

end AzumaHoeffding

/-! ### 3. Boucheron–Lugosi–Massart Lower Tail for `(1, 0)`-Self-Bounding Functions -/

section SelfBounding

open Cslib.Probability.PMF

/-- Finite-space expectation `E_μ[f] = ∑ x, (μ x).toReal * f x`. -/
@[expose]
noncomputable def pmfExpect {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x, (μ x).toReal * f x

/-- Finite-space entropy functional `Ent_μ(g) = E_μ[g log g] - E_μ[g] log E_μ[g]`. -/
@[expose]
noncomputable def pmfEntropy {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ) : ℝ :=
  pmfExpect μ (fun x => g x * Real.log (g x)) -
    pmfExpect μ g * Real.log (pmfExpect μ g)

private theorem sum_toReal_pmf {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ x, (μ x).toReal = 1 :=
  Cslib.Probability.PMF.sum_toReal μ

private theorem pmfExpect_pos {α : Type*} [Fintype α] (μ : PMF α) {g : α → ℝ}
    (hg : ∀ x, 0 < g x) : 0 < pmfExpect μ g := by
  have h1 : ∑ x, (μ x).toReal = 1 := sum_toReal_pmf μ
  have hex : ∃ x, 0 < (μ x).toReal := by
    by_contra hall
    push Not at hall
    have hle : ∑ x, (μ x).toReal ≤ 0 := Finset.sum_nonpos fun x _ => hall x
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  exact Finset.sum_pos' (fun x _ => mul_nonneg ENNReal.toReal_nonneg (hg x).le)
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hg x₀)⟩

private theorem u_log_u_ge {u : ℝ} (hu : 0 < u) : 0 ≤ u * Real.log u - u + 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at h
  have hmul := mul_le_mul_of_nonneg_left h hu.le
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one] at hmul
  linarith

private theorem pmfEntropy_le_variational {α : Type*} [Fintype α] (μ : PMF α) {g : α → ℝ}
    (hg : ∀ x, 0 < g x) {c : ℝ} (hc : 0 < c) :
    pmfEntropy μ g ≤ pmfExpect μ (fun x => g x * Real.log (g x / c) - g x + c) := by
  have hE : 0 < pmfExpect μ g := pmfExpect_pos μ hg
  have hsum1 : ∑ x, (μ x).toReal = 1 := sum_toReal_pmf μ
  have hexp : pmfExpect μ (fun x => g x * Real.log (g x / c) - g x + c) =
      pmfExpect μ (fun x => g x * Real.log (g x)) - pmfExpect μ g * Real.log c -
        pmfExpect μ g + c := by
    simp only [pmfExpect]
    have hterm : ∀ x, (μ x).toReal * (g x * Real.log (g x / c) - g x + c) =
        (μ x).toReal * (g x * Real.log (g x)) -
          (μ x).toReal * g x * Real.log c - (μ x).toReal * g x + (μ x).toReal * c := by
      intro x
      rw [Real.log_div (hg x).ne' hc.ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1,
      one_mul]
  rw [hexp, pmfEntropy]
  have hdiff : 0 ≤ c * ((pmfExpect μ g / c) * Real.log (pmfExpect μ g / c) -
      (pmfExpect μ g / c) + 1) :=
    mul_nonneg hc.le (u_log_u_ge (div_pos hE hc))
  rw [Real.log_div hE.ne' hc.ne'] at hdiff
  have hsimp : c * ((pmfExpect μ g / c) * (Real.log (pmfExpect μ g) - Real.log c) -
      pmfExpect μ g / c + 1) =
      pmfExpect μ g * Real.log (pmfExpect μ g) - pmfExpect μ g * Real.log c -
        pmfExpect μ g + c := by
    field_simp
  linarith

private theorem log_sum_inequality {β : Type*} [Fintype β] (w u v : β → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hu : ∀ y, 0 < u y) (hv : ∀ y, 0 < v y)
    (hwpos : 0 < ∑ y, w y) :
    (∑ y, w y * u y) * Real.log ((∑ y, w y * u y) / (∑ y, w y * v y)) ≤
      ∑ y, w y * u y * Real.log (u y / v y) := by
  have hex : ∃ y, 0 < w y := by
    by_contra hall
    push Not at hall
    have hle : ∑ y, w y ≤ 0 := Finset.sum_nonpos fun y _ => hall y
    linarith
  obtain ⟨y₀, hy₀⟩ := hex
  set U := ∑ y, w y * u y
  set V := ∑ y, w y * v y
  have hU : 0 < U := Finset.sum_pos' (fun y _ => mul_nonneg (hw y) (hu y).le)
    ⟨y₀, Finset.mem_univ y₀, mul_pos hy₀ (hu y₀)⟩
  have hV : 0 < V := Finset.sum_pos' (fun y _ => mul_nonneg (hw y) (hv y).le)
    ⟨y₀, Finset.mem_univ y₀, mul_pos hy₀ (hv y₀)⟩
  have hterm : ∀ y, 0 ≤ w y * u y * Real.log ((u y * V) / (v y * U)) -
      w y * u y + w y * v y * (U / V) := by
    intro y
    have hr : 0 < (u y * V) / (v y * U) := div_pos (mul_pos (hu y) hV) (mul_pos (hv y) hU)
    have hmul := mul_nonneg (mul_nonneg (mul_nonneg (hw y) (hv y).le) (div_pos hU hV).le)
      (u_log_u_ge hr)
    have hEq : w y * v y * (U / V) *
        ((u y * V) / (v y * U) * Real.log ((u y * V) / (v y * U)) -
          (u y * V) / (v y * U) + 1) =
        w y * u y * Real.log ((u y * V) / (v y * U)) - w y * u y + w y * v y * (U / V) := by
      have hv' : v y ≠ 0 := (hv y).ne'
      have hU' : U ≠ 0 := hU.ne'
      have hV' : V ≠ 0 := hV.ne'
      field_simp
    linarith
  have hsum : 0 ≤ ∑ y, (w y * u y * Real.log ((u y * V) / (v y * U)) -
      w y * u y + w y * v y * (U / V)) :=
    Finset.sum_nonneg fun y _ => hterm y
  have hrewrite : ∀ y, Real.log ((u y * V) / (v y * U)) =
      Real.log (u y / v y) - Real.log (U / V) := by
    intro y
    have hdiv : (u y * V) / (v y * U) = (u y / v y) / (U / V) := by
      have hv' : v y ≠ 0 := (hv y).ne'
      have hU' : U ≠ 0 := hU.ne'
      have hV' : V ≠ 0 := hV.ne'
      field_simp
    rw [hdiv, Real.log_div (div_pos (hu y) (hv y)).ne' (div_pos hU hV).ne']
  simp_rw [hrewrite, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    at hsum
  have hcancel : V * (U / V) = U := mul_div_cancel₀ U hV.ne'
  change 0 ≤ (∑ y, w y * u y * Real.log (u y / v y)) - U * Real.log (U / V) - U + V * (U / V)
    at hsum
  linarith

private theorem entropy_tensorization_pair {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : PMF α) (μ₂ : PMF β) (g : α → β → ℝ) (hg : ∀ x y, 0 < g x y) :
    pmfEntropy (μ₁.bind fun x => μ₂.map fun y => (x, y)) (fun p => g p.1 p.2) ≤
      pmfExpect μ₁ (fun x => pmfEntropy μ₂ (fun y => g x y)) +
        pmfExpect μ₂ (fun y => pmfEntropy μ₁ (fun x => g x y)) := by
  classical
  let μ := μ₁.bind fun x => μ₂.map fun y => (x, y)
  have hμ_apply : ∀ x y, (μ (x, y)).toReal = (μ₁ x).toReal * (μ₂ y).toReal := by
    intro x y
    have h1 : μ (x, y) = μ₁ x * μ₂ y := by
      simp only [μ, PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single x]
      · congr 1
        rw [tsum_eq_single y]
        · simp
        · intro y' hy'; simp [hy'.symm]
      · intro x' hx'
        rw [tsum_eq_zero_iff.mpr (fun _ => by simp [hx'.symm]), mul_zero]
    rw [h1, ENNReal.toReal_mul]
  have hExp : ∀ f : α × β → ℝ,
      pmfExpect μ f = ∑ x, (μ₁ x).toReal * ∑ y, (μ₂ y).toReal * f (x, y) := by
    intro f
    simp only [pmfExpect, Fintype.sum_prod_type, hμ_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  let h : α → ℝ := fun x => pmfExpect μ₂ (fun y => g x y)
  have hh_pos : ∀ x, 0 < h x := fun x => pmfExpect_pos μ₂ (fun y => hg x y)
  have hE_eq : pmfExpect μ (fun p => g p.1 p.2) = pmfExpect μ₁ h := by
    rw [hExp]
    rfl
  have hDecomp : pmfEntropy μ (fun p => g p.1 p.2) =
      pmfExpect μ₁ (fun x => pmfEntropy μ₂ (fun y => g x y)) + pmfEntropy μ₁ h := by
    simp only [pmfEntropy, hE_eq, hExp]
    simp only [pmfExpect, h]
    have h1 : ∑ x, (μ₁ x).toReal *
        ((∑ y, (μ₂ y).toReal * (g x y * Real.log (g x y))) -
          (∑ y, (μ₂ y).toReal * g x y) * Real.log (∑ y, (μ₂ y).toReal * g x y)) =
        (∑ x, (μ₁ x).toReal * ∑ y, (μ₂ y).toReal * (g x y * Real.log (g x y))) -
          ∑ x, (μ₁ x).toReal *
            ((∑ y, (μ₂ y).toReal * g x y) * Real.log (∑ y, (μ₂ y).toReal * g x y)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  rw [hDecomp]
  refine add_le_add le_rfl ?_
  have hlogsum : ∀ x, h x * Real.log (h x / pmfExpect μ₁ h) ≤
      ∑ y, (μ₂ y).toReal * g x y * Real.log (g x y / pmfExpect μ₁ (fun x' => g x' y)) := by
    intro x
    have hV : ∑ y, (μ₂ y).toReal * pmfExpect μ₁ (fun x' => g x' y) = pmfExpect μ₁ h := by
      simp only [pmfExpect, h]
      calc ∑ y, (μ₂ y).toReal * ∑ x', (μ₁ x').toReal * g x' y
          = ∑ y, ∑ x', (μ₂ y).toReal * ((μ₁ x').toReal * g x' y) :=
              Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
        _ = ∑ x', ∑ y, (μ₂ y).toReal * ((μ₁ x').toReal * g x' y) := Finset.sum_comm
        _ = ∑ x', (μ₁ x').toReal * ∑ y, (μ₂ y).toReal * g x' y := by
              refine Finset.sum_congr rfl fun x' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
    have hwpos : 0 < ∑ y, (μ₂ y).toReal := by rw [sum_toReal_pmf]; norm_num
    rw [← hV]
    exact log_sum_inequality (fun y => (μ₂ y).toReal) (fun y => g x y)
      (fun y => pmfExpect μ₁ (fun x' => g x' y))
      (fun _ => ENNReal.toReal_nonneg) (fun y => hg x y)
      (fun y => pmfExpect_pos μ₁ (fun x' => hg x' y)) hwpos
  have hL : pmfEntropy μ₁ h =
      ∑ x, (μ₁ x).toReal * (h x * Real.log (h x / pmfExpect μ₁ h)) := by
    have hEpos : 0 < ∑ x', (μ₁ x').toReal * h x' := pmfExpect_pos μ₁ hh_pos
    simp only [pmfEntropy, pmfExpect]
    have hterm : ∀ x, (μ₁ x).toReal * (h x * Real.log (h x / ∑ x', (μ₁ x').toReal * h x')) =
        (μ₁ x).toReal * (h x * Real.log (h x)) -
          ((μ₁ x).toReal * h x) * Real.log (∑ x', (μ₁ x').toReal * h x') := by
      intro x
      rw [Real.log_div (hh_pos x).ne' hEpos.ne']
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hR : pmfExpect μ₂ (fun y => pmfEntropy μ₁ (fun x => g x y)) =
      ∑ x, (μ₁ x).toReal *
        ∑ y, (μ₂ y).toReal * g x y * Real.log (g x y / pmfExpect μ₁ (fun x' => g x' y)) := by
    have hinner : ∀ y, pmfEntropy μ₁ (fun x => g x y) =
        ∑ x, (μ₁ x).toReal *
          (g x y * Real.log (g x y / pmfExpect μ₁ (fun x' => g x' y))) := by
      intro y
      have hEy : 0 < ∑ x', (μ₁ x').toReal * g x' y := pmfExpect_pos μ₁ (fun x' => hg x' y)
      simp only [pmfEntropy, pmfExpect]
      have hterm : ∀ x, (μ₁ x).toReal *
          (g x y * Real.log (g x y / ∑ x', (μ₁ x').toReal * g x' y)) =
          (μ₁ x).toReal * (g x y * Real.log (g x y)) -
            ((μ₁ x).toReal * g x y) * Real.log (∑ x', (μ₁ x').toReal * g x' y) := by
        intro x
        rw [Real.log_div (hg x y).ne' hEy.ne']
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp only [pmfExpect, hinner]
    calc ∑ y, (μ₂ y).toReal * ∑ x, (μ₁ x).toReal *
            (g x y * Real.log (g x y / ∑ x', (μ₁ x').toReal * g x' y))
        = ∑ y, ∑ x, (μ₂ y).toReal * ((μ₁ x).toReal *
            (g x y * Real.log (g x y / ∑ x', (μ₁ x').toReal * g x' y))) :=
            Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
      _ = ∑ x, ∑ y, (μ₂ y).toReal * ((μ₁ x).toReal *
            (g x y * Real.log (g x y / ∑ x', (μ₁ x').toReal * g x' y))) := Finset.sum_comm
      _ = ∑ x, (μ₁ x).toReal * ∑ y, (μ₂ y).toReal * g x y *
            Real.log (g x y / ∑ x', (μ₁ x').toReal * g x' y) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
  rw [hL, hR]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlogsum x) ENNReal.toReal_nonneg

private theorem entropy_tensorization_fin : ∀ (n : ℕ) (p : Fin n → PMF Bool)
    (g : (Fin n → Bool) → ℝ), (∀ x, 0 < g x) →
    pmfEntropy (pi p) g ≤
      ∑ i : Fin n,
        pmfExpect (pi p) (fun x => pmfEntropy (p i) (fun b => g (Function.update x i b)))
  | 0, p, g, hg => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : ∀ x : Fin 0 → Bool, (pi p x).toReal = 1 := by
      intro x
      have hsum := sum_toReal_pmf (pi p)
      rwa [Fintype.sum_eq_single x (fun y hy => absurd (Subsingleton.elim y x) hy)] at hsum
    have hE : pmfExpect (pi p) g = g default := by
      rw [pmfExpect, Fintype.sum_eq_single (default : Fin 0 → Bool)
        (fun y hy => absurd (Subsingleton.elim y _) hy), h1, one_mul]
    have hEL : pmfExpect (pi p) (fun x => g x * Real.log (g x)) =
        g default * Real.log (g default) := by
      rw [pmfExpect, Fintype.sum_eq_single (default : Fin 0 → Bool)
        (fun y hy => absurd (Subsingleton.elim y _) hy), h1, one_mul]
    simp [pmfEntropy, hE, hEL]
  | n + 1, p, g, hg => by
    let p₀ := p 0
    let pRest : Fin n → PMF Bool := fun i => p i.succ
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun q => Fin.cons q.1 q.2
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨b, y⟩ => by ext <;> simp
        right_inv := fun x => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    let μpair := p₀.bind fun b => (pi pRest).map fun y => (b, y)
    have hμ_app : ∀ b y, (μpair (b, y)).toReal = (p₀ b).toReal * (pi pRest y).toReal := by
      intro b y
      have h1 : μpair (b, y) = p₀ b * pi pRest y := by
        simp only [μpair, PMF.bind_apply, PMF.map_apply]
        rw [tsum_eq_single b]
        · congr 1
          rw [tsum_eq_single y]
          · simp
          · intro y' hy'; simp [hy'.symm]
        · intro b' hb'
          rw [tsum_eq_zero_iff.mpr (fun _ => by simp [hb'.symm]), mul_zero]
      rw [h1, ENNReal.toReal_mul]
    have hpi_eq : ∀ q : Bool × (Fin n → Bool), pi p (e q) = μpair q := by
      intro ⟨b, y⟩
      have hsucc := Cslib.Probability.PMF.pi_fin_succ_dep p
      have hmap : pi p = μpair.map e := by
        rw [hsucc]
        simp only [μpair, p₀, pRest, PMF.map_bind, PMF.map_comp]
        rfl
      rw [hmap, PMF.map_apply, tsum_eq_single (b, y)]
      · simp
      · intro q' hq'; simp [e.injective.ne hq'.symm]
    have hExp_eq : ∀ f : (Fin (n + 1) → Bool) → ℝ,
        pmfExpect (pi p) f = pmfExpect μpair (f ∘ e) := by
      intro f
      simp only [pmfExpect, Function.comp_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun q _ => by rw [hpi_eq]
    have hEnt_eq : pmfEntropy (pi p) g = pmfEntropy μpair (g ∘ e) := by
      simp only [pmfEntropy, hExp_eq]
      rfl
    rw [hEnt_eq, Fin.sum_univ_succ]
    have hpair := entropy_tensorization_pair p₀ (pi pRest) (fun b y => g (Fin.cons b y))
      (fun b y => hg (Fin.cons b y))
    have h0 : pmfExpect (pi pRest) (fun y => pmfEntropy p₀ (fun b => g (Fin.cons b y))) =
        pmfExpect (pi p) (fun x => pmfEntropy (p 0) (fun b => g (Function.update x 0 b))) := by
      rw [hExp_eq]
      have hupd : ∀ (b : Bool) (y : Fin n → Bool) (b' : Bool),
          Function.update (Fin.cons b y : Fin (n + 1) → Bool) 0 b' =
            (Fin.cons b' y : Fin (n + 1) → Bool) := by
        intro b y b'
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      simp only [pmfExpect, Function.comp_apply, e, Equiv.coe_fn_mk, hupd]
      rw [Fintype.sum_prod_type]
      simp_rw [hμ_app]
      calc ∑ y, (pi pRest y).toReal * pmfEntropy p₀ (fun b => g (Fin.cons b y))
          = (∑ b, (p₀ b).toReal) *
              ∑ y, (pi pRest y).toReal * pmfEntropy p₀ (fun b => g (Fin.cons b y)) := by
              rw [sum_toReal_pmf, one_mul]
        _ = ∑ b, ∑ y, (p₀ b).toReal * (pi pRest y).toReal *
              pmfEntropy p₀ (fun b' => g (Fin.cons b' y)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
    have hrest : pmfExpect p₀ (fun b => pmfEntropy (pi pRest) (fun y => g (Fin.cons b y))) ≤
        ∑ i : Fin n, pmfExpect (pi p)
          (fun x => pmfEntropy (p i.succ) (fun b => g (Function.update x i.succ b))) := by
      have hih : ∀ b, pmfEntropy (pi pRest) (fun y => g (Fin.cons b y)) ≤
          ∑ i : Fin n, pmfExpect (pi pRest)
            (fun y => pmfEntropy (pRest i) (fun b' => g (Fin.cons b (Function.update y i b')))) :=
        fun b => entropy_tensorization_fin n pRest (fun y => g (Fin.cons b y))
          (fun y => hg (Fin.cons b y))
      have hstep : pmfExpect p₀ (fun b => pmfEntropy (pi pRest) (fun y => g (Fin.cons b y))) ≤
          ∑ b, (p₀ b).toReal * ∑ i : Fin n, pmfExpect (pi pRest)
            (fun y => pmfEntropy (pRest i) (fun b' => g (Fin.cons b (Function.update y i b')))) :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hih b) ENNReal.toReal_nonneg
      refine hstep.trans_eq ?_
      have hupd : ∀ (b : Bool) (y : Fin n → Bool) (i : Fin n) (b' : Bool),
          Function.update (Fin.cons b y : Fin (n + 1) → Bool) i.succ b' =
            (Fin.cons b (Function.update y i b') : Fin (n + 1) → Bool) := by
        intro b y i b'
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [Function.update, (Fin.succ_ne_zero i).symm]
        · intro k
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update, hk, Fin.succ_inj]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hExp_eq]
      simp only [pmfExpect, Function.comp_apply, e, Equiv.coe_fn_mk, hupd, pRest]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [hμ_app]; ring
    have hcomp_eq : pmfEntropy μpair (g ∘ e) =
        pmfEntropy (p₀.bind fun x => (pi pRest).map fun y => (x, y))
          (fun q => g (Fin.cons q.1 q.2)) := rfl
    rw [hcomp_eq]
    linarith

private theorem exp_mul_sub_le {θ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.exp (θ * δ) - θ * δ - 1 ≤ δ * (Real.exp θ - θ - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ) (sub_nonneg.mpr hδ1) hδ0
    (sub_add_cancel 1 δ)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm] at hconv
  linarith

private theorem exp_neg_le_quad {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.exp (-θ) ≤ 1 - θ + θ ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t - 1 + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        convert h using 1
        norm_num
      exact ha.add hb
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using h
    convert h1.sub h2 using 1
    ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hf_deriv t).deriv]
      have := Real.add_one_le_exp (-t)
      linarith
  have h0 : f 0 ≤ f θ := hf_mono (Set.mem_Ici.mpr le_rfl) hθ hθ
  simp only [f, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

private theorem selfBounding_entropy_bound {n : ℕ} (p : Fin n → PMF Bool)
    (Z : (Fin n → Bool) → ℝ)
    (hdiff0 : ∀ x i, 0 ≤ Z x - Z (Function.update x i false))
    (hdiff1 : ∀ x i, Z x - Z (Function.update x i false) ≤ 1)
    (hself : ∀ x, ∑ i : Fin n, (Z x - Z (Function.update x i false)) ≤ Z x)
    (θ : ℝ) :
    pmfEntropy (pi p) (fun x => Real.exp (-θ * Z x)) ≤
      (Real.exp θ - θ - 1) * pmfExpect (pi p) (fun x => Z x * Real.exp (-θ * Z x)) := by
  have hten := entropy_tensorization_fin n p (fun x => Real.exp (-θ * Z x))
    (fun _ => Real.exp_pos _)
  have hcoord : ∀ (i : Fin n) (x : Fin n → Bool),
      pmfEntropy (p i) (fun b => Real.exp (-θ * Z (Function.update x i b))) ≤
        pmfExpect (p i) (fun b =>
          Real.exp (-θ * Z (Function.update x i b)) *
            ((Z (Function.update x i b) - Z (Function.update x i false)) *
              (Real.exp θ - θ - 1))) := by
    intro i x
    let c := Real.exp (-θ * Z (Function.update x i false))
    have hvar := pmfEntropy_le_variational (p i)
      (g := fun b => Real.exp (-θ * Z (Function.update x i b)))
      (fun _ => Real.exp_pos _) (c := c) (Real.exp_pos _)
    refine hvar.trans ?_
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    set Δ := Z (Function.update x i b) - Z (Function.update x i false)
    have hΔ0 : 0 ≤ Δ := by
      have hup : Function.update (Function.update x i b) i false = Function.update x i false := by
        simp
      simpa only [Δ, hup] using hdiff0 (Function.update x i b) i
    have hΔ1 : Δ ≤ 1 := by
      have hup : Function.update (Function.update x i b) i false = Function.update x i false := by
        simp
      simpa only [Δ, hup] using hdiff1 (Function.update x i b) i
    have hEq : Real.exp (-θ * Z (Function.update x i b)) *
        Real.log (Real.exp (-θ * Z (Function.update x i b)) / c) -
        Real.exp (-θ * Z (Function.update x i b)) + c =
        Real.exp (-θ * Z (Function.update x i b)) * (Real.exp (θ * Δ) - θ * Δ - 1) := by
      rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      have hexpAdd : c = Real.exp (-θ * Z (Function.update x i b)) * Real.exp (θ * Δ) := by
        rw [← Real.exp_add]
        simp only [c, Δ]
        congr 1
        ring
      rw [hexpAdd]
      simp only [Δ]
      ring
    dsimp only
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (exp_mul_sub_le hΔ0 hΔ1) (Real.exp_pos _).le
  have hresample : ∀ (i : Fin n) (f : (Fin n → Bool) → ℝ),
      pmfExpect (pi p) (fun x => pmfExpect (p i) (fun b => f (Function.update x i b))) =
        pmfExpect (pi p) f := by
    intro i f
    have hbind := Cslib.Probability.PMF.pi_bind_update p i
    have hEq : pmfExpect (pi p) f =
        ∑ b : Bool, (p i b).toReal *
          ∑ y : Fin n → Bool, (pi (Function.update p i (PMF.pure b)) y).toReal * f y := by
      simp only [pmfExpect]
      conv_lhs => rw [← hbind]
      have htsum : ∀ x, (((p i).bind fun value =>
            pi (Function.update p i (PMF.pure value))) x).toReal * f x =
          ∑ b : Bool, (p i b).toReal *
            ((pi (Function.update p i (PMF.pure b)) x).toReal * f x) := by
        intro x
        rw [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun b _ =>
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by rw [ENNReal.toReal_mul]; ring
      simp_rw [htsum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    have hRHS : pmfExpect (pi p) (fun x => pmfExpect (p i) (fun b => f (Function.update x i b))) =
        ∑ b : Bool, (p i b).toReal *
          ∑ x : Fin n → Bool, (pi p x).toReal * f (Function.update x i b) := by
      simp only [pmfExpect]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hRHS, hEq]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have hsplit : ∀ y : Fin n → Bool,
        (pi (Function.update p i (PMF.pure b)) y).toReal =
          if y i = b then (∏ j ∈ Finset.univ.erase i, (p j (y j)).toReal) else 0 := by
      intro y
      rw [pi_apply, ENNReal.toReal_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hprod : ∏ j ∈ Finset.univ.erase i, ((Function.update p i (PMF.pure b)) j (y j)).toReal =
          ∏ j ∈ Finset.univ.erase i, (p j (y j)).toReal :=
        Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Function.update_self, PMF.pure_apply, hprod]
      by_cases hy : y i = b
      · simp [hy]
      · simp [hy]
    have hLHS : ∑ x : Fin n → Bool, (pi p x).toReal * f (Function.update x i b) =
        ∑ y : Fin n → Bool, (if y i = b then
          (∏ j ∈ Finset.univ.erase i, (p j (y j)).toReal) * f y else 0) := by
      have hpair : ∑ x : Fin n → Bool, (pi p x).toReal * f (Function.update x i b) =
          ∑ b' : Bool, (p i b').toReal *
            ∑ y : Fin n → Bool, (if y i = b then
              (∏ j ∈ Finset.univ.erase i, (p j (y j)).toReal) * f y else 0) := by
        let splitEquiv : (Fin n → Bool) ≃ Bool × {y : Fin n → Bool // y i = b} :=
          { toFun := fun x => (x i, ⟨Function.update x i b, Function.update_self i b x⟩)
            invFun := fun q => Function.update q.2.1 i q.1
            left_inv := fun x => by
              ext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [Function.update, hj]
            right_inv := fun ⟨b', ⟨y, hy⟩⟩ => by
              refine Prod.ext (by simp) (Subtype.ext (funext fun j => ?_))
              by_cases hj : j = i
              · subst hj; simp [hy]
              · simp [Function.update, hj] }
        rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
        have hsumSub : ∑ y : {y : Fin n → Bool // y i = b},
              (∏ j ∈ Finset.univ.erase i, (p j (y.1 j)).toReal) * f y.1 =
            ∑ y : Fin n → Bool, if y i = b then
              (∏ j ∈ Finset.univ.erase i, (p j (y j)).toReal) * f y else 0 := by
          rw [← Finset.sum_filter]
          exact (Finset.sum_subtype (Finset.univ.filter fun y : Fin n → Bool => y i = b)
            (fun _ => by simp)
            (fun y => (∏ j ∈ Finset.univ.erase i, (p j (y j)).toReal) * f y)).symm
        simp_rw [← hsumSub]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨y, hy⟩ _ => ?_
        simp only [splitEquiv, Equiv.coe_fn_symm_mk]
        have hupd1 : Function.update (Function.update y i b') i b = y := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [hy]
          · simp [Function.update, hj]
        rw [hupd1, pi_apply, ENNReal.toReal_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        have hpr : ∏ j ∈ Finset.univ.erase i, (p j (Function.update y i b' j)).toReal =
            ∏ j ∈ Finset.univ.erase i, (p j (y j)).toReal :=
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hpr]
        ring
      rw [hpair, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
    rw [hLHS]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hsplit y]
    split_ifs <;> ring
  calc pmfEntropy (pi p) (fun x => Real.exp (-θ * Z x))
      ≤ ∑ i : Fin n, pmfExpect (pi p)
          (fun x => pmfEntropy (p i) (fun b => Real.exp (-θ * Z (Function.update x i b)))) := hten
    _ ≤ ∑ i : Fin n, pmfExpect (pi p) (fun x => pmfExpect (p i) (fun b =>
          Real.exp (-θ * Z (Function.update x i b)) *
            ((Z (Function.update x i b) - Z (Function.update x i false)) *
              (Real.exp θ - θ - 1)))) :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcoord i x) ENNReal.toReal_nonneg
    _ = ∑ i : Fin n, pmfExpect (pi p) (fun x =>
          Real.exp (-θ * Z x) *
            ((Z x - Z (Function.update x i false)) * (Real.exp θ - θ - 1))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hresample i (fun x =>
          Real.exp (-θ * Z x) * ((Z x - Z (Function.update x i false)) * (Real.exp θ - θ - 1)))
        convert this using 2
        ext x
        congr 1
        ext b
        simp
    _ = (Real.exp θ - θ - 1) * pmfExpect (pi p)
          (fun x => (∑ i : Fin n, (Z x - Z (Function.update x i false))) *
            Real.exp (-θ * Z x)) := by
        simp only [pmfExpect]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (Real.exp θ - θ - 1) * pmfExpect (pi p) (fun x => Z x * Real.exp (-θ * Z x)) := by
        have hphi : 0 ≤ Real.exp θ - θ - 1 := by linarith [Real.add_one_le_exp θ]
        refine mul_le_mul_of_nonneg_left ?_ hphi
        refine Finset.sum_le_sum fun x _ => ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hself x) (Real.exp_pos _).le) ENNReal.toReal_nonneg

private theorem selfBounding_mgf_bound {n : ℕ} (p : Fin n → PMF Bool)
    (Z : (Fin n → Bool) → ℝ)
    (hdiff0 : ∀ x i, 0 ≤ Z x - Z (Function.update x i false))
    (hdiff1 : ∀ x i, Z x - Z (Function.update x i false) ≤ 1)
    (hself : ∀ x, ∑ i : Fin n, (Z x - Z (Function.update x i false)) ≤ Z x)
    {θ : ℝ} (hθ : 0 < θ) :
    Real.log (pmfExpect (pi p) (fun x => Real.exp (-θ * Z x))) ≤
      -(1 - Real.exp (-θ)) * pmfExpect (pi p) Z := by
  let M : ℝ → ℝ := fun t => pmfExpect (pi p) (fun x => Real.exp (-t * Z x))
  let F : ℝ → ℝ := fun t => Real.log (M t)
  have hM_pos : ∀ t, 0 < M t := fun t => pmfExpect_pos (pi p) (fun _ => Real.exp_pos _)
  have hM_deriv : ∀ t, HasDerivAt M
      (-pmfExpect (pi p) (fun x => Z x * Real.exp (-t * Z x))) t := by
    intro t
    have hterm : ∀ x, HasDerivAt (fun s => (pi p x).toReal * Real.exp (-s * Z x))
        ((pi p x).toReal * (-Z x * Real.exp (-t * Z x))) t := by
      intro x
      have h1 : HasDerivAt (fun s : ℝ => -s * Z x) (-Z x) t := by
        convert (hasDerivAt_neg t).mul_const (Z x) using 1
        ring
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s * Z x))
          (Real.exp (-t * Z x) * (-Z x)) t := by
        have h := (Real.hasDerivAt_exp (-t * Z x)).comp t h1
        exact h
      convert h2.const_mul ((pi p x).toReal) using 1
      ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hterm x
    have hneg : -pmfExpect (pi p) (fun x => Z x * Real.exp (-t * Z x)) =
        ∑ x : Fin n → Bool, (pi p x).toReal * (-Z x * Real.exp (-t * Z x)) := by
      rw [pmfExpect, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hneg]
    exact hsum
  have hF_deriv : ∀ t, HasDerivAt F
      (-pmfExpect (pi p) (fun x => Z x * Real.exp (-t * Z x)) / M t) t :=
    fun t => (hM_deriv t).log (hM_pos t).ne'
  have hdiff_ineq : ∀ t, 0 < t →
      (Real.exp t - 1) * (-pmfExpect (pi p) (fun x => Z x * Real.exp (-t * Z x)) / M t) -
        F t ≤ 0 := by
    intro t _
    set S := pmfExpect (pi p) (fun x => Z x * Real.exp (-t * Z x))
    have hent := selfBounding_entropy_bound p Z hdiff0 hdiff1 hself t
    have hent_eq : pmfEntropy (pi p) (fun x => Real.exp (-t * Z x)) =
        -t * S - M t * F t := by
      simp only [pmfEntropy, pmfExpect, M, F, S, Real.log_exp]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hent_eq] at hent
    have hMt := hM_pos t
    have hdiv := div_le_div_of_nonneg_right hent hMt.le
    have hrewrite :
        (Real.exp t - 1) * (-S / M t) - F t =
          (-t * S - M t * F t) / M t - ((Real.exp t - t - 1) * S) / M t := by
      field_simp [hMt.ne']
      ring
    linarith
  let H : ℝ → ℝ := fun t => if t = 0 then -pmfExpect (pi p) Z else F t / (1 - Real.exp (-t))
  have hH_deriv : ∀ t > 0, HasDerivAt H
      (((-pmfExpect (pi p) (fun x => Z x * Real.exp (-t * Z x)) / M t) * (1 - Real.exp (-t)) -
        F t * Real.exp (-t)) / (1 - Real.exp (-t)) ^ 2) t := by
    intro t ht
    have hden_pos : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have hden_deriv : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        simpa [Function.comp_def] using h
      simpa using h1.const_sub (1 : ℝ)
    have hquot := (hF_deriv t).div hden_deriv hden_pos.ne'
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp [H, hs.ne']
  have hH_cont0 : ContinuousWithinAt H (Set.Ici 0) 0 := by
    have hF0 : F 0 = 0 := by
      simp only [F, M, pmfExpect, neg_zero, zero_mul, Real.exp_zero, mul_one, sum_toReal_pmf,
        Real.log_one]
    have hM0 : M 0 = 1 := by
      simp only [M, pmfExpect, neg_zero, zero_mul, Real.exp_zero, mul_one, sum_toReal_pmf]
    have hF_lim : Tendsto (fun t => F t / t) (𝓝[>] 0) (𝓝 (-pmfExpect (pi p) Z)) := by
      have hslope := (hF_deriv 0).tendsto_slope_zero_right
      simpa only [smul_eq_mul, inv_mul_eq_div, hF0, sub_zero, zero_add, neg_zero, zero_mul,
        Real.exp_zero, mul_one, hM0, div_one] using hslope
    have hden_lim : Tendsto (fun t => (1 - Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) 1 0 := by
        have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1) 0 := by
          have h := (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
          simpa [Function.comp_def] using h
        simpa using h1.const_sub (1 : ℝ)
      have hslope := hd.tendsto_slope_zero_right
      simpa [smul_eq_mul, inv_mul_eq_div] using hslope
    have hH0 : H 0 = -pmfExpect (pi p) Z := by simp [H]
    have hlim_right : Tendsto H (𝓝[>] 0) (𝓝 (H 0)) := by
      rw [hH0]
      have hdiv := hF_lim.div hden_lim one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htne : t ≠ 0 := ne_of_gt ht
      simp only [H, Pi.div_apply, ite_eq_right_iff.mpr (fun h => absurd h htne)]
      field_simp [htne]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim_right
    obtain ⟨δ, hδ, hdist⟩ := hlim_right ε hε
    refine ⟨δ, hδ, fun t ht htd => ?_⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hpos
    · simpa [dist_self] using hε
    · exact hdist hpos htd
  have hH_anti : AntitoneOn H (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hpos
      · exact hH_cont0
      · exact (hH_deriv t hpos).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hH_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hH_deriv t ht).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      set S := pmfExpect (pi p) (fun x => Z x * Real.exp (-t * Z x))
      have hineq : (Real.exp t - 1) * (-S / M t) - F t ≤ 0 := hdiff_ineq t ht
      have hfac : (-S / M t) * (1 - Real.exp (-t)) - F t * Real.exp (-t) =
          Real.exp (-t) * ((Real.exp t - 1) * (-S / M t) - F t) := by
        have hmul : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
        have hmul' : Real.exp t * Real.exp (-t) = 1 := by rw [mul_comm, hmul]
        calc (-S / M t) * (1 - Real.exp (-t)) - F t * Real.exp (-t)
            = (-S / M t) * (Real.exp t * Real.exp (-t) - Real.exp (-t)) - F t * Real.exp (-t) := by
                rw [hmul']
          _ = Real.exp (-t) * ((Real.exp t - 1) * (-S / M t) - F t) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hineq
  have hle : H θ ≤ H 0 := hH_anti (Set.mem_Ici.mpr le_rfl) hθ.le hθ.le
  simp only [H, ↓reduceIte, hθ.ne'] at hle
  have hden_pos : 0 < 1 - Real.exp (-θ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ))
  have hmul := (div_le_iff₀ hden_pos).mp hle
  linarith

/-- **Boucheron–Lugosi–Massart lower-tail concentration inequality** for `(1, 0)`-self-bounding
functions on finite Boolean product PMFs: if `0 ≤ Z(x) - Z(x^{i ← false}) ≤ 1` and
`∑ i, (Z(x) - Z(x^{i ← false})) ≤ Z(x)` for all `x`, then for every `t ≥ 0` and `E[Z] > 0`,
`Pr[Z ≤ E[Z] - t] ≤ exp (-t² / (2 E[Z]))`. -/
theorem selfBounding_lower_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) (Z : (ι → Bool) → ℝ)
    (hdiff0 : ∀ x i, 0 ≤ Z x - Z (Function.update x i false))
    (hdiff1 : ∀ x i, Z x - Z (Function.update x i false) ≤ 1)
    (hself : ∀ x, ∑ i : ι, (Z x - Z (Function.update x i false)) ≤ Z x)
    {t : ℝ} (ht : 0 ≤ t) (hEpos : 0 < pmfExpect (pi p) Z) :
    ((pi p).toOuterMeasure {x | Z x ≤ pmfExpect (pi p) Z - t}).toReal ≤
      Real.exp (-t ^ 2 / (2 * pmfExpect (pi p) Z)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
    exact (ENNReal.toReal_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ENNReal.one_ne_top).mpr (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let p' : Fin (Fintype.card ι) → PMF Bool := fun k => p (e k)
  let φ : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let Z' : (Fin (Fintype.card ι) → Bool) → ℝ := fun y => Z (φ y)
  have hpi_φ : ∀ y, pi p' y = pi p (φ y) := by
    intro y
    simp only [pi_apply, p', φ, Equiv.arrowCongr_apply]
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun k _ => by simp
  have hE_eq : pmfExpect (pi p') Z' = pmfExpect (pi p) Z := by
    simp only [pmfExpect, Z']
    rw [← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun y _ => by rw [hpi_φ y]
  have hupd_φ : ∀ y k, φ (Function.update y k false) = Function.update (φ y) (e k) false := by
    intro y k
    ext i
    simp only [φ, Equiv.arrowCongr_apply]
    by_cases hi : i = e k
    · subst hi; simp
    · have hne : e.symm i ≠ k := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
      simp [Function.update, hi, hne]
  have hdiff0' : ∀ y k, 0 ≤ Z' y - Z' (Function.update y k false) := by
    intro y k
    simpa only [Z', hupd_φ y k] using hdiff0 (φ y) (e k)
  have hdiff1' : ∀ y k, Z' y - Z' (Function.update y k false) ≤ 1 := by
    intro y k
    simpa only [Z', hupd_φ y k] using hdiff1 (φ y) (e k)
  have hself' : ∀ y,
      ∑ k : Fin (Fintype.card ι), (Z' y - Z' (Function.update y k false)) ≤ Z' y := by
    intro y
    have hsum : ∑ k : Fin (Fintype.card ι), (Z' y - Z' (Function.update y k false)) =
        ∑ i : ι, (Z (φ y) - Z (Function.update (φ y) i false)) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ => by simp only [Z', hupd_φ y k]
    rw [hsum]
    exact hself (φ y)
  set E := pmfExpect (pi p) Z
  set θ := t / E
  have hθ : 0 < θ := div_pos ht_pos hEpos
  have hmgf' := selfBounding_mgf_bound p' Z' hdiff0' hdiff1' hself' hθ
  have hmgf_eq : pmfExpect (pi p') (fun y => Real.exp (-θ * Z' y)) =
      pmfExpect (pi p) (fun x => Real.exp (-θ * Z x)) := by
    simp only [pmfExpect, Z']
    rw [← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun y _ => by rw [hpi_φ y]
  rw [hmgf_eq, hE_eq] at hmgf'
  have hM_le : pmfExpect (pi p) (fun x => Real.exp (-θ * Z x)) ≤
      Real.exp (-(1 - Real.exp (-θ)) * E) := by
    rw [← Real.log_le_iff_le_exp (pmfExpect_pos (pi p) (fun _ => Real.exp_pos _))]
    exact hmgf'
  have hmarkov : ((pi p).toOuterMeasure {x | Z x ≤ E - t}).toReal * Real.exp (-θ * (E - t)) ≤
      pmfExpect (pi p) (fun x => Real.exp (-θ * Z x)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · simp only [Set.mem_ofPred_eq] at hx
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
      nlinarith
    · simp only [zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hprob_le : ((pi p).toOuterMeasure {x | Z x ≤ E - t}).toReal ≤
      Real.exp (-(1 - Real.exp (-θ)) * E + θ * (E - t)) := by
    have h1 := hmarkov.trans hM_le
    have hexp_pos : 0 < Real.exp (-θ * (E - t)) := Real.exp_pos _
    have h2 := (le_div_iff₀ hexp_pos).mpr h1
    refine h2.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    ring
  refine hprob_le.trans (Real.exp_le_exp.mpr ?_)
  have hquad := exp_neg_le_quad hθ.le
  have hcalc : -(1 - Real.exp (-θ)) * E + θ * (E - t) ≤
      (θ ^ 2 / 2) * E - θ * t := by
    nlinarith
  have hval : (θ ^ 2 / 2) * E - θ * t = -t ^ 2 / (2 * E) := by
    simp only [θ]
    field_simp [hEpos.ne']
    ring
  linarith

end SelfBounding

end Papers.arxiv_2107_07841
