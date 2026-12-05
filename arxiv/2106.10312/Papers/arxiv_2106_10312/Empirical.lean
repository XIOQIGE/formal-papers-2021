module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suchandan Kayal, N. Balakrishnan, "Weighted
   fractional generalized cumulative past entropy and its properties", arXiv:2106.10312 (v2),
   https://arxiv.org/abs/2106.10312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2106_10312.Basic
public import «Papers».arxiv_2106_10312.EmpiricalSpacings
public import «Papers».arxiv_2106_10312.Examples
public import PaperLib.InformationTheory.Entropy.CumulativePast.Empirical
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Empirical Estimator, Strong Consistency, and Sampling Moments of WFGCPE

Formalization of Section 3 of *Weighted Fractional Generalized Cumulative Past Entropy and Its
Properties* (`arXiv:2106.10312v2`, `manuscript.tex:577-739`):
- **Empirical WFGCPE and exact finite-sample formula (Eqs. 3.1--3.2)**:
  `eq3_1_empiricalCdf_piecewise`, `eq3_2_empiricalWfCumPastEntropy_sum`,
  `eq3_2_empiricalWfCumPastEntropy_linear`, and `eq3_2_empiricalWfCumPastEntropy_pdf`.
- **Strong consistency (Theorem 3.1)**: `theorem_3_1_strong_consistency_bounded` on `(0, s)` and
  `theorem_3_1_strong_consistency_infinite` on `(0, ∞)` under an `L^p` (`p > 2`) moment and
  weighted tail integrability.
- **Examples 3.1, 3.2, 3.3 and Formalization note 9**: `example3_1_power2_mean`,
  `example3_1_power2_variance_repaired`, `example3_1_variance_erratum_counterexample`,
  `weibull2Measure`, `example3_2_weibull_mean`, `example3_2_weibull_variance`,
  `example3_3_general_pdf_mean`, `example3_3_general_pdf_variance_repaired` (both on the full
  half-line `(0, ∞)`), and `example3_3_variance_erratum_counterexample`.
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2106_10312

/-! ### 1. Empirical WFGCPE and Exact Finite-Sample Formula (Eqs. 3.1--3.2) -/

/-- Empirical weighted fractional generalized cumulative past entropy `CPE_γ^ψ(K̂_n)` of a finite
sample `T : Fin n → ℝ` (Section 3, Eq. 3.2). -/
def empiricalWfCumPastEntropy {n : ℕ} [NeZero n] (T : Fin n → ℝ) (ψ : ℝ → ℝ) (γ : ℝ)
    (s : ℝ≥0∞) : ℝ :=
  wfCumPastEntropy (TauCeti.Probability.empiricalMeasureOfFintype T : Measure ℝ) ψ γ s

/-- Unfolding lemma for `empiricalWfCumPastEntropy`. -/
lemma empiricalWfCumPastEntropy_def {n : ℕ} [NeZero n] (T : Fin n → ℝ) (ψ : ℝ → ℝ) (γ : ℝ)
    (s : ℝ≥0∞) :
    empiricalWfCumPastEntropy T ψ γ s =
      wfCumPastEntropy (TauCeti.Probability.empiricalMeasureOfFintype T : Measure ℝ) ψ γ s := by
  rfl

private lemma cdf_empiricalMeasureOfFintype_eq_card {n : ℕ} [NeZero n] (T : Fin n → ℝ) (x : ℝ) :
    cdf (TauCeti.Probability.empiricalMeasureOfFintype T : Measure ℝ) x =
      (n : ℝ)⁻¹ * (#{i : Fin n | T i ≤ x} : ℝ) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply, Fintype.card_fin]
  congr 1; simp [Set.indicator_apply]

/-- Piecewise order-statistic representation of the empirical CDF `K̂_n(x)` (Eq. 3.1,
`manuscript.tex:589-598`). -/
theorem eq3_1_empiricalCdf_piecewise {n : ℕ} [NeZero n] (T : Fin n → ℝ) (x : ℝ) :
    (x < TauCeti.orderStatistic ⟨0, NeZero.pos n⟩ T →
      cdf (TauCeti.Probability.empiricalMeasureOfFintype T : Measure ℝ) x = 0) ∧
    (∀ (l : ℕ) (hl1 : 1 ≤ l) (hln : l < n),
      TauCeti.orderStatistic ⟨l - 1, by omega⟩ T ≤ x →
      x < TauCeti.orderStatistic ⟨l, hln⟩ T →
      cdf (TauCeti.Probability.empiricalMeasureOfFintype T : Measure ℝ) x = (l : ℝ) / n) ∧
    (TauCeti.orderStatistic ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ T ≤ x →
      cdf (TauCeti.Probability.empiricalMeasureOfFintype T : Measure ℝ) x = 1) := by
  have hn : 0 < n := NeZero.pos n
  refine ⟨?_, ?_, ?_⟩
  · intro hlt; rw [cdf_empiricalMeasureOfFintype_eq_card]
    have hemp : #{i : Fin n | T i ≤ x} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ hle
      have h0 : TauCeti.orderStatistic ⟨0, hn⟩ T ≤ T i := by
        change TauCeti.orderStatistic 0 T ≤ T i
        rw [TauCeti.orderStatistic_zero]; exact Finset.inf'_le T (Finset.mem_univ i)
      exact (hlt.trans_le h0).not_ge hle
    simp [hemp]
  · intro l hl1 hln hge hlt; rw [cdf_empiricalMeasureOfFintype_eq_card, div_eq_inv_mul]; congr 1
    have hgt : l - 1 < #{i : Fin n | T i ≤ x} :=
      (TauCeti.orderStatistic_le_iff ⟨l - 1, by omega⟩ T x).mp hge
    have hle : ¬ (l < #{i : Fin n | T i ≤ x}) :=
      fun h ↦ hlt.not_ge ((TauCeti.orderStatistic_le_iff ⟨l, hln⟩ T x).mpr h)
    exact_mod_cast (by omega : #{i : Fin n | T i ≤ x} = l)
  · intro hge; rw [cdf_empiricalMeasureOfFintype_eq_card]
    have hgt : n - 1 < #{i : Fin n | T i ≤ x} :=
      (TauCeti.orderStatistic_le_iff ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ T x).mp hge
    have hle : #{i : Fin n | T i ≤ x} ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ T i ≤ x)
    have hcard : #{i : Fin n | T i ≤ x} = n := by omega
    rw [hcard, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Exact finite-sample order-statistic formula for empirical WFGCPE (Eq. 3.2,
`manuscript.tex:600-604`). -/
theorem eq3_2_empiricalWfCumPastEntropy_sum {n : ℕ} [NeZero n] (T : Fin n → ℝ)
    (hx0 : ∀ i, 0 ≤ T i) {s : ℝ≥0∞} (hTs : ∀ i, ENNReal.ofReal (T i) ≤ s)
    {ψ Ψ : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hderiv : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ≤ s → HasDerivAt Ψ (ψ x) x)
    (hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ENNReal.ofReal b ≤ s → IntervalIntegrable ψ volume a b) :
    empiricalWfCumPastEntropy T ψ γ s =
      (Real.Gamma (γ + 1))⁻¹ *
        ∑ l ∈ (Finset.Ico 1 n).attach,
          (Ψ (T (Tuple.sort T ⟨l.1, (Finset.mem_Ico.mp l.2).2⟩)) -
           Ψ (T (Tuple.sort T ⟨l.1 - 1, by have := Finset.mem_Ico.mp l.2; omega⟩))) *
            ((l.1 : ℝ) / n) * (-Real.log ((l.1 : ℝ) / n)) ^ γ := by
  have hmono : ∀ (l : ℕ) (hl : l ∈ Finset.Ico 1 n),
      T (Tuple.sort T ⟨l - 1, by have := Finset.mem_Ico.mp hl; omega⟩) ≤
        T (Tuple.sort T ⟨l, (Finset.mem_Ico.mp hl).2⟩) := fun l hl ↦
    Tuple.monotone_sort T (Fin.mk_le_mk.mpr (by have := Finset.mem_Ico.mp hl; omega))
  have hψ_int : ∀ l (hl : l ∈ Finset.Ico 1 n), IntegrableOn ψ
      (Set.Ioo (T (Tuple.sort T ⟨l - 1, by have := Finset.mem_Ico.mp hl; omega⟩))
        (T (Tuple.sort T ⟨l, (Finset.mem_Ico.mp hl).2⟩))) := fun l hl ↦
    ((hint _ _ (hx0 _) (hmono l hl) (hTs _)).1).mono_set Set.Ioo_subset_Ioc_self
  rw [empiricalWfCumPastEntropy_def, wfCumPastEntropy_def,
    ← InformationTheory.weightedFracCumPastEntropy_def,
    InformationTheory.weightedFracCumPastEntropy_empiricalCdfOfFintype_eq T hx0 hTs hγ hψ_int]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hd : ∀ x ∈ Set.uIcc (T (Tuple.sort T ⟨l.1 - 1, by have := Finset.mem_Ico.mp l.2; omega⟩))
      (T (Tuple.sort T ⟨l.1, (Finset.mem_Ico.mp l.2).2⟩)), HasDerivAt Ψ (ψ x) x := fun x hx ↦ by
    rw [Set.uIcc_of_le (hmono l.1 l.2)] at hx
    exact hderiv x ((hx0 _).trans hx.1) ((ENNReal.ofReal_le_ofReal hx.2).trans (hTs _))
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hmono l.1 l.2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint _ _ (hx0 _) (hmono l.1 l.2) (hTs _))]
  ring

/-- Exact finite-sample formula for empirical WFGCPE under the linear weight `ψ(x) = x`, where
`Z_l = (T_{(l)}^2 - T_{(l-1)}^2) / 2` (Section 3, Eq. 3.2). -/
theorem eq3_2_empiricalWfCumPastEntropy_linear {n : ℕ} [NeZero n] (T : Fin n → ℝ)
    (hx0 : ∀ i, 0 ≤ T i) {s : ℝ≥0∞} (hTs : ∀ i, ENNReal.ofReal (T i) ≤ s)
    {γ : ℝ} (hγ : 0 < γ) :
    empiricalWfCumPastEntropy T (fun x ↦ x) γ s =
      (Real.Gamma (γ + 1))⁻¹ *
        ∑ l ∈ (Finset.Ico 1 n).attach,
          ((T (Tuple.sort T ⟨l.1, (Finset.mem_Ico.mp l.2).2⟩) ^ 2 -
            T (Tuple.sort T ⟨l.1 - 1, by have := Finset.mem_Ico.mp l.2; omega⟩) ^ 2) / 2) *
            ((l.1 : ℝ) / n) * (-Real.log ((l.1 : ℝ) / n)) ^ γ := by
  rw [eq3_2_empiricalWfCumPastEntropy_sum (ψ := fun x : ℝ ↦ x) (Ψ := fun x : ℝ ↦ x ^ 2 / 2) T hx0
    hTs hγ (fun x _ _ ↦ by simpa using ((hasDerivAt_pow 2 x).div_const 2))
    (fun a b _ _ _ ↦ continuous_id.intervalIntegrable a b)]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Exact finite-sample formula for empirical WFGCPE when the weight equals the population PDF
`ψ(x) = k(x)`, where `Z_l = K(T_{(l)}) - K(T_{(l-1)})` (Example 3.3, `manuscript.tex:731`). -/
theorem eq3_2_empiricalWfCumPastEntropy_pdf {n : ℕ} [NeZero n] (T : Fin n → ℝ)
    (hx0 : ∀ i, 0 ≤ T i) {s : ℝ≥0∞} (hTs : ∀ i, ENNReal.ofReal (T i) ≤ s)
    {μ : Measure ℝ} {k : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hderiv : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ≤ s → HasDerivAt (cdf μ) (k x) x)
    (hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ENNReal.ofReal b ≤ s → IntervalIntegrable k volume a b) :
    empiricalWfCumPastEntropy T k γ s =
      (Real.Gamma (γ + 1))⁻¹ *
        ∑ l ∈ (Finset.Ico 1 n).attach,
          (cdf μ (T (Tuple.sort T ⟨l.1, (Finset.mem_Ico.mp l.2).2⟩)) -
           cdf μ (T (Tuple.sort T ⟨l.1 - 1, by have := Finset.mem_Ico.mp l.2; omega⟩))) *
            ((l.1 : ℝ) / n) * (-Real.log ((l.1 : ℝ) / n)) ^ γ :=
  eq3_2_empiricalWfCumPastEntropy_sum T hx0 hTs hγ hderiv hint

/-! ### 2. Strong Consistency of Empirical WFGCPE (Theorem 3.1) -/

private lemma empiricalMeasure_eq_empiricalMeasureOfFintype (x : ℕ → ℝ) (n : ℕ) :
    (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) : Measure ℝ) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

/-- Strong consistency of empirical WFGCPE on a bounded interval `(0, s)` (Theorem 3.1,
`manuscript.tex:611-624`). -/
theorem theorem_3_1_strong_consistency_bounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 < s)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 s))
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ empiricalWfCumPastEntropy (fun i : Fin (n + 1) ↦ X i ω) ψ γ
        (ENNReal.ofReal s))
      atTop (𝓝 (wfCumPastEntropy μ ψ γ (ENNReal.ofReal s))) := by
  filter_upwards [InformationTheory.tendsto_weightedFracCumPastEntropy_empiricalCdf_ae_of_bounded
    hs hX hmap hindep hψ hγ] with ω hω
  rw [wfCumPastEntropy_def, ← InformationTheory.weightedFracCumPastEntropy_def]
  convert hω using 2 with n
  rw [empiricalWfCumPastEntropy_def, wfCumPastEntropy_def,
    ← InformationTheory.weightedFracCumPastEntropy_def,
    empiricalMeasure_eq_empiricalMeasureOfFintype]

/-- Strong consistency of empirical WFGCPE on `(0, ∞)` under an `L^p` moment (`p > 2`) and
weighted tail integrability of `ψ` (Theorem 3.1, `manuscript.tex:611-624`). -/
theorem theorem_3_1_strong_consistency_infinite
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    {ψ : ℝ → ℝ} {γ p : ℝ} (hγ : 0 < γ) (hp : 2 < p)
    (hLp : MemLp (X 0) (ENNReal.ofReal p) P)
    (hψ01 : IntegrableOn ψ (Set.Ioo 0 1))
    (hψ1 : IntegrableOn (fun x ↦ ψ x * x ^ (-p * γ)) (Set.Ioi 1)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ empiricalWfCumPastEntropy (fun i : Fin (n + 1) ↦ X i ω) ψ γ ⊤)
      atTop (𝓝 (wfCumPastEntropy μ ψ γ ⊤)) := by
  filter_upwards [InformationTheory.tendsto_weightedFracCumPastEntropy_empiricalCdf_ae
    hX hmap hindep hγ (by linarith) hLp hψ01 hψ1] with ω hω
  rw [wfCumPastEntropy_def, ← InformationTheory.weightedFracCumPastEntropy_def]
  convert hω using 2 with n
  rw [empiricalWfCumPastEntropy_def, wfCumPastEntropy_def,
    ← InformationTheory.weightedFracCumPastEntropy_def,
    empiricalMeasure_eq_empiricalMeasureOfFintype]

/-! ### 3. Examples 3.1, 3.2, 3.3 and Formalization note 9 (`manuscript.tex:676-739`) -/

private lemma ae_linear_spacing_expansion {n : ℕ} [NeZero n] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_nonneg : μ (Set.Iio 0) = 0) {γ : ℝ} (hγ : 0 < γ) :
    (fun T : Fin n → ℝ ↦ empiricalWfCumPastEntropy T (fun x ↦ x) γ ⊤) =ᵐ[
      Measure.pi fun _ : Fin n ↦ μ]
      fun T ↦ (Real.Gamma (γ + 1))⁻¹ *
        ∑ l ∈ Finset.Ico 1 n,
          ((1 / 2 : ℝ) * (((l : ℝ) / n) * (-Real.log ((l : ℝ) / n)) ^ γ)) *
            (if hln : l < n then
              TauCeti.orderStatistic ⟨l, hln⟩ (fun i ↦ (T i) ^ 2) -
                TauCeti.orderStatistic ⟨l - 1, by omega⟩ (fun i ↦ (T i) ^ 2)
            else 0) := by
  set P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hae_pos : ∀ᵐ T ∂P, ∀ i : Fin n, 0 ≤ T i := ae_all_iff.mpr fun i ↦ by
    rw [ae_iff]; convert hμ_nonneg using 1
    rw [← (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq,
      Measure.map_apply (measurable_pi_apply i) measurableSet_Iio]; congr 1; ext T; simp
  filter_upwards [hae_pos] with T hT
  rw [eq3_2_empiricalWfCumPastEntropy_linear T hT (fun _ ↦ le_top) hγ,
    ← Finset.sum_attach (Finset.Ico 1 n) fun l ↦
      ((1 / 2 : ℝ) * (((l : ℝ) / n) * (-Real.log ((l : ℝ) / n)) ^ γ)) *
        (if hln : l < n then
          TauCeti.orderStatistic ⟨l, hln⟩ (fun i ↦ (T i) ^ 2) -
            TauCeti.orderStatistic ⟨l - 1, by omega⟩ (fun i ↦ (T i) ^ 2)
        else 0)]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hln : l.1 < n := (Finset.mem_Ico.mp l.2).2
  rw [dite_eq_left hln]
  have hmem : ∀ i : Fin n, T i ∈ Set.Ici (0 : ℝ) := fun i ↦ Set.mem_Ici.mpr (hT i)
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ 2) (Set.Ici 0) :=
    fun x hx y _ hxy ↦ pow_le_pow_left₀ hx hxy 2
  change _ = _ * (TauCeti.orderStatistic ⟨l.1, hln⟩ ((fun x : ℝ ↦ x ^ 2) ∘ T) -
    TauCeti.orderStatistic ⟨l.1 - 1, by omega⟩ ((fun x : ℝ ↦ x ^ 2) ∘ T))
  rw [TauCeti.orderStatistic_comp_of_monotoneOn (fun x : ℝ ↦ x ^ 2) hmono hmem ⟨l.1, hln⟩,
    TauCeti.orderStatistic_comp_of_monotoneOn (fun x : ℝ ↦ x ^ 2) hmono hmem ⟨l.1 - 1, by omega⟩,
    ← TauCeti.orderStatistic_def ⟨l.1, hln⟩ T, ← TauCeti.orderStatistic_def ⟨l.1 - 1, by omega⟩ T]
  ring

private lemma sum_Ico13_erratum_ne_zero (c : ℝ) (hc : c ≠ 0) :
    (∑ l ∈ Finset.Ico (1 : ℕ) 3,
        ((3 : ℝ) / (c * (1 + (3 : ℝ)) ^ 2 * (2 + (3 : ℝ)))) *
          ((l : ℝ) / 3) ^ 2 * (-Real.log ((l : ℝ) / 3)) ^ (2 * (1 : ℝ)) +
      ∑ l₁ ∈ Finset.Ico (1 : ℕ) 3, ∑ l₂ ∈ (Finset.Ico (1 : ℕ) 3).erase l₁,
        (-1 / (c * (1 + (3 : ℝ)) ^ 2 * (2 + (3 : ℝ)))) *
          (((l₁ : ℝ) / 3) * (-Real.log ((l₁ : ℝ) / 3)) ^ (1 : ℝ)) *
          (((l₂ : ℝ) / 3) * (-Real.log ((l₂ : ℝ) / 3)) ^ (1 : ℝ))) ≠
      ∑ l ∈ Finset.Ico (1 : ℕ) 3,
        ((3 : ℝ) / (c * (1 + (3 : ℝ)) ^ 2 * (2 + (3 : ℝ)))) *
          ((l : ℝ) / 3) ^ 2 * (-Real.log ((l : ℝ) / 3)) ^ (2 * (1 : ℝ)) := by
  rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide]
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    show ({1, 2} : Finset ℕ).erase 1 = {2} by decide,
    show ({1, 2} : Finset ℕ).erase 2 = {1} by decide,
    Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat, Real.rpow_one, mul_one]; intro heq
  have hneg : (-1 / (c * (1 + (3 : ℝ)) ^ 2 * (2 + (3 : ℝ)))) *
      ((1 / 3 * -Real.log (1 / 3)) * (2 / 3 * -Real.log (2 / 3))) * 2 = 0 := by linarith
  have hden : c * (1 + (3 : ℝ)) ^ 2 * (2 + (3 : ℝ)) ≠ 0 := by positivity
  have hlog1 : 0 < -Real.log ((1 : ℝ) / 3) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have hlog2 : 0 < -Real.log ((2 : ℝ) / 3) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) hden) (mul_ne_zero
    (mul_ne_zero (by norm_num) hlog1.ne') (mul_ne_zero (by norm_num) hlog2.ne')))
    (by norm_num) hneg

private lemma map_power2_sq_eq_uniformMeasure :
    (powerMeasure 1 2).map (fun x : ℝ ↦ x ^ 2) = TauCeti.Probability.uniformMeasure 0 1 := by
  have _ := isProbabilityMeasure_powerMeasure zero_lt_one zero_lt_two
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hae_mem : ∀ᵐ x ∂powerMeasure 1 2, x ∈ Set.Ioo (0 : ℝ) 1 := by
    have h0 : powerMeasure 1 2 (Set.Iic 0) = 0 := by
      have h := cdf_powerMeasure_of_le_zero zero_lt_one zero_lt_two (le_refl (0 : ℝ))
      rwa [cdf_eq_real, measureReal_eq_zero_iff] at h
    have h1 : powerMeasure 1 2 (Set.Ici 1) = 0 := by
      have h_eq : powerMeasure 1 2 (Set.Ici (1 : ℝ)) =
          powerMeasure 1 2 {1} + powerMeasure 1 2 (Set.Ioi 1) := by
        rw [show Set.Ici (1 : ℝ) = insert 1 (Set.Ioi 1) from by ext t; simp [le_iff_eq_or_lt],
          ← Set.singleton_union]
        exact measure_union (Set.disjoint_singleton_left.mpr (lt_irrefl 1)) measurableSet_Ioi
      have hioi : powerMeasure 1 2 (Set.Ioi 1) = 0 := by
        have h := Measure.measureReal_Ioi_eq_one_sub_cdf (powerMeasure 1 2) 1
        rw [cdf_powerMeasure_of_ge zero_lt_one zero_lt_two le_rfl, sub_self,
          measureReal_eq_zero_iff] at h; exact h
      rw [h_eq, powerMeasure_absolutelyContinuous 1 2 Real.volume_singleton, hioi, zero_add]
    have hae0 : ∀ᵐ x ∂powerMeasure 1 2, 0 < x := by rw [ae_iff]; convert h0 using 2; ext x; simp
    have hae1 : ∀ᵐ x ∂powerMeasure 1 2, x < 1 := by rw [ae_iff]; convert h1 using 2; ext x; simp
    filter_upwards [hae0, hae1] with x hx0 hx1 using ⟨hx0, hx1⟩
  apply Measure.eq_of_cdf; ext t
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  split_ifs with ht0 ht1
  · have hae : ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic t) =ᵐ[powerMeasure 1 2] (∅ : Set ℝ) :=
      hae_mem.mono fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact ht0.trans_lt (sq_pos_of_pos hx.1)
    rw [measureReal_congr hae, measureReal_empty]
  · have hae : ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic t) =ᵐ[powerMeasure 1 2] Set.Iic (1 : ℝ) :=
      hae_mem.mono fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic]
        exact ⟨fun _ ↦ le_of_lt hx.2, fun _ ↦ by nlinarith [hx.1, hx.2]⟩
    rw [measureReal_congr hae, ← cdf_eq_real,
      cdf_powerMeasure_of_ge zero_lt_one zero_lt_two (le_refl (1 : ℝ))]
  · push Not at ht0 ht1
    have hae : ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic t) =ᵐ[powerMeasure 1 2] Set.Iic (Real.sqrt t) :=
      hae_mem.mono fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic]
        exact ⟨Real.le_sqrt_of_sq_le, fun hxs ↦ by
          have := mul_self_le_mul_self (le_of_lt hx.1) hxs
          rwa [← sq, Real.mul_self_sqrt ht0.le] at this⟩
    rw [measureReal_congr hae, ← cdf_eq_real, cdf_powerMeasure_of_mem_Ioo zero_lt_one zero_lt_two
      ⟨Real.sqrt_pos.mpr ht0, by rw [Real.sqrt_lt' zero_lt_one]; simpa using ht1⟩,
      div_one, Real.rpow_two, Real.sq_sqrt ht0.le]; ring

/-- Example 3.1 (`\label{ex3.1}`, Eq. 3.3, `manuscript.tex:679`): exact expectation of the
empirical WFGCPE with linear weight `ψ(x) = x` for a sample of size `n` from `K(x) = x²` on
`(0, 1)`. -/
theorem example3_1_power2_mean {n : ℕ} [NeZero n] {γ : ℝ} (hγ : 0 < γ) :
    ∫ T : Fin n → ℝ, empiricalWfCumPastEntropy T (fun x ↦ x) γ ⊤
      ∂(Measure.pi fun _ : Fin n ↦ powerMeasure 1 2) =
      (Real.Gamma (γ + 1))⁻¹ *
        ∑ l ∈ Finset.Ico 1 n,
          (1 / (2 * (1 + (n : ℝ)))) * ((l : ℝ) / n) * (-Real.log ((l : ℝ) / n)) ^ γ := by
  let _ := isProbabilityMeasure_powerMeasure zero_lt_one zero_lt_two
  rw [(uniformSpacing_transformed_moments (by fun_prop) map_power2_sq_eq_uniformMeasure
    (ae_linear_spacing_expansion powerMeasure_Iio_zero hγ)).1]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hn : 0 < 1 + (n : ℝ) := by positivity
  field_simp [hn.ne']

/-- Example 3.1 (`\label{ex3.1}`, repaired variance, `manuscript.tex:683`): exact variance of
the empirical WFGCPE with `ψ(x) = x` under `K(x) = x²` on `(0, 1)`, including the off-diagonal
Beta-spacing covariances `-1 / (4 (1 + n)² (2 + n))` omitted in Eq. (3.4). -/
theorem example3_1_power2_variance_repaired {n : ℕ} [NeZero n] {γ : ℝ} (hγ : 0 < γ) :
    Var[fun T : Fin n → ℝ ↦ empiricalWfCumPastEntropy T (fun x ↦ x) γ ⊤;
      Measure.pi fun _ : Fin n ↦ powerMeasure 1 2] =
      ((Real.Gamma (γ + 1))⁻¹) ^ 2 *
        (∑ l ∈ Finset.Ico 1 n,
            ((n : ℝ) / (4 * (1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ)))) *
              ((l : ℝ) / n) ^ 2 * (-Real.log ((l : ℝ) / n)) ^ (2 * γ) +
          ∑ l₁ ∈ Finset.Ico 1 n, ∑ l₂ ∈ (Finset.Ico 1 n).erase l₁,
            (-1 / (4 * (1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ)))) *
              (((l₁ : ℝ) / n) * (-Real.log ((l₁ : ℝ) / n)) ^ γ) *
              (((l₂ : ℝ) / n) * (-Real.log ((l₂ : ℝ) / n)) ^ γ)) := by
  let _ := isProbabilityMeasure_powerMeasure zero_lt_one zero_lt_two
  rw [(uniformSpacing_transformed_moments (by fun_prop) map_power2_sq_eq_uniformMeasure
    (ae_linear_spacing_expansion powerMeasure_Iio_zero hγ)).2]
  have hden : (1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ)) ≠ 0 := by positivity
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [mul_pow, mul_pow, rpow_two_mul_gamma_eq (Finset.mem_Ico.mp hl).2 γ]; field_simp [hden]; ring
  · refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    field_simp [hden]; ring

/-- Counterexample (Example 3.1, Eq. 3.4, `manuscript.tex:683`): at `n = 3, γ = 1`,
the true variance of `CPE_1^x(K̂_3)` under `K(x) = x²` differs from the paper's printed Eq. (3.4),
which omits the negative off-diagonal covariances between Beta spacings. -/
theorem example3_1_variance_erratum_counterexample :
    Var[fun T : Fin 3 → ℝ ↦ empiricalWfCumPastEntropy T (fun x ↦ x) 1 ⊤;
      Measure.pi fun _ : Fin 3 ↦ powerMeasure 1 2] ≠
      ((Real.Gamma ((1 : ℝ) + 1))⁻¹) ^ 2 *
        ∑ l ∈ Finset.Ico (1 : ℕ) 3,
          ((3 : ℝ) / (4 * (1 + (3 : ℝ)) ^ 2 * (2 + (3 : ℝ)))) *
            ((l : ℝ) / 3) ^ 2 * (-Real.log ((l : ℝ) / 3)) ^ (2 * (1 : ℝ)) := by
  rw [example3_1_power2_variance_repaired (n := 3) zero_lt_one]; intro heq
  have hgam : ((Real.Gamma ((1 : ℝ) + 1))⁻¹) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne')
  exact sum_Ico13_erratum_ne_zero 4 (by norm_num) (mul_left_cancel₀ hgam heq)

/-- Canonical 2-parameter Weibull probability measure with shape `2` and CDF
`K(x) = 1 - exp(-θ x²)` on `(0, ∞)` (`θ > 0`), defined as
`TauCeti.Probability.weibullMeasure 2 (1 / √θ)`. -/
def weibull2Measure (θ : ℝ) : Measure ℝ := TauCeti.Probability.weibullMeasure 2 (1 / Real.sqrt θ)

/-- `weibull2Measure θ` is a probability measure whenever `θ > 0`. -/
lemma isProbabilityMeasure_weibull2Measure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (weibull2Measure θ) :=
  TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two (by positivity)

/-- Cumulative distribution function of `weibull2Measure θ` (`θ > 0`):
`K(x) = 1 - exp(-θ x²)` for `x > 0` and `0` for `x ≤ 0`. -/
lemma cdf_weibull2Measure {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    cdf (weibull2Measure θ) x = if x ≤ 0 then 0 else 1 - Real.exp (-θ * x ^ 2) := by
  rw [weibull2Measure, TauCeti.Probability.cdf_weibullMeasure_eq zero_lt_two (by positivity)]
  split_ifs with hx
  · rfl
  · congr 2; rw [one_div, div_inv_eq_mul, Real.rpow_two, mul_pow, Real.sq_sqrt hθ.le]; ring

private lemma map_weibull2_sq_eq_expMeasure {θ : ℝ} (hθ : 0 < θ) :
    (weibull2Measure θ).map (fun x : ℝ ↦ x ^ 2) = expMeasure θ := by
  have _ := isProbabilityMeasure_weibull2Measure hθ
  have _ := isProbabilityMeasure_expMeasure hθ
  apply Measure.eq_of_cdf; ext t
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic, cdf_expMeasure_eq hθ]
  split_ifs with ht0
  · have hae : ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic t) =ᵐ[weibull2Measure θ] Set.Iic (Real.sqrt t) :=
      (TauCeti.Probability.ae_pos_weibullMeasure 2 (1 / Real.sqrt θ)).mono fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic]
        exact ⟨Real.le_sqrt_of_sq_le, fun hxs ↦ by
          have := mul_self_le_mul_self (le_of_lt hx) hxs
          rwa [← sq, Real.mul_self_sqrt ht0] at this⟩
    rw [measureReal_congr hae, ← cdf_eq_real]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [cdf_weibull2Measure hθ 0]
    · rw [cdf_weibull2Measure hθ (Real.sqrt t),
        ite_eq_right (not_le.mpr (Real.sqrt_pos.mpr ht_pos)), Real.sq_sqrt ht0]; congr 2; ring
  · push Not at ht0
    have hae : ((fun x : ℝ ↦ x ^ 2) ⁻¹' Set.Iic t) =ᵐ[weibull2Measure θ] (∅ : Set ℝ) :=
      (TauCeti.Probability.ae_pos_weibullMeasure 2 (1 / Real.sqrt θ)).mono fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact ht0.trans (sq_pos_of_pos hx)
    rw [measureReal_congr hae, measureReal_empty]

private lemma weibull2_Ico_laws {n : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    let P_W : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ weibull2Measure θ
    let D : ℕ → (Fin n → ℝ) → ℝ := fun l T ↦
      if hln : l < n then
        TauCeti.orderStatistic ⟨l, hln⟩ (fun i ↦ (T i) ^ 2) -
          TauCeti.orderStatistic ⟨l - 1, by omega⟩ (fun i ↦ (T i) ^ 2)
      else 0
    (∀ l ∈ Finset.Ico 1 n, HasLaw (D l) (expMeasure (θ * ((n : ℝ) - l))) P_W) ∧
      (∀ l ∈ Finset.Ico 1 n, MemLp (D l) 2 P_W) ∧
      (∀ l₁ ∈ Finset.Ico 1 n, ∀ l₂ ∈ (Finset.Ico 1 n).erase l₁, IndepFun (D l₁) (D l₂) P_W) ∧
      weibull2Measure θ (Set.Iio 0) = 0 := by
  intro P_W D
  let _ := isProbabilityMeasure_weibull2Measure hθ
  let _ := isProbabilityMeasure_expMeasure hθ
  set P_E : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure θ
  have hsq : Measurable (fun T : Fin n → ℝ ↦ fun i : Fin n ↦ (T i) ^ 2) := by fun_prop
  have hmap : P_W.map (fun T : Fin n → ℝ ↦ fun i ↦ (T i) ^ 2) = P_E := by
    rw [Measure.pi_map_pi fun _ ↦ (by fun_prop : AEMeasurable (fun x : ℝ ↦ x ^ 2) _)]
    simp_rw [map_weibull2_sq_eq_expMeasure hθ]; rfl
  obtain ⟨hind_e, hlaw_e⟩ := iIndepFun_expSpacing_and_hasLaw (n := n) hθ
  let E : Fin n → (Fin n → ℝ) → ℝ := fun j u ↦
    if _ : (j : ℕ) = 0 then TauCeti.orderStatistic j u
    else TauCeti.orderStatistic j u - TauCeti.orderStatistic ⟨(j : ℕ) - 1, by omega⟩ u
  have hE_meas : ∀ j : Fin n, Measurable (E j) := fun j ↦ by
    dsimp [E]; split_ifs
    · exact TauCeti.measurable_orderStatistic j
    · exact (TauCeti.measurable_orderStatistic j).sub (TauCeti.measurable_orderStatistic _)
  have hind_w : iIndepFun (fun j T ↦ E j (fun i ↦ (T i) ^ 2)) P_W := by
    change iIndepFun (fun j ↦ E j ∘ fun T i ↦ (T i) ^ 2) P_W
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦
      ((hE_meas j).comp hsq).aemeasurable]
    change Measure.map ((fun u j ↦ E j u) ∘ (fun T i ↦ (T i) ^ 2)) P_W = _
    rw [← Measure.map_map (Measurable.of_eval hE_meas) hsq, hmap,
      (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦
        (hE_meas j).aemeasurable).mp hind_e]
    exact Measure.pi_eq fun s _ ↦ by
      rw [Measure.pi_pi]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Measure.map_map (hE_meas j) hsq, hmap]
  have hlaw_D : ∀ l ∈ Finset.Ico 1 n, HasLaw (D l) (expMeasure (θ * ((n : ℝ) - l))) P_W := by
    intro l hl; have hm := Finset.mem_Ico.mp hl
    have h1 := (hlaw_e ⟨l, hm.2⟩).comp ⟨hsq.aemeasurable, hmap⟩
    simp only [show l ≠ 0 by omega, ↓reduceDIte, Nat.cast_sub hm.2.le] at h1
    convert h1 using 1; ext T; simp [D, hm.2]
  refine ⟨hlaw_D, fun l hl ↦ (hlaw_D l hl).memLp (TauCeti.Probability.memLp_id_expMeasure
    (mul_pos hθ (sub_pos.mpr (by exact_mod_cast (Finset.mem_Ico.mp hl).2)))),
    fun l₁ hl₁ l₂ hl₂ ↦ ?_, measure_mono_null Set.Iio_subset_Iic_self
      (TauCeti.Probability.weibullMeasure_Iic_zero 2 (1 / Real.sqrt θ))⟩
  have hl₁m := Finset.mem_Ico.mp hl₁
  have hl₂m := Finset.mem_Ico.mp (Finset.mem_of_mem_erase hl₂)
  have hne : (⟨l₁, hl₁m.2⟩ : Fin n) ≠ ⟨l₂, hl₂m.2⟩ := fun h ↦
    (Finset.ne_of_mem_erase hl₂).symm (congrArg Fin.val h)
  convert hind_w.indepFun hne using 1 <;>
    ext T <;> simp [D, E, hl₁m.2, hl₂m.2, show l₁ ≠ 0 by omega, show l₂ ≠ 0 by omega]

/-- Example 3.2 (Eq. 3.5, `manuscript.tex:722`): exact expectation of the empirical WFGCPE
with linear weight `ψ(x) = x` for a sample of size `n` from `K(x) = 1 - exp(-θ x²)` (`θ > 0`). -/
theorem example3_2_weibull_mean {n : ℕ} [NeZero n] {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) :
    ∫ T : Fin n → ℝ, empiricalWfCumPastEntropy T (fun x ↦ x) γ ⊤
      ∂(Measure.pi fun _ : Fin n ↦ weibull2Measure θ) = (Real.Gamma (γ + 1))⁻¹ *
        ∑ l ∈ Finset.Ico 1 n, (1 / (2 * θ * ((n : ℝ) - l))) * ((l : ℝ) / n) *
          (-Real.log ((l : ℝ) / n)) ^ γ := by
  let _ := isProbabilityMeasure_weibull2Measure hθ
  obtain ⟨hlaw_D, hmem_D, _, hweib0⟩ := weibull2_Ico_laws (n := n) hθ
  rw [integral_congr_ae (ae_linear_spacing_expansion hweib0 hγ), integral_const_mul_sum_mul
    (Finset.Ico 1 n) _ _ _ fun l hl ↦ (hmem_D l hl).integrable one_le_two]
  congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hr : 0 < θ * ((n : ℝ) - l) :=
    mul_pos hθ (sub_pos.mpr (by exact_mod_cast (Finset.mem_Ico.mp hl).2))
  let _ := isProbabilityMeasure_expMeasure hr
  rw [(hlaw_D l hl).integral_eq, TauCeti.Probability.integral_id_expMeasure hr]; field_simp [hr.ne']

/-- Example 3.2 (Eq. 3.6, `manuscript.tex:726`): exact variance of the empirical WFGCPE
with linear weight `ψ(x) = x` for a sample of size `n` from `K(x) = 1 - exp(-θ x²)` (`θ > 0`),
which holds without covariance corrections because exponential spacings are mutually independent. -/
theorem example3_2_weibull_variance {n : ℕ} [NeZero n] {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) :
    Var[fun T : Fin n → ℝ ↦ empiricalWfCumPastEntropy T (fun x ↦ x) γ ⊤;
      Measure.pi fun _ : Fin n ↦ weibull2Measure θ] = ((Real.Gamma (γ + 1))⁻¹) ^ 2 *
        ∑ l ∈ Finset.Ico 1 n, (1 / (4 * θ ^ 2 * ((n : ℝ) - l) ^ 2)) *
          ((l : ℝ) / n) ^ 2 * (-Real.log ((l : ℝ) / n)) ^ (2 * γ) := by
  let _ := isProbabilityMeasure_weibull2Measure hθ
  obtain ⟨hlaw_D, hmem_D, hind_D, hweib0⟩ := weibull2_Ico_laws (n := n) hθ
  let w : ℕ → ℝ := fun l ↦ (1 / 2 : ℝ) * (((l : ℝ) / n) * (-Real.log ((l : ℝ) / n)) ^ γ)
  rw [variance_congr (ae_linear_spacing_expansion hweib0 hγ),
    variance_const_mul_sum_mul (Finset.Ico 1 n) _ w _ hmem_D,
    Finset.sum_eq_zero fun l₁ hl₁ ↦ Finset.sum_eq_zero fun l₂ hl₂ ↦ by
      rw [(hind_D l₁ hl₁ l₂ hl₂).covariance_eq_zero (hmem_D l₁ hl₁)
        (hmem_D l₂ (Finset.mem_of_mem_erase hl₂)), mul_zero], add_zero]
  congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hr : 0 < θ * ((n : ℝ) - l) :=
    mul_pos hθ (sub_pos.mpr (by exact_mod_cast (Finset.mem_Ico.mp hl).2))
  let _ := isProbabilityMeasure_expMeasure hr
  rw [(hlaw_D l hl).variance_eq, TauCeti.Probability.variance_id_expMeasure hr]
  dsimp [w]; rw [mul_pow, mul_pow, rpow_two_mul_gamma_eq (Finset.mem_Ico.mp hl).2 γ]
  field_simp [hr.ne']; ring

private lemma map_cdf_eq_uniformMeasure_of_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : μ.map (cdf μ) = TauCeti.Probability.uniformMeasure 0 1 := by
  let _ : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  rw [Measure.cdf_map_eq_volume_restrict μ, TauCeti.Probability.uniformMeasure_eq_smul,
    sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- Almost-everywhere order-statistic spacing expansion for `CPE_γ^k(K̂_n)` on `(0, ∞)` when
`k` is a density for `K = cdf μ` on `(u, v)` (`Example 3.3`, `manuscript.tex:731`). -/
lemma example3_3_ae_expansion {n : ℕ} [NeZero n] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iic 0) = 0) {k : ℝ → ℝ}
    (hk_int : ∀ u v : ℝ, u ≤ v →
      IntegrableOn k (Set.Ioo u v) ∧ ∫ t in Set.Ioo u v, k t = cdf μ v - cdf μ u)
    {γ : ℝ} (hγ : 0 < γ) :
    (fun T : Fin n → ℝ ↦ empiricalWfCumPastEntropy T k γ ⊤) =ᵐ[
      Measure.pi fun _ : Fin n ↦ μ]
      fun T ↦ (Real.Gamma (γ + 1))⁻¹ *
        ∑ l ∈ Finset.Ico 1 n,
          (((l : ℝ) / n) * (-Real.log ((l : ℝ) / n)) ^ γ) *
            (if hln : l < n then
              TauCeti.orderStatistic ⟨l, hln⟩ (fun i ↦ cdf μ (T i)) -
                TauCeti.orderStatistic ⟨l - 1, by omega⟩ (fun i ↦ cdf μ (T i))
            else 0) := by
  set P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hae_pos : ∀ᵐ T ∂P, ∀ i : Fin n, 0 ≤ T i := ae_all_iff.mpr fun i ↦ by
    have hc := (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
    have hae0 : ∀ᵐ T ∂P, 0 < T i := by
      rw [ae_iff]; convert hμ0 using 1
      rw [← hc, Measure.map_apply (measurable_pi_apply i) measurableSet_Iic]; congr 1; ext T; simp
    exact hae0.mono fun T hT ↦ hT.le
  have hmono : ∀ (T : Fin n → ℝ) (l : ℕ) (hl : l ∈ Finset.Ico 1 n),
      T (Tuple.sort T ⟨l - 1, by have := Finset.mem_Ico.mp hl; omega⟩) ≤
        T (Tuple.sort T ⟨l, (Finset.mem_Ico.mp hl).2⟩) := fun T l hl ↦
    Tuple.monotone_sort T (Fin.mk_le_mk.mpr (by have := Finset.mem_Ico.mp hl; omega))
  filter_upwards [hae_pos] with T hT
  have hψ_int : ∀ l (hl : l ∈ Finset.Ico 1 n), IntegrableOn k
      (Set.Ioo (T (Tuple.sort T ⟨l - 1, by have := Finset.mem_Ico.mp hl; omega⟩))
        (T (Tuple.sort T ⟨l, (Finset.mem_Ico.mp hl).2⟩))) := fun l hl ↦
    (hk_int _ _ (hmono T l hl)).1
  rw [empiricalWfCumPastEntropy_def, wfCumPastEntropy_def,
    ← InformationTheory.weightedFracCumPastEntropy_def,
    InformationTheory.weightedFracCumPastEntropy_empiricalCdfOfFintype_eq T
      hT (fun _ ↦ le_top) hγ hψ_int,
    ← Finset.sum_attach (Finset.Ico 1 n) fun l ↦
      (((l : ℝ) / n) * (-Real.log ((l : ℝ) / n)) ^ γ) *
        (if hln : l < n then
          TauCeti.orderStatistic ⟨l, hln⟩ (fun i ↦ cdf μ (T i)) -
            TauCeti.orderStatistic ⟨l - 1, by omega⟩ (fun i ↦ cdf μ (T i))
        else 0)]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hln : l.1 < n := (Finset.mem_Ico.mp l.2).2
  rw [dite_eq_left hln, (hk_int _ _ (hmono T l.1 l.2)).2]
  change _ = _ * (TauCeti.orderStatistic ⟨l.1, hln⟩ ((cdf μ) ∘ T) -
    TauCeti.orderStatistic ⟨l.1 - 1, by omega⟩ ((cdf μ) ∘ T))
  rw [TauCeti.orderStatistic_comp_of_monotone (cdf μ) (monotone_cdf μ) ⟨l.1, hln⟩ T,
    TauCeti.orderStatistic_comp_of_monotone (cdf μ) (monotone_cdf μ) ⟨l.1 - 1, by omega⟩ T,
    ← TauCeti.orderStatistic_def ⟨l.1, hln⟩ T, ← TauCeti.orderStatistic_def ⟨l.1 - 1, by omega⟩ T]

/-- Example 3.3 (Eq. 3.7, `manuscript.tex:733`): exact expectation of the empirical WFGCPE on
`(0, ∞)` when the weight equals the population PDF `ψ(x) = k(x)` for a sample of size `n` from a
continuous nonnegative distribution `μ`. -/
theorem example3_3_general_pdf_mean {n : ℕ} [NeZero n] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {k : ℝ → ℝ}
    (hk_int : ∀ u v : ℝ, u ≤ v →
      IntegrableOn k (Set.Ioo u v) ∧ ∫ t in Set.Ioo u v, k t = cdf μ v - cdf μ u)
    {γ : ℝ} (hγ : 0 < γ) :
    ∫ T : Fin n → ℝ, empiricalWfCumPastEntropy T k γ ⊤
      ∂(Measure.pi fun _ : Fin n ↦ μ) = (Real.Gamma (γ + 1))⁻¹ *
        ∑ l ∈ Finset.Ico 1 n, (1 / (1 + (n : ℝ))) * ((l : ℝ) / n) *
          (-Real.log ((l : ℝ) / n)) ^ γ := by
  rw [(uniformSpacing_transformed_moments hcont.measurable (map_cdf_eq_uniformMeasure_of_continuous
    hcont) (example3_3_ae_expansion hμ0 hk_int hγ)).1]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Example 3.3 (repaired variance, `manuscript.tex:737`): exact variance of the empirical WFGCPE
on `(0, ∞)` when `ψ(x) = k(x)` under a continuous nonnegative distribution `μ`, including the
off-diagonal Beta-spacing covariances `-1 / ((1 + n)² (2 + n))` omitted in Eq. (3.8). -/
theorem example3_3_general_pdf_variance_repaired {n : ℕ} [NeZero n] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {k : ℝ → ℝ}
    (hk_int : ∀ u v : ℝ, u ≤ v →
      IntegrableOn k (Set.Ioo u v) ∧ ∫ t in Set.Ioo u v, k t = cdf μ v - cdf μ u)
    {γ : ℝ} (hγ : 0 < γ) :
    Var[fun T : Fin n → ℝ ↦ empiricalWfCumPastEntropy T k γ ⊤;
      Measure.pi fun _ : Fin n ↦ μ] = ((Real.Gamma (γ + 1))⁻¹) ^ 2 *
        (∑ l ∈ Finset.Ico 1 n, ((n : ℝ) / ((1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ)))) *
              ((l : ℝ) / n) ^ 2 * (-Real.log ((l : ℝ) / n)) ^ (2 * γ) +
          ∑ l₁ ∈ Finset.Ico 1 n, ∑ l₂ ∈ (Finset.Ico 1 n).erase l₁,
            (-1 / ((1 + (n : ℝ)) ^ 2 * (2 + (n : ℝ)))) *
              (((l₁ : ℝ) / n) * (-Real.log ((l₁ : ℝ) / n)) ^ γ) *
              (((l₂ : ℝ) / n) * (-Real.log ((l₂ : ℝ) / n)) ^ γ)) := by
  rw [(uniformSpacing_transformed_moments hcont.measurable (map_cdf_eq_uniformMeasure_of_continuous
    hcont) (example3_3_ae_expansion hμ0 hk_int hγ)).2]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [mul_pow, rpow_two_mul_gamma_eq (Finset.mem_Ico.mp hl).2 γ]; ring
  · refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_; ring

/-- Counterexample (Example 3.3, Eq. 3.8, `manuscript.tex:737`): at `n = 3, γ = 1`
for `μ = Unif(0, 1)` and PDF `k = 1_{(0, 1)}`, the true variance of `CPE_1^k(K̂_3)` on `(0, ∞)`
differs from the paper's printed Eq. (3.8), which omits the negative off-diagonal covariances
between Beta spacings. -/
theorem example3_3_variance_erratum_counterexample :
    Var[fun T : Fin 3 → ℝ ↦
        empiricalWfCumPastEntropy T ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 1 ⊤;
      Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.uniformMeasure 0 1] ≠
      ((Real.Gamma ((1 : ℝ) + 1))⁻¹) ^ 2 *
        ∑ l ∈ Finset.Ico (1 : ℕ) 3,
          ((3 : ℝ) / ((1 + (3 : ℝ)) ^ 2 * (2 + (3 : ℝ)))) *
            ((l : ℝ) / 3) ^ 2 * (-Real.log ((l : ℝ) / 3)) ^ (2 * (1 : ℝ)) := by
  let μ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  let k : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hμ0 : μ (Set.Iic 0) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      show Set.Iic (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ from by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨h1, h2a, _⟩; exact not_lt.mpr h1 h2a, measure_empty, mul_zero]
  have hcdf_eq : ∀ x : ℝ, cdf μ x = max 0 (min 1 x) := fun x ↦ by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · push Not at h1 h2; simp [h1.le, h2.le]
  have hcont : Continuous (cdf μ) := by
    rw [show cdf μ = fun x : ℝ ↦ max 0 (min 1 x) from funext hcdf_eq]; fun_prop
  have hk_int : ∀ u v : ℝ, u ≤ v → IntegrableOn k (Set.Ioo u v) ∧
      ∫ t in Set.Ioo u v, k t = cdf μ v - cdf μ u := fun u v huv ↦ by
    refine ⟨?_, ?_⟩
    · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
        (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [k, hx]
    · have hinter : Set.Ioo u v ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (max u 0) (min v 1) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, max_lt_iff, lt_min_iff]; tauto
      rw [← integral_indicator measurableSet_Ioo,
        show (Set.Ioo u v).indicator k =
          (Set.Ioo u v ∩ Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) from by
          ext t; dsimp [k]
          by_cases h1 : t ∈ Set.Ioo u v <;> by_cases h2 : t ∈ Set.Ioo (0 : ℝ) 1 <;> simp [h1, h2],
        integral_indicator (measurableSet_Ioo.inter measurableSet_Ioo), hinter,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal', hcdf_eq v, hcdf_eq u]
      simp only [max_def, min_def]; split_ifs <;> linarith
  rw [example3_3_general_pdf_variance_repaired (n := 3) hμ0 hcont hk_int zero_lt_one]; intro heq
  have hgam : ((Real.Gamma ((1 : ℝ) + 1))⁻¹) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne')
  have h1 := sum_Ico13_erratum_ne_zero 1 one_ne_zero; simp only [one_mul] at h1
  exact h1 (mul_left_cancel₀ hgam heq)

end Papers.arxiv_2106_10312
