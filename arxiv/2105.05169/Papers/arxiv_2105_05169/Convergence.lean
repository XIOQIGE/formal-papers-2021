module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
   Sultana Ben Aadi, Mourad El Ouali, "Generalized Nonlocal Robin Laplacian on Arbitrary
   Domains", arXiv:2105.05169 (v1), https://arxiv.org/abs/2105.05169, DOI:
   https://doi.org/10.1007/s00013-021-01663-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05169.MarkovDomination
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import PaperLib.Analysis.Semigroups.Approximation
import Mathlib.Topology.UrysohnsLemma

/-!
# Vague Convergence and High-Coupling Limits (`arXiv:2105.05169`, §6.1)

First half of Section 6 (`main.tex:638–685`, Trotter–Kato form-resolvent-to-semigroup bridge,
Proposition 6.1 on monotone vague convergence, and Example 6.2 including both the Case-1
counterexample at $(\kappa, \theta) = (0, 0)$ and the sharp capacity-charging theorem) from
Ait Oussaid, Akhlil, Ben Aadi, and El Ouali, *Generalized Nonlocal Robin Laplacian on Arbitrary
Domains* (`arXiv:2105.05169v1`).

## Main declarations

* `tendsto_semigroup_of_tendsto_form_resolvent`,
  `tendstoUniformlyOn_semigroup_of_tendsto_form_resolvent`: Trotter–Kato bridge from strong
  resolvent convergence of closed symmetric forms to strong semigroup convergence.
* `TendstoVague`, `proposition_6_1_monotone_increasing_resolvent`,
  `proposition_6_1_monotone_increasing_semigroup`,
  `proposition_6_1_monotone_decreasing_resolvent`,
  `proposition_6_1_monotone_decreasing_semigroup` (Proposition 6.1).
* `isSymmetricJumpMeasure_smul`, `isAdmissiblePair_smul`, `example_6_2_zero_counterexample`,
  `EnforcesDirichletBoundary`, `IsCapacityChargingMeasure`,
  `enforcesDirichletBoundary_of_isCapacityChargingMeasure`,
  `example_6_2_tendsto_dirichlet_resolvent`, `example_6_2_tendsto_dirichlet_semigroup`,
  `example_6_2_nonvacuous_witness` (Example 6.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05169

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 6: Convergences (`main.tex:638–685`) -/

section Section6

/-! #### Trotter–Kato Bridge for Closed Symmetric Forms (`main.tex:641–643`) -/

section TrotterKatoForms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong resolvent convergence at a single $\lambda_0 > 0$ for closed symmetric forms implies
compact-time uniform strong convergence of the associated $C_0$-contraction semigroups. -/
theorem tendstoUniformlyOn_semigroup_of_tendsto_form_resolvent
    (a : ℕ → Analysis.ClosedSymmetricForm H) (aLim : Analysis.ClosedSymmetricForm H)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres : ∀ f : H, Tendsto (fun n ↦ (a n).resolvent hlam₀ f) atTop
      (𝓝 (aLim.resolvent hlam₀ f)))
    (f : H) (r : ℝ) :
    TendstoUniformlyOn
      (fun (n : ℕ) (t : ℝ) ↦ (a n).semigroup.toStronglyContinuousSemigroup.realOperator t f)
      (fun t : ℝ ↦ aLim.semigroup.toStronglyContinuousSemigroup.realOperator t f)
      atTop (Icc 0 r) := by
  let S := aLim.semigroup.toStronglyContinuousSemigroup
  have hbLim := aLim.semigroup.hasGrowthBound
  have hb_n : ∀ n, (a n).semigroup.toStronglyContinuousSemigroup.HasGrowthBound 0 1 :=
    fun n ↦ (a n).semigroup.hasGrowthBound
  refine S.tendstoUniformlyOn_realOperator_of_tendsto_resolvent
    hbLim hb_n hlam₀ (fun x ↦ ?_) f r
  have heq_n (n : ℕ) :
      LinearPMap.resolvent (a n).semigroup.toStronglyContinuousSemigroup.generator lam₀ =
        (a n).resolvent hlam₀ := by
    rw [(a n).semigroup_generator_eq, (a n).resolvent_neg_operator_eq hlam₀]
  have heq_lim :
      LinearPMap.resolvent S.generator lam₀ = aLim.resolvent hlam₀ := by
    dsimp only [S]
    rw [aLim.semigroup_generator_eq, aLim.resolvent_neg_operator_eq hlam₀]
  rw [heq_lim]
  exact (hres x).congr fun n ↦ (DFunLike.congr_fun (heq_n n) x).symm

/-- Strong resolvent convergence at a single $\lambda_0 > 0$ for closed symmetric forms implies
pointwise strong semigroup convergence $T_n(t) f \to T(t) f$ for every $t \ge 0$ and $f \in H$. -/
theorem tendsto_semigroup_of_tendsto_form_resolvent
    (a : ℕ → Analysis.ClosedSymmetricForm H) (aLim : Analysis.ClosedSymmetricForm H)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hres : ∀ f : H, Tendsto (fun n ↦ (a n).resolvent hlam₀ f) atTop
      (𝓝 (aLim.resolvent hlam₀ f)))
    (t : ℝ≥0) (f : H) :
    Tendsto (fun n ↦ (a n).semigroup t f) atTop (𝓝 (aLim.semigroup t f)) := by
  let S := aLim.semigroup.toStronglyContinuousSemigroup
  have hbLim := aLim.semigroup.hasGrowthBound
  have hb_n : ∀ n, (a n).semigroup.toStronglyContinuousSemigroup.HasGrowthBound 0 1 :=
    fun n ↦ (a n).semigroup.hasGrowthBound
  refine S.tendsto_semigroup_of_tendsto_resolvent
    hbLim hb_n hlam₀ (fun x ↦ ?_) t f
  have heq_n (n : ℕ) :
      LinearPMap.resolvent (a n).semigroup.toStronglyContinuousSemigroup.generator lam₀ =
        (a n).resolvent hlam₀ := by
    rw [(a n).semigroup_generator_eq, (a n).resolvent_neg_operator_eq hlam₀]
  have heq_lim :
      LinearPMap.resolvent S.generator lam₀ = aLim.resolvent hlam₀ := by
    dsimp only [S]
    rw [aLim.semigroup_generator_eq, aLim.resolvent_neg_operator_eq hlam₀]
  rw [heq_lim]
  exact (hres x).congr fun n ↦ (DFunLike.congr_fun (heq_n n) x).symm

end TrotterKatoForms

/-! #### Proposition 6.1 (`main.tex:645–680`): Monotone Vague Convergence -/

section Proposition6_1

/-- Vague convergence of Borel measures: $\int f\,d\mu_n \to \int f\,d\mu$ for every compactly
supported continuous real-valued function $f \in C_c(X, \mathbb{R})$. -/
def TendstoVague {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μs : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ f : C_c(X, ℝ), Tendsto (fun n ↦ ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ))

theorem tendstoVague_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μs : ℕ → Measure X) (μ : Measure X) :
    TendstoVague μs μ ↔
      ∀ f : C_c(X, ℝ), Tendsto (fun n ↦ ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ)) :=
  Iff.rfl

private lemma iInter_thickening_inv_succ {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsClosed K) : (⋂ k : ℕ, Metric.thickening (((k : ℝ) + 1)⁻¹) K) = K := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (subset_iInter fun k ↦ Metric.self_subset_thickening (inv_pos.mpr (by positivity)) K)
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hmem := mem_iInter.mp hx k
  rw [Metric.mem_thickening_iff] at hmem
  obtain ⟨y, hyK, hxy⟩ := hmem
  exact ⟨y, hyK, hxy.trans (by simpa [one_div] using hk)⟩

private lemma tendsto_measure_thickening_of_isClosed {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : Set X} (hK : IsClosed K) :
    Tendsto (fun k : ℕ ↦ μ (Metric.thickening (((k : ℝ) + 1)⁻¹) K)) atTop (𝓝 (μ K)) := by
  have hanti : Antitone (fun k : ℕ ↦ Metric.thickening (((k : ℝ) + 1)⁻¹) K) := fun i j hij ↦
    Metric.thickening_mono
      (inv_anti₀ (by positivity : (0 : ℝ) < (i : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hij 1)) K
  have heq := tendsto_measure_iInter_atTop
    (fun k ↦ Metric.isOpen_thickening.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  rwa [iInter_thickening_inv_succ hK] at heq

private lemma measure_toReal_le_integral_of_one_on_compact {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) {χ : C(X, ℝ)} (hχ_cpt : HasCompactSupport χ)
    (hχ1 : EqOn χ 1 K) (hχ0 : ∀ x, 0 ≤ χ x) :
    (μ K).toReal ≤ ∫ x, χ x ∂μ := by
  have h1 : (μ K).toReal = ∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
    rw [integral_indicator_const _ hK.isClosed.measurableSet, smul_eq_mul, mul_one,
      measureReal_def]
  rw [h1]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hK.isClosed.measurableSet)
    (χ.continuous.integrable_of_hasCompactSupport hχ_cpt) fun x ↦ by
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]; change 1 ≤ χ x; rw [hχ1 hxK, Pi.one_apply]
      · rw [indicator_of_notMem hxK]; exact hχ0 x

private lemma integral_le_measure_toReal_of_tsupport_subset {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set X} (hU : IsOpen U) {χ : C(X, ℝ)} (hχ_cpt : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (hχ1 : ∀ x, χ x ≤ 1) :
    ∫ x, χ x ∂μ ≤ (μ U).toReal := by
  have h1 : (μ U).toReal = ∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
    rw [integral_indicator_const _ hU.measurableSet, smul_eq_mul, mul_one, measureReal_def]
  rw [h1]
  exact integral_mono (χ.continuous.integrable_of_hasCompactSupport hχ_cpt)
    ((integrable_const (1 : ℝ)).indicator hU.measurableSet) fun x ↦ by
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU]; exact hχ1 x
      · rw [indicator_of_notMem hxU]
        have hnot : x ∉ Function.support χ := fun hs' ↦ hxU (hχU (subset_tsupport _ hs'))
        rw [Function.notMem_support.mp hnot]

private lemma measure_le_of_eventually_le_vague {X : Type*} [MetricSpace X] [PolishSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {μs : ℕ → Measure X} {μ : Measure X}
    [IsFiniteMeasure ν] [∀ n, IsFiniteMeasure (μs n)] [IsFiniteMeasure μ]
    (hle : ∀ᶠ n in atTop, ν ≤ μs n) (hvague : TendstoVague μs μ) : ν ≤ μ := by
  rw [Measure.le_iff]
  intro s hs
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨K, hKs, hK_cpt, hrK⟩ := hs.exists_lt_isCompact hr
  have hK_le : ν K ≤ μ K := by
    have hlim_U : Tendsto (fun k : ℕ ↦ (μ (Metric.thickening (((k : ℝ) + 1)⁻¹) K)).toReal)
        atTop (𝓝 (μ K).toReal) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ K)).comp
        (tendsto_measure_thickening_of_isClosed μ hK_cpt.isClosed)
    have hreal_le : (ν K).toReal ≤ (μ K).toReal := by
      refine ge_of_tendsto hlim_U (Eventually.of_forall fun k ↦ ?_)
      let U : Set X := Metric.thickening (((k : ℝ) + 1)⁻¹) K
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      obtain ⟨χ, hχ1, hχ_cpt, hχU, hχ01⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK_cpt Metric.isOpen_thickening
          (Metric.self_subset_thickening hk_pos K)
      let f : C_c(X, ℝ) := ⟨χ, hχ_cpt⟩
      have hν_le : (ν K).toReal ≤ ∫ x, f x ∂ν :=
        measure_toReal_le_integral_of_one_on_compact ν hK_cpt hχ_cpt hχ1 fun x ↦ (hχ01 x).1
      have hμ_ge : ∫ x, f x ∂μ ≤ (μ U).toReal :=
        integral_le_measure_toReal_of_tsupport_subset μ Metric.isOpen_thickening hχ_cpt hχU
          fun x ↦ (hχ01 x).2
      have hmid : ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ :=
        ge_of_tendsto (hvague f) (hle.mono fun n hn ↦
          integral_mono_measure hn (Eventually.of_forall fun x ↦ (hχ01 x).1)
            (χ.continuous.integrable_of_hasCompactSupport hχ_cpt))
      exact hν_le.trans (hmid.trans hμ_ge)
    exact (ENNReal.toReal_le_toReal (measure_ne_top ν K) (measure_ne_top μ K)).mp hreal_le
  exact hrK.trans_le (hK_le.trans (measure_mono hKs))

private lemma measure_ge_of_eventually_ge_vague {X : Type*} [MetricSpace X] [PolishSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {μs : ℕ → Measure X} {μ : Measure X}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hge : ∀ᶠ n in atTop, μs n ≤ ν) (hvague : TendstoVague μs μ) : μ ≤ ν := by
  rw [Measure.le_iff]
  intro s hs
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨K, hKs, hK_cpt, hrK⟩ := hs.exists_lt_isCompact hr
  have hK_le : μ K ≤ ν K := by
    have hlim_U : Tendsto (fun k : ℕ ↦ (ν (Metric.thickening (((k : ℝ) + 1)⁻¹) K)).toReal)
        atTop (𝓝 (ν K).toReal) :=
      (ENNReal.tendsto_toReal (measure_ne_top ν K)).comp
        (tendsto_measure_thickening_of_isClosed ν hK_cpt.isClosed)
    have hreal_le : (μ K).toReal ≤ (ν K).toReal := by
      refine ge_of_tendsto hlim_U (Eventually.of_forall fun k ↦ ?_)
      let U : Set X := Metric.thickening (((k : ℝ) + 1)⁻¹) K
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      obtain ⟨χ, hχ1, hχ_cpt, hχU, hχ01⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK_cpt Metric.isOpen_thickening
          (Metric.self_subset_thickening hk_pos K)
      let f : C_c(X, ℝ) := ⟨χ, hχ_cpt⟩
      have hμ_le : (μ K).toReal ≤ ∫ x, f x ∂μ :=
        measure_toReal_le_integral_of_one_on_compact μ hK_cpt hχ_cpt hχ1 fun x ↦ (hχ01 x).1
      have hν_ge : ∫ x, f x ∂ν ≤ (ν U).toReal :=
        integral_le_measure_toReal_of_tsupport_subset ν Metric.isOpen_thickening hχ_cpt hχU
          fun x ↦ (hχ01 x).2
      have hmid : ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν :=
        le_of_tendsto (hvague f) (hge.mono fun n hn ↦
          integral_mono_measure hn (Eventually.of_forall fun x ↦ (hχ01 x).1)
            (χ.continuous.integrable_of_hasCompactSupport hχ_cpt))
      exact hμ_le.trans (hmid.trans hν_ge)
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ K) (measure_ne_top ν K)).mp hreal_le
  exact hrK.trans_le (hK_le.trans (measure_mono hKs))

private lemma measure_eq_iSup_of_monotone_vague {X : Type*} [MetricSpace X] [PolishSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (μs n)] [IsFiniteMeasure μ]
    (hmono : ∀ n, μs n ≤ μs (n + 1)) (hvague : TendstoVague μs μ)
    {A : Set X} (hA : MeasurableSet A) : μ A = ⨆ n, μs n A := by
  have hmono' : Monotone μs := monotone_nat_of_le_succ hmono
  have hle_μ (n : ℕ) : μs n ≤ μ :=
    measure_le_of_eventually_le_vague
      ((eventually_ge_atTop n).mono fun m hm ↦ hmono' hm) hvague
  have huniv_lim : Tendsto (fun n ↦ (μs n Set.univ).toReal) atTop (𝓝 (μ Set.univ).toReal) := by
    refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ Eventually.of_forall fun n ↦
      (ENNReal.toReal_mono (measure_ne_top μ _) (hle_μ n Set.univ)).trans_lt hy⟩
    by_cases hy0 : y < 0
    · exact Eventually.of_forall fun n ↦ hy0.trans_le ENNReal.toReal_nonneg
    push Not at hy0
    have hy_enn : ENNReal.ofReal y < μ Set.univ :=
      (ENNReal.ofReal_lt_iff_lt_toReal hy0 (measure_ne_top μ _)).mpr hy
    obtain ⟨K, -, hK_cpt, hK_gt⟩ := MeasurableSet.univ.exists_lt_isCompact hy_enn
    obtain ⟨χ, hχ1, hχ_cpt, -, hχ01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK_cpt isOpen_univ (subset_univ _)
    let f : C_c(X, ℝ) := ⟨χ, hχ_cpt⟩
    have hyK : y < (μ K).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hy0 (measure_ne_top μ K)).mp hK_gt
    have hK_int : (μ K).toReal ≤ ∫ x, f x ∂μ :=
      measure_toReal_le_integral_of_one_on_compact μ hK_cpt hχ_cpt hχ1 fun x ↦ (hχ01 x).1
    refine ((hvague f).eventually (lt_mem_nhds (hyK.trans_le hK_int))).mono
      fun n hn ↦ hn.trans_le ?_
    have h1 : (μs n Set.univ).toReal = ∫ _ : X, (1 : ℝ) ∂μs n := by
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
    rw [h1]
    exact integral_mono (χ.continuous.integrable_of_hasCompactSupport hχ_cpt)
      (integrable_const _) fun x ↦ (hχ01 x).2
  have hA_lim : Tendsto (fun n ↦ (μs n A).toReal) atTop (𝓝 (μ A).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp huniv_lim) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hleA : (μs n A).toReal ≤ (μ A).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ A) (hle_μ n A)
    have hleAc : (μs n Aᶜ).toReal ≤ (μ Aᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ Aᶜ) (hle_μ n Aᶜ)
    have hsplit_μ : (μ Set.univ).toReal = (μ A).toReal + (μ Aᶜ).toReal := by
      rw [← measure_add_measure_compl hA,
        ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ)]
    have hsplit_n : (μs n Set.univ).toReal = (μs n A).toReal + (μs n Aᶜ).toReal := by
      rw [← measure_add_measure_compl hA,
        ENNReal.toReal_add (measure_ne_top (μs n) A) (measure_ne_top (μs n) Aᶜ)]
    have hd := hN n hn
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hd ⊢
    linarith
  have hA_enn : Tendsto (fun n ↦ μs n A) atTop (𝓝 (μ A)) := by
    have h := ENNReal.tendsto_ofReal hA_lim
    rw [ENNReal.ofReal_toReal (measure_ne_top μ A)] at h
    exact h.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top (μs n) A)
  exact tendsto_nhds_unique hA_enn (tendsto_atTop_iSup fun m n hmn ↦ hmono' hmn A)

private lemma finset_sum_iSup_ennreal {α : Type*} (s : Finset α) (f : α → ℕ → ℝ≥0∞)
    (hmono : ∀ a ∈ s, Monotone (f a)) :
    (∑ a ∈ s, ⨆ n, f a n) = ⨆ n, ∑ a ∈ s, f a n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hbt ih =>
    have hm_t : ∀ a ∈ t, Monotone (f a) := fun a ha ↦ hmono a (Finset.mem_insert_of_mem ha)
    have hm_b : Monotone (f b) := hmono b (Finset.mem_insert_self b t)
    have hm_sum : Monotone (fun n ↦ ∑ a ∈ t, f a n) := fun i j hij ↦
      Finset.sum_le_sum fun a ha ↦ hm_t a ha hij
    simp_rw [Finset.sum_insert hbt]
    rw [ih hm_t, ENNReal.iSup_add_iSup_of_monotone hm_b hm_sum]

private lemma lintegral_eq_iSup_of_monotone_vague {X : Type*} [MetricSpace X] [PolishSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (μs n)] [IsFiniteMeasure μ]
    (hmono : ∀ n, μs n ≤ μs (n + 1)) (hvague : TendstoVague μs μ)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂μ = ⨆ n, ∫⁻ x, g x ∂μs n := by
  have hmono' : Monotone μs := monotone_nat_of_le_succ hmono
  have hsf (s : SimpleFunc X ℝ≥0∞) : s.lintegral μ = ⨆ n, s.lintegral (μs n) := by
    simp only [SimpleFunc.lintegral]
    have hterm (v : ℝ≥0∞) : v * μ (s ⁻¹' {v}) = ⨆ n, v * μs n (s ⁻¹' {v}) := by
      rw [measure_eq_iSup_of_monotone_vague hmono hvague (s.measurableSet_fiber v),
        ENNReal.mul_iSup]
    simp_rw [hterm]
    exact finset_sum_iSup_ennreal s.range (fun v n ↦ v * μs n (s ⁻¹' {v}))
      fun v _ i j hij ↦ mul_le_mul_of_nonneg_left (hmono' hij _) zero_le
  rw [lintegral_eq_iSup_eapprox_lintegral hg]
  simp_rw [hsf]
  rw [iSup_comm]
  simp_rw [← lintegral_eq_iSup_eapprox_lintegral hg]

private lemma tendsto_integral_of_decreasing_vague_bounded {X : Type*} [MetricSpace X]
    [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (μs n)] [IsFiniteMeasure μ]
    (hanti : ∀ n, μs (n + 1) ≤ μs n) (hvague : TendstoVague μs μ)
    {g : C(X, ℝ)} {M : ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgM : ∀ x, g x ≤ M) :
    Tendsto (fun n ↦ ∫ x, g x ∂μs n) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hanti' : Antitone μs := antitone_nat_of_succ_le hanti
  have hμ_le0 : μ ≤ μs 0 :=
    measure_ge_of_eventually_ge_vague
      (Eventually.of_forall fun n ↦ hanti' (Nat.zero_le n)) hvague
  by_cases hX : Nonempty X; swap
  · rw [not_nonempty_iff] at hX
    simp only [integral_of_isEmpty, tendsto_const_nhds]
  obtain ⟨x₀⟩ := hX
  have hM_nn : 0 ≤ M := (hg0 x₀).trans (hgM x₀)
  let B : ℝ := M + 1
  have hB_pos : 0 < B := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (3 * B)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hexK : ∃ K : Set X, IsCompact K ∧ (μs 0 Kᶜ).toReal ≤ δ := by
    by_cases hsmall : (μs 0 Set.univ).toReal ≤ δ
    · exact ⟨∅, isCompact_empty, by simpa using hsmall⟩
    push Not at hsmall
    have hlt_enn : ENNReal.ofReal ((μs 0 Set.univ).toReal - δ) < μs 0 Set.univ := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top (μs 0) _)]
      linarith
    obtain ⟨K, -, hK_cpt, hK_gt⟩ := MeasurableSet.univ.exists_lt_isCompact hlt_enn
    refine ⟨K, hK_cpt, ?_⟩
    have hK_real : (μs 0 Set.univ).toReal - δ < (μs 0 K).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top (μs 0) K)).mp hK_gt
    have hsplit : (μs 0 Set.univ).toReal = (μs 0 K).toReal + (μs 0 Kᶜ).toReal := by
      rw [← measure_add_measure_compl hK_cpt.isClosed.measurableSet,
        ENNReal.toReal_add (measure_ne_top (μs 0) K) (measure_ne_top (μs 0) Kᶜ)]
    linarith
  obtain ⟨K, hK_cpt, hK_tail⟩ := hexK
  obtain ⟨χ, hχ1, hχ_cpt, -, hχ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK_cpt isOpen_univ (subset_univ _)
  let fc : C_c(X, ℝ) := ⟨χ * g, HasCompactSupport.mul_right hχ_cpt⟩
  have htail_bound (ν : Measure X) [IsFiniteMeasure ν] (hν : ν ≤ μs 0) :
      |∫ x, g x ∂ν - ∫ x, fc x ∂ν| ≤ B * δ := by
    have hint_g : Integrable g ν :=
      (integrable_const M).mono' g.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg0 x)]; exact hgM x)
    have hint_fc : Integrable (fun x ↦ fc x) ν :=
      (χ * g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.mul_right hχ_cpt)
    rw [← integral_sub hint_g hint_fc]
    have hdiff_nn : ∀ x, 0 ≤ g x - fc x := fun x ↦ by
      change 0 ≤ g x - χ x * g x
      nlinarith [hg0 x, (hχ01 x).2]
    have hdiff_le : ∀ x, g x - fc x ≤ Kᶜ.indicator (fun _ ↦ B) x := fun x ↦ by
      change g x - χ x * g x ≤ _
      by_cases hxK : x ∈ K
      · have hxKc : x ∉ Kᶜ := not_not.mpr hxK
        rw [indicator_of_notMem hxKc, hχ1 hxK, Pi.one_apply, one_mul, sub_self]
      · rw [indicator_of_mem hxK]
        have h1 : g x - χ x * g x = (1 - χ x) * g x := by ring
        rw [h1]
        have h2 : (1 - χ x) * g x ≤ 1 * M :=
          mul_le_mul (by linarith [(hχ01 x).1]) (hgM x) (hg0 x) zero_le_one
        dsimp only [B]; linarith
    rw [abs_of_nonneg (integral_nonneg hdiff_nn)]
    calc ∫ x, (g x - fc x) ∂ν
        ≤ ∫ x, Kᶜ.indicator (fun _ ↦ B) x ∂ν :=
          integral_mono (hint_g.sub hint_fc)
            ((integrable_const B).indicator hK_cpt.isClosed.measurableSet.compl) hdiff_le
      _ = B * (ν Kᶜ).toReal := by
          rw [integral_indicator_const _ hK_cpt.isClosed.measurableSet.compl, smul_eq_mul,
            mul_comm, measureReal_def]
      _ ≤ B * (μs 0 Kᶜ).toReal :=
          mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (measure_ne_top (μs 0) Kᶜ) (hν Kᶜ)) hB_pos.le
      _ ≤ B * δ := mul_le_mul_of_nonneg_left hK_tail hB_pos.le
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hvague fc)) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have ht1 := htail_bound (μs n) (hanti' (Nat.zero_le n))
  have ht2 := htail_bound μ hμ_le0
  have hmid := hN n hn
  rw [Real.dist_eq] at hmid ⊢
  have hBδ : B * δ = ε / 3 := by dsimp only [δ]; field_simp
  have htri : |∫ x, g x ∂μs n - ∫ x, g x ∂μ| ≤
      |∫ x, g x ∂μs n - ∫ x, fc x ∂μs n| +
      |∫ x, fc x ∂μs n - ∫ x, fc x ∂μ| +
      |∫ x, g x ∂μ - ∫ x, fc x ∂μ| := by
    have h1 := abs_sub_le (∫ x, g x ∂μs n) (∫ x, fc x ∂μs n) (∫ x, g x ∂μ)
    have h2 := abs_sub_le (∫ x, fc x ∂μs n) (∫ x, fc x ∂μ) (∫ x, g x ∂μ)
    rw [abs_sub_comm (∫ x, fc x ∂μ) (∫ x, g x ∂μ)] at h2
    linarith
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma nonlocalForm_le_of_measure_le {Ω : Opens E}
    {κ₁ κ₂ : Measure (Boundary Ω)} {θ₁ θ₂ : Measure (OffDiagBoundary Ω)}
    (hsym₁ : IsSymmetricJumpMeasure θ₁) (hadm₁ : IsAdmissiblePair κ₁ θ₁)
    (hsym₂ : IsSymmetricJumpMeasure θ₂) (hadm₂ : IsAdmissiblePair κ₂ θ₂)
    (hκ : κ₁ ≤ κ₂) (hθ : θ₁ ≤ θ₂) :
    nonlocalRobinClosedForm Ω κ₁ θ₁ hsym₁ hadm₁ ≤
      nonlocalRobinClosedForm Ω κ₂ θ₂ hsym₂ hadm₂ := by
  have hw1p {u : W1p volume Ω 2} (hu : u ∈ closedDomainW1p Ω κ₂ θ₂ hsym₂ hadm₂) :
      u ∈ closedDomainW1p Ω κ₁ θ₁ hsym₁ hadm₁ := by
    obtain ⟨ht_u, hku, htu⟩ := mem_closedDomainW1p_iff.mp hu
    exact mem_closedDomainW1p_iff.mpr ⟨ht_u, hku.mono_measure hκ, htu.mono_measure hθ⟩
  have hdom : (nonlocalRobinClosedForm Ω κ₂ θ₂ hsym₂ hadm₂).domain ≤
      (nonlocalRobinClosedForm Ω κ₁ θ₁ hsym₁ hadm₁).domain := fun f hf ↦ by
    rw [nonlocalRobinClosedForm_domain] at hf ⊢
    obtain ⟨u, hu, rfl⟩ := mem_closedDomain_iff.mp hf
    exact mem_closedDomain_iff.mpr ⟨u, hw1p hu, rfl⟩
  refine ⟨hdom, fun v ↦ ?_⟩
  have hv_mem : (v : L2Omega Ω) ∈ closedDomain Ω κ₂ θ₂ hsym₂ hadm₂ := by
    rw [← nonlocalRobinClosedForm_domain]; exact v.2
  obtain ⟨u, hu₂, huv⟩ := mem_closedDomain_iff.mp hv_mem
  have hu₁ := hw1p hu₂
  obtain ⟨ht_u, hku₂, htu₂⟩ := mem_closedDomainW1p_iff.mp hu₂
  have hv₂_eq : v = ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu₂⟩ :=
    Subtype.ext huv.symm
  have hv₁_eq : (⟨(v : L2Omega Ω), hdom v.2⟩ :
      (nonlocalRobinClosedForm Ω κ₁ θ₁ hsym₁ hadm₁).domain) =
      ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu₁⟩ :=
    Subtype.ext huv.symm
  rw [hv₁_eq, hv₂_eq,
    nonlocalRobinClosedForm_apply_diag_w1p hsym₁ hadm₁ hu₁ ht_u,
    nonlocalRobinClosedForm_apply_diag_w1p hsym₂ hadm₂ hu₂ ht_u]
  have hk_le := integral_mono_measure hκ (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hku₂.integrable_sq
  have ht_le := integral_mono_measure hθ (Eventually.of_forall fun _ ↦ sq_nonneg _)
    htu₂.integrable_sq
  linarith

/-- Proposition 6.1 (monotone increasing strong resolvent convergence, `main.tex:645–680`): if
$(\kappa_n, \theta_n)$ and $(\kappa, \theta)$ are finite Borel admissible pairs on $\Omega$ with
$(\kappa_n, \theta_n)$ monotone increasing and converging vaguely to $(\kappa, \theta)$, then
$\Delta_{\kappa_n, \theta_n} \to \Delta_{\kappa, \theta}$ in the strong resolvent sense. -/
theorem proposition_6_1_monotone_increasing_resolvent {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E))
    (κs : ℕ → Measure (Boundary Ω)) (θs : ℕ → Measure (OffDiagBoundary Ω))
    [∀ n, IsFiniteMeasure (κs n)] [∀ n, IsFiniteMeasure (θs n)]
    (hsym_n : ∀ n, IsSymmetricJumpMeasure (θs n)) (hadm_n : ∀ n, IsAdmissiblePair (κs n) (θs n))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    [IsFiniteMeasure κ] [IsFiniteMeasure θ]
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    (hmono_κ : ∀ n, κs n ≤ κs (n + 1)) (hmono_θ : ∀ n, θs n ≤ θs (n + 1))
    (hvague_κ : TendstoVague κs κ) (hvague_θ : TendstoVague θs θ)
    {lam : ℝ} (hlam : 0 < lam) (f : L2Omega Ω) :
    Tendsto (fun n ↦ nonlocalRobinResolvent Ω (κs n) (θs n) (hsym_n n) (hadm_n n) hlam f)
      atTop (𝓝 (nonlocalRobinResolvent Ω κ θ hsym hadm hlam f)) := by
  have : CompactSpace (Boundary Ω) := compactSpace_boundary hΩ
  simp_rw [nonlocalRobinResolvent_eq]
  let a : ℕ → Analysis.ClosedSymmetricForm (L2Omega Ω) :=
    fun n ↦ nonlocalRobinClosedForm Ω (κs n) (θs n) (hsym_n n) (hadm_n n)
  let aLim : Analysis.ClosedSymmetricForm (L2Omega Ω) :=
    nonlocalRobinClosedForm Ω κ θ hsym hadm
  have hκ_le (n : ℕ) : κs n ≤ κ :=
    measure_le_of_eventually_le_vague
      ((eventually_ge_atTop n).mono fun m hm ↦ monotone_nat_of_le_succ hmono_κ hm) hvague_κ
  have hθ_le (n : ℕ) : θs n ≤ θ :=
    measure_le_of_eventually_le_vague
      ((eventually_ge_atTop n).mono fun m hm ↦ monotone_nat_of_le_succ hmono_θ hm) hvague_θ
  have hle_form (n : ℕ) : a n ≤ aLim :=
    nonlocalForm_le_of_measure_le (hsym_n n) (hadm_n n) hsym hadm (hκ_le n) (hθ_le n)
  refine Analysis.ClosedSymmetricForm.tendsto_resolvent_of_monotone_increasing a aLim
    (fun n ↦ nonlocalForm_le_of_measure_le (hsym_n n) (hadm_n n) (hsym_n (n + 1)) (hadm_n (n + 1))
      (hmono_κ n) (hmono_θ n))
    hle_form (fun x ↦ ?_) (fun v ↦ ?_) hlam f
  · refine ⟨fun hx ↦ ⟨fun n ↦ (hle_form n).1 hx, aLim.form ⟨x, hx⟩ ⟨x, hx⟩, ?_⟩,
      fun ⟨hmem, B, hB⟩ ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩; exact (hle_form n).2 ⟨x, hx⟩
    · have hx0 : x ∈ closedDomain Ω (κs 0) (θs 0) (hsym_n 0) (hadm_n 0) := by
        rw [← nonlocalRobinClosedForm_domain]; exact hmem 0
      obtain ⟨u, hu0, hux⟩ := mem_closedDomain_iff.mp hx0
      obtain ⟨ht_u, _, _⟩ := mem_closedDomainW1p_iff.mp hu0
      have hu_n (n : ℕ) : u ∈ closedDomainW1p Ω (κs n) (θs n) (hsym_n n) (hadm_n n) := by
        have hxn : x ∈ closedDomain Ω (κs n) (θs n) (hsym_n n) (hadm_n n) := by
          rw [← nonlocalRobinClosedForm_domain]; exact hmem n
        obtain ⟨u', hu', hu'x⟩ := mem_closedDomain_iff.mp hxn
        have heq : u' = u := TauCeti.W1p.ext_value (hu'x.trans hux.symm)
        rwa [← heq]
      have hform_n (n : ℕ) :
          ‖W1p.gradient u‖ ^ 2 + ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2 ∂κs n +
            ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ∂θs n ≤ B := by
        have hbn : (a n).form ⟨x, hmem n⟩ ⟨x, hmem n⟩ ≤ B := hB ⟨n, rfl⟩
        have hsub : (⟨x, hmem n⟩ : (a n).domain) =
            ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain (hu_n n)⟩ :=
          Subtype.ext hux.symm
        rwa [hsub, nonlocalRobinClosedForm_apply_diag_w1p (hsym_n n) (hadm_n n) (hu_n n) ht_u]
          at hbn
      have hU_sq_meas :
          Measurable (fun z ↦ ENNReal.ofReal ((rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2)) :=
        ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).pow_const 2).ennreal_ofReal
      have hJ_sq_meas : Measurable (fun q ↦ ENNReal.ofReal ((rqcJump Ω ⟨u, ht_u⟩ q) ^ 2)) :=
        ((measurable_rqcJump Ω ⟨u, ht_u⟩).pow_const 2).ennreal_ofReal
      have hku : MemLp (rqcBoundaryTrace Ω ⟨u, ht_u⟩) 2 κ := by
        rw [memLp_two_iff_integrable_sq
          (measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).aestronglyMeasurable]
        refine (lintegral_ofReal_ne_top_iff_integrable
          ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp ?_
        rw [lintegral_eq_iSup_of_monotone_vague hmono_κ hvague_κ hU_sq_meas]
        refine ((iSup_le fun n ↦ ?_ : _ ≤ ENNReal.ofReal B).trans_lt ENNReal.ofReal_lt_top).ne
        obtain ⟨_, hkn, htn⟩ := mem_closedDomainW1p_iff.mp (hu_n n)
        rw [← ofReal_integral_eq_lintegral_ofReal hkn.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (by linarith [hform_n n, sq_nonneg ‖W1p.gradient u‖,
            integral_nonneg (μ := θs n) (fun q ↦ sq_nonneg (rqcJump Ω ⟨u, ht_u⟩ q))])
      have htu : MemLp (rqcJump Ω ⟨u, ht_u⟩) 2 θ := by
        rw [memLp_two_iff_integrable_sq (measurable_rqcJump Ω ⟨u, ht_u⟩).aestronglyMeasurable]
        refine (lintegral_ofReal_ne_top_iff_integrable
          ((measurable_rqcJump Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp ?_
        rw [lintegral_eq_iSup_of_monotone_vague hmono_θ hvague_θ hJ_sq_meas]
        refine ((iSup_le fun n ↦ ?_ : _ ≤ ENNReal.ofReal B).trans_lt ENNReal.ofReal_lt_top).ne
        obtain ⟨_, hkn, htn⟩ := mem_closedDomainW1p_iff.mp (hu_n n)
        rw [← ofReal_integral_eq_lintegral_ofReal htn.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (by linarith [hform_n n, sq_nonneg ‖W1p.gradient u‖,
            integral_nonneg (μ := κs n) (fun z ↦ sq_nonneg (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z))])
      rw [← hux]
      exact value_mem_nonlocalRobinClosedForm_domain (mem_closedDomainW1p_iff.mpr ⟨ht_u, hku, htu⟩)
  · have hv_mem : (v : L2Omega Ω) ∈ closedDomain Ω κ θ hsym hadm := by
      rw [← nonlocalRobinClosedForm_domain]; exact v.2
    obtain ⟨u, hu_lim, huv⟩ := mem_closedDomain_iff.mp hv_mem
    obtain ⟨ht_u, hku, htu⟩ := mem_closedDomainW1p_iff.mp hu_lim
    have hu_n (n : ℕ) : u ∈ closedDomainW1p Ω (κs n) (θs n) (hsym_n n) (hadm_n n) :=
      mem_closedDomainW1p_iff.mpr
        ⟨ht_u, hku.mono_measure (hκ_le n), htu.mono_measure (hθ_le n)⟩
    have hκ_int : Tendsto (fun n ↦ ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2 ∂κs n)
        atTop (𝓝 (∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2 ∂κ)) := by
      have hm : Measurable (fun z ↦ ENNReal.ofReal ((rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2)) :=
        ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).pow_const 2).ennreal_ofReal
      have hsup := lintegral_eq_iSup_of_monotone_vague hmono_κ hvague_κ hm
      have hfin : (∫⁻ z, ENNReal.ofReal ((rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2) ∂κ) ≠ ⊤ :=
        (lintegral_ofReal_ne_top_iff_integrable
          ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hku.integrable_sq
      have ht_enn : Tendsto
          (fun n ↦ ∫⁻ z, ENNReal.ofReal ((rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2) ∂κs n)
          atTop (𝓝 (∫⁻ z, ENNReal.ofReal ((rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2) ∂κ)) := by
        rw [hsup]
        exact tendsto_atTop_iSup fun i j hij ↦
          lintegral_mono' (monotone_nat_of_le_succ hmono_κ hij) le_rfl
      have ht_real := (ENNReal.tendsto_toReal hfin).comp ht_enn
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable]
      exact ht_real.congr fun n ↦
        (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable).symm
    have hθ_int : Tendsto (fun n ↦ ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ∂θs n)
        atTop (𝓝 (∫ q, (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ∂θ)) := by
      have hm : Measurable (fun q ↦ ENNReal.ofReal ((rqcJump Ω ⟨u, ht_u⟩ q) ^ 2)) :=
        ((measurable_rqcJump Ω ⟨u, ht_u⟩).pow_const 2).ennreal_ofReal
      have hsup := lintegral_eq_iSup_of_monotone_vague hmono_θ hvague_θ hm
      have hfin : (∫⁻ q, ENNReal.ofReal ((rqcJump Ω ⟨u, ht_u⟩ q) ^ 2) ∂θ) ≠ ⊤ :=
        (lintegral_ofReal_ne_top_iff_integrable
          ((measurable_rqcJump Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr htu.integrable_sq
      have ht_enn : Tendsto
          (fun n ↦ ∫⁻ q, ENNReal.ofReal ((rqcJump Ω ⟨u, ht_u⟩ q) ^ 2) ∂θs n)
          atTop (𝓝 (∫⁻ q, ENNReal.ofReal ((rqcJump Ω ⟨u, ht_u⟩ q) ^ 2) ∂θ)) := by
        rw [hsup]
        exact tendsto_atTop_iSup fun i j hij ↦
          lintegral_mono' (monotone_nat_of_le_succ hmono_θ hij) le_rfl
      have ht_real := (ENNReal.tendsto_toReal hfin).comp ht_enn
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((measurable_rqcJump Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable]
      exact ht_real.congr fun n ↦
        (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((measurable_rqcJump Ω ⟨u, ht_u⟩).pow_const 2).aestronglyMeasurable).symm
    have hsum := ((tendsto_const_nhds (x := ‖W1p.gradient u‖ ^ 2)).add hκ_int).add hθ_int
    have hv_lim_eq : v = ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_lim⟩ :=
      Subtype.ext huv.symm
    rw [hv_lim_eq, nonlocalRobinClosedForm_apply_diag_w1p hsym hadm hu_lim ht_u]
    exact hsum.congr fun n ↦
      (nonlocalRobinClosedForm_apply_diag_w1p (hsym_n n) (hadm_n n) (hu_n n) ht_u).symm

/-- Proposition 6.1 (monotone increasing strong semigroup convergence, `main.tex:641–648`): under
the hypotheses of `proposition_6_1_monotone_increasing_resolvent`,
$e^{t\Delta_{\kappa_n, \theta_n}} f \to e^{t\Delta_{\kappa, \theta}} f$ strongly in $L^2(\Omega)$
for every $t \ge 0$ and $f \in L^2(\Omega)$. -/
theorem proposition_6_1_monotone_increasing_semigroup {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E))
    (κs : ℕ → Measure (Boundary Ω)) (θs : ℕ → Measure (OffDiagBoundary Ω))
    [∀ n, IsFiniteMeasure (κs n)] [∀ n, IsFiniteMeasure (θs n)]
    (hsym_n : ∀ n, IsSymmetricJumpMeasure (θs n)) (hadm_n : ∀ n, IsAdmissiblePair (κs n) (θs n))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    [IsFiniteMeasure κ] [IsFiniteMeasure θ]
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    (hmono_κ : ∀ n, κs n ≤ κs (n + 1)) (hmono_θ : ∀ n, θs n ≤ θs (n + 1))
    (hvague_κ : TendstoVague κs κ) (hvague_θ : TendstoVague θs θ)
    (t : ℝ≥0) (f : L2Omega Ω) :
    Tendsto (fun n ↦ nonlocalRobinSemigroup Ω (κs n) (θs n) (hsym_n n) (hadm_n n) t f)
      atTop (𝓝 (nonlocalRobinSemigroup Ω κ θ hsym hadm t f)) := by
  simp_rw [nonlocalRobinSemigroup_eq]
  refine tendsto_semigroup_of_tendsto_form_resolvent
    (fun n ↦ nonlocalRobinClosedForm Ω (κs n) (θs n) (hsym_n n) (hadm_n n))
    (nonlocalRobinClosedForm Ω κ θ hsym hadm) zero_lt_one (fun g ↦ ?_) t f
  simpa only [nonlocalRobinResolvent_eq] using
    proposition_6_1_monotone_increasing_resolvent hΩ κs θs hsym_n hadm_n κ θ hsym hadm
      hmono_κ hmono_θ hvague_κ hvague_θ zero_lt_one g

/-- Proposition 6.1 (monotone decreasing strong resolvent convergence, `main.tex:645–680`): on a
bounded open set $\Omega$, if $(\kappa_n, \theta_n)$ and $(\kappa, \theta)$ are finite Borel
admissible pairs with $(\kappa_n, \theta_n)$ monotone decreasing and converging vaguely to
$(\kappa, \theta)$, then $\Delta_{\kappa_n, \theta_n} \to \Delta_{\kappa, \theta}$ in the strong
resolvent sense. -/
theorem proposition_6_1_monotone_decreasing_resolvent {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E))
    (κs : ℕ → Measure (Boundary Ω)) (θs : ℕ → Measure (OffDiagBoundary Ω))
    [∀ n, IsFiniteMeasure (κs n)] [∀ n, IsFiniteMeasure (θs n)]
    (hsym_n : ∀ n, IsSymmetricJumpMeasure (θs n)) (hadm_n : ∀ n, IsAdmissiblePair (κs n) (θs n))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    [IsFiniteMeasure κ] [IsFiniteMeasure θ]
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    (hanti_κ : ∀ n, κs (n + 1) ≤ κs n) (hanti_θ : ∀ n, θs (n + 1) ≤ θs n)
    (hvague_κ : TendstoVague κs κ) (hvague_θ : TendstoVague θs θ)
    {lam : ℝ} (hlam : 0 < lam) (f : L2Omega Ω) :
    Tendsto (fun n ↦ nonlocalRobinResolvent Ω (κs n) (θs n) (hsym_n n) (hadm_n n) hlam f)
      atTop (𝓝 (nonlocalRobinResolvent Ω κ θ hsym hadm hlam f)) := by
  have : CompactSpace (Boundary Ω) := compactSpace_boundary hΩ
  have : IsFiniteMeasure (hatTheta θ) := (isFiniteMeasure_hatTheta_iff θ).mpr inferInstance
  simp_rw [nonlocalRobinResolvent_eq]
  let a : ℕ → Analysis.ClosedSymmetricForm (L2Omega Ω) :=
    fun n ↦ nonlocalRobinClosedForm Ω (κs n) (θs n) (hsym_n n) (hadm_n n)
  let aLim : Analysis.ClosedSymmetricForm (L2Omega Ω) :=
    nonlocalRobinClosedForm Ω κ θ hsym hadm
  have hκ_ge (n : ℕ) : κ ≤ κs n :=
    measure_ge_of_eventually_ge_vague
      ((eventually_ge_atTop n).mono fun m hm ↦ antitone_nat_of_succ_le hanti_κ hm) hvague_κ
  have hθ_ge (n : ℕ) : θ ≤ θs n :=
    measure_ge_of_eventually_ge_vague
      ((eventually_ge_atTop n).mono fun m hm ↦ antitone_nat_of_succ_le hanti_θ hm) hvague_θ
  have hC_lim : preDomain Ω κ θ ≤ aLim.domain :=
    preDomain_le_nonlocalRobinClosedForm_domain hsym hadm
  have hC_n (n : ℕ) : preDomain Ω κ θ ≤ (a n).domain := fun x hx ↦ by
    obtain ⟨u, hu_pre, rfl⟩ := mem_preDomain_iff.mp hx
    have hu_cc := (mem_preDomainW1p_iff.mp hu_pre).choose
    exact preDomain_le_nonlocalRobinClosedForm_domain (hsym_n n) (hadm_n n)
      (value_mem_preDomain (h1ContCompact_mem_preDomainW1p_of_finite hΩ (κs n) (θs n) hu_cc))
  refine Analysis.ClosedSymmetricForm.tendsto_resolvent_of_monotone_decreasing_of_core a aLim
    (fun n ↦ nonlocalForm_le_of_measure_le (hsym_n (n + 1)) (hadm_n (n + 1)) (hsym_n n) (hadm_n n)
      (hanti_κ n) (hanti_θ n))
    (fun n ↦ nonlocalForm_le_of_measure_le hsym hadm (hsym_n n) (hadm_n n) (hκ_ge n) (hθ_ge n))
    (preDomain Ω κ θ) hC_n hC_lim (dense_preDomain_in_formHilbert hΩ hsym hadm) (fun w ↦ ?_) hlam f
  obtain ⟨u, hu_pre, huw⟩ := mem_preDomain_iff.mp w.2
  have hu_cc : u ∈ Analysis.h1ContCompact Ω := (mem_preDomainW1p_iff.mp hu_pre).choose
  have hu_pre_n (n : ℕ) : u ∈ preDomainW1p Ω (κs n) (θs n) :=
    h1ContCompact_mem_preDomainW1p_of_finite hΩ (κs n) (θs n) hu_cc
  obtain ⟨B₀, hB₀⟩ := isCompact_range
    ((continuous_contBoundaryTrace Ω ⟨u, hu_cc⟩).abs) |>.bddAbove
  have htr_le (z : Boundary Ω) : |contBoundaryTrace Ω ⟨u, hu_cc⟩ z| ≤ max 0 B₀ :=
    (hB₀ (mem_range_self z)).trans (le_max_right 0 B₀)
  let M_κ : ℝ := (max 0 B₀) ^ 2
  let M_θ : ℝ := (2 * max 0 B₀) ^ 2
  let g_κ : C(Boundary Ω, ℝ) :=
    ⟨fun z ↦ (contBoundaryTrace Ω ⟨u, hu_cc⟩ z) ^ 2,
      (continuous_contBoundaryTrace Ω ⟨u, hu_cc⟩).pow 2⟩
  let g_θ : C(OffDiagBoundary Ω, ℝ) :=
    ⟨fun q ↦ (contJump Ω ⟨u, hu_cc⟩ q) ^ 2,
      (continuous_contJump Ω ⟨u, hu_cc⟩).pow 2⟩
  have hk_lim : Tendsto (fun n ↦ ∫ z, (contBoundaryTrace Ω ⟨u, hu_cc⟩ z) ^ 2 ∂κs n)
      atTop (𝓝 (∫ z, (contBoundaryTrace Ω ⟨u, hu_cc⟩ z) ^ 2 ∂κ)) :=
    tendsto_integral_of_decreasing_vague_bounded hanti_κ hvague_κ (g := g_κ) (M := M_κ)
      (fun _ ↦ sq_nonneg _) fun z ↦ by
        change (contBoundaryTrace Ω ⟨u, hu_cc⟩ z) ^ 2 ≤ (max 0 B₀) ^ 2
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (htr_le z) 2
  have ht_lim : Tendsto (fun n ↦ ∫ q, (contJump Ω ⟨u, hu_cc⟩ q) ^ 2 ∂θs n)
      atTop (𝓝 (∫ q, (contJump Ω ⟨u, hu_cc⟩ q) ^ 2 ∂θ)) :=
    tendsto_integral_of_decreasing_vague_bounded hanti_θ hvague_θ (g := g_θ) (M := M_θ)
      (fun _ ↦ sq_nonneg _) fun q ↦ by
        change (contJump Ω ⟨u, hu_cc⟩ q) ^ 2 ≤ (2 * max 0 B₀) ^ 2
        rw [← sq_abs, contJump_apply]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        exact (abs_sub _ _).trans (by linarith [htr_le q.1.1, htr_le q.1.2])
  have hsum := ((tendsto_const_nhds (x := ‖W1p.gradient u‖ ^ 2)).add hk_lim).add ht_lim
  have hw_lim : (⟨(w : L2Omega Ω), hC_lim w.2⟩ : aLim.domain) =
      ⟨W1p.value u, preDomain_le_nonlocalRobinClosedForm_domain hsym hadm
        (value_mem_preDomain hu_pre)⟩ := Subtype.ext huw.symm
  rw [hw_lim, nonlocalRobinClosedForm_extends_preForm hsym hadm
    ⟨W1p.value u, value_mem_preDomain hu_pre⟩ ⟨W1p.value u, value_mem_preDomain hu_pre⟩,
    nonlocalRobinPreForm_apply_w1p κ θ hu_pre hu_pre hu_cc hu_cc, real_inner_self_eq_norm_sq]
  simp_rw [← sq]
  refine hsum.congr fun n ↦ ?_
  have hw_n : (⟨(w : L2Omega Ω), hC_n n w.2⟩ : (a n).domain) =
      ⟨W1p.value u, preDomain_le_nonlocalRobinClosedForm_domain (hsym_n n) (hadm_n n)
        (value_mem_preDomain (hu_pre_n n))⟩ := Subtype.ext huw.symm
  rw [hw_n, nonlocalRobinClosedForm_extends_preForm (hsym_n n) (hadm_n n)
    ⟨W1p.value u, value_mem_preDomain (hu_pre_n n)⟩
    ⟨W1p.value u, value_mem_preDomain (hu_pre_n n)⟩,
    nonlocalRobinPreForm_apply_w1p (κs n) (θs n) (hu_pre_n n) (hu_pre_n n) hu_cc hu_cc,
    real_inner_self_eq_norm_sq]
  simp_rw [← sq]

/-- Proposition 6.1 (monotone decreasing strong semigroup convergence, `main.tex:641–648`): under
the hypotheses of `proposition_6_1_monotone_decreasing_resolvent`,
$e^{t\Delta_{\kappa_n, \theta_n}} f \to e^{t\Delta_{\kappa, \theta}} f$ strongly in $L^2(\Omega)$
for every $t \ge 0$ and $f \in L^2(\Omega)$. -/
theorem proposition_6_1_monotone_decreasing_semigroup {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E))
    (κs : ℕ → Measure (Boundary Ω)) (θs : ℕ → Measure (OffDiagBoundary Ω))
    [∀ n, IsFiniteMeasure (κs n)] [∀ n, IsFiniteMeasure (θs n)]
    (hsym_n : ∀ n, IsSymmetricJumpMeasure (θs n)) (hadm_n : ∀ n, IsAdmissiblePair (κs n) (θs n))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    [IsFiniteMeasure κ] [IsFiniteMeasure θ]
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    (hanti_κ : ∀ n, κs (n + 1) ≤ κs n) (hanti_θ : ∀ n, θs (n + 1) ≤ θs n)
    (hvague_κ : TendstoVague κs κ) (hvague_θ : TendstoVague θs θ)
    (t : ℝ≥0) (f : L2Omega Ω) :
    Tendsto (fun n ↦ nonlocalRobinSemigroup Ω (κs n) (θs n) (hsym_n n) (hadm_n n) t f)
      atTop (𝓝 (nonlocalRobinSemigroup Ω κ θ hsym hadm t f)) := by
  simp_rw [nonlocalRobinSemigroup_eq]
  refine tendsto_semigroup_of_tendsto_form_resolvent
    (fun n ↦ nonlocalRobinClosedForm Ω (κs n) (θs n) (hsym_n n) (hadm_n n))
    (nonlocalRobinClosedForm Ω κ θ hsym hadm) zero_lt_one (fun g ↦ ?_) t f
  simpa only [nonlocalRobinResolvent_eq] using
    proposition_6_1_monotone_decreasing_resolvent hΩ κs θs hsym_n hadm_n κ θ hsym hadm
      hanti_κ hanti_θ hvague_κ hvague_θ zero_lt_one g

end Proposition6_1

/-! #### Example 6.2 (`main.tex:681–685`): High-Coupling Limit $(n\kappa, n\theta) \to \Delta_D$ -/

section Example6_2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Scalar multiplication preserves `IsSymmetricJumpMeasure`. -/
theorem isSymmetricJumpMeasure_smul {Ω : Opens E} {θ : Measure (OffDiagBoundary Ω)}
    (hsym : IsSymmetricJumpMeasure θ) (c : ℝ≥0∞) : IsSymmetricJumpMeasure (c • θ) :=
  hsym.smul c

/-- Scalar multiplication preserves `IsAdmissiblePair`. -/
theorem isAdmissiblePair_smul {Ω : Opens E} {κ : Measure (Boundary Ω)}
    {θ : Measure (OffDiagBoundary Ω)} (hadm : IsAdmissiblePair κ θ) (c : ℝ≥0∞) :
    IsAdmissiblePair (c • κ) (c • θ) := by
  rw [isAdmissiblePair_iff, isAdmissibleMeasure_iff]
  intro A hA hpol
  rw [FunLike.coe_add, Pi.add_apply, smul_apply, hatTheta_apply _ hA, smul_apply,
    ← hatTheta_apply θ hA, isAdmissibleMeasure_iff.mp hadm.kappa A hA hpol,
    isAdmissibleMeasure_iff.mp hadm.hatTheta A hA hpol, smul_zero, add_zero]

/-- **Case-1 Counterexample to unqualified Example 6.2 at $(\kappa, \theta) = (0, 0)$**
(`main.tex:681–685`): on the unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$, $(\kappa, \theta) =
(0, 0)$ is an admissible finite pair, yet $((n + 1)\kappa, (n + 1)\theta) = (0, 0)$ fails to
converge to $\Delta_D$ in the strong resolvent sense at $\lambda = 1$ (since $R(1, \Delta_N) 1 = 1
\notin H^1_0(\Omega)$). -/
theorem example_6_2_zero_counterexample :
    IsAdmissiblePair (0 : Measure (Boundary unitDiskFin2))
      (0 : Measure (OffDiagBoundary unitDiskFin2)) ∧
    ¬ ∀ f : L2Omega unitDiskFin2,
      Tendsto
        (fun n : ℕ ↦ nonlocalRobinResolvent unitDiskFin2
          ((((n : ℝ≥0∞) + 1) • (0 : Measure (Boundary unitDiskFin2))))
          ((((n : ℝ≥0∞) + 1) • (0 : Measure (OffDiagBoundary unitDiskFin2))))
          (isSymmetricJumpMeasure_smul (isSymmetricJumpMeasure_zero unitDiskFin2) _)
          (isAdmissiblePair_smul (isAdmissiblePair_zero unitDiskFin2) _) zero_lt_one f)
        atTop (𝓝 ((dirichletLaplacianForm unitDiskFin2).resolvent zero_lt_one f)) := by
  refine ⟨isAdmissiblePair_zero unitDiskFin2, fun hall ↦ ?_⟩
  let Ω₂ : Opens E2 := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hdisk_eq : unitDiskFin2 = Ω₂ := Opens.ext coe_unitDiskFin2
  rw [hdisk_eq] at hall
  have : IsFiniteMeasure (volume.restrict (Ω₂ : Set E2)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  obtain ⟨_, ht1⟩ := Analysis.ball_fin_two_const_one_mem_h1Tilde
  let c1 : W1p volume Ω₂ 2 := TauCeti.W1p.const 1
  let f1 : L2Omega Ω₂ := W1p.value c1
  have hf1_mem : f1 ∈ (neumannLaplacianForm Ω₂).domain :=
    value_mem_neumannLaplacianForm_domain ht1
  have hres_N : (neumannLaplacianForm Ω₂).resolvent zero_lt_one f1 = f1 := by
    refine ((neumannLaplacianForm Ω₂).eq_of_form_resolvent_eq zero_lt_one
      (u := ⟨f1, hf1_mem⟩) fun ψ ↦ ?_).symm
    have hψ_mem : (ψ : L2Omega Ω₂) ∈ h1TildeSubmodule Ω₂ := by
      rw [← neumannLaplacianForm_domain]; exact ψ.2
    obtain ⟨w, htw, hwψ⟩ := mem_h1TildeSubmodule_iff.mp hψ_mem
    have hψ_eq : ψ = ⟨W1p.value w, value_mem_neumannLaplacianForm_domain htw⟩ :=
      Subtype.ext hwψ.symm
    rw [hψ_eq, neumannLaplacianForm_apply_w1p ht1 htw]
    have hg0 : W1p.gradient c1 = 0 := TauCeti.W1p.gradient_const 1
    rw [hg0, inner_zero_left, zero_add, one_mul]
  have hseq_eq (n : ℕ) :
      nonlocalRobinResolvent Ω₂
        ((((n : ℝ≥0∞) + 1) • (0 : Measure (Boundary Ω₂))))
        ((((n : ℝ≥0∞) + 1) • (0 : Measure (OffDiagBoundary Ω₂))))
        (isSymmetricJumpMeasure_smul (isSymmetricJumpMeasure_zero Ω₂) _)
        (isAdmissiblePair_smul (isAdmissiblePair_zero Ω₂) _) zero_lt_one f1 = f1 := by
    rw [nonlocalRobinResolvent_eq]
    have hform_eq : nonlocalRobinClosedForm Ω₂
        ((((n : ℝ≥0∞) + 1) • (0 : Measure (Boundary Ω₂))))
        ((((n : ℝ≥0∞) + 1) • (0 : Measure (OffDiagBoundary Ω₂))))
        (isSymmetricJumpMeasure_smul (isSymmetricJumpMeasure_zero Ω₂) _)
        (isAdmissiblePair_smul (isAdmissiblePair_zero Ω₂) _) =
        neumannLaplacianForm Ω₂ := by
      simp only [smul_zero, neumannLaplacianForm_eq]
    rw [hform_eq, hres_N]
  have htend := hall f1
  simp_rw [hseq_eq] at htend
  have hf1_eq : f1 = (dirichletLaplacianForm Ω₂).resolvent zero_lt_one f1 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := f1)) htend
  have hf1_dir : f1 ∈ h10Submodule Ω₂ := by
    rw [← dirichletLaplacianForm_domain, hf1_eq]
    exact (dirichletLaplacianForm Ω₂).resolvent_mem_domain zero_lt_one f1
  obtain ⟨u, hu0, huf1⟩ := mem_h10Submodule_iff.mp hf1_dir
  have huc1 : u = c1 := TauCeti.W1p.ext_value huf1
  rw [huc1] at hu0
  exact Analysis.ball_fin_two_const_one_not_mem_w1p0Submodule hu0

/-- Boundary-vanishing enforcement hypothesis for Example 6.2 (`main.tex:681–685`): every
$\widetilde{H}^1(\Omega)$ function whose relative quasi-continuous boundary trace vanishes
$\kappa$-a.e. and whose jump vanishes $\theta$-a.e. belongs to $H^1_0(\Omega)$. -/
def EnforcesDirichletBoundary {Ω : Opens E} (κ : Measure (Boundary Ω))
    (θ : Measure (OffDiagBoundary Ω)) : Prop :=
  ∀ u : Analysis.h1Tilde Ω, rqcBoundaryTrace Ω u =ᵐ[κ] 0 → rqcJump Ω u =ᵐ[θ] 0 →
    (u : W1p volume Ω 2) ∈ TauCeti.w1p0Submodule volume Ω 2

/-- Capacity-charging condition on $\kappa$: every $\kappa$-null Borel subset of $\partial\Omega$ is
relatively polar (`Analysis.IsRelPolar Ω`), i.e., $\mathrm{Cap}_\Omega \ll \kappa$ on
$\partial\Omega$. -/
def IsCapacityChargingMeasure {Ω : Opens E} (κ : Measure (Boundary Ω)) : Prop :=
  ∀ A : Set (Boundary Ω), MeasurableSet A → κ A = 0 →
    Analysis.IsRelPolar Ω (Subtype.val '' A)

/-- On any bounded open set $\Omega$, if $\kappa$ charges every non-polar Borel subset of
$\partial\Omega$ (`IsCapacityChargingMeasure κ`), then $(\kappa, \theta)$ enforces homogeneous
Dirichlet boundary values (`EnforcesDirichletBoundary κ θ`). -/
theorem enforcesDirichletBoundary_of_isCapacityChargingMeasure {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {κ : Measure (Boundary Ω)} (hcap : IsCapacityChargingMeasure κ)
    (θ : Measure (OffDiagBoundary Ω)) : EnforcesDirichletBoundary κ θ := by
  intro u hk0 _
  let A : Set (Boundary Ω) := {z : Boundary Ω | rqcBoundaryTrace Ω u z ≠ 0}
  have hA_meas : MeasurableSet A :=
    (measurableSet_eq_fun (measurable_rqcBoundaryTrace Ω u) measurable_const).compl
  have hκA : κ A = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hk0
    convert hk0 using 2
  have hpol : Analysis.IsRelPolar Ω (Subtype.val '' A) := hcap A hA_meas hκA
  refine (mem_h10_iff_rqc_zero_on_boundary hΩ (u : W1p volume Ω 2)).mpr ⟨u.2, ?_⟩
  rw [holdsRelQuasiEverywhere_iff]
  refine Analysis.isRelPolar_mono (fun x hx ↦ ?_) hpol
  rcases hx with ⟨_, hnot⟩
  push Not at hnot
  exact ⟨⟨x, hnot.1⟩, by simpa [A, rqcBoundaryTrace_apply] using hnot.2, rfl⟩

/-- Example 6.2 (`main.tex:681–685`, sharp strong resolvent convergence): on a bounded open set
$\Omega$, for any admissible symmetric pair $(\kappa, \theta)$ satisfying
`EnforcesDirichletBoundary κ θ`, $((n + 1)\kappa, (n + 1)\theta)$ converges to the Dirichlet
Laplacian $\Delta_D$ in the strong resolvent sense as $n \to \infty$. -/
theorem example_6_2_tendsto_dirichlet_resolvent {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    (henf : EnforcesDirichletBoundary κ θ) {lam : ℝ} (hlam : 0 < lam) (f : L2Omega Ω) :
    Tendsto
      (fun n : ℕ ↦ nonlocalRobinResolvent Ω ((((n : ℝ≥0∞) + 1) • κ)) ((((n : ℝ≥0∞) + 1) • θ))
        (isSymmetricJumpMeasure_smul hsym _) (isAdmissiblePair_smul hadm _) hlam f)
      atTop (𝓝 ((dirichletLaplacianForm Ω).resolvent hlam f)) := by
  simp_rw [nonlocalRobinResolvent_eq]
  let c : ℕ → ℝ≥0∞ := fun n ↦ (n : ℝ≥0∞) + 1
  have hc_top (n : ℕ) : c n ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
  let a : ℕ → Analysis.ClosedSymmetricForm (L2Omega Ω) := fun n ↦
    nonlocalRobinClosedForm Ω (c n • κ) (c n • θ)
      (isSymmetricJumpMeasure_smul hsym (c n)) (isAdmissiblePair_smul hadm (c n))
  let aLim : Analysis.ClosedSymmetricForm (L2Omega Ω) := dirichletLaplacianForm Ω
  have hmono_c (n : ℕ) : c n ≤ c (n + 1) := by
    dsimp [c]; gcongr; exact Nat.cast_le.mpr (Nat.le_succ n)
  have hmono_a (n : ℕ) : a n ≤ a (n + 1) :=
    nonlocalForm_le_of_measure_le _ _ _ _
      (Measure.le_iff.mpr fun s _ ↦ by
        simp only [smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_right (hmono_c n) zero_le)
      (Measure.le_iff.mpr fun s _ ↦ by
        simp only [smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_right (hmono_c n) zero_le)
  have h10_zero {u : W1p volume Ω 2} (hu : u ∈ TauCeti.w1p0Submodule volume Ω 2) (n : ℕ) :
      let ht_u := Analysis.w1p0Submodule_le_h1Tilde Ω hu
      (rqcBoundaryTrace Ω ⟨u, ht_u⟩ =ᵐ[c n • κ] 0) ∧
      (rqcJump Ω ⟨u, ht_u⟩ =ᵐ[c n • θ] 0) ∧
      u ∈ closedDomainW1p Ω (c n • κ) (c n • θ)
        (isSymmetricJumpMeasure_smul hsym (c n)) (isAdmissiblePair_smul hadm (c n)) := by
    intro ht_u
    obtain ⟨hu', hrqe0⟩ := (mem_h10_iff_rqc_zero_on_boundary hΩ u).mp hu
    have hsub_eq : (⟨u, hu'⟩ : Analysis.h1Tilde Ω) = ⟨u, ht_u⟩ := Subtype.ext rfl
    rw [holdsRelQuasiEverywhere_iff, hsub_eq, ← Analysis.relQuasiEverywhere_def] at hrqe0
    have hmeas : MeasurableSet {z : Boundary Ω |
        ¬ (z.1 ∈ frontier (Ω : Set E) → Analysis.rqcRep Ω ⟨u, ht_u⟩ z.1 = 0)} := by
      have heq : {z : Boundary Ω |
          ¬ (z.1 ∈ frontier (Ω : Set E) → Analysis.rqcRep Ω ⟨u, ht_u⟩ z.1 = 0)} =
          {z : Boundary Ω | rqcBoundaryTrace Ω ⟨u, ht_u⟩ z ≠ 0} := by ext z; simp
      rw [heq]
      exact (measurableSet_eq_fun (measurable_rqcBoundaryTrace Ω ⟨u, ht_u⟩) measurable_const).compl
    obtain ⟨hk, _, hth⟩ := ae_boundary_of_relQuasiEverywhere
      (isSymmetricJumpMeasure_smul hsym (c n)) (isAdmissiblePair_smul hadm (c n)) hmeas hrqe0
    have hk0 : rqcBoundaryTrace Ω ⟨u, ht_u⟩ =ᵐ[c n • κ] 0 :=
      hk.mono fun z hz ↦ by rw [rqcBoundaryTrace_apply, hz z.2, Pi.zero_apply]
    have ht0 : rqcJump Ω ⟨u, ht_u⟩ =ᵐ[c n • θ] 0 :=
      hth.mono fun q ⟨h1, h2⟩ ↦ by
        rw [rqcJump_apply, rqcBoundaryTrace_apply, rqcBoundaryTrace_apply, h1 q.1.1.2, h2 q.1.2.2,
          sub_self, Pi.zero_apply]
    exact ⟨hk0, ht0, mem_closedDomainW1p_iff.mpr
      ⟨ht_u, MemLp.zero.ae_eq hk0.symm, MemLp.zero.ae_eq ht0.symm⟩⟩
  have hdir_eq (n : ℕ) (v : aLim.domain) :
      ∃ hv_n : (v : L2Omega Ω) ∈ (a n).domain,
        (a n).form ⟨v, hv_n⟩ ⟨v, hv_n⟩ = aLim.form v v := by
    have hv_mem : (v : L2Omega Ω) ∈ h10Submodule Ω := by
      rw [← dirichletLaplacianForm_domain]; exact v.2
    obtain ⟨u, hu0, huv⟩ := mem_h10Submodule_iff.mp hv_mem
    obtain ⟨hk0, ht0, hu_dom⟩ := h10_zero hu0 n
    let ht_u := Analysis.w1p0Submodule_le_h1Tilde Ω hu0
    have hv_n : (v : L2Omega Ω) ∈ (a n).domain := by
      rw [← huv]; exact value_mem_nonlocalRobinClosedForm_domain hu_dom
    refine ⟨hv_n, ?_⟩
    have hsub_n : (⟨(v : L2Omega Ω), hv_n⟩ : (a n).domain) =
        ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain hu_dom⟩ := Subtype.ext huv.symm
    have hsub_d : v = ⟨W1p.value u, value_mem_dirichletLaplacianForm_domain hu0⟩ :=
      Subtype.ext huv.symm
    rw [hsub_n, hsub_d,
      nonlocalRobinClosedForm_apply_diag_w1p _ _ hu_dom ht_u,
      dirichletLaplacianForm_apply_w1p hu0 hu0
        (hmem_u := value_mem_dirichletLaplacianForm_domain hu0)
        (hmem_v := value_mem_dirichletLaplacianForm_domain hu0),
      real_inner_self_eq_norm_sq,
      integral_eq_zero_of_ae (hk0.mono fun _ hz ↦ by rw [hz, Pi.zero_apply, zero_pow two_ne_zero]),
      integral_eq_zero_of_ae (ht0.mono fun _ hq ↦ by rw [hq, Pi.zero_apply, zero_pow two_ne_zero]),
      add_zero, add_zero]
  have hle_a (n : ℕ) : a n ≤ aLim :=
    ⟨fun x hx ↦ (hdir_eq n ⟨x, hx⟩).1, fun v ↦ (hdir_eq n v).2.le⟩
  refine Analysis.ClosedSymmetricForm.tendsto_resolvent_of_monotone_increasing a aLim
    hmono_a hle_a (fun x ↦ ?_) (fun v ↦ ?_) hlam f
  · refine ⟨fun hx ↦ ⟨fun n ↦ (hle_a n).1 hx, aLim.form ⟨x, hx⟩ ⟨x, hx⟩, ?_⟩,
      fun ⟨hmem, B, hB⟩ ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩; exact (hle_a n).2 ⟨x, hx⟩
    · have hx0 : x ∈ closedDomain Ω (c 0 • κ) (c 0 • θ)
          (isSymmetricJumpMeasure_smul hsym (c 0)) (isAdmissiblePair_smul hadm (c 0)) := by
        rw [← nonlocalRobinClosedForm_domain]; exact hmem 0
      have hc0 : c 0 = 1 := by simp [c]
      obtain ⟨u, hu0, hux⟩ := mem_closedDomain_iff.mp hx0
      obtain ⟨ht_u, hku1, htu1⟩ := mem_closedDomainW1p_iff.mp hu0
      rw [hc0, one_smul] at hku1 htu1
      have hu_n (n : ℕ) : u ∈ closedDomainW1p Ω (c n • κ) (c n • θ)
          (isSymmetricJumpMeasure_smul hsym (c n)) (isAdmissiblePair_smul hadm (c n)) :=
        mem_closedDomainW1p_iff.mpr
          ⟨ht_u, hku1.smul_measure (hc_top n), htu1.smul_measure (hc_top n)⟩
      have hbound (n : ℕ) :
          ((n : ℝ) + 1) * ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2 ∂κ +
            ((n : ℝ) + 1) * ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ∂θ ≤ B := by
        have hbn : (a n).form ⟨x, hmem n⟩ ⟨x, hmem n⟩ ≤ B := hB ⟨n, rfl⟩
        have hsub : (⟨x, hmem n⟩ : (a n).domain) =
            ⟨W1p.value u, value_mem_nonlocalRobinClosedForm_domain (hu_n n)⟩ :=
          Subtype.ext hux.symm
        rw [hsub, nonlocalRobinClosedForm_apply_diag_w1p _ _ (hu_n n) ht_u,
          integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul] at hbn
        have hcn_real : (c n).toReal = (n : ℝ) + 1 := by
          dsimp [c]; rw [ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
            ENNReal.toReal_natCast, ENNReal.toReal_one]
        rw [hcn_real] at hbn
        linarith [sq_nonneg ‖W1p.gradient u‖]
      have hk_int0 : ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2 ∂κ = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
          (integral_nonneg fun _ ↦ sq_nonneg _)
        rw [zero_add]
        obtain ⟨N, hN⟩ := exists_nat_gt (max 0 B / ε)
        have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have h1B : ((N : ℝ) + 1) * ∫ z, (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z) ^ 2 ∂κ ≤ B := by
          linarith [hbound N, mul_nonneg hposN.le (integral_nonneg (μ := θ)
            (fun q ↦ sq_nonneg (rqcJump Ω ⟨u, ht_u⟩ q)))]
        have h1 := h1B.trans (le_max_right 0 B)
        rw [← le_div_iff₀' hposN] at h1
        refine h1.trans ?_
        rw [div_le_iff₀ hposN]
        have hN' : max 0 B < ε * ((N : ℝ) + 1) := by
          have := (div_lt_iff₀ hε).mp (hN.trans (lt_add_one (N : ℝ)))
          linarith
        exact hN'.le
      have ht_int0 : ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ∂θ = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
          (integral_nonneg fun _ ↦ sq_nonneg _)
        rw [zero_add]
        obtain ⟨N, hN⟩ := exists_nat_gt (max 0 B / ε)
        have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have h1B : ((N : ℝ) + 1) * ∫ q, (rqcJump Ω ⟨u, ht_u⟩ q) ^ 2 ∂θ ≤ B := by
          linarith [hbound N, mul_nonneg hposN.le (integral_nonneg (μ := κ)
            (fun z ↦ sq_nonneg (rqcBoundaryTrace Ω ⟨u, ht_u⟩ z)))]
        have h1 := h1B.trans (le_max_right 0 B)
        rw [← le_div_iff₀' hposN] at h1
        refine h1.trans ?_
        rw [div_le_iff₀ hposN]
        have hN' : max 0 B < ε * ((N : ℝ) + 1) := by
          have := (div_lt_iff₀ hε).mp (hN.trans (lt_add_one (N : ℝ)))
          linarith
        exact hN'.le
      have hk_ae : rqcBoundaryTrace Ω ⟨u, ht_u⟩ =ᵐ[κ] 0 :=
        ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hku1.integrable_sq).mp hk_int0).mono fun z hz ↦ sq_eq_zero_iff.mp hz
      have ht_ae : rqcJump Ω ⟨u, ht_u⟩ =ᵐ[θ] 0 :=
        ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          htu1.integrable_sq).mp ht_int0).mono fun q hq ↦ sq_eq_zero_iff.mp hq
      have hu0_w1p : u ∈ TauCeti.w1p0Submodule volume Ω 2 := henf ⟨u, ht_u⟩ hk_ae ht_ae
      rw [← hux]; exact value_mem_dirichletLaplacianForm_domain hu0_w1p
  · exact (tendsto_const_nhds (x := aLim.form v v)).congr fun n ↦ (hdir_eq n v).2.symm

/-- Example 6.2 (`main.tex:681–685`, sharp strong semigroup convergence): under the hypotheses of
`example_6_2_tendsto_dirichlet_resolvent`,
$e^{t\Delta_{(n+1)\kappa, (n+1)\theta}} f \to e^{t\Delta_D} f$ strongly in $L^2(\Omega)$ for every
$t \ge 0$ and $f \in L^2(\Omega)$. -/
theorem example_6_2_tendsto_dirichlet_semigroup {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    (κ : Measure (Boundary Ω)) (θ : Measure (OffDiagBoundary Ω))
    (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ)
    (henf : EnforcesDirichletBoundary κ θ) (t : ℝ≥0) (f : L2Omega Ω) :
    Tendsto
      (fun n : ℕ ↦ nonlocalRobinSemigroup Ω ((((n : ℝ≥0∞) + 1) • κ)) ((((n : ℝ≥0∞) + 1) • θ))
        (isSymmetricJumpMeasure_smul hsym _) (isAdmissiblePair_smul hadm _) t f)
      atTop (𝓝 ((dirichletLaplacianForm Ω).semigroup t f)) := by
  simp_rw [nonlocalRobinSemigroup_eq]
  refine tendsto_semigroup_of_tendsto_form_resolvent
    (fun n ↦ nonlocalRobinClosedForm Ω ((((n : ℝ≥0∞) + 1) • κ)) ((((n : ℝ≥0∞) + 1) • θ))
      (isSymmetricJumpMeasure_smul hsym _) (isAdmissiblePair_smul hadm _))
    (dirichletLaplacianForm Ω) zero_lt_one (fun g ↦ ?_) t f
  simpa only [nonlocalRobinResolvent_eq] using
    example_6_2_tendsto_dirichlet_resolvent hΩ κ θ hsym hadm henf zero_lt_one g

/-- Concrete non-vacuity witness for sharp Example 6.2 on `unitBallFin1` ($\Omega = (-1, 1) \subset
\mathbb{R}^1$): counting measure on the two-point boundary $\{-1, 1\}$ is a finite admissible
capacity-charging measure (`IsCapacityChargingMeasure`), so $((n+1)\kappa, 0) \to \Delta_D$ in the
strong resolvent sense. -/
theorem example_6_2_nonvacuous_witness :
    ∃ (κ : Measure (Boundary unitBallFin1)) (θ : Measure (OffDiagBoundary unitBallFin1))
      (_ : IsFiniteMeasure κ) (_ : IsFiniteMeasure θ)
      (hsym : IsSymmetricJumpMeasure θ) (hadm : IsAdmissiblePair κ θ),
      IsCapacityChargingMeasure κ ∧
      EnforcesDirichletBoundary κ θ ∧
      ∀ {lam : ℝ} (hlam : 0 < lam) (f : L2Omega unitBallFin1),
        Tendsto
          (fun n : ℕ ↦ nonlocalRobinResolvent unitBallFin1
            ((((n : ℝ≥0∞) + 1) • κ)) ((((n : ℝ≥0∞) + 1) • θ))
            (isSymmetricJumpMeasure_smul hsym _) (isAdmissiblePair_smul hadm _) hlam f)
          atTop (𝓝 ((dirichletLaplacianForm unitBallFin1).resolvent hlam f)) := by
  have he_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : E1)‖ = 1 := by
    have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : E1)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : E1)]
  have hfr {v : E1} (hv : ‖v‖ = 1) : v ∈ frontier (unitBallFin1 : Set E1) := by
    rw [coe_unitBallFin1, Metric.isOpen_ball.frontier_eq]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
    · let t : ℝ := max 0 (1 - ε / 2)
      refine ⟨t • v, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_max_left _ _), hv,
          mul_one]
        exact max_lt zero_lt_one (by linarith)
      · rw [dist_eq_norm, show v - t • v = (1 - t) • v by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg
            (by dsimp [t]; linarith [max_lt zero_lt_one (show 1 - ε / 2 < 1 by linarith)]),
          hv, mul_one]
        dsimp [t]; linarith [le_max_right 0 (1 - ε / 2)]
    · rw [Metric.mem_ball, dist_zero_right, hv]; exact lt_irrefl 1
  let z_pos : Boundary unitBallFin1 := ⟨EuclideanSpace.single 0 (1 : ℝ), hfr he_norm⟩
  let z_neg : Boundary unitBallFin1 :=
    ⟨-EuclideanSpace.single 0 (1 : ℝ), hfr (by rw [norm_neg, he_norm])⟩
  have hbd_two (z : Boundary unitBallFin1) : z = z_pos ∨ z = z_neg := by
    have hz_fr : z.1 ∈ frontier (Metric.ball (0 : E1) 1) := by
      simpa only [coe_unitBallFin1] using z.2
    have hz_cl := Metric.closure_ball_subset_closedBall (frontier_subset_closure hz_fr)
    have hz_nb : z.1 ∉ Metric.ball (0 : E1) 1 := by
      rw [Metric.isOpen_ball.frontier_eq] at hz_fr; exact hz_fr.2
    have hnorm1 : ‖z.1‖ = 1 := le_antisymm
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cl)
      (by simpa [Metric.mem_ball, dist_zero_right] using hz_nb)
    have hsq : ((z.1 : Fin 1 → ℝ) 0) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnorm1
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, one_pow] at h
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · left; apply Subtype.ext; ext i; fin_cases i; simp [z_pos, h1]
    · right; apply Subtype.ext; ext i; fin_cases i; simp [z_neg, hm1]
  have hz_ne : z_pos ≠ z_neg := fun h ↦ by
    have h0 : (z_pos.1 : Fin 1 → ℝ) 0 = (z_neg.1 : Fin 1 → ℝ) 0 :=
      congrFun (congrArg (fun z : Boundary unitBallFin1 ↦ (z.1 : Fin 1 → ℝ)) h) 0
    simp [z_pos, z_neg] at h0; norm_num at h0
  obtain ⟨_, θ_ce, hsym_ce, hadm_ce, hθ_ne, _, _⟩ := theorem_5_2_infinite_kappa_counterexample
  let q_pn : OffDiagBoundary unitBallFin1 := ⟨(z_pos, z_neg), hz_ne⟩
  let q_np : OffDiagBoundary unitBallFin1 := ⟨(z_neg, z_pos), hz_ne.symm⟩
  have hq_two (q : OffDiagBoundary unitBallFin1) : q = q_pn ∨ q = q_np := by
    rcases hbd_two q.1.1 with h1 | h1 <;> rcases hbd_two q.1.2 with h2 | h2
    · exact absurd (h1.trans h2.symm) q.2
    · left; exact Subtype.ext (Prod.ext h1 h2)
    · right; exact Subtype.ext (Prod.ext h1 h2)
    · exact absurd (h1.trans h2.symm) q.2
  have hswap_np : offDiagSwap q_np = q_pn :=
    Subtype.ext (Prod.ext (by simp [q_np, q_pn]) (by simp [q_np, q_pn]))
  have hswap_pn : offDiagSwap ⁻¹' ({q_pn} : Set (OffDiagBoundary unitBallFin1)) = {q_np} := by
    ext q; simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hswap_np]⟩
    have h2 := congrArg offDiagSwap h
    rwa [offDiagSwap_involutive, ← hswap_np, offDiagSwap_involutive] at h2
  have hθ_eq : θ_ce {q_pn} = θ_ce {q_np} := by
    have h := congrArg (fun μ : Measure (OffDiagBoundary unitBallFin1) ↦ μ {q_pn})
      (isSymmetricJumpMeasure_iff.mp hsym_ce)
    rwa [Measure.map_apply measurable_offDiagSwap (measurableSet_singleton q_pn), hswap_pn,
      eq_comm] at h
  have hθ_pos : 0 < θ_ce {q_pn} := by
    by_contra h0; push Not at h0
    have hpn0 : θ_ce {q_pn} = 0 := nonpos_iff_eq_zero.mp h0
    have hnp0 : θ_ce {q_np} = 0 := hθ_eq.symm.trans hpn0
    have huniv : (Set.univ : Set (OffDiagBoundary unitBallFin1)) = {q_pn} ∪ {q_np} := by
      ext q; simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]; exact hq_two q
    have htot : θ_ce Set.univ = 0 := by
      rw [huniv]
      exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq (by rw [hpn0, hnp0, add_zero]))
    exact hθ_ne (Measure.measure_univ_eq_zero.mp htot)
  have hnot_pol_pos : ¬ Analysis.IsRelPolar unitBallFin1 {z_pos.1} := fun hp ↦ by
    have h0 := (isAdmissibleMeasure_iff.mp hadm_ce.hatTheta) {z_pos}
      (measurableSet_singleton z_pos) (by simpa using hp)
    rw [hatTheta_apply _ (measurableSet_singleton z_pos)] at h0
    have heq_set : {q : OffDiagBoundary unitBallFin1 | q.1.1 ∈ ({z_pos} : Set _)} = {q_pn} := by
      ext q; rcases hq_two q with rfl | rfl <;> simp [q_pn, q_np, hz_ne, hz_ne.symm]
    rw [heq_set] at h0; exact hθ_pos.ne' h0
  have hnot_pol_neg : ¬ Analysis.IsRelPolar unitBallFin1 {z_neg.1} := fun hp ↦ by
    have h0 := (isAdmissibleMeasure_iff.mp hadm_ce.hatTheta) {z_neg}
      (measurableSet_singleton z_neg) (by simpa using hp)
    rw [hatTheta_apply _ (measurableSet_singleton z_neg)] at h0
    have heq_set : {q : OffDiagBoundary unitBallFin1 | q.1.1 ∈ ({z_neg} : Set _)} = {q_np} := by
      ext q; rcases hq_two q with rfl | rfl <;> simp [q_pn, q_np, hz_ne, hz_ne.symm]
    rw [heq_set, ← hθ_eq] at h0; exact hθ_pos.ne' h0
  let κ : Measure (Boundary unitBallFin1) := Measure.dirac z_pos + Measure.dirac z_neg
  let θ : Measure (OffDiagBoundary unitBallFin1) := 0
  have hsym : IsSymmetricJumpMeasure θ := isSymmetricJumpMeasure_zero unitBallFin1
  have hadm_κ : IsAdmissibleMeasure κ := isAdmissibleMeasure_iff.mpr fun A _ hpol ↦ by
    have hA_empty : A = ∅ := by
      ext z; simp only [mem_empty_iff_false, iff_false]; intro hzA
      have hz_pol := Analysis.isRelPolar_mono
        (singleton_subset_iff.mpr (mem_image_of_mem Subtype.val hzA)) hpol
      rcases hbd_two z with rfl | rfl
      · exact hnot_pol_pos hz_pol
      · exact hnot_pol_neg hz_pol
    rw [hA_empty, measure_empty]
  have hadm : IsAdmissiblePair κ θ := isAdmissiblePair_zero_right hadm_κ
  have hcap : IsCapacityChargingMeasure κ := fun A hA hκ0 ↦ by
    have hA_empty : A = ∅ := by
      ext z; simp only [mem_empty_iff_false, iff_false]; intro hzA
      rw [FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ hA,
        Measure.dirac_apply' _ hA] at hκ0
      rcases hbd_two z with rfl | rfl
      · rw [indicator_of_mem hzA, Pi.one_apply] at hκ0; simp at hκ0
      · rw [indicator_of_mem hzA, Pi.one_apply] at hκ0; simp at hκ0
    rw [hA_empty, image_empty, Analysis.isRelPolar_iff, Analysis.relCap_def]
    exact le_antisymm
      ((iInf₂_le (0 : Analysis.h1Tilde unitBallFin1)
        ⟨∅, isOpen_empty, Subset.rfl, by simp⟩).trans_eq (by simp)) zero_le
  have henf : EnforcesDirichletBoundary κ θ :=
    enforcesDirichletBoundary_of_isCapacityChargingMeasure isBounded_unitBallFin1 hcap θ
  exact ⟨κ, θ, inferInstance, inferInstance, hsym, hadm, hcap, henf,
    fun hlam f ↦ example_6_2_tendsto_dirichlet_resolvent isBounded_unitBallFin1 κ θ hsym hadm henf
      hlam f⟩

end Example6_2

end Section6

end Papers.arxiv_2105_05169
