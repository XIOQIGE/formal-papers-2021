module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kupper, José Miguel Zapata, "Weakly
   maxitive set functions and their possibility distributions", arXiv:2103.15102,
   https://arxiv.org/abs/2103.15102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2103_15102.SampleMeans

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Monotone Cramér's Theorem for Sample Means of i.i.d. Sequences

Formalization of the second part of Section 7.2 (`subsec:iid`, `main.tex:1169–1315`) of Kupper
and Zapata, *Weakly maxitive set functions and their possibility distributions*
(`arXiv:2103.15102v3`), under standard Lean axioms:

- `IsConvexTight.isConvexInnerRegular`: direct proof of Petit's Proposition 12.7
  (`main.tex:1172–1173`), showing every convex tight random variable in a Hausdorff topological
  real vector space is convex inner regular; together with `isConvexTight_sampleMean` (inheriting
  convex tightness from the common marginal).
- `le_log_lintegral_indicator_of_isConvexTight`: Lemma 7.8 (`\label{lem:tightness}`,
  `main.tex:1178–1209`).
- `logMgf` and `logMgfPosConjugate`: logarithmic moment generating function
  $\Lambda(\mu) = \log \mathbb{E}[\exp(\mu(\xi))]$ (`main.tex:1210–1213`, taking values in `EReal`
  so negative values of $\Lambda(\mu)$ are faithfully accommodated; see `README.md`,
  `## Formalization Notes`), and its positive convex conjugate
  $\Lambda_+^*(x) = \sup_{\mu \in E_+^*} \{\mu(x) - \Lambda(\mu)\} \in [0, \infty]$
  (`main.tex:1214–1215`).
- `sampleMeanLowerConcentration` and `minimalRate_sampleMeanLowerConcentration_eq`: the lower
  concentration $\underline{J}_A = \liminf_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in A)$
  and equality of its minimal rate function $\underline{I}_{\min} = I_{\min}$
  (`main.tex:1279–1284`).
- Theorem 7.9 (`\label{thm:CramerRate}`, `main.tex:1217–1315`):
  - `minimalRate_sampleMean_eq_iSup_sub_logMgf` and `minimalRate_sampleMean_eq_logMgfPosConjugate`
    (`\label{eq:mgfII}`, `main.tex:1220–1222`), via `maxitiveIntegral_dualCone_le_logMgf`
    (`main.tex:1240–1250`) and `logMgf_le_rateConjugate_minimalRate` (`main.tex:1251–1269`).
  - `sampleMeanConcentration_upper_compactGen` (repaired `\label{eq:upperCramer}` with
    `ENNReal.log`, `main.tex:1224–1227`).
  - `sampleMeanConcentration_lower_isOpenUpper` (repaired `\label{eq:lowerCramer}` with
    `ENNReal.log`, `main.tex:1228–1231`).
  - `tendsto_log_prob_sampleMean_of_convex_isOpenUpper` (repaired convex-open limit with
    `ENNReal.log`, `main.tex:1232–1237`).
  - `monotoneCramer_theorem` and `monotoneCramer_theorem_logMgfPosConjugate` bundling all four
    assertions.
-/

public section

namespace Papers.arxiv_2103_15102

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise

section ConvexInnerRegularity

private lemma convex_setOf_gauge_sub_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_abs : Absorbent ℝ C) (x₀ : E) (r : ℝ) :
    Convex ℝ {x : E | gauge C (x - x₀) ≤ r} := by
  by_cases hr : r < 0
  · have h_eq : {x : E | gauge C (x - x₀) ≤ r} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦
        not_lt.mpr ((gauge_nonneg _).trans hx) hr
    rw [h_eq]
    exact convex_empty
  intro u hu v hv a b ha hb hab
  rw [mem_ofPred_eq] at hu hv ⊢
  have hsub : (a • u + b • v) - x₀ = a • (u - x₀) + b • (v - x₀) := by
    calc (a • u + b • v) - x₀
        = (a • u + b • v) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (u - x₀) + b • (v - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  calc gauge C ((a • u + b • v) - x₀)
      = gauge C (a • (u - x₀) + b • (v - x₀)) := by rw [hsub]
    _ ≤ gauge C (a • (u - x₀)) + gauge C (b • (v - x₀)) := gauge_add_le hC_conv hC_abs _ _
    _ = a * gauge C (u - x₀) + b * gauge C (v - x₀) := by
        rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]
    _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- **Petit Proposition 12.7** (`main.tex:1172–1173`): in a Hausdorff topological real vector
space, every convex tight measurable random variable is convex inner regular. -/
theorem IsConvexTight.isConvexInnerRegular {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → E}
    (hξ : Measurable ξ) (ht : IsConvexTight P ξ) :
    IsConvexInnerRegular P ξ := by
  rw [isConvexInnerRegular_iff]
  intro ε hε O hO_conv hO_open
  by_cases hPO : P (ξ ⁻¹' O) = 0
  · refine ⟨∅, convex_empty, isCompact_empty, empty_subset O, ?_⟩
    rw [hPO]
    exact zero_le
  have hOne : O.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hPO
  rcases hOne with ⟨x₀, hx₀⟩
  let C : Set E := (fun z : E ↦ x₀ + z) ⁻¹' O
  have hC_open : IsOpen C := hO_open.preimage (continuous_const.add continuous_id)
  have h0C : (0 : E) ∈ C := by simpa [C] using hx₀
  have hC_conv : Convex ℝ C :=
    hO_conv.affine_preimage (AffineMap.const ℝ E x₀ + AffineMap.id ℝ E)
  have hC_abs : Absorbent ℝ C := absorbent_nhds_zero (hC_open.mem_nhds h0C)
  have hg_cont : Continuous (fun x : E ↦ gauge C (x - x₀)) :=
    (continuous_gauge hC_conv (hC_open.mem_nhds h0C)).comp (continuous_id.sub continuous_const)
  have hO_eq : O = {x : E | gauge C (x - x₀) < 1} := by
    have hgauge := setOfPred_gauge_lt_one_eq_self_of_isOpen hC_conv h0C hC_open
    ext x
    have hx : x ∈ O ↔ x - x₀ ∈ C := by simp [C, add_sub_cancel]
    rw [hx]
    exact (Set.ext_iff.mp hgauge (x - x₀)).symm
  let F : ℕ → Set E := fun n ↦ {x : E | gauge C (x - x₀) ≤ 1 - ((n + 2 : ℕ) : ℝ)⁻¹}
  have hF_conv : ∀ n, Convex ℝ (F n) := fun n ↦ convex_setOf_gauge_sub_le hC_conv hC_abs x₀ _
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦ isClosed_Iic.preimage hg_cont
  have hF_sub : ∀ n, F n ⊆ O := fun n x hx ↦ by
    rw [hO_eq]
    exact lt_of_le_of_lt (show gauge C (x - x₀) ≤ 1 - ((n + 2 : ℕ) : ℝ)⁻¹ from hx) (by
      have : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
      linarith)
  have hF_mono : Monotone F := fun n₁ n₂ hn x hx ↦ by
    rw [mem_ofPred_eq] at hx ⊢
    have hle : ((n₂ + 2 : ℕ) : ℝ)⁻¹ ≤ ((n₁ + 2 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 2)
    linarith
  have hF_union : (⋃ n : ℕ, F n) = O := by
    rw [hO_eq]
    ext x
    dsimp only [F]
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (sub_lt_self _ (by positivity)), fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    refine ⟨n, ?_⟩
    have h1 : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by push_cast; linarith)
    linarith
  have htend : Tendsto (fun n ↦ P (ξ ⁻¹' F n)) atTop (𝓝 (P (ξ ⁻¹' O))) := by
    have ht' := tendsto_measure_iUnion_atTop (μ := P)
      (s := fun n ↦ ξ ⁻¹' F n) (fun n₁ n₂ hn ↦ preimage_mono (hF_mono hn))
    have hpre : (⋃ n : ℕ, ξ ⁻¹' F n) = ξ ⁻¹' O := by rw [← preimage_iUnion, hF_union]
    simpa only [hpre, Function.comp_def] using ht'
  have hPO_nt : P (ξ ⁻¹' O) ≠ ⊤ := ne_of_lt (prob_le_one.trans_lt ENNReal.one_lt_top)
  have htend_real : Tendsto (fun n ↦ (P (ξ ⁻¹' F n)).toReal) atTop (𝓝 (P (ξ ⁻¹' O)).toReal) :=
    (ENNReal.tendsto_toReal hPO_nt).comp htend
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (htend_real.eventually (Ioi_mem_nhds (by linarith : (P (ξ ⁻¹' O)).toReal - ε / 2 < _)))
  have hFn_approx : P (ξ ⁻¹' O) ≤ P (ξ ⁻¹' F n) + ENNReal.ofReal (ε / 2) := by
    have hle_real : (P (ξ ⁻¹' O)).toReal ≤ (P (ξ ⁻¹' F n)).toReal + ε / 2 := by
      linarith [hn n le_rfl]
    have hFn_nt : P (ξ ⁻¹' F n) ≠ ⊤ := ne_of_lt (prob_le_one.trans_lt ENNReal.one_lt_top)
    calc P (ξ ⁻¹' O)
        = ENNReal.ofReal (P (ξ ⁻¹' O)).toReal := (ENNReal.ofReal_toReal hPO_nt).symm
      _ ≤ ENNReal.ofReal ((P (ξ ⁻¹' F n)).toReal + ε / 2) := ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (P (ξ ⁻¹' F n)).toReal + ENNReal.ofReal (ε / 2) :=
          ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)
      _ = P (ξ ⁻¹' F n) + ENNReal.ofReal (ε / 2) := by rw [ENNReal.ofReal_toReal hFn_nt]
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_eps : η ≤ ε / 2 := min_le_left _ _
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  rcases (isConvexTight_iff.mp ht) hη_pos with ⟨K₀, hK₀_conv, hK₀_comp, hK₀_prob⟩
  have hK₀_meas : MeasurableSet (ξ ⁻¹' K₀) := hξ hK₀_comp.isClosed.measurableSet
  have hK₀_compl : P (ξ ⁻¹' K₀)ᶜ ≤ ENNReal.ofReal (ε / 2) := by
    have hsum : P (ξ ⁻¹' K₀) + P (ξ ⁻¹' K₀)ᶜ = 1 := by
      rw [measure_add_measure_compl hK₀_meas, measure_univ]
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - η) + ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by linarith) hη_pos.le, sub_add_cancel, ENNReal.ofReal_one]
    have hle_sum : P (ξ ⁻¹' K₀) + P (ξ ⁻¹' K₀)ᶜ ≤ P (ξ ⁻¹' K₀) + ENNReal.ofReal η := by
      rw [hsum, h1]
      exact add_le_add_left hK₀_prob _
    have hnt : P (ξ ⁻¹' K₀) ≠ ⊤ := ne_of_lt (prob_le_one.trans_lt ENNReal.one_lt_top)
    exact (ENNReal.le_of_add_le_add_left hnt hle_sum).trans (ENNReal.ofReal_le_ofReal hη_le_eps)
  refine ⟨K₀ ∩ F n, hK₀_conv.inter (hF_conv n), hK₀_comp.inter_right (hF_closed n),
    inter_subset_right.trans (hF_sub n), ?_⟩
  have hFn_cov : ξ ⁻¹' F n ⊆ ξ ⁻¹' (K₀ ∩ F n) ∪ (ξ ⁻¹' K₀)ᶜ := fun ω hω ↦ by
    by_cases hK : ω ∈ ξ ⁻¹' K₀
    · exact Or.inl ⟨hK, hω⟩
    · exact Or.inr hK
  calc P (ξ ⁻¹' O)
      ≤ P (ξ ⁻¹' F n) + ENNReal.ofReal (ε / 2) := hFn_approx
    _ ≤ (P (ξ ⁻¹' (K₀ ∩ F n)) + P (ξ ⁻¹' K₀)ᶜ) + ENNReal.ofReal (ε / 2) :=
        add_le_add_left ((measure_mono hFn_cov).trans (measure_union_le _ _)) _
    _ ≤ (P (ξ ⁻¹' (K₀ ∩ F n)) + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) :=
        add_le_add_left (add_le_add_right hK₀_compl _) _
    _ = P (ξ ⁻¹' (K₀ ∩ F n)) + ENNReal.ofReal ε := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Convex tightness is preserved by finite sample means of identically distributed measurable
random variables: if `ξ 0` is convex tight and `ξ i` has the same law as `ξ 0`, then any convex
compact set capturing `ξ 0` with probability `≥ 1 - ε / (n + 1)` also captures `sampleMean ξ n`
with probability `≥ 1 - ε`. -/
theorem isConvexTight_sampleMean {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (h_tight : IsConvexTight P (ξ 0)) (n : ℕ) :
    IsConvexTight P (sampleMean ξ n) := by
  rw [isConvexTight_iff]
  intro ε hε
  let η : ℝ := min (ε / ((n + 1 : ℕ) : ℝ)) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ ε / ((n + 1 : ℕ) : ℝ) := min_le_left _ _
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  rcases (isConvexTight_iff.mp h_tight) hη_pos with ⟨K, hK_conv, hK_comp, hK_prob⟩
  refine ⟨K, hK_conv, hK_comp, ?_⟩
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have h_compl_i : ∀ i : ℕ, P (ξ i ⁻¹' K)ᶜ ≤ ENNReal.ofReal η := fun i ↦ by
    have hpre_m : MeasurableSet (ξ i ⁻¹' K) := h_meas i hK_meas
    have hprob_i : ENNReal.ofReal (1 - η) ≤ P (ξ i ⁻¹' K) := by
      rw [(h_ident i).measure_mem_eq hK_meas]
      exact hK_prob
    have hsum : P (ξ i ⁻¹' K) + P (ξ i ⁻¹' K)ᶜ = 1 := by
      rw [measure_add_measure_compl hpre_m, measure_univ]
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - η) + ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by linarith) hη_pos.le, sub_add_cancel, ENNReal.ofReal_one]
    have hnt : P (ξ i ⁻¹' K) ≠ ⊤ := ne_of_lt (prob_le_one.trans_lt ENNReal.one_lt_top)
    exact ENNReal.le_of_add_le_add_left hnt (hsum ▸ h1 ▸ add_le_add_left hprob_i _)
  have hsub_compl : (sampleMean ξ n ⁻¹' K)ᶜ ⊆
      ⋃ i ∈ Finset.range (n + 1), (ξ i ⁻¹' K)ᶜ := by
    intro ω hω
    by_contra hmem
    simp only [mem_iUnion, mem_compl_iff, mem_preimage, not_exists, not_not] at hmem
    apply hω
    rw [mem_preimage, sampleMean_def, Finset.smul_sum]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact hK_conv.sum_mem (fun _ _ ↦ by positivity) (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_inv_cancel₀ hne) fun i hi ↦ hmem i hi
  have hP_compl : P (sampleMean ξ n ⁻¹' K)ᶜ ≤ ENNReal.ofReal ε := by
    calc P (sampleMean ξ n ⁻¹' K)ᶜ
        ≤ P (⋃ i ∈ Finset.range (n + 1), (ξ i ⁻¹' K)ᶜ) := measure_mono hsub_compl
      _ ≤ ∑ i ∈ Finset.range (n + 1), P (ξ i ⁻¹' K)ᶜ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), ENNReal.ofReal η := Finset.sum_le_sum fun i _ ↦ h_compl_i i
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal η := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * η) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
          calc ((n + 1 : ℕ) : ℝ) * η ≤ ((n + 1 : ℕ) : ℝ) * (ε / ((n + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hη_le (by positivity)
            _ = ε := mul_div_cancel₀ ε (by positivity))
  by_cases hε1 : 1 ≤ ε
  · have h0 : 1 - ε ≤ 0 := by linarith
    rw [ENNReal.ofReal_of_nonpos h0]
    exact zero_le
  have h1_lt : ε < 1 := not_le.mp hε1
  have h_union : Set.univ ⊆ (sampleMean ξ n ⁻¹' K) ∪ (sampleMean ξ n ⁻¹' K)ᶜ := fun ω _ ↦ by
    by_cases hω : ω ∈ sampleMean ξ n ⁻¹' K
    · exact Or.inl hω
    · exact Or.inr hω
  have hle_sum : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε ≤
      P (sampleMean ξ n ⁻¹' K) + ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by linarith) hε.le, sub_add_cancel, ENNReal.ofReal_one,
      ← measure_univ (μ := P)]
    exact (measure_mono h_union).trans ((measure_union_le _ _).trans (add_le_add_right hP_compl _))
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hle_sum

end ConvexInnerRegularity

section ConvexTightnessLogLemma

private lemma lintegral_ofReal_pos_of_pos {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → E} (hξ : Measurable ξ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x) :
    0 < ∫⁻ ω, ENNReal.ofReal (f (ξ ω)) ∂P := by
  have hm : Measurable (fun ω ↦ ENNReal.ofReal (f (ξ ω))) :=
    ENNReal.measurable_ofReal.comp (hf_meas.comp hξ)
  rw [lintegral_pos_iff_support hm]
  have hsupp : Function.support (fun ω ↦ ENNReal.ofReal (f (ξ ω))) = Set.univ := by
    ext ω
    simp [hf_pos (ξ ω)]
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma le_log_lintegral_indicator_of_bddAbove {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → E}
    (hξ : Measurable ξ) (hξ_tight : IsConvexTight P ξ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∀ x, f x ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E, Convex ℝ K ∧ IsCompact K ∧
      ENNReal.log (∫⁻ ω, ENNReal.ofReal (f (ξ ω)) ∂P) - (ε : EReal) ≤
        ENNReal.log (∫⁻ ω, K.indicator (fun x ↦ ENNReal.ofReal (f x)) (ξ ω) ∂P) := by
  let I : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (f (ξ ω)) ∂P
  have hI_pos : 0 < I := lintegral_ofReal_pos_of_pos hξ hf_meas hf_pos
  have hI_le : I ≤ ENNReal.ofReal M := by
    calc I ≤ ∫⁻ _ : Ω, ENNReal.ofReal M ∂P :=
          lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hM (ξ ω))
      _ = ENNReal.ofReal M := by rw [lintegral_const, measure_univ, mul_one]
  have hI_nt : I ≠ ⊤ := ne_of_lt (hI_le.trans_lt ENNReal.ofReal_lt_top)
  have hI_real_pos : 0 < I.toReal := ENNReal.toReal_pos hI_pos.ne' hI_nt
  have hI_real_le : I.toReal ≤ M := by
    rw [← ENNReal.toReal_ofReal hM_pos.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hI_le
  let δ : ℝ := (1 - Real.exp (-ε)) * (I.toReal / M)
  have h1_sub_pos : 0 < 1 - Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1_sub_lt : 1 - Real.exp (-ε) < 1 := by linarith [Real.exp_pos (-ε)]
  have hδ_pos : 0 < δ := mul_pos h1_sub_pos (div_pos hI_real_pos hM_pos)
  have hδ_lt_one : δ < 1 := by
    have hdiv_le : I.toReal / M ≤ 1 := (div_le_one hM_pos).mpr hI_real_le
    calc δ = (1 - Real.exp (-ε)) * (I.toReal / M) := rfl
      _ ≤ (1 - Real.exp (-ε)) * 1 := mul_le_mul_of_nonneg_left hdiv_le h1_sub_pos.le
      _ < 1 := by linarith
  rcases (isConvexTight_iff.mp hξ_tight) hδ_pos with ⟨K, hK_conv, hK_comp, hK_prob⟩
  refine ⟨K, hK_conv, hK_comp, ?_⟩
  have hK_meas : MeasurableSet (ξ ⁻¹' K) := hξ hK_comp.isClosed.measurableSet
  have hP_compl : P (ξ ⁻¹' K)ᶜ ≤ ENNReal.ofReal δ := by
    have hsum : P (ξ ⁻¹' K) + P (ξ ⁻¹' K)ᶜ = 1 := by
      rw [measure_add_measure_compl hK_meas, measure_univ]
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by linarith) hδ_pos.le, sub_add_cancel, ENNReal.ofReal_one]
    have hnt : P (ξ ⁻¹' K) ≠ ⊤ := ne_of_lt (prob_le_one.trans_lt ENNReal.one_lt_top)
    exact ENNReal.le_of_add_le_add_left hnt (hsum ▸ h1 ▸ add_le_add_left hK_prob _)
  let I_K : ℝ≥0∞ := ∫⁻ ω, K.indicator (fun x ↦ ENNReal.ofReal (f x)) (ξ ω) ∂P
  have hI_split : I = ∫⁻ ω in ξ ⁻¹' K, ENNReal.ofReal (f (ξ ω)) ∂P +
      ∫⁻ ω in (ξ ⁻¹' K)ᶜ, ENNReal.ofReal (f (ξ ω)) ∂P :=
    (lintegral_add_compl (fun ω ↦ ENNReal.ofReal (f (ξ ω))) hK_meas).symm
  have h_in_K : (∫⁻ ω in ξ ⁻¹' K, ENNReal.ofReal (f (ξ ω)) ∂P) = I_K := by
    rw [← lintegral_indicator hK_meas]
    rfl
  have h_compl_le : (∫⁻ ω in (ξ ⁻¹' K)ᶜ, ENNReal.ofReal (f (ξ ω)) ∂P) ≤
      ENNReal.ofReal (1 - Real.exp (-ε)) * I := by
    calc ∫⁻ ω in (ξ ⁻¹' K)ᶜ, ENNReal.ofReal (f (ξ ω)) ∂P
        ≤ ∫⁻ _ in (ξ ⁻¹' K)ᶜ, ENNReal.ofReal M ∂P :=
          setLIntegral_mono' hK_meas.compl fun ω _ ↦ ENNReal.ofReal_le_ofReal (hM (ξ ω))
      _ = ENNReal.ofReal M * P (ξ ⁻¹' K)ᶜ := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal δ := mul_le_mul_of_nonneg_left hP_compl zero_le
      _ = ENNReal.ofReal (M * δ) := (ENNReal.ofReal_mul hM_pos.le).symm
      _ = ENNReal.ofReal ((1 - Real.exp (-ε)) * I.toReal) := by
          congr 1; dsimp only [δ]; field_simp [hM_pos.ne']
      _ = ENNReal.ofReal (1 - Real.exp (-ε)) * I := by
          rw [ENNReal.ofReal_mul h1_sub_pos.le, ENNReal.ofReal_toReal hI_nt]
  have hI_le_add : I ≤ I_K + ENNReal.ofReal (1 - Real.exp (-ε)) * I := by
    conv_lhs => rw [hI_split, h_in_K]
    exact add_le_add_right h_compl_le _
  have hI_K_le : I_K ≤ I := by
    conv_rhs => rw [hI_split, h_in_K]
    exact le_add_right le_rfl
  have hI_K_nt : I_K ≠ ⊤ := ne_of_lt (hI_K_le.trans_lt hI_nt.lt_top)
  have hreal_le : I.toReal ≤ I_K.toReal + (1 - Real.exp (-ε)) * I.toReal := by
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hI_K_nt,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_nt⟩) hI_le_add
    simpa [ENNReal.toReal_add hI_K_nt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_nt),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal h1_sub_pos.le] using htr
  have hexp_le : Real.exp (-ε) * I.toReal ≤ I_K.toReal := by linarith
  have hI_K_real_pos : 0 < I_K.toReal :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hI_real_pos) hexp_le
  have hlog_real : Real.log I.toReal - ε ≤ Real.log I_K.toReal := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) hI_real_pos) hexp_le
    rwa [Real.log_mul (Real.exp_pos _).ne' hI_real_pos.ne', Real.log_exp, add_comm,
      ← sub_eq_add_neg] at h
  have hlogI : ENNReal.log I = (Real.log I.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hI_nt]
    exact ENNReal.log_ofReal_of_pos hI_real_pos
  have hlogIK : ENNReal.log I_K = (Real.log I_K.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hI_K_nt]
    exact ENNReal.log_ofReal_of_pos hI_K_real_pos
  change ENNReal.log I - (ε : EReal) ≤ ENNReal.log I_K
  rw [hlogI, hlogIK, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact hlog_real

/-- **Lemma 7.8 (`\label{lem:tightness}`, `main.tex:1178–1209`)**:
if $\xi$ is convex tight and $f : E \to (0, \infty)$ is Borel measurable, then for every
$\varepsilon > 0$ there exists a convex compact set $K \subseteq E$ such that
$$\varepsilon^{-1} \wedge \bigl(\log \mathbb{E}_{\mathbb{P}}[f(\xi)] - \varepsilon\bigr)
  \le \log \mathbb{E}_{\mathbb{P}}[f(\xi) \mathbf{1}_K(\xi)].$$ -/
theorem le_log_lintegral_indicator_of_isConvexTight {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → E}
    (hξ : Measurable ξ) (hξ_tight : IsConvexTight P ξ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set E, Convex ℝ K ∧ IsCompact K ∧
      min ((ε⁻¹ : ℝ) : EReal)
        (ENNReal.log (∫⁻ ω, ENNReal.ofReal (f (ξ ω)) ∂P) - (ε : EReal)) ≤
        ENNReal.log (∫⁻ ω, K.indicator (fun x ↦ ENNReal.ofReal (f x)) (ξ ω) ∂P) := by
  let f_n : ℕ → E → ℝ := fun n x ↦ min (f x) ((n + 1 : ℕ) : ℝ)
  have hf_n_meas : ∀ n, Measurable (f_n n) := fun n ↦ hf_meas.min measurable_const
  have hf_n_pos : ∀ n x, 0 < f_n n x := fun n x ↦ lt_min (hf_pos x) (by positivity)
  have hf_n_bdd : ∀ n x, f_n n x ≤ ((n + 1 : ℕ) : ℝ) := fun n _ ↦ min_le_right _ _
  let g_n : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (f_n n (ξ ω))
  have hg_mono : Monotone g_n := fun n₁ n₂ hn ω ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast Nat.add_le_add_right hn 1))
  have hg_meas : ∀ n, Measurable (g_n n) := fun n ↦
    ENNReal.measurable_ofReal.comp ((hf_n_meas n).comp hξ)
  have hg_sup : (fun ω ↦ ⨆ n : ℕ, g_n n ω) = fun ω ↦ ENNReal.ofReal (f (ξ ω)) := by
    ext ω
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (f (ξ ω))
    exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal
      (le_min le_rfl (hn.trans (by exact_mod_cast Nat.le_succ n))))
  have hI_eq : ∫⁻ ω, ENNReal.ofReal (f (ξ ω)) ∂P = ⨆ n : ℕ, ∫⁻ ω, g_n n ω ∂P := by
    rw [← hg_sup]
    exact lintegral_iSup hg_meas hg_mono
  let I : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (f (ξ ω)) ∂P
  let I_n : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ ω, g_n n ω ∂P
  have h_exists_N : ∃ N : ℕ,
      min ((ε⁻¹ : ℝ) : EReal) (ENNReal.log I - (ε : EReal)) ≤
        ENNReal.log (I_n N) - ((ε / 2 : ℝ) : EReal) := by
    by_cases hI_top : I = ⊤
    · have hsup_top : (⨆ n : ℕ, I_n n) = ⊤ := hI_eq.symm.trans hI_top
      have hlt : ENNReal.ofReal (Real.exp (ε⁻¹ + ε / 2)) < ⨆ n : ℕ, I_n n := by
        rw [hsup_top]; exact ENNReal.ofReal_lt_top
      obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt
      refine ⟨N, ?_⟩
      have hlog_ge := ENNReal.log_monotone hN.le
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog_ge
      calc min ((ε⁻¹ : ℝ) : EReal) (ENNReal.log I - (ε : EReal))
          ≤ ((ε⁻¹ : ℝ) : EReal) := min_le_left _ _
        _ = ((ε⁻¹ + ε / 2 : ℝ) : EReal) - ((ε / 2 : ℝ) : EReal) := by
            rw [← EReal.coe_sub]; congr 1; ring
        _ ≤ ENNReal.log (I_n N) - ((ε / 2 : ℝ) : EReal) := by
            rw [sub_eq_add_neg, sub_eq_add_neg]
            exact add_le_add_left hlog_ge _
    · have hI_pos : 0 < I := lintegral_ofReal_pos_of_pos hξ hf_meas hf_pos
      have hI_real_pos : 0 < I.toReal := ENNReal.toReal_pos hI_pos.ne' hI_top
      have htend_I : Tendsto I_n atTop (𝓝 I) := by
        rw [show I = ⨆ n : ℕ, I_n n from hI_eq]
        exact tendsto_atTop_iSup fun n₁ n₂ hn ↦ lintegral_mono fun ω ↦ hg_mono hn ω
      have htend_log : Tendsto (fun n ↦ Real.log (I_n n).toReal) atTop
          (𝓝 (Real.log I.toReal)) :=
        (Real.continuousAt_log hI_real_pos.ne').tendsto.comp
          ((ENNReal.tendsto_toReal hI_top).comp htend_I)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htend_log.eventually (Ioi_mem_nhds (by linarith : Real.log I.toReal - ε / 2 < _)))
      have hI_N_pos : 0 < I_n N := lintegral_ofReal_pos_of_pos hξ (hf_n_meas N) (hf_n_pos N)
      have hI_N_le : I_n N ≤ ENNReal.ofReal ((N + 1 : ℕ) : ℝ) := by
        calc I_n N ≤ ∫⁻ _ : Ω, ENNReal.ofReal ((N + 1 : ℕ) : ℝ) ∂P :=
              lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hf_n_bdd N (ξ ω))
          _ = ENNReal.ofReal ((N + 1 : ℕ) : ℝ) := by rw [lintegral_const, measure_univ, mul_one]
      have hI_N_nt : I_n N ≠ ⊤ := ne_of_lt (hI_N_le.trans_lt ENNReal.ofReal_lt_top)
      have hI_N_real_pos : 0 < (I_n N).toReal := ENNReal.toReal_pos hI_N_pos.ne' hI_N_nt
      have hlogI : ENNReal.log I = (Real.log I.toReal : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hI_top]
        exact ENNReal.log_ofReal_of_pos hI_real_pos
      have hlogIN : ENNReal.log (I_n N) = (Real.log (I_n N).toReal : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hI_N_nt]
        exact ENNReal.log_ofReal_of_pos hI_N_real_pos
      refine ⟨N, ?_⟩
      refine (min_le_right _ _).trans ?_
      rw [hlogI, hlogIN, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [hN N le_rfl]
  rcases h_exists_N with ⟨N, hN_le⟩
  rcases le_log_lintegral_indicator_of_bddAbove hξ hξ_tight (hf_n_meas N) (hf_n_pos N)
    (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)) (hf_n_bdd N) (by positivity : 0 < ε / 2) with
    ⟨K, hK_conv, hK_comp, hK_log⟩
  refine ⟨K, hK_conv, hK_comp, hN_le.trans (hK_log.trans (ENNReal.log_monotone ?_))⟩
  refine lintegral_mono fun ω ↦ ?_
  by_cases hω : ξ ω ∈ K
  · simp [hω, f_n]
  · simp [hω]

end ConvexTightnessLogLemma

section MonotoneCramer

/-- The logarithmic moment generating function
$\Lambda(\mu) := \log \mathbb{E}_{\mathbb{P}}[\exp(\mu(\xi))]$ (`main.tex:1212`), taking
values in `EReal` so that $\Lambda(\mu) < 0$ is accommodated when $\mu(\xi)$ takes negative values
(see `README.md`, `## Formalization Notes`). -/
noncomputable def logMgf {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (P : Measure Ω) (ξ : Ω → E) (μ : E →L[ℝ] ℝ) : EReal :=
  ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (μ (ξ ω))) ∂P)

@[simp]
theorem logMgf_def {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (P : Measure Ω) (ξ : Ω → E) (μ : E →L[ℝ] ℝ) :
    logMgf P ξ μ = ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (μ (ξ ω))) ∂P) := by
  unfold logMgf; rfl

/-- The positive convex conjugate
$\Lambda_+^*(x) := \sup_{\mu \in E_+^*} \{\mu(x) - \Lambda(\mu)\} \in [0, \infty]$
(`main.tex:1214–1215`). -/
noncomputable def logMgfPosConjugate {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Measure Ω) (ξ : Ω → E) (E_plus : Set E) (x : E) : ℝ≥0∞ :=
  (⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E E_plus), ((μ x : EReal) - logMgf P ξ μ)).toENNReal

theorem logMgfPosConjugate_def {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Measure Ω) (ξ : Ω → E) (E_plus : Set E) (x : E) :
    logMgfPosConjugate P ξ E_plus x =
      (⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E E_plus),
        ((μ x : EReal) - logMgf P ξ μ)).toENNReal := by
  unfold logMgfPosConjugate; rfl

theorem logMgfPosConjugate_coe {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → E) (E_plus : Set E) (x : E) :
    ((logMgfPosConjugate P ξ E_plus x : ℝ≥0∞) : EReal) =
      ⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E E_plus), ((μ x : EReal) - logMgf P ξ μ) := by
  rw [logMgfPosConjugate_def, EReal.coe_toENNReal]
  have h0_mem : (0 : E →L[ℝ] ℝ) ∈ dualCone E E_plus :=
    mem_dualCone_iff.mpr fun _ _ ↦ le_rfl
  have h0_eq : (0 : EReal) = ((0 : E →L[ℝ] ℝ) x : EReal) - logMgf P ξ 0 := by simp
  rw [h0_eq]
  exact le_iSup_of_le (0 : E →L[ℝ] ℝ)
    (le_iSup (fun _ : (0 : E →L[ℝ] ℝ) ∈ dualCone E E_plus ↦
      ((0 : E →L[ℝ] ℝ) x : EReal) - logMgf P ξ 0) h0_mem)

private lemma ofReal_finset_prod {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ENNReal.ofReal (∏ i ∈ s, a i) = ∏ i ∈ s, ENNReal.ofReal (a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his,
      ENNReal.ofReal_mul (ha i (Finset.mem_insert_self _ _)),
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))]

private lemma isIncLsc_of_mem_dualCone' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Preorder E] {E_plus : Set E}
    (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ E_plus)
    {μ : E →L[ℝ] ℝ} (hμ : μ ∈ dualCone E E_plus) :
    IsIncLsc (fun x : E ↦ (μ x : EReal)) := by
  rw [isIncLsc_iff]
  refine ⟨fun x y hxy ↦ ?_, (continuous_coe_real_ereal.comp μ.continuous).lowerSemicontinuous,
    fun _ ↦ EReal.coe_ne_top _⟩
  rw [EReal.coe_le_coe_iff]
  rw [mem_dualCone_iff] at hμ
  have hsub : 0 ≤ μ (y - x) := hμ (y - x) ((hle x y).mp hxy)
  rw [map_sub] at hsub
  linarith

private lemma isIncUsc_of_mem_dualCone' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Preorder E] {E_plus : Set E}
    (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ E_plus)
    {μ : E →L[ℝ] ℝ} (hμ : μ ∈ dualCone E E_plus) :
    IsIncUsc (fun x : E ↦ (μ x : EReal)) := by
  rw [isIncUsc_iff]
  refine ⟨fun x y hxy ↦ ?_, (continuous_coe_real_ereal.comp μ.continuous).upperSemicontinuous,
    fun _ ↦ EReal.coe_ne_top _⟩
  rw [EReal.coe_le_coe_iff]
  rw [mem_dualCone_iff] at hμ
  have hsub : 0 ≤ μ (y - x) := hμ (y - x) ((hle x y).mp hxy)
  rw [map_sub] at hsub
  linarith

private lemma isIncLscBddAbove_min_nat {E : Type*} [TopologicalSpace E] [Preorder E]
    {f : E → EReal} (hf : IsIncLsc f) (N : ℕ) :
    IsIncLscBddAbove (fun x ↦ min (f x) ((N : ℝ) : EReal)) := by
  have hf' := isIncLsc_iff.mp hf
  refine isIncLscBddAbove_iff.mpr ⟨isIncLsc_iff.mpr
    ⟨fun _ _ hxy ↦ min_le_min (hf'.1 hxy) le_rfl,
     hf'.2.1.inf lowerSemicontinuous_const,
     fun _ ↦ ne_of_lt (min_le_right _ _ |>.trans_lt (EReal.coe_lt_top _))⟩,
    N, fun _ ↦ min_le_right _ _⟩

private lemma isIncUscBddAbove_min_nat {E : Type*} [TopologicalSpace E] [Preorder E]
    {f : E → EReal} (hf : IsIncUsc f) (N : ℕ) :
    IsIncUscBddAbove (fun x ↦ min (f x) ((N : ℝ) : EReal)) := by
  have hf' := isIncUsc_iff.mp hf
  refine isIncUscBddAbove_iff.mpr ⟨isIncUsc_iff.mpr
    ⟨fun _ _ hxy ↦ min_le_min (hf'.1 hxy) le_rfl,
     hf'.2.1.inf upperSemicontinuous_const,
     fun _ ↦ ne_of_lt (min_le_right _ _ |>.trans_lt (EReal.coe_lt_top _))⟩,
    N, fun _ ↦ min_le_right _ _⟩

private lemma inv_natCast_succ_mul_natCast_succ_ereal (n : ℕ) (z : EReal) :
    ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * (((n + 1 : ℕ) : EReal) * z) = z := by
  cases z with
  | bot =>
    have h1 : (0 : EReal) < ((n + 1 : ℕ) : EReal) := by
      rw [← EReal.coe_natCast]; exact EReal.coe_pos.mpr (by positivity)
    have h2 : (0 : EReal) < ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_pos.mpr (by positivity)
    rw [EReal.mul_bot_of_pos h1, EReal.mul_bot_of_pos h2]
  | top =>
    have h1 : (0 : EReal) < ((n + 1 : ℕ) : EReal) := by
      rw [← EReal.coe_natCast]; exact EReal.coe_pos.mpr (by positivity)
    have h2 : (0 : EReal) < ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) :=
      EReal.coe_pos.mpr (by positivity)
    rw [EReal.mul_top_of_pos h1, EReal.mul_top_of_pos h2]
  | coe r =>
    have hnat : ((n + 1 : ℕ) : EReal) = (((n + 1 : ℕ) : ℝ) : EReal) := EReal.coe_natCast.symm
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hnat, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
      ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private lemma prod_exp_eq_exp_sampleMean {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (ξ : ℕ → Ω → E) (μ : E →L[ℝ] ℝ) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω))) =
      ∏ i ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (μ (ξ i ω))) := by
  have hlin : ((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω) =
      ∑ i ∈ Finset.range (n + 1), μ (ξ i ω) := by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [sampleMean_def, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, map_sum]
  rw [hlin, Real.exp_sum, ofReal_finset_prod _ fun _ _ ↦ (Real.exp_pos _).le]

private lemma lintegral_prod_exp_eq_pow {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (μ : E →L[ℝ] ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω))) ∂P =
      (∫⁻ ω, ENNReal.ofReal (Real.exp (μ (ξ 0 ω))) ∂P) ^ (n + 1) := by
  have heq : (fun ω ↦ ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω)))) =
      fun ω ↦ ∏ i ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (μ (ξ i ω))) :=
    funext (prod_exp_eq_exp_sampleMean ξ μ n)
  rw [heq]
  let g : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (μ x))
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp μ.continuous.measurable)
  have h_ind_exp : iIndepFun (fun i ω ↦ g (ξ i ω)) P := h_indep.comp (fun _ ↦ g) (fun _ ↦ hg)
  have h_prod := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (n + 1))
    (fun i ω ↦ g (ξ i ω)) h_ind_exp (fun i ↦ hg.comp (h_meas i))
  dsimp only [g] at h_prod
  rw [h_prod]
  have hid : ∀ i : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (μ (ξ i ω))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (μ (ξ 0 ω))) ∂P :=
    fun i ↦ ((h_ident i).comp hg).lintegral_eq
  simp [hid]

/-- Upper bound (`main.tex:1240–1250`): for every $\mu \in E_+^*$, the maxitive integral
$\phi_J(\mu)$ with respect to `sampleMeanConcentration` is bounded above by the logarithmic moment
generating function $\Lambda(\mu)$. -/
theorem maxitiveIntegral_dualCone_le_logMgf {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [Preorder E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ i, Measurable (ξ i))
    (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {μ : E →L[ℝ] ℝ} (hμ : μ ∈ dualCone E (E_plus : Set E)) :
    maxitiveIntegral (sampleMeanConcentration P ξ h_meas) (fun x ↦ (μ x : EReal)) ≤
      logMgf P (ξ 0) μ := by
  have hμL : IsIncLsc (fun x : E ↦ (μ x : EReal)) := isIncLsc_of_mem_dualCone' hle hμ
  have hμU : IsIncUsc (fun x : E ↦ (μ x : EReal)) := isIncUsc_of_mem_dualCone' hle hμ
  rw [maxitiveIntegral_eq_iSup_min_nat _ hμL.isIncLscOrUsc]
  refine iSup_le fun N ↦ ?_
  have hgL : IsIncLscBddAbove (fun x ↦ min (μ x : EReal) ((N : ℝ) : EReal)) :=
    isIncLscBddAbove_min_nat hμL N
  have hgU : IsIncUscBddAbove (fun x ↦ min (μ x : EReal) ((N : ℝ) : EReal)) :=
    isIncUscBddAbove_min_nat hμU N
  have hrep := maxitiveIntegral_sampleMeanConcentration_eq P ξ h_meas hgL hgU
  simp only [EReal.coe_natCast] at hrep ⊢
  rw [hrep]
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
  have h_int_le : (∫⁻ ω, EReal.exp (((n + 1 : ℕ) : EReal) *
        min (μ (sampleMean ξ n ω) : EReal) (N : EReal)) ∂P) ≤
      (∫⁻ ω, ENNReal.ofReal (Real.exp (μ (ξ 0 ω))) ∂P) ^ (n + 1) := by
    rw [← lintegral_prod_exp_eq_pow h_indep h_meas h_ident μ n]
    refine lintegral_mono fun ω ↦ ?_
    have hexp_le := EReal.exp_monotone (mul_le_mul_of_nonneg_left
      (min_le_left (μ (sampleMean ξ n ω) : EReal) (N : EReal))
      (by positivity : (0 : EReal) ≤ ((n + 1 : ℕ) : EReal)))
    have hmul : (((n + 1 : ℕ) : EReal) * (μ (sampleMean ξ n ω) : EReal)) =
        ((((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω) : ℝ) : EReal) := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul]
    rw [hmul, EReal.exp_coe] at hexp_le
    exact hexp_le
  have hlog := mul_le_mul_of_nonneg_left (ENNReal.log_monotone h_int_le)
    (EReal.coe_nonneg.mpr (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹))
  rwa [ENNReal.log_pow, inv_natCast_succ_mul_natCast_succ_ereal, ← logMgf_def] at hlog

/-- Proof step `main.tex:1251–1269`: for every $\mu \in E_+^*$, if $\xi_0$ is convex tight, then
$\Lambda(\mu) \le I_{\min}^*(\mu)$. -/
theorem logMgf_le_rateConjugate_minimalRate {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [T2Space E] [Preorder E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ i, Measurable (ξ i))
    (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h_tight : IsConvexTight P (ξ 0))
    {μ : E →L[ℝ] ℝ} (hμ : μ ∈ dualCone E (E_plus : Set E)) :
    logMgf P (ξ 0) μ ≤ rateConjugate (minimalRate (sampleMeanConcentration P ξ h_meas)) μ := by
  classical
  have hμL : IsIncLsc (fun x : E ↦ (μ x : EReal)) := isIncLsc_of_mem_dualCone' hle hμ
  have hμU : IsIncUsc (fun x : E ↦ (μ x : EReal)) := isIncUsc_of_mem_dualCone' hle hμ
  let f_exp : E → ℝ := fun x ↦ Real.exp (μ x)
  have hf_meas : Measurable f_exp := Real.measurable_exp.comp μ.continuous.measurable
  have hf_pos : ∀ x, 0 < f_exp x := fun x ↦ Real.exp_pos _
  have h_eps : ∀ ε : ℝ, 0 < ε →
      min ((ε⁻¹ : ℝ) : EReal) (logMgf P (ξ 0) μ - (ε : EReal)) ≤
        rateConjugate (minimalRate (sampleMeanConcentration P ξ h_meas)) μ := by
    intro ε hε
    rcases le_log_lintegral_indicator_of_isConvexTight (h_meas 0) h_tight hf_meas hf_pos hε with
      ⟨K, hK_conv, hK_comp, hK_log⟩
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    let g_K : E → ℝ≥0∞ := fun x ↦ if x ∈ K then ENNReal.ofReal (Real.exp (μ x)) else 0
    have hgK_meas : Measurable g_K :=
      Measurable.ite hK_meas (ENNReal.measurable_ofReal.comp hf_meas) measurable_const
    have h_indK : iIndepFun (fun i ω ↦ g_K (ξ i ω)) P :=
      h_indep.comp (fun _ ↦ g_K) (fun _ ↦ hgK_meas)
    have h_identK : ∀ i : ℕ, ∫⁻ ω, g_K (ξ i ω) ∂P = ∫⁻ ω, g_K (ξ 0 ω) ∂P :=
      fun i ↦ ((h_ident i).comp hgK_meas).lintegral_eq
    have h_pow_le : ∀ n : ℕ,
        (∫⁻ ω, K.indicator (fun x ↦ ENNReal.ofReal (f_exp x)) (ξ 0 ω) ∂P) ^ (n + 1) ≤
          ∫⁻ ω, (if sampleMean ξ n ω ∈ K
            then ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω)))
            else 0) ∂P := fun n ↦ by
      have heq0 : (∫⁻ ω, K.indicator (fun x ↦ ENNReal.ofReal (f_exp x)) (ξ 0 ω) ∂P) =
          ∫⁻ ω, g_K (ξ 0 ω) ∂P :=
        lintegral_congr fun ω ↦ by by_cases hω : ξ 0 ω ∈ K <;> simp [g_K, f_exp, hω]
      rw [heq0]
      have h_prod := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (n + 1))
        (fun i ω ↦ g_K (ξ i ω)) h_indK (fun i ↦ hgK_meas.comp (h_meas i))
      have h_pow : (∫⁻ ω, g_K (ξ 0 ω) ∂P) ^ (n + 1) =
          ∏ i ∈ Finset.range (n + 1), ∫⁻ ω, g_K (ξ i ω) ∂P := by
        simp [h_identK]
      rw [h_pow, ← h_prod]
      refine lintegral_mono fun ω ↦ ?_
      by_cases hall : ∀ i ∈ Finset.range (n + 1), ξ i ω ∈ K
      · have hmean_mem : sampleMean ξ n ω ∈ K := by
          rw [sampleMean_def, Finset.smul_sum]
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          exact hK_conv.sum_mem (fun _ _ ↦ by positivity) (by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            exact mul_inv_cancel₀ hne) hall
        have hprod_eq : (∏ i ∈ Finset.range (n + 1), g_K (ξ i ω)) =
            ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω))) := by
          rw [prod_exp_eq_exp_sampleMean ξ μ n ω]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp [g_K, hall i hi]
        simp [hmean_mem, hprod_eq]
      · push Not at hall
        rcases hall with ⟨i₀, hi₀, hi₀_not⟩
        have h0 : g_K (ξ i₀ ω) = 0 := by simp [g_K, hi₀_not]
        rw [Finset.prod_eq_zero hi₀ h0]
        exact zero_le
    have h_log_pow : ∀ n : ℕ,
        ENNReal.log (∫⁻ ω, K.indicator (fun x ↦ ENNReal.ofReal (f_exp x)) (ξ 0 ω) ∂P) ≤
          ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (∫⁻ ω, (if sampleMean ξ n ω ∈ K
              then ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω)))
              else 0) ∂P) := fun n ↦ by
      have hlog := mul_le_mul_of_nonneg_left (ENNReal.log_monotone (h_pow_le n))
        (EReal.coe_nonneg.mpr (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹))
      rwa [ENNReal.log_pow, inv_natCast_succ_mul_natCast_succ_ereal] at hlog
    have h_rem := limsup_exp_indicator_compact_le_iSup_sub_minimalRate
      (fun n ↦ borelERealExpectation P (sampleMean ξ n))
      (fun n ↦ isSublinearExpectationOnBorel_borelERealExpectation P
        (measurable_sampleMean h_meas n))
      hK_comp hK_meas hμL hμU
    have h_rem_eq : ∀ n : ℕ, (borelERealExpectation P (sampleMean ξ n) fun x ↦
          if x ∈ K then EReal.exp (((n + 1 : ℕ) : EReal) * (μ x : EReal)) else 0).toENNReal =
        ∫⁻ ω, (if sampleMean ξ n ω ∈ K
          then ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω)))
          else 0) ∂P := fun n ↦ by
      rw [borelERealExpectation_nonneg P (sampleMean ξ n) (fun x ↦ by
        by_cases hx : x ∈ K
        · simp only [hx, ↓reduceIte]
          exact EReal.coe_ennreal_nonneg _
        · simp [hx]), EReal.toENNReal_coe]
      congr 1; ext ω
      by_cases hω : sampleMean ξ n ω ∈ K
      · have hmul : (((n + 1 : ℕ) : EReal) * (μ (sampleMean ξ n ω) : EReal)) =
            ((((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω) : ℝ) : EReal) := by
          rw [← EReal.coe_natCast, ← EReal.coe_mul]
        simp only [hω, ↓reduceIte]
        rw [hmul, EReal.exp_coe, EReal.toENNReal_coe]
      · simp [hω]
    have h_const_le :
        ENNReal.log (∫⁻ ω, K.indicator (fun x ↦ ENNReal.ofReal (f_exp x)) (ξ 0 ω) ∂P) ≤
          limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (∫⁻ ω, (if sampleMean ξ n ω ∈ K
              then ENNReal.ofReal (Real.exp (((n + 1 : ℕ) : ℝ) * μ (sampleMean ξ n ω)))
              else 0) ∂P)) atTop :=
      le_limsup_of_frequently_le (Eventually.of_forall h_log_pow).frequently (by isBoundedDefault)
    have h_min_eq : ∀ y : E,
        minimalRate (asympCapacityConcentration (fun n ↦ borelERealExpectation P (sampleMean ξ n))
          (fun n ↦ isSublinearExpectationOnBorel_borelERealExpectation P
            (measurable_sampleMean h_meas n))) y =
        minimalRate (sampleMeanConcentration P ξ h_meas) y := fun y ↦ by
      rw [minimalRate_def, minimalRate_def]
      congr 1; refine iSup_congr fun g ↦ iSup_congr fun hg ↦ ?_
      congr 1
      rw [maxitiveIntegral_of_isIncLsc _ hg, maxitiveIntegral_of_isIncLsc _ hg]
      refine iSup_congr fun c ↦ ?_
      have hOm : MeasurableSet {x : E | (c : EReal) < g x} :=
        ((isIncLsc_iff.mp hg).2.1.isOpen_preimage (c : EReal)).measurableSet
      rw [asympCapacityConcentration_apply, asympLogRate_def,
        sampleMeanConcentration_apply P ξ h_meas hOm]
      congr 3; ext n; congr 2
      exact sublinearCapacity_borelERealExpectation P (measurable_sampleMean h_meas n) hOm
    have h_sup_eq : (⨆ x : E, (μ x : EReal) -
          ((minimalRate (asympCapacityConcentration
            (fun n ↦ borelERealExpectation P (sampleMean ξ n))
            (fun n ↦ isSublinearExpectationOnBorel_borelERealExpectation P
              (measurable_sampleMean h_meas n))) x : ℝ≥0∞) : EReal)) =
        rateConjugate (minimalRate (sampleMeanConcentration P ξ h_meas)) μ := by
      simp only [h_min_eq, rateConjugate_eq_iSup]
    simp only [h_rem_eq] at h_rem
    exact (hK_log.trans (h_const_le.trans h_rem)).trans_eq h_sup_eq
  cases hL : logMgf P (ξ 0) μ with
  | bot => exact bot_le
  | top =>
    have hall : ∀ M : ℝ, 0 < M →
        (M : EReal) ≤ rateConjugate (minimalRate (sampleMeanConcentration P ξ h_meas)) μ := by
      intro M hM
      have hM_le := h_eps M⁻¹ (inv_pos.mpr hM)
      rw [hL, EReal.top_sub_coe, inv_inv, min_top_right] at hM_le
      exact hM_le
    have hconj_top : rateConjugate (minimalRate (sampleMeanConcentration P ξ h_meas)) μ = ⊤ := by
      by_contra hnt
      cases hval : rateConjugate (minimalRate (sampleMeanConcentration P ξ h_meas)) μ with
      | top => exact absurd hval hnt
      | bot =>
        have h1 := hall 1 zero_lt_one
        rw [hval] at h1
        exact absurd h1 (not_le.mpr (EReal.bot_lt_coe 1))
      | coe r =>
        have h1 := hall (max r 0 + 1) (by positivity)
        rw [hval, EReal.coe_le_coe_iff] at h1
        linarith [le_max_left r 0]
    rw [hconj_top]
  | coe r =>
    have h_all : ∀ ε : ℝ, 0 < ε →
        ((r - ε : ℝ) : EReal) ≤
          rateConjugate (minimalRate (sampleMeanConcentration P ξ h_meas)) μ := by
      intro ε hε
      let δ : ℝ := min ε ((|r| + 1)⁻¹)
      have hδ_pos : 0 < δ := lt_min hε (inv_pos.mpr (by positivity))
      have hδ_le_eps : δ ≤ ε := min_le_left _ _
      have hδ_le_inv : δ ≤ (|r| + 1)⁻¹ := min_le_right _ _
      have hmin_eq : min ((δ⁻¹ : ℝ) : EReal) ((r : EReal) - (δ : EReal)) =
          ((r - δ : ℝ) : EReal) := by
        rw [← EReal.coe_sub]
        refine min_eq_right (EReal.coe_le_coe_iff.mpr ?_)
        have h1 : |r| + 1 ≤ δ⁻¹ := (le_inv_comm₀ (by positivity) hδ_pos).mpr hδ_le_inv
        have h2 : r ≤ |r| := le_abs_self r
        linarith
      have h1 := h_eps δ hδ_pos
      rw [hL, hmin_eq] at h1
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans h1
    cases hval : rateConjugate (minimalRate (sampleMeanConcentration P ξ h_meas)) μ with
    | top => exact le_top
    | bot =>
      have h1 := h_all 1 zero_lt_one
      rw [hval] at h1
      exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      have h1 := h_all ((r - s) / 2) (by linarith)
      rw [hval, EReal.coe_le_coe_iff] at h1
      linarith

/-- **Theorem 7.9, Part 1 (`\label{eq:mgfII}`, `main.tex:1220–1222`)**: if $\xi$ is convex tight,
then for all $x \in E$,
$$I_{\min}(x) = \sup_{\mu \in E_+^*} \{\mu(x) - \Lambda(\mu)\}.$$ -/
theorem minimalRate_sampleMean_eq_iSup_sub_logMgf {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ i, Measurable (ξ i))
    (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h_tight : IsConvexTight P (ξ 0))
    (x : E) :
    ((minimalRate (sampleMeanConcentration P ξ h_meas) x : ℝ≥0∞) : EReal) =
      ⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E (E_plus : Set E)),
        ((μ x : EReal) - logMgf P (ξ 0) μ) := by
  let J := sampleMeanConcentration P ξ h_meas
  have hphi_le_log : ∀ μ ∈ dualCone E (E_plus : Set E),
      maxitiveIntegral J (fun y ↦ (μ y : EReal)) ≤ logMgf P (ξ 0) μ :=
    fun μ hμ ↦ maxitiveIntegral_dualCone_le_logMgf E_plus hle h_indep h_meas h_ident hμ
  have hlog_le_conj : ∀ μ ∈ dualCone E (E_plus : Set E),
      logMgf P (ξ 0) μ ≤ rateConjugate (minimalRate J) μ :=
    fun μ hμ ↦ logMgf_le_rateConjugate_minimalRate E_plus hle h_indep h_meas h_ident h_tight hμ
  have hconj : ∀ μ ∈ dualCone E (E_plus : Set E),
      maxitiveIntegral J (fun y ↦ (μ y : EReal)) ≤ rateConjugate (minimalRate J) μ :=
    fun μ hμ ↦ (hphi_le_log μ hμ).trans (hlog_le_conj μ hμ)
  have hconv := convex_epigraph_minimalRate_sampleMean E_plus hle h_indep h_meas h_ident
  have hrep_phi := minimalRate_eq_iSup_dualCone E_plus hle J hconv hconj x
  have hproper : ∃ x₀ : E, minimalRate J x₀ ≠ ⊤ := by
    by_contra hall
    push Not at hall
    have hconj0 : rateConjugate (minimalRate J) (0 : E →L[ℝ] ℝ) = ⊥ := by
      rw [rateConjugate_eq_iSup, iSup_eq_bot]
      intro y
      rw [hall y, EReal.coe_ennreal_top, EReal.sub_top]
    have hlog0 : logMgf P (ξ 0) 0 = 0 := by simp [logMgf]
    have h0_mem : (0 : E →L[ℝ] ℝ) ∈ dualCone E (E_plus : Set E) :=
      mem_dualCone_iff.mpr fun _ _ ↦ by simp
    have hle0 := hlog_le_conj 0 h0_mem
    rw [hlog0, hconj0] at hle0
    exact absurd hle0 (not_le.mpr (EReal.bot_lt_coe 0))
  have hFM : TauCeti.fenchelConjugate (evalPairing E).flip
      (TauCeti.fenchelConjugate (evalPairing E) (fun y ↦ ((minimalRate J y : ℝ≥0∞) : EReal))) =
      fun y ↦ ((minimalRate J y : ℝ≥0∞) : EReal) :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      (fun ℓ ↦ ⟨ℓ, fun _ ↦ by rw [evalPairing_apply]⟩) hconv (by
        have hlsc := minimalRate_lowerSemicontinuous J
        exact continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlsc
          (fun _ _ h ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))
      (fun _ ↦ EReal.coe_ennreal_ne_bot _)
  have hconj_eq : ∀ μ : E →L[ℝ] ℝ,
      TauCeti.fenchelConjugate (evalPairing E)
        (fun y ↦ ((minimalRate J y : ℝ≥0∞) : EReal)) μ =
      rateConjugate (minimalRate J) μ := fun μ ↦ by
    rw [TauCeti.fenchelConjugate_apply, rateConjugate_eq_iSup]
    simp only [evalPairing_apply]
  have h_le_conj_sup : ((minimalRate J x : ℝ≥0∞) : EReal) ≤
      ⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E (E_plus : Set E)),
        ((μ x : EReal) - rateConjugate (minimalRate J) μ) := by
    have hx_eq := congr_fun hFM x
    rw [← hx_eq, TauCeti.fenchelConjugate_apply]
    simp only [LinearMap.flip_apply, evalPairing_apply, hconj_eq]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ ∈ dualCone E (E_plus : Set E)
    · exact le_iSup_of_le μ (le_iSup (fun _ ↦ (μ x : EReal) - rateConjugate (minimalRate J) μ) hμ)
    · have htop : rateConjugate (minimalRate J) μ = ⊤ :=
        rateConjugate_eq_top_of_notMem_dualCone E_plus hle hproper (minimalRate_monotone J) hμ
      rw [htop, EReal.sub_top]
      exact bot_le
  have hsub_le : ∀ {a b c : EReal}, b ≤ c → a - c ≤ a - b := fun hbc ↦ by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_right (EReal.neg_le_neg_iff.mpr hbc) _
  have h_conj_le_log :
      (⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E (E_plus : Set E)),
        ((μ x : EReal) - rateConjugate (minimalRate J) μ)) ≤
      ⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E (E_plus : Set E)),
        ((μ x : EReal) - logMgf P (ξ 0) μ) :=
    iSup_le fun μ ↦ iSup_le fun hμ ↦
      le_iSup_of_le μ (le_iSup_of_le hμ (hsub_le (hlog_le_conj μ hμ)))
  have h_log_le_phi :
      (⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E (E_plus : Set E)),
        ((μ x : EReal) - logMgf P (ξ 0) μ)) ≤
      ⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E (E_plus : Set E)),
        ((μ x : EReal) - maxitiveIntegral J (fun y ↦ (μ y : EReal))) :=
    iSup_le fun μ ↦ iSup_le fun hμ ↦
      le_iSup_of_le μ (le_iSup_of_le hμ (hsub_le (hphi_le_log μ hμ)))
  exact le_antisymm (h_le_conj_sup.trans h_conj_le_log) (h_log_le_phi.trans hrep_phi.symm.le)

/-- **Theorem 7.9, Part 2 (repaired `\label{eq:upperCramer}`, `main.tex:1224–1227`)**:
for every compactly generated closed upper set $C \in \mathcal{C}_c^\uparrow$,
$$\limsup_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in C) \le -\inf_{x \in C} I_{\min}(x).$$
(The source preprint accidentally omitted $\log$ in display `\eqref{eq:upperCramer}` at
`main.tex:1225`; see `Errata.lean` and `README.md`, `## Formalization Notes`.) -/
theorem sampleMeanConcentration_upper_compactGen {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    {E_plus : Set E} (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ E_plus)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_meas : ∀ i, Measurable (ξ i))
    {C : Set E} (hC : IsCompactGenClosedUpper C) :
    limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ n ⁻¹' C))) atTop ≤
      -((⨅ x ∈ C, minimalRate (sampleMeanConcentration P ξ h_meas) x : ℝ≥0∞) : EReal) := by
  have hCm : MeasurableSet C := (isClosedUpper_iff.mp hC.isClosedUpper).1.measurableSet
  rw [← sampleMeanConcentration_apply P ξ h_meas hCm]
  exact (isWeaklyMaxitive_sampleMeanConcentration P ξ h_meas).satisfies_upper_compactGen
    (hasBasisUpperLower_convexOpenBasis E hle) hC

private lemma isCompactGenClosedUpper_upperClosure_cone {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (hE_plus_closed : IsClosed (E_plus : Set E)) {K : Set E} (hK : IsCompact K) :
    IsCompactGenClosedUpper (upperClosure K : Set E) := by
  have heq : (upperClosure K : Set E) = K + (E_plus : Set E) := by
    ext y
    simp only [SetLike.mem_coe, mem_upperClosure, hle, Set.mem_add]
    refine ⟨fun ⟨a, ha, hya⟩ ↦ ⟨a, ha, y - a, hya, add_sub_cancel a y⟩, ?_⟩
    rintro ⟨a, ha, p, hp, rfl⟩
    exact ⟨a, ha, by simpa [add_sub_cancel_left] using hp⟩
  have hclosed : IsClosed (upperClosure K : Set E) := by
    rw [heq]
    exact hE_plus_closed.add_left_of_isCompact hK
  exact isCompactGenClosedUpper_iff.mpr
    ⟨isClosedUpper_iff.mpr ⟨hclosed, (upperClosure K).upper⟩, K, hK, rfl⟩

private lemma convex_upperClosure_cone' {E : Type*} [AddCommGroup E] [Module ℝ E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {K : Set E} (hK : Convex ℝ K) :
    Convex ℝ (upperClosure K : Set E) := by
  have heq : (upperClosure K : Set E) = K + (E_plus : Set E) := by
    ext y
    simp only [SetLike.mem_coe, mem_upperClosure, hle, Set.mem_add]
    refine ⟨fun ⟨a, ha, hya⟩ ↦ ⟨a, ha, y - a, hya, add_sub_cancel a y⟩, ?_⟩
    rintro ⟨a, ha, p, hp, rfl⟩
    exact ⟨a, ha, by simpa [add_sub_cancel_left] using hp⟩
  rw [heq]
  exact hK.add E_plus.convex

/-- Lower asymptotic concentration
$\underline{J}_A := \liminf_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in A)$
associated to the sample means of $(\xi_i)$ (`main.tex:1279`). -/
noncomputable def sampleMeanLowerConcentration {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → E)
    (hξ : ∀ i, Measurable (ξ i)) : Concentration E where
  toFun A :=
    liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (sublinearCapacity (borelERealExpectation P (sampleMean ξ n)) A)) atTop
  map_empty := by
    have heq : (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (borelERealExpectation P (sampleMean ξ n)) ∅)) =
        fun _ ↦ (⊥ : EReal) := funext fun n ↦ by
      have hℰ := isSublinearExpectationOnBorel_borelERealExpectation P (measurable_sampleMean hξ n)
      rw [sublinearCapacity_empty _ hℰ, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))
    rw [heq, liminf_const]
  map_univ := by
    have heq : (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (borelERealExpectation P (sampleMean ξ n)) Set.univ)) =
        fun _ ↦ (0 : EReal) := funext fun n ↦ by
      have hℰ := isSublinearExpectationOnBorel_borelERealExpectation P (measurable_sampleMean hξ n)
      rw [sublinearCapacity_univ _ hℰ, ENNReal.log_one, mul_zero]
    rw [heq, liminf_const]
  le_zero A hA := by
    have hAm : MeasurableSet A :=
      (isOpenOrClosedUpper_iff.mp hA).elim (fun hO ↦ (isOpenUpper_iff.mp hO).1.measurableSet)
        (fun hC ↦ (isClosedUpper_iff.mp hC).1.measurableSet)
    refine (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)).trans_eq
      (liminf_const (0 : EReal))
    have hℰ := isSublinearExpectationOnBorel_borelERealExpectation P (measurable_sampleMean hξ n)
    exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (by positivity))
      ((ENNReal.log_monotone (sublinearCapacity_le_one _ hℰ hAm)).trans_eq ENNReal.log_one)
  mono A B hA hB hAB := by
    have hAm : MeasurableSet A :=
      (isOpenOrClosedUpper_iff.mp hA).elim (fun hO ↦ (isOpenUpper_iff.mp hO).1.measurableSet)
        (fun hC ↦ (isClosedUpper_iff.mp hC).1.measurableSet)
    have hBm : MeasurableSet B :=
      (isOpenOrClosedUpper_iff.mp hB).elim (fun hO ↦ (isOpenUpper_iff.mp hO).1.measurableSet)
        (fun hC ↦ (isClosedUpper_iff.mp hC).1.measurableSet)
    refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    have hℰ := isSublinearExpectationOnBorel_borelERealExpectation P (measurable_sampleMean hξ n)
    exact mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (sublinearCapacity_mono _ hℰ hAm hBm hAB))
      (EReal.coe_nonneg.mpr (by positivity))

theorem sampleMeanLowerConcentration_apply {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → E) (hξ : ∀ i, Measurable (ξ i))
    {A : Set E} (hA : MeasurableSet A) :
    sampleMeanLowerConcentration P ξ hξ A =
      liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ n ⁻¹' A))) atTop := by
  change liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (sublinearCapacity (borelERealExpectation P (sampleMean ξ n)) A)) atTop = _
  congr 2; ext n; congr 2
  exact sublinearCapacity_borelERealExpectation P (measurable_sampleMean hξ n) hA

/-- Minimal rate function equality $\underline{I}_{\min} = I_{\min}$ (`main.tex:1279–1284`):
on basic convex open sets $U$, ${\uparrow}U$ is convex open upper, so the limit in Lemma 7.5 exists
and $\underline{J}_{{\uparrow}U} = J_{{\uparrow}U}$. -/
theorem minimalRate_sampleMeanLowerConcentration_eq {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ i, Measurable (ξ i))
    (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) :
    minimalRate (sampleMeanLowerConcentration P ξ h_meas) =
      minimalRate (sampleMeanConcentration P ξ h_meas) := by
  funext x
  apply EReal.coe_ennreal_injective
  rw [← neg_inj,
    neg_minimalRate_eq_iInf_nhds (sampleMeanLowerConcentration P ξ h_meas)
      (hasBasisUpperLower_convexOpenBasis E hle) x,
    neg_minimalRate_eq_iInf_nhds (sampleMeanConcentration P ξ h_meas)
      (hasBasisUpperLower_convexOpenBasis E hle) x]
  refine iInf_congr fun U ↦ iInf_congr fun hU ↦ iInf_congr fun _ ↦ ?_
  rcases (mem_convexOpenBasis_iff E).mp hU with ⟨hU_open, hU_conv⟩
  have hupU_ou : IsOpenUpper (upperClosure U : Set E) :=
    isOpenUpper_upperClosure_of_isOpen hle hU_open
  have hupU_conv : Convex ℝ (upperClosure U : Set E) :=
    convex_upperClosure_cone' E_plus hle hU_conv
  have hupU_meas : MeasurableSet (upperClosure U : Set E) :=
    (isOpenUpper_iff.mp hupU_ou).1.measurableSet
  obtain ⟨htend, _⟩ := tendsto_sampleMeanConcentration_of_convex_isOpenUpper
    h_indep h_meas h_ident hupU_conv hupU_ou
  rw [sampleMeanLowerConcentration_apply P ξ h_meas hupU_meas]
  exact htend.liminf_eq

/-- **Theorem 7.9, Part 3 (repaired `\label{eq:lowerCramer}`, `main.tex:1228–1231`)**:
for every open upper set $O \in \mathcal{O}^\uparrow$,
$$\liminf_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in O) \ge -\inf_{x \in O} I_{\min}(x).$$
(The source preprint accidentally omitted $\log$ in display `\eqref{eq:lowerCramer}` at
`main.tex:1229`; see `README.md`, `## Formalization Notes`.) -/
theorem sampleMeanConcentration_lower_isOpenUpper {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ i, Measurable (ξ i))
    (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {O : Set E} (hO : IsOpenUpper O) :
    -((⨅ x ∈ O, minimalRate (sampleMeanConcentration P ξ h_meas) x : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop := by
  have hOm : MeasurableSet O := (isOpenUpper_iff.mp hO).1.measurableSet
  rw [← sampleMeanLowerConcentration_apply P ξ h_meas hOm,
    ← minimalRate_sampleMeanLowerConcentration_eq E_plus hle h_indep h_meas h_ident]
  exact minimalRate_satisfies_LDPL (sampleMeanLowerConcentration P ξ h_meas) hO

/-- **Theorem 7.9, Part 4 (repaired convex-open limit, `main.tex:1232–1237`)**:
if $E_+$ is a closed convex cone and $X_n$ is convex tight for every $n$, then for every convex
open upper set $O \in \mathcal{O}^\uparrow$,
$$\lim_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in O) = -\inf_{x \in O} I_{\min}(x).$$
(The source preprint accidentally omitted $\log$ in the display at `main.tex:1234`; see
`Errata.lean` and `README.md`, `## Formalization Notes`.) -/
theorem tendsto_log_prob_sampleMean_of_convex_isOpenUpper {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (hE_plus_closed : IsClosed (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ i, Measurable (ξ i))
    (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hXn_tight : ∀ n : ℕ, IsConvexTight P (sampleMean ξ n))
    {O : Set E} (hO_conv : Convex ℝ O) (hO : IsOpenUpper O) :
    Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop
      (𝓝 (-((⨅ x ∈ O, minimalRate (sampleMeanConcentration P ξ h_meas) x : ℝ≥0∞) : EReal))) := by
  let J := sampleMeanConcentration P ξ h_meas
  obtain ⟨htend, hsup⟩ :=
    tendsto_sampleMeanConcentration_of_convex_isOpenUpper h_indep h_meas h_ident hO_conv hO
  have hlower : -((⨅ x ∈ O, minimalRate J x : ℝ≥0∞) : EReal) ≤ J O :=
    minimalRate_satisfies_LDPL J hO
  have hupper_eps : ∀ ε : ℝ, 0 < ε →
      J O ≤ -((⨅ x ∈ O, minimalRate J x : ℝ≥0∞) : EReal) + (ε : EReal) := fun ε hε ↦ by
    rw [hsup]
    refine iSup_le fun N ↦ ?_
    by_cases hp0 : P (sampleMean ξ N ⁻¹' O) = 0
    · rw [hp0, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
      exact bot_le
    let p₀ : ℝ≥0∞ := P (sampleMean ξ N ⁻¹' O)
    have hp₀_pos : 0 < p₀ := pos_iff_ne_zero.mpr hp0
    have hp₀_nt : p₀ ≠ ⊤ := ne_of_lt (prob_le_one.trans_lt ENNReal.one_lt_top)
    have hp₀_real_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀_pos.ne' hp₀_nt
    let δ : ℝ := (1 - Real.exp (-(((N + 1 : ℕ) : ℝ) * ε))) * p₀.toReal
    have hδ_pos : 0 < δ :=
      mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
        have hpos : 0 < ((N + 1 : ℕ) : ℝ) * ε := by positivity
        linarith))) hp₀_real_pos
    have h_inner := isConvexInnerRegular_iff.mp
      ((hXn_tight N).isConvexInnerRegular (measurable_sampleMean h_meas N))
    rcases h_inner hδ_pos hO_conv (isOpenUpper_iff.mp hO).1 with
      ⟨K, hK_conv, hK_comp, hKO, hp_approx⟩
    let p_K : ℝ≥0∞ := P (sampleMean ξ N ⁻¹' K)
    have hpK_nt : p_K ≠ ⊤ := ne_of_lt (prob_le_one.trans_lt ENNReal.one_lt_top)
    have hp_real : p₀.toReal ≤ p_K.toReal + δ := by
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpK_nt, ENNReal.ofReal_ne_top⟩)
        hp_approx
      simpa [ENNReal.toReal_add hpK_nt ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hδ_pos.le] using htr
    have hexp_le : Real.exp (-(((N + 1 : ℕ) : ℝ) * ε)) * p₀.toReal ≤ p_K.toReal := by
      dsimp only [δ] at hp_real; linarith
    have hpK_real_pos : 0 < p_K.toReal :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hp₀_real_pos) hexp_le
    have hlog_real : ((N + 1 : ℕ) : ℝ)⁻¹ * Real.log p₀.toReal - ε ≤
        ((N + 1 : ℕ) : ℝ)⁻¹ * Real.log p_K.toReal := by
      have hn1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hp₀_real_pos) hexp_le
      rw [Real.log_mul (Real.exp_pos _).ne' hp₀_real_pos.ne', Real.log_exp] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn1.le)
      have h_eq : ((N + 1 : ℕ) : ℝ)⁻¹ * (-(((N + 1 : ℕ) : ℝ) * ε) + Real.log p₀.toReal) =
          ((N + 1 : ℕ) : ℝ)⁻¹ * Real.log p₀.toReal - ε := by
        field_simp [hn1.ne']; ring
      rwa [h_eq] at h2
    have hlog0 : ENNReal.log p₀ = (Real.log p₀.toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hp₀_nt]
      exact ENNReal.log_ofReal_of_pos hp₀_real_pos
    have hlogK : ENNReal.log p_K = (Real.log p_K.toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hpK_nt]
      exact ENNReal.log_ofReal_of_pos hpK_real_pos
    have h_step1 : ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log p₀ - (ε : EReal) ≤
        ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log p_K := by
      rw [hlog0, hlogK, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hlog_real
    have h_step2 : ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log p_K ≤
        ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P (sampleMean ξ N ⁻¹' (upperClosure K : Set E))) :=
      mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono (preimage_mono subset_upperClosure)))
        (EReal.coe_nonneg.mpr (by positivity))
    have hupK_ccu : IsCompactGenClosedUpper (upperClosure K : Set E) :=
      isCompactGenClosedUpper_upperClosure_cone E_plus hle hE_plus_closed hK_comp
    have hupK_conv : Convex ℝ (upperClosure K : Set E) :=
      convex_upperClosure_cone' E_plus hle hK_conv
    have h_step3 : ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P (sampleMean ξ N ⁻¹' (upperClosure K : Set E))) ≤
        J (upperClosure K : Set E) := by
      rw [sampleMeanConcentration_eq_iSup_of_convex h_indep h_meas h_ident hupK_conv
        hupK_ccu.isOpenOrClosedUpper]
      exact le_iSup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ n ⁻¹' (upperClosure K : Set E)))) N
    have h_step4 : J (upperClosure K : Set E) ≤
        -((⨅ x ∈ (upperClosure K : Set E), minimalRate J x : ℝ≥0∞) : EReal) :=
      (isWeaklyMaxitive_sampleMeanConcentration P ξ h_meas).satisfies_upper_compactGen
        (hasBasisUpperLower_convexOpenBasis E hle) hupK_ccu
    have hupK_sub : (upperClosure K : Set E) ⊆ O := fun y hy ↦ by
      rcases mem_upperClosure.mp hy with ⟨k, hk, hky⟩
      exact (isOpenUpper_iff.mp hO).2 hky (hKO hk)
    have h_step5 : -((⨅ x ∈ (upperClosure K : Set E), minimalRate J x : ℝ≥0∞) : EReal) ≤
        -((⨅ x ∈ O, minimalRate J x : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (biInf_mono fun x hx ↦ hupK_sub hx))
    have h_sub_le : ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log p₀ - (ε : EReal) ≤
        -((⨅ x ∈ O, minimalRate J x : ℝ≥0∞) : EReal) :=
      h_step1.trans (h_step2.trans (h_step3.trans (h_step4.trans h_step5)))
    have h_add := add_le_add_right h_sub_le (ε : EReal)
    rw [hlog0, ← EReal.coe_mul, add_comm (ε : EReal), EReal.sub_add_cancel,
      add_comm (ε : EReal)] at h_add
    rwa [hlog0, ← EReal.coe_mul]
  have hupper : J O ≤ -((⨅ x ∈ O, minimalRate J x : ℝ≥0∞) : EReal) := by
    cases hR : (-((⨅ x ∈ O, minimalRate J x : ℝ≥0∞) : EReal)) with
    | top => exact le_top
    | bot =>
      have h1 := hupper_eps 1 zero_lt_one
      rw [hR, EReal.bot_add] at h1
      exact h1
    | coe s =>
      cases hJO : J O with
      | bot => exact bot_le
      | top =>
        have h1 := hupper_eps 1 zero_lt_one
        rw [hR, hJO, ← EReal.coe_add, top_le_iff] at h1
        exact absurd h1 (EReal.coe_ne_top _)
      | coe r =>
        rw [EReal.coe_le_coe_iff]
        by_contra hlt; push Not at hlt
        have h1 := hupper_eps ((r - s) / 2) (by linarith)
        rw [hR, hJO, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        linarith
  have hJO_eq : J O = -((⨅ x ∈ O, minimalRate J x : ℝ≥0∞) : EReal) := le_antisymm hupper hlower
  rwa [← hJO_eq]

/-- **Theorem 7.9, Part 1 (`\label{eq:mgfII}`, `main.tex:1220–1222`)**: in $[0, \infty]$-valued
form, $I_{\min}(x) = \Lambda_+^*(x)$ for every $x \in E$. -/
theorem minimalRate_sampleMean_eq_logMgfPosConjugate {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ i, Measurable (ξ i))
    (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h_tight : IsConvexTight P (ξ 0))
    (x : E) :
    minimalRate (sampleMeanConcentration P ξ h_meas) x =
      logMgfPosConjugate P (ξ 0) (E_plus : Set E) x := by
  apply EReal.coe_ennreal_injective
  rw [minimalRate_sampleMean_eq_iSup_sub_logMgf E_plus hle h_indep h_meas h_ident h_tight x,
    logMgfPosConjugate_coe]

/-- **Theorem 7.9 (`\label{thm:CramerRate}`, `main.tex:1217–1238`)**: monotone Cramér's theorem
for sample means of an i.i.d. sequence $(\xi_n)_{n \in \mathbb{N}}$ on a locally convex Hausdorff
topological real vector space $E$ preordered by a closed convex cone $E_+$, bundling the dual
formula `\eqref{eq:mgfII}`, the repaired compactly generated upper bound
`\eqref{eq:upperCramer}` (`main.tex:1225`), the repaired open upper lower bound
`\eqref{eq:lowerCramer}` (`main.tex:1229`), and the repaired convex-open limit
(`main.tex:1234`). -/
theorem monotoneCramer_theorem {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (hE_plus_closed : IsClosed (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ i, Measurable (ξ i))
    (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h_tight : IsConvexTight P (ξ 0)) :
    (∀ x : E, ((minimalRate (sampleMeanConcentration P ξ h_meas) x : ℝ≥0∞) : EReal) =
      ⨆ (μ : E →L[ℝ] ℝ) (_ : μ ∈ dualCone E (E_plus : Set E)),
        ((μ x : EReal) - logMgf P (ξ 0) μ)) ∧
    (∀ C : Set E, IsCompactGenClosedUpper C →
      limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P (sampleMean ξ n ⁻¹' C))) atTop ≤
        -((⨅ x ∈ C, minimalRate (sampleMeanConcentration P ξ h_meas) x : ℝ≥0∞) : EReal)) ∧
    (∀ O : Set E, IsOpenUpper O →
      -((⨅ x ∈ O, minimalRate (sampleMeanConcentration P ξ h_meas) x : ℝ≥0∞) : EReal) ≤
        liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop) ∧
    ((∀ n : ℕ, IsConvexTight P (sampleMean ξ n)) →
      ∀ O : Set E, Convex ℝ O → IsOpenUpper O →
        Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop
          (𝓝 (-((⨅ x ∈ O, minimalRate (sampleMeanConcentration P ξ h_meas) x : ℝ≥0∞) : EReal)))) :=
  ⟨fun x ↦ minimalRate_sampleMean_eq_iSup_sub_logMgf E_plus hle h_indep h_meas h_ident h_tight x,
   fun _ hC ↦ sampleMeanConcentration_upper_compactGen hle h_meas hC,
   fun _ hO ↦ sampleMeanConcentration_lower_isOpenUpper E_plus hle h_indep h_meas h_ident hO,
   fun hXn_tight _ hO_conv hO ↦
     tendsto_log_prob_sampleMean_of_convex_isOpenUpper E_plus hle hE_plus_closed
       h_indep h_meas h_ident hXn_tight hO_conv hO⟩

/-- **Theorem 7.9 (`\label{thm:CramerRate}`, `main.tex:1217–1238`)** stated directly in terms of
the positive convex conjugate `logMgfPosConjugate` ($\Lambda_+^*$), matching `main.tex:1221`,
`1225`, `1229`, and `1235`. -/
theorem monotoneCramer_theorem_logMgfPosConjugate {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    (hE_plus_closed : IsClosed (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ i, Measurable (ξ i))
    (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (h_tight : IsConvexTight P (ξ 0)) :
    (∀ x : E, minimalRate (sampleMeanConcentration P ξ h_meas) x =
      logMgfPosConjugate P (ξ 0) (E_plus : Set E) x) ∧
    (∀ C : Set E, IsCompactGenClosedUpper C →
      limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P (sampleMean ξ n ⁻¹' C))) atTop ≤
        -((⨅ x ∈ C, logMgfPosConjugate P (ξ 0) (E_plus : Set E) x : ℝ≥0∞) : EReal)) ∧
    (∀ O : Set E, IsOpenUpper O →
      -((⨅ x ∈ O, logMgfPosConjugate P (ξ 0) (E_plus : Set E) x : ℝ≥0∞) : EReal) ≤
        liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop) ∧
    ((∀ n : ℕ, IsConvexTight P (sampleMean ξ n)) →
      ∀ O : Set E, Convex ℝ O → IsOpenUpper O →
        Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop
          (𝓝 (-((⨅ x ∈ O,
            logMgfPosConjugate P (ξ 0) (E_plus : Set E) x : ℝ≥0∞) : EReal)))) := by
  have hI : minimalRate (sampleMeanConcentration P ξ h_meas) =
      logMgfPosConjugate P (ξ 0) (E_plus : Set E) :=
    funext fun x ↦
      minimalRate_sampleMean_eq_logMgfPosConjugate E_plus hle h_indep h_meas h_ident h_tight x
  obtain ⟨_, hupper, hlower, hlim⟩ :=
    monotoneCramer_theorem E_plus hle hE_plus_closed h_indep h_meas h_ident h_tight
  refine ⟨fun x ↦ congrFun hI x, fun C hC ↦ ?_, fun O hO ↦ ?_, fun hXn O hO_conv hO ↦ ?_⟩
  · simp_rw [← hI]; exact hupper C hC
  · simp_rw [← hI]; exact hlower O hO
  · simp_rw [← hI]; exact hlim hXn O hO_conv hO

end MonotoneCramer

end Papers.arxiv_2103_15102
