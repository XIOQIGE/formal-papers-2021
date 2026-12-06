module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safari Mukeru, "Some applications of the
   Menshov-Rademacher theorem", arXiv:2103.09594, https://arxiv.org/abs/2103.09594, DOI:
   https://doi.org/10.5802/crmath.225. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2103_09594.Defs
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt

/-!
# Carleson Endpoint (`p = 0`) for Periodic Sobolev Fourier Series

Proves the `p = 0` endpoint of the Section 5 (`main.tex:302-303`) Beurling–Salem–Zygmund
almost-everywhere convergence theorem: if `μ` is a Borel probability measure on
`AddCircle (1 : ℝ)` with `‖μ̂(n)‖^2 ≤ K |n|^{-β}` for some `β > 1` (`1 - 2*0 < β`), then `μ`
is absolutely continuous with respect to `AddCircle.haarAddCircle` (`μ ≪ haarAddCircle`), so
Carleson's `L²` theorem (`AddCircle.carleson_ae_tendsto_circlePartialSum_of_memLp_two`) yields
`μ`-almost-everywhere convergence of every `H⁰(𝕋) = L²(𝕋)` Fourier series.
-/

public section

namespace Papers.arxiv_2103_09594

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

private theorem summable_int_inv_abs_rpow' {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (-s)) := by
  have hpos : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hs
  have hnat : Summable (fun n : ℕ ↦ if (n : ℤ) = 0 then (0 : ℝ) else |((n : ℤ) : ℝ)| ^ (-s)) :=
    hpos.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp only [CharP.cast_eq_zero, ↓reduceIte]; positivity
      · simp only [Int.natCast_eq_zero, hn, ↓reduceIte, Int.cast_natCast]
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), Real.rpow_neg (Nat.cast_nonneg _)]
  refine (Summable.of_nat_of_neg hnat ?_).congr fun n ↦ rfl
  simpa only [Int.cast_neg, abs_neg, neg_eq_zero] using hnat

private theorem abs_cont_haar_of_sq_fourier_summable
    {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (hμ : Summable (fun n : ℤ ↦ ‖circleMeasureFourier μ n‖ ^ 2)) :
    μ ≪ AddCircle.haarAddCircle := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let haar : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  let b : ℤ → ℂ := fun n ↦ circleMeasureFourier μ (-n)
  have hb_sum : Summable (fun n : ℤ ↦ ‖b n‖ ^ (2 : ℝ≥0∞).toReal) := by
    simpa [b, norm_circleMeasureFourier_neg] using hμ
  have hb_mem : Memℓp b 2 :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr hb_sum
  let gLp : Lp ℂ 2 haar := (fourierBasis (T := (1 : ℝ))).repr.symm ⟨b, hb_mem⟩
  let g : AddCircle (1 : ℝ) → ℂ := ⇑gLp
  have hg_int : Integrable g haar := (Lp.memLp gLp).integrable one_le_two
  have hg_coeff : ∀ k : ℤ, fourierCoeff g k = b k := fun k ↦ by
    have h1 := fourierBasis_repr (T := (1 : ℝ)) gLp k
    have h2 : (fourierBasis (T := (1 : ℝ))).repr gLp = ⟨b, hb_mem⟩ :=
      (fourierBasis (T := (1 : ℝ))).repr.apply_symm_apply ⟨b, hb_mem⟩
    have h3 := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x k) h2
    exact h1.symm.trans h3
  have hfourier_eq : ∀ k : ℤ,
      ∫ t, (fourier (T := (1 : ℝ)) k t : ℂ) ∂μ =
        ∫ t, (fourier (T := (1 : ℝ)) k t : ℂ) * g t ∂haar := fun k ↦ by
    have hbc := hg_coeff (-k)
    rw [fourierCoeff, neg_neg] at hbc
    simpa only [b, neg_neg, circleMeasureFourier_def, smul_eq_mul] using hbc.symm
  have hcont_eq : ∀ φ : C(AddCircle (1 : ℝ), ℂ),
      ∫ t, φ t ∂μ = ∫ t, φ t * g t ∂haar := by
    intro φ
    have hces_eq : ∀ N : ℕ,
        ∫ t, AddCircle.circleCesaroMean N (φ : AddCircle (1 : ℝ) → ℂ) t ∂μ =
          ∫ t, AddCircle.circleCesaroMean N (φ : AddCircle (1 : ℝ) → ℂ) t * g t ∂haar := by
      intro N
      let coeff : ℤ → ℂ := fun k ↦
        ((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourierCoeff (φ : AddCircle (1 : ℝ) → ℂ) k
      have hsum_fn : ∀ t : AddCircle (1 : ℝ),
          AddCircle.circleCesaroMean N (φ : AddCircle (1 : ℝ) → ℂ) t =
            ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, coeff k * (fourier (T := (1 : ℝ)) k t : ℂ) := by
        intro t
        rw [AddCircle.circleCesaroMean_eq_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [coeff, smul_eq_mul]; ring
      simp_rw [hsum_fn]
      have hint1 : ∀ k ∈ Finset.Ioo (-(N : ℤ)) N,
          Integrable (fun t : AddCircle (1 : ℝ) ↦
            coeff k * (fourier (T := (1 : ℝ)) k t : ℂ)) μ := fun k _ ↦
        (continuous_const.mul (fourier (T := (1 : ℝ)) k).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hint2 : ∀ k ∈ Finset.Ioo (-(N : ℤ)) N,
          Integrable (fun t : AddCircle (1 : ℝ) ↦
            coeff k * ((fourier (T := (1 : ℝ)) k t : ℂ) * g t)) haar := fun k _ ↦
        Integrable.const_mul
          (hg_int.bdd_mul (c := 1) (fourier (T := (1 : ℝ)) k).continuous.aestronglyMeasurable
            (Eventually.of_forall fun t ↦ by simp [fourier_apply])) _
      rw [integral_finsetSum _ hint1]
      have hmul_sum : ∀ t, (∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
            coeff k * (fourier (T := (1 : ℝ)) k t : ℂ)) * g t =
          ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
            coeff k * ((fourier (T := (1 : ℝ)) k t : ℂ) * g t) := fun t ↦ by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      simp_rw [hmul_sum]
      rw [integral_finsetSum _ hint2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, integral_const_mul, hfourier_eq k]
    have hpt : ∀ t : AddCircle (1 : ℝ),
        Tendsto (fun N ↦ AddCircle.circleCesaroMean N (φ : AddCircle (1 : ℝ) → ℂ) t)
          atTop (𝓝 (φ t)) := fun t ↦
      (AddCircle.tendstoUniformly_circleCesaroMean φ).tendsto_at t
    have hlim1 : Tendsto
        (fun N ↦ ∫ t, AddCircle.circleCesaroMean N (φ : AddCircle (1 : ℝ) → ℂ) t ∂μ)
        atTop (𝓝 (∫ t, φ t ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
        (fun N ↦ (AddCircle.continuous_circleCesaroMean N _).aestronglyMeasurable)
        (integrable_const _)
        (fun N ↦ Eventually.of_forall fun t ↦ by
          have hle :=
            ((AddCircle.circleCesaroMeanContinuousMap N φ).norm_coe_le_norm t).trans
              (AddCircle.norm_circleCesaroMeanContinuousMap_le N φ)
          simpa only [AddCircle.coe_circleCesaroMeanContinuousMap] using hle)
        (Eventually.of_forall hpt)
    have hlim2 : Tendsto
        (fun N ↦ ∫ t, AddCircle.circleCesaroMean N (φ : AddCircle (1 : ℝ) → ℂ) t * g t ∂haar)
        atTop (𝓝 (∫ t, φ t * g t ∂haar)) :=
      tendsto_integral_of_dominated_convergence (fun t ↦ ‖φ‖ * ‖g t‖)
        (fun N ↦ ((AddCircle.continuous_circleCesaroMean N _).aestronglyMeasurable).mul
          hg_int.aestronglyMeasurable)
        (hg_int.norm.const_mul _)
        (fun N ↦ Eventually.of_forall fun t ↦ by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hle :=
            ((AddCircle.circleCesaroMeanContinuousMap N φ).norm_coe_le_norm t).trans
              (AddCircle.norm_circleCesaroMeanContinuousMap_le N φ)
          simpa only [AddCircle.coe_circleCesaroMeanContinuousMap] using hle)
        (Eventually.of_forall fun t ↦ (hpt t).mul tendsto_const_nhds)
    exact tendsto_nhds_unique (hlim1.congr fun N ↦ hces_eq N) hlim2
  let ν : Measure (AddCircle (1 : ℝ)) := haar.withDensity (fun t ↦ ‖g t‖ₑ)
  have hg_meas : Measurable (fun t ↦ ‖g t‖ₑ) :=
    (Lp.stronglyMeasurable gLp).measurable.eNorm
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hg_int.hasFiniteIntegral⟩
  have hle_cont : ∀ ψ : C(AddCircle (1 : ℝ), ℝ), (∀ t, 0 ≤ ψ t) →
      ∫⁻ t, ENNReal.ofReal (ψ t) ∂μ ≤ ∫⁻ t, ENNReal.ofReal (ψ t) ∂ν := by
    intro ψ hψ
    let φ : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨fun t ↦ (ψ t : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
    have hμ_int : Integrable (fun t ↦ ψ t) μ :=
      ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hν_int : Integrable (fun t ↦ ψ t * ‖g t‖) haar :=
      hg_int.norm.bdd_mul (c := ‖ψ‖) ψ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ ψ.norm_coe_le_norm t)
    have hnorm_le : ∫ t, ψ t ∂μ ≤ ∫ t, ψ t * ‖g t‖ ∂haar := by
      have heq : ((∫ t, ψ t ∂μ : ℝ) : ℂ) = ∫ t, φ t * g t ∂haar := by
        rw [← hcont_eq φ]; dsimp only [φ]
        exact (integral_ofReal (f := fun t ↦ ψ t) (μ := μ)).symm
      calc ∫ t, ψ t ∂μ
          = ‖((∫ t, ψ t ∂μ : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hψ)]
        _ = ‖∫ t, φ t * g t ∂haar‖ := congrArg norm heq
        _ ≤ ∫ t, ‖φ t * g t‖ ∂haar := norm_integral_le_integral_norm _
        _ = ∫ t, ψ t * ‖g t‖ ∂haar := by
              refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
              simp [φ, Real.norm_of_nonneg (hψ t)]
    have h1 := ofReal_integral_eq_lintegral_ofReal hμ_int (Eventually.of_forall hψ)
    have h2 := ofReal_integral_eq_lintegral_ofReal hν_int
      (Eventually.of_forall fun t ↦ mul_nonneg (hψ t) (norm_nonneg _))
    have h3 : ∫⁻ t, ENNReal.ofReal (ψ t * ‖g t‖) ∂haar = ∫⁻ t, ENNReal.ofReal (ψ t) ∂ν := by
      rw [lintegral_withDensity_eq_lintegral_mul haar hg_meas
        (g := fun t ↦ ENNReal.ofReal (ψ t))
        (ENNReal.measurable_ofReal.comp ψ.continuous.measurable)]
      refine lintegral_congr fun t ↦ ?_
      rw [ENNReal.ofReal_mul (hψ t), ofReal_norm, Pi.mul_apply, mul_comm]
    rw [← h1, ← h3, ← h2]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  have hle_open : ∀ U : Set (AddCircle (1 : ℝ)), IsOpen U → μ U ≤ ν U := by
    intro U hU
    by_cases hU_univ : U = Set.univ
    · subst hU_univ
      simpa using hle_cont ⟨fun _ ↦ 1, continuous_const⟩ (fun _ ↦ zero_le_one)
    · have hUc_ne : Uᶜ.Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h ↦ hU_univ (Set.compl_empty_iff.mp h)
      let ψ : ℕ → C(AddCircle (1 : ℝ), ℝ) := fun n ↦
        ⟨fun t ↦ min 1 ((n : ℝ) * Metric.infDist t Uᶜ),
          continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))⟩
      have hψ_nn : ∀ n t, 0 ≤ ψ n t := fun n t ↦
        le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg)
      have hψ_mono : Monotone (fun n t ↦ ENNReal.ofReal (ψ n t)) := fun m n hmn t ↦
        ENNReal.ofReal_le_ofReal (min_le_min le_rfl (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hmn) Metric.infDist_nonneg))
      have hsup_eq : (fun t ↦ ⨆ n : ℕ, ENNReal.ofReal (ψ n t)) = U.indicator 1 := by
        ext t
        by_cases ht : t ∈ U
        · have hpos : 0 < Metric.infDist t Uᶜ :=
            (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (Set.notMem_compl_iff.mpr ht)
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist t Uᶜ)
          have h1 : 1 ≤ (N : ℝ) * Metric.infDist t Uᶜ := by
            have := (div_lt_iff₀ hpos).mp hN; linarith
          have hN_eq : ENNReal.ofReal (ψ N t) = 1 := by
            simp [ψ, min_eq_left h1]
          rw [Set.indicator_of_mem ht, Pi.one_apply]
          refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr (min_le_left _ _)) ?_
          exact hN_eq ▸ le_iSup (fun n ↦ ENNReal.ofReal (ψ n t)) N
        · have hmem : t ∈ Uᶜ := ht
          have h0 : Metric.infDist t Uᶜ = 0 := Metric.infDist_zero_of_mem hmem
          simp [ψ, h0, Set.indicator_of_notMem ht]
      have hmeas_ψ : ∀ n, Measurable (fun t ↦ ENNReal.ofReal (ψ n t)) := fun n ↦
        ENNReal.measurable_ofReal.comp (ψ n).continuous.measurable
      calc μ U = ∫⁻ t, U.indicator 1 t ∂μ := (lintegral_indicator_one hU.measurableSet).symm
        _ = ∫⁻ t, ⨆ n : ℕ, ENNReal.ofReal (ψ n t) ∂μ := by rw [hsup_eq]
        _ = ⨆ n : ℕ, ∫⁻ t, ENNReal.ofReal (ψ n t) ∂μ := lintegral_iSup hmeas_ψ hψ_mono
        _ ≤ ⨆ n : ℕ, ∫⁻ t, ENNReal.ofReal (ψ n t) ∂ν :=
              iSup_mono fun n ↦ hle_cont (ψ n) (hψ_nn n)
        _ = ∫⁻ t, ⨆ n : ℕ, ENNReal.ofReal (ψ n t) ∂ν := (lintegral_iSup hmeas_ψ hψ_mono).symm
        _ = ν U := by rw [hsup_eq, lintegral_indicator_one hU.measurableSet]
  refine Measure.AbsolutelyContinuous.mk fun s _hs hhaar ↦ ?_
  have ht_sub : s ⊆ toMeasurable haar s := subset_toMeasurable haar s
  have ht_meas : MeasurableSet (toMeasurable haar s) := measurableSet_toMeasurable haar s
  have ht_haar : haar (toMeasurable haar s) = 0 := by rwa [measure_toMeasurable]
  have ht_ν : ν (toMeasurable haar s) = 0 := by
    rw [withDensity_apply _ ht_meas]
    exact setLIntegral_measure_zero _ _ ht_haar
  have ht_μ : μ (toMeasurable haar s) = 0 := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
    have hr_pos : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr hr
    obtain ⟨U, hU_sub, hU_open, hU_lt⟩ :=
      Measure.OuterRegular.outerRegular (μ := ν) ht_meas (r : ℝ≥0∞) (by rwa [ht_ν])
    calc μ (toMeasurable haar s) ≤ μ U := measure_mono hU_sub
      _ ≤ ν U := hle_open U hU_open
      _ ≤ (r : ℝ≥0∞) := hU_lt.le
      _ = 0 + (r : ℝ≥0∞) := (zero_add _).symm
  exact measure_mono_null ht_sub ht_μ

/-- `p = 0` Carleson endpoint of the Section 5 (`main.tex:302-303`) Beurling–Salem–Zygmund theorem:
if `μ` is a Borel probability measure on `AddCircle (1 : ℝ)` with `‖μ̂(n)‖^2 ≤ K |n|^{-β}` for
some `β > 1`, and `∑ |c_n|^2 < ∞`, then `trigPartialSum c N t` converges `μ`-almost everywhere. -/
theorem sobolev_ae_convergent_zero {K β : ℝ} (_hK : 0 < K) (hβ : 1 < β)
    {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (hμ : ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ^ 2 ≤ K * |(n : ℝ)| ^ (-β))
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ ↦ ‖c n‖ ^ 2)) :
    ∀ᵐ t ∂μ, ∃ s : ℂ, Tendsto (fun N ↦ trigPartialSum c N t) atTop (𝓝 s) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hμ_sum : Summable (fun n : ℤ ↦ ‖circleMeasureFourier μ n‖ ^ 2) := by
    have h0 : Summable (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp_all
    refine (((summable_int_inv_abs_rpow' hβ).mul_left K).add h0).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      exact hμ n hn
  have hAC : μ ≪ AddCircle.haarAddCircle := abs_cont_haar_of_sq_fourier_summable hμ_sum
  have hc_sum : Summable (fun n : ℤ ↦ ‖c n‖ ^ (2 : ℝ≥0∞).toReal) := by simpa using hc
  have hc_mem : Memℓp c 2 :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr hc_sum
  let fLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    (fourierBasis (T := (1 : ℝ))).repr.symm ⟨c, hc_mem⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff (fLp : AddCircle (1 : ℝ) → ℂ) k = c k := fun k ↦ by
    have h1 := fourierBasis_repr (T := (1 : ℝ)) fLp k
    have h2 := congrArg (fun x : lp (fun _ : ℤ ↦ ℂ) 2 ↦ x k)
      ((fourierBasis (T := (1 : ℝ))).repr.apply_symm_apply ⟨c, hc_mem⟩)
    exact h1.symm.trans h2
  have hcar := AddCircle.carleson_ae_tendsto_circlePartialSum_of_memLp_two
    (T := (1 : ℝ)) (Lp.memLp fLp)
  have hcar_eq : ∀ᵐ t ∂AddCircle.haarAddCircle,
      ∃ s : ℂ, Tendsto (fun N ↦ trigPartialSum c N t) atTop (𝓝 s) := by
    filter_upwards [hcar] with t ht
    refine ⟨(fLp : AddCircle (1 : ℝ) → ℂ) t, ht.congr fun N ↦ ?_⟩
    rw [AddCircle.circlePartialSum_apply, trigPartialSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff k, smul_eq_mul, mul_comm]
  rw [ae_iff]
  exact hAC (ae_iff.mp hcar_eq)

end Papers.arxiv_2103_09594
