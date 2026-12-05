module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Bo Lin, Kaidong Wang, Yao Wang,
   Ding-Xuan Zhou, "Universal Consistency of Deep Convolutional Neural Networks",
   arXiv:2106.12498, https://arxiv.org/abs/2106.12498, DOI:
   https://doi.org/10.1109/tit.2022.3151753. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12498.Defs
public import Papers.arxiv_2106_12498.Covering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Truncated Empirical Risk Concentration and Almost-Sure Generalization Error Bounds

Formalization of Appendix A.2 (`\subsubsection{Error analysis for bounded samples}`) of
Shao-Bo Lin, Kaidong Wang, Yao Wang, and Ding-Xuan Zhou, *Universal Consistency of Deep
Convolutional Neural Networks*, `arXiv:2106.12498`
(`Universal-con-dcnn210520.tex`, lines 890–959):

1. Györfi–Kohler–Krzyżak–Walk relative concentration inequality for uniformly bounded function
   classes on `EuclideanSpace ℝ (Fin d)` (`concentration_inequality_one`,
   `concentration_inequality_one_tail`).
2. Finite-sample two-sided concentration bound for the gap between truncated population risk
   `truncSqRisk M ρ` and truncated empirical risk `truncEmpRisk M z` over clipped expansive
   deep convolutional networks (`edcnn_truncRisk_abs_sub_gt_prob_le`), combining Györfi's relative
   concentration on the target-clipped law with Pollard's $L^1$-covering concentration and the
   covering-number estimate from `Covering.lean`.
3. Borel–Cantelli almost-sure convergence `truncSqRisk (M m) ρ (π_{M_m} f_m) - truncEmpRisk
   (M m) z (π_{M_m} f_m) → 0` under `edcnnUniversalCondition d θ L M` and
   `M_m ^ 2 * m ^ (-θ) → 0` (`edcnn_truncRisk_sub_truncEmpRisk_tendsto_zero_ae`,
   `approxERM_truncRisk_sub_truncEmpRisk_tendsto_zero_ae`).

## Main declarations

* `Papers.arxiv_2106_12498.concentration_inequality_one`,
  `Papers.arxiv_2106_12498.concentration_inequality_one_tail`.
* `Papers.arxiv_2106_12498.edcnn_truncRisk_abs_sub_gt_prob_le`.
* `Papers.arxiv_2106_12498.edcnn_truncRisk_sub_truncEmpRisk_tendsto_zero_ae`,
  `Papers.arxiv_2106_12498.approxERM_truncRisk_sub_truncEmpRisk_tendsto_zero_ae`.
* `Papers.arxiv_2106_12498.witness_edcnn_truncRisk_concentration_fin2`.

## Source correspondence

* `Universal-con-dcnn210520.tex` (`\subsubsection{Error analysis
  for bounded samples}`, lines 890–959):
  - `` — `concentration_inequality_one`,
    `concentration_inequality_one_tail`.
  - `` — `edcnn_truncRisk_abs_sub_gt_prob_le`,
    `edcnn_truncRisk_sub_truncEmpRisk_tendsto_zero_ae`,
    `approxERM_truncRisk_sub_truncEmpRisk_tendsto_zero_ae`.

## Formalization Notes

None (see `README.md` for standard regularity conventions). In the proof of
`` (line 938), applying `` to
the target-clipped distribution $\rho_M$ bounds the excess-risk difference
$(\mathcal{E}_{\pi_M}(g) - \mathcal{E}_{\pi_M}(f_{\rho_M})) -
 (\mathcal{E}_{\pi_M, D}(g) - \mathcal{E}_{\pi_M, D}(f_{\rho_M}))$, while the regression
centering term $\mathcal{E}_{\pi_M}(f_{\rho_M}) - \mathcal{E}_{\pi_M, D}(f_{\rho_M})$ and the
reverse tail $\mathcal{E}_{\pi_M, D}(g) - \mathcal{E}_{\pi_M}(g)$ are bounded here via Pollard's
$L^1$-covering concentration
(`measureReal_empiricalSupDiscrepancy_gt_le_of_internalLpCoveringNumber`).
-/

@[expose] public section
noncomputable section

open ConvolutionalNetwork Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_12498

/-! ### 1. Relative Uniform Concentration Inequality -/

section ConcentrationInequality

/-- High-confidence relative uniform concentration inequality for uniformly bounded, measurable,
pointwise-separable function classes on `EuclideanSpace ℝ (Fin d)` under a probability law `ρ`
with `|Y| ≤ B` almost surely (`B ≥ 1`). -/
theorem concentration_inequality_one {d m K : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ]
    {B : ℝ} (hB : 1 ≤ B) (hyB : ∀ᵐ p ∂ρ, |p.2| ≤ B)
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hdense : ProbabilityTheory.HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hfB : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm : 1 ≤ m)
    (hcov : ∀ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 (β * ε / (20 * B)) ℱ x ≤ (K : ℕ∞)) :
    1 - 14 * (K : ℝ) *
        Real.exp (-ε ^ 2 * (1 - ε) * α * (m : ℝ) / (214 * (1 + ε) * B ^ 4)) ≤
      (Measure.pi fun _ : Fin m ↦ ρ).real
        {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
          ∀ f ∈ ℱ,
            (ProbabilityTheory.sqRisk ρ f -
                ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ)) -
              (ProbabilityTheory.empiricalSqRisk z f -
                ProbabilityTheory.empiricalSqRisk z (ProbabilityTheory.regressionFun ρ)) ≤
              ε * (α + β +
                (ProbabilityTheory.sqRisk ρ f -
                  ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ)))} :=
  ProbabilityTheory.measureReal_forall_sqRisk_excess_le_ge_gyorfi
    ρ hB hyB hdense hmeas hfB hα hβ hε0 hε1 hm hcov

/-- Upper-tail relative uniform concentration inequality corresponding to
`concentration_inequality_one`. -/
theorem concentration_inequality_one_tail {d m K : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ]
    {B : ℝ} (hB : 1 ≤ B) (hyB : ∀ᵐ p ∂ρ, |p.2| ≤ B)
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hdense : ProbabilityTheory.HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f)
    (hfB : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B)
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hm : 1 ≤ m)
    (hcov : ∀ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 (β * ε / (20 * B)) ℱ x ≤ (K : ℕ∞)) :
    (Measure.pi fun _ : Fin m ↦ ρ).real
        {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
          ∃ f ∈ ℱ,
            ε * (α + β +
                (ProbabilityTheory.sqRisk ρ f -
                  ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ))) <
              (ProbabilityTheory.sqRisk ρ f -
                ProbabilityTheory.sqRisk ρ (ProbabilityTheory.regressionFun ρ)) -
              (ProbabilityTheory.empiricalSqRisk z f -
                ProbabilityTheory.empiricalSqRisk z (ProbabilityTheory.regressionFun ρ))} ≤
      14 * (K : ℝ) *
        Real.exp (-ε ^ 2 * (1 - ε) * α * (m : ℝ) / (214 * (1 + ε) * B ^ 4)) :=
  ProbabilityTheory.measureReal_sqRisk_excess_gt_le_gyorfi
    ρ hB hyB hdense hmeas hfB hα hβ hε0 hε1 hm hcov

end ConcentrationInequality

/-! ### 2. Finite-Sample Two-Sided Truncated Risk Concentration for `EDCNN`s -/

section FiniteSampleConcentration

private lemma hasCountablePointwiseDense_clipClass_edcnn (d L s : ℕ) (M : ℝ) :
    ProbabilityTheory.HasCountablePointwiseDense
      (ProbabilityTheory.clipClass M (EDCNN.hypothesisSpace d L s)) := by
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ :=
    (ProbabilityTheory.hasCountablePointwiseDense_def (EDCNN.hypothesisSpace d L s)).mp
      (EDCNN.hasCountablePointwiseDense_hypothesisSpace d L s)
  refine ⟨(fun f x ↦ Real.clipReal M (f x)) '' ℱ₀,
    by rintro _ ⟨f, hf, rfl⟩; exact ProbabilityTheory.mem_clipClass_iff.mpr ⟨f, hℱ₀_sub hf, rfl⟩,
    hℱ₀_cnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := hℱ₀_lim f hf
  refine ⟨fun k x ↦ Real.clipReal M (u k x),
    fun k ↦ Set.mem_image_of_mem _ (hu_mem k), fun x ↦ ?_⟩
  exact ((Real.continuous_clipReal M).continuousAt.tendsto).comp (hu_lim x)

private def truncLossClass {d : ℕ} (M : ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :=
  (fun g p ↦ (g p.1 - Real.clipReal M p.2) ^ 2) '' ℱ

private lemma hasCountablePointwiseDense_truncLossClass_edcnn (d L s : ℕ) (M : ℝ) :
    ProbabilityTheory.HasCountablePointwiseDense
      (truncLossClass M (ProbabilityTheory.clipClass M (EDCNN.hypothesisSpace d L s))) := by
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ :=
    (ProbabilityTheory.hasCountablePointwiseDense_def
      (ProbabilityTheory.clipClass M (EDCNN.hypothesisSpace d L s))).mp
      (hasCountablePointwiseDense_clipClass_edcnn d L s M)
  refine ⟨(fun g p ↦ (g p.1 - Real.clipReal M p.2) ^ 2) '' ℱ₀,
    Set.image_mono hℱ₀_sub, hℱ₀_cnt.image _, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := hℱ₀_lim g hg
  refine ⟨fun k p ↦ (u k p.1 - Real.clipReal M p.2) ^ 2,
    fun k ↦ Set.mem_image_of_mem _ (hu_mem k), fun p ↦ ?_⟩
  exact ((hu_lim p.1).sub tendsto_const_nhds).pow 2

private lemma empiricalLpCoveringNumber_truncLossClass_le {d m K : ℕ} {M δ : ℝ}
    (hM : 0 < M) (hm : 1 ≤ m)
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hmeas : ∀ g ∈ ℱ, Measurable g)
    (hbdd : ∀ g ∈ ℱ, ∀ x, |g x| ≤ M)
    (hcov : ∀ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 (δ / (4 * M)) ℱ x ≤ (K : ℕ∞))
    (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :
    ProbabilityTheory.empiricalLpCoveringNumber 1 δ (truncLossClass M ℱ) z ≤ (K : ℕ∞) := by
  classical
  have hm_pos : 0 < m := by omega
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let x : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ (z i).1
  have hne_top : ProbabilityTheory.empiricalLpCoveringNumber 1 (δ / (4 * M)) ℱ x ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top K) (hcov x)
  rw [ProbabilityTheory.empiricalLpCoveringNumber_eq_internalLpCoveringNumber hm_pos] at hne_top
  obtain ⟨C, hC_sub, hC_cov, hC_card⟩ :=
    ProbabilityTheory.exists_finset_lpCover_card_eq hne_top
  let C' : Finset (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :=
    C.image (fun g p ↦ (g p.1 - Real.clipReal M p.2) ^ 2)
  have hC'_sub : (C' : Set (EuclideanSpace ℝ (Fin d) × ℝ → ℝ)) ⊆ truncLossClass M ℱ := by
    rintro φ hφ
    obtain ⟨g, hgC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hφ)
    exact ⟨g, hC_sub hgC, rfl⟩
  have hC'_cov : ∀ φ ∈ truncLossClass M ℱ, ∃ ψ ∈ C',
      ProbabilityTheory.lpDist 1
        (if hm0 : 0 < m then
          let _ : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
          (TauCeti.Probability.empiricalMeasureOfFintype z :
            Measure (EuclideanSpace ℝ (Fin d) × ℝ))
        else 0) φ ψ < δ := by
    rintro _ ⟨g, hgℱ, rfl⟩
    obtain ⟨c, hcC, hdist⟩ := hC_cov g hgℱ
    refine ⟨fun p ↦ (c p.1 - Real.clipReal M p.2) ^ 2,
      Finset.mem_image.mpr ⟨c, hcC, rfl⟩, ?_⟩
    simp only [hm_pos, ↓reduceDIte]
    have hmc : Measurable c := hmeas c (hC_sub hcC)
    have hmg : Measurable g := hmeas g hgℱ
    have hdist_z := ProbabilityTheory.lpDist_empiricalMeasureOfFintype
      (α := EuclideanSpace ℝ (Fin d) × ℝ) 1 z
      (((hmg.comp measurable_fst).sub
        ((Real.measurable_clipReal M).comp measurable_snd)).pow_const 2)
      (((hmc.comp measurable_fst).sub
        ((Real.measurable_clipReal M).comp measurable_snd)).pow_const 2)
    dsimp only [Function.comp_apply, Pi.sub_apply] at hdist_z
    rw [hdist_z]
    rw [ProbabilityTheory.lpDist_empiricalMeasureOfFintype 1 x hmg hmc] at hdist
    simp only [Real.rpow_one, one_div, inv_one, Fintype.card_fin] at hdist ⊢
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsum_le :
        ∑ i : Fin m,
            |(g (z i).1 - Real.clipReal M (z i).2) ^ 2 -
              (c (z i).1 - Real.clipReal M (z i).2) ^ 2| ≤
          (4 * M) * ∑ i : Fin m, |g (x i) - c (x i)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hfac :
          (g (z i).1 - Real.clipReal M (z i).2) ^ 2 -
            (c (z i).1 - Real.clipReal M (z i).2) ^ 2 =
          (g (x i) - c (x i)) *
            ((g (x i) - Real.clipReal M (z i).2) + (c (x i) - Real.clipReal M (z i).2)) := by
        dsimp [x]
        ring
      rw [hfac, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h1 : |g (x i) - Real.clipReal M (z i).2| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hbdd g hgℱ (x i), Real.abs_clipReal_le hM.le (z i).2])
      have h2 : |c (x i) - Real.clipReal M (z i).2| ≤ 2 * M :=
        (abs_sub _ _).trans
          (by linarith [hbdd c (hC_sub hcC) (x i), Real.abs_clipReal_le hM.le (z i).2])
      exact (abs_add_le _ _).trans (by linarith)
    calc (m : ℝ)⁻¹ * ∑ i : Fin m,
          |(g (z i).1 - Real.clipReal M (z i).2) ^ 2 -
            (c (z i).1 - Real.clipReal M (z i).2) ^ 2|
        ≤ (4 * M) * ((m : ℝ)⁻¹ * ∑ i : Fin m, |g (x i) - c (x i)|) := by
          have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_r.le)
          linarith [show (m : ℝ)⁻¹ * ((4 * M) * ∑ i : Fin m, |g (x i) - c (x i)|) =
            (4 * M) * ((m : ℝ)⁻¹ * ∑ i : Fin m, |g (x i) - c (x i)|) by ring]
      _ < (4 * M) * (δ / (4 * M)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  rw [ProbabilityTheory.empiricalLpCoveringNumber_def]
  refine (ProbabilityTheory.internalLpCoveringNumber_le_card hC'_sub hC'_cov).trans ?_
  have hcard1 : (C'.card : ℕ∞) ≤ (C.card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
  rw [hC_card, ← ProbabilityTheory.empiricalLpCoveringNumber_eq_internalLpCoveringNumber hm_pos]
    at hcard1
  exact hcard1.trans (hcov x)

/-- Finite-sample two-sided concentration bound for the discrepancy between truncated population
risk and truncated empirical risk over `clipClass M (EDCNN.hypothesisSpace d L s)`. -/
theorem edcnn_truncRisk_abs_sub_gt_prob_le {d L s m : ℕ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ]
    {M ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (f_est : (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_mem : ∀ z, f_est z ∈ EDCNN.hypothesisSpace d L s) :
    (Measure.pi fun _ : Fin m ↦ ρ).real
        {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
          10 * M ^ 2 * ε <
            |truncSqRisk M ρ (fun x ↦ Real.clipReal M (f_est z x)) -
              truncEmpRisk M z (fun x ↦ Real.clipReal M (f_est z x))|} ≤
      30 * Real.exp
        (4000 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) *
          Real.log (20 * M ^ 2 / ε) -
          ε ^ 2 * (1 - ε) * (m : ℝ) / (214 * (1 + ε) * M ^ 4)) := by
  have hM_pos : 0 < M := by linarith
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let ρm : Measure (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.pi fun _ : Fin m ↦ ρ
  let clipY : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun p ↦ (p.1, Real.clipReal M p.2)
  have hclipY_meas : Measurable clipY :=
    measurable_fst.prodMk ((Real.measurable_clipReal M).comp measurable_snd)
  let ρM : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := ρ.map clipY
  have hρM_prob : IsProbabilityMeasure ρM := ⟨by
    rw [Measure.map_apply hclipY_meas MeasurableSet.univ, Set.preimage_univ]
    exact IsProbabilityMeasure.measure_univ⟩
  let ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
    ProbabilityTheory.clipClass M (EDCNN.hypothesisSpace d L s)
  have hℱ_dense : ProbabilityTheory.HasCountablePointwiseDense ℱ :=
    hasCountablePointwiseDense_clipClass_edcnn d L s M
  have hℱ_meas : ∀ g ∈ ℱ, Measurable g := fun g hg ↦ by
    obtain ⟨f, hf, rfl⟩ := ProbabilityTheory.mem_clipClass_iff.mp hg
    obtain ⟨θ, rfl⟩ := EDCNN.mem_hypothesisSpace_iff.mp hf
    exact (Real.measurable_clipReal M).comp (EDCNN.measurable_eval θ)
  have hℱ_bdd : ∀ g ∈ ℱ, ∀ x, |g x| ≤ M := fun g hg x ↦
    ProbabilityTheory.abs_le_of_mem_clipClass hM_pos.le hg x
  let E_exp : ℝ := 4000 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) *
    Real.log ((L : ℝ) * (s + d)) * Real.log (20 * M ^ 2 / ε)
  let K : ℕ := Nat.floor (Real.exp E_exp)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have hE_nn : 0 ≤ E_exp := by
      have hLsd : (1 : ℝ) ≤ (L : ℝ) * (s + d) := by
        have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
        have hsd1 : (1 : ℝ) ≤ (s : ℝ) + d := by exact_mod_cast (by omega : 1 ≤ s + d)
        exact one_le_mul_of_one_le_of_one_le hL1 hsd1
      have h20 : (1 : ℝ) ≤ 20 * M ^ 2 / ε := by
        rw [one_le_div hε0]
        nlinarith [sq_nonneg (M - 1)]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (Real.log_nonneg hLsd)) (Real.log_nonneg h20)
    have hfl : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_exp hE_nn)
    exact_mod_cast hfl
  have hK_le_exp : (K : ℝ) ≤ Real.exp E_exp := Nat.floor_le (Real.exp_pos E_exp).le
  have hcov_gyorfi : ∀ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 (1 * ε / (20 * M)) ℱ x ≤ (K : ℕ∞) := by
    intro x
    have hε_pos : 0 < 1 * ε / (20 * M) := by positivity
    have hε_le : 1 * ε / (20 * M) ≤ M / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [sq_nonneg (M - 1)]
    have hMdiv : M / (1 * ε / (20 * M)) = 20 * M ^ 2 / ε := by field_simp
    simpa only [E_exp, K, hMdiv] using
      edcnn_clip_empiricalLpCoveringNumber_le_exp (m := m) hd hL hs hM_pos hε_pos hε_le x
  have hyB_ρM : ∀ᵐ p ∂ρM, |p.2| ≤ M := by
    rw [ae_iff]
    have hset : {a : EuclideanSpace ℝ (Fin d) × ℝ | ¬ |a.2| ≤ M} = {a | M < |a.2|} := by
      ext a
      simp
    have hmset : MeasurableSet {a : EuclideanSpace ℝ (Fin d) × ℝ | M < |a.2|} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [hset, Measure.map_apply hclipY_meas hmset]
    have hemp : clipY ⁻¹' {a : EuclideanSpace ℝ (Fin d) × ℝ | M < |a.2|} = ∅ := by
      ext p
      simp [clipY, not_lt.mpr (Real.abs_clipReal_le hM_pos.le p.2)]
    rw [hemp, measure_empty]
  let D_rate : ℝ := -ε ^ 2 * (1 - ε) * (m : ℝ) / (214 * (1 + ε) * M ^ 4)
  have hgyorfi_raw := concentration_inequality_one_tail ρM hM hyB_ρM hℱ_dense hℱ_meas hℱ_bdd
    one_pos one_pos hε0 hε1 hm hcov_gyorfi
  have hgyorfi :
      (Measure.pi fun _ : Fin m ↦ ρM).real
          {z' : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
            ∃ g ∈ ℱ,
              ε * (1 + 1 +
                  (ProbabilityTheory.sqRisk ρM g -
                    ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM))) <
                (ProbabilityTheory.sqRisk ρM g -
                  ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM)) -
                (ProbabilityTheory.empiricalSqRisk z' g -
                  ProbabilityTheory.empiricalSqRisk z' (ProbabilityTheory.regressionFun ρM))} ≤
        14 * Real.exp (E_exp + D_rate) := by
    have hrate_eq : -ε ^ 2 * (1 - ε) * 1 * (m : ℝ) / (214 * (1 + ε) * M ^ 4) = D_rate := by
      dsimp [D_rate]; ring
    rw [hrate_eq] at hgyorfi_raw
    refine hgyorfi_raw.trans ?_
    rw [Real.exp_add]
    have hexp_nn : 0 ≤ Real.exp D_rate := Real.exp_nonneg D_rate
    nlinarith
  let f_reg : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Real.clipReal M (ProbabilityTheory.regressionFun ρM x)
  have hfreg_meas : Measurable f_reg :=
    (Real.measurable_clipReal M).comp (ProbabilityTheory.measurable_regressionFun ρM)
  have hfreg_bdd : ∀ x, |f_reg x| ≤ M := fun x ↦ Real.abs_clipReal_le hM_pos.le _
  have hfreg_ae : f_reg =ᵐ[ρM.fst] ProbabilityTheory.regressionFun ρM :=
    (ProbabilityTheory.ae_abs_regressionFun_le_of_ae_abs_le hyB_ρM hM_pos.le).mono
      fun x hx ↦ Real.clipReal_eq_self_of_abs_le hx
  have hsq_reg_eq : truncSqRisk M ρ f_reg =
      ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM) :=
    (truncSqRisk_eq_sqRisk_map M ρ hfreg_meas).trans
      (ProbabilityTheory.sqRisk_congr_fst_ae hfreg_ae)
  let φ_reg : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ (f_reg p.1 - Real.clipReal M p.2) ^ 2
  have hφreg_meas : Measurable φ_reg :=
    ((hfreg_meas.comp measurable_fst).sub
      ((Real.measurable_clipReal M).comp measurable_snd)).pow_const 2
  have hφreg_bdd : ∀ p, |φ_reg p| ≤ 4 * M ^ 2 := fun p ↦ by
    have h1 : |f_reg p.1 - Real.clipReal M p.2| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hfreg_bdd p.1, Real.abs_clipReal_le hM_pos.le p.2])
    calc |φ_reg p| = |f_reg p.1 - Real.clipReal M p.2| ^ 2 := by
          dsimp [φ_reg]; rw [abs_of_nonneg (sq_nonneg _), sq_abs]
      _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 4 * M ^ 2 := by ring
  have hrate_pollard :
      Real.exp (-(m : ℝ) * (4 * M ^ 2 * ε) ^ 2 / (128 * (4 * M ^ 2) ^ 2)) ≤
        Real.exp D_rate := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -(m : ℝ) * (4 * M ^ 2 * ε) ^ 2 / (128 * (4 * M ^ 2) ^ 2) =
        -ε ^ 2 * (m : ℝ) / 128 := by
      have hM_ne : M ≠ 0 := hM_pos.ne'
      field_simp
    have h2 : -ε ^ 2 * (m : ℝ) / 128 ≤ D_rate := by
      dsimp [D_rate]
      have hnum : ε ^ 2 * (1 - ε) * (m : ℝ) ≤ ε ^ 2 * 1 * (m : ℝ) := by
        gcongr
        linarith
      have hden : (128 : ℝ) ≤ 214 * (1 + ε) * M ^ 4 := by
        have hM4 : (1 : ℝ) ≤ M ^ 4 := one_le_pow₀ hM
        nlinarith
      have hdiv : ε ^ 2 * (1 - ε) * (m : ℝ) / (214 * (1 + ε) * M ^ 4) ≤
          ε ^ 2 * 1 * (m : ℝ) / 128 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      linarith [show -ε ^ 2 * (m : ℝ) / 128 = -(ε ^ 2 * 1 * (m : ℝ) / 128) by ring,
        show -ε ^ 2 * (1 - ε) * (m : ℝ) / (214 * (1 + ε) * M ^ 4) =
          -(ε ^ 2 * (1 - ε) * (m : ℝ) / (214 * (1 + ε) * M ^ 4)) by ring]
    linarith
  have hrate_pollard_ed :
      Real.exp (-(m : ℝ) * (4 * M ^ 2 * ε) ^ 2 / (128 * (4 * M ^ 2) ^ 2)) ≤
        Real.exp (E_exp + D_rate) := by
    refine hrate_pollard.trans (Real.exp_le_exp.mpr ?_)
    have hE_nn : 0 ≤ E_exp := by
      by_contra hlt
      push Not at hlt
      have : Real.exp E_exp < 1 := Real.exp_lt_one_iff.mpr hlt
      have hfl : (K : ℝ) ≤ Real.exp E_exp := Nat.floor_le (Real.exp_pos E_exp).le
      linarith
    linarith
  have hpollard_reg :
      ρm.real
          {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
            4 * M ^ 2 * ε < |truncEmpRisk M z f_reg - truncSqRisk M ρ f_reg|} ≤
        8 * Real.exp (E_exp + D_rate) := by
    have hcov_sing : ∀ z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ,
        ProbabilityTheory.empiricalLpCoveringNumber 1 ((4 * M ^ 2 * ε) / 8) {φ_reg} z ≤
          ((1 : ℕ) : ℕ∞) := fun z ↦ by
      rw [ProbabilityTheory.empiricalLpCoveringNumber_singleton one_ne_zero (by positivity)]
      norm_num
    have hp :=
      ProbabilityTheory.measureReal_empiricalSupDiscrepancy_gt_le_of_internalLpCoveringNumber
        ρ (ProbabilityTheory.hasCountablePointwiseDense_singleton φ_reg)
        (by rintro _ rfl; exact hφreg_meas)
        (by positivity : 0 < 4 * M ^ 2)
        (by rintro _ rfl p; exact hφreg_bdd p)
        (by positivity : 0 < 4 * M ^ 2 * ε) hm hcov_sing
    have heq_set :
        {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
          4 * M ^ 2 * ε < ProbabilityTheory.empiricalSupDiscrepancy ρ {φ_reg} z} =
        {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
          4 * M ^ 2 * ε < |truncEmpRisk M z f_reg - truncSqRisk M ρ f_reg|} := by
      ext z
      simp only [Set.mem_ofPred_eq, ProbabilityTheory.empiricalSupDiscrepancy_singleton,
        truncEmpRisk_def, truncSqRisk_def, φ_reg]
      rfl
    rw [heq_set] at hp
    simpa only [Nat.cast_one, mul_one] using hp.trans (mul_le_mul_of_nonneg_left hrate_pollard_ed
      (by norm_num))
  let 𝒢 : Set (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) := truncLossClass M ℱ
  have h𝒢_meas : ∀ φ ∈ 𝒢, Measurable φ := by
    rintro _ ⟨g, hg, rfl⟩
    exact (((hℱ_meas g hg).comp measurable_fst).sub
      ((Real.measurable_clipReal M).comp measurable_snd)).pow_const 2
  have h𝒢_bdd : ∀ φ ∈ 𝒢, ∀ p, |φ p| ≤ 4 * M ^ 2 := by
    rintro _ ⟨g, hg, rfl⟩ p
    have h1 : |g p.1 - Real.clipReal M p.2| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hℱ_bdd g hg p.1, Real.abs_clipReal_le hM_pos.le p.2])
    calc |(g p.1 - Real.clipReal M p.2) ^ 2| = |g p.1 - Real.clipReal M p.2| ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _), sq_abs]
      _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 4 * M ^ 2 := by ring
  have hcov_loss : ∀ z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ,
      ProbabilityTheory.empiricalLpCoveringNumber 1 ((10 * M ^ 2 * ε) / 8) 𝒢 z ≤ (K : ℕ∞) := by
    refine empiricalLpCoveringNumber_truncLossClass_le hM_pos hm hℱ_meas hℱ_bdd ?_
    intro x
    have hrad_le : 1 * ε / (20 * M) ≤ (10 * M ^ 2 * ε) / 8 / (4 * M) := by
      have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
      calc 1 * ε / (20 * M) ≤ (25 * M ^ 2 / 4) * (1 * ε / (20 * M)) :=
            le_mul_of_one_le_left (by positivity) (by nlinarith)
        _ = (10 * M ^ 2 * ε) / 8 / (4 * M) := by
            have hM_ne : M ≠ 0 := hM_pos.ne'
            field_simp
            ring
    exact (ProbabilityTheory.empiricalLpCoveringNumber_anti_eps 1 hrad_le ℱ x).trans
      (hcov_gyorfi x)
  have hpollard_loss :
      ρm.real
          {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
            10 * M ^ 2 * ε < ProbabilityTheory.empiricalSupDiscrepancy ρ 𝒢 z} ≤
        8 * Real.exp (E_exp + D_rate) := by
    have hp :=
      ProbabilityTheory.measureReal_empiricalSupDiscrepancy_gt_le_of_internalLpCoveringNumber
        ρ (hasCountablePointwiseDense_truncLossClass_edcnn d L s M) h𝒢_meas
        (by positivity : 0 < 4 * M ^ 2) h𝒢_bdd
        (by positivity : 0 < 10 * M ^ 2 * ε) hm hcov_loss
    have hrate_loss :
        Real.exp (-(m : ℝ) * (10 * M ^ 2 * ε) ^ 2 / (128 * (4 * M ^ 2) ^ 2)) ≤
          Real.exp (-(m : ℝ) * (4 * M ^ 2 * ε) ^ 2 / (128 * (4 * M ^ 2) ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsq : (4 * M ^ 2 * ε) ^ 2 ≤ (10 * M ^ 2 * ε) ^ 2 := by gcongr; norm_num
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    refine hp.trans ?_
    rw [Real.exp_add]
    have hmul : (K : ℝ) * Real.exp (-(m : ℝ) * (10 * M ^ 2 * ε) ^ 2 / (128 * (4 * M ^ 2) ^ 2)) ≤
        Real.exp E_exp * Real.exp D_rate :=
      mul_le_mul hK_le_exp (hrate_loss.trans hrate_pollard) (Real.exp_nonneg _)
        (Real.exp_nonneg _)
    linarith
  let E_gyorfi_pull : Set (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :=
    (fun z i ↦ clipY (z i)) ⁻¹'
      {z' : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
        ∃ g ∈ ℱ,
          ε * (1 + 1 +
              (ProbabilityTheory.sqRisk ρM g -
                ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM))) <
            (ProbabilityTheory.sqRisk ρM g -
              ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM)) -
            (ProbabilityTheory.empiricalSqRisk z' g -
              ProbabilityTheory.empiricalSqRisk z' (ProbabilityTheory.regressionFun ρM))}
  let E_reg : Set (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
      4 * M ^ 2 * ε < |truncEmpRisk M z f_reg - truncSqRisk M ρ f_reg|}
  let E_loss : Set (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
      10 * M ^ 2 * ε < ProbabilityTheory.empiricalSupDiscrepancy ρ 𝒢 z}
  let E_ae_reg : Set (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
      ¬ ∀ i : Fin m, f_reg (z i).1 = ProbabilityTheory.regressionFun ρM (z i).1}
  have hE_ae_reg_zero : ρm.real E_ae_reg = 0 := by
    rw [measureReal_eq_zero_iff]
    have hae : ∀ᵐ z ∂ρm, ∀ i : Fin m,
        f_reg (z i).1 = ProbabilityTheory.regressionFun ρM (z i).1 := by
      refine ae_all_iff.mpr fun i ↦ ?_
      have hmap_fst : ρm.map (fun z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦ (z i).1) = ρM.fst := by
        have h1 : (fun z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦ (z i).1) =
            Prod.fst ∘ clipY ∘ (fun z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ ↦ z i) := rfl
        rw [h1, ← Measure.map_map measurable_fst (hclipY_meas.comp (measurable_pi_apply i)),
          ← Measure.map_map hclipY_meas (measurable_pi_apply i),
          (measurePreserving_eval (fun _ : Fin m ↦ ρ) i).map_eq]
        rfl
      exact ae_of_ae_map (measurable_fst.comp (measurable_pi_apply i)).aemeasurable
        (hmap_fst.symm ▸ hfreg_ae)
    rw [ae_iff] at hae
    exact hae
  let S_gyorfi : Set (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z' : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
      ∃ g ∈ ℱ,
        ε * (1 + 1 +
            (ProbabilityTheory.sqRisk ρM g -
              ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM))) <
          (ProbabilityTheory.sqRisk ρM g -
            ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM)) -
          (ProbabilityTheory.empiricalSqRisk z' g -
            ProbabilityTheory.empiricalSqRisk z' (ProbabilityTheory.regressionFun ρM))}
  have hgyorfi_pull : ρm.real E_gyorfi_pull ≤ 14 * Real.exp (E_exp + D_rate) := by
    have hmap_pi : ρm.map (fun z i ↦ clipY (z i)) = Measure.pi fun _ : Fin m ↦ ρM :=
      Measure.pi_map_pi fun _ ↦ hclipY_meas.aemeasurable
    have hle_enn : ρm E_gyorfi_pull ≤ (Measure.pi fun _ : Fin m ↦ ρM) S_gyorfi := by
      rw [← hmap_pi]
      exact Measure.le_map_apply (μ := ρm) (Measurable.of_eval fun i : Fin m ↦
        hclipY_meas.comp (measurable_pi_apply i)).aemeasurable S_gyorfi
    have hle_real : ρm.real E_gyorfi_pull ≤ (Measure.pi fun _ : Fin m ↦ ρM).real S_gyorfi :=
      ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
    exact hle_real.trans hgyorfi
  have hsub_union :
      {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
        10 * M ^ 2 * ε <
          |truncSqRisk M ρ (fun x ↦ Real.clipReal M (f_est z x)) -
            truncEmpRisk M z (fun x ↦ Real.clipReal M (f_est z x))|} ⊆
      E_ae_reg ∪ (E_gyorfi_pull ∪ (E_reg ∪ E_loss)) := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
    by_cases hae : ∀ i : Fin m, f_reg (z i).1 = ProbabilityTheory.regressionFun ρM (z i).1
    · right
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.clipReal M (f_est z x)
      have hg_mem : g ∈ ℱ :=
        ProbabilityTheory.mem_clipClass_iff.mpr ⟨f_est z, hf_mem z, rfl⟩
      have hg_meas : Measurable g := hℱ_meas g hg_mem
      have hg_bdd : ∀ x, |g x| ≤ M := hℱ_bdd g hg_mem
      rcases lt_or_ge 0
          (truncSqRisk M ρ g - truncEmpRisk M z g) with hpos | hnonpos
      · by_cases hgy : z ∈ E_gyorfi_pull
        · exact Or.inl hgy
        · by_cases hreg : z ∈ E_reg
          · exact Or.inr (Or.inl hreg)
          · exfalso
            have hnot1 : ¬ 4 * M ^ 2 * ε < |truncEmpRisk M z f_reg - truncSqRisk M ρ f_reg| := hreg
            have hnot2 : ¬ ε * (1 + 1 +
                (ProbabilityTheory.sqRisk ρM g -
                  ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM))) <
                (ProbabilityTheory.sqRisk ρM g -
                  ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM)) -
                (ProbabilityTheory.empiricalSqRisk (fun i ↦ clipY (z i)) g -
                  ProbabilityTheory.empiricalSqRisk (fun i ↦ clipY (z i))
                    (ProbabilityTheory.regressionFun ρM)) :=
              fun h ↦ hgy ⟨g, hg_mem, h⟩
            push Not at hnot1 hnot2
            have hsq_g : truncSqRisk M ρ g = ProbabilityTheory.sqRisk ρM g :=
              truncSqRisk_eq_sqRisk_map M ρ hg_meas
            have hemp_g : truncEmpRisk M z g =
                ProbabilityTheory.empiricalSqRisk (fun i ↦ clipY (z i)) g := rfl
            have hemp_reg : truncEmpRisk M z f_reg =
                ProbabilityTheory.empiricalSqRisk (fun i ↦ clipY (z i))
                  (ProbabilityTheory.regressionFun ρM) := by
              simp only [truncEmpRisk_apply, ProbabilityTheory.empiricalSqRisk_def,
                ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦ by simp [clipY, hae i]
            have hrisk_le : ProbabilityTheory.sqRisk ρM g -
                ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM) ≤ 4 * M ^ 2 := by
              have h1 : ProbabilityTheory.sqRisk ρM g ≤ 4 * M ^ 2 := by
                rw [← hsq_g]
                exact truncSqRisk_le_four_mul_sq hM_pos.le hg_meas hg_bdd
              have h2 : 0 ≤ ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM) :=
                ProbabilityTheory.sqRisk_nonneg _ _
              linarith
            have hrel_le : ε * (1 + 1 +
                (ProbabilityTheory.sqRisk ρM g -
                  ProbabilityTheory.sqRisk ρM (ProbabilityTheory.regressionFun ρM))) ≤
                6 * M ^ 2 * ε := by
              have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
              nlinarith
            have hreg_diff : truncSqRisk M ρ f_reg - truncEmpRisk M z f_reg ≤ 4 * M ^ 2 * ε := by
              have h1 := (abs_sub_le_iff.mp hnot1).2
              linarith
            rw [abs_of_pos hpos, hsq_g, hemp_g] at hz
            rw [hsq_reg_eq, hemp_reg] at hreg_diff
            linarith
      · right
        right
        have hφ_mem : (fun p ↦ (g p.1 - Real.clipReal M p.2) ^ 2) ∈ 𝒢 := ⟨g, hg_mem, rfl⟩
        have hbdd_𝒢 : BddAbove ((fun φ ↦
            |ProbabilityTheory.empiricalExpectation z φ - ∫ p, φ p ∂ρ|) '' 𝒢) :=
          ⟨8 * M ^ 2, by
            rintro _ ⟨φ, hφ, rfl⟩
            exact ProbabilityTheory.abs_empiricalExpectation_sub_integral_le_of_osc ρ
              (Integrable.of_bound (h𝒢_meas φ hφ).aestronglyMeasurable (4 * M ^ 2)
                (ae_of_all ρ fun p ↦ (Real.norm_eq_abs _).trans_le (h𝒢_bdd φ hφ p)))
              (fun a b ↦ by linarith [abs_sub (φ a) (φ b), h𝒢_bdd φ hφ a, h𝒢_bdd φ hφ b]) z⟩
        have hle_sup := ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy (x := z) hbdd_𝒢 hφ_mem
        rw [abs_of_nonpos hnonpos, neg_sub] at hz
        have heq_abs :
            |ProbabilityTheory.empiricalExpectation z (fun p ↦ (g p.1 - Real.clipReal M p.2) ^ 2) -
              ∫ p, (g p.1 - Real.clipReal M p.2) ^ 2 ∂ρ| =
            truncEmpRisk M z g - truncSqRisk M ρ g :=
          abs_of_nonneg (by linarith : 0 ≤ truncEmpRisk M z g - truncSqRisk M ρ g)
        rw [heq_abs] at hle_sup
        exact hz.trans_le hle_sup
    · exact Or.inl hae
  calc ρm.real
        {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
          10 * M ^ 2 * ε <
            |truncSqRisk M ρ (fun x ↦ Real.clipReal M (f_est z x)) -
              truncEmpRisk M z (fun x ↦ Real.clipReal M (f_est z x))|}
      ≤ ρm.real (E_ae_reg ∪ (E_gyorfi_pull ∪ (E_reg ∪ E_loss))) :=
        measureReal_mono hsub_union
    _ ≤ ρm.real E_ae_reg + (ρm.real E_gyorfi_pull + (ρm.real E_reg + ρm.real E_loss)) :=
        (measureReal_union_le _ _).trans
          (add_le_add le_rfl ((measureReal_union_le _ _).trans
            (add_le_add le_rfl (measureReal_union_le _ _))))
    _ ≤ 30 * Real.exp
          (4000 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) *
            Real.log (20 * M ^ 2 / ε) -
            ε ^ 2 * (1 - ε) * (m : ℝ) / (214 * (1 + ε) * M ^ 4)) := by
        rw [hE_ae_reg_zero, zero_add]
        have hsum30 : ρm.real E_gyorfi_pull + (ρm.real E_reg + ρm.real E_loss) ≤
            30 * Real.exp (E_exp + D_rate) := by linarith
        refine hsum30.trans_eq ?_
        dsimp only [E_exp, D_rate]
        congr 2
        ring

end FiniteSampleConcentration

/-! ### 3. Borel–Cantelli Almost-Sure Convergence of Truncated Risk Gap -/

section AlmostSureConvergence

private lemma edcnn_universal_exponent_eventually_le {d s : ℕ} (hs : 1 ≤ s)
    {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < 1 / 2)
    {L : ℕ → ℕ} {M : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hM : Tendsto M atTop atTop)
    (huniv : edcnnUniversalCondition d θ L M) :
    ∀ᶠ m : ℕ in atTop,
      4000 * (L m : ℝ) ^ 2 * ((L m : ℝ) * s + d) *
          Real.log ((L m : ℝ) * (s + d)) *
          Real.log (20 * (M m) ^ 2 / (m : ℝ) ^ (-θ)) -
        ((m : ℝ) ^ (-θ)) ^ 2 * (1 - (m : ℝ) ^ (-θ)) * (m : ℝ) /
          (214 * (1 + (m : ℝ) ^ (-θ)) * (M m) ^ 4) ≤
      -2 * Real.log (m : ℝ) := by
  have hL_ge : ∀ᶠ m : ℕ in atTop, max 3 (s + d) ≤ L m :=
    hL.eventually (eventually_ge_atTop _)
  have hM_ge : ∀ᶠ m : ℕ in atTop, (20 : ℝ) ≤ M m :=
    hM.eventually (eventually_ge_atTop 20)
  have hm_ge : ∀ᶠ m : ℕ in atTop, 2 ≤ m := eventually_ge_atTop 2
  have heps_tendsto : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-θ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hθ0).comp tendsto_natCast_atTop_atTop
  have heps_le : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (-θ) ≤ 1 / 2 :=
    heps_tendsto.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  let U : ℕ → ℝ := fun m ↦
    (M m) ^ 4 * (L m : ℝ) ^ 2 * ((L m : ℝ) + d) * Real.log (L m : ℝ) *
      Real.log ((M m) ^ 2 * (m : ℝ)) / (m : ℝ) ^ (1 - 2 * θ)
  have hU_le : ∀ᶠ m : ℕ in atTop, U m ≤ 1 / (32000 * (s : ℝ) * 856) :=
    ((tendsto_order.mp huniv).2 _ (by positivity)).mono fun _ h ↦ h.le
  filter_upwards [hL_ge, hM_ge, hm_ge, heps_le, hU_le] with m hLm hMm hm2 heps hUm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hLm_ge3 : (3 : ℝ) ≤ L m := by exact_mod_cast (le_trans (le_max_left 3 (s + d)) hLm)
  have hLm_ge_sd : (s : ℝ) + d ≤ L m := by exact_mod_cast (le_trans (le_max_right 3 (s + d)) hLm)
  have hM_pos : 0 < M m := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hlogL_ge1 : 1 ≤ Real.log (L m : ℝ) := by
    have hexp_lt3 : Real.exp 1 ≤ (L m : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_lt3
  have hlogLsd_le : Real.log ((L m : ℝ) * (s + d)) ≤ 2 * Real.log (L m : ℝ) := by
    have h1 : (L m : ℝ) * (s + d) ≤ (L m : ℝ) ^ 2 := by
      calc (L m : ℝ) * (s + d) ≤ (L m : ℝ) * (L m : ℝ) :=
            mul_le_mul_of_nonneg_left hLm_ge_sd (by linarith)
        _ = (L m : ℝ) ^ 2 := by ring
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have hLsd_le : (L m : ℝ) * s + d ≤ (s : ℝ) * ((L m : ℝ) + d) := by nlinarith
  have hm_rpow_theta_le : (m : ℝ) ^ θ ≤ (m : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : θ ≤ 1)
  have hlog20_le : Real.log (20 * (M m) ^ 2 / (m : ℝ) ^ (-θ)) ≤
      2 * Real.log ((M m) ^ 2 * (m : ℝ)) := by
    have hdiv_eq : 20 * (M m) ^ 2 / (m : ℝ) ^ (-θ) = 20 * (M m) ^ 2 * (m : ℝ) ^ θ := by
      rw [Real.rpow_neg hm_pos.le, div_inv_eq_mul]
    rw [hdiv_eq]
    have h1 : 20 * (M m) ^ 2 * (m : ℝ) ^ θ ≤ ((M m) ^ 2 * (m : ℝ)) ^ 2 := by
      calc 20 * (M m) ^ 2 * (m : ℝ) ^ θ
          ≤ (M m * (M m) ^ 2) * (m : ℝ) := by
            refine mul_le_mul ?_ hm_rpow_theta_le (Real.rpow_nonneg hm_pos.le _) (by positivity)
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (M m) ^ 3 * 1 * (m : ℝ) := by ring
        _ ≤ (M m) ^ 3 * M m * (m : ℝ) ^ 2 := by
            have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              hm_le_sq hm_pos.le (by positivity)
        _ = ((M m) ^ 2 * (m : ℝ)) ^ 2 := by ring
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log ((M m) ^ 2 * (m : ℝ)) := by
    refine Real.log_le_log hm_pos ?_
    have hM2 : (1 : ℝ) ≤ (M m) ^ 2 := one_le_pow₀ (by linarith)
    calc (m : ℝ) = 1 * (m : ℝ) := by ring
      _ ≤ (M m) ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_right hM2 hm_pos.le
  have hlog_Lsd_nn : 0 ≤ Real.log ((L m : ℝ) * (s + d)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have hlog20_nn : 0 ≤ Real.log (20 * (M m) ^ 2 / (m : ℝ) ^ (-θ)) := by
    have hdiv_eq : 20 * (M m) ^ 2 / (m : ℝ) ^ (-θ) = 20 * (M m) ^ 2 * (m : ℝ) ^ θ := by
      rw [Real.rpow_neg hm_pos.le, div_inv_eq_mul]
    rw [hdiv_eq]
    have h1 : (1 : ℝ) ≤ 20 * (M m) ^ 2 := by
      have hM2 : (1 : ℝ) ≤ (M m) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1
      (Real.one_le_rpow (by linarith) hθ0.le))
  let E_m : ℝ := 4000 * (L m : ℝ) ^ 2 * ((L m : ℝ) * s + d) *
    Real.log ((L m : ℝ) * (s + d)) * Real.log (20 * (M m) ^ 2 / (m : ℝ) ^ (-θ))
  let N_m : ℝ := (L m : ℝ) ^ 2 * ((L m : ℝ) + d) * Real.log (L m : ℝ) *
    Real.log ((M m) ^ 2 * (m : ℝ))
  have hEm_le_N : E_m ≤ 16000 * (s : ℝ) * N_m := by
    have h1 : 4000 * (L m : ℝ) ^ 2 * ((L m : ℝ) * s + d) *
          Real.log ((L m : ℝ) * (s + d)) * Real.log (20 * (M m) ^ 2 / (m : ℝ) ^ (-θ)) ≤
        4000 * (L m : ℝ) ^ 2 * ((s : ℝ) * ((L m : ℝ) + d)) *
          (2 * Real.log (L m : ℝ)) * (2 * Real.log ((M m) ^ 2 * (m : ℝ))) := by
      gcongr
    linarith [show 4000 * (L m : ℝ) ^ 2 * ((s : ℝ) * ((L m : ℝ) + d)) *
      (2 * Real.log (L m : ℝ)) * (2 * Real.log ((M m) ^ 2 * (m : ℝ))) =
      16000 * (s : ℝ) * N_m by dsimp [N_m]; ring]
  have hm_pow_pos : 0 < (m : ℝ) ^ (1 - 2 * θ) := Real.rpow_pos_of_pos hm_pos _
  have hUm_eq : U m = (M m) ^ 4 * N_m / (m : ℝ) ^ (1 - 2 * θ) := by dsimp [U, N_m]; ring
  have hM4N_le : (M m) ^ 4 * N_m ≤ (1 / (32000 * (s : ℝ) * 856)) * (m : ℝ) ^ (1 - 2 * θ) := by
    rwa [hUm_eq, div_le_iff₀ hm_pow_pos] at hUm
  have hEm_le_half : E_m ≤ (1 / 2) * ((m : ℝ) ^ (1 - 2 * θ) / (856 * (M m) ^ 4)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 856 * (M m) ^ 4)]
    have hstep1 : E_m * (856 * (M m) ^ 4) ≤ 856 * (16000 * (s : ℝ) * ((M m) ^ 4 * N_m)) := by
      calc E_m * (856 * (M m) ^ 4)
          ≤ (16000 * (s : ℝ) * N_m) * (856 * (M m) ^ 4) :=
            mul_le_mul_of_nonneg_right hEm_le_N (by positivity)
        _ = 856 * (16000 * (s : ℝ) * ((M m) ^ 4 * N_m)) := by ring
    have hstep2 : 856 * (16000 * (s : ℝ) * ((M m) ^ 4 * N_m)) ≤
        (1 / 2) * (m : ℝ) ^ (1 - 2 * θ) := by
      have hmul := mul_le_mul_of_nonneg_left hM4N_le
        (by positivity : 0 ≤ 856 * (16000 * (s : ℝ)))
      calc 856 * (16000 * (s : ℝ) * ((M m) ^ 4 * N_m))
          = 856 * (16000 * (s : ℝ)) * ((M m) ^ 4 * N_m) := by ring
        _ ≤ 856 * (16000 * (s : ℝ)) *
              ((1 / (32000 * (s : ℝ) * 856)) * (m : ℝ) ^ (1 - 2 * θ)) := hmul
        _ = (1 / 2) * (m : ℝ) ^ (1 - 2 * θ) := by field_simp; ring
    exact hstep1.trans hstep2
  have hlogm_le_rate : 4 * Real.log (m : ℝ) ≤ (m : ℝ) ^ (1 - 2 * θ) / (856 * (M m) ^ 4) := by
    have hL_ge27 : (27 : ℝ) ≤ (L m : ℝ) ^ 2 * ((L m : ℝ) + d) * Real.log (L m : ℝ) := by
      calc (27 : ℝ) = 3 ^ 2 * 3 * 1 := by norm_num
        _ ≤ (L m : ℝ) ^ 2 * ((L m : ℝ) + d) * Real.log (L m : ℝ) := by gcongr; linarith
    have h27 : 27 * Real.log (m : ℝ) ≤ N_m := by
      calc 27 * Real.log (m : ℝ)
          ≤ ((L m : ℝ) ^ 2 * ((L m : ℝ) + d) * Real.log (L m : ℝ)) *
              Real.log ((M m) ^ 2 * (m : ℝ)) :=
            mul_le_mul hL_ge27 hlogm_le (Real.log_nonneg (by linarith)) (by positivity)
        _ = N_m := rfl
    rw [le_div_iff₀ (by positivity : 0 < 856 * (M m) ^ 4)]
    have hstep1 : 4 * Real.log (m : ℝ) * (856 * (M m) ^ 4) ≤
        ((4 : ℝ) * 856 / 27) * ((M m) ^ 4 * N_m) := by
      have hmul : (M m) ^ 4 * (27 * Real.log (m : ℝ)) ≤ (M m) ^ 4 * N_m :=
        mul_le_mul_of_nonneg_left h27 (by positivity)
      linarith [show 4 * Real.log (m : ℝ) * (856 * (M m) ^ 4) =
        ((4 : ℝ) * 856 / 27) * ((M m) ^ 4 * (27 * Real.log (m : ℝ))) by ring]
    have hstep2 : ((4 : ℝ) * 856 / 27) * ((M m) ^ 4 * N_m) ≤ (m : ℝ) ^ (1 - 2 * θ) := by
      have hmul := mul_le_mul_of_nonneg_left hM4N_le (by positivity : (0 : ℝ) ≤ (4 : ℝ) * 856 / 27)
      have hcoef : ((4 : ℝ) * 856 / 27) * (1 / (32000 * (s : ℝ) * 856)) ≤ 1 := by
        rw [show ((4 : ℝ) * 856 / 27) * (1 / (32000 * (s : ℝ) * 856)) =
          1 / (216000 * (s : ℝ)) by field_simp; ring, div_le_one (by positivity)]
        linarith
      have h1 := mul_le_of_le_one_left hm_pow_pos.le hcoef
      linarith [show (4 * 856 / 27) * ((1 / (32000 * (s : ℝ) * 856)) * (m : ℝ) ^ (1 - 2 * θ)) =
        ((4 * 856 / 27) * (1 / (32000 * (s : ℝ) * 856))) * (m : ℝ) ^ (1 - 2 * θ) by ring]
    exact hstep1.trans hstep2
  have hrate_ge : (m : ℝ) ^ (1 - 2 * θ) / (856 * (M m) ^ 4) ≤
      ((m : ℝ) ^ (-θ)) ^ 2 * (1 - (m : ℝ) ^ (-θ)) * (m : ℝ) /
        (214 * (1 + (m : ℝ) ^ (-θ)) * (M m) ^ 4) := by
    have heps_pos : 0 < (m : ℝ) ^ (-θ) := Real.rpow_pos_of_pos hm_pos _
    have hsq_mul : ((m : ℝ) ^ (-θ)) ^ 2 * (m : ℝ) = (m : ℝ) ^ (1 - 2 * θ) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (-θ)) 2, ← Real.rpow_mul hm_pos.le]
      conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]
      congr 1
      push_cast
      ring
    have hnum : (1 / 2) * (m : ℝ) ^ (1 - 2 * θ) ≤
        ((m : ℝ) ^ (-θ)) ^ 2 * (1 - (m : ℝ) ^ (-θ)) * (m : ℝ) := by
      rw [← hsq_mul]
      have h1 : (1 / 2 : ℝ) ≤ 1 - (m : ℝ) ^ (-θ) := by linarith
      calc (1 / 2) * (((m : ℝ) ^ (-θ)) ^ 2 * (m : ℝ))
          = ((m : ℝ) ^ (-θ)) ^ 2 * (1 / 2) * (m : ℝ) := by ring
        _ ≤ ((m : ℝ) ^ (-θ)) ^ 2 * (1 - (m : ℝ) ^ (-θ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) hm_pos.le
    have hden : 214 * (1 + (m : ℝ) ^ (-θ)) * (M m) ^ 4 ≤ 428 * (M m) ^ 4 := by
      have h1 : 214 * (1 + (m : ℝ) ^ (-θ)) ≤ 428 := by linarith
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hM_pos.le 4)
    have hden_pos : 0 < 214 * (1 + (m : ℝ) ^ (-θ)) * (M m) ^ 4 := by positivity
    calc (m : ℝ) ^ (1 - 2 * θ) / (856 * (M m) ^ 4)
        = ((1 / 2) * (m : ℝ) ^ (1 - 2 * θ)) / (428 * (M m) ^ 4) := by field_simp; norm_num
      _ ≤ (((m : ℝ) ^ (-θ)) ^ 2 * (1 - (m : ℝ) ^ (-θ)) * (m : ℝ)) /
            (214 * (1 + (m : ℝ) ^ (-θ)) * (M m) ^ 4) :=
          div_le_div₀ (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hm_pos.le)
            hnum hden_pos hden
  change E_m - ((m : ℝ) ^ (-θ)) ^ 2 * (1 - (m : ℝ) ^ (-θ)) * (m : ℝ) /
      (214 * (1 + (m : ℝ) ^ (-θ)) * (M m) ^ 4) ≤ -2 * Real.log (m : ℝ)
  linarith

private lemma map_infinitePi_fin {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ρ).map (fun ω : ℕ → α ↦ fun i : Fin m ↦ ω i.val) =
      Measure.pi fun _ : Fin m ↦ ρ := by
  refine (Measure.pi_eq (μ := fun _ : Fin m ↦ ρ) fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun ω : ℕ → α ↦ fun i : Fin m ↦ ω i.val) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  let t : ℕ → Set α := fun n ↦ if hn : n < m then s ⟨n, hn⟩ else Set.univ
  have hpre : (fun ω : ℕ → α ↦ fun i : Fin m ↦ ω i.val) ⁻¹' (Set.univ.pi s) =
      ((Finset.range m : Finset ℕ) : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_range, t]
    refine ⟨fun h n hn ↦ ?_, fun h i ↦ ?_⟩
    · simp only [hn, ↓reduceDIte]
      exact h ⟨n, hn⟩
    · have hi := h i.val i.isLt
      simpa [i.isLt] using hi
  let μseq : ℕ → Measure α := fun _ ↦ ρ
  have _ : ∀ n : ℕ, IsProbabilityMeasure (μseq n) := fun _ ↦ inferInstance
  rw [hpre]
  change Measure.infinitePi μseq (((Finset.range m : Finset ℕ) : Set ℕ).pi t) = _
  rw [Measure.infinitePi_pi μseq fun n _ ↦ by
    dsimp [t]
    split_ifs with hn
    · exact hs ⟨n, hn⟩
    · exact MeasurableSet.univ]
  rw [← Fin.prod_univ_eq_prod_range]
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).symm
  simp [μseq, t, i.isLt]

/-- **Almost-sure convergence of truncated risk discrepancy** (``):
for any sequence of estimators `f_est m z ∈ EDCNN.hypothesisSpace d (L m) s` under `1 ≤ d, s`,
`0 < θ < 1 / 2`, `L m → ∞`, `M m → ∞`, `M m ^ 2 * m ^ (-θ) → 0`, and
`edcnnUniversalCondition d θ L M`, the difference between truncated population risk and truncated
empirical risk of `x ↦ Real.clipReal (M m) (f_est m z x)` converges to `0` almost surely under
`Measure.infinitePi fun _ : ℕ ↦ ρ`. -/
theorem edcnn_truncRisk_sub_truncEmpRisk_tendsto_zero_ae {d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < 1 / 2)
    {L : ℕ → ℕ} {M : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hM : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun m : ℕ ↦ (M m) ^ 2 * (m : ℝ) ^ (-θ)) atTop (nhds 0))
    (huniv : edcnnUniversalCondition d θ L M)
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ]
    (f_est : (m : ℕ) → (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_mem : ∀ (m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ),
      f_est m z ∈ EDCNN.hypothesisSpace d (L m) s) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
      Tendsto
        (fun m : ℕ ↦
          truncSqRisk (M m) ρ
              (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) -
            truncEmpRisk (M m) (fun i : Fin m ↦ ω i.val)
              (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)))
        atTop (nhds 0) := by
  let P : Measure (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let A : ℕ → Set (ℕ → EuclideanSpace ℝ (Fin d) × ℝ) := fun m ↦
    {ω | 10 * (M m) ^ 2 * (m : ℝ) ^ (-θ) <
      |truncSqRisk (M m) ρ
          (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x)) -
        truncEmpRisk (M m) (fun i : Fin m ↦ ω i.val)
          (fun x ↦ Real.clipReal (M m) (f_est m (fun i : Fin m ↦ ω i.val) x))|}
  have hexp_ev := edcnn_universal_exponent_eventually_le (d := d) hs hθ0 hθhalf hL hM huniv
  have hL_ge1 : ∀ᶠ m : ℕ in atTop, 1 ≤ L m := hL.eventually (eventually_ge_atTop 1)
  have hM_ge1 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ M m := hM.eventually (eventually_ge_atTop 1)
  have hm_ge1 : ∀ᶠ m : ℕ in atTop, 1 ≤ m := eventually_ge_atTop 1
  have heps_tendsto : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-θ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hθ0).comp tendsto_natCast_atTop_atTop
  have heps_le : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (-θ) ≤ 1 / 2 :=
    heps_tendsto.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hprob_ev : ∀ᶠ m : ℕ in atTop, P.real (A m) ≤ 30 * ((m : ℝ) ^ 2)⁻¹ := by
    filter_upwards [hexp_ev, hL_ge1, hM_ge1, hm_ge1, heps_le] with m hexp hLm hMm hm1 heps
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hconc := edcnn_truncRisk_abs_sub_gt_prob_le hd hLm hs hm1 ρ hMm
      (Real.rpow_pos_of_pos hm_pos (-θ)) heps (f_est m) (hf_mem m)
    have hmap := map_infinitePi_fin ρ m
    let S_m : Set (Fin m → EuclideanSpace ℝ (Fin d) × ℝ) :=
      {z : Fin m → EuclideanSpace ℝ (Fin d) × ℝ |
        10 * (M m) ^ 2 * (m : ℝ) ^ (-θ) <
          |truncSqRisk (M m) ρ (fun x ↦ Real.clipReal (M m) (f_est m z x)) -
            truncEmpRisk (M m) z (fun x ↦ Real.clipReal (M m) (f_est m z x))|}
    have hle_enn : P (A m) ≤ (Measure.pi fun _ : Fin m ↦ ρ) S_m := by
      change P ((fun ω : ℕ → EuclideanSpace ℝ (Fin d) × ℝ ↦ fun i : Fin m ↦ ω i.val) ⁻¹' S_m) ≤ _
      rw [← hmap]
      exact Measure.le_map_apply (μ := P)
        (Measurable.of_eval fun i : Fin m ↦ measurable_pi_apply i.val).aemeasurable S_m
    have hle_real : P.real (A m) ≤ (Measure.pi fun _ : Fin m ↦ ρ).real _ :=
      ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
    have hexp_le_sq : Real.exp (-2 * Real.log (m : ℝ)) ≤ ((m : ℝ) ^ 2)⁻¹ := by
      rw [show -2 * Real.log (m : ℝ) = -(((2 : ℕ) : ℝ) * Real.log (m : ℝ)) by push_cast; ring,
        ← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos hm_pos 2)]
    exact (hle_real.trans hconc).trans
      (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp).trans hexp_le_sq) (by norm_num))
  have hsum_real : Summable (fun m : ℕ ↦ P.real (A m)) := by
    have hsum_base : Summable (fun m : ℕ ↦ 30 * ((m : ℝ) ^ 2)⁻¹) := by
      simpa [Real.rpow_natCast] using
        ((Real.summable_nat_rpow_inv (p := 2)).mpr one_lt_two).mul_left 30
    obtain ⟨N, hN⟩ := eventually_atTop.mp hprob_ev
    refine (summable_nat_add_iff N).mp ?_
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hN (k + N) (Nat.le_add_left N k))
      (hsum_base.comp_injective (add_left_injective N))
  have hsum_enn : (∑' m : ℕ, P (A m)) ≠ ∞ := by
    have h1 : (fun m : ℕ ↦ P (A m)) = fun m : ℕ ↦ ENNReal.ofReal (P.real (A m)) :=
      funext fun m ↦ (ENNReal.ofReal_toReal (measure_ne_top P (A m))).symm
    rw [h1, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
    exact ENNReal.ofReal_ne_top
  have hae_notMem := MeasureTheory.ae_eventually_notMem hsum_enn
  have h10_tendsto : Tendsto (fun m : ℕ ↦ 10 * ((M m) ^ 2 * (m : ℝ) ^ (-θ))) atTop (nhds 0) := by
    simpa using hM_rate.const_mul (10 : ℝ)
  filter_upwards [hae_notMem] with ω hω
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ h10_tendsto
  filter_upwards [hω] with m hm_not
  simp only [A, Set.mem_ofPred_eq, not_lt, Real.norm_eq_abs, abs_abs] at hm_not ⊢
  linarith [show 10 * ((M m) ^ 2 * (m : ℝ) ^ (-θ)) = 10 * (M m) ^ 2 * (m : ℝ) ^ (-θ) by ring]

/-- Specialization of `edcnn_truncRisk_sub_truncEmpRisk_tendsto_zero_ae` to the canonical
measurable $\delta_m$-approximate ERM estimator `approxERM`. -/
theorem approxERM_truncRisk_sub_truncEmpRisk_tendsto_zero_ae {d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < 1 / 2)
    {L : ℕ → ℕ} {M δ : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hM : Tendsto M atTop atTop)
    (hM_rate : Tendsto (fun m : ℕ ↦ (M m) ^ 2 * (m : ℝ) ^ (-θ)) atTop (nhds 0))
    (huniv : edcnnUniversalCondition d θ L M)
    (hδ : ∀ m : ℕ, 0 < δ m)
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ρ),
      Tendsto
        (fun m : ℕ ↦
          truncSqRisk (M m) ρ
              (fun x ↦ Real.clipReal (M m)
                (approxERM d (L m) s m (hδ m) (fun i : Fin m ↦ ω i.val) x)) -
            truncEmpRisk (M m) (fun i : Fin m ↦ ω i.val)
              (fun x ↦ Real.clipReal (M m)
                (approxERM d (L m) s m (hδ m) (fun i : Fin m ↦ ω i.val) x)))
        atTop (nhds 0) :=
  edcnn_truncRisk_sub_truncEmpRisk_tendsto_zero_ae hd hs hθ0 hθhalf hL hM hM_rate huniv ρ
    (fun m z ↦ approxERM d (L m) s m (hδ m) z)
    (fun m z ↦ (isApproxERM_approxERM d (L m) s m (hδ m) z).mem)

end AlmostSureConvergence

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness for `edcnn_truncRisk_abs_sub_gt_prob_le` at `d = 2, L = 1, s = 2, m = 1`,
`M = 1, ε = 1 / 2` on `Measure.dirac ((0, 0))`. -/
theorem witness_edcnn_truncRisk_concentration_fin2 :
    let ρ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := Measure.dirac (0, 0)
    (Measure.pi fun _ : Fin 1 ↦ ρ).real
        {z : Fin 1 → EuclideanSpace ℝ (Fin 2) × ℝ |
          10 * (1 : ℝ) ^ 2 * (1 / 2 : ℝ) <
            |truncSqRisk 1 ρ
                (fun x ↦ Real.clipReal 1
                  (approxERM 2 1 2 1 (by norm_num : (0 : ℝ) < 1 / 2) z x)) -
              truncEmpRisk 1 z
                (fun x ↦ Real.clipReal 1
                  (approxERM 2 1 2 1 (by norm_num : (0 : ℝ) < 1 / 2) z x))|} ≤
      30 * Real.exp
        (4000 * ((1 : ℕ) : ℝ) ^ 2 * (((1 : ℕ) : ℝ) * 2 + 2) *
          Real.log (((1 : ℕ) : ℝ) * (2 + 2)) * Real.log (20 * (1 : ℝ) ^ 2 / (1 / 2)) -
          (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) * ((1 : ℕ) : ℝ) / (214 * (1 + 1 / 2) * (1 : ℝ) ^ 4)) :=
  edcnn_truncRisk_abs_sub_gt_prob_le (d := 2) (L := 1) (s := 2) (m := 1)
    (by omega) (by omega) (by omega) (by omega)
    (Measure.dirac (0, 0)) le_rfl (by norm_num) le_rfl
    (approxERM 2 1 2 1 (by norm_num : (0 : ℝ) < 1 / 2))
    (fun z ↦ (isApproxERM_approxERM 2 1 2 1 (by norm_num : (0 : ℝ) < 1 / 2) z).mem)

end Witnesses

end Papers.arxiv_2106_12498

end
