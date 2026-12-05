module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sven Klaassen, "A Note on High-Dimensional Confidence Regions", arXiv:2105.09028 (2021-05-19,
manuscript version August 2020), https://arxiv.org/abs/2105.09028. Original paper copyright (c)
2021 Sven Klaassen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_09028.ConfidenceRegions

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Formalization Notes Counterexamples: Volume Formula and Block $\ell_p$ Norms

Compiling counterexamples documenting statement and proof-step discrepancies in Sven Klaassen,
*A Note on High-Dimensional Confidence Regions* (`arXiv:2105.09028`, manuscript version August
2020), `HDCR/main_section.tex`, for the volume formula (line 52) and block $\ell_p$ norm bounds
(lines 79 and 80):

1. **Line 52 (displayed volume formula for $V(A_p)$)**:
   - `Papers.arxiv_2105_09028.errata_line52_second_eq_counterexample`: the second equality
     writes $\Gamma(s / 2 + 1)^{1/s}$ instead of $\Gamma(s / p + 1)^{1/s}$, failing at
     $s = 2, l = 1, p = 4$.
   - `Papers.arxiv_2105_09028.errata_line52_first_eq_counterexample`: the first equality
     substitutes $c_\alpha^{(2)}$ for $c_\alpha^{(p)}$, which strictly exceeds $c_\alpha^{(p)}$
     for $p > 2$.
2. **Line 79 (pointwise and expected $\ell_p$--$\ell_2$ inequality for $p > 2$)**:
   - `Papers.arxiv_2105_09028.errata_line79_pointwise_counterexample`:
     $\|v\|_p \le s^{1/p - 1/2}\|v\|_2$ fails at $s = 2, p = 4, v = (1, 0)^T$.
   - `Papers.arxiv_2105_09028.errata_line79_expectation_counterexample`: the corresponding
     expectation step fails for $X \sim \mathcal{N}(0, I_2)$ and $p = 4$.
3. **Line 80 (expected block $\ell_p$ norm upper bound)**:
   - `Papers.arxiv_2105_09028.errata_line80_expectation_counterexample`:
     $\mathbb{E}[\|X_{J_k}\|_p] \le s^{1/p}\sqrt{\lambda_{\max}}$ fails at
     $s = 2, p = 10, \Sigma = I_2$.

## Main declarations

- `Papers.arxiv_2105_09028.errata_line52_second_eq_counterexample`
- `Papers.arxiv_2105_09028.errata_line52_first_eq_counterexample`
- `Papers.arxiv_2105_09028.errata_line79_pointwise_counterexample`
- `Papers.arxiv_2105_09028.errata_line79_expectation_counterexample`
- `Papers.arxiv_2105_09028.errata_line80_expectation_counterexample`

## Source correspondence

Corresponds to `HDCR/main_section.tex` (lines 52, 79, and 80).

## Source notes

All items above are formal counterexamples to the corresponding printed claims in
`HDCR/main_section.tex`; see `Papers/arxiv_2105_09028/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_09028

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set

/-! ### Shared Gaussian and block-norm helpers -/

private lemma blockMaxLpNorm_two_one (p : ℝ) (x : EuclideanSpace ℝ (Fin (2 * 1))) :
    blockMaxLpNorm 2 1 p x = lpNorm p x.ofLp := by
  rw [blockMaxLpNorm_eq_sup' one_pos]
  have hsub : blockSubvec 2 1 x.ofLp 0 = x.ofLp := by
    ext j
    rw [blockSubvec_apply]
    exact congrArg x.ofLp (Fin.ext (by simp))
  simp [Finset.univ_unique, hsub]

private lemma blockMaxLpNorm_two_one_two (x : EuclideanSpace ℝ (Fin (2 * 1))) :
    blockMaxLpNorm 2 1 2 x = ‖x‖ := by
  rw [blockMaxLpNorm_two_one, lpNorm_eq_piLp_norm one_le_two, ENNReal.ofReal_ofNat,
    WithLp.toLp_ofLp]

private lemma lpNorm_four_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < lpNorm 4 x := by
  by_contra hle
  push Not at hle
  have h0 : lpNorm 4 x = 0 := le_antisymm hle (lpNorm_nonneg 4 x)
  have hnorm : ‖x‖ ≤ 0 := (sup_abs_le_lpNorm (by norm_num : (0 : ℝ) < 4) x).trans_eq h0
  exact hx (norm_le_zero_iff.mp hnorm)

private lemma multivariateGaussian_one_box_pos {d : ℕ} (a b : Fin d → ℝ)
    (hab : ∀ i, a i < b i) :
    0 < (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).real
      {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)} := by
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
  simp only [PiLp.zero_apply]
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}
  have hB_meas : MeasurableSet B := by
    have heq : B = ⋂ i : Fin d,
        {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Ioo (a i) (b i)} := by
      ext x
      simp [B]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦
      measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' B =
      Set.univ.pi fun i ↦ Set.Ioo (a i) (b i) := by
    ext y
    simp [B]
  change 0 < ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2)).real B
  rw [MeasureTheory.map_measureReal_apply
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable hB_meas,
    hpre, measureReal_def, Measure.pi_pi]
  have hprod_ne_zero : (∏ i : Fin d, gaussianReal 0 1 (Set.Ioo (a i) (b i))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have hlt : (a i : EReal) < (b i : EReal) := EReal.coe_lt_coe_iff.mpr (hab i)
    have hpos : 0 < gaussianReal 0 1 (Set.Ioo (a i) (b i)) := by
      simpa [EReal.preimage_coe_Ioo] using
        TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero hlt
    exact hpos.ne'
  have hprod_ne_top : (∏ i : Fin d, gaussianReal 0 1 (Set.Ioo (a i) (b i))) ≠ ⊤ :=
    (ENNReal.prod_lt_top fun i _ ↦ measure_lt_top _ _).ne
  exact ENNReal.toReal_pos hprod_ne_zero hprod_ne_top

private lemma blockLpRadius_pos_of_pos (s l : ℕ) (hs : 0 < s) (hl : 0 < l)
    {p α : ℝ} (hp : 0 < p) (hα : α ∈ Set.Ioo 0 1) :
    0 < blockLpRadius s l (1 : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) p α := by
  rw [blockLpRadius_def, lt_quantileRV_iff _ _ (measurable_blockMaxLpNorm s l p).aemeasurable hα]
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (s * l))) 1
  let i₀ : Fin (s * l) := ⟨0, Nat.mul_pos hs hl⟩
  have hsub : {x : EuclideanSpace ℝ (Fin (s * l)) | blockMaxLpNorm s l p x ≤ 0} ⊆
      {x | x i₀ = 0} := by
    intro x hx
    have hle : ‖x.ofLp‖ ≤ 0 := (sup_abs_le_blockMaxLpNorm hp x).trans hx
    have hi : |x i₀| ≤ 0 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm x.ofLp i₀).trans hle
    exact abs_nonpos_iff.mp hi
  have hzero : P.real {x | x i₀ = 0} = 0 := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin (s * l))))
      (S := (1 : Matrix (Fin (s * l)) (Fin (s * l)) ℝ))
      Matrix.PosSemidef.one (i := i₀)
    have hpre : {x : EuclideanSpace ℝ (Fin (s * l)) | x i₀ = 0} =
        (fun x : EuclideanSpace ℝ (Fin (s * l)) ↦ x i₀) ⁻¹' ({0} : Set ℝ) := rfl
    rw [hpre, hmp.measureReal_preimage (measurableSet_singleton 0).nullMeasurableSet]
    have hmean : (0 : EuclideanSpace ℝ (Fin (s * l))) i₀ = 0 := rfl
    have hvar : ((1 : Matrix (Fin (s * l)) (Fin (s * l)) ℝ) i₀ i₀).toNNReal = 1 := by simp
    rw [hmean, hvar]
    have hnull : gaussianReal (0 : ℝ) 1 {0} = 0 :=
      gaussianReal_absolutelyContinuous _ one_ne_zero (measure_singleton 0)
    simp [measureReal_def, hnull]
  have hle0 : P.real {x | blockMaxLpNorm s l p x ≤ 0} ≤ 0 :=
    (measureReal_mono hsub).trans_eq hzero
  exact hle0.trans_lt (sub_pos.mpr hα.2)

private lemma multivariateGaussian_one_lpNorm4_eq_zero (r : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).real
      {x | lpNorm 4 x.ofLp = r} = 0 := by
  have h1 : lpNorm 4 (0 : Fin 2 → ℝ) = 0 := lpNorm_zero (by norm_num)
  have h2 : ∀ x : Fin 2 → ℝ, lpNorm 4 (-x) = lpNorm 4 x := lpNorm_neg 4
  have h3 : ∀ x y : Fin 2 → ℝ, lpNorm 4 (x + y) ≤ lpNorm 4 x + lpNorm 4 y :=
    lpNorm_add_le (by norm_num)
  have h4 : ∀ {x : Fin 2 → ℝ}, lpNorm 4 x = 0 → x = 0 := fun {x} hx ↦ by
    by_contra hne
    exact (lpNorm_four_pos_of_ne_zero hne).ne' hx
  have h5 : ∀ (c : ℝ) (x : Fin 2 → ℝ), lpNorm 4 (c • x) ≤ |c| * lpNorm 4 x :=
    fun c x ↦ (lpNorm_smul (by norm_num) c x).le
  have hvol : (volume : Measure (Fin 2 → ℝ)) {y | lpNorm 4 y ≤ r} =
      volume {y | lpNorm 4 y < r} :=
    MeasureTheory.measure_le_eq_lt volume h1 h2 h3 h4 h5 r
  have hm_lp : Measurable (fun y : Fin 2 → ℝ ↦ lpNorm 4 y) := by
    simp only [lpNorm_def]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦
      (continuous_abs.measurable.comp (measurable_pi_apply j)).pow_const 4).pow_const (1 / 4)
  have hmeas_eq : MeasurableSet {y : Fin 2 → ℝ | lpNorm 4 y = r} :=
    hm_lp (measurableSet_singleton r)
  have hvol_lt_top : (volume : Measure (Fin 2 → ℝ)) {y | lpNorm 4 y ≤ r} ≠ ⊤ := by
    have h := MeasureTheory.volume_sum_rpow_le (Fin 2) (by norm_num : (1 : ℝ) ≤ 4) r
    have hset : {y : Fin 2 → ℝ | lpNorm 4 y ≤ r} =
        {y : Fin 2 → ℝ | (∑ i : Fin 2, |y i| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) ≤ r} := by
      ext y; simp [lpNorm_def]
    rw [hset, h]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hvol_eq_zero : (volume : Measure (Fin 2 → ℝ)) {y | lpNorm 4 y = r} = 0 := by
    have hsplit : {y : Fin 2 → ℝ | lpNorm 4 y ≤ r} =
        {y | lpNorm 4 y < r} ∪ {y | lpNorm 4 y = r} := by
      ext y; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint {y : Fin 2 → ℝ | lpNorm 4 y < r} {y | lpNorm 4 y = r} :=
      Set.disjoint_left.mpr fun _ hy1 hy2 ↦ (ne_of_lt hy1) hy2
    rw [hsplit, measure_union hdisj hmeas_eq] at hvol
    have hfin : (volume : Measure (Fin 2 → ℝ)) {y | lpNorm 4 y < r} ≠ ⊤ :=
      ne_top_of_le_ne_top hvol_lt_top (measure_mono fun _ (hy : lpNorm 4 _ < r) ↦ hy.le)
    have hsub := congrArg (· - volume {y : Fin 2 → ℝ | lpNorm 4 y < r}) hvol.symm
    rw [ENNReal.add_sub_cancel_left hfin, tsub_self] at hsub
    exact hsub.symm
  have hac :
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) ≪ (volume : Measure (Fin 2 → ℝ)) := by
    have hpi : (volume : Measure (Fin 2 → ℝ)) = Measure.pi fun _ : Fin 2 ↦ volume := rfl
    rw [hpi, TauCeti.Probability.pi_gaussianReal_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hpi_zero : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) {y | lpNorm 4 y = r} = 0 :=
    hac hvol_eq_zero
  have hm_euc : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ lpNorm 4 x.ofLp) := by
    simp only [lpNorm_def]
    refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).pow_const (1 / 4)
    exact (continuous_abs.measurable.comp (PiLp.continuous_apply 2 _ j).measurable).pow_const 4
  have hmeas_euc : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | lpNorm 4 x.ofLp = r} :=
    hm_euc (measurableSet_singleton r)
  have hmap_eq : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
    simp only [PiLp.zero_apply]
  rw [hmap_eq, measureReal_def,
    Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable hmeas_euc]
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      {x | lpNorm 4 x.ofLp = r} = {y : Fin 2 → ℝ | lpNorm 4 y = r} := by
    ext y; simp
  rw [hpre, hpi_zero, ENNReal.toReal_zero]

/-! ### Item 1: Displayed volume formula for $V(A_p)$ (line 52) -/

/-- Counterexample to the second equality in line 52 of `HDCR/main_section.tex`, which writes
$\Gamma(s / 2 + 1)^{1/s}$ instead of $\Gamma(s / p + 1)^{1/s}$ in the denominator, at
$s = 2, l = 1, p = 4, \Sigma = I_2, \alpha = 1/4$. -/
theorem errata_line52_second_eq_counterexample :
    ((2 * Real.Gamma (1 / (4 : ℝ) + 1) *
        blockLpRadius 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 4)) ^ 2 /
        Real.Gamma ((2 : ℝ) / 4 + 1)) ^ 1 ≠
      ((2 * Real.Gamma (1 / (4 : ℝ) + 1) *
          blockLpRadius 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 4) /
          Real.Gamma ((2 : ℝ) / 2 + 1) ^ (1 / (2 : ℝ))) ^ (2 * 1)) := by
  set R₂ := blockLpRadius 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 4)
  have hR₂ : 0 < R₂ := blockLpRadius_pos_of_pos 2 1 (by norm_num) one_pos two_pos
    ⟨by norm_num, by norm_num⟩
  have hγ4 : 0 < Real.Gamma (1 / (4 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have hnum : 0 < (2 * Real.Gamma (1 / (4 : ℝ) + 1) * R₂) ^ 2 := by positivity
  have h32 : (2 : ℝ) / 4 + 1 = 3 / 2 := by norm_num
  have h22 : (2 : ℝ) / 2 + 1 = 2 := by norm_num
  have hlt_gamma : Real.Gamma (3 / 2) < Real.Gamma 2 := by
    rw [Real.Gamma_two]
    exact Real.Gamma_three_div_two_lt_one
  have hγ32_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  rw [h32, h22, pow_one, mul_one, div_pow, Real.Gamma_two, Real.one_rpow, one_pow, div_one]
  refine ne_of_gt ?_
  exact (lt_div_iff₀ hγ32_pos).mpr (by nlinarith [Real.Gamma_two])

private lemma blockLpRadius_four_lt_two_dim2 :
    blockLpRadius 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 4 (1 / 4) <
      blockLpRadius 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 4) := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
  let R₂ := blockLpRadius 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 4)
  let R₄ := blockLpRadius 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 4 (1 / 4)
  have hα : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hR₂_pos : 0 < R₂ := blockLpRadius_pos_of_pos 2 1 (by norm_num) one_pos two_pos hα
  have hmeas2 : AEMeasurable (blockMaxLpNorm 2 1 2) P :=
    (measurable_blockMaxLpNorm 2 1 2).aemeasurable
  have hmeas4 : AEMeasurable (blockMaxLpNorm 2 1 4) P :=
    (measurable_blockMaxLpNorm 2 1 4).aemeasurable
  have h1a : 1 - (1 / 4 : ℝ) ≤ P.real {x | blockMaxLpNorm 2 1 2 x ≤ R₂} :=
    (quantileRV_le_iff P (blockMaxLpNorm 2 1 2) hmeas2 hα R₂).mp le_rfl
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∀ i : Fin 2, x i ∈ Set.Ioo ((3 / 4 : ℝ) * R₂) ((4 / 5 : ℝ) * R₂)}
  have hB_pos : 0 < P.real B :=
    multivariateGaussian_one_box_pos (fun _ ↦ (3 / 4 : ℝ) * R₂) (fun _ ↦ (4 / 5 : ℝ) * R₂)
      fun _ ↦ by linarith
  have hB_sub_lp4 : B ⊆ {x | lpNorm 4 x.ofLp ≤ (99 / 100 : ℝ) * R₂} := by
    intro x hx
    have hx0 := hx 0
    have hx1 := hx 1
    have hsum : ∑ i : Fin 2, |x.ofLp i| ^ (4 : ℝ) ≤ ((99 / 100 : ℝ) * R₂) ^ (4 : ℝ) := by
      rw [Fin.sum_univ_two]
      have ha0 : |x.ofLp 0| < (4 / 5 : ℝ) * R₂ := abs_lt.mpr ⟨by linarith [hx0.1], hx0.2⟩
      have ha1 : |x.ofLp 1| < (4 / 5 : ℝ) * R₂ := abs_lt.mpr ⟨by linarith [hx1.1], hx1.2⟩
      have hpow0 : |x.ofLp 0| ^ (4 : ℝ) ≤ ((4 / 5 : ℝ) * R₂) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) ha0.le (by norm_num)
      have hpow1 : |x.ofLp 1| ^ (4 : ℝ) ≤ ((4 / 5 : ℝ) * R₂) ^ (4 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) ha1.le (by norm_num)
      have hnum : (2 : ℝ) * ((4 / 5 : ℝ) * R₂) ^ (4 : ℝ) ≤ ((99 / 100 : ℝ) * R₂) ^ (4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hR₂_pos.le, Real.mul_rpow (by norm_num) hR₂_pos.le]
        have hconst : (2 : ℝ) * (4 / 5 : ℝ) ^ (4 : ℝ) ≤ (99 / 100 : ℝ) ^ (4 : ℝ) := by
          norm_num
        nlinarith [Real.rpow_nonneg hR₂_pos.le (4 : ℝ)]
      linarith
    dsimp only [Set.mem_ofPred_eq]
    rw [lpNorm_def]
    calc (∑ i : Fin 2, |x.ofLp i| ^ (4 : ℝ)) ^ (1 / (4 : ℝ))
        ≤ (((99 / 100 : ℝ) * R₂) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum
            (by norm_num)
      _ = (99 / 100 : ℝ) * R₂ := by
          rw [← Real.rpow_mul (by positivity),
            show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one]
  have hB_disj : Disjoint {x | blockMaxLpNorm 2 1 2 x ≤ R₂} B := by
    refine Set.disjoint_left.mpr fun x hx2 hxB ↦ ?_
    dsimp only [Set.mem_ofPred_eq] at hx2
    rw [blockMaxLpNorm_two_one_two] at hx2
    have hsq : ‖x‖ ^ 2 ≤ R₂ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx2 2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
    have hx0 : (3 / 4 : ℝ) * R₂ < x 0 := (hxB 0).1
    have hx1 : (3 / 4 : ℝ) * R₂ < x 1 := (hxB 1).1
    have hnorm0 : ((3 / 4 : ℝ) * R₂) ^ 2 ≤ ‖x 0‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    have hnorm1 : ((3 / 4 : ℝ) * R₂) ^ 2 ≤ ‖x 1‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [sq_pos_of_pos hR₂_pos]
  have hsub24 : {x | blockMaxLpNorm 2 1 2 x ≤ R₂} ⊆ {x | blockMaxLpNorm 2 1 4 x ≤ R₂} := by
    intro x hx
    dsimp only [Set.mem_ofPred_eq] at hx ⊢
    rw [blockMaxLpNorm_two_one]
    rw [blockMaxLpNorm_two_one_two] at hx
    exact (lpNorm_le_l2_norm (by norm_num : (2 : ℝ) ≤ 4) x.ofLp).trans hx
  have hB_sub4 : B ⊆ {x | blockMaxLpNorm 2 1 4 x ≤ R₂} := fun x hx ↦ by
    dsimp only [Set.mem_ofPred_eq]
    rw [blockMaxLpNorm_two_one]
    exact (hB_sub_lp4 hx).trans (by linarith)
  have hmeas_setB : MeasurableSet B := by
    have heq : B = ⋂ i : Fin 2,
        {x : EuclideanSpace ℝ (Fin 2) |
          x i ∈ Set.Ioo ((3 / 4 : ℝ) * R₂) ((4 / 5 : ℝ) * R₂)} := by
      ext x; simp [B]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦
      measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hP_lt : 1 - (1 / 4 : ℝ) < P.real {x | blockMaxLpNorm 2 1 4 x ≤ R₂} := by
    calc 1 - (1 / 4 : ℝ)
        < P.real {x | blockMaxLpNorm 2 1 2 x ≤ R₂} + P.real B := by linarith
      _ = P.real ({x | blockMaxLpNorm 2 1 2 x ≤ R₂} ∪ B) :=
          (measureReal_union hB_disj hmeas_setB).symm
      _ ≤ P.real {x | blockMaxLpNorm 2 1 4 x ≤ R₂} :=
          measureReal_mono (Set.union_subset hsub24 hB_sub4)
  have heq_zero : P.real {x | blockMaxLpNorm 2 1 4 x = R₂} = 0 := by
    have hset : {x : EuclideanSpace ℝ (Fin 2) | blockMaxLpNorm 2 1 4 x = R₂} =
        {x | lpNorm 4 x.ofLp = R₂} := by
      ext x
      simp only [Set.mem_ofPred_eq, blockMaxLpNorm_two_one]
    rw [hset]
    exact multivariateGaussian_one_lpNorm4_eq_zero R₂
  have hP_lt_strict : 1 - (1 / 4 : ℝ) < P.real {x | blockMaxLpNorm 2 1 4 x < R₂} := by
    have hsplit : {x : EuclideanSpace ℝ (Fin 2) | blockMaxLpNorm 2 1 4 x ≤ R₂} =
        {x | blockMaxLpNorm 2 1 4 x < R₂} ∪ {x | blockMaxLpNorm 2 1 4 x = R₂} := by
      ext x; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint
        {x : EuclideanSpace ℝ (Fin 2) | blockMaxLpNorm 2 1 4 x < R₂}
        {x | blockMaxLpNorm 2 1 4 x = R₂} :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (ne_of_lt hx1) hx2
    have hm_eq : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | blockMaxLpNorm 2 1 4 x = R₂} :=
      (measurable_blockMaxLpNorm 2 1 4) (measurableSet_singleton R₂)
    rw [hsplit, measureReal_union hdisj hm_eq, heq_zero, add_zero] at hP_lt
    exact hP_lt
  have hUnion : {x : EuclideanSpace ℝ (Fin 2) | blockMaxLpNorm 2 1 4 x < R₂} =
      ⋃ n : ℕ, {x | blockMaxLpNorm 2 1 4 x ≤ R₂ - 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono_seq : Monotone (fun n : ℕ ↦
      {x : EuclideanSpace ℝ (Fin 2) | blockMaxLpNorm 2 1 4 x ≤ R₂ - 1 / ((n : ℝ) + 1)}) := by
    intro m n hmn x hx
    dsimp only [Set.mem_ofPred_eq] at hx ⊢
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have htend_enn : Tendsto (fun n : ℕ ↦
      P {x | blockMaxLpNorm 2 1 4 x ≤ R₂ - 1 / ((n : ℝ) + 1)})
      atTop (nhds (P {x | blockMaxLpNorm 2 1 4 x < R₂})) := by
    rw [hUnion]
    exact tendsto_measure_iUnion_atTop hmono_seq
  have htend : Tendsto (fun n : ℕ ↦
      P.real {x | blockMaxLpNorm 2 1 4 x ≤ R₂ - 1 / ((n : ℝ) + 1)})
      atTop (nhds (P.real {x | blockMaxLpNorm 2 1 4 x < R₂})) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend_enn
  obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_nhds hP_lt_strict)).exists
  have hq_le : R₄ ≤ R₂ - 1 / ((n : ℝ) + 1) :=
    (quantileRV_le_iff P (blockMaxLpNorm 2 1 4) hmeas4 hα (R₂ - 1 / ((n : ℝ) + 1))).mpr hn.le
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Counterexample to the first equality in line 52 of `HDCR/main_section.tex`, which writes
$c_\alpha^{(2)}$ instead of $c_\alpha^{(p)}$ in the volume formula for $V(A_p)$, at
$s = 2, l = 1, p = 4, \Sigma = I_2, \alpha = 1/4$. -/
theorem errata_line52_first_eq_counterexample :
    (MeasureTheory.volume
        (confidenceBlockLpRegion 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 4 (1 / 4))).toReal <
      ((2 * Real.Gamma (1 / (4 : ℝ) + 1) *
          blockLpRadius 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 (1 / 4)) ^ 2 /
          Real.Gamma ((2 : ℝ) / 4 + 1)) ^ 1 := by
  have hα : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [volume_confidenceBlockLpRegion (by norm_num) one_pos _ (by norm_num) hα]
  have hR₄_nn : 0 ≤ blockLpRadius 2 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 4 (1 / 4) :=
    blockLpRadius_nonneg 2 1 _ 4 hα
  have hγ4 : 0 < Real.Gamma (1 / (4 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have hγ32 : 0 < Real.Gamma ((2 : ℝ) / 4 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hlt := blockLpRadius_four_lt_two_dim2
  simp only [pow_one]
  refine div_lt_div_of_pos_right ?_ hγ32
  refine pow_lt_pow_left₀ ?_ (by positivity) two_ne_zero
  exact mul_lt_mul_of_pos_left hlt (by positivity)

/-! ### Item 2: Pointwise and expected $\ell_p$--$\ell_2$ step (line 79) -/

/-- Counterexample to the pointwise norm inequality $\|v\|_p \le s^{1/p - 1/2} \|v\|_2$ invoked
in line 79 of `HDCR/main_section.tex` for $p > 2$, at $s = 2, p = 4, v = (1, 0)^T$. -/
theorem errata_line79_pointwise_counterexample :
    (2 : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) * ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ <
      lpNorm 4 (![1, 0] : Fin 2 → ℝ) := by
  have hv2 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp
  have hv4 : lpNorm 4 (![1, 0] : Fin 2 → ℝ) = 1 := by
    rw [lpNorm_def, Fin.sum_univ_two]
    simp [Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0)]
  rw [hv2, hv4, mul_one]
  exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

/-- Counterexample to the expected-norm step in line 79 of `HDCR/main_section.tex` for
$X \sim \mathcal{N}(0, I_2)$ and $p = 4$:
$2^{1/4 - 1/2} \mathbb{E}[\|X\|_2] < \mathbb{E}[\|X\|_4]$. -/
theorem errata_line79_expectation_counterexample :
    (2 : ℝ) ^ (1 / (4 : ℝ) - 1 / 2) *
        ∫ x, ‖x‖ ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 <
      ∫ x, lpNorm 4 x.ofLp ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let c : ℝ := (2 : ℝ) ^ (1 / (4 : ℝ) - 1 / 2)
  have hc_pos : 0 < c := by positivity
  have hc4 : c ^ 4 = 1 / 2 := by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := rfl
    rw [← Real.rpow_natCast c 4, ← h4, ← Real.rpow_mul (by norm_num),
      show (1 / (4 : ℝ) - 1 / 2) * 4 = -1 by norm_num, Real.rpow_neg zero_le_two, Real.rpow_one]
    norm_num
  have hle : ∀ x : EuclideanSpace ℝ (Fin 2), c * ‖x‖ ≤ lpNorm 4 x.ofLp := fun x ↦ by
    have hpow : (c * ‖x‖) ^ 4 ≤ (lpNorm 4 x.ofLp) ^ 4 := by
      have hnorm4 : ‖x‖ ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      have hlp4 : (lpNorm 4 x.ofLp) ^ 4 = x 0 ^ 4 + x 1 ^ 4 := by
        rw [lpNorm_def, ← Real.rpow_natCast _ 4, ← Real.rpow_mul
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Fin.sum_univ_two]
        have heven : ∀ t : ℝ, |t| ^ (4 : ℝ) = t ^ 4 := fun t ↦ by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast,
            show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
        rw [heven, heven]
      rw [mul_pow, hc4, hnorm4, hlp4]
      nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2)]
    exact (pow_le_pow_iff_left₀ (by positivity) (lpNorm_nonneg 4 _) (by norm_num)).mp hpow
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) P :=
    (IsGaussian.integrable_id (μ := P)).norm
  have hint4 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ lpNorm 4 x.ofLp) P := by
    refine hint2.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · simp only [lpNorm_def]
      refine ((Finset.measurable_sum Finset.univ fun j _ ↦ ?_).pow_const
        (1 / 4)).aestronglyMeasurable
      exact (continuous_abs.measurable.comp
        (PiLp.continuous_apply 2 _ j).measurable).pow_const 4
    · rw [Real.norm_of_nonneg (lpNorm_nonneg 4 _)]
      exact lpNorm_le_l2_norm (by norm_num : (2 : ℝ) ≤ 4) x.ofLp
  have hdiff_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ lpNorm 4 x.ofLp - c * ‖x‖) P :=
    hint4.sub (hint2.const_mul c)
  have hdiff_nn : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ lpNorm 4 x.ofLp - c * ‖x‖ :=
    fun x ↦ sub_nonneg.mpr (hle x)
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ∀ i : Fin 2, x i ∈ Set.Ioo (if i = 0 then (1 : ℝ) else 0) (if i = 0 then 2 else 1)}
  have hU_pos : 0 < P.real U :=
    multivariateGaussian_one_box_pos _ _ fun i ↦ by fin_cases i <;> norm_num
  have hU_sub : U ⊆ Function.support
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ lpNorm 4 x.ofLp - c * ‖x‖) :=
    fun x hx hzero ↦ by
      have hx0 : x 0 ∈ Set.Ioo 1 2 := hx 0
      have hx1 : x 1 ∈ Set.Ioo 0 1 := hx 1
      have heq : c * ‖x‖ = lpNorm 4 x.ofLp := by linarith
      have hpow : (c * ‖x‖) ^ 4 = (lpNorm 4 x.ofLp) ^ 4 := congrArg (· ^ 4) heq
      have hnorm4 : ‖x‖ ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      have hlp4 : (lpNorm 4 x.ofLp) ^ 4 = x 0 ^ 4 + x 1 ^ 4 := by
        rw [lpNorm_def, ← Real.rpow_natCast _ 4, ← Real.rpow_mul
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Fin.sum_univ_two]
        have heven : ∀ t : ℝ, |t| ^ (4 : ℝ) = t ^ 4 := fun t ↦ by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast,
            show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
        rw [heven, heven]
      rw [mul_pow, hc4, hnorm4, hlp4] at hpow
      have hdiff : 0 < x 0 ^ 2 - x 1 ^ 2 := by nlinarith [hx0.1, hx1.1, hx1.2]
      nlinarith [sq_pos_of_pos hdiff]
  have hsupp_pos : 0 < P (Function.support fun x : EuclideanSpace ℝ (Fin 2) ↦
      lpNorm 4 x.ofLp - c * ‖x‖) := by
    have hU_enn : 0 < P U := by
      rw [measureReal_def] at hU_pos
      exact (ENNReal.toReal_pos_iff.mp hU_pos).1
    exact hU_enn.trans_le (measure_mono hU_sub)
  have hpos_int : 0 < ∫ x, (lpNorm 4 x.ofLp - c * ‖x‖) ∂P :=
    (integral_pos_iff_support_of_nonneg hdiff_nn hdiff_int).mpr hsupp_pos
  rw [integral_sub hint4 (hint2.const_mul c), integral_const_mul] at hpos_int
  dsimp only [P, c] at hpos_int
  linarith

/-! ### Item 3: Expected block $\ell_p$ norm counterexample (line 80) -/

private lemma abs_add_add_abs_sub_div_two (a b : ℝ) :
    (|a + b| + |a - b|) / 2 = max |a| |b| := by
  rcases le_total 0 (a + b) with h1 | h1 <;>
    rcases le_total 0 (a - b) with h2 | h2 <;>
    rcases le_total 0 a with ha | ha <;>
    rcases le_total 0 b with hb | hb <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h1, h2, ha, hb, max_def] <;>
    split_ifs <;> linarith

/-- Counterexample to the expected-norm upper bound $\mathbb{E}[\|X_{J_k}\|_p] \le s^{1/p}
\sqrt{\lambda_{\max}}$ in line 80 of `HDCR/main_section.tex`, at $s = 2, p = 10, \Sigma = I_2$:
$2^{1/10} \cdot 1 < \mathbb{E}[\|X\|_{10}]$. -/
theorem errata_line80_expectation_counterexample :
    (2 : ℝ) ^ (1 / (10 : ℝ)) * 1 <
      ∫ x, lpNorm 10 x.ofLp ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hlin (c₁ c₂ : ℝ) (hc : c₁ ^ 2 + c₂ ^ 2 = 1) :
      ∫ x : EuclideanSpace ℝ (Fin 2), |c₁ * x 0 + c₂ * x 1| ∂P = Real.sqrt (2 / Real.pi) := by
    have hm_lin : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ c₁ * x 0 + c₂ * x 1) :=
      ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
        (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).measurable
    have hmap : P.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ c₁ * x 0 + c₂ * x 1) =
        gaussianReal 0 1 := by
      have hP : P = (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
        dsimp only [P]
        rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
        simp only [PiLp.zero_apply]
      rw [hP, Measure.map_map hm_lin (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable]
      have hcomp : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ c₁ * x 0 + c₂ * x 1) ∘
            (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))) =
          (fun p : ℝ × ℝ ↦ c₁ * p.1 + c₂ * p.2) ∘ MeasurableEquiv.finTwoArrow := by
        ext y; rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable,
        (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq]
      exact TauCeti.Probability.gaussianReal_map_linear_combination c₁ c₂ hc
    calc ∫ x : EuclideanSpace ℝ (Fin 2), |c₁ * x 0 + c₂ * x 1| ∂P
        = ∫ t : ℝ, |t| ∂(P.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ c₁ * x 0 + c₂ * x 1)) :=
          (integral_map hm_lin.aemeasurable (by fun_prop)).symm
      _ = ∫ t : ℝ, |t| ∂gaussianReal 0 1 := by rw [hmap]
      _ = Real.sqrt (2 / Real.pi) := by
          simpa using TauCeti.Probability.integral_abs_gaussianReal 1
  have hplus : ∫ x : EuclideanSpace ℝ (Fin 2), |x 0 + x 1| ∂P = 2 / Real.sqrt Real.pi := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have h := hlin (1 / Real.sqrt 2) (1 / Real.sqrt 2) (by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      norm_num)
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 + x 1|) =
        fun x ↦ Real.sqrt 2 * |(1 / Real.sqrt 2) * x 0 + (1 / Real.sqrt 2) * x 1| := by
      ext x
      rw [← abs_of_pos hs2, ← abs_mul, abs_of_pos hs2]
      congr 1
      field_simp [hs2.ne']
    rw [hfun, integral_const_mul, h, Real.sqrt_div zero_le_two, ← mul_div_assoc,
      Real.mul_self_sqrt zero_le_two]
  have hminus : ∫ x : EuclideanSpace ℝ (Fin 2), |x 0 - x 1| ∂P = 2 / Real.sqrt Real.pi := by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have h := hlin (1 / Real.sqrt 2) (-1 / Real.sqrt 2) (by
      rw [div_pow, div_pow, one_pow, neg_one_sq, Real.sq_sqrt zero_le_two]
      norm_num)
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - x 1|) =
        fun x ↦ Real.sqrt 2 * |(1 / Real.sqrt 2) * x 0 + (-1 / Real.sqrt 2) * x 1| := by
      ext x
      rw [← abs_of_pos hs2, ← abs_mul, abs_of_pos hs2]
      congr 1
      field_simp [hs2.ne']
      ring
    rw [hfun, integral_const_mul, h, Real.sqrt_div zero_le_two, ← mul_div_assoc,
      Real.mul_self_sqrt zero_le_two]
  have hint_id : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x) P :=
    IsGaussian.integrable_id (μ := P)
  have hint0 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).integrable_comp hint_id
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).integrable_comp hint_id
  have hint_plus : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 + x 1|) P :=
    (hint0.add hint1).abs
  have hint_minus : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - x 1|) P :=
    (hint0.sub hint1).abs
  have hint_avg : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (|x 0 + x 1| + |x 0 - x 1|) / 2) P :=
    (hint_plus.add hint_minus).div_const 2
  have hint_lp : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ lpNorm 10 x.ofLp) P := by
    refine hint_id.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · simp only [lpNorm_def]
      refine ((Finset.measurable_sum Finset.univ fun j _ ↦ ?_).pow_const
        (1 / 10)).aestronglyMeasurable
      exact (continuous_abs.measurable.comp
        (PiLp.continuous_apply 2 _ j).measurable).pow_const 10
    · rw [Real.norm_of_nonneg (lpNorm_nonneg 10 _)]
      exact lpNorm_le_l2_norm (by norm_num : (2 : ℝ) ≤ 10) x.ofLp
  have hpt_le : ∀ x : EuclideanSpace ℝ (Fin 2),
      (|x 0 + x 1| + |x 0 - x 1|) / 2 ≤ lpNorm 10 x.ofLp := fun x ↦ by
    rw [abs_add_add_abs_sub_div_two]
    exact max_le (abs_apply_le_lpNorm (by norm_num : (0 : ℝ) < 10) x.ofLp 0)
      (abs_apply_le_lpNorm (by norm_num : (0 : ℝ) < 10) x.ofLp 1)
  have havg_eq : ∫ x : EuclideanSpace ℝ (Fin 2), (|x 0 + x 1| + |x 0 - x 1|) / 2 ∂P =
      2 / Real.sqrt Real.pi := by
    rw [integral_div, integral_add hint_plus hint_minus, hplus, hminus]
    ring
  have hint_le : 2 / Real.sqrt Real.pi ≤ ∫ x : EuclideanSpace ℝ (Fin 2), lpNorm 10 x.ofLp ∂P :=
    havg_eq ▸ integral_mono hint_avg hint_lp hpt_le
  have hlt_pow : ((2 : ℝ) ^ (1 / (10 : ℝ)) * 1) ^ 10 < (2 / Real.sqrt Real.pi) ^ 10 := by
    have hpow_l : ((2 : ℝ) ^ (1 / (10 : ℝ)) * 1) ^ 10 = 2 := by
      rw [mul_one, ← Real.rpow_natCast _ 10, ← Real.rpow_mul zero_le_two,
        show (1 / (10 : ℝ)) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hpow_r : (2 / Real.sqrt Real.pi) ^ 10 = 1024 / Real.pi ^ 5 := by
      rw [div_pow, show (Real.sqrt Real.pi) ^ 10 = ((Real.sqrt Real.pi) ^ 2) ^ 5 by ring,
        Real.sq_sqrt Real.pi_pos.le]
      norm_num
    rw [hpow_l, hpow_r, lt_div_iff₀ (pow_pos Real.pi_pos 5)]
    have hpi5 : Real.pi ^ 5 < (3.15 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
    linarith [hpi5, show (3.15 : ℝ) ^ 5 < 512 by norm_num]
  have hlt : (2 : ℝ) ^ (1 / (10 : ℝ)) * 1 < 2 / Real.sqrt Real.pi :=
    (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 10 ≠ 0)).mp hlt_pow
  exact hlt.trans_le hint_le

end Papers.arxiv_2105_09028
