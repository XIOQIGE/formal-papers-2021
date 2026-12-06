module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Non-asymptotic tails estimations for sums of random vectors having moderate decreasing
   tails", arXiv:2110.03429, https://arxiv.org/abs/2110.03429. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_03429.RandomFieldsChaining
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Section 3 Example 3.1 and Section 4 Central Limit Theorem in $C(Z, \rho)$

This module formalizes Example 3.1 (Hölder-bounded Euclidean domains and exact metric-entropy
exponent threshold) and Section 4 (Central Limit Theorem in $C(Z, \rho)$) from M. R. Formica,
E. Ostrovsky, and L. Sirota, *Non-asymptotic tails estimations for sums of random vectors having
moderate decreasing tails* (`arXiv:2110.03429v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_03429.coveringNumber_le_of_holder_bounded`,
  `Papers.arxiv_2110_03429.le_coveringNumber_of_holder_closedBall`: covering-number upper and
  lower power bounds for Hölder-equivalent pseudo-metrics on Euclidean domains.
- `Papers.arxiv_2110_03429.example_3_1_metricEntropyExpIntegral_lt_top`,
  `Papers.arxiv_2110_03429.example_3_1_repairedEntropyIntegral_lt_top`,
  `Papers.arxiv_2110_03429.example_3_1_metricEntropyExpIntegral_lt_top_iff`,
  `Papers.arxiv_2110_03429.example_3_1_repairedEntropyIntegral_lt_top_iff`: convergence and sharp
  threshold characterizations for Example 3.1.
- `Papers.arxiv_2110_03429.example_3_1_theorem_3_1_repaired`,
  `Papers.arxiv_2110_03429.example_3_1_theorem_3_1_verbatim`: full Theorem 3.1 instantiations
  on bounded Hölder Euclidean domains.
- `Papers.arxiv_2110_03429.uniform_modulus_tail_of_field_gls`,
  `Papers.arxiv_2110_03429.covariance_normedSum_eq`: uniform $L^2$ continuity-modulus tail bound
  and exact covariance preservation for normalized partial sums.
- `Papers.arxiv_2110_03429.section4_clt_in_continuousMap_of_le`,
  `Papers.arxiv_2110_03429.section4_clt_in_continuousMap`,
  `Papers.arxiv_2110_03429.section4_clt_in_continuousMap_of_complete`,
  `Papers.arxiv_2110_03429.section4_clt_in_continuousMap_verbatim`: Section 4 Central Limit
  Theorems in $C(Z, \rho)$ converging in distribution to a centered Gaussian field with the
  covariance of $\eta$.

## Source correspondence

- `main.tex` (`arXiv:2110.03429v1`): Section 3 Example 3.1
  (lines 676–692) and Section 4 Concluding remarks (lines 696–703).
-/

public section

namespace Papers.arxiv_2110_03429

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

section Section3Example3_1

/-- Upper covering-number power bound $N(Z, \rho, \varepsilon) \le C_{10} \varepsilon^{-d/\alpha}$
for any pseudo-metric space `(Z, ρ)` admitting a bounded embedding `φ : Z → ℝ^d` satisfying the
upper Hölder inequality $\rho(z_1, z_2) \le C_9 \|\varphi(z_1) - \varphi(z_2)\|^\alpha$. -/
theorem coveringNumber_le_of_holder_bounded {Z : Type*} [PseudoMetricSpace Z] {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    {C₉ α C : ℝ} (hC₉ : 0 ≤ C₉) (hα : 0 < α) (hC : 0 < C)
    (hhold : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α) :
    ∃ C₁₀ > 0, ∀ ε ∈ Set.Ioc 0 C,
      (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) : ℝ≥0∞) ≤
        ENNReal.ofReal (C₁₀ * ε ^ (-(d : ℝ) / α)) := by
  by_cases hZ : IsEmpty Z
  · refine ⟨1, zero_lt_one, fun ε _ ↦ ?_⟩
    rw [Set.univ_eq_empty_iff.mpr hZ, Metric.coveringNumber_empty, ENat.toENNReal_zero]
    exact bot_le
  have hZ_ne : Nonempty Z := not_isEmpty_iff.mp hZ
  rcases eq_or_lt_of_le hC₉ with rfl | hC₉_pos
  · refine ⟨max 1 (C ^ ((d : ℝ) / α)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun ε hε ↦ ?_⟩
    have hediam : Metric.ediam (Set.univ : Set Z) ≤ (Real.toNNReal ε : ℝ≥0∞) :=
      Metric.ediam_le_of_forall_dist_le fun z₁ _ z₂ _ ↦
        (le_antisymm (by simpa using hhold z₁ z₂) dist_nonneg).le.trans
          (Real.coe_toNNReal ε hε.1.le ▸ hε.1.le)
    have hcov1 : (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) : ℝ≥0∞) ≤ 1 := by
      simpa using ENat.toENNReal_mono (Metric.coveringNumber_le_one_of_ediam_le hediam)
    refine hcov1.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ?_)
    have h1 : 1 ≤ C ^ ((d : ℝ) / α) * ε ^ (-(d : ℝ) / α) := by
      rw [neg_div, Real.rpow_neg hε.1.le, ← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hε.1 _)).mpr
        (Real.rpow_le_rpow hε.1.le hε.2 (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε.1.le _))
  · obtain ⟨R_D, hR_D⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    set R : ℝ := max 1 R_D
    set R_nn : ℝ≥0 := Real.toNNReal R
    have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    have hR_nn : (R_nn : ℝ) = R := Real.coe_toNNReal R hR_pos.le
    have hsubR : Set.range φ ⊆ Metric.closedBall 0 (R_nn : ℝ) :=
      hR_nn ▸ hR_D.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
    set C₁₀ : ℝ := (C ^ (1 / α) + 2 * R * C₉ ^ (1 / α)) ^ d
    refine ⟨C₁₀, pow_pos (by positivity) d, fun ε hε ↦ ?_⟩
    set δ : ℝ := (ε / C₉) ^ (1 / α)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε.1 hC₉_pos) _
    obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
      (r := R_nn) (Real.toNNReal_pos.mpr hδ_pos).ne' hsubR
    rw [finrank_euclideanSpace_fin] at hN_card
    classical
    obtain ⟨z₀⟩ := hZ_ne
    let ψ : EuclideanSpace ℝ (Fin d) → Z := fun y ↦ if hy : y ∈ Set.range φ then hy.choose else z₀
    have hψ_eq : ∀ y ∈ Set.range φ, φ (ψ y) = y := fun y hy ↦ by
      simp only [ψ, hy, ↓reduceDIte]; exact hy.choose_spec
    have hM_cov : Metric.IsCover (Real.toNNReal ε) (Set.univ : Set Z) (N.image ψ : Set Z) :=
      fun z _ ↦ by
        obtain ⟨y, hyN, hy_ed⟩ := hN_cov (Set.mem_range_self z)
        refine ⟨ψ y, Finset.mem_coe.mpr (Finset.mem_image_of_mem ψ hyN), ?_⟩
        change edist z (ψ y) ≤ (Real.toNNReal ε : ℝ≥0∞)
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.1.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hy_dist : ‖φ z - y‖ ≤ δ := by
          have h1 : edist (φ z) y ≤ (Real.toNNReal δ : ℝ≥0∞) := hy_ed
          rwa [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
            Real.coe_toNNReal δ hδ_pos.le, ENNReal.ofReal_le_ofReal_iff hδ_pos.le] at h1
        have hδα : δ ^ α = ε / C₉ := by
          rw [← Real.rpow_mul (div_pos hε.1 hC₉_pos).le, one_div_mul_cancel hα.ne', Real.rpow_one]
        calc dist z (ψ y) ≤ C₉ * ‖φ z - φ (ψ y)‖ ^ α := hhold z (ψ y)
          _ ≤ C₉ * δ ^ α := mul_le_mul_of_nonneg_left (by
              rw [hψ_eq y (hN_sub (Finset.mem_coe.mpr hyN))]
              exact Real.rpow_le_rpow (norm_nonneg _) hy_dist hα.le) hC₉_pos.le
          _ = ε := by rw [hδα, mul_div_cancel₀ ε hC₉_pos.ne']
    have hcov_le_M : (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) : ℝ≥0∞) ≤
        ENNReal.ofReal ((N.image ψ).card : ℝ) := by
      have h1 := hM_cov.coveringNumber_le_encard (Set.subset_univ _)
      rw [Set.encard_coe_eq_coe_finsetCard] at h1
      exact (ENat.toENNReal_mono h1).trans (by simp [ENNReal.ofReal_natCast])
    refine hcov_le_M.trans (ENNReal.ofReal_le_ofReal
      (le_trans (Nat.cast_le.mpr Finset.card_image_le) (hN_card.trans ?_)))
    have hεp : 0 < ε ^ (1 / α) := Real.rpow_pos_of_pos hε.1 _
    have hCp : 0 < C₉ ^ (1 / α) := Real.rpow_pos_of_pos hC₉_pos _
    have hbase_le : 1 + 2 * (R_nn : ℝ) / Real.toNNReal δ ≤
        (C ^ (1 / α) + 2 * R * C₉ ^ (1 / α)) * ε ^ (-(1 / α)) := by
      rw [hR_nn, Real.coe_toNNReal δ hδ_pos.le,
        show δ = ε ^ (1 / α) / C₉ ^ (1 / α) from Real.div_rpow hε.1.le hC₉_pos.le (1 / α),
        Real.rpow_neg hε.1.le,
        show 1 + 2 * R / (ε ^ (1 / α) / C₉ ^ (1 / α)) =
          (ε ^ (1 / α) + 2 * R * C₉ ^ (1 / α)) * (ε ^ (1 / α))⁻¹ by
          field_simp [hεp.ne', hCp.ne']]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.rpow_le_rpow hε.1.le hε.2 (one_div_nonneg.mpr hα.le)])
        (inv_nonneg.mpr hεp.le)
    calc (1 + 2 * (R_nn : ℝ) / Real.toNNReal δ) ^ d
        ≤ ((C ^ (1 / α) + 2 * R * C₉ ^ (1 / α)) * ε ^ (-(1 / α))) ^ d :=
          pow_le_pow_left₀ (by positivity) hbase_le d
      _ = C₁₀ * ε ^ (-(d : ℝ) / α) := by
          rw [mul_pow, ← Real.rpow_natCast (ε ^ (-(1 / α))) d, ← Real.rpow_mul hε.1.le]
          congr 2; ring

/-- Lower covering-number power bound
$c_{10} \varepsilon^{-d/\alpha} \le N(Z, \rho, \varepsilon)$ when
$\varphi(Z) \subseteq \mathbb{R}^d$ contains a nontrivial closed ball and $\rho$ satisfies the
lower Hölder bound $c_9 \|\varphi(z_1) - \varphi(z_2)\|^\alpha \le \rho(z_1, z_2)$. -/
theorem le_coveringNumber_of_holder_closedBall {Z : Type*} [PseudoMetricSpace Z] {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.closedBall x₀ r₀ ⊆ Set.range φ)
    {c₉ α : ℝ} (hc₉ : 0 < c₉) (hα : 0 < α)
    (hhold : ∀ z₁ z₂ : Z, c₉ * ‖φ z₁ - φ z₂‖ ^ α ≤ dist z₁ z₂) :
    ∃ c₁₀ > 0, ∀ ε > 0,
      ENNReal.ofReal (c₁₀ * ε ^ (-(d : ℝ) / α)) ≤
        (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) : ℝ≥0∞) := by
  have hZ_ne : Nonempty Z := let ⟨z₀, _⟩ := hball (Metric.mem_closedBall_self hr₀.le); ⟨z₀⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun ε _ ↦ ?_⟩
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one, ENNReal.ofReal_one]
    exact_mod_cast Order.one_le_iff_pos.mpr (Metric.coveringNumber_pos_iff.mpr Set.univ_nonempty)
  · borelize (EuclideanSpace ℝ (Fin d))
    let μE : Measure (EuclideanSpace ℝ (Fin d)) := Measure.addHaar
    set c₁₀ : ℝ := c₉ ^ ((d : ℝ) / α) * r₀ ^ d
    refine ⟨c₁₀, by positivity, fun ε hε ↦ ?_⟩
    by_cases hcov_top : Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) = ⊤
    · rw [hcov_top, ENat.toENNReal_top]; exact le_top
    obtain ⟨T, -, -, hT_card, hT_cov⟩ := exists_finset_isCover_of_coveringNumber_lt_top
      (Set.univ_nonempty (α := Z)) (lt_top_iff_ne_top.mpr hcov_top)
    set s : ℝ := (ε / c₉) ^ (1 / α)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (div_pos hε hc₉) _
    have hsub : Metric.closedBall x₀ r₀ ⊆ ⋃ t ∈ T, Metric.closedBall (φ t) s := fun y hy ↦ by
      obtain ⟨z, rfl⟩ := hball hy
      obtain ⟨t, htT, hzt⟩ := Set.mem_iUnion₂.mp (hT_cov (Set.mem_univ z))
      refine Set.mem_iUnion₂.mpr ⟨t, htT, Metric.mem_closedBall.mpr ?_⟩
      rw [Metric.mem_closedBall, Real.coe_toNNReal ε hε.le] at hzt
      have hpow_le : ‖φ z - φ t‖ ^ α ≤ ε / c₉ := (le_div_iff₀' hc₉).mpr ((hhold z t).trans hzt)
      rw [dist_eq_norm, show ‖φ z - φ t‖ = (‖φ z - φ t‖ ^ α) ^ (1 / α) by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hα.ne', Real.rpow_one]]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le (by positivity)
    have hvol_le : ENNReal.ofReal (r₀ ^ d) * μE (Metric.ball 0 1) ≤
        (T.card : ℝ≥0∞) * ENNReal.ofReal (s ^ d) * μE (Metric.ball 0 1) := by
      calc ENNReal.ofReal (r₀ ^ d) * μE (Metric.ball 0 1)
          = μE (Metric.closedBall x₀ r₀) := by
            rw [μE.addHaar_closedBall x₀ hr₀.le, finrank_euclideanSpace_fin]
        _ ≤ μE (⋃ t ∈ T, Metric.closedBall (φ t) s) := measure_mono hsub
        _ ≤ ∑ t ∈ T, μE (Metric.closedBall (φ t) s) := measure_biUnion_finset_le _ _
        _ = (T.card : ℝ≥0∞) * ENNReal.ofReal (s ^ d) * μE (Metric.ball 0 1) := by
            simp_rw [μE.addHaar_closedBall _ hs_pos.le, finrank_euclideanSpace_fin]
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hvol_cancel := (ENNReal.mul_le_mul_iff_left
      (Metric.measure_ball_pos μE 0 zero_lt_one).ne' measure_ball_lt_top.ne).mp hvol_le
    have hprod_eq : c₁₀ * ε ^ (-(d : ℝ) / α) * s ^ d = r₀ ^ d := by
      have hsd : s ^ d = ε ^ ((d : ℝ) / α) * c₉ ^ (-(d : ℝ) / α) := by
        dsimp only [s]
        rw [← Real.rpow_natCast ((ε / c₉) ^ (1 / α)) d, ← Real.rpow_mul (div_pos hε hc₉).le,
          Real.div_rpow hε.le hc₉.le, div_eq_mul_inv, ← Real.rpow_neg hc₉.le]
        congr 2 <;> ring
      rw [hsd, show c₁₀ * ε ^ (-(d : ℝ) / α) * (ε ^ ((d : ℝ) / α) * c₉ ^ (-(d : ℝ) / α)) =
          r₀ ^ d * ((c₉ ^ ((d : ℝ) / α) * c₉ ^ (-(d : ℝ) / α)) *
            (ε ^ (-(d : ℝ) / α) * ε ^ ((d : ℝ) / α))) by dsimp only [c₁₀]; ring,
        ← Real.rpow_add hc₉, ← Real.rpow_add hε]
      simp [neg_div]
    have hcard_ge : ENNReal.ofReal (c₁₀ * ε ^ (-(d : ℝ) / α)) ≤ (T.card : ℝ≥0∞) := by
      refine (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr (pow_pos hs_pos d)).ne'
        ENNReal.ofReal_ne_top).mp ?_
      rw [← ENNReal.ofReal_mul (by positivity), hprod_eq]; exact hvol_cancel
    exact hcard_ge.trans_eq (by rw [hT_card, ← ENat.toENNReal_coe, ENat.natCast_toNat hcov_top])

/-- Any set in a pseudometric space with nonempty interior contains a closed ball of positive
radius. -/
theorem exists_closedBall_subset_of_nonempty_interior {E : Type*} [PseudoMetricSpace E]
    {D : Set E} (hD : (interior D).Nonempty) :
    ∃ x₀ : E, ∃ r₀ > 0, Metric.closedBall x₀ r₀ ⊆ D := by
  obtain ⟨x₀, hx₀⟩ := hD
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx₀)
  exact ⟨x₀, r₀, hr₀, hball.trans interior_subset⟩

/-- Unconditional convergence of the power entropic integral
`metricEntropyExpIntegral (Set.univ : Set Z) R ((γ + 1) / β) < ⊤` under boundedness of
`Set.range φ`, the upper Hölder bound, and `(d : ℝ) / α < β / (γ + 1)`. -/
theorem example_3_1_metricEntropyExpIntegral_lt_top {Z : Type*} [PseudoMetricSpace Z] {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    {C₉ α β γ R : ℝ} (hC₉ : 0 ≤ C₉) (hα : 0 < α)
    (hhold : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α)
    (hβ : 0 < β) (hγ : -1 < γ) (hdim : (d : ℝ) / α < β / (γ + 1)) :
    metricEntropyExpIntegral (Set.univ : Set Z) R ((γ + 1) / β) < ⊤ := by
  rw [metricEntropyExpIntegral_def]
  rcases le_or_gt R 0 with hR | hR
  · simp [Set.Ioc_eq_empty_of_le hR]
  · obtain ⟨C₁₀, hC₁₀, hcov⟩ := coveringNumber_le_of_holder_bounded φ hbdd hC₉ hα hR hhold
    set q : ℝ := (γ + 1) / β
    have hq : 0 < q := div_pos (by linarith) hβ
    have hr : -1 < -(d : ℝ) / α * q := by
      have h1 : (d : ℝ) / α * q < 1 := by
        dsimp only [q]; rw [mul_div_assoc', div_lt_one hβ]
        exact (lt_div_iff₀ (by linarith : 0 < γ + 1)).mp hdim
      rw [neg_div]; linarith
    have hpt : ∀ ε ∈ Set.Ioc 0 R,
        (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) : ℝ≥0∞) ^ q ≤
          ENNReal.ofReal (C₁₀ ^ q * ε ^ (-(d : ℝ) / α * q)) := fun ε hε ↦
      (ENNReal.rpow_le_rpow (hcov ε hε) hq.le).trans_eq <| by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₁₀.le (Real.rpow_nonneg hε.1.le _)) hq.le,
          Real.mul_rpow hC₁₀.le (Real.rpow_nonneg hε.1.le _), ← Real.rpow_mul hε.1.le]
    have hint : IntegrableOn (fun ε : ℝ ↦ C₁₀ ^ q * ε ^ (-(d : ℝ) / α * q)) (Set.Ioc 0 R)
        volume := ((intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := R)).1).const_mul _
    refine (setLIntegral_mono' measurableSet_Ioc hpt).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
      fun ε hε ↦ mul_nonneg (Real.rpow_nonneg hC₁₀.le _) (Real.rpow_nonneg hε.1.le _))]
    exact ENNReal.ofReal_lt_top

private lemma coveringNumber_term_le {Z : Type*} [PseudoMetricSpace Z] {ε β q M : ℝ}
    (hβ : 0 < β) (hq : 0 ≤ q) {N_bd : ℝ} (hN_bd : 0 ≤ N_bd)
    (hcov : (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) : ℝ≥0∞) ≤
      ENNReal.ofReal N_bd)
    (hprod : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ N_bd →
      (n : ℝ) ^ (1 / β) * (1 + Real.log (n : ℝ)) ^ q ≤ M) :
    (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) : ℝ≥0∞) ^ (1 / β) *
      (1 + ENNReal.ofReal (Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z)).toNat : ℝ))) ^ q ≤
      ENNReal.ofReal M := by
  have hlt_top : Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) ≠ ⊤ := fun ht ↦ by
    rw [ht, ENat.toENNReal_top] at hcov; exact ENNReal.ofReal_ne_top (top_unique hcov)
  cases hc : Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) with
  | top => exact (hlt_top hc).elim
  | coe n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ENNReal.zero_rpow_of_pos (inv_pos.mpr hβ)]
    · have hn_le : (n : ℝ) ≤ N_bd := by
        rw [hc, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast n] at hcov
        exact (ENNReal.ofReal_le_ofReal_iff hN_bd).mp hcov
      have h1_le : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog_nn : 0 ≤ 1 + Real.log (n : ℝ) := by linarith [Real.log_nonneg h1_le]
      rw [ENat.toNat_natCast, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast n,
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by positivity), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (Real.log_nonneg h1_le),
        ENNReal.ofReal_rpow_of_nonneg hlog_nn hq,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact ENNReal.ofReal_le_ofReal (hprod n hn hn_le)

/-- Unconditional convergence of the repaired entropic integral
`repairedEntropyIntegral (Set.univ : Set Z) R β γ < ⊤` under boundedness of `Set.range φ`,
the upper Hölder bound, and `(d : ℝ) / α < β` (valid for all $\gamma > -1$). -/
theorem example_3_1_repairedEntropyIntegral_lt_top {Z : Type*} [PseudoMetricSpace Z] {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    {C₉ α β γ R : ℝ} (hC₉ : 0 ≤ C₉) (hα : 0 < α)
    (hhold : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α)
    (hβ : 2 < β) (hγ : -1 < γ) (hdim : (d : ℝ) / α < β) :
    repairedEntropyIntegral (Set.univ : Set Z) R β γ < ⊤ := by
  rw [repairedEntropyIntegral_def]
  rcases le_or_gt R 0 with hR | hR
  · simp [Set.Ioc_eq_empty_of_le hR]
  · obtain ⟨C₁₀, hC₁₀, hcov⟩ := coveringNumber_le_of_holder_bounded φ hbdd hC₉ hα hR hhold
    have hβ_pos : 0 < β := by linarith
    set q : ℝ := (γ + 2) / β
    have hq_pos : 0 < q := div_pos (by linarith) hβ_pos
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · set M : ℝ := C₁₀ ^ (1 / β) * (1 + Real.log (max 1 C₁₀)) ^ q
      have hpt : ∀ ε ∈ Set.Ioc 0 R, _ ≤ ENNReal.ofReal M := fun ε hε ↦
        coveringNumber_term_le hβ_pos hq_pos.le hC₁₀.le (by simpa using hcov ε hε)
          fun n hn hn_le ↦ by
            have hlog_nn : 0 ≤ 1 + Real.log (n : ℝ) := by
              linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
            have hlog_le := Real.log_le_log (Nat.cast_pos.mpr hn) (hn_le.trans (le_max_right 1 C₁₀))
            exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by positivity))
              (Real.rpow_le_rpow hlog_nn (by linarith) hq_pos.le)
              (Real.rpow_nonneg hlog_nn _) (Real.rpow_nonneg hC₁₀.le _)
      exact (setLIntegral_mono' measurableSet_Ioc hpt).trans_lt <| by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioc])
    · have hd_pos : (0 : ℝ) < (d : ℝ) / α := div_pos (Nat.cast_pos.mpr hd) hα
      have hlt : (d : ℝ) / (α * β) < 1 := by rw [← div_div, div_lt_one hβ_pos]; exact hdim
      set η : ℝ := (1 - (d : ℝ) / (α * β)) / 2
      have hη_pos : 0 < η := by dsimp only [η]; linarith
      set a : ℝ := η / ((d : ℝ) / α * q)
      have ha_pos : 0 < a := div_pos hη_pos (mul_pos hd_pos hq_pos)
      set K₁ : ℝ := max 1 C₁₀ * max 1 (R ^ ((d : ℝ) / α))
      have hK₁_ge1 : 1 ≤ K₁ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
      set K₂ : ℝ := C₁₀ ^ (1 / β) * (1 + 1 / a) ^ q * K₁ ^ (a * q)
      set r : ℝ := -((d : ℝ) / (α * β) + η)
      have haq_eq : (d : ℝ) / α * (a * q) = η := by
        dsimp only [a]; field_simp [hd_pos.ne', hq_pos.ne']
      have hpt : ∀ ε ∈ Set.Ioc 0 R, _ ≤ ENNReal.ofReal (K₂ * ε ^ r) := fun ε hε ↦
        coveringNumber_term_le hβ_pos hq_pos.le (mul_nonneg hC₁₀.le (Real.rpow_nonneg hε.1.le _))
          (hcov ε hε) fun n hn hn_le ↦ by
            set y : ℝ := K₁ * ε ^ (-(d : ℝ) / α)
            have hy_ge1 : 1 ≤ y := by
              have h1_le : 1 ≤ R ^ ((d : ℝ) / α) * ε ^ (-(d : ℝ) / α) := by
                rw [neg_div, Real.rpow_neg hε.1.le, ← div_eq_mul_inv]
                exact (one_le_div (Real.rpow_pos_of_pos hε.1 _)).mpr
                  (Real.rpow_le_rpow hε.1.le hε.2 (by positivity))
              exact h1_le.trans (mul_le_mul_of_nonneg_right ((le_max_right (1 : ℝ) _).trans
                (le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _)) (le_max_left _ _)))
                (Real.rpow_nonneg hε.1.le _))
            have hn_le_y : (n : ℝ) ≤ y := hn_le.trans (mul_le_mul_of_nonneg_right
              ((le_max_right (1 : ℝ) C₁₀).trans (le_mul_of_one_le_right (by positivity)
                (le_max_left _ _))) (Real.rpow_nonneg hε.1.le _))
            have h1log_nn : 0 ≤ 1 + Real.log (n : ℝ) := by
              linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
            have hsum_le : 1 + Real.log (n : ℝ) ≤ (1 + 1 / a) * y ^ a := by
              have h1ya : 1 ≤ y ^ a := Real.one_le_rpow hy_ge1 ha_pos.le
              have hlog := (Real.log_le_log (Nat.cast_pos.mpr hn) hn_le_y).trans
                (Real.log_le_rpow_div (zero_le_one.trans hy_ge1) ha_pos)
              linarith [show y ^ a + y ^ a / a = (1 + 1 / a) * y ^ a by ring]
            have hpow_q : (1 + Real.log (n : ℝ)) ^ q ≤
                ((1 + 1 / a) ^ q * K₁ ^ (a * q)) * ε ^ (-η) := by
              refine (Real.rpow_le_rpow h1log_nn hsum_le hq_pos.le).trans_eq ?_
              rw [Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul (zero_le_one.trans hy_ge1),
                Real.mul_rpow (zero_le_one.trans hK₁_ge1) (Real.rpow_nonneg hε.1.le _),
                ← Real.rpow_mul hε.1.le, neg_div, neg_mul, haq_eq]; ring
            have hn_pow : (n : ℝ) ^ (1 / β) ≤ C₁₀ ^ (1 / β) * ε ^ (-((d : ℝ) / (α * β))) := by
              refine (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by positivity)).trans_eq ?_
              rw [Real.mul_rpow hC₁₀.le (Real.rpow_nonneg hε.1.le _), ← Real.rpow_mul hε.1.le]
              congr 2; ring
            calc (n : ℝ) ^ (1 / β) * (1 + Real.log (n : ℝ)) ^ q
                ≤ (C₁₀ ^ (1 / β) * ε ^ (-((d : ℝ) / (α * β)))) *
                    (((1 + 1 / a) ^ q * K₁ ^ (a * q)) * ε ^ (-η)) :=
                  mul_le_mul hn_pow hpow_q (Real.rpow_nonneg h1log_nn _)
                    (mul_nonneg (Real.rpow_nonneg hC₁₀.le _) (Real.rpow_nonneg hε.1.le _))
              _ = K₂ * (ε ^ (-((d : ℝ) / (α * β))) * ε ^ (-η)) := by dsimp only [K₂]; ring
              _ = K₂ * ε ^ r := by rw [← Real.rpow_add hε.1]; congr 2; dsimp only [r]; ring
      have hint : IntegrableOn (fun ε : ℝ ↦ K₂ * ε ^ r) (Set.Ioc 0 R) volume :=
        ((intervalIntegral.intervalIntegrable_rpow' (by dsimp only [r, η]; linarith)
          (a := 0) (b := R)).1).const_mul _
      refine (setLIntegral_mono' measurableSet_Ioc hpt).trans_lt ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioc).mono
        fun ε hε ↦ mul_nonneg (by positivity) (Real.rpow_nonneg hε.1.le _))]
      exact ENNReal.ofReal_lt_top

private lemma metricEntropyExpIntegral_lt_top_imp_dim {Z : Type*} [PseudoMetricSpace Z] {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.closedBall x₀ r₀ ⊆ Set.range φ)
    {c₉ α p R : ℝ} (hc₉ : 0 < c₉) (hα : 0 < α) (hp : 0 < p) (hR : 0 < R)
    (hhold : ∀ z₁ z₂ : Z, c₉ * ‖φ z₁ - φ z₂‖ ^ α ≤ dist z₁ z₂)
    (hfin : metricEntropyExpIntegral (Set.univ : Set Z) R p < ⊤) :
    (d : ℝ) / α * p < 1 := by
  obtain ⟨c₁₀, hc₁₀, hcov⟩ := le_coveringNumber_of_holder_closedBall φ hr₀ hball hc₉ hα hhold
  have hpt : ∀ ε ∈ Set.Ioo 0 R, ENNReal.ofReal (c₁₀ ^ p * ε ^ (-(d : ℝ) / α * p)) ≤
      (Metric.coveringNumber (Real.toNNReal ε) (Set.univ : Set Z) : ℝ≥0∞) ^ p := fun ε hε ↦ by
    rw [Real.rpow_mul hε.1.le, ← Real.mul_rpow hc₁₀.le (Real.rpow_nonneg hε.1.le _),
      ← ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg hc₁₀.le (Real.rpow_nonneg hε.1.le _)) hp.le]
    exact ENNReal.rpow_le_rpow (hcov ε hε.1) hp.le
  have hlin_lt : ENNReal.ofReal (c₁₀ ^ p) *
      ∫⁻ ε in Set.Ioo 0 R, ENNReal.ofReal (ε ^ (-(d : ℝ) / α * p)) < ⊤ := by
    calc ENNReal.ofReal (c₁₀ ^ p) *
          ∫⁻ ε in Set.Ioo 0 R, ENNReal.ofReal (ε ^ (-(d : ℝ) / α * p))
        = ∫⁻ ε in Set.Ioo 0 R, ENNReal.ofReal (c₁₀ ^ p * ε ^ (-(d : ℝ) / α * p)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact setLIntegral_congr_fun measurableSet_Ioo fun ε _ ↦ by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc₁₀.le _)]
      _ ≤ metricEntropyExpIntegral (Set.univ : Set Z) R p :=
          (setLIntegral_mono' measurableSet_Ioo hpt).trans
            (lintegral_mono_set Set.Ioo_subset_Ioc_self)
      _ < ⊤ := hfin
  have hlin_rpow_lt : ∫⁻ ε in Set.Ioo 0 R, ENNReal.ofReal (ε ^ (-(d : ℝ) / α * p)) < ⊤ := by
    rcases ENNReal.mul_lt_top_iff.mp hlin_lt with ⟨_, h2⟩ | h0 | h0
    · exact h2
    · exact ((ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc₁₀ _)).ne' h0).elim
    · simp [h0]
  have hint : IntegrableOn (fun ε : ℝ ↦ ε ^ (-(d : ℝ) / α * p)) (Set.Ioo 0 R) volume := by
    have hcont : ContinuousOn (fun ε : ℝ ↦ ε ^ (-(d : ℝ) / α * p)) (Set.Ioo 0 R) :=
      fun ε (hε : ε ∈ Set.Ioo 0 R) ↦
        (ContinuousAt.rpow_const continuousAt_id (Or.inl hε.1.ne')).continuousWithinAt
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [HasFiniteIntegral]
    refine (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun ε hε ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hε.1.le _)])).trans_lt hlin_rpow_lt
  have hpow_gt := (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mp hint
  rw [neg_div] at hpow_gt; linarith

private lemma metricEntropyExpIntegral_le_repairedEntropyIntegral {Z : Type*} [PseudoMetricSpace Z]
    (S : Set Z) (R β γ : ℝ) (hβ : 2 < β) (hγ : -1 < γ) :
    metricEntropyExpIntegral S R (1 / β) ≤ repairedEntropyIntegral S R β γ := by
  rw [metricEntropyExpIntegral_def, repairedEntropyIntegral_def]
  have hq : 0 ≤ (γ + 2) / β := div_nonneg (by linarith) (by linarith)
  refine lintegral_mono fun ε ↦ ?_
  cases hc : Metric.coveringNumber (Real.toNNReal ε) S with
  | top => simp
  | coe n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ENNReal.zero_rpow_of_pos (inv_pos.mpr (by linarith : 0 < β))]
    · have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have h1_le : (1 : ℝ≥0∞) ≤ (1 + ENNReal.ofReal (Real.log (n : ℝ))) ^ ((γ + 2) / β) := by
        simpa [ENNReal.one_rpow] using ENNReal.rpow_le_rpow (le_self_add : (1 : ℝ≥0∞) ≤ _) hq
      simpa using le_mul_of_one_le_right' h1_le

/-- Exact threshold characterization for the paper's power entropic integral in Example 3.1:
when `φ(Z) ⊆ ℝ^d` is bounded, contains a nontrivial closed ball, and `ρ` is two-sided
$\alpha$-Hölder equivalent to the Euclidean norm,
`metricEntropyExpIntegral (Set.univ : Set Z) R ((γ + 1) / β) < ⊤ ↔ (d : ℝ) / α < β / (γ + 1)`.
-/
theorem example_3_1_metricEntropyExpIntegral_lt_top_iff {Z : Type*} [PseudoMetricSpace Z] {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : Metric.closedBall x₀ r₀ ⊆ Set.range φ)
    {c₉ C₉ α β γ R : ℝ} (hc₉ : 0 < c₉) (hC₉ : 0 ≤ C₉) (hα : 0 < α)
    (hlower : ∀ z₁ z₂ : Z, c₉ * ‖φ z₁ - φ z₂‖ ^ α ≤ dist z₁ z₂)
    (hupper : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α)
    (hβ : 0 < β) (hγ : -1 < γ) (hR : 0 < R) :
    metricEntropyExpIntegral (Set.univ : Set Z) R ((γ + 1) / β) < ⊤ ↔
      (d : ℝ) / α < β / (γ + 1) := by
  refine ⟨fun hfin ↦ ?_,
    fun hdim ↦ example_3_1_metricEntropyExpIntegral_lt_top φ hbdd hC₉ hα hupper hβ hγ hdim⟩
  have h1 := metricEntropyExpIntegral_lt_top_imp_dim φ hr₀ hball hc₉ hα
    (div_pos (by linarith) hβ) hR hlower hfin
  rw [lt_div_iff₀ (by linarith : 0 < γ + 1)]
  calc (d : ℝ) / α * (γ + 1) = (d : ℝ) / α * ((γ + 1) / β) * β := by field_simp [hβ.ne']
    _ < 1 * β := mul_lt_mul_of_pos_right h1 hβ
    _ = β := one_mul β

/-- Interior-based variant of `example_3_1_metricEntropyExpIntegral_lt_top_iff`. -/
theorem example_3_1_metricEntropyExpIntegral_lt_top_iff_of_interior
    {Z : Type*} [PseudoMetricSpace Z] {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    (hint : (interior (Set.range φ)).Nonempty)
    {c₉ C₉ α β γ R : ℝ} (hc₉ : 0 < c₉) (hC₉ : 0 ≤ C₉) (hα : 0 < α)
    (hlower : ∀ z₁ z₂ : Z, c₉ * ‖φ z₁ - φ z₂‖ ^ α ≤ dist z₁ z₂)
    (hupper : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α)
    (hβ : 0 < β) (hγ : -1 < γ) (hR : 0 < R) :
    metricEntropyExpIntegral (Set.univ : Set Z) R ((γ + 1) / β) < ⊤ ↔
      (d : ℝ) / α < β / (γ + 1) := by
  obtain ⟨x₀, r₀, hr₀, hball⟩ := exists_closedBall_subset_of_nonempty_interior hint
  exact example_3_1_metricEntropyExpIntegral_lt_top_iff φ hbdd hr₀ hball hc₉ hC₉ hα hlower
    hupper hβ hγ hR

/-- Exact threshold characterization for the repaired entropic integral in Example 3.1:
for all $\beta > 2$ and $\gamma > -1$,
`repairedEntropyIntegral (Set.univ : Set Z) R β γ < ⊤ ↔ (d : ℝ) / α < β`. -/
theorem example_3_1_repairedEntropyIntegral_lt_top_iff {Z : Type*} [PseudoMetricSpace Z] {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : Metric.closedBall x₀ r₀ ⊆ Set.range φ)
    {c₉ C₉ α β γ R : ℝ} (hc₉ : 0 < c₉) (hC₉ : 0 ≤ C₉) (hα : 0 < α)
    (hlower : ∀ z₁ z₂ : Z, c₉ * ‖φ z₁ - φ z₂‖ ^ α ≤ dist z₁ z₂)
    (hupper : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α)
    (hβ : 2 < β) (hγ : -1 < γ) (hR : 0 < R) :
    repairedEntropyIntegral (Set.univ : Set Z) R β γ < ⊤ ↔ (d : ℝ) / α < β := by
  refine ⟨fun hfin ↦ ?_,
    fun hdim ↦ example_3_1_repairedEntropyIntegral_lt_top φ hbdd hC₉ hα hupper hβ hγ hdim⟩
  have hβ_pos : 0 < β := by linarith
  have h1 := metricEntropyExpIntegral_lt_top_imp_dim φ hr₀ hball hc₉ hα (one_div_pos.mpr hβ_pos)
    hR hlower ((metricEntropyExpIntegral_le_repairedEntropyIntegral Set.univ R β γ hβ hγ).trans_lt
      hfin)
  calc (d : ℝ) / α = (d : ℝ) / α * (1 / β) * β := by field_simp [hβ_pos.ne']
    _ < 1 * β := mul_lt_mul_of_pos_right h1 hβ_pos
    _ = β := one_mul β

/-- Interior-based variant of `example_3_1_repairedEntropyIntegral_lt_top_iff`. -/
theorem example_3_1_repairedEntropyIntegral_lt_top_iff_of_interior
    {Z : Type*} [PseudoMetricSpace Z] {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    (hint : (interior (Set.range φ)).Nonempty)
    {c₉ C₉ α β γ R : ℝ} (hc₉ : 0 < c₉) (hC₉ : 0 ≤ C₉) (hα : 0 < α)
    (hlower : ∀ z₁ z₂ : Z, c₉ * ‖φ z₁ - φ z₂‖ ^ α ≤ dist z₁ z₂)
    (hupper : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α)
    (hβ : 2 < β) (hγ : -1 < γ) (hR : 0 < R) :
    repairedEntropyIntegral (Set.univ : Set Z) R β γ < ⊤ ↔ (d : ℝ) / α < β := by
  obtain ⟨x₀, r₀, hr₀, hball⟩ := exists_closedBall_subset_of_nonempty_interior hint
  exact example_3_1_repairedEntropyIntegral_lt_top_iff φ hbdd hr₀ hball hc₉ hC₉ hα hlower
    hupper hβ hγ hR

/-- Example 3.1 instantiation of repaired Theorem 3.1 (when `naturalPseudoDist ≤ dist` and
`0 < C₅`) for $\gamma > -1$ and $\beta > d / \alpha$. -/
theorem example_3_1_theorem_3_1_repaired_of_le {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ} {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    {C₉ α β γ C₅ : ℝ} (hC₉ : 0 ≤ C₉) (hα : 0 < α)
    (hhold : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α)
    (hβ : 2 < β) (hγ : -1 < γ) (hC₅ : 0 < C₅) (hdim : (d : ℝ) / α < β)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, naturalPseudoDist μ η β γ V z₁ z₂ ≤ dist z₁ z₂) :
    TotallyBounded (Set.univ : Set Z) ∧
    (∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω)) ∧
    (∀ n ≥ 1, ∀ᵐ ω ∂μ, Continuous (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω)) ∧
    (∃ C₇ > 0, ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun z : Z ↦ |normedSum (fun i ω ↦ η_seq i z ω) n ω|)) ∧
      ∫ ω, (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) ^ p ∂μ ≤
        C₇ * thetaProfile β γ V p ∧
      MemLp (fun ω ↦ ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) (ENNReal.ofReal p) μ) ∧
    (∃ C₆ > 0, ∀ u ≥ Real.exp 1,
      (⨆ (n : ℕ) (_ : 1 ≤ n),
        μ.real {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|}) ≤
        C₆ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u)) :=
  theorem_3_1_repaired_of_le hβ hγ hC₅ hV_sv hV_cont hV_pos hη_meas hη_seq_meas
    hη_sep hη_seq_sep h_indep h_ident h_cent h_gls hdist
    (example_3_1_repairedEntropyIntegral_lt_top φ hbdd hC₉ hα hhold hβ hγ hdim)

/-- Example 3.1 instantiation of repaired Theorem 3.1 on `(Z, ρ)` (`0 ≤ C₅`) for $\gamma > -1$
and $\beta > d / \alpha$. -/
theorem example_3_1_theorem_3_1_repaired {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ} {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    {C₉ α β γ C₅ : ℝ} (hC₉ : 0 ≤ C₉) (hα : 0 < α)
    (hhold : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α)
    (hβ : 2 < β) (hγ : -1 < γ) (hC₅ : 0 ≤ C₅) (hdim : (d : ℝ) / α < β)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, dist z₁ z₂ = naturalPseudoDist μ η β γ V z₁ z₂) :
    TotallyBounded (Set.univ : Set Z) ∧
    (∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω)) ∧
    (∀ n ≥ 1, ∀ᵐ ω ∂μ, Continuous (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω)) ∧
    (∃ C₇ > 0, ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun z : Z ↦ |normedSum (fun i ω ↦ η_seq i z ω) n ω|)) ∧
      ∫ ω, (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) ^ p ∂μ ≤
        C₇ * thetaProfile β γ V p ∧
      MemLp (fun ω ↦ ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) (ENNReal.ofReal p) μ) ∧
    (∃ C₆ > 0, ∀ u ≥ Real.exp 1,
      (⨆ (n : ℕ) (_ : 1 ≤ n),
        μ.real {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|}) ≤
        C₆ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u)) :=
  theorem_3_1_repaired hβ hγ hC₅ hV_sv hV_cont hV_pos hη_meas hη_seq_meas
    hη_sep hη_seq_sep h_indep h_ident h_cent h_gls hdist
    (example_3_1_repairedEntropyIntegral_lt_top φ hbdd hC₉ hα hhold hβ hγ hdim)

/-- Example 3.1 instantiation of verbatim Theorem 3.1 (when `naturalPseudoDist ≤ dist` and
`0 < C₅`) for $\gamma > 0$ and $\beta / (\gamma + 1) > d / \alpha$. -/
theorem example_3_1_theorem_3_1_verbatim_of_le {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ} {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    {C₉ α β γ C₅ : ℝ} (hC₉ : 0 ≤ C₉) (hα : 0 < α)
    (hhold : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α)
    (hβ : 2 < β) (hγ : 0 < γ) (hC₅ : 0 < C₅) (hdim : (d : ℝ) / α < β / (γ + 1))
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, naturalPseudoDist μ η β γ V z₁ z₂ ≤ dist z₁ z₂) :
    TotallyBounded (Set.univ : Set Z) ∧
    (∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω)) ∧
    (∀ n ≥ 1, ∀ᵐ ω ∂μ, Continuous (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω)) ∧
    (∃ C₇ > 0, ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun z : Z ↦ |normedSum (fun i ω ↦ η_seq i z ω) n ω|)) ∧
      ∫ ω, (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) ^ p ∂μ ≤
        C₇ * thetaProfile β γ V p ∧
      MemLp (fun ω ↦ ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) (ENNReal.ofReal p) μ) ∧
    (∃ C₆ > 0, ∀ u ≥ Real.exp 1,
      (⨆ (n : ℕ) (_ : 1 ≤ n),
        μ.real {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|}) ≤
        C₆ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u)) :=
  theorem_3_1_verbatim_of_le hβ hγ hC₅ hV_sv hV_cont hV_pos hη_meas hη_seq_meas
    hη_sep hη_seq_sep h_indep h_ident h_cent h_gls hdist
    (example_3_1_metricEntropyExpIntegral_lt_top φ hbdd hC₉ hα hhold
      (by linarith : 0 < β) (by linarith : -1 < γ) hdim)

/-- Example 3.1 instantiation of verbatim Theorem 3.1 on `(Z, ρ)` (`0 ≤ C₅`) for $\gamma > 0$
and $\beta / (\gamma + 1) > d / \alpha$. -/
theorem example_3_1_theorem_3_1_verbatim {Z Ω : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ} {d : ℕ}
    (φ : Z → EuclideanSpace ℝ (Fin d)) (hbdd : Bornology.IsBounded (Set.range φ))
    {C₉ α β γ C₅ : ℝ} (hC₉ : 0 ≤ C₉) (hα : 0 < α)
    (hhold : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ C₉ * ‖φ z₁ - φ z₂‖ ^ α)
    (hβ : 2 < β) (hγ : 0 < γ) (hC₅ : 0 ≤ C₅) (hdim : (d : ℝ) / α < β / (γ + 1))
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, dist z₁ z₂ = naturalPseudoDist μ η β γ V z₁ z₂) :
    TotallyBounded (Set.univ : Set Z) ∧
    (∀ᵐ ω ∂μ, Continuous (fun z ↦ η z ω)) ∧
    (∀ n ≥ 1, ∀ᵐ ω ∂μ, Continuous (fun z ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω)) ∧
    (∃ C₇ > 0, ∀ n ≥ 1, ∀ p ∈ Set.Ico (2 : ℝ) β,
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun z : Z ↦ |normedSum (fun i ω ↦ η_seq i z ω) n ω|)) ∧
      ∫ ω, (⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) ^ p ∂μ ≤
        C₇ * thetaProfile β γ V p ∧
      MemLp (fun ω ↦ ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|) (ENNReal.ofReal p) μ) ∧
    (∃ C₆ > 0, ∀ u ≥ Real.exp 1,
      (⨆ (n : ℕ) (_ : 1 ≤ n),
        μ.real {ω | u < ⨆ z : Z, |normedSum (fun i ω ↦ η_seq i z ω) n ω|}) ≤
        C₆ * u ^ (-β) * (Real.log u) ^ (γ + 1) * V (Real.log u)) :=
  theorem_3_1_verbatim hβ hγ hC₅ hV_sv hV_cont hV_pos hη_meas hη_seq_meas
    hη_sep hη_seq_sep h_indep h_ident h_cent h_gls hdist
    (example_3_1_metricEntropyExpIntegral_lt_top φ hbdd hC₉ hα hhold
      (by linarith : 0 < β) (by linarith : -1 < γ) hdim)

end Section3Example3_1

section Section4CLT

private lemma exists_pos_ofReal_le (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε := by
  rcases eq_or_ne ε ⊤ with rfl | htop
  · exact ⟨1, zero_lt_one, le_top⟩
  · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩

private lemma eLpNorm_finset_sup'_abs_two {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Measurable (g i)) :
    (∫⁻ ω, (ENNReal.ofReal (s.sup' hs fun i ↦ |g i ω|)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      eLpNorm (fun ω ↦ s.sup' hs fun i ↦ |g i ω|) (ENNReal.ofReal 2) μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top
      (measurable_finset_sup'_abs hs hg).aestronglyMeasurable,
    ENNReal.toReal_ofReal zero_le_two]
  congr 1; refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal (Finset.le_sup'_of_le (f := fun i ↦ |g i ω|) hs.choose_spec
    (abs_nonneg _))]

private lemma markov_lintegral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ≥0∞} (hW : Measurable W) {t M ε₀ : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) (hε₀ : 0 < ε₀) (hbd : M ≤ t * Real.sqrt ε₀)
    (hL2 : (∫⁻ ω, (W ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal M) :
    μ {ω | ENNReal.ofReal t ≤ W ω} ≤ ENNReal.ofReal ε₀ := by
  have hsub : {ω | ENNReal.ofReal t ≤ W ω} ⊆ {ω | ENNReal.ofReal (t ^ 2) ≤ (W ω) ^ (2 : ℝ)} :=
    fun ω hω ↦ by
      have h1 := ENNReal.rpow_le_rpow hω zero_le_two
      rwa [ENNReal.ofReal_rpow_of_nonneg ht.le zero_le_two, Real.rpow_two] at h1
  have hlint : ∫⁻ ω, (W ω) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (M ^ 2) := by
    have hpow := ENNReal.rpow_le_rpow hL2 zero_le_two
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hM zero_le_two, Real.rpow_two] at hpow
  have hle_mul : ENNReal.ofReal (t ^ 2) * μ {ω | ENNReal.ofReal t ≤ W ω} ≤
      ENNReal.ofReal (t ^ 2) * ENNReal.ofReal ε₀ := by
    refine ((mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans
      (mul_meas_ge_le_lintegral₀ (μ := μ) (hW.pow_const (2 : ℝ)).aemeasurable
        (ENNReal.ofReal (t ^ 2)))).trans (hlint.trans ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg t)]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hM hbd 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hε₀.le]))
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht)).ne'
    ENNReal.ofReal_ne_top).mp hle_mul

private lemma covariance_identDistrib_eval {Z Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ₁ ξ₂ : Ω → Z → ℝ} (hid : IdentDistrib ξ₁ ξ₂ μ μ) (z₁ z₂ : Z) :
    cov[fun ω ↦ ξ₁ ω z₁, fun ω ↦ ξ₁ ω z₂; μ] =
      cov[fun ω ↦ ξ₂ ω z₁, fun ω ↦ ξ₂ ω z₂; μ] := by
  rw [← covariance_map_fun (measurable_pi_apply z₁).aestronglyMeasurable
      (measurable_pi_apply z₂).aestronglyMeasurable hid.aemeasurable_fst,
    hid.map_eq, covariance_map_fun (measurable_pi_apply z₁).aestronglyMeasurable
      (measurable_pi_apply z₂).aestronglyMeasurable hid.aemeasurable_snd]

private lemma ae_zero_of_gls_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β γ : ℝ} (hβ : 2 < β) (hγ : -1 < γ) {V : ℝ → ℝ}
    (hV_pos : ∀ y > 0, 0 < V y) {X : Ω → ℝ}
    (hgls : grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) X μ = 0) :
    X =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
  have hψ2 : 0 < naturalGenFun β γ V 2 := naturalGenFun_pos_of_gt_neg_one hγ hV_pos hβ
  have hL2 : eLpNorm X (ENNReal.ofReal 2) μ = 0 := nonpos_iff_eq_zero.mp <|
    (eLpNorm_le_mul_grandLebesgueIntervalENorm (X := X) (μ := μ) le_rfl
      (EReal.coe_lt_coe_iff.mpr hβ) hψ2).trans_eq (by rw [hgls, mul_zero])
  exact (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr zero_lt_two).ne').mp hL2

private lemma isGaussianProcess_eval_of_map_evalFinset {Z : Type*} [TopologicalSpace Z]
    (P : Measure C(Z, ℝ)) (hG : ∀ I : Finset Z, IsGaussian (P.map (ContinuousMap.evalFinset I))) :
    ProbabilityTheory.IsGaussianProcess (fun (z : Z) (f : C(Z, ℝ)) ↦ f z) P := ⟨fun I ↦ by
  have hres : (fun f : C(Z, ℝ) ↦ I.restrict (fun z ↦ f z)) = ContinuousMap.evalFinset I :=
    funext fun f ↦ funext fun i ↦ (ContinuousMap.evalFinset_apply I f i).symm
  refine ⟨by rw [hres]; exact (ContinuousMap.measurable_evalFinset I).aemeasurable, ?_⟩
  change IsGaussian (P.map (fun f : C(Z, ℝ) ↦ I.restrict (fun z ↦ f z)))
  rw [hres]; exact hG I⟩

/-- Uniform modulus-of-continuity tail bound in probability for continuous realizations of the
normalized partial sums `Y_n(z) = n^(-1/2) ∑_{i=0}^{n-1} η_i(z)` under Theorem 3.1 hypotheses. -/
theorem uniform_modulus_tail_of_field_gls {Z Ω : Type*} [PseudoMetricSpace Z] [Nonempty Z]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ} {Y_cont : ℕ → Ω → C(Z, ℝ)}
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : -1 < γ) (hC₅ : 0 < C₅)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, naturalPseudoDist μ η β γ V z₁ z₂ ≤ dist z₁ z₂)
    (h_ent : repairedEntropyIntegral (Set.univ : Set Z) C₅ β γ < ⊤)
    (hY_aemeas : ∀ n, AEMeasurable (Y_cont n) μ)
    (hY_eq : ∀ n z, (fun ω ↦ Y_cont n ω z) =ᵐ[μ]
      fun ω ↦ normedSum (fun i ω ↦ η_seq i z ω) (n + 1) ω) :
    ∀ η_mod > 0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ n : ℕ,
      (μ.map (Y_cont n))
        {γ_f : C(Z, ℝ) | ∃ s t : Z, dist s t < δ ∧ η_mod ≤ dist (γ_f s) (γ_f t)} ≤ ε := by
  classical
  intro η_mod hη_mod ε hε
  let K_ψ : ℝ := naturalGenFunTiltConst β γ V
  let C₈ : ℝ := rosenthalFieldConst β
  have hK_pos : 0 < K_ψ := naturalGenFunTiltConst_pos β γ V
  have hC₈_pos : 0 < C₈ := rosenthalFieldConst_pos β
  have hψ2_pos : 0 < naturalGenFun β γ V 2 := naturalGenFun_pos_of_gt_neg_one hγ hV_pos hβ
  let r : ℕ → ℝ := fun k ↦ C₅ * (2 : ℝ)⁻¹ ^ (k + 1)
  let N : ℕ → ℕ := fun k ↦ (Metric.coveringNumber (Real.toNNReal (r k)) (Set.univ : Set Z)).toNat
  let f : ℕ → ℝ := fun k ↦
    r k * (N (k + 1) : ℝ) ^ (1 / β) * (1 + Real.log (N (k + 1) : ℝ)) ^ ((γ + 2) / β)
  have hcov_lt : ∀ k, Metric.coveringNumber (Real.toNNReal (r k)) (Set.univ : Set Z) < ⊤ :=
    fun k ↦ coveringNumber_lt_top_of_repairedEntropyIntegral_lt_top hC₅ hβ hγ h_ent _
      (Real.toNNReal_pos.mpr (by dsimp [r]; positivity))
  choose T hT_ne _ hT_card hT_cov using fun k ↦
    exists_finset_isCover_of_coveringNumber_lt_top (Set.univ_nonempty (α := Z)) (hcov_lt k)
  have hπ_ex : ∀ k z, ∃ x ∈ T k, dist z x ≤ r k := fun k z ↦ by
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hT_cov k (Set.mem_univ z))
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ (by dsimp [r]; positivity)] at hzx
    exact ⟨x, hx, hzx⟩
  choose π hπ_mem hπ_dist using hπ_ex
  let D : Set Z := ⋃ k : ℕ, (T k : Set Z)
  have hD_dense : Dense D := Metric.dense_iff.mpr fun z e he ↦ by
    obtain ⟨k, hk⟩ := ((tendsto_dyadic_radius C₅).eventually (Iio_mem_nhds he)).exists
    exact ⟨π k z, Metric.mem_ball.mpr (by rw [dist_comm]; exact (hπ_dist k z).trans_lt hk),
      Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr (hπ_mem k z)⟩⟩
  let F : ℕ → Finset Z := fun m ↦ (Finset.range (m + 1)).biUnion T
  have hF_ne : ∀ m, (F m).Nonempty := fun m ↦ let ⟨x, hx⟩ := hT_ne 0
    ⟨x, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), hx⟩⟩
  have hF_mono : Monotone F := fun m₁ m₂ hm x hx ↦
    let ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hm)), hxk⟩
  have hF_sub_D : ∀ m, (F m : Set Z) ⊆ D := fun m d hd ↦
    let ⟨k, _, hdk⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hd)
    Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr hdk⟩
  obtain ⟨_, _, hf_sum, _⟩ := dyadic_repairedEntropy_summable hC₅ hβ hγ h_ent
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := exists_pos_ofReal_le ε hε
  let B_tgt : ℝ := Real.sqrt ε₀ * (η_mod / 2)
  have hB_tgt_pos : 0 < B_tgt := mul_pos (Real.sqrt_pos.mpr hε₀_pos) (half_pos hη_mod)
  have htend_tail : Tendsto (fun m₀ : ℕ ↦ 4 * (C₈ * (2 : ℝ)⁻¹ ^ (m₀ + 1) +
      2 * K_ψ * C₈ * ∑' j, f (m₀ + j)) * naturalGenFun β γ V 2) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun m₀ : ℕ ↦ (2 : ℝ)⁻¹ ^ (m₀ + 1)) atTop (𝓝 0) := by
      simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const 2⁻¹
    have ht2 : Tendsto (fun m₀ : ℕ ↦ ∑' j, f (m₀ + j)) atTop (𝓝 0) := by
      have hf' : Summable f := by simpa only [f, r, N, one_div, inv_pow] using hf_sum
      have heq : ∀ m₀ : ℕ, ∑' j, f (m₀ + j) = (∑' j, f j) - ∑ j ∈ Finset.range m₀, f j :=
        fun m₀ ↦ eq_sub_of_add_eq' <| by
          simpa only [Nat.add_comm m₀] using hf'.sum_add_tsum_nat_add m₀
      simp_rw [heq]
      exact sub_self (∑' j, f j) ▸ tendsto_const_nhds.sub hf_sum.tendsto_sum_tsum_nat
    simpa using ((ht1.const_mul C₈).add (ht2.const_mul (2 * K_ψ * C₈)) |>.const_mul 4
      |>.mul_const (naturalGenFun β γ V 2))
  obtain ⟨m₀, hm₀⟩ := (htend_tail.eventually (Iio_mem_nhds (half_pos hB_tgt_pos))).exists
  let A_mod : ℝ := 2 * K_ψ * C₈ * ((N m₀ : ℝ) ^ 2) ^ (1 / β) *
    (1 + Real.log ((N m₀ : ℝ) ^ 2)) ^ ((γ + 2) / β) * naturalGenFun β γ V 2
  have hA_nn : 0 ≤ A_mod := by
    have hN1 : (1 : ℝ) ≤ (N m₀ : ℝ) ^ 2 := one_le_pow₀ <| by
      exact_mod_cast (by dsimp only [N]; rw [← hT_card m₀]; exact (hT_ne m₀).card_pos)
    exact mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hN1)) _)) hψ2_pos.le
  let δ : ℝ := (B_tgt / 2) / (A_mod + 1)
  have hδ : 0 < δ := div_pos (half_pos hB_tgt_pos) (by linarith)
  refine ⟨δ, hδ, fun n ↦ ?_⟩
  let P_m : ℕ → Finset (Z × Z) := fun m ↦ (F m ×ˢ F m).filter (fun zw ↦ dist zw.1 zw.2 ≤ δ)
  have hP_ne : ∀ m, (P_m m).Nonempty := fun m ↦ let ⟨z₀, hz₀⟩ := hF_ne m
    ⟨(z₀, z₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₀, hz₀⟩, by simp [hδ.le]⟩⟩
  let X_n : Z → Ω → ℝ := fun z ω ↦ normedSum (fun i ω ↦ η_seq i z ω) (n + 1) ω
  have hXn_meas : ∀ z, Measurable (X_n z) := fun z ↦ by
    rw [show X_n z = (((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) •
        (fun ω ↦ ∑ i ∈ Finset.range (n + 1), η_seq i z ω) from funext fun _ ↦ normedSum_apply _ _ _]
    exact (Finset.measurable_sum _ fun i _ ↦ hη_seq_meas i z).const_smul _
  have hXn_lip : ∀ z₁ z₂ : Z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V)
      (fun ω ↦ X_n z₁ ω - X_n z₂ ω) μ ≤ ENNReal.ofReal (C₈ * dist z₁ z₂) := fun z₁ z₂ ↦
    (normedSum_field_diff_gls_le h_indep h_ident hβ hγ hV_pos h_cent h_gls (Nat.succ_pos n)
      z₁ z₂).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hdist z₁ z₂) hC₈_pos.le))
  let W_m : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
    ENNReal.ofReal ((P_m m).sup' (hP_ne m) fun zw ↦ |X_n zw.1 ω - X_n zw.2 ω|)
  let W : Ω → ℝ≥0∞ := fun ω ↦ ⨆ m, W_m m ω
  have hWm_meas : ∀ m, Measurable (W_m m) := fun m ↦ ENNReal.measurable_ofReal.comp
    (measurable_finset_sup'_abs (hP_ne m) fun zw _ ↦ (hXn_meas zw.1).sub (hXn_meas zw.2))
  have hWm_mono : Monotone W_m := fun m₁ m₂ hm ω ↦ ENNReal.ofReal_le_ofReal <|
    Finset.sup'_le (hP_ne m₁) _ fun zw hzw ↦
      have h1 := Finset.mem_filter.mp hzw
      have h2 := Finset.mem_product.mp h1.1
      Finset.le_sup' (fun q : Z × Z ↦ |X_n q.1 ω - X_n q.2 ω|)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hF_mono hm h2.1, hF_mono hm h2.2⟩, h1.2⟩)
  have hW_L2 : (∫⁻ ω, (W ω) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal B_tgt := by
    refine eLpNorm_iSup_monotone_le hWm_meas hWm_mono zero_lt_two fun m ↦ ?_
    have hbd := finset_closePairs_eLpNorm_two_le hXn_meas hβ hγ hV_sv hV_cont hV_pos hC₅
      hC₈_pos.le hXn_lip h_ent hT_ne hT_card hπ_mem hπ_dist (hF_ne m) m₀ hδ
    change eLpNorm (fun ω ↦ (P_m m).sup' (hP_ne m) fun zw ↦ |X_n zw.1 ω - X_n zw.2 ω|)
        (ENNReal.ofReal 2) μ ≤ _ at hbd
    dsimp only [W_m]
    rw [eLpNorm_finset_sup'_abs_two (hP_ne m) (g := fun zw ω ↦ X_n zw.1 ω - X_n zw.2 ω)
      fun zw _ ↦ (hXn_meas zw.1).sub (hXn_meas zw.2)]
    refine hbd.trans (ENNReal.ofReal_le_ofReal ((add_le_add hm₀.le ?_).trans_eq (add_halves B_tgt)))
    rw [show 2 * K_ψ * (C₈ * δ) * ((N m₀ : ℝ) ^ 2) ^ (1 / β) *
          (1 + Real.log ((N m₀ : ℝ) ^ 2)) ^ ((γ + 2) / β) * naturalGenFun β γ V 2 =
        (A_mod / (A_mod + 1)) * (B_tgt / 2) by dsimp only [A_mod, K_ψ, δ]; ring]
    exact mul_le_of_le_one_left (half_pos hB_tgt_pos).le ((div_le_one (by linarith)).mpr
      (by linarith))
  let M_cov : Set C(Z, ℝ) :=
    ⋃ m : ℕ, ⋃ zw ∈ P_m m, {γ_f : C(Z, ℝ) | η_mod / 2 ≤ dist (γ_f zw.1) (γ_f zw.2)}
  have hM_meas : MeasurableSet M_cov :=
    MeasurableSet.iUnion fun m ↦ MeasurableSet.biUnion (P_m m).countable_toSet fun zw _ ↦
      ((ContinuousMap.measurable_eval zw.1).dist (ContinuousMap.measurable_eval zw.2))
        measurableSet_Ici
  have hB_sub : {γ_f : C(Z, ℝ) | ∃ s t : Z, dist s t < δ ∧ η_mod ≤ dist (γ_f s) (γ_f t)} ⊆
      M_cov := by
    rintro γ_f ⟨s, t, hst, hη_le⟩
    have hU_open : IsOpen {p : Z × Z | dist p.1 p.2 < δ ∧ η_mod / 2 < dist (γ_f p.1) (γ_f p.2)} :=
      (isOpen_Iio.preimage (continuous_fst.dist continuous_snd)).inter (isOpen_Ioi.preimage
        ((γ_f.continuous.comp continuous_fst).dist (γ_f.continuous.comp continuous_snd)))
    obtain ⟨⟨d₁, d₂⟩, ⟨hd_dist, hd_gap⟩, ⟨hd₁, hd₂⟩⟩ :=
      (hD_dense.prod hD_dense).inter_open_nonempty _ hU_open ⟨(s, t), hst, by linarith⟩
    obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hd₁
    obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hd₂
    exact Set.mem_iUnion.mpr ⟨max m₁ m₂, Set.mem_iUnion₂.mpr ⟨(d₁, d₂), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hF_mono (le_max_left _ _) (Finset.mem_biUnion.mpr
          ⟨m₁, Finset.mem_range.mpr (Nat.lt_succ_self _), hm₁⟩),
        hF_mono (le_max_right _ _) (Finset.mem_biUnion.mpr
          ⟨m₂, Finset.mem_range.mpr (Nat.lt_succ_self _), hm₂⟩)⟩, hd_dist.le⟩, hd_gap.le⟩⟩
  have hae_D : ∀ᵐ ω ∂μ, ∀ d ∈ D, Y_cont n ω d = X_n d ω :=
    (ae_ball_iff (Set.countable_iUnion fun k ↦ (T k).countable_toSet)).mpr fun d _ ↦ hY_eq n d
  have hpre_sub : ∀ᵐ ω ∂μ, ω ∈ Y_cont n ⁻¹' M_cov → ENNReal.ofReal (η_mod / 2) ≤ W ω := by
    filter_upwards [hae_D] with ω hω hmem
    obtain ⟨m, zw, hzw, hdist_le⟩ := by simpa only [Set.mem_preimage, M_cov, Set.mem_iUnion,
      Set.mem_ofPred_eq, exists_prop] using hmem
    have hzwF := Finset.mem_product.mp (Finset.mem_filter.mp hzw).1
    rw [Real.dist_eq, hω zw.1 (hF_sub_D m (Finset.mem_coe.mpr hzwF.1)),
      hω zw.2 (hF_sub_D m (Finset.mem_coe.mpr hzwF.2))] at hdist_le
    exact (ENNReal.ofReal_le_ofReal hdist_le).trans
      ((ENNReal.ofReal_le_ofReal (Finset.le_sup' (s := P_m m)
        (f := fun q : Z × Z ↦ |X_n q.1 ω - X_n q.2 ω|) hzw)).trans (le_iSup (fun k ↦ W_m k ω) m))
  calc (μ.map (Y_cont n))
        {γ_f : C(Z, ℝ) | ∃ s t : Z, dist s t < δ ∧ η_mod ≤ dist (γ_f s) (γ_f t)}
      ≤ (μ.map (Y_cont n)) M_cov := measure_mono hB_sub
    _ = μ (Y_cont n ⁻¹' M_cov) := Measure.map_apply_of_aemeasurable (hY_aemeas n) hM_meas
    _ ≤ μ {ω | ENNReal.ofReal (η_mod / 2) ≤ W ω} := measure_mono_ae hpre_sub
    _ ≤ ENNReal.ofReal ε₀ := markov_lintegral_sq_le (Measurable.iSup hWm_meas) (half_pos hη_mod)
        hB_tgt_pos.le hε₀_pos (mul_comm _ _).le hW_L2
    _ ≤ ε := hε₀_le

/-- Exact covariance preservation for normalized partial sums `Y_n(z)`:
for every `n ≥ 1` and `z₁, z₂ : Z`, `cov[Y_n(z₁), Y_n(z₂); μ] = cov[η z₁, η z₂; μ]`. -/
theorem covariance_normedSum_eq {Z Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    (hη_mem : ∀ z, MemLp (η z) 2 μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    {n : ℕ} (hn : 1 ≤ n) (z₁ z₂ : Z) :
    cov[fun ω ↦ normedSum (fun i ω ↦ η_seq i z₁ ω) n ω,
        fun ω ↦ normedSum (fun i ω ↦ η_seq i z₂ ω) n ω; μ] = cov[η z₁, η z₂; μ] := by
  have h1_mem : ∀ i, MemLp (fun ω ↦ η_seq i z₁ ω) 2 μ := fun i ↦
    ((h_ident i).comp (measurable_pi_apply z₁)).memLp_iff.mpr (hη_mem z₁)
  have h2_mem : ∀ j, MemLp (fun ω ↦ η_seq j z₂ ω) 2 μ := fun j ↦
    ((h_ident j).comp (measurable_pi_apply z₂)).memLp_iff.mpr (hη_mem z₂)
  have heq_f : ∀ z, (fun ω ↦ normedSum (fun i ω ↦ η_seq i z ω) n ω) =
      ((n : ℝ) ^ (-(1 / 2 : ℝ))) • fun ω ↦ ∑ i ∈ Finset.range n, η_seq i z ω := fun z ↦
    funext fun ω ↦ normedSum_apply _ _ _
  rw [heq_f z₁, heq_f z₂, covariance_smul_left, covariance_smul_right,
    covariance_fun_sum_fun_sum' (fun i _ ↦ h1_mem i) (fun j _ ↦ h2_mem j)]
  have hterm : ∀ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      cov[fun ω ↦ η_seq i z₁ ω, fun ω ↦ η_seq j z₂ ω; μ] = cov[η z₁, η z₂; μ] := fun i hi ↦ by
    rw [Finset.sum_eq_single i]
    · exact covariance_identDistrib_eval (h_ident i) z₁ z₂
    · exact fun j _ hji ↦ ((h_indep.indepFun hji.symm).comp (measurable_pi_apply z₁)
        (measurable_pi_apply z₂)).covariance_eq_zero (h1_mem i) (h2_mem j)
    · exact fun hni ↦ (hni hi).elim
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)) = 1 := by
    rw [← mul_assoc, ← Real.rpow_add hn_pos]; norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hn_pos.ne']
  rw [← mul_assoc _ (n : ℝ), ← mul_assoc, hpow, one_mul]

/-- **Section 4 Central Limit Theorem in `C(Z, ρ)`** (under `naturalPseudoDist ≤ dist` and
`0 < C₅`): under the hypotheses of Theorem 3.1 on a compact nonempty pseudo-metric space `(Z, ρ)`,
the continuous realizations `Y_cont n` of the normalized partial sums converge in distribution in
`C(Z, ℝ)` to a centered Gaussian Borel probability law `ν` on `C(Z, ℝ)` with the exact same
covariance kernel as `η`. -/
theorem section4_clt_in_continuousMap_of_le {Z Ω : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : -1 < γ) (hC₅ : 0 < C₅)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, naturalPseudoDist μ η β γ V z₁ z₂ ≤ dist z₁ z₂)
    (h_ent : repairedEntropyIntegral (Set.univ : Set Z) C₅ β γ < ⊤) :
    ∃ (Y_cont : ℕ → Ω → C(Z, ℝ)) (ν : ProbabilityMeasure C(Z, ℝ)),
      (∀ n z, (fun ω ↦ Y_cont n ω z) =ᵐ[μ]
        fun ω ↦ normedSum (fun i ω ↦ η_seq i z ω) (n + 1) ω) ∧
      (∀ n, AEMeasurable (Y_cont n) μ) ∧
      IsTightMeasureSet (Set.range fun n ↦ μ.map (Y_cont n)) ∧
      (let Y_inf : Z → C(Z, ℝ) → ℝ := fun z f ↦ f z
       (∀ f, Continuous (fun z ↦ Y_inf z f)) ∧
       ProbabilityTheory.IsGaussianProcess Y_inf (ν : Measure C(Z, ℝ)) ∧
       (∀ z : Z, ∫ f, Y_inf z f ∂(ν : Measure C(Z, ℝ)) = 0) ∧
       (∀ z₁ z₂ : Z, cov[Y_inf z₁, Y_inf z₂; (ν : Measure C(Z, ℝ))] = cov[η z₁, η z₂; μ]) ∧
       TendstoInDistribution Y_cont atTop (id : C(Z, ℝ) → C(Z, ℝ)) (fun _ ↦ μ)
         (ν : Measure C(Z, ℝ))) := by
  classical
  obtain ⟨_, _, hYn_cont, _, _⟩ := theorem_3_1_repaired_of_le hβ hγ hC₅ hV_sv hV_cont hV_pos
    hη_meas hη_seq_meas hη_sep hη_seq_sep h_indep h_ident h_cent h_gls hdist h_ent
  let Y_raw : ℕ → Ω → Z → ℝ := fun n ω z ↦ normedSum (fun i ω ↦ η_seq i z ω) (n + 1) ω
  let Y_cont : ℕ → Ω → C(Z, ℝ) := fun n ω ↦
    if h : Continuous (fun z ↦ Y_raw n ω z) then ⟨fun z ↦ Y_raw n ω z, h⟩ else 0
  have hY_raw_meas : ∀ n z, Measurable (fun ω ↦ Y_raw n ω z) := fun n z ↦ by
    rw [show (fun ω ↦ Y_raw n ω z) = (((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) •
        fun ω ↦ ∑ i ∈ Finset.range (n + 1), η_seq i z ω from funext fun _ ↦ normedSum_apply _ _ _]
    exact (Finset.measurable_sum _ fun i _ ↦ hη_seq_meas i z).const_smul _
  have hY_ae_all : ∀ n, ∀ᵐ ω ∂μ, ∀ z : Z, Y_cont n ω z = Y_raw n ω z := fun n ↦ by
    filter_upwards [hYn_cont (n + 1) (Nat.succ_pos n)] with ω hω z
    dsimp only [Y_cont]; split_ifs with h; exacts [rfl, (h hω).elim]
  have hY_ae : ∀ n z, (fun ω ↦ Y_cont n ω z) =ᵐ[μ] fun ω ↦ Y_raw n ω z := fun n z ↦
    (hY_ae_all n).mono fun _ hω ↦ hω z
  have hY_aemeas : ∀ n, AEMeasurable (Y_cont n) μ := fun n ↦
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun z _ ↦
      (hY_raw_meas n z).aemeasurable.congr (hY_ae n z).symm
  have h_mod := uniform_modulus_tail_of_field_gls hβ hγ hC₅ hV_sv hV_cont hV_pos hη_seq_meas
    h_indep h_ident h_cent h_gls hdist h_ent hY_aemeas hY_ae
  have hψ2_pos : 0 < naturalGenFun β γ V 2 := naturalGenFun_pos_of_gt_neg_one hγ hV_pos hβ
  have hTight : IsTightMeasureSet (Set.range fun n ↦ μ.map (Y_cont n)) := by
    refine TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus dense_univ
      (fun z _ ↦ isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ ?_)
      fun η_mod hη_mod ε hε ↦ let ⟨δ, hδ, ht⟩ := h_mod η_mod hη_mod ε hε
        ⟨δ, hδ, by rintro P ⟨n, rfl⟩; exact ht n⟩
    let M₂ : ℝ := rosenthalFieldConst β * C₅ * naturalGenFun β γ V 2
    have hM₂_nn : 0 ≤ M₂ := mul_nonneg (mul_nonneg (rosenthalFieldConst_pos β).le hC₅.le) hψ2_pos.le
    obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := exists_pos_ofReal_le ε hε
    let R : ℝ := (M₂ + 1) / Real.sqrt ε₀
    have hR_pos : 0 < R := div_pos (by linarith) (Real.sqrt_pos.mpr hε₀_pos)
    refine ⟨Metric.closedBall (0 : ℝ) R, isCompact_closedBall 0 R, ?_⟩
    rintro P ⟨-, ⟨n, rfl⟩, rfl⟩
    dsimp only
    rw [(AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_eval z).aemeasurable
      (hY_aemeas n)).trans (Measure.map_congr (hY_ae n z)),
      Measure.map_apply (hY_raw_meas n z) measurableSet_closedBall.compl]
    have hL2_n : (∫⁻ ω, (‖Y_raw n ω z‖ₑ) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal M₂ := by
      have h2 : eLpNorm (fun ω ↦ Y_raw n ω z) (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal M₂ :=
        (eLpNorm_le_mul_grandLebesgueIntervalENorm (X := fun ω ↦ Y_raw n ω z) (μ := μ) le_rfl
          (EReal.coe_lt_coe_iff.mpr hβ) hψ2_pos).trans
          ((mul_le_mul_of_nonneg_left (normedSum_field_gls_le h_indep h_ident hβ hγ hV_pos h_cent
            h_gls (Nat.succ_pos n) z) bot_le).trans_eq
            (by rw [← ENNReal.ofReal_mul hψ2_pos.le]; congr 1; ring))
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
        ENNReal.ofReal_ne_top (hY_raw_meas n z).aestronglyMeasurable,
        ENNReal.toReal_ofReal zero_le_two] at h2
    refine (measure_mono fun ω hω ↦ ?_).trans ((markov_lintegral_sq_le (hY_raw_meas n z).eNorm
      hR_pos hM₂_nn hε₀_pos (by dsimp only [R]; rw [div_mul_cancel₀ _
        (Real.sqrt_pos.mpr hε₀_pos).ne']; linarith) hL2_n).trans hε₀_le)
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs, not_le, Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs] at hω ⊢
    exact ENNReal.ofReal_le_ofReal hω.le
  have hη_mem : ∀ z : Z, MemLp (η z) 2 μ := fun z ↦ by
    have hL2 : eLpNorm (η z) (ENNReal.ofReal 2) μ ≤ ENNReal.ofReal (C₅ * naturalGenFun β γ V 2) :=
      (eLpNorm_le_mul_grandLebesgueIntervalENorm (X := η z) (μ := μ) le_rfl
        (EReal.coe_lt_coe_iff.mpr hβ) hψ2_pos).trans ((mul_le_mul_of_nonneg_left (h_gls z)
        bot_le).trans_eq (by rw [← ENNReal.ofReal_mul hψ2_pos.le]; congr 1; ring))
    have hmem : MemLp (η z) (ENNReal.ofReal 2) μ := hL2.trans_lt ENNReal.ofReal_lt_top
    simpa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using hmem
  let K : Z → Z → ℝ := fun z₁ z₂ ↦ cov[η z₁, η z₂; μ]
  have hK : ProbabilityTheory.IsCovarianceKernel K :=
    ProbabilityTheory.isCovarianceKernel_covariance μ hη_mem
  have hfdd : ∀ I : Finset Z, Tendsto
      (fun n ↦ (μ.map (Y_cont n)).toProbabilityMeasure.map (ContinuousMap.evalFinset I))
      atTop (𝓝 (gaussianProjectiveFamily 0 K I).toProbabilityMeasure) := fun I ↦ by
    let φ : (Z → ℝ) → EuclideanSpace ℝ I := fun f ↦ WithLp.toLp 2 (fun z : I ↦ f z.1)
    have hφ_meas : Measurable φ :=
      (PiLp.continuous_toLp (p := 2) (β := fun _ : I ↦ ℝ)).measurable.comp
        (Finset.measurable_restrict I)
    let X_I : ℕ → Ω → EuclideanSpace ℝ I := fun i ω ↦ φ (fun z ↦ η_seq i z ω)
    have hXI_indep : iIndepFun X_I μ := h_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
    have hXI_ident : ∀ k, IdentDistrib (X_I k) (X_I 0) μ μ := fun k ↦
      ((h_ident k).comp hφ_meas).trans ((h_ident 0).comp hφ_meas).symm
    have hXI0_Lp : MemLp (X_I 0) 2 μ := by
      refine (memLp_two_iff_integrable_sq_norm
        (hXI_ident 0).aemeasurable_fst.aestronglyMeasurable).mpr ?_
      simp_rw [EuclideanSpace.norm_sq_eq]
      refine integrable_finsetSum _ fun z _ ↦ ?_
      have hz_mem : MemLp (fun ω ↦ η_seq 0 z.1 ω) 2 μ :=
        ((h_ident 0).comp (measurable_pi_apply z.1)).memLp_iff.mpr (hη_mem z.1)
      exact (memLp_two_iff_integrable_sq_norm hz_mem.aestronglyMeasurable).mp hz_mem
    have hXI0_int : ∫ ω', X_I 0 ω' ∂μ = 0 := by
      ext z
      change (EuclideanSpace.proj (𝕜 := ℝ) z) (∫ ω', X_I 0 ω' ∂μ) = 0
      rw [← (EuclideanSpace.proj (𝕜 := ℝ) z).integral_comp_comm (hXI0_Lp.integrable one_le_two)]
      exact ((h_ident 0).comp (measurable_pi_apply z.1)).integral_eq.trans
        ((isWeaklyCentered_real_iff μ (η z.1)).mp (h_cent z.1)).2
    have hcov_eq : TauCeti.covMatrix (μ.map (X_I 0)) = Matrix.of fun a b : I ↦ K a.1 b.1 := by
      ext a b; rw [ProbabilityTheory.covMatrix_map_apply hXI0_Lp a b]
      exact covariance_identDistrib_eval (h_ident 0) a.1 b.1
    let S_I : Matrix I I ℝ := Matrix.of fun a b : I ↦ K a.1 b.1
    have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      (P := μ) (P' := multivariateGaussian 0 S_I) (Z := id) hXI_indep hXI_ident hXI0_Lp
      (hcov_eq ▸ HasLaw.id)
    let eSymm : EuclideanSpace ℝ I → (I → ℝ) := (MeasurableEquiv.toLp 2 (I → ℝ)).symm
    have htend := (hclt.continuous_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).continuous).tendsto.comp
      (Filter.tendsto_add_atTop_nat 1)
    have hlim_eq : ((multivariateGaussian 0 S_I).map (eSymm ∘ id)).toProbabilityMeasure =
        (gaussianProjectiveFamily 0 K I).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective <| by
        change (multivariateGaussian 0 S_I).map eSymm = gaussianProjectiveFamily 0 K I
        rw [gaussianProjectiveFamily_def, show WithLp.toLp 2 (I.restrict (0 : Z → ℝ)) = 0 from rfl]
    refine (htend.mono_right (le_of_eq (congrArg 𝓝 hlim_eq))).congr fun n ↦
      ProbabilityMeasure.toMeasure_injective ?_
    have hae_I : (eSymm ∘ fun ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ •
        (∑ k ∈ Finset.range (n + 1), X_I k ω - ((n + 1 : ℕ) : ℝ) • ∫ ω', X_I 0 ω' ∂μ)) =ᵐ[μ]
        (ContinuousMap.evalFinset I ∘ Y_cont n) := by
      filter_upwards [hY_ae_all n] with ω hω
      ext z
      have hsqrt : (√((n + 1 : ℕ) : ℝ))⁻¹ = ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg _)]
      simp only [Function.comp_apply, hXI0_int, smul_zero, sub_zero, eSymm,
        MeasurableEquiv.toLp_symm_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
        X_I, φ, smul_eq_mul, hsqrt, ContinuousMap.evalFinset_apply, hω z.1, Y_raw, normedSum_apply]
    change μ.map _ = (μ.map (Y_cont n)).map (ContinuousMap.evalFinset I)
    rw [AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_evalFinset I).aemeasurable (hY_aemeas n)]
    exact Measure.map_congr hae_I
  obtain ⟨ν₀_meas, φ, hν₀_fin, hφ_mono, _, hν₀_int⟩ := TauCeti.finite_measure_subseq_limit
    (fun n ↦ μ.map (Y_cont n)) 1 (fun n ↦ by
      rw [Measure.map_apply_of_aemeasurable (hY_aemeas n) MeasurableSet.univ, Set.preimage_univ,
        measure_univ, ENNReal.coe_one]) hTight
  have hν₀_prob : IsProbabilityMeasure ν₀_meas := ⟨by
    have hconst : ∀ k, (μ.map (Y_cont (φ k))).real Set.univ = 1 := fun k ↦ by
      rw [measureReal_def, Measure.map_apply_of_aemeasurable (hY_aemeas (φ k)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ, ENNReal.toReal_one]
    have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (ν₀_meas.real Set.univ)) := by
      simpa [hconst, integral_const, smul_eq_mul, mul_one] using
        hν₀_int (BoundedContinuousFunction.const C(Z, ℝ) 1)
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν₀_meas Set.univ), ← measureReal_def,
      tendsto_nhds_unique hlim1 tendsto_const_nhds, ENNReal.ofReal_one]⟩
  let ν : ProbabilityMeasure C(Z, ℝ) := ⟨ν₀_meas, hν₀_prob⟩
  have hν_marg : ∀ I : Finset Z,
      (ν : Measure C(Z, ℝ)).map (ContinuousMap.evalFinset I) = gaussianProjectiveFamily 0 K I :=
    fun I ↦ congrArg ProbabilityMeasure.toMeasure <| tendsto_nhds_unique
      (((ProbabilityMeasure.continuous_map (ContinuousMap.continuous_evalFinset I)).tendsto ν).comp
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hν₀_int))
      ((hfdd I).comp hφ_mono.tendsto_atTop)
  have hPs_tend : Tendsto (fun n ↦ (μ.map (Y_cont n)).toProbabilityMeasure) atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_continuousMap_iff_isTightMeasureSet_and_forall_finset.mpr
      ⟨hTight, fun I ↦ by
        have hmap_ν : ν.map (ContinuousMap.evalFinset I) =
            (gaussianProjectiveFamily 0 K I).toProbabilityMeasure :=
          ProbabilityMeasure.toMeasure_injective (hν_marg I)
        rw [hmap_ν]; exact hfdd I⟩
  have hTend : TendstoInDistribution Y_cont atTop (id : C(Z, ℝ) → C(Z, ℝ)) (fun _ ↦ μ)
      (ν : Measure C(Z, ℝ)) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY_aemeas
      aemeasurable_id).mpr fun g ↦ Tendsto.congr (fun n ↦
        integral_map (hY_aemeas n) g.continuous.aestronglyMeasurable)
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hPs_tend g)
  let Y_inf : Z → C(Z, ℝ) → ℝ := fun z f ↦ f z
  have hGauss : ProbabilityTheory.IsGaussianProcess Y_inf (ν : Measure C(Z, ℝ)) :=
    isGaussianProcess_eval_of_map_evalFinset _ fun I ↦ by rw [hν_marg I]; infer_instance
  have hMean0 : ∀ z : Z, ∫ f, Y_inf z f ∂(ν : Measure C(Z, ℝ)) = 0 := fun z ↦ by
    let s₀ : ({z} : Finset Z) := ⟨z, Finset.mem_singleton_self z⟩
    rw [show Y_inf z = fun f ↦ (ContinuousMap.evalFinset {z} f) s₀ from
        funext fun f ↦ (ContinuousMap.evalFinset_apply {z} f s₀).symm,
      ← integral_map (ContinuousMap.measurable_evalFinset {z}).aemeasurable
        (measurable_pi_apply s₀).aestronglyMeasurable, hν_marg {z}]
    exact ProbabilityTheory.integral_eval_gaussianProjectiveFamily 0 K {z} s₀
  have hCov_eq : ∀ z₁ z₂ : Z,
      cov[Y_inf z₁, Y_inf z₂; (ν : Measure C(Z, ℝ))] = cov[η z₁, η z₂; μ] := fun z₁ z₂ ↦ by
    let I : Finset Z := {z₁, z₂}
    let s₁ : I := ⟨z₁, Finset.mem_insert_self z₁ {z₂}⟩
    let s₂ : I := ⟨z₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)⟩
    rw [show Y_inf z₁ = (fun x : I → ℝ ↦ x s₁) ∘ ContinuousMap.evalFinset I from
        funext fun f ↦ (ContinuousMap.evalFinset_apply I f s₁).symm,
      show Y_inf z₂ = (fun x : I → ℝ ↦ x s₂) ∘ ContinuousMap.evalFinset I from
        funext fun f ↦ (ContinuousMap.evalFinset_apply I f s₂).symm,
      ← covariance_map (measurable_pi_apply s₁).aestronglyMeasurable
        (measurable_pi_apply s₂).aestronglyMeasurable
        (ContinuousMap.measurable_evalFinset I).aemeasurable, hν_marg I]
    exact ProbabilityTheory.covariance_eval_gaussianProjectiveFamily 0 (hK I) s₁ s₂
  exact ⟨Y_cont, ν, hY_ae, hY_aemeas, hTight, fun f ↦ f.continuous, hGauss, hMean0, hCov_eq, hTend⟩

/-- **Section 4 Central Limit Theorem on `(Z, ρ)`** (`0 ≤ C₅` and `dist = naturalPseudoDist`),
handling the degenerate case `C₅ = 0` via constant `0 : C(Z, ℝ)` and `dirac 0`. -/
theorem section4_clt_in_continuousMap {Z Ω : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : -1 < γ) (hC₅ : 0 ≤ C₅)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, dist z₁ z₂ = naturalPseudoDist μ η β γ V z₁ z₂)
    (h_ent : repairedEntropyIntegral (Set.univ : Set Z) C₅ β γ < ⊤) :
    ∃ (Y_cont : ℕ → Ω → C(Z, ℝ)) (ν : ProbabilityMeasure C(Z, ℝ)),
      (∀ n z, (fun ω ↦ Y_cont n ω z) =ᵐ[μ]
        fun ω ↦ normedSum (fun i ω ↦ η_seq i z ω) (n + 1) ω) ∧
      (∀ n, AEMeasurable (Y_cont n) μ) ∧
      IsTightMeasureSet (Set.range fun n ↦ μ.map (Y_cont n)) ∧
      (let Y_inf : Z → C(Z, ℝ) → ℝ := fun z f ↦ f z
       (∀ f, Continuous (fun z ↦ Y_inf z f)) ∧
       ProbabilityTheory.IsGaussianProcess Y_inf (ν : Measure C(Z, ℝ)) ∧
       (∀ z : Z, ∫ f, Y_inf z f ∂(ν : Measure C(Z, ℝ)) = 0) ∧
       (∀ z₁ z₂ : Z, cov[Y_inf z₁, Y_inf z₂; (ν : Measure C(Z, ℝ))] = cov[η z₁, η z₂; μ]) ∧
       TendstoInDistribution Y_cont atTop (id : C(Z, ℝ) → C(Z, ℝ)) (fun _ ↦ μ)
         (ν : Measure C(Z, ℝ))) := by
  rcases eq_or_lt_of_le hC₅ with rfl | hC₅_pos
  · have hη_gls0 : ∀ z : Z,
        grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ = 0 := fun z ↦
      nonpos_iff_eq_zero.mp ((h_gls z).trans_eq ENNReal.ofReal_zero)
    have hη_ae0 : ∀ z : Z, η z =ᵐ[μ] fun _ ↦ (0 : ℝ) := fun z ↦
      ae_zero_of_gls_eq_zero hβ hγ hV_pos (hη_gls0 z)
    have hseq_ae0 : ∀ i z, η_seq i z =ᵐ[μ] fun _ ↦ (0 : ℝ) := fun i z ↦
      ae_zero_of_gls_eq_zero hβ hγ hV_pos <|
        (grandLebesgueIntervalENorm_congr_identDistrib (b := (β : EReal))
          (ψ := naturalGenFun β γ V) ((h_ident i).comp (measurable_pi_apply z))).trans
          (hη_gls0 z)
    let Y_cont : ℕ → Ω → C(Z, ℝ) := fun _ _ ↦ 0
    let ν : ProbabilityMeasure C(Z, ℝ) := ⟨Measure.dirac 0, inferInstance⟩
    refine ⟨Y_cont, ν, fun n z ↦ ?_, fun _ ↦ measurable_const.aemeasurable, ?_,
      fun f ↦ f.continuous, ?_, fun _ ↦ by simp [ν], fun z₁ z₂ ↦ ?_, ?_⟩
    · filter_upwards [(ae_ball_iff (Finset.finite_toSet _).countable).mpr
        fun i (_ : i ∈ Finset.range (n + 1)) ↦ hseq_ae0 i z] with ω hω
      simp [Y_cont, normedSum_apply, Finset.sum_eq_zero hω]
    · exact (isTightMeasureSet_singleton (μ := Measure.dirac (0 : C(Z, ℝ)))).subset <| by
        rintro _ ⟨n, rfl⟩; simp [Y_cont, Measure.map_const]
    · refine isGaussianProcess_eval_of_map_evalFinset _ fun I ↦ ?_
      change IsGaussian ((Measure.dirac (0 : C(Z, ℝ))).map (ContinuousMap.evalFinset I))
      rw [Measure.map_dirac' (ContinuousMap.measurable_evalFinset I) 0,
        show ContinuousMap.evalFinset I (0 : C(Z, ℝ)) = 0 from
          funext fun i ↦ ContinuousMap.evalFinset_apply I 0 i]
      infer_instance
    · have hint : ∀ z, ∫ ω, η z ω ∂μ = 0 := fun z ↦ by
        rw [integral_congr_ae (hη_ae0 z), integral_zero]
      have hcov_rhs : cov[η z₁, η z₂; μ] = 0 := by
        change ∫ ω, (η z₁ ω - ∫ ω', η z₁ ω' ∂μ) * (η z₂ ω - ∫ ω', η z₂ ω' ∂μ) ∂μ = 0
        rw [integral_congr_ae (show (fun ω ↦ (η z₁ ω - ∫ ω', η z₁ ω' ∂μ) *
            (η z₂ ω - ∫ ω', η z₂ ω' ∂μ)) =ᵐ[μ] fun _ ↦ (0 : ℝ) by
          filter_upwards [hη_ae0 z₁, hη_ae0 z₂] with ω h1 h2; simp [h1, h2, hint]), integral_zero]
      rw [hcov_rhs]
      change cov[fun f : C(Z, ℝ) ↦ f z₁, fun f : C(Z, ℝ) ↦ f z₂; Measure.dirac 0] = 0
      simp [covariance]
    · exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        (fun _ ↦ measurable_const.aemeasurable) aemeasurable_id).mpr fun g ↦ by simp [ν]
  · exact section4_clt_in_continuousMap_of_le hβ hγ hC₅_pos hV_sv hV_cont hV_pos hη_meas
      hη_seq_meas hη_sep hη_seq_sep h_indep h_ident h_cent h_gls
      (fun z₁ z₂ ↦ (hdist z₁ z₂).symm.le) h_ent

/-- **Section 4 Central Limit Theorem on complete `(Z, ρ)`**: replaces `[CompactSpace Z]` with
`[CompleteSpace Z]`, deriving compactness automatically from finiteness of
`repairedEntropyIntegral`. -/
theorem section4_clt_in_continuousMap_of_complete {Z Ω : Type*} [PseudoMetricSpace Z]
    [CompleteSpace Z] [Nonempty Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : -1 < γ) (hC₅ : 0 ≤ C₅)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, dist z₁ z₂ = naturalPseudoDist μ η β γ V z₁ z₂)
    (h_ent : repairedEntropyIntegral (Set.univ : Set Z) C₅ β γ < ⊤) :
    CompactSpace Z ∧
    ∃ (Y_cont : ℕ → Ω → C(Z, ℝ)) (ν : ProbabilityMeasure C(Z, ℝ)),
      (∀ n z, (fun ω ↦ Y_cont n ω z) =ᵐ[μ]
        fun ω ↦ normedSum (fun i ω ↦ η_seq i z ω) (n + 1) ω) ∧
      (∀ n, AEMeasurable (Y_cont n) μ) ∧
      IsTightMeasureSet (Set.range fun n ↦ μ.map (Y_cont n)) ∧
      (let Y_inf : Z → C(Z, ℝ) → ℝ := fun z f ↦ f z
       (∀ f, Continuous (fun z ↦ Y_inf z f)) ∧
       ProbabilityTheory.IsGaussianProcess Y_inf (ν : Measure C(Z, ℝ)) ∧
       (∀ z : Z, ∫ f, Y_inf z f ∂(ν : Measure C(Z, ℝ)) = 0) ∧
       (∀ z₁ z₂ : Z, cov[Y_inf z₁, Y_inf z₂; (ν : Measure C(Z, ℝ))] = cov[η z₁, η z₂; μ]) ∧
       TendstoInDistribution Y_cont atTop (id : C(Z, ℝ) → C(Z, ℝ)) (fun _ ↦ μ)
         (ν : Measure C(Z, ℝ))) := by
  have htb : TotallyBounded (Set.univ : Set Z) :=
    (theorem_3_1_repaired hβ hγ hC₅ hV_sv hV_cont hV_pos hη_meas hη_seq_meas hη_sep hη_seq_sep
      h_indep h_ident h_cent h_gls hdist h_ent).1
  have hcmp : CompactSpace Z :=
    isCompact_univ_iff.mp (isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isComplete_univ⟩)
  exact ⟨hcmp, section4_clt_in_continuousMap hβ hγ hC₅ hV_sv hV_cont hV_pos hη_meas hη_seq_meas
    hη_sep hη_seq_sep h_indep h_ident h_cent h_gls hdist h_ent⟩

/-- **Verbatim Section 4 Central Limit Theorem in `C(Z, ρ)`** for $\gamma > 0$ under
`metricEntropyExpIntegral (Set.univ : Set Z) C₅ ((γ + 1) / β) < ⊤`. -/
theorem section4_clt_in_continuousMap_verbatim {Z Ω : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η : Z → Ω → ℝ} {η_seq : ℕ → Z → Ω → ℝ}
    {β γ C₅ : ℝ} (hβ : 2 < β) (hγ : 0 < γ) (hC₅ : 0 ≤ C₅)
    {V : ℝ → ℝ} (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (hV_pos : ∀ y > 0, 0 < V y)
    (hη_meas : ∀ z, Measurable (η z))
    (hη_seq_meas : ∀ i z, Measurable (η_seq i z))
    (hη_sep : ProbabilityTheory.IsSeparableProcess η μ)
    (hη_seq_sep : ∀ i, ProbabilityTheory.IsSeparableProcess (η_seq i) μ)
    (h_indep : iIndepFun (fun i ω z ↦ η_seq i z ω) μ)
    (h_ident : ∀ i, IdentDistrib (fun ω z ↦ η_seq i z ω) (fun ω z ↦ η z ω) μ μ)
    (h_cent : ∀ z, IsWeaklyCentered μ (η z))
    (h_gls : ∀ z, grandLebesgueIntervalENorm (β : EReal) (naturalGenFun β γ V) (η z) μ ≤
      ENNReal.ofReal C₅)
    (hdist : ∀ z₁ z₂ : Z, dist z₁ z₂ = naturalPseudoDist μ η β γ V z₁ z₂)
    (h_ent : metricEntropyExpIntegral (Set.univ : Set Z) C₅ ((γ + 1) / β) < ⊤) :
    ∃ (Y_cont : ℕ → Ω → C(Z, ℝ)) (ν : ProbabilityMeasure C(Z, ℝ)),
      (∀ n z, (fun ω ↦ Y_cont n ω z) =ᵐ[μ]
        fun ω ↦ normedSum (fun i ω ↦ η_seq i z ω) (n + 1) ω) ∧
      (∀ n, AEMeasurable (Y_cont n) μ) ∧
      IsTightMeasureSet (Set.range fun n ↦ μ.map (Y_cont n)) ∧
      (let Y_inf : Z → C(Z, ℝ) → ℝ := fun z f ↦ f z
       (∀ f, Continuous (fun z ↦ Y_inf z f)) ∧
       ProbabilityTheory.IsGaussianProcess Y_inf (ν : Measure C(Z, ℝ)) ∧
       (∀ z : Z, ∫ f, Y_inf z f ∂(ν : Measure C(Z, ℝ)) = 0) ∧
       (∀ z₁ z₂ : Z, cov[Y_inf z₁, Y_inf z₂; (ν : Measure C(Z, ℝ))] = cov[η z₁, η z₂; μ]) ∧
       TendstoInDistribution Y_cont atTop (id : C(Z, ℝ) → C(Z, ℝ)) (fun _ ↦ μ)
         (ν : Measure C(Z, ℝ))) :=
  section4_clt_in_continuousMap hβ (by linarith : -1 < γ) hC₅ hV_sv hV_cont hV_pos hη_meas
    hη_seq_meas hη_sep hη_seq_sep h_indep h_ident h_cent h_gls hdist
    (repairedEntropyIntegral_lt_top_of_metricEntropyExpIntegral_lt_top hβ hγ h_ent)

end Section4CLT

end Papers.arxiv_2110_03429
