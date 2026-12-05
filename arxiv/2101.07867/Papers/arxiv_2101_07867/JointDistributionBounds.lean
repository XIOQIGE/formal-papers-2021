module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Aimar, Ivana Gómez, "Approximating the
   identity of convolution with random mean and random variance", arXiv:2101.07867v1 (2021),
   https://arxiv.org/abs/2101.07867 (published 2022, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125701). Original preprint copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07867.Defs

import Papers.arxiv_2101_07867.MaximalKernelOperator
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Joint Distribution Bounds for the Randomized Maximal Operator

Pointwise domination by the centered Hardy–Littlewood maximal function and weak type `(1, 1)`
inequalities for the randomized maximal operator `𝓜` when both random variance `ε_j` and random
mean `y_j` are nontrivial (`arXiv:2101.07867v1`, Section 3, Theorems 3.5–3.6 and Corollary 3.7).
For Theorem 3.5, `averagedKernelENNReal_selfSimilar_base_bound` establishes the sharp bound
carrying the unit ball volume factor `V_n` on `Metric.ball 0 (α + β)` (including `x = 0`).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `randomMaximalOperator_le_maximalFunction_selfSimilar`,
  `weakTypeOneOne_randomMaximalOperator_selfSimilar_indicator`: Theorem 3.5 — self-similar joint
  laws `Π_j(E) = Π_1(j E)` (`j ≥ 1`) with density `γ ∈ L¹(ℝ⁺, L^∞(ℝⁿ))` supported in
  `[0, α] × closedBall 0 β` and `φ = 𝟙_{(0, 1)}`.
- `randomMaximalOperator_le_maximalFunction_indicator`,
  `weakTypeOneOne_randomMaximalOperator_indicator`: Theorem 3.6 — general joint densities `γ_j`
  supported in `[0, r_j] × ball 0 r_j` with `‖γ_j‖_∞ ≤ A / r_j^(n+1)` and `φ = 𝟙_{(0, 1)}`.
- `randomMaximalOperator_le_maximalFunction_scaledIndicator`,
  `weakTypeOneOne_randomMaximalOperator_scaledIndicator`: Corollary 3.7 — scaled indicator profile
  `φ_{α, β} = α 𝟙_{(0, β)}`.
- `meanOperatorENNReal_le_maximalFunction_scaledIndicator`: Single-stage domination for scaled
  indicator profiles used in Corollary 3.7 and dyadic profile decompositions.

## Source correspondence

- `main.tex`, Section 3 (lines 375–424).
-/

public section

namespace Papers.arxiv_2101_07867

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section KernelReduction

private lemma meanOperatorENNReal_le_of_averagedKernel_le
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ : Measurable φ)
    {ε : Ω → ℝ} (hε : Measurable ε)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : Measurable y)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hker : ∀ u : EuclideanSpace ℝ (Fin n),
      averagedKernelENNReal φ (jointLaw ℙ ε y hε hy : Measure _) u ≤
        ENNReal.ofReal B * (Metric.ball 0 R).indicator 1 u)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    meanOperatorENNReal φ ε y ℙ (fun z ↦ ‖f z‖ₑ) x ≤
      ENNReal.ofReal (B * R ^ n * unitBallVolume n) *
        TauCeti.maximalFunction volume f x := by
  rw [meanOperatorENNReal_eq_lintegral_averagedKernel hφ hε hy ℙ hf.eNorm x]
  have h2 : (∫⁻ z, averagedKernelENNReal φ (jointLaw ℙ ε y hε hy : Measure _) (x - z) *
      ‖f z‖ₑ) ≤
      ENNReal.ofReal B * ∫⁻ z in Metric.ball x R, ‖f z‖ₑ ∂volume := by
    rw [← lintegral_indicator measurableSet_ball,
      ← lintegral_const_mul _ (hf.eNorm.indicator measurableSet_ball)]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ Metric.ball x R
    · have hxz : x - z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        rw [mem_ball_zero_iff, norm_sub_rev]
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hkz := hker (x - z)
      rw [Set.indicator_of_mem hxz, Pi.one_apply, mul_one] at hkz
      rw [Set.indicator_of_mem hz]
      gcongr
    · have hxz : x - z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        rw [mem_ball_zero_iff, norm_sub_rev]
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hkz := hker (x - z)
      rw [Set.indicator_of_notMem hxz, mul_zero, nonpos_iff_eq_zero] at hkz
      rw [hkz, Set.indicator_of_notMem hz, zero_mul, mul_zero]
  have h3 : ∫⁻ z in Metric.ball x R, ‖f z‖ₑ ∂volume ≤
      volume (Metric.ball x R) * TauCeti.maximalFunction volume f x :=
    TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hR measure_ball_ne_top
  have hvol : volume (Metric.ball x R) = ENNReal.ofReal (R ^ n * unitBallVolume n) := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)
    rw [Measure.addHaar_ball volume x hR.le, finrank_euclideanSpace_fin, unitBallVolume_def,
      Measure.real, ENNReal.ofReal_mul (pow_nonneg hR.le n),
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  refine h2.trans ?_
  calc
    ENNReal.ofReal B * ∫⁻ z in Metric.ball x R, ‖f z‖ₑ ∂volume
      ≤ ENNReal.ofReal B * (volume (Metric.ball x R) * TauCeti.maximalFunction volume f x) := by
        gcongr
    _ = ENNReal.ofReal (B * R ^ n * unitBallVolume n) * TauCeti.maximalFunction volume f x := by
        rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul hB, mul_assoc B]

private lemma averagedKernelENNReal_scaledIndicator_bound
    {n : ℕ} [NeZero n] {r A α β : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hα : 0 ≤ α) (hβ : 0 < β)
    {γ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : Measurable γ)
    (hγ_supp : ∀ p,
      p ∉ Set.Icc (0 : ℝ) r ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r → γ p = 0)
    (hγ_bound : ∀ p, 0 ≤ γ p ∧ γ p ≤ A / r ^ (n + 1))
    (u : EuclideanSpace ℝ (Fin n)) :
    averagedKernelENNReal (Set.indicator (Set.Ioo (0 : ℝ) β) (fun _ ↦ α))
      ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p))) u ≤
      ENNReal.ofReal (α * β ^ n * unitBallVolume n * A / r ^ n) *
        (Metric.ball 0 ((β + 1) * r)).indicator 1 u := by
  let φ := Set.indicator (Set.Ioo (0 : ℝ) β) (fun _ ↦ α)
  change averagedKernelENNReal φ
    ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p))) u ≤ _
  have hφ_meas : Measurable φ := measurable_const.indicator measurableSet_Ioo
  rw [averagedKernelENNReal_def]
  have hmeas_ker : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ p.1 (u - p.2))) := by
    simp only [dilateRadialKernel_apply]
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_fst.inv.pow_const n).mul
      (hφ_meas.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst))
  rw [lintegral_withDensity_eq_lintegral_mul (f := fun p ↦ ENNReal.ofReal (γ p))
    _ (ENNReal.measurable_ofReal.comp hγ_meas) hmeas_ker]
  simp only [Pi.mul_apply]
  have hmeas_prod : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (γ p) * ENNReal.ofReal (dilateRadialKernel n φ p.1 (u - p.2))) :=
    (ENNReal.measurable_ofReal.comp hγ_meas).mul hmeas_ker
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((β + 1) * r)
  · rw [Set.indicator_of_mem hu, Pi.one_apply, mul_one]
    have houter : (∫⁻ s, ∫⁻ y, ENNReal.ofReal (γ (s, y)) *
        ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) ∂volume ∂volume) ≤
        ∫⁻ _s in Set.Ioc (0 : ℝ) r,
          ENNReal.ofReal (α * β ^ n * unitBallVolume n * A / r ^ (n + 1)) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : s ∈ Set.Ioc (0 : ℝ) r
      · rw [Set.indicator_of_mem hs]
        have hs_pos : 0 < s := hs.1
        have hinner : (∫⁻ y, ENNReal.ofReal (γ (s, y)) *
            ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) ∂volume) ≤
            ∫⁻ _y in Metric.ball u (s * β),
              ENNReal.ofReal ((A / r ^ (n + 1)) * ((s⁻¹) ^ n * α)) ∂volume := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ Metric.ball u (s * β)
          · rw [Set.indicator_of_mem hy]
            have hγ_le : ENNReal.ofReal (γ (s, y)) ≤ ENNReal.ofReal (A / r ^ (n + 1)) :=
              ENNReal.ofReal_le_ofReal (hγ_bound (s, y)).2
            have hdil_le : ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) ≤
                ENNReal.ofReal ((s⁻¹) ^ n * α) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [dilateRadialKernel_def]
              have hφ_le : φ (‖u - y‖ / s) ≤ α := by
                by_cases hmem : ‖u - y‖ / s ∈ Set.Ioo (0 : ℝ) β
                · simp [φ, hmem]
                · simp [φ, hmem, hα]
              exact mul_le_mul_of_nonneg_left hφ_le (pow_nonneg (inv_nonneg.mpr hs_pos.le) n)
            rw [ENNReal.ofReal_mul (div_nonneg hA (pow_nonneg hr.le (n + 1)))]
            exact mul_le_mul' hγ_le hdil_le
          · rw [Set.indicator_of_notMem hy]
            have hφ0 : φ (‖u - y‖ / s) = 0 := by
              have hnot : ‖u - y‖ / s ∉ Set.Ioo (0 : ℝ) β := by
                intro hmem
                apply hy
                rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
                exact ((div_lt_iff₀ hs_pos).mp hmem.2).trans_eq (mul_comm β s)
              simp [φ, hnot]
            simp [hφ0]
        refine hinner.trans ?_
        have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
          Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)
        have hsb_nonneg : 0 ≤ s * β := mul_nonneg hs_pos.le hβ.le
        have hvol1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
            ENNReal.ofReal (unitBallVolume n) := by
          rw [unitBallVolume_def, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        rw [setLIntegral_const, Measure.addHaar_ball volume u hsb_nonneg,
          finrank_euclideanSpace_fin, hvol1, ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hA (pow_nonneg hr.le (n + 1)))
            (mul_nonneg (pow_nonneg (inv_nonneg.mpr hs_pos.le) n) hα)),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
            (div_nonneg hA (pow_nonneg hr.le (n + 1)))
            (mul_nonneg (pow_nonneg (inv_nonneg.mpr hs_pos.le) n) hα))
            (pow_nonneg hsb_nonneg n))]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hcancel : (s⁻¹) ^ n * (s * β) ^ n = β ^ n := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs_pos.ne', one_pow, one_mul]
        calc
          A / r ^ (n + 1) * ((s⁻¹) ^ n * α) * (s * β) ^ n * unitBallVolume n
            = α * ((s⁻¹) ^ n * (s * β) ^ n) * unitBallVolume n * A / r ^ (n + 1) := by ring
          _ = α * β ^ n * unitBallVolume n * A / r ^ (n + 1) := by rw [hcancel]
      · rw [Set.indicator_of_notMem hs]
        have hzero : ∀ y, ENNReal.ofReal (γ (s, y)) *
            ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) = 0 := by
          intro y
          rcases le_or_gt s 0 with hs0 | hs_gt
          · have hφ0 : φ (‖u - y‖ / s) = 0 := by
              have hle0 : ‖u - y‖ / s ≤ 0 := div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hs0
              simp [φ, not_lt_of_ge hle0]
            simp [hφ0]
          · have hsr : r < s := by
              by_contra hle
              exact hs ⟨hs_gt, not_lt.mp hle⟩
            have hγ0 : γ (s, y) = 0 := hγ_supp (s, y) (fun hmem ↦ not_lt_of_ge hmem.1.2 hsr)
            simp [hγ0]
        simp_rw [hzero]
        simp
    refine houter.trans ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα
        (pow_nonneg hβ.le n)) (unitBallVolume_pos n).le) hA) (pow_nonneg hr.le (n + 1)))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hr_ne : r ≠ 0 := hr.ne'
    calc
      α * β ^ n * unitBallVolume n * A / r ^ (n + 1) * r
        = α * β ^ n * unitBallVolume n * A / (r ^ n * r) * r := by rw [pow_succ]
      _ = α * β ^ n * unitBallVolume n * A / r ^ n := by field_simp [hr_ne]
  · rw [Set.indicator_of_notMem hu, mul_zero]
    have hu_ge : (β + 1) * r ≤ ‖u‖ := by
      simpa [mem_ball_zero_iff] using hu
    have hzero : ∀ s y, ENNReal.ofReal (γ (s, y)) *
        ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) = 0 := by
      intro s y
      by_cases hp : (s, y) ∈ Set.Icc (0 : ℝ) r ×ˢ Metric.closedBall 0 r
      · rcases eq_or_lt_of_le hp.1.1 with hs0 | hs_pos
        · dsimp only at hs0
          have hφ0 : φ (‖u - y‖ / s) = 0 := by
            rw [← hs0, div_zero]
            simp [φ]
          simp [hφ0]
        · have hnot : ‖u - y‖ / s ∉ Set.Ioo (0 : ℝ) β := by
            intro hmem
            have huy : ‖u - y‖ < s * β :=
              ((div_lt_iff₀ hs_pos).mp hmem.2).trans_eq (mul_comm β s)
            have hy_le : ‖y‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hp.2
            have hu_lt : ‖u‖ < (β + 1) * r := by
              calc
                ‖u‖ = ‖(u - y) + y‖ := by simp
                _ ≤ ‖u - y‖ + ‖y‖ := norm_add_le _ _
                _ < s * β + r := add_lt_add_of_lt_of_le huy hy_le
                _ ≤ r * β + r := by gcongr; exact hp.1.2
                _ = (β + 1) * r := by ring
            exact not_lt_of_ge hu_ge hu_lt
          have hφ0 : φ (‖u - y‖ / s) = 0 := by simp [φ, hnot]
          simp [hφ0]
      · simp [hγ_supp (s, y) hp]
    simp_rw [hzero]
    simp

end KernelReduction

section Theorem35

private lemma averagedKernelENNReal_map_scale
    {n : ℕ} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (π : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
    {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin n)) :
    averagedKernelENNReal φ
      (π.map (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (c⁻¹ * p.1, c⁻¹ • p.2))) x =
      ENNReal.ofReal (c ^ n) * averagedKernelENNReal φ π (c • x) := by
  rw [averagedKernelENNReal_def, averagedKernelENNReal_def]
  have hmeas_map :
      Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (c⁻¹ * p.1, c⁻¹ • p.2)) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_snd.const_smul c⁻¹)
  have hmeas_ker : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ p.1 (x - p.2))) := by
    simp only [dilateRadialKernel_apply]
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_fst.inv.pow_const n).mul
      (hφ.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst))
  have hmeas_ker_c : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ p.1 (c • x - p.2))) := by
    simp only [dilateRadialKernel_apply]
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_fst.inv.pow_const n).mul
      (hφ.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst))
  rw [lintegral_map hmeas_ker hmeas_map, ← lintegral_const_mul _ hmeas_ker_c]
  congr 1 with p
  dsimp only
  rw [← ENNReal.ofReal_mul (pow_nonneg hc.le n)]
  congr 1
  rw [dilateRadialKernel_def, dilateRadialKernel_def]
  have hnorm : ‖x - c⁻¹ • p.2‖ / (c⁻¹ * p.1) = ‖c • x - p.2‖ / p.1 := by
    have hvec : c • (x - c⁻¹ • p.2) = c • x - p.2 := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    calc
      ‖x - c⁻¹ • p.2‖ / (c⁻¹ * p.1)
        = (c * ‖x - c⁻¹ • p.2‖) / p.1 := by
            rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ c]
      _ = ‖c • (x - c⁻¹ • p.2)‖ / p.1 := by
            rw [norm_smul, Real.norm_of_nonneg hc.le]
      _ = ‖c • x - p.2‖ / p.1 := by rw [hvec]
  rw [hnorm, mul_inv, inv_inv, mul_pow]
  ring

/-- Pointwise upper bound on the averaged kernel `K₁(u)` for `φ = 𝟙_{(0, 1)}` when the joint
density `γ ≥ 0` is supported in `[0, α] × closedBall 0 β` and dominated by an integrable majorant
`g` on `(0, ∞)`: `K₁(u) ≤ V_n (∫₀^∞ g) 𝟙_{B(0, α + β)}(u)` for every `u ∈ ℝⁿ` (`u = 0` included). -/
theorem averagedKernelENNReal_selfSimilar_base_bound
    {n : ℕ} [NeZero n] {α β : ℝ}
    {γ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : Measurable γ)
    (hγ_nonneg : ∀ p, 0 ≤ γ p)
    (hγ_supp : ∀ p,
      p ∉ Set.Icc (0 : ℝ) α ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) β → γ p = 0)
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)))
    (hγ_le : ∀ s > 0, ∀ y, γ (s, y) ≤ g s)
    (u : EuclideanSpace ℝ (Fin n)) :
    averagedKernelENNReal (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
      ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p))) u ≤
      ENNReal.ofReal (unitBallVolume n * ∫ s in Set.Ioi (0 : ℝ), g s) *
        (Metric.ball 0 (α + β)).indicator 1 u := by
  let φ := Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
  change averagedKernelENNReal φ
    ((volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p))) u ≤ _
  have hφ_meas : Measurable φ := measurable_const.indicator measurableSet_Ioo
  rw [averagedKernelENNReal_def]
  have hmeas_ker : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (dilateRadialKernel n φ p.1 (u - p.2))) := by
    simp only [dilateRadialKernel_apply]
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_fst.inv.pow_const n).mul
      (hφ_meas.comp ((measurable_const.sub measurable_snd).norm.div measurable_fst))
  rw [lintegral_withDensity_eq_lintegral_mul (f := fun p ↦ ENNReal.ofReal (γ p))
    _ (ENNReal.measurable_ofReal.comp hγ_meas) hmeas_ker]
  simp only [Pi.mul_apply]
  have hmeas_prod : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (γ p) * ENNReal.ofReal (dilateRadialKernel n φ p.1 (u - p.2))) :=
    (ENNReal.measurable_ofReal.comp hγ_meas).mul hmeas_ker
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α + β)
  · rw [Set.indicator_of_mem hu, Pi.one_apply, mul_one]
    have houter : (∫⁻ s, ∫⁻ y, ENNReal.ofReal (γ (s, y)) *
        ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) ∂volume ∂volume) ≤
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (unitBallVolume n * g s) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_mono fun s ↦ ?_
      by_cases hs : s ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hs]
        have hs_pos : 0 < s := hs
        have hgs_nonneg : 0 ≤ g s := (hγ_nonneg (s, 0)).trans (hγ_le s hs_pos 0)
        by_cases hsα : s ≤ α
        · have hinner : (∫⁻ y, ENNReal.ofReal (γ (s, y)) *
              ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) ∂volume) ≤
              ∫⁻ _y in Metric.ball u s,
                ENNReal.ofReal (g s * (s⁻¹) ^ n) ∂volume := by
            rw [← lintegral_indicator measurableSet_ball]
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ Metric.ball u s
            · rw [Set.indicator_of_mem hy]
              have hγs : ENNReal.ofReal (γ (s, y)) ≤ ENNReal.ofReal (g s) :=
                ENNReal.ofReal_le_ofReal (hγ_le s hs_pos y)
              have hdil_le : ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) ≤
                  ENNReal.ofReal ((s⁻¹) ^ n) := by
                refine ENNReal.ofReal_le_ofReal ?_
                rw [dilateRadialKernel_def]
                have hφ_le : φ (‖u - y‖ / s) ≤ 1 := by
                  by_cases hmem : ‖u - y‖ / s ∈ Set.Ioo (0 : ℝ) 1
                  · simp [φ, hmem]
                  · simp [φ, hmem]
                exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hs_pos.le) n) hφ_le
              rw [ENNReal.ofReal_mul hgs_nonneg]
              exact mul_le_mul' hγs hdil_le
            · rw [Set.indicator_of_notMem hy]
              have hφ0 : φ (‖u - y‖ / s) = 0 := by
                have hnot : ‖u - y‖ / s ∉ Set.Ioo (0 : ℝ) 1 := by
                  intro hmem
                  apply hy
                  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
                  exact (div_lt_one hs_pos).mp hmem.2
                simp [φ, hnot]
              simp [hφ0]
          refine hinner.trans ?_
          have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
            Module.nontrivial_of_finrank_pos
              (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)
          have hvol1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
              ENNReal.ofReal (unitBallVolume n) := by
            rw [unitBallVolume_def, Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
          rw [setLIntegral_const, Measure.addHaar_ball volume u hs_pos.le,
            finrank_euclideanSpace_fin, hvol1, ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg hgs_nonneg
              (pow_nonneg (inv_nonneg.mpr hs_pos.le) n)),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hgs_nonneg
              (pow_nonneg (inv_nonneg.mpr hs_pos.le) n)) (pow_nonneg hs_pos.le n))]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          have hcancel : (s⁻¹) ^ n * s ^ n = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hs_pos.ne', one_pow]
          calc
            g s * (s⁻¹) ^ n * s ^ n * unitBallVolume n
              = g s * ((s⁻¹) ^ n * s ^ n) * unitBallVolume n := by ring
            _ = unitBallVolume n * g s := by rw [hcancel]; ring
        · push Not at hsα
          have hzero : ∀ y, ENNReal.ofReal (γ (s, y)) *
              ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) = 0 := by
            intro y
            have hγ0 : γ (s, y) = 0 := hγ_supp (s, y) (fun hmem ↦ not_lt_of_ge hmem.1.2 hsα)
            simp [hγ0]
          simp_rw [hzero]
          simp
      · rw [Set.indicator_of_notMem hs]
        have hs0 : s ≤ 0 := not_lt.mp hs
        have hzero : ∀ y, ENNReal.ofReal (γ (s, y)) *
            ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) = 0 := by
          intro y
          have hφ0 : φ (‖u - y‖ / s) = 0 := by
            have hle0 : ‖u - y‖ / s ≤ 0 := div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hs0
            simp [φ, not_lt_of_ge hle0]
          simp [hφ0]
        simp_rw [hzero]
        simp
    refine houter.trans ?_
    have hint_g : IntegrableOn (fun s ↦ unitBallVolume n * g s) (Set.Ioi (0 : ℝ)) :=
      hg_int.const_mul (unitBallVolume n)
    have hnonneg_g : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi (0 : ℝ)))]
        fun s ↦ unitBallVolume n * g s := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hgs_nonneg : 0 ≤ g s := (hγ_nonneg (s, 0)).trans (hγ_le s hs 0)
      exact mul_nonneg (unitBallVolume_pos n).le hgs_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g hnonneg_g, integral_const_mul]
  · rw [Set.indicator_of_notMem hu, mul_zero]
    have hu_ge : α + β ≤ ‖u‖ := by
      simpa [mem_ball_zero_iff] using hu
    have hzero : ∀ s y, ENNReal.ofReal (γ (s, y)) *
        ENNReal.ofReal (dilateRadialKernel n φ s (u - y)) = 0 := by
      intro s y
      by_cases hp : (s, y) ∈ Set.Icc (0 : ℝ) α ×ˢ Metric.closedBall 0 β
      · rcases eq_or_lt_of_le hp.1.1 with hs0 | hs_pos
        · dsimp only at hs0
          have hφ0 : φ (‖u - y‖ / s) = 0 := by
            rw [← hs0, div_zero]
            simp [φ]
          simp [hφ0]
        · have hnot : ‖u - y‖ / s ∉ Set.Ioo (0 : ℝ) 1 := by
            intro hmem
            have huy : ‖u - y‖ < s := (div_lt_one hs_pos).mp hmem.2
            have hy_le : ‖y‖ ≤ β := by simpa [mem_closedBall_zero_iff] using hp.2
            have hu_lt : ‖u‖ < α + β := by
              calc
                ‖u‖ = ‖(u - y) + y‖ := by simp
                _ ≤ ‖u - y‖ + ‖y‖ := norm_add_le _ _
                _ < s + β := add_lt_add_of_lt_of_le huy hy_le
                _ ≤ α + β := by linarith [hp.1.2]
            exact not_lt_of_ge hu_ge hu_lt
          have hφ0 : φ (‖u - y‖ / s) = 0 := by simp [φ, hnot]
          simp [hφ0]
      · simp [hγ_supp (s, y) hp]
    simp_rw [hzero]
    simp

private lemma integral_majorant_pos_of_probability
    {n : ℕ} {α β : ℝ}
    {γ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : Measurable γ)
    (hγ_nonneg : ∀ p, 0 ≤ γ p)
    (hγ_supp : ∀ p,
      p ∉ Set.Icc (0 : ℝ) α ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) β → γ p = 0)
    {π : Measure (ℝ × EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure π]
    (hπ : π = (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p)))
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)))
    (hγ_le : ∀ s > 0, ∀ y, γ (s, y) ≤ g s) :
    0 < ∫ s in Set.Ioi (0 : ℝ), g s := by
  have hnonneg_g : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g s := fun s hs ↦
    (hγ_nonneg (s, 0)).trans (hγ_le s hs 0)
  have hint_nonneg : 0 ≤ ∫ s in Set.Ioi (0 : ℝ), g s :=
    setIntegral_nonneg measurableSet_Ioi hnonneg_g
  refine lt_of_le_of_ne hint_nonneg (fun heq ↦ ?_)
  have hae0 : g =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 := by
    refine (setIntegral_eq_zero_iff_of_nonneg_ae ?_ hg_int).mp heq.symm
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall hnonneg_g
  have hae_s : ∀ᵐ s ∂volume, s ∈ Set.Ioi (0 : ℝ) → g s = 0 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hae0
    filter_upwards [hae0] with s hs hpos
    exact hs hpos
  have hlint_prod0 :
      (∫⁻ p : ℝ × EuclideanSpace ℝ (Fin n), ENNReal.ofReal (γ p) ∂(volume.prod volume)) = 0 := by
    rw [lintegral_prod (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (γ p))
      (ENNReal.measurable_ofReal.comp hγ_meas).aemeasurable]
    refine (lintegral_eq_zero_iff
      (Measurable.lintegral_prod_right (f := fun s y ↦ ENNReal.ofReal (γ (s, y)))
        (ENNReal.measurable_ofReal.comp hγ_meas))).mpr ?_
    have hvol0 : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [hae_s, compl_mem_ae_iff.mpr hvol0] with s hs hne0
    refine (lintegral_eq_zero_iff ((ENNReal.measurable_ofReal.comp hγ_meas).comp
      (measurable_const.prodMk measurable_id))).mpr
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, id_eq, Pi.zero_apply]
    rw [ENNReal.ofReal_eq_zero]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact (hγ_supp (s, y) (fun hmem ↦ not_le_of_gt hlt hmem.1.1)).le
    · exact (hγ_le s hgt y).trans (hs hgt).le
  have huniv : π Set.univ = 1 := measure_univ
  rw [hπ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hlint_prod0] at huniv
  exact zero_ne_one huniv

/-- For `φ = 𝟙_{(0, 1)}` (`n ≥ 1`) and self-similar joint laws `Π_j(E) = Π_1(j E)` (`1 ≤ j`)
whose initial law `Π_1` has nonnegative density `γ` supported in `[0, α] × closedBall 0 β` and
bounded by an integrable majorant `g` on `(0, ∞)`, `𝓜 f` is dominated pointwise by
`V_n (α + β)^n V_n (∫₀^∞ g) f^*`. -/
theorem randomMaximalOperator_le_maximalFunction_selfSimilar
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ : φ = Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : ∀ j, Measurable (y j))
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (hself : ∀ j : ℕ, 1 ≤ j →
      (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure _) =
        (jointLaw ℙ (ε 1) (y 1) (hε 1) (hy 1) : Measure _).map
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (((j : ℝ))⁻¹ * p.1, ((j : ℝ))⁻¹ • p.2)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {γ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : Measurable γ)
    (hγ_nonneg : ∀ p, 0 ≤ γ p)
    (hγ_supp : ∀ p,
      p ∉ Set.Icc (0 : ℝ) α ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) β → γ p = 0)
    (hjoint1 :
      (jointLaw ℙ (ε 1) (y 1) (hε 1) (hy 1) : Measure _) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p)))
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)))
    (hγ_le : ∀ s > 0, ∀ y, γ (s, y) ≤ g s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    randomMaximalOperator φ ε y ℙ f x ≤
      ENNReal.ofReal
        (unitBallVolume n * ((α + β) ^ n * unitBallVolume n) *
          ∫ s in Set.Ioi (0 : ℝ), g s) *
        TauCeti.maximalFunction volume f x := by
  subst hφ
  have hφ_meas : Measurable (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Ioo
  have hbase : ∀ u : EuclideanSpace ℝ (Fin n),
      averagedKernelENNReal (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
        (jointLaw ℙ (ε 1) (y 1) (hε 1) (hy 1) : Measure _) u ≤
        ENNReal.ofReal (unitBallVolume n * ∫ s in Set.Ioi (0 : ℝ), g s) *
          (Metric.ball 0 (α + β)).indicator 1 u := by
    intro u
    rw [hjoint1]
    exact averagedKernelENNReal_selfSimilar_base_bound hγ_meas hγ_nonneg hγ_supp hg_int
      hγ_le u
  have hg_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), g s :=
    integral_majorant_pos_of_probability hγ_meas hγ_nonneg hγ_supp hjoint1 hg_int hγ_le
  have hB1_nonneg : 0 ≤ unitBallVolume n * ∫ s in Set.Ioi (0 : ℝ), g s :=
    mul_nonneg (unitBallVolume_pos n).le hg_pos.le
  rw [randomMaximalOperator_def]
  refine iSup₂_le fun j hj_pos ↦ ?_
  have hj_real : (0 : ℝ) < j := Nat.cast_pos.mpr hj_pos
  have hker_j : ∀ u : EuclideanSpace ℝ (Fin n),
      averagedKernelENNReal (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
        (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure _) u ≤
        ENNReal.ofReal ((j : ℝ) ^ n * (unitBallVolume n * ∫ s in Set.Ioi (0 : ℝ), g s)) *
          (Metric.ball 0 ((α + β) / (j : ℝ))).indicator 1 u := by
    intro u
    rw [hself j hj_pos, averagedKernelENNReal_map_scale hφ_meas _ hj_real u]
    have hmul : ENNReal.ofReal ((j : ℝ) ^ n) *
        averagedKernelENNReal (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
          (jointLaw ℙ (ε 1) (y 1) (hε 1) (hy 1) : Measure _) ((j : ℝ) • u) ≤
        ENNReal.ofReal ((j : ℝ) ^ n) *
          (ENNReal.ofReal (unitBallVolume n * ∫ s in Set.Ioi (0 : ℝ), g s) *
            (Metric.ball 0 (α + β)).indicator 1 ((j : ℝ) • u)) := by
      gcongr
      exact hbase ((j : ℝ) • u)
    refine hmul.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hj_real.le n)]
    by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((α + β) / (j : ℝ))
    · have hju : (j : ℝ) • u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α + β) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hj_real.le]
        rw [mem_ball_zero_iff, lt_div_iff₀ hj_real, mul_comm] at hu
        exact hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hju, Pi.one_apply, Pi.one_apply]
    · have hju : (j : ℝ) • u ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (α + β) := by
        rw [mem_ball_zero_iff] at hu ⊢
        push Not at hu ⊢
        rw [norm_smul, Real.norm_of_nonneg hj_real.le, mul_comm]
        exact (div_le_iff₀ hj_real).mp hu
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hju, mul_zero]
  have hdom_j := meanOperatorENNReal_le_of_averagedKernel_le hφ_meas (hε j) (hy j) ℙ
    (R := (α + β) / (j : ℝ))
    (B := (j : ℝ) ^ n * (unitBallVolume n * ∫ s in Set.Ioi (0 : ℝ), g s))
    (div_pos (add_pos hα hβ) hj_real)
    (mul_nonneg (pow_nonneg hj_real.le n) hB1_nonneg)
    hker_j hf x
  refine hdom_j.trans_eq ?_
  congr 2
  have hj_ne : (j : ℝ) ≠ 0 := hj_real.ne'
  calc
    (j : ℝ) ^ n * (unitBallVolume n * ∫ s in Set.Ioi (0 : ℝ), g s) *
        ((α + β) / (j : ℝ)) ^ n * unitBallVolume n
      = ((j : ℝ) ^ n * ((j : ℝ)⁻¹) ^ n) *
          (unitBallVolume n * ((α + β) ^ n * unitBallVolume n) *
            ∫ s in Set.Ioi (0 : ℝ), g s) := by
          rw [div_eq_mul_inv, mul_pow]
          ring
    _ = unitBallVolume n * ((α + β) ^ n * unitBallVolume n) *
          ∫ s in Set.Ioi (0 : ℝ), g s := by
          rw [← mul_pow, mul_inv_cancel₀ hj_ne, one_pow, one_mul]

/-- Under the self-similar joint density hypotheses of
`randomMaximalOperator_le_maximalFunction_selfSimilar`, `𝓜` is of weak type `(1, 1)`. -/
theorem weakTypeOneOne_randomMaximalOperator_selfSimilar_indicator
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ : φ = Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : ∀ j, Measurable (y j))
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (hself : ∀ j : ℕ, 1 ≤ j →
      (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure _) =
        (jointLaw ℙ (ε 1) (y 1) (hε 1) (hy 1) : Measure _).map
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (((j : ℝ))⁻¹ * p.1, ((j : ℝ))⁻¹ • p.2)))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {γ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : Measurable γ)
    (hγ_nonneg : ∀ p, 0 ≤ γ p)
    (hγ_supp : ∀ p,
      p ∉ Set.Icc (0 : ℝ) α ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) β → γ p = 0)
    (hjoint1 :
      (jointLaw ℙ (ε 1) (y 1) (hε 1) (hy 1) : Measure _) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p)))
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)))
    (hγ_le : ∀ s > 0, ∀ y, γ (s, y) ≤ g s) :
    IsWeakTypeOneOne (randomMaximalOperator φ ε y ℙ) := by
  have hg_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), g s :=
    integral_majorant_pos_of_probability hγ_meas hγ_nonneg hγ_supp hjoint1 hg_int hγ_le
  have hC_pos : 0 < unitBallVolume n * ((α + β) ^ n * unitBallVolume n) *
      ∫ s in Set.Ioi (0 : ℝ), g s :=
    mul_pos (mul_pos (unitBallVolume_pos n)
      (mul_pos (pow_pos (add_pos hα hβ) n) (unitBallVolume_pos n))) hg_pos
  let C : ℝ≥0 := ⟨_, hC_pos.le⟩
  refine isWeakTypeOneOne_of_le_maximalFunction (C := C) hC_pos fun f hf x ↦ ?_
  have hdom := randomMaximalOperator_le_maximalFunction_selfSimilar hφ hε hy ℙ
    hself hα hβ hγ_meas hγ_nonneg hγ_supp hjoint1 hg_int hγ_le hf x
  rwa [ENNReal.ofReal_eq_coe_nnreal hC_pos.le] at hdom

end Theorem35

section Theorem36AndCorollary37

/-- For `φ = 𝟙_{(0, 1)}` (`n ≥ 1`) and joint densities `γ_j` supported in `[0, r_j] × ball 0 r_j`
(`r_j > 0`) with `0 ≤ γ_j ≤ A / r_j^(n+1)` (`A > 0`), the randomized maximal operator satisfies
`𝓜 f(x) ≤ 2^n A V_n^2 f^*(x)` for every measurable `f` and `x`. -/
theorem randomMaximalOperator_le_maximalFunction_indicator
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ : φ = Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : ∀ j, Measurable (y j))
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {A : ℝ} (hA : 0 < A)
    {γ : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : ∀ j, Measurable (γ j))
    (hjoint : ∀ j,
      (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure _) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ j p)))
    (hγ_supp : ∀ j p,
      p ∉ Set.Icc (0 : ℝ) (r j) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r j) → γ j p = 0)
    (hγ_bound : ∀ j p, 0 ≤ γ j p ∧ γ j p ≤ A / (r j) ^ (n + 1))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    randomMaximalOperator φ ε y ℙ f x ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * A * unitBallVolume n ^ 2) *
        TauCeti.maximalFunction volume f x := by
  subst hφ
  have hφ_meas : Measurable (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Ioo
  rw [randomMaximalOperator_def]
  refine iSup₂_le fun j _ ↦ ?_
  have hker : ∀ u : EuclideanSpace ℝ (Fin n),
      averagedKernelENNReal (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
        (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure _) u ≤
        ENNReal.ofReal (unitBallVolume n * A / (r j) ^ n) *
          (Metric.ball 0 (2 * r j)).indicator 1 u := by
    intro u
    rw [hjoint j]
    have hsupp_closed : ∀ p,
        p ∉ Set.Icc (0 : ℝ) (r j) ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r j) → γ j p = 0 := fun p hp ↦
      hγ_supp j p fun hmem ↦ hp ⟨hmem.1, Metric.ball_subset_closedBall hmem.2⟩
    simpa [one_mul, one_pow, one_add_one_eq_two] using
      averagedKernelENNReal_scaledIndicator_bound (hr j) hA.le zero_le_one zero_lt_one
        (hγ_meas j) hsupp_closed (hγ_bound j) u
  have hdom := meanOperatorENNReal_le_of_averagedKernel_le hφ_meas (hε j) (hy j) ℙ
    (R := 2 * r j) (B := unitBallVolume n * A / (r j) ^ n)
    (mul_pos (by norm_num) (hr j))
    (div_nonneg (mul_nonneg (unitBallVolume_pos n).le hA.le) (pow_nonneg (hr j).le n))
    hker hf x
  refine hdom.trans_eq ?_
  congr 2
  have hr_ne : (r j) ^ n ≠ 0 := pow_ne_zero n (hr j).ne'
  calc
    unitBallVolume n * A / (r j) ^ n * (2 * r j) ^ n * unitBallVolume n
      = (2 : ℝ) ^ n * A * unitBallVolume n ^ 2 * ((r j) ^ n / (r j) ^ n) := by
          rw [mul_pow]
          ring
    _ = (2 : ℝ) ^ n * A * unitBallVolume n ^ 2 := by
          rw [div_self hr_ne, mul_one]

/-- Under the joint density support and `L^∞` hypotheses of
`randomMaximalOperator_le_maximalFunction_indicator`, `𝓜` is of weak type `(1, 1)`. -/
theorem weakTypeOneOne_randomMaximalOperator_indicator
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {φ : ℝ → ℝ} (hφ : φ = Set.indicator (Set.Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)))
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : ∀ j, Measurable (y j))
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {A : ℝ} (hA : 0 < A)
    {γ : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : ∀ j, Measurable (γ j))
    (hjoint : ∀ j,
      (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure _) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ j p)))
    (hγ_supp : ∀ j p,
      p ∉ Set.Icc (0 : ℝ) (r j) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r j) → γ j p = 0)
    (hγ_bound : ∀ j p, 0 ≤ γ j p ∧ γ j p ≤ A / (r j) ^ (n + 1)) :
    IsWeakTypeOneOne (randomMaximalOperator φ ε y ℙ) := by
  have hC_pos : 0 < (2 : ℝ) ^ n * A * unitBallVolume n ^ 2 :=
    mul_pos (mul_pos (pow_pos (by norm_num) n) hA) (pow_pos (unitBallVolume_pos n) 2)
  let C : ℝ≥0 := ⟨_, hC_pos.le⟩
  refine isWeakTypeOneOne_of_le_maximalFunction (C := C) hC_pos fun f hf x ↦ ?_
  have hdom := randomMaximalOperator_le_maximalFunction_indicator hφ hε hy ℙ
    hr hA hγ_meas hjoint hγ_supp hγ_bound hf x
  rwa [ENNReal.ofReal_eq_coe_nnreal hC_pos.le] at hdom

/-- Single-stage Hardy–Littlewood maximal bound for the scaled indicator profile
`α 𝟙_{(0, β)}`. -/
theorem meanOperatorENNReal_le_maximalFunction_scaledIndicator
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    {ε : Ω → ℝ} (hε : Measurable ε)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : Measurable y)
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {r : ℝ} (hr : 0 < r)
    {A : ℝ} (hA : 0 < A)
    {γ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : Measurable γ)
    (hjoint :
      (jointLaw ℙ ε y hε hy : Measure _) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ p)))
    (hγ_supp : ∀ p,
      p ∉ Set.Icc (0 : ℝ) r ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r → γ p = 0)
    (hγ_bound : ∀ p, 0 ≤ γ p ∧ γ p ≤ A / r ^ (n + 1))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    meanOperatorENNReal (Set.indicator (Set.Ioo (0 : ℝ) β) (fun _ ↦ α)) ε y ℙ
        (fun z ↦ ‖f z‖ₑ) x ≤
      ENNReal.ofReal (α * β ^ n * (β + 1) ^ n * A * unitBallVolume n ^ 2) *
        TauCeti.maximalFunction volume f x := by
  let φ := Set.indicator (Set.Ioo (0 : ℝ) β) (fun _ ↦ α)
  have hφ_meas : Measurable φ := measurable_const.indicator measurableSet_Ioo
  have hker : ∀ u : EuclideanSpace ℝ (Fin n),
      averagedKernelENNReal φ (jointLaw ℙ ε y hε hy : Measure _) u ≤
        ENNReal.ofReal (α * β ^ n * unitBallVolume n * A / r ^ n) *
          (Metric.ball 0 ((β + 1) * r)).indicator 1 u := by
    intro u
    rw [hjoint]
    exact averagedKernelENNReal_scaledIndicator_bound hr hA.le hα hβ
      hγ_meas hγ_supp hγ_bound u
  have hdom := meanOperatorENNReal_le_of_averagedKernel_le hφ_meas hε hy ℙ
    (R := (β + 1) * r) (B := α * β ^ n * unitBallVolume n * A / r ^ n)
    (mul_pos (add_pos hβ zero_lt_one) hr)
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα (pow_nonneg hβ.le n))
      (unitBallVolume_pos n).le) hA.le) (pow_nonneg hr.le n))
    hker hf x
  refine hdom.trans_eq ?_
  congr 2
  have hr_ne : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
  calc
    α * β ^ n * unitBallVolume n * A / r ^ n * ((β + 1) * r) ^ n * unitBallVolume n
      = α * β ^ n * (β + 1) ^ n * A * unitBallVolume n ^ 2 * (r ^ n / r ^ n) := by
          rw [mul_pow]
          ring
    _ = α * β ^ n * (β + 1) ^ n * A * unitBallVolume n ^ 2 := by
          rw [div_self hr_ne, mul_one]

/-- For the scaled indicator profile `φ_{α, β} = α 𝟙_{(0, β)}` (`α > 0`, `β > 0`) and joint
densities `γ_j` supported in `[0, r_j] × ball 0 r_j` (`r_j > 0`) with `0 ≤ γ_j ≤ A / r_j^(n+1)`,
`𝓜 f(x) ≤ α β^n (β + 1)^n A V_n^2 f^*(x)` for every measurable `f` and `x`. -/
theorem randomMaximalOperator_le_maximalFunction_scaledIndicator
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {φ : ℝ → ℝ} (hφ : φ = Set.indicator (Set.Ioo (0 : ℝ) β) (fun _ ↦ α))
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : ∀ j, Measurable (y j))
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {A : ℝ} (hA : 0 < A)
    {γ : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : ∀ j, Measurable (γ j))
    (hjoint : ∀ j,
      (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure _) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ j p)))
    (hγ_supp : ∀ j p,
      p ∉ Set.Icc (0 : ℝ) (r j) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r j) → γ j p = 0)
    (hγ_bound : ∀ j p, 0 ≤ γ j p ∧ γ j p ≤ A / (r j) ^ (n + 1))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin n)) :
    randomMaximalOperator φ ε y ℙ f x ≤
      ENNReal.ofReal (α * β ^ n * (β + 1) ^ n * A * unitBallVolume n ^ 2) *
        TauCeti.maximalFunction volume f x := by
  subst hφ
  rw [randomMaximalOperator_def]
  refine iSup₂_le fun j _ ↦ ?_
  refine meanOperatorENNReal_le_maximalFunction_scaledIndicator
    hα.le hβ (hε j) (hy j) ℙ (hr j) hA (hγ_meas j) (hjoint j) ?_ (hγ_bound j) hf x
  exact fun p hp ↦ hγ_supp j p fun hmem ↦ hp ⟨hmem.1, Metric.ball_subset_closedBall hmem.2⟩

/-- For the scaled indicator profile `φ = α 𝟙_{(0, β)}` (`α > 0`, `β > 0`) and joint densities
supported in `[0, r_j] × ball 0 r_j` with `0 ≤ γ_j ≤ A / r_j^(n+1)`, `𝓜` is of weak type
`(1, 1)`. -/
theorem weakTypeOneOne_randomMaximalOperator_scaledIndicator
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {φ : ℝ → ℝ} (hφ : φ = Set.indicator (Set.Ioo (0 : ℝ) β) (fun _ ↦ α))
    {ε : ℕ → Ω → ℝ} (hε : ∀ j, Measurable (ε j))
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : ∀ j, Measurable (y j))
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {A : ℝ} (hA : 0 < A)
    {γ : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hγ_meas : ∀ j, Measurable (γ j))
    (hjoint : ∀ j,
      (jointLaw ℙ (ε j) (y j) (hε j) (hy j) : Measure _) =
        (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (γ j p)))
    (hγ_supp : ∀ j p,
      p ∉ Set.Icc (0 : ℝ) (r j) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r j) → γ j p = 0)
    (hγ_bound : ∀ j p, 0 ≤ γ j p ∧ γ j p ≤ A / (r j) ^ (n + 1)) :
    IsWeakTypeOneOne (randomMaximalOperator φ ε y ℙ) := by
  have hC_pos : 0 < α * β ^ n * (β + 1) ^ n * A * unitBallVolume n ^ 2 :=
    mul_pos (mul_pos (mul_pos (mul_pos hα (pow_pos hβ n))
      (pow_pos (add_pos hβ zero_lt_one) n)) hA) (pow_pos (unitBallVolume_pos n) 2)
  let C : ℝ≥0 := ⟨_, hC_pos.le⟩
  refine isWeakTypeOneOne_of_le_maximalFunction (C := C) hC_pos fun f hf x ↦ ?_
  have hdom := randomMaximalOperator_le_maximalFunction_scaledIndicator hα hβ hφ hε hy ℙ
    hr hA hγ_meas hjoint hγ_supp hγ_bound hf x
  rwa [ENNReal.ofReal_eq_coe_nnreal hC_pos.le] at hdom

end Theorem36AndCorollary37

end Papers.arxiv_2101_07867
