module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Dyda, Juha Lehrbäck, Antti V.
   Vähäkangas, "Fractional Poincar\'e and localized Hardy inequalities on metric spaces",
   arXiv:2108.07209, https://arxiv.org/abs/2108.07209, DOI:
   https://doi.org/10.1515/acv-2021-0069. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Basic
public import Papers.arxiv_2108_07209.BoundaryPoincare

import PaperLib.Analysis.MetricMeasure.MaximalFunction
import PaperLib.Analysis.MetricMeasure.PoincareInequality
import TauCeti.MeasureTheory.Integral.Average

/-!
# Pointwise and Localized Integral Fractional Hardy Inequalities

Formalization of Section 5 (`\label{s.hardy}`, lines 1540–1693) of Dyda, Lehrbäck, and
Vähäkangas, *Fractional Poincaré and localized Hardy inequalities on metric spaces*
(`arXiv:2108.07209`), using standard Lean axioms:
* Theorem 5.1 (`\label{t.pointwise}`, `\eqref{eq.to_three}`):
  `SupportsFractionalPoincareWith.exists_pointwise_fractionalHardy` and
  `SupportsFractionalPoincare.exists_pointwise_fractionalHardy`.
* Theorem 5.2 (`\label{t.integrated}`):
  `IsOpenBallDoublingWith.exists_integrated_fractionalHardy` and
  `exists_integrated_fractionalHardy`.
* Concrete non-vacuity instantiations on `(ℝ, volume)` (`E = {0, 1}`) and
  `(EuclideanSpace ℝ (Fin 2), volume)` (`E = {x | x 0 = 0}`):
  `exists_integrated_fractionalHardy_pair_zero_one_real` and
  `exists_integrated_fractionalHardy_coordZeroHyperplane_fin_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

/-! ### 1. Auxiliary Estimates for Fractional Maximal Averages and Dyadic Chains -/

section Auxiliary

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma ball_slobodeckij_rpow_le_fractionalMaximal {μ : Measure X} {c_D C_vol : ℝ≥0}
    (hD : IsOpenBallDoublingWith c_D μ) {α s p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) {x : X}
    {r ρ : ℝ} (hρ : 0 < ρ) {A : Set X} (hA_meas : MeasurableSet A)
    (hA_loc : A ⊆ Metric.ball x ρ) (hloc_B : Metric.ball x ρ ⊆ Metric.ball x r)
    (hvol : μ (Metric.ball x ρ) ≤ (C_vol : ℝ≥0∞) * μ A) (u : X → ℝ) :
    ENNReal.ofReal (ρ ^ s) *
        (⨍⁻ y in A, fractionalSlobodeckijGrad μ s t A u y ^ p ∂μ) ^ (1 / p) ≤
      ((C_vol ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (ρ ^ (s - α)) *
        (MeasureTheory.fractionalMaximalFunction μ (α * p)
          ((Metric.ball x r).indicator
            (fun y ↦ fractionalSlobodeckijGrad μ s t (Metric.ball x r) u y ^ p)) x) ^ (1 / p) := by
  let B : Set X := Metric.ball x r
  let B_loc : Set X := Metric.ball x ρ
  let g : X → ℝ≥0∞ := B.indicator (fun y ↦ fractionalSlobodeckijGrad μ s t B u y ^ p)
  have hA_B : A ⊆ B := hA_loc.trans hloc_B
  have hBloc_top : μ B_loc ≠ ∞ := hD.measure_ball_ne_top x hρ
  have havg_A : ⨍⁻ y in A, fractionalSlobodeckijGrad μ s t A u y ^ p ∂μ ≤
      (C_vol : ℝ≥0∞) * ⨍⁻ y in B_loc, g y ∂μ := by
    have hpt : ∀ y ∈ A, fractionalSlobodeckijGrad μ s t A u y ^ p ≤ g y := fun y hy ↦ by
      dsimp only [g]
      rw [Set.indicator_of_mem (hA_B hy)]
      exact ENNReal.rpow_le_rpow (fractionalSlobodeckijGrad_mono_set μ s ht hA_B u y) hp.le
    have h1 : ⨍⁻ y in A, fractionalSlobodeckijGrad μ s t A u y ^ p ∂μ ≤ ⨍⁻ y in A, g y ∂μ := by
      rw [setLAverage_eq, setLAverage_eq]
      exact ENNReal.div_le_div_right (setLIntegral_mono' hA_meas hpt) _
    refine h1.trans
      ((TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hA_loc hBloc_top).trans ?_)
    have hdiv : μ B_loc / μ A ≤ (C_vol : ℝ≥0∞) := ENNReal.div_le_of_le_mul hvol
    gcongr
  have hpow_avg : (⨍⁻ y in A, fractionalSlobodeckijGrad μ s t A u y ^ p ∂μ) ^ (1 / p) ≤
      ((C_vol ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * (⨍⁻ y in B_loc, g y ∂μ) ^ (1 / p) := by
    have hle := (ENNReal.rpow_le_rpow havg_A (one_div_nonneg.mpr hp.le)).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le))
    rwa [← ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr hp.le)] at hle
  have hρ_split : ENNReal.ofReal (ρ ^ s) =
      ENNReal.ofReal (ρ ^ (s - α)) * (ENNReal.ofReal (ρ ^ (α * p))) ^ (1 / p) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hρ _), ← Real.rpow_mul hρ.le,
      mul_assoc, mul_one_div_cancel hp.ne', mul_one,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), ← Real.rpow_add hρ, sub_add_cancel]
  have hmax_Bloc : ENNReal.ofReal (ρ ^ (α * p)) * ⨍⁻ y in B_loc, g y ∂μ ≤
      MeasureTheory.fractionalMaximalFunction μ (α * p) g x := by
    simpa only [B_loc, eNorm_eq_self] using
      MeasureTheory.mul_setLAverage_le_fractionalMaximalFunction μ (α * p) g x hρ
  calc ENNReal.ofReal (ρ ^ s) *
        (⨍⁻ y in A, fractionalSlobodeckijGrad μ s t A u y ^ p ∂μ) ^ (1 / p)
    _ ≤ (ENNReal.ofReal (ρ ^ (s - α)) * (ENNReal.ofReal (ρ ^ (α * p))) ^ (1 / p)) *
          (((C_vol ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * (⨍⁻ y in B_loc, g y ∂μ) ^ (1 / p)) := by
        rw [hρ_split]; gcongr
    _ = ((C_vol ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (ρ ^ (s - α)) *
          (ENNReal.ofReal (ρ ^ (α * p)) * ⨍⁻ y in B_loc, g y ∂μ) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le)]; ring
    _ ≤ ((C_vol ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (ρ ^ (s - α)) *
          (MeasureTheory.fractionalMaximalFunction μ (α * p) g x) ^ (1 / p) := by
        gcongr

private lemma enorm_sub_ball_setAverage_le_tsum [CompleteSpace X] [OpensMeasurableSpace X]
    {c_D : ℝ≥0} {μ : Measure X} (hD : IsOpenBallDoublingWith c_D μ) {u : X → ℝ} (hu : Continuous u)
    (x : X) {r : ℝ} (hr : 0 < r) :
    ‖u x - ⨍ y in Metric.ball x r, u y ∂μ‖ₑ ≤
      (c_D : ℝ≥0∞) * ∑' j : ℕ,
        ⨍⁻ y in Metric.ball x ((2⁻¹ : ℝ) ^ j * r),
          ‖u y - ⨍ z in Metric.ball x ((2⁻¹ : ℝ) ^ j * r), u z ∂μ‖ₑ ∂μ := by
  have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
  let ρ : ℕ → ℝ := fun j ↦ (2⁻¹ : ℝ) ^ j * r
  let B : ℕ → Set X := fun j ↦ Metric.ball x (ρ j)
  let a : ℕ → ℝ := fun j ↦ ⨍ y in B j, u y ∂μ
  have hρ_pos : ∀ j : ℕ, 0 < ρ j := fun j ↦ mul_pos (by positivity) hr
  have hρ_tendsto : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const r,
        .of_forall hρ_pos⟩
  have hleb : IsOpenBallLebesguePoint μ u x :=
    hu.continuousAt.isOpenBallLebesguePoint (.of_forall fun _ ↦ hu.aestronglyMeasurable.restrict)
  have ha_tendsto : Tendsto a atTop (𝓝 (u x)) := hleb.comp hρ_tendsto
  have hstep : ∀ j : ℕ,
      ‖a (j + 1) - a j‖ₑ ≤ (c_D : ℝ≥0∞) * ⨍⁻ y in B j, ‖u y - a j‖ₑ ∂μ := fun j ↦ by
    have hsub : B (j + 1) ⊆ B j := Metric.ball_subset_ball (by
      dsimp only [ρ]; rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) j])
    have h2ρ : ρ j = 2 * ρ (j + 1) := by dsimp only [ρ]; rw [pow_succ]; ring
    have hvol : μ (B j) ≤ (c_D : ℝ≥0∞) * μ (B (j + 1)) := by
      dsimp only [B]; rw [h2ρ]; exact hD.measure_ball_two_mul_le x (hρ_pos (j + 1))
    have hu_int : IntegrableOn u (B (j + 1)) μ :=
      (integrableOnBalls_of_continuous μ hu) x (hρ_pos (j + 1))
    refine (TauCeti.enorm_setAverage_sub_le_setLAverage hu_int.aestronglyMeasurable
      (hD.measure_ball_ne_zero x (hρ_pos (j + 1)))
      (hD.measure_ball_ne_top x (hρ_pos (j + 1))) (a j)).trans ?_
    refine (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hsub
      (hD.measure_ball_ne_top x (hρ_pos j))).trans ?_
    have hdiv : μ (B j) / μ (B (j + 1)) ≤ (c_D : ℝ≥0∞) := ENNReal.div_le_of_le_mul hvol
    gcongr
  have hfin : ∀ N : ℕ, ‖a N - a 0‖ₑ ≤ ∑' j : ℕ, ‖a (j + 1) - a j‖ₑ := by
    intro N
    have hsum : ‖a N - a 0‖ₑ ≤ ∑ j ∈ Finset.range N, ‖a (j + 1) - a j‖ₑ := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        calc ‖a (n + 1) - a 0‖ₑ
          _ = ‖(a (n + 1) - a n) + (a n - a 0)‖ₑ := by ring_nf
          _ ≤ ‖a (n + 1) - a n‖ₑ + ‖a n - a 0‖ₑ := eNorm_add_le _ _
          _ ≤ ∑ j ∈ Finset.range n, ‖a (j + 1) - a j‖ₑ + ‖a (n + 1) - a n‖ₑ := by
              rw [add_comm]; gcongr
    exact hsum.trans (sum_le_tsum _)
  have hlim_norm : Tendsto (fun N ↦ ‖a N - a 0‖ₑ) atTop (𝓝 ‖u x - a 0‖ₑ) :=
    (continuous_eNorm.tendsto _).comp (ha_tendsto.sub tendsto_const_nhds)
  have ha0 : a 0 = ⨍ y in Metric.ball x r, u y ∂μ := by simp [a, B, ρ]
  rw [← ha0]
  calc ‖u x - a 0‖ₑ
    _ ≤ ∑' j : ℕ, ‖a (j + 1) - a j‖ₑ := le_of_tendsto' hlim_norm hfin
    _ ≤ ∑' j : ℕ, (c_D : ℝ≥0∞) * ⨍⁻ y in B j, ‖u y - a j‖ₑ ∂μ := tsum_le_tsum hstep
    _ = (c_D : ℝ≥0∞) * ∑' j : ℕ, ⨍⁻ y in B j, ‖u y - a j‖ₑ ∂μ := ENNReal.tsum_mul_left

end Auxiliary

/-! ### 2. Pointwise Fractional Hardy Inequality (`\label{t.pointwise}`) -/

section PointwiseHardy

variable {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- Pointwise fractional Hardy inequality (`\label{t.pointwise}`, `\eqref{eq.to_three}`, `main.tex`
lines 1556–1637): if `X` is complete, `μ` is open-ball doubling and reverse doubling, `X`
supports a fractional `(s, q, p, t)`-Poincaré inequality (`1 ≤ p ≤ q`, `α < s < 1`, `1 ≤ t`), and
`E` is closed with `upperAssouadCodim μ E < ENNReal.ofReal (s * p)`, then for every continuous
`u : X → ℝ` vanishing on `E` and every `x` with `0 < infDist x E` and
`ENNReal.ofReal (infDist x E) < ediam E`,
`|u(x)| ≤ C * d(x, E)^{s - α} * (M_{α p}(1_B g_{u,s,t,B}^p)(x))^{1/p}`
where `B = ball x (2 * d(x, E))`. -/
theorem SupportsFractionalPoincareWith.exists_pointwise_fractionalHardy {c_D c_P c_R : ℝ≥0}
    {μ : Measure X} {α s q p t lam κ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hαs : α < s) (hs1 : s < 1)
    (ht : 1 ≤ t) (hD : IsOpenBallDoublingWith c_D μ)
    (hP : SupportsFractionalPoincareWith s q p t c_P lam μ)
    (hRD : IsReverseDoublingDecayWith κ c_R μ) {E : Set X} (hE : IsClosed E)
    (hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * p)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : X → ℝ), Continuous u → (∀ x ∈ E, u x = 0) →
      ∀ x : X, 0 < Metric.infDist x E → ENNReal.ofReal (Metric.infDist x E) < Metric.ediam E →
        let B := Metric.ball x (2 * Metric.infDist x E)
        ‖u x‖ₑ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (Metric.infDist x E ^ (s - α)) *
          (MeasureTheory.fractionalMaximalFunction μ (α * p)
            (B.indicator (fun y ↦ fractionalSlobodeckijGrad μ s t B u y ^ p)) x) ^ (1 / p) := by
  have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hsα_pos : 0 < s - α := sub_pos.mpr hαs
  have hsp_pos : 0 < s * p := ENNReal.ofReal_pos.mp (zero_le.trans_lt hcodim)
  have hs0 : 0 < s := pos_of_mul_pos_left hsp_pos hp_pos.le
  have hlam : 1 ≤ lam := hP.2.1
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨C_bdry, hC_bdry, hbdry⟩ :=
    hP.exists_boundary_poincare hp hpq hs0 hs1 ht hD hRD hE hcodim
  have hP1 := hD.supportsFractionalPoincareWith_one le_rfl hp ht (le_min hp ht) hs0
  let c_P1 : ℝ≥0 := (2 : ℝ≥0) ^ s * (c_D ^ 2) ^ (1 / t)
  let k₀ : ℕ := Nat.clog 2 (Nat.ceil (8 * lam))
  let C_2 : ℝ≥0 := Real.toNNReal ((2 : ℝ) ^ (s - α))
  let S_α : ℝ≥0 := Real.toNNReal ((1 - (2⁻¹ : ℝ) ^ (s - α))⁻¹)
  let K₁ : ℝ≥0 := c_D * c_P1 * C_2 * S_α
  let K₂ : ℝ≥0 := c_D ^ k₀ * c_P1 * C_2
  let K₃ : ℝ≥0 := C_bdry ^ (1 / p) * (c_D ^ k₀) ^ (1 / p) * C_2
  have hC2_pos : 0 < C_2 := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)
  have hSα_pos : 0 < S_α := by
    refine Real.toNNReal_pos.mpr (inv_pos.mpr (sub_pos.mpr ?_))
    exact Real.rpow_lt_one (by positivity) (by norm_num) hsα_pos
  have hK₁_pos : 0 < K₁ := mul_pos (mul_pos (mul_pos hD.pos hP1.1) hC2_pos) hSα_pos
  have hK₂_pos : 0 < K₂ := mul_pos (mul_pos (pow_pos hD.pos k₀) hP1.1) hC2_pos
  have hK₃_pos : 0 < K₃ :=
    mul_pos (mul_pos (NNReal.rpow_pos hC_bdry) (NNReal.rpow_pos (pow_pos hD.pos k₀))) hC2_pos
  refine ⟨K₁ + K₂ + K₃, add_pos (add_pos hK₁_pos hK₂_pos) hK₃_pos,
    fun u hu huE x hxE_pos hxE_diam ↦ ?_⟩
  dsimp only
  have hu_int : IntegrableOnBalls μ u := integrableOnBalls_of_continuous μ hu
  let d : ℝ := Metric.infDist x E
  let r : ℝ := 2 * d
  let B : Set X := Metric.ball x r
  let g : X → ℝ≥0∞ := B.indicator (fun y ↦ fractionalSlobodeckijGrad μ s t B u y ^ p)
  let M : ℝ≥0∞ := MeasureTheory.fractionalMaximalFunction μ (α * p) g x
  let M_rhs : ℝ≥0∞ := ENNReal.ofReal (d ^ (s - α)) * M ^ (1 / p)
  have hd_pos : 0 < d := hxE_pos
  have hr_pos : 0 < r := by positivity
  have hr_rpow : ENNReal.ofReal (r ^ (s - α)) = (C_2 : ℝ≥0∞) * ENNReal.ofReal (d ^ (s - α)) := by
    dsimp only [r, C_2]
    rw [Real.mul_rpow zero_le_two hd_pos.le, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.rpow_nonneg zero_le_two _)]
  have hE_ne : E.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hE0 ↦ by simp [d, hE0] at hd_pos
  obtain ⟨w, hwE, hxw⟩ := (Metric.infDist_lt_iff hE_ne).mp (by linarith : d < (3 / 2) * d)
  let r_tilde : ℝ := r / (4 * lam)
  let B_tilde : Set X := Metric.ball w r_tilde
  have hr_tilde : 0 < r_tilde := by positivity
  have hlam_rtilde : lam * r_tilde = r / 4 := by
    dsimp only [r_tilde]; field_simp [hlam_pos.ne']
  have hrtilde_le_r : r_tilde ≤ r := by
    dsimp only [r_tilde]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hBtilde_sub_lam : B_tilde ⊆ Metric.ball w (lam * r_tilde) :=
    Metric.ball_subset_ball (le_mul_of_one_le_left hr_tilde.le hlam)
  have hlamB_sub_B : Metric.ball w (lam * r_tilde) ⊆ B := fun y hy ↦ by
    rw [Metric.mem_ball, hlam_rtilde] at hy
    rw [Metric.mem_ball]
    have hwx : dist w x < (3 / 4) * r := by rw [dist_comm]; dsimp only [r]; linarith
    linarith [dist_triangle y w x]
  have hBtilde_sub_B : B_tilde ⊆ B := hBtilde_sub_lam.trans hlamB_sub_B
  have hvol_Btilde : μ B ≤ (c_D : ℝ≥0∞) ^ k₀ * μ B_tilde := by
    have hpow : 8 * lam ≤ (2 : ℝ) ^ k₀ :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two _)
    have hB_sub : B ⊆ Metric.ball w ((2 : ℝ) ^ k₀ * r_tilde) := fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      have h2r : 2 * r ≤ (2 : ℝ) ^ k₀ * r_tilde := by
        calc 2 * r = (8 * lam) * r_tilde := by
              dsimp only [r_tilde]; field_simp [hlam_pos.ne']; norm_num
          _ ≤ (2 : ℝ) ^ k₀ * r_tilde := mul_le_mul_of_nonneg_right hpow hr_tilde.le
      dsimp only [r] at hy; linarith [dist_triangle y x w]
    exact (measure_mono hB_sub).trans (hD.measure_ball_two_pow_mul_le k₀ w hr_tilde)
  have hvol_lam : μ B ≤ (c_D : ℝ≥0∞) ^ k₀ * μ (Metric.ball w (lam * r_tilde)) :=
    hvol_Btilde.trans (mul_le_mul_right (measure_mono hBtilde_sub_lam) _)
  -- Term 1: `‖u x - ⨍ y in B, u y ∂μ‖ₑ ≤ K₁ * M_rhs`
  have hterm1 : ‖u x - ⨍ y in B, u y ∂μ‖ₑ ≤ (K₁ : ℝ≥0∞) * M_rhs := by
    let ρ : ℕ → ℝ := fun j ↦ (2⁻¹ : ℝ) ^ j * r
    let B_j : ℕ → Set X := fun j ↦ Metric.ball x (ρ j)
    have hρ_pos : ∀ j : ℕ, 0 < ρ j := fun j ↦ mul_pos (by positivity) hr_pos
    have hBj_sub : ∀ j : ℕ, B_j j ⊆ B := fun j ↦ Metric.ball_subset_ball
      (mul_le_of_le_one_left hr_pos.le (pow_le_one₀ (by norm_num) (by norm_num)))
    let q_geom : ℝ := (2⁻¹ : ℝ) ^ (s - α)
    have hq_nonneg : 0 ≤ q_geom := Real.rpow_nonneg (by norm_num) _
    have hq_lt1 : q_geom < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hsα_pos
    have hj_bound : ∀ j : ℕ,
        ⨍⁻ y in B_j j, ‖u y - ⨍ z in B_j j, u z ∂μ‖ₑ ∂μ ≤
          ((c_P1 * C_2 : ℝ≥0) : ℝ≥0∞) * M_rhs * (ENNReal.ofReal q_geom) ^ j := by
      intro j
      have hp1_j : ⨍⁻ y in B_j j, ‖u y - ⨍ z in B_j j, u z ∂μ‖ₑ ∂μ ≤
          (c_P1 : ℝ≥0∞) * ENNReal.ofReal ((ρ j) ^ s) *
            (⨍⁻ y in B_j j, fractionalSlobodeckijGrad μ s t (B_j j) u y ^ p ∂μ) ^ (1 / p) := by
        have hraw := hP1.2.2 x (hρ_pos j) hu_int
        simpa only [div_one, ENNReal.rpow_one, one_mul] using hraw
      have hmax_j := ball_slobodeckij_rpow_le_fractionalMaximal hD (α := α) (s := s)
        hp_pos ht_pos.le (hρ_pos j) measurableSet_ball Subset.rfl (hBj_sub j)
        (by simp only [ENNReal.coe_one, one_mul]; exact le_rfl :
          μ (B_j j) ≤ ((1 : ℝ≥0) : ℝ≥0∞) * μ (B_j j)) u
      have hρj_rpow : ENNReal.ofReal ((ρ j) ^ (s - α)) =
          (C_2 : ℝ≥0∞) * ENNReal.ofReal (d ^ (s - α)) * (ENNReal.ofReal q_geom) ^ j := by
        dsimp only [ρ, q_geom]
        rw [Real.mul_rpow (by positivity) hr_pos.le, ENNReal.ofReal_mul (by positivity),
          hr_rpow, ← ENNReal.ofReal_pow hq_nonneg, ← Real.rpow_natCast (2⁻¹ : ℝ) j,
          ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ), Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
        ring
      calc ⨍⁻ y in B_j j, ‖u y - ⨍ z in B_j j, u z ∂μ‖ₑ ∂μ
        _ ≤ (c_P1 : ℝ≥0∞) * (ENNReal.ofReal ((ρ j) ^ s) *
              (⨍⁻ y in B_j j, fractionalSlobodeckijGrad μ s t (B_j j) u y ^ p ∂μ) ^ (1 / p)) :=
            hp1_j.trans_eq (by ring)
        _ ≤ (c_P1 : ℝ≥0∞) * (((1 : ℝ≥0) ^ (1 / p) : ℝ≥0) * ENNReal.ofReal ((ρ j) ^ (s - α)) *
              M ^ (1 / p)) := mul_le_mul_right hmax_j _
        _ = ((c_P1 * C_2 : ℝ≥0) : ℝ≥0∞) * M_rhs * (ENNReal.ofReal q_geom) ^ j := by
            simp only [NNReal.one_rpow, ENNReal.coe_one, one_mul, hρj_rpow, ENNReal.coe_mul, M_rhs]
            ring
    have hgeom_sum : ∑' j : ℕ, (ENNReal.ofReal q_geom) ^ j = (S_α : ℝ≥0∞) := by
      rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq_nonneg,
        ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt1), ← ENNReal.ofReal_coe_nnreal]
      congr 1; exact (Real.coe_toNNReal _ (inv_nonneg.mpr (sub_nonneg.mpr hq_lt1.le))).symm
    calc ‖u x - ⨍ y in B, u y ∂μ‖ₑ
      _ ≤ (c_D : ℝ≥0∞) * ∑' j : ℕ, ⨍⁻ y in B_j j, ‖u y - ⨍ z in B_j j, u z ∂μ‖ₑ ∂μ :=
          enorm_sub_ball_setAverage_le_tsum hD hu x hr_pos
      _ ≤ (c_D : ℝ≥0∞) * ∑' j : ℕ,
            ((c_P1 * C_2 : ℝ≥0) : ℝ≥0∞) * M_rhs * (ENNReal.ofReal q_geom) ^ j := by
          gcongr with j; exact hj_bound j
      _ = (K₁ : ℝ≥0∞) * M_rhs := by
          rw [ENNReal.tsum_mul_left, hgeom_sum]
          dsimp only [K₁]; simp only [ENNReal.coe_mul]; ring
  -- Term 2: `‖(⨍ y in B, u y ∂μ) - ⨍ y in B_tilde, u y ∂μ‖ₑ ≤ K₂ * M_rhs`
  have hterm2 : ‖(⨍ y in B, u y ∂μ) - ⨍ y in B_tilde, u y ∂μ‖ₑ ≤ (K₂ : ℝ≥0∞) * M_rhs := by
    rw [eNorm_sub_rev]
    have havg1 : ‖(⨍ y in B_tilde, u y ∂μ) - ⨍ y in B, u y ∂μ‖ₑ ≤
        (c_D : ℝ≥0∞) ^ k₀ * ⨍⁻ y in B, ‖u y - ⨍ z in B, u z ∂μ‖ₑ ∂μ := by
      refine (TauCeti.enorm_setAverage_sub_le_setLAverage (hu_int w hr_tilde).aestronglyMeasurable
        (hD.measure_ball_ne_zero w hr_tilde) (hD.measure_ball_ne_top w hr_tilde) _).trans ?_
      refine (TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hBtilde_sub_B
        (hD.measure_ball_ne_top x hr_pos)).trans ?_
      have hdiv : μ B / μ B_tilde ≤ (c_D : ℝ≥0∞) ^ k₀ := ENNReal.div_le_of_le_mul hvol_Btilde
      gcongr
    have hp1_B : ⨍⁻ y in B, ‖u y - ⨍ z in B, u z ∂μ‖ₑ ∂μ ≤
        (c_P1 : ℝ≥0∞) * ENNReal.ofReal (r ^ s) *
          (⨍⁻ y in B, fractionalSlobodeckijGrad μ s t B u y ^ p ∂μ) ^ (1 / p) := by
      have hraw := hP1.2.2 x hr_pos hu_int
      simpa only [div_one, ENNReal.rpow_one, one_mul] using hraw
    have hmax_B := ball_slobodeckij_rpow_le_fractionalMaximal hD (α := α) (s := s)
      hp_pos ht_pos.le hr_pos measurableSet_ball Subset.rfl Subset.rfl
      (by simp only [ENNReal.coe_one, one_mul]; exact le_rfl :
        μ B ≤ ((1 : ℝ≥0) : ℝ≥0∞) * μ B) u
    calc ‖(⨍ y in B_tilde, u y ∂μ) - ⨍ y in B, u y ∂μ‖ₑ
      _ ≤ (c_D : ℝ≥0∞) ^ k₀ * ((c_P1 : ℝ≥0∞) * (ENNReal.ofReal (r ^ s) *
            (⨍⁻ y in B, fractionalSlobodeckijGrad μ s t B u y ^ p ∂μ) ^ (1 / p))) :=
          havg1.trans ((mul_le_mul_right hp1_B _).trans_eq (by ring))
      _ ≤ (c_D : ℝ≥0∞) ^ k₀ * ((c_P1 : ℝ≥0∞) * (((1 : ℝ≥0) ^ (1 / p) : ℝ≥0) *
            ENNReal.ofReal (r ^ (s - α)) * M ^ (1 / p))) := by gcongr
      _ = (K₂ : ℝ≥0∞) * M_rhs := by
          simp only [NNReal.one_rpow, ENNReal.coe_one, one_mul, hr_rpow, M_rhs]
          dsimp only [K₂]; simp only [ENNReal.coe_mul, ENNReal.coe_pow]; ring
  -- Term 3: `‖⨍ y in B_tilde, u y ∂μ‖ₑ ≤ K₃ * M_rhs`
  have hterm3 : ‖⨍ y in B_tilde, u y ∂μ‖ₑ ≤ (K₃ : ℝ≥0∞) * M_rhs := by
    have h2rtilde_diam : ENNReal.ofReal (2 * r_tilde) < Metric.ediam E := by
      have h2rtilde_le : 2 * r_tilde ≤ d := by
        calc 2 * r_tilde = d / lam := by
              dsimp only [r_tilde, r]; field_simp [hlam_pos.ne']; norm_num
          _ ≤ d := div_le_self hd_pos.le hlam
      exact (ENNReal.ofReal_le_ofReal h2rtilde_le).trans_lt hxE_diam
    have havg_q : ‖⨍ y in B_tilde, u y ∂μ‖ₑ ≤
        ((⨍⁻ y in B_tilde, ‖u y‖ₑ ^ q ∂μ) ^ (p / q)) ^ (1 / p) := by
      have h1 : ‖⨍ y in B_tilde, u y ∂μ‖ₑ ≤ ⨍⁻ y in B_tilde, ‖u y‖ₑ ∂μ := by
        simpa using TauCeti.enorm_setAverage_sub_le_setLAverage
          (hu_int w hr_tilde).aestronglyMeasurable
          (hD.measure_ball_ne_zero w hr_tilde) (hD.measure_ball_ne_top w hr_tilde) 0
      have h2 : ⨍⁻ y in B_tilde, ‖u y‖ₑ ∂μ ≤ (⨍⁻ y in B_tilde, ‖u y‖ₑ ^ q ∂μ) ^ (1 / q) := by
        have hj := ENNReal.rpow_le_rpow
          (TauCeti.rpow_laverage_le_laverage_rpow (μ := μ.restrict B_tilde)
            (u := fun y ↦ ‖u y‖ₑ) (hp.trans hpq)) (one_div_nonneg.mpr hq_pos.le)
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hj
        exact hj
      have hpow_eq : ((⨍⁻ y in B_tilde, ‖u y‖ₑ ^ q ∂μ) ^ (p / q)) ^ (1 / p) =
          (⨍⁻ y in B_tilde, ‖u y‖ₑ ^ q ∂μ) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne']
      rw [hpow_eq]; exact h1.trans h2
    have hbdry_pow : ((⨍⁻ y in B_tilde, ‖u y‖ₑ ^ q ∂μ) ^ (p / q)) ^ (1 / p) ≤
        ((C_bdry ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (r_tilde ^ s) *
          (⨍⁻ y in Metric.ball w (lam * r_tilde),
            fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * r_tilde)) u y ^ p ∂μ) ^
              (1 / p)) := by
      have hraw := ENNReal.rpow_le_rpow (hbdry u hu huE w hwE hr_tilde h2rtilde_diam)
        (one_div_nonneg.mpr hp_pos.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ← ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.mpr hp_pos.le),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr_tilde _),
        ← Real.rpow_mul hr_tilde.le] at hraw
      refine hraw.trans_eq ?_
      have hsp_eq : s * p * (1 / p) = s := by field_simp [hp_pos.ne']
      rw [hsp_eq, mul_assoc]
    have hmax_lam := ball_slobodeckij_rpow_le_fractionalMaximal hD (α := α) (s := s)
      hp_pos ht_pos.le hr_pos measurableSet_ball hlamB_sub_B Subset.rfl hvol_lam u
    have hrtilde_s : ENNReal.ofReal (r_tilde ^ s) ≤ ENNReal.ofReal (r ^ s) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr_tilde.le hrtilde_le_r hs0.le)
    calc ‖⨍ y in B_tilde, u y ∂μ‖ₑ
      _ ≤ ((C_bdry ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (r_tilde ^ s) *
            (⨍⁻ y in Metric.ball w (lam * r_tilde),
              fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * r_tilde)) u y ^ p ∂μ) ^
                (1 / p)) := havg_q.trans hbdry_pow
      _ ≤ ((C_bdry ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (r ^ s) *
            (⨍⁻ y in Metric.ball w (lam * r_tilde),
              fractionalSlobodeckijGrad μ s t (Metric.ball w (lam * r_tilde)) u y ^ p ∂μ) ^
                (1 / p)) := by gcongr
      _ ≤ ((C_bdry ^ (1 / p) : ℝ≥0) : ℝ≥0∞) * (((c_D ^ k₀) ^ (1 / p) : ℝ≥0) *
            ENNReal.ofReal (r ^ (s - α)) * M ^ (1 / p)) := by gcongr
      _ = (K₃ : ℝ≥0∞) * M_rhs := by
          rw [hr_rpow]; dsimp only [K₃, M_rhs]; simp only [ENNReal.coe_mul]; ring
  -- Combine the three estimates via `\eqref{eq.to_three}`
  calc ‖u x‖ₑ
    _ = ‖(u x - ⨍ y in B, u y ∂μ) +
          ((⨍ y in B, u y ∂μ) - ⨍ y in B_tilde, u y ∂μ) +
          ⨍ y in B_tilde, u y ∂μ‖ₑ := by ring_nf
    _ ≤ ‖(u x - ⨍ y in B, u y ∂μ) +
          ((⨍ y in B, u y ∂μ) - ⨍ y in B_tilde, u y ∂μ)‖ₑ +
        ‖⨍ y in B_tilde, u y ∂μ‖ₑ := eNorm_add_le _ _
    _ ≤ ‖u x - ⨍ y in B, u y ∂μ‖ₑ +
        ‖(⨍ y in B, u y ∂μ) - ⨍ y in B_tilde, u y ∂μ‖ₑ +
        ‖⨍ y in B_tilde, u y ∂μ‖ₑ := by gcongr; exact eNorm_add_le _ _
    _ ≤ (K₁ : ℝ≥0∞) * M_rhs + (K₂ : ℝ≥0∞) * M_rhs + (K₃ : ℝ≥0∞) * M_rhs := by gcongr
    _ = ((K₁ + K₂ + K₃ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Metric.infDist x E ^ (s - α)) *
          (MeasureTheory.fractionalMaximalFunction μ (α * p)
            ((Metric.ball x (2 * Metric.infDist x E)).indicator
              (fun y ↦ fractionalSlobodeckijGrad μ s t
                (Metric.ball x (2 * Metric.infDist x E)) u y ^ p)) x) ^ (1 / p) := by
        dsimp only [M_rhs, d, r, B, g, M]; simp only [ENNReal.coe_add]; ring

/-- Typeclass specialization of `SupportsFractionalPoincareWith.exists_pointwise_fractionalHardy`.
-/
theorem SupportsFractionalPoincare.exists_pointwise_fractionalHardy (μ : Measure X)
    [IsOpenBallDoubling μ] [IsReverseDoubling μ] {α s q p t : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hαs : α < s) (hs1 : s < 1) (ht : 1 ≤ t) (hP : SupportsFractionalPoincare s q p t μ)
    {E : Set X} (hE : IsClosed E) (hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * p)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : X → ℝ), Continuous u → (∀ x ∈ E, u x = 0) →
      ∀ x : X, 0 < Metric.infDist x E → ENNReal.ofReal (Metric.infDist x E) < Metric.ediam E →
        let B := Metric.ball x (2 * Metric.infDist x E)
        ‖u x‖ₑ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (Metric.infDist x E ^ (s - α)) *
          (MeasureTheory.fractionalMaximalFunction μ (α * p)
            (B.indicator (fun y ↦ fractionalSlobodeckijGrad μ s t B u y ^ p)) x) ^ (1 / p) := by
  obtain ⟨c_P, lam, hPw⟩ := hP
  obtain ⟨κ, c_R, hRD⟩ := IsReverseDoubling.exists_isReverseDoublingDecayWith (μ := μ)
  exact hPw.exists_pointwise_fractionalHardy hp hpq hαs hs1 ht
    (isOpenBallDoublingWith_openBallDoublingConstant μ) hRD hE hcodim

end PointwiseHardy

/-! ### 3. Localized Integral Fractional Hardy Inequality (`\label{t.integrated}`) -/

section IntegratedHardy

variable {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- Localized integral fractional Hardy inequality (`\label{t.integrated}`, `main.tex` lines
1642–1692): for `0 < s < 1`, `1 < t`, `IsOpenBallDoublingWith c_D μ`, `IsReverseDoublingDecayWith`,
and a closed set `E` with `upperAssouadCodim μ E < ENNReal.ofReal (s * t)`, there exists `C > 0`
such that for every continuous `u : X → ℝ` vanishing on `E`, every `w ∈ E`, and every `0 < r`
with `ENNReal.ofReal r < Metric.ediam E`,
`∫⁻ x in ball w r \ E, ‖u x‖ₑ ^ t / ENNReal.ofReal (infDist x E ^ (s * t)) ∂μ ≤
  C * ∫⁻ x in ball w (3 * r), fractionalSlobodeckijGrad μ s t (ball w (3 * r)) u x ^ t ∂μ`. -/
theorem IsOpenBallDoublingWith.exists_integrated_fractionalHardy {c_D c_R : ℝ≥0} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) {s t κ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht : 1 < t)
    (hRD : IsReverseDoublingDecayWith κ c_R μ) {E : Set X} (hE : IsClosed E)
    (hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * t)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : X → ℝ), Continuous u → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
        ∫⁻ x in Metric.ball w r \ E,
          ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂μ ≤
          (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (3 * r),
            fractionalSlobodeckijGrad μ s t (Metric.ball w (3 * r)) u x ^ t ∂μ := by
  have : IsOpenBallDoubling μ := hD.isOpenBallDoubling
  have : SecondCountableTopology X := IsOpenBallDoubling.toSecondCountableTopology μ
  have : TopologicalSpace.SeparableSpace X := IsOpenBallDoubling.toSeparableSpace μ
  have ht_pos : 0 < t := zero_lt_one.trans ht
  obtain ⟨Q, hQ0, hQ_lt, _, hQ_bound⟩ :=
    exists_isAssouadCodimBoundWith_of_upperAssouadCodim_lt_ofReal hcodim
  let p : ℝ := max 1 ((Q / s + t) / 2)
  have hp1 : 1 ≤ p := le_max_left _ _
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hpt : p < t := by
    have hQs : Q / s < t := (div_lt_iff₀ hs0).mpr (by simpa [mul_comm] using hQ_lt)
    exact max_lt ht (by linarith)
  have hcodim_p : upperAssouadCodim μ E < ENNReal.ofReal (s * p) := by
    refine (upperAssouadCodim_le_of_isAssouadCodimBoundWith hQ_bound).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hQ0).mpr ?_)
    have hmid : (Q / s + t) / 2 ≤ p := le_max_right _ _
    have hs_mid : s * ((Q / s + t) / 2) = (Q + s * t) / 2 := by field_simp [hs0.ne']
    nlinarith [mul_le_mul_of_nonneg_left hmid hs0.le]
  have hP := hD.supportsFractionalPoincareWith_one hp1 hp1 ht.le (le_min le_rfl hpt.le) hs0
  obtain ⟨C₁, hC₁, hptwise⟩ := hP.exists_pointwise_fractionalHardy hp1 le_rfl
    (by simpa using hs0) hs1 ht.le hD hRD hE hcodim_p
  let r_hl : ℝ := t / p
  have hr_hl : 1 < r_hl := (one_lt_div hp_pos).mpr hpt
  let C_hl : ℝ≥0 := Real.toNNReal (r_hl * (2 : ℝ) ^ r_hl / (r_hl - 1)) * (c_D ^ 2) ^ 3
  let C : ℝ≥0 := C₁ ^ t * C_hl
  have hC_hl_pos : 0 < C_hl := mul_pos
    (Real.toNNReal_pos.mpr (div_pos (mul_pos (zero_lt_one.trans hr_hl)
      (Real.rpow_pos_of_pos zero_lt_two _)) (sub_pos.mpr hr_hl)))
    (pow_pos (pow_pos hD.pos 2) 3)
  refine ⟨C, mul_pos (NNReal.rpow_pos hC₁) hC_hl_pos, fun u hu huE w hwE {r} hr hdiam ↦ ?_⟩
  let B3 : Set X := Metric.ball w (3 * r)
  let g_3B : X → ℝ≥0∞ := B3.indicator (fun y ↦ fractionalSlobodeckijGrad μ s t B3 u y ^ p)
  have hpt_integrand : ∀ x ∈ Metric.ball w r \ E,
      ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ≤
        ((C₁ ^ t : ℝ≥0) : ℝ≥0∞) * (TauCeti.maximalFunction μ g_3B x) ^ r_hl := by
    intro x hx
    have hxB : dist x w < r := Metric.mem_ball.mp hx.1
    have hxE : x ∉ E := hx.2
    have hd_pos : 0 < Metric.infDist x E :=
      (Metric.infDist_pos_iff_notMem_closure ⟨w, hwE⟩).mp (hE.closure_eq.symm ▸ hxE)
    have hd_le_xw : Metric.infDist x E ≤ dist x w := Metric.infDist_le_dist_of_mem hwE
    have hd_diam : ENNReal.ofReal (Metric.infDist x E) < Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (hd_le_xw.trans hxB.le)).trans_lt hdiam
    have hsub_3B : Metric.ball x (2 * Metric.infDist x E) ⊆ B3 := fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y x w]
    have hraw := hptwise u hu huE x hd_pos hd_diam
    simp only [sub_zero, zero_mul, MeasureTheory.fractionalMaximalFunction_zero_order] at hraw
    have hmax_mono : TauCeti.maximalFunction μ
        ((Metric.ball x (2 * Metric.infDist x E)).indicator
          (fun y ↦ fractionalSlobodeckijGrad μ s t
            (Metric.ball x (2 * Metric.infDist x E)) u y ^ p)) x ≤
        TauCeti.maximalFunction μ g_3B x := by
      rw [TauCeti.maximalFunction_def, TauCeti.maximalFunction_def]
      refine iSup_mono fun ρ ↦ iSup_mono fun _ ↦ laverage_mono_ae (.of_forall fun y ↦ ?_)
      simp only [eNorm_eq_self]
      by_cases hy : y ∈ Metric.ball x (2 * Metric.infDist x E)
      · dsimp only [g_3B]
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hsub_3B hy)]
        exact ENNReal.rpow_le_rpow
          (fractionalSlobodeckijGrad_mono_set μ s ht_pos.le hsub_3B u y) hp_pos.le
      · rw [Set.indicator_of_notMem hy]; exact bot_le
    have hux_le : ‖u x‖ₑ ≤ (C₁ : ℝ≥0∞) * ENNReal.ofReal (Metric.infDist x E ^ s) *
        (TauCeti.maximalFunction μ g_3B x) ^ (1 / p) :=
      hraw.trans (by gcongr)
    have hpow := ENNReal.rpow_le_rpow hux_le ht_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht_pos.le, ENNReal.mul_rpow_of_nonneg _ _ ht_pos.le,
      ← ENNReal.coe_rpow_of_nonneg _ ht_pos.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hd_pos _),
      ← Real.rpow_mul hd_pos.le, ← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow
    let D_x : ℝ≥0∞ := ENNReal.ofReal (Metric.infDist x E ^ (s * t))
    have hDx_pos : D_x ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hd_pos _)).ne'
    have hDx_top : D_x ≠ ∞ := ENNReal.ofReal_ne_top
    calc ‖u x‖ₑ ^ t / D_x
      _ ≤ (((C₁ ^ t : ℝ≥0) : ℝ≥0∞) * D_x * (TauCeti.maximalFunction μ g_3B x) ^ r_hl) / D_x :=
          ENNReal.div_le_div_right hpow D_x
      _ = (((C₁ ^ t : ℝ≥0) : ℝ≥0∞) * (TauCeti.maximalFunction μ g_3B x) ^ r_hl * D_x) / D_x := by
          ring
      _ = ((C₁ ^ t : ℝ≥0) : ℝ≥0∞) * (TauCeti.maximalFunction μ g_3B x) ^ r_hl :=
          ENNReal.mul_div_cancel_right hDx_pos hDx_top
  have hg_meas : Measurable g_3B :=
    ((measurable_fractionalSlobodeckijGrad μ s t B3 hu.measurable).pow_const p).indicator
      measurableSet_ball
  have hhl := hD.isDoublingMeasureWith.lintegral_rpow_maximalFunction_ennreal_le
    hg_meas.aemeasurable hr_hl
  have hg_rpow_eq : ∫⁻ x, g_3B x ^ r_hl ∂μ =
      ∫⁻ x in B3, fractionalSlobodeckijGrad μ s t B3 u x ^ t ∂μ := by
    have hfun : (fun x ↦ g_3B x ^ r_hl) =
        B3.indicator (fun x ↦ fractionalSlobodeckijGrad μ s t B3 u x ^ t) := by
      ext x
      by_cases hx : x ∈ B3
      · simp only [g_3B, Set.indicator_of_mem hx, ← ENNReal.rpow_mul, r_hl,
          mul_div_cancel₀ _ hp_pos.ne']
      · simp only [g_3B, Set.indicator_of_notMem hx,
          ENNReal.zero_rpow_of_pos (zero_lt_one.trans hr_hl)]
    rw [hfun, lintegral_indicator measurableSet_ball]
  have hChl_coe : (C_hl : ℝ≥0∞) =
      ENNReal.ofReal (r_hl * (2 : ℝ) ^ r_hl / (r_hl - 1)) * ((c_D ^ 2 : ℝ≥0) : ℝ≥0∞) ^ 3 := by
    dsimp only [C_hl]
    rw [ENNReal.coe_mul, ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (by positivity)]
  calc ∫⁻ x in Metric.ball w r \ E,
        ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂μ
    _ ≤ ∫⁻ x in Metric.ball w r \ E,
          ((C₁ ^ t : ℝ≥0) : ℝ≥0∞) * (TauCeti.maximalFunction μ g_3B x) ^ r_hl ∂μ :=
        setLIntegral_mono' (measurableSet_ball.diff hE.measurableSet) hpt_integrand
    _ ≤ ∫⁻ x, ((C₁ ^ t : ℝ≥0) : ℝ≥0∞) * (TauCeti.maximalFunction μ g_3B x) ^ r_hl ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = ((C₁ ^ t : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, (TauCeti.maximalFunction μ g_3B x) ^ r_hl ∂μ :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ ((C₁ ^ t : ℝ≥0) : ℝ≥0∞) *
          ((C_hl : ℝ≥0∞) * ∫⁻ x in B3, fractionalSlobodeckijGrad μ s t B3 u x ^ t ∂μ) := by
        rw [hChl_coe, ← hg_rpow_eq]
        exact mul_le_mul_right hhl _
    _ = (C : ℝ≥0∞) * ∫⁻ x in B3, fractionalSlobodeckijGrad μ s t B3 u x ^ t ∂μ := by
        dsimp only [C, C_hl]; simp only [ENNReal.coe_mul, ENNReal.coe_pow]; ring

/-- Typeclass specialization of `IsOpenBallDoublingWith.exists_integrated_fractionalHardy`. -/
theorem exists_integrated_fractionalHardy (μ : Measure X) [IsOpenBallDoubling μ]
    [IsReverseDoubling μ] {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht : 1 < t) {E : Set X}
    (hE : IsClosed E) (hcodim : upperAssouadCodim μ E < ENNReal.ofReal (s * t)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : X → ℝ), Continuous u → (∀ x ∈ E, u x = 0) →
      ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → ENNReal.ofReal r < Metric.ediam E →
        ∫⁻ x in Metric.ball w r \ E,
          ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂μ ≤
          (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (3 * r),
            fractionalSlobodeckijGrad μ s t (Metric.ball w (3 * r)) u x ^ t ∂μ := by
  obtain ⟨κ, c_R, hRD⟩ := IsReverseDoubling.exists_isReverseDoublingDecayWith (μ := μ)
  exact (isOpenBallDoublingWith_openBallDoublingConstant μ).exists_integrated_fractionalHardy
    hs0 hs1 ht hRD hE hcodim

end IntegratedHardy

/-! ### 4. Concrete Non-Vacuity Instantiations -/

section ConcreteExamples

/-- Localized integral fractional Hardy inequality (`\label{t.integrated}`) on `(ℝ, volume)` for
`E = {0, 1}` (`upperAssouadCodim volume {0, 1} ≤ 1 < s * t`, `Metric.ediam {0, 1} = 1`, so
`0 < r < 1` is non-vacuous). -/
theorem exists_integrated_fractionalHardy_pair_zero_one_real {s t : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (ht : 1 < t) (hst : 1 < s * t) :
    let E : Set ℝ := {0, 1}
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : ℝ → ℝ), Continuous u → u 0 = 0 → u 1 = 0 →
      ∀ w ∈ E, ∀ {r : ℝ}, 0 < r → r < 1 →
        ∫⁻ x in Metric.ball w r \ E,
          ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂volume ≤
          (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (3 * r),
            fractionalSlobodeckijGrad (volume : Measure ℝ) s t
              (Metric.ball w (3 * r)) u x ^ t ∂volume := by
  have hD := isOpenBallDoublingWith_two_volume_real
  have hRD := hD.isReverseDoublingDecayWith (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hcodim :
      upperAssouadCodim (volume : Measure ℝ) ({0, 1} : Set ℝ) < ENNReal.ofReal (s * t) := by
    refine upperAssouadCodim_volume_pair_zero_one_real_le_one.trans_lt ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hst
  obtain ⟨C, hC, hhardy⟩ := hD.exists_integrated_fractionalHardy hs0 hs1 ht
    hRD isClosed_pair_zero_one_real hcodim
  refine ⟨C, hC, fun u hu hu0 hu1 w hw {r} hr hr1 ↦ hhardy u hu (fun x hx ↦ ?_) w hw hr ?_⟩
  · rcases hx with rfl | rfl <;> assumption
  · rw [ediam_pair_zero_one_real, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr1

/-- Localized integral fractional Hardy inequality (`\label{t.integrated}`) on
`(EuclideanSpace ℝ (Fin 2), volume)` for the closed coordinate line `E = {x | x 0 = 0}`
(`upperAssouadCodim volume E = 1 < s * t` and `Metric.ediam E = ⊤`). -/
theorem exists_integrated_fractionalHardy_coordZeroHyperplane_fin_two {s t : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (ht : 1 < t) (hst : 1 < s * t) :
    let E : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous u →
      (∀ x ∈ E, u x = 0) → ∀ w ∈ E, ∀ {r : ℝ}, 0 < r →
        ∫⁻ x in Metric.ball w r \ E,
          ‖u x‖ₑ ^ t / ENNReal.ofReal (Metric.infDist x E ^ (s * t)) ∂volume ≤
          (C : ℝ≥0∞) * ∫⁻ x in Metric.ball w (3 * r),
            fractionalSlobodeckijGrad (volume : Measure (EuclideanSpace ℝ (Fin 2))) s t
              (Metric.ball w (3 * r)) u x ^ t ∂volume := by
  have hD := isOpenBallDoublingWith_volume_euclideanSpace 2
  have hRD := hD.isReverseDoublingDecayWith (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hcodim : upperAssouadCodim (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}) < ENNReal.ofReal (s * t) := by
    rw [upperAssouadCodim_volume_coordZeroHyperplane_fin_two, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hst
  obtain ⟨C, hC, hhardy⟩ := hD.exists_integrated_fractionalHardy hs0 hs1 ht
    hRD isClosed_coordZeroHyperplane_fin_two hcodim
  exact ⟨C, hC, fun u hu huE w hw {r} hr ↦
    hhardy u hu huE w hw hr (ediam_coordZeroHyperplane_fin_two ▸ ENNReal.ofReal_lt_top)⟩

end ConcreteExamples

end Papers.arxiv_2108_07209
