module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Danielyan, Spyros Pasias, "On a
   boundary property of Blaschke products", arXiv:2110.10297, https://arxiv.org/abs/2110.10297.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskAlgebra
public import Papers.arxiv_2110_10297.Defs

import PaperLib.Analysis.Complex.HardySpace.Disk
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.Herglotz

/-!
# Herglotz–Carathéodory Peak Potentials, Fatou's Theorem, and Closed-Null Oscillators

This module constructs Herglotz–Carathéodory peak potentials on closed Lebesgue-null subsets of
the unit circle $T = \mathrm{Circle}$ and derives both Fatou's disc-algebra peak-set theorem
(cited in Section 3 of Arthur A. Danielyan and Spyros Pasias, *On a boundary property of Blaschke
products*, `arXiv:2110.10297`) and the closed-null radially oscillating $H^\infty(\Delta)$
building block underlying Theorem C, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_10297.fatou_diskAlgebra_peak_of_isClosed_null` and
  `Papers.arxiv_2110_10297.fatou_hInfty_peak_of_isClosed_null`: Fatou's peak-set theorem in the
  disc algebra `Complex.DiskAlgebra` and its induced unit-ball peak function in
  `Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`.
* `Papers.arxiv_2110_10297.exists_oscillating_hInfty_of_isClosed_null`: existence of a
  contraction $g \in H^\infty(\Delta)$ with unrestricted limits at every point of $T \setminus F$
  and uniform radial oscillation $\ge 2 e^{-2\pi}$ at every point of a closed null set
  $F \subseteq T$.

## Source correspondence

Corresponds to `main.tex`:
- Section 3, lines 237–239: `fatou_diskAlgebra_peak_of_isClosed_null`,
  `fatou_hInfty_peak_of_isClosed_null`.
- Section 1, lines 88–89 & 111–112 (building block for Theorem C):
  `exists_oscillating_hInfty_of_isClosed_null`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10297

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Quantitative arc-measure lower bound for `circleLebesgueMeasure` -/

private def circleCoe (ζ : Circle) : ℂ := (ζ : ℂ)

private lemma continuous_circleCoe : Continuous circleCoe := continuous_subtype_val

private lemma circle_dist_eq_norm (ξ ζ : Circle) : dist ξ ζ = ‖(ξ : ℂ) - (ζ : ℂ)‖ :=
  dist_eq_norm (ξ : ℂ) (ζ : ℂ)

private lemma ofReal_mul_coe_circle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ζ : Circle) :
    (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe,
    mul_one]; exact hr1

private lemma radial_tendsto_nhdsWithin_ball (ζ : Circle) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * (ζ : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun r : ℝ ↦ (r : ℂ) * (ζ : ℂ)) :=
      continuous_ofReal.mul continuous_const
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact ofReal_mul_coe_circle_mem_ball hr.1.le hr.2 ζ

private lemma circleLebesgueMeasure_ball_eq (ζ : Circle) (η : ℝ) :
    circleLebesgueMeasure (ball ζ η) = unitCircleMeasure (ball (ζ : ℂ) η) := by
  rw [← map_coe_circleLebesgueMeasure,
    Measure.map_apply Circle.measurable_coe isOpen_ball.measurableSet]; rfl

private lemma le_circleLebesgueMeasure_real_ball (ζ : Circle) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    η / (2 * Real.pi) ≤ circleLebesgueMeasure.real (ball ζ η) := by
  let α : ℝ := Complex.arg (ζ : ℂ)
  have hα_gt : -Real.pi < α := Complex.neg_pi_lt_arg (ζ : ℂ)
  have hα_le : α ≤ Real.pi := Complex.arg_le_pi (ζ : ℂ)
  have hexp_α : unitCircleParam α = (ζ : ℂ) := by
    rw [unitCircleParam_def, mul_comm]
    have h := Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  let θ₀ : ℝ := if 0 ≤ α then α else α + 2 * Real.pi
  have hexp_θ₀ : unitCircleParam θ₀ = (ζ : ℂ) := by
    dsimp only [θ₀]; split_ifs with hα0
    · exact hexp_α
    · rw [unitCircleParam_def, Complex.ofReal_add, mul_add, Complex.exp_add,
        ← unitCircleParam_def, hexp_α]
      have h2pi : Complex.exp (I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
  let J : Set ℝ := if 0 ≤ α then Ioo θ₀ (θ₀ + η) else Ioo (θ₀ - η) θ₀
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hJ_sub_Ioc : J ⊆ Ioc 0 (2 * Real.pi) := fun θ hθ ↦ by
    dsimp only [J, θ₀] at hθ; split_ifs at hθ with hα0
    · exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · push Not at hα0; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hJ_sub_pre : J ⊆ unitCircleParam ⁻¹' ball (ζ : ℂ) η := fun θ hθ ↦ by
    rw [mem_preimage, mem_ball, dist_eq_norm, ← hexp_θ₀, unitCircleParam_def, unitCircleParam_def]
    have habs : |θ - θ₀| < η := by
      dsimp only [J] at hθ; split_ifs at hθ <;>
        (rw [abs_lt]; exact ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩)
    have hrewrite : Complex.exp (I * (θ : ℂ)) - Complex.exp (I * (θ₀ : ℂ)) =
        Complex.exp (I * (θ₀ : ℂ)) * (Complex.exp (I * ((θ - θ₀ : ℝ) : ℂ)) - 1) := by
      have hexp_arg : I * (θ : ℂ) = I * (θ₀ : ℂ) + I * ((θ - θ₀ : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub]; ring
      rw [mul_sub, mul_one, ← Complex.exp_add, ← hexp_arg]
    rw [hrewrite, norm_mul, show ‖Complex.exp (I * (θ₀ : ℂ))‖ = 1 by
      rw [← unitCircleParam_def]; exact norm_unitCircleParam θ₀, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - θ₀)).trans_lt
      (by simpa [Real.norm_eq_abs] using habs)
  have hJ_vol : volume J = ENNReal.ofReal η := by
    dsimp only [J]; split_ifs <;> simp [Real.volume_Ioo]
  have hmeas : ENNReal.ofReal (η / (2 * Real.pi)) ≤ circleLebesgueMeasure (ball ζ η) := by
    rw [circleLebesgueMeasure_ball_eq, unitCircleMeasure_def, smul_apply,
      smul_eq_mul, Measure.map_apply measurable_unitCircleParam isOpen_ball.measurableSet]
    have hmono := measure_mono (μ := volume.restrict (Ioc 0 (2 * Real.pi))) hJ_sub_pre
    have hJ_meas : MeasurableSet J := by dsimp only [J]; split_ifs <;> exact measurableSet_Ioo
    rw [Measure.restrict_apply hJ_meas, Set.inter_eq_self_of_subset_left hJ_sub_Ioc, hJ_vol]
      at hmono
    have hmul : ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal η ≤
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (volume.restrict (Ioc 0 (2 * Real.pi))) (unitCircleParam ⁻¹' ball (ζ : ℂ) η) := by gcongr
    rwa [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div] at hmul
  rw [Measure.real_def]
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) hmeas)

/-! ### Carathéodory peak potential for a closed nonempty null set -/

private lemma re_herglotz_integrand_eq (w : ℂ) (ξ : Circle) :
    (((ξ : ℂ) + w) / ((ξ : ℂ) - w)).re = (1 - ‖w‖ ^ 2) / ‖(ξ : ℂ) - w‖ ^ 2 := by
  have h := congr_fun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w)) (ξ : ℂ)
  dsimp only [Function.comp_apply] at h; rw [herglotzRieszKernel_def, poissonKernel_def] at h
  simpa [Circle.norm_coe] using h.symm

private theorem exists_caratheodory_peak_potential {F : Set Circle}
    (hF_closed : IsClosed F) (hF_ne : F.Nonempty) (hF_null : circleLebesgueMeasure F = 0) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ ((↑) '' F), 1 ≤ (Φ z).re) ∧
      (∀ ζ ∈ Fᶜ, ContinuousWithinAt Φ (closedBall (0 : ℂ) 1) (ζ : ℂ)) ∧
      (∀ ζ ∈ F, Tendsto (fun z ↦ (Φ z).re)
        (𝓝[closedBall (0 : ℂ) 1 \ ((↑) '' F)] (ζ : ℂ)) atTop) := by
  let O : ℕ → Set Circle := fun m ↦ {ξ : Circle | Metric.infDist ξ F < 1 / ((m : ℝ) + 1)}
  have hO_open : ∀ m : ℕ, IsOpen (O m) := fun m ↦
    isOpen_lt (Metric.continuous_infDist_pt F) continuous_const
  have hO_anti : Antitone O := fun m₁ m₂ hm ξ hξ ↦
    lt_of_lt_of_le (show Metric.infDist ξ F < 1 / ((m₂ : ℝ) + 1) from hξ)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1))
  have hO_iInter : (⋂ m : ℕ, O m) = F := by
    ext ξ; simp only [mem_iInter, Set.mem_ofPred, O]
    refine ⟨fun h ↦ ?_, fun hξ m ↦ ?_⟩
    · by_contra hξ
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt ((hF_closed.notMem_iff_infDist_pos hF_ne).mp hξ)
      exact lt_irrefl _ ((h m).trans hm)
    · rw [Metric.infDist_zero_of_mem hξ]; positivity
  have hO_tendsto : Tendsto (fun m : ℕ ↦ circleLebesgueMeasure (O m)) atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun m ↦ (hO_open m).measurableSet.nullMeasurableSet) hO_anti
      ⟨0, measure_ne_top circleLebesgueMeasure (O 0)⟩
    rwa [hO_iInter, hF_null] at ht
  have hex_m : ∀ k : ℕ, ∃ m : ℕ, k + 1 ≤ m ∧
      circleLebesgueMeasure (O m) ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (k + 1) := ENNReal.pow_pos (by norm_num) _
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hO_tendsto.eventually (gt_mem_nhds hpos))
    exact ⟨max (k + 1) M, le_max_left _ _, (hM _ (le_max_right _ _)).le⟩
  choose m hm_ge hm_meas using hex_m
  let η : ℕ → ℝ := fun k ↦ 1 / ((m k : ℝ) + 1)
  let W : ℕ → Set Circle := fun k ↦ O (m k)
  let ρ : ℕ → ℝ := fun k ↦ 1 - η k
  let G : ℕ → ℂ → ℂ := fun k z ↦
    (circleLebesgueMeasure.restrict (W k)).herglotzTransform ((ρ k : ℂ) * z)
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ by dsimp only [η]; positivity
  have hη_le_inv : ∀ k : ℕ, η k ≤ 1 / ((k : ℝ) + 2) := fun k ↦ by
    dsimp only [η]; refine one_div_le_one_div_of_le (by positivity) ?_
    have hk : (k : ℝ) + 1 ≤ (m k : ℝ) := by exact_mod_cast hm_ge k
    linarith
  have hη_le_half : ∀ k : ℕ, η k ≤ 1 / 2 := fun k ↦
    (hη_le_inv k).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hρ_pos : ∀ k : ℕ, 0 < ρ k := fun k ↦ by dsimp only [ρ]; linarith [hη_le_half k]
  have hρ_lt_one : ∀ k : ℕ, ρ k < 1 := fun k ↦ by dsimp only [ρ]; linarith [hη_pos k]
  have hW_real : ∀ k : ℕ, circleLebesgueMeasure.real (W k) ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [Measure.real_def]
    simpa [ENNReal.toReal_pow] using
      ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num)) (hm_meas k)
  have hmaps_cb : ∀ k : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1, (ρ k : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro k z hz; rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos k).le]
    nlinarith [hρ_lt_one k, hρ_pos k]
  have hG_diff_big : ∀ k : ℕ, DifferentiableOn ℂ (G k) (ball (0 : ℂ) (ρ k)⁻¹) := fun k ↦ by
    refine (Measure.differentiableOn_herglotzTransform
      (circleLebesgueMeasure.restrict (W k))).comp
      ((differentiable_const (ρ k : ℂ)).mul differentiable_id).differentiableOn fun z hz ↦ ?_
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos k).le]
    exact (mul_lt_mul_of_pos_left hz (hρ_pos k)).trans_eq (mul_inv_cancel₀ (hρ_pos k).ne')
  have hcb_sub : ∀ k : ℕ, closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (ρ k)⁻¹ := fun k z hz ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt
      ((one_lt_inv₀ (hρ_pos k)).mpr (hρ_lt_one k)))
  have hG_diff : ∀ k : ℕ, DifferentiableOn ℂ (G k) (ball (0 : ℂ) 1) := fun k ↦
    (hG_diff_big k).mono (ball_subset_closedBall.trans (hcb_sub k))
  have hG_cont : ∀ k : ℕ, ContinuousOn (G k) (closedBall (0 : ℂ) 1) := fun k ↦
    (hG_diff_big k).continuousOn.mono (hcb_sub k)
  have hG_re_nonneg : ∀ k : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ (G k z).re := fun k z hz ↦
    Measure.re_herglotzTransform_nonneg _ (hmaps_cb k z hz)
  have hG_norm_le : ∀ (k : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {c : ℝ} (hc : 0 < c),
      (∀ ξ ∈ W k, c ≤ ‖(ξ : ℂ) - (ρ k : ℂ) * z‖) →
      ‖G k z‖ ≤ (2 / c) * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k z hz c hc hdist
    dsimp only [G]; rw [Measure.herglotzTransform_def]
    have hw : (ρ k : ℂ) * z ∈ ball (0 : ℂ) 1 := hmaps_cb k z hz
    have hae : ∀ᵐ (ξ : Circle) ∂circleLebesgueMeasure.restrict (W k),
        ‖((ξ : ℂ) + (ρ k : ℂ) * z) / ((ξ : ℂ) - (ρ k : ℂ) * z)‖ ≤ 2 / c := by
      filter_upwards [ae_restrict_mem (hO_open (m k)).measurableSet] with ξ hξ
      rw [norm_div]
      have hnum : ‖(ξ : ℂ) + (ρ k : ℂ) * z‖ ≤ 2 := by
        linarith [mem_ball_zero_iff.mp hw, norm_add_le (ξ : ℂ) ((ρ k : ℂ) * z), Circle.norm_coe ξ]
      exact div_le_div₀ (by positivity) hnum hc (hdist ξ hξ)
    have hbd := norm_integral_le_of_norm_le_const hae
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (hW_real k) (by positivity))
  have hG_norm_triv : ∀ k : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1, ‖G k z‖ ≤ 2 / η k := fun k z hz ↦ by
    have hbd := hG_norm_le k hz (hη_pos k) fun ξ _ ↦ by
      have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      have hsub := norm_sub_norm_le (ξ : ℂ) ((ρ k : ℂ) * z)
      rw [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos k).le] at hsub
      have hmul : ρ k * ‖z‖ ≤ ρ k := mul_le_of_le_one_right (hρ_pos k).le hz1
      dsimp only [ρ] at hmul hsub; linarith
    exact hbd.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))
  let Φ : ℂ → ℂ := fun z ↦ 1 + ∑' k : ℕ, G k z
  have hhalf_sum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ'] using
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (1 / 2 : ℝ)
  have hΦ_diff : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) := by
    have hlu : TendstoLocallyUniformlyOn
        (fun N z ↦ ∑ k ∈ Finset.range N, G k z) (fun z ↦ ∑' k : ℕ, G k z)
        atTop (ball (0 : ℂ) 1) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
      intro K hK_sub hK_comp
      by_cases hKne : K.Nonempty
      · obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
        let R : ℝ := ‖z₀‖
        have h1R : 0 < 1 - R := sub_pos.mpr (mem_ball_zero_iff.mp (hK_sub hz₀K))
        refine tendstoUniformlyOn_tsum_nat (hhalf_sum.mul_left (2 / (1 - R))) fun k z hzK ↦ ?_
        refine hG_norm_le k (ball_subset_closedBall (hK_sub hzK)) h1R fun ξ _ ↦ ?_
        have hsub := norm_sub_norm_le (ξ : ℂ) ((ρ k : ℂ) * z)
        rw [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos k).le]
          at hsub
        linarith [(mul_le_of_le_one_left (norm_nonneg z) (hρ_lt_one k).le).trans (hz₀_max hzK)]
      · rw [Set.not_nonempty_iff_eq_empty.mp hKne]; exact tendstoUniformlyOn_empty
    exact (differentiableOn_const (1 : ℂ)).add (hlu.differentiableOn
      (Filter.Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun k _ ↦ hG_diff k)
      isOpen_ball)
  have hcont_and_sum_compl : ∀ ζ ∈ Fᶜ,
      ContinuousWithinAt Φ (closedBall (0 : ℂ) 1) (ζ : ℂ) ∧
      Summable (fun k : ℕ ↦ G k (ζ : ℂ)) := by
    intro ζ hζ
    let d : ℝ := Metric.infDist ζ F
    have hd : 0 < d := (hF_closed.notMem_iff_infDist_pos hF_ne).mp hζ
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < d / 8 by positivity)
    let S : Set ℂ := closedBall (0 : ℂ) 1 ∩ ball (ζ : ℂ) (d / 4)
    let u : ℕ → ℝ := fun k ↦ if k < K₀ then 2 / η k else (4 / d) * (1 / 2 : ℝ) ^ (k + 1)
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff K₀]
      refine Summable.congr ((hhalf_sum.comp_injective (add_left_injective K₀)).mul_left (4 / d))
        fun k ↦ ?_
      dsimp only [u, Function.comp_apply]; rw [ite_eq_right_iff.mpr (by omega)]
    have hS_bound : ∀ k : ℕ, ∀ z ∈ S, ‖G k z‖ ≤ u k := by
      intro k z hz; dsimp only [u]; split_ifs with hk
      · exact hG_norm_triv k z hz.1
      · push Not at hk
        have hη_d8 : η k ≤ d / 8 :=
          (hη_le_inv k).trans ((one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (by omega : K₀ + 1 ≤ k + 2))).trans hK₀.le)
        have hbd := hG_norm_le k hz.1 (show 0 < d / 2 by positivity) fun ξ hξ ↦ ?_
        · convert hbd using 2; field_simp; norm_num
        · have hξ_inf : Metric.infDist ξ F < d / 8 := lt_of_lt_of_le hξ hη_d8
          have hξζ : 7 * d / 8 ≤ ‖(ξ : ℂ) - (ζ : ℂ)‖ := by
            have htri := Metric.infDist_le_infDist_add_dist (x := ζ) (y := ξ) (s := F)
            have hdist_eq : dist ζ ξ = ‖(ξ : ℂ) - (ζ : ℂ)‖ := by
              rw [dist_comm, circle_dist_eq_norm]
            dsimp only [d]; linarith
          have hzζ : ‖z - (ζ : ℂ)‖ < d / 4 := mem_ball_iff_norm.mp hz.2
          have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
          have hρzζ : ‖(ρ k : ℂ) * z - (ζ : ℂ)‖ ≤ 3 * d / 8 := by
            have heq : (ρ k : ℂ) * z - (ζ : ℂ) = (-((η k : ℂ) * z)) + (z - (ζ : ℂ)) := by
              dsimp only [ρ]; push_cast; ring
            rw [heq]
            have h1 := norm_add_le (-((η k : ℂ) * z)) (z - (ζ : ℂ))
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_pos k).le] at h1
            linarith [(mul_le_of_le_one_right (hη_pos k).le hz1).trans hη_d8]
          have hrev : ‖(ξ : ℂ) - (ζ : ℂ)‖ ≤
              ‖(ξ : ℂ) - (ρ k : ℂ) * z‖ + ‖(ρ k : ℂ) * z - (ζ : ℂ)‖ := by
            simpa using norm_add_le ((ξ : ℂ) - (ρ k : ℂ) * z) ((ρ k : ℂ) * z - (ζ : ℂ))
          linarith
    have hcontS : ContinuousOn (fun z ↦ ∑' k : ℕ, G k z) S :=
      continuousOn_tsum (fun k ↦ (hG_cont k).mono inter_subset_left) hu_sum hS_bound
    have hζS : (ζ : ℂ) ∈ S := ⟨sphere_subset_closedBall ζ.2, mem_ball_self (by positivity)⟩
    have hnhds : S ∈ 𝓝[closedBall (0 : ℂ) 1] (ζ : ℂ) :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds _ (by positivity)))
    exact ⟨continuousWithinAt_const.add ((hcontS _ hζS).mono_of_mem_nhdsWithin hnhds),
      Summable.of_norm_bounded hu_sum fun k ↦ hS_bound k (ζ : ℂ) hζS⟩
  have hsum_off_F : ∀ z ∈ closedBall (0 : ℂ) 1 \ ((↑) '' F), Summable (fun k : ℕ ↦ G k z) := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz.1) with hz_lt | hz_eq
    · have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
      refine Summable.of_norm_bounded (hhalf_sum.mul_left (2 / (1 - ‖z‖))) fun k ↦ ?_
      refine hG_norm_le k hz.1 h1z fun ξ _ ↦ ?_
      have hsub := norm_sub_norm_le (ξ : ℂ) ((ρ k : ℂ) * z)
      rw [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos k).le] at hsub
      linarith [mul_le_of_le_one_left (norm_nonneg z) (hρ_lt_one k).le]
    · let ζ : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz_eq⟩
      exact (hcont_and_sum_compl ζ fun hmem ↦ hz.2 ⟨ζ, hmem, rfl⟩).2
  have hΦ_re : ∀ z ∈ closedBall (0 : ℂ) 1 \ ((↑) '' F), 1 ≤ (Φ z).re := fun z hz ↦ by
    dsimp only [Φ]; rw [Complex.add_re, Complex.one_re, Complex.re_tsum (hsum_off_F z hz)]
    have hnn : 0 ≤ ∑' k : ℕ, (G k z).re := tsum_nonneg fun k ↦ hG_re_nonneg k z hz.1
    linarith
  have hG_re_lb : ∀ (k : ℕ) {ζ : Circle} (_ : ζ ∈ F) {z : ℂ}
      (_ : z ∈ closedBall (0 : ℂ) 1) (_ : ‖z - (ζ : ℂ)‖ < η k),
      1 / (18 * Real.pi) ≤ (G k z).re := by
    intro k ζ hζF z hz_cb hz_near
    let w : ℂ := (ρ k : ℂ) * z
    have hw_ball : w ∈ ball (0 : ℂ) 1 := hmaps_cb k z hz_cb
    have hw_norm : ‖w‖ ≤ 1 - η k := by
      dsimp only [w, ρ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos k).le]
      exact mul_le_of_le_one_right (hρ_pos k).le (mem_closedBall_zero_iff.mp hz_cb)
    have h1_sub_sq : η k ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hη_pos k]
    let g_ker : Circle → ℂ := fun ξ ↦ ((ξ : ℂ) + w) / ((ξ : ℂ) - w)
    have hg_cont : Continuous g_ker := by
      refine (continuous_circleCoe.add continuous_const).div
        (continuous_circleCoe.sub continuous_const) fun (ξ : Circle) h0 ↦ ?_
      linarith [congr_arg norm (sub_eq_zero.mp h0), mem_ball_zero_iff.mp hw_ball, Circle.norm_coe ξ]
    have hg_int_W : Integrable g_ker (circleLebesgueMeasure.restrict (W k)) :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hre_eq : (G k z).re = ∫ ξ in W k, (g_ker ξ).re ∂circleLebesgueMeasure := by
      dsimp only [G, g_ker, w]; rw [Measure.herglotzTransform_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm hg_int_W]; rfl
    have hre_nonneg_all : ∀ ξ : Circle, 0 ≤ (g_ker ξ).re := fun ξ ↦ by
      rw [re_herglotz_integrand_eq w ξ]
      have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := by linarith [hη_pos k]
      positivity
    have hre_cont : Continuous (fun ξ : Circle ↦ (g_ker ξ).re) := Complex.continuous_re.comp hg_cont
    have hmono1 : ∫ ξ in ball ζ (η k), (g_ker ξ).re ∂circleLebesgueMeasure ≤
        ∫ ξ in W k, (g_ker ξ).re ∂circleLebesgueMeasure :=
      setIntegral_mono_set
        (hre_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Filter.Eventually.of_forall hre_nonneg_all)
        (Filter.Eventually.of_forall fun ξ hξ ↦ (Metric.infDist_le_dist_of_mem hζF).trans_lt hξ)
    have hpt_lb : ∀ ξ ∈ ball ζ (η k), 1 / (9 * η k) ≤ (g_ker ξ).re := by
      intro ξ hξ; rw [re_herglotz_integrand_eq w ξ]
      have hξζ : ‖(ξ : ℂ) - (ζ : ℂ)‖ < η k := by rwa [Metric.mem_ball, circle_dist_eq_norm] at hξ
      have hdenom_lt : ‖(ξ : ℂ) - w‖ ≤ 3 * η k := by
        have heq : (ξ : ℂ) - w = ((ξ : ℂ) - (ζ : ℂ)) + ((ζ : ℂ) - z) + (η k : ℂ) * z := by
          dsimp only [w, ρ]; push_cast; ring
        rw [heq]
        have h1 := norm_add_le (((ξ : ℂ) - (ζ : ℂ)) + ((ζ : ℂ) - z)) ((η k : ℂ) * z)
        have h2 := norm_add_le ((ξ : ℂ) - (ζ : ℂ)) ((ζ : ℂ) - z)
        rw [norm_sub_rev (ζ : ℂ) z] at h2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_pos k).le] at h1
        linarith [mul_le_of_le_one_right (hη_pos k).le (mem_closedBall_zero_iff.mp hz_cb)]
      have hne0 : (ξ : ℂ) - w ≠ 0 := fun h0 ↦ by
        linarith [congr_arg norm (sub_eq_zero.mp h0), mem_ball_zero_iff.mp hw_ball,
          Circle.norm_coe ξ]
      have hdiv : η k / (3 * η k) ^ 2 ≤ (1 - ‖w‖ ^ 2) / ‖(ξ : ℂ) - w‖ ^ 2 :=
        div_le_div₀ (by linarith [hη_pos k]) h1_sub_sq
          (sq_pos_of_pos (norm_pos_iff.mpr hne0)) (pow_le_pow_left₀ (norm_nonneg _) hdenom_lt 2)
      have hsimp : η k / (3 * η k) ^ 2 = 1 / (9 * η k) := by
        have hη0 : η k ≠ 0 := (hη_pos k).ne'; field_simp; ring
      rwa [hsimp] at hdiv
    have hmono2 : (1 / (9 * η k)) * circleLebesgueMeasure.real (ball ζ (η k)) ≤
        ∫ ξ in ball ζ (η k), (g_ker ξ).re ∂circleLebesgueMeasure := by
      have hint_ball : Integrable (fun ξ : Circle ↦ (g_ker ξ).re)
          (circleLebesgueMeasure.restrict (ball ζ (η k))) :=
        hre_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hae_le : (fun _ : Circle ↦ 1 / (9 * η k)) ≤ᵐ[circleLebesgueMeasure.restrict
          (ball ζ (η k))] (fun ξ : Circle ↦ (g_ker ξ).re) := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with ξ hξ; exact hpt_lb ξ hξ
      simpa [integral_const, Measure.real_def, Measure.restrict_apply_univ, mul_comm] using
        integral_mono_ae (integrable_const _) hint_ball hae_le
    have hprod : 1 / (18 * Real.pi) ≤
        (1 / (9 * η k)) * circleLebesgueMeasure.real (ball ζ (η k)) := by
      have hmul := mul_le_mul_of_nonneg_left
        (le_circleLebesgueMeasure_real_ball ζ (hη_pos k) (hη_le_half k))
        (show 0 ≤ 1 / (9 * η k) by positivity)
      have hη0 : η k ≠ 0 := (hη_pos k).ne'
      have hcancel : (1 / (9 * η k)) * (η k / (2 * Real.pi)) = 1 / (18 * Real.pi) := by
        field_simp; ring
      rwa [hcancel] at hmul
    rw [hre_eq]; exact hprod.trans (hmono2.trans hmono1)
  have hΦ_blowup : ∀ ζ ∈ F, Tendsto (fun z ↦ (Φ z).re)
      (𝓝[closedBall (0 : ℂ) 1 \ ((↑) '' F)] (ζ : ℂ)) atTop := fun ζ hζF ↦ by
    rw [Filter.tendsto_atTop]; intro B
    obtain ⟨N, hN⟩ := exists_nat_gt ((B - 1) * (18 * Real.pi))
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      (ball_mem_nhds (ζ : ℂ)
        ((Finset.lt_inf'_iff (s := Finset.range (N + 1)) Finset.nonempty_range_add_one).mpr
          fun k _ ↦ hη_pos k)))] with z hz
    dsimp only [Φ]; rw [Complex.add_re, Complex.one_re, Complex.re_tsum (hsum_off_F z hz.1)]
    have hpartial : ∑ k ∈ Finset.range N, (G k z).re ≤ ∑' k : ℕ, (G k z).re :=
      (Complex.reCLM.summable (hsum_off_F z hz.1)).sum_le_tsum (Finset.range N)
        fun k _ ↦ hG_re_nonneg k z hz.1.1
    have hsum_lb : (N : ℝ) * (1 / (18 * Real.pi)) ≤ ∑ k ∈ Finset.range N, (G k z).re := by
      simpa using Finset.sum_le_sum fun k (hk : k ∈ Finset.range N) ↦
        hG_re_lb k hζF hz.1.1 ((mem_ball_iff_norm.mp hz.2).trans_le
          (Finset.inf'_le η (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))))
    have hdiv : B - 1 ≤ (N : ℝ) / (18 * Real.pi) :=
      (le_div_iff₀ (show (0 : ℝ) < 18 * Real.pi by positivity)).mpr hN.le
    linarith [show (N : ℝ) / (18 * Real.pi) = (N : ℝ) * (1 / (18 * Real.pi)) by ring]
  exact ⟨Φ, hΦ_diff, hΦ_re, fun ζ hζ ↦ (hcont_and_sum_compl ζ hζ).1, hΦ_blowup⟩

/-! ### Fatou's peak-set theorem in the disc algebra and $H^\infty(\Delta)$ -/

private lemma add_one_ne_zero_of_one_le_re {w : ℂ} (hw : 1 ≤ w.re) : w + 1 ≠ 0 := fun h0 ↦ by
  have hre := congr_arg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre; linarith

private lemma div_add_one_ne_one_of_one_le_re {w : ℂ} (hw : 1 ≤ w.re) : w / (w + 1) ≠ 1 := by
  intro h
  have hre := congr_arg Complex.re ((div_eq_iff (add_one_ne_zero_of_one_le_re hw)).mp h)
  simp only [one_mul, Complex.add_re, Complex.one_re] at hre; linarith

private lemma norm_div_add_one_le_one_of_one_le_re {w : ℂ} (hw : 1 ≤ w.re) :
    ‖w / (w + 1)‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (add_one_ne_zero_of_one_le_re hw)),
    ← sq_le_sq₀ (norm_nonneg w) (norm_nonneg (w + 1)), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, add_zero]
  nlinarith

/-- **Fatou's Peak-Set Theorem in the Disc Algebra**: for every closed subset `E` of `Circle` with
`circleLebesgueMeasure E = 0`, there exists `f ∈ Complex.DiskAlgebra` with `‖f‖ ≤ 1` and
`diskAlgebraToHInfty f ≠ 1` taking the value `1` on `Circle` precisely on `E`. -/
theorem fatou_diskAlgebra_peak_of_isClosed_null {E : Set Circle}
    (hE_closed : IsClosed E) (hE_null : circleLebesgueMeasure E = 0) :
    ∃ f : Complex.DiskAlgebra, ‖f‖ ≤ 1 ∧ Complex.diskAlgebraToHInfty f ≠ 1 ∧
      ∀ ζ : Circle, (f.1 ⟨(ζ : ℂ), Metric.sphere_subset_closedBall ζ.2⟩ = 1 ↔ ζ ∈ E) := by
  by_cases hE_ne : E.Nonempty
  · classical
    obtain ⟨Φ, hΦ_diff, hΦ_re, hΦ_cont, hΦ_blowup⟩ :=
      exists_caratheodory_peak_potential hE_closed hE_ne hE_null
    let EC : Set ℂ := (↑) '' E
    have hEC_closed : IsClosed EC := (hE_closed.isCompact.image continuous_circleCoe).isClosed
    let F_peak : ℂ → ℂ := fun z ↦ if z ∈ EC then 1 else Φ z / (Φ z + 1)
    have hball_notMem_EC : ∀ z ∈ ball (0 : ℂ) 1, z ∉ EC := by
      rintro z hz ⟨ζ, _, rfl⟩; rw [mem_ball_zero_iff, Circle.norm_coe] at hz; exact lt_irrefl _ hz
    have hF_cont : ContinuousOn F_peak (closedBall (0 : ℂ) 1) := by
      intro z₀ hz₀
      by_cases hz₀EC : z₀ ∈ EC
      · rcases hz₀EC with ⟨ζ, hζE, rfl⟩
        have hζ_mem : (ζ : ℂ) ∈ EC := ⟨ζ, hζE, rfl⟩
        have hval : F_peak (ζ : ℂ) = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h hζ_mem)
        rw [ContinuousWithinAt, hval,
          show closedBall (0 : ℂ) 1 =
            (closedBall (0 : ℂ) 1 ∩ EC) ∪ (closedBall (0 : ℂ) 1 \ EC) from
            (Set.inter_union_sdiff _ _).symm,
          nhdsWithin_union, Filter.tendsto_sup]
        refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h hz.2)).symm
        · rw [tendsto_iff_norm_sub_tendsto_zero]
          have hnorm_top : Tendsto (fun z : ℂ ↦ ‖Φ z + 1‖)
              (𝓝[closedBall (0 : ℂ) 1 \ EC] (ζ : ℂ)) atTop := by
            refine Filter.tendsto_atTop_mono' _ ?_ (hΦ_blowup ζ hζE)
            filter_upwards [self_mem_nhdsWithin] with z _
            have hre_le := Complex.re_le_norm (Φ z + 1)
            rw [Complex.add_re, Complex.one_re] at hre_le; linarith
          refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnorm_top).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hne : Φ z + 1 ≠ 0 := add_one_ne_zero_of_one_le_re (hΦ_re z hz)
          have hFz : F_peak z = Φ z / (Φ z + 1) :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (hz.2 h)
          have hsub : Φ z / (Φ z + 1) - 1 = -1 / (Φ z + 1) := by field_simp [hne]; ring
          rw [hFz, hsub, norm_div, norm_neg, norm_one]
      · have hΦ_cwa : ContinuousWithinAt Φ (closedBall (0 : ℂ) 1) z₀ := by
          rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz₀) with hlt | heq
          · exact (hΦ_diff.differentiableAt
              (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))).continuousAt.continuousWithinAt
          · let ζ : Circle := ⟨z₀, mem_sphere_zero_iff_norm.mpr heq⟩
            exact hΦ_cont ζ fun hm ↦ hz₀EC ⟨ζ, hm, rfl⟩
        have hrat_cwa : ContinuousWithinAt (fun z ↦ Φ z / (Φ z + 1)) (closedBall (0 : ℂ) 1) z₀ :=
          hΦ_cwa.div (hΦ_cwa.add continuousWithinAt_const)
            (add_one_ne_zero_of_one_le_re (hΦ_re z₀ ⟨hz₀, hz₀EC⟩))
        rw [ContinuousWithinAt, show F_peak z₀ = Φ z₀ / (Φ z₀ + 1) from
          ite_eq_right_iff.mpr fun h ↦ False.elim (hz₀EC h)]
        refine hrat_cwa.tendsto.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hEC_closed.isOpen_compl.mem_nhds hz₀EC)] with z hz
        exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hz h)).symm
    let f_map : C(closedBall (0 : ℂ) 1, ℂ) :=
      ⟨fun z ↦ F_peak z.1, hF_cont.comp_continuous continuous_subtype_val fun z ↦ z.2⟩
    have hf_mem : f_map ∈ DiskAlgebra := by
      rw [mem_diskAlgebra_iff]
      refine (hΦ_diff.div (hΦ_diff.add (differentiableOn_const 1)) fun z hz ↦
        add_one_ne_zero_of_one_le_re (hΦ_re z ⟨ball_subset_closedBall hz,
          hball_notMem_EC z hz⟩)).congr fun z hz ↦ ?_
      rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hball_notMem_EC z hz h)
    refine ⟨⟨f_map, hf_mem⟩, ?_, ?_, fun ζ ↦ ?_⟩
    · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦ ?_
      change ‖F_peak z.1‖ ≤ 1; dsimp only [F_peak]; split_ifs with hzEC
      · simp
      · exact norm_div_add_one_le_one_of_one_le_re (hΦ_re z.1 ⟨z.2, hzEC⟩)
    · intro h1
      have heval := congr_arg (fun g : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
        g.1 ⟨0, mem_ball_self zero_lt_one⟩) h1
      rw [coe_diskAlgebraToHInfty_apply] at heval
      have h0_notMem : (0 : ℂ) ∉ EC := hball_notMem_EC 0 (mem_ball_self zero_lt_one)
      have heval' : F_peak 0 = 1 := heval
      rw [show F_peak 0 = Φ 0 / (Φ 0 + 1) from
        ite_eq_right_iff.mpr fun h ↦ False.elim (h0_notMem h)] at heval'
      exact div_add_one_ne_one_of_one_le_re
        (hΦ_re 0 ⟨mem_closedBall_self zero_le_one, h0_notMem⟩) heval'
    · have hmem_iff : ((ζ : ℂ) ∈ EC) ↔ ζ ∈ E :=
        ⟨fun ⟨ξ, hξ, hEq⟩ ↦ Subtype.val_injective hEq ▸ hξ, fun h ↦ ⟨ζ, h, rfl⟩⟩
      change F_peak (ζ : ℂ) = 1 ↔ ζ ∈ E
      by_cases hζ : ζ ∈ E
      · exact ⟨fun _ ↦ hζ, fun _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hmem_iff.mpr hζ))⟩
      · have hζEC : (ζ : ℂ) ∉ EC := mt hmem_iff.mp hζ
        have hF_ne : F_peak (ζ : ℂ) ≠ 1 := by
          rw [show F_peak (ζ : ℂ) = Φ (ζ : ℂ) / (Φ (ζ : ℂ) + 1) from
            ite_eq_right_iff.mpr fun h ↦ False.elim (hζEC h)]
          exact div_add_one_ne_one_of_one_le_re
            (hΦ_re (ζ : ℂ) ⟨sphere_subset_closedBall ζ.2, hζEC⟩)
        exact ⟨fun hEq ↦ False.elim (hF_ne hEq), fun h ↦ False.elim (hζ h)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hE_ne; subst hE_ne
    refine ⟨0, by simp, fun h01 ↦ ?_, fun ζ ↦ by simp⟩
    have hn := congr_arg norm h01
    rw [map_zero, norm_zero, norm_one_hInftyBanachAlg_ball] at hn; norm_num at hn

/-- **$H^\infty$ Peak Corollary of Fatou's Theorem**: for every closed subset `E` of `Circle` with
`circleLebesgueMeasure E = 0`, there exists `f₁ ∈ H^\infty(\Delta)` (coming from the disc algebra)
with `‖f₁‖ ≤ 1` and `f₁ ≠ 1` having radial limit `1` precisely on `E`. -/
theorem fatou_hInfty_peak_of_isClosed_null {E : Set Circle}
    (hE_closed : IsClosed E) (hE_null : circleLebesgueMeasure E = 0) :
    ∃ f₁ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
      ‖f₁‖ ≤ 1 ∧ f₁ ≠ 1 ∧ ∀ ζ : Circle, HasCircleRadialLimitAt f₁ ζ 1 ↔ ζ ∈ E := by
  obtain ⟨f, hf_norm, hf_ne, hf_peak⟩ := fatou_diskAlgebra_peak_of_isClosed_null hE_closed hE_null
  refine ⟨Complex.diskAlgebraToHInfty f, (Complex.norm_diskAlgebraToHInfty f).trans_le hf_norm,
    hf_ne, fun ζ ↦ ?_⟩
  have hrad : HasCircleRadialLimitAt (Complex.diskAlgebraToHInfty f) ζ
      (f.1 ⟨(ζ : ℂ), Metric.sphere_subset_closedBall ζ.2⟩) := by
    rw [hasCircleRadialLimitAt_tendsto_iff]
    let γ : ℝ → closedBall (0 : ℂ) 1 := fun r ↦
      ⟨((max 0 (min 1 r) : ℝ) : ℂ) * (ζ : ℂ), by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_max_left _ _), Circle.norm_coe, mul_one]
        exact max_le zero_le_one (min_le_left _ _)⟩
    have hγ_cont : Continuous γ :=
      ((Complex.continuous_ofReal.comp (continuous_const.max
        (continuous_const.min continuous_id))).mul continuous_const).subtype_mk _
    have hγ1 : γ 1 = ⟨(ζ : ℂ), Metric.sphere_subset_closedBall ζ.2⟩ := by ext; simp [γ]
    have hlim : Tendsto (f.1 ∘ γ) (𝓝[<] (1 : ℝ)) (𝓝 ((f.1 ∘ γ) 1)) :=
      ((f.1.continuous.comp hγ_cont).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    dsimp only [Function.comp_apply] at hlim; rw [hγ1] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem : (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 :=
      ofReal_mul_coe_circle_mem_ball hr.1.le hr.2 ζ
    rw [Complex.bcfZeroExtend_of_mem _ hmem, Complex.coe_diskAlgebraToHInfty_apply]
    refine congrArg f.1 (Subtype.ext ?_)
    dsimp only [γ]; rw [min_eq_right hr.2.le, max_eq_right hr.1.le]
  exact ⟨fun h1 ↦ (hf_peak ζ).mp (hrad.unique h1), fun hζ ↦ (hf_peak ζ).mpr hζ ▸ hrad⟩

/-! ### Oscillating $H^\infty$ building block for a closed null set -/

/-- Closed-null radial oscillator: for every closed subset `F ⊆ T` with
`circleLebesgueMeasure F = 0`, there exists `g ∈ H^\infty(\Delta)` with `‖g‖ ≤ 1` possessing
unrestricted limits everywhere on `T \ F` and radial oscillation `≥ 2 e^{-2\pi}` arbitrarily close
to `1` at every point of `F`. -/
theorem exists_oscillating_hInfty_of_isClosed_null {F : Set Circle}
    (hF_closed : IsClosed F) (hF_null : circleLebesgueMeasure F = 0) :
    ∃ g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1), ‖g‖ ≤ 1 ∧
      (∀ ζ ∈ Fᶜ, HasSomeCircleUnrestrictedLimitAt g ζ) ∧
      (∀ ζ ∈ F, ∀ r₀ : ℝ, r₀ < 1 →
        ∃ r₁ ∈ Ioo (max 0 r₀) 1, ∃ r₂ ∈ Ioo (max 0 r₀) 1,
          2 * Real.exp (-2 * Real.pi) ≤
            ‖Complex.bcfZeroExtend g.1 ((r₁ : ℂ) * (ζ : ℂ)) -
              Complex.bcfZeroExtend g.1 ((r₂ : ℂ) * (ζ : ℂ))‖) := by
  by_cases hF_ne : F.Nonempty
  · obtain ⟨Φ, hΦ_diff, hΦ_re, hΦ_cont, hΦ_blowup⟩ :=
      exists_caratheodory_peak_potential hF_closed hF_ne hF_null
    let ψ : ℂ → ℂ := fun w ↦ (Real.exp (-Real.pi) : ℂ) * Complex.exp (I * Complex.log w)
    have hψ_slit : ∀ {w : ℂ}, 1 ≤ w.re → w ∈ Complex.slitPlane := fun hw ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have hψ_diff : ∀ {w : ℂ}, 1 ≤ w.re → DifferentiableAt ℂ ψ w := fun hw ↦
      (differentiableAt_const _).mul
        (((differentiableAt_const I).mul (Complex.differentiableAt_log (hψ_slit hw))).cexp)
    have hψ_eq : ∀ w : ℂ, ψ w = (Real.exp (-Real.pi - Complex.arg w) : ℂ) *
        Complex.exp ((Real.log ‖w‖ : ℂ) * I) := fun w ↦ by
      dsimp only [ψ]
      have hlog : Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * I := by
        simpa [Complex.log_re, Complex.log_im] using (Complex.re_add_im (Complex.log w)).symm
      have hi : I * Complex.log w = (-(Complex.arg w) : ℂ) + (Real.log ‖w‖ : ℂ) * I := by
        rw [hlog]; ring_nf; simp [Complex.I_sq]; ring
      rw [hi, Complex.exp_add, ← mul_assoc, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, ← Real.exp_add, ← sub_eq_add_neg]
    have hψ_norm_le : ∀ {w : ℂ}, ‖ψ w‖ ≤ 1 := fun {w} ↦ by
      rw [hψ_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by linarith [Complex.neg_pi_lt_arg w])
    have hψ_mod_ge : ∀ w : ℂ, Real.exp (-2 * Real.pi) ≤ Real.exp (-Real.pi - Complex.arg w) :=
      fun w ↦ Real.exp_le_exp.mpr (by linarith [Complex.arg_le_pi w])
    have hball_re : ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ (Φ z).re := fun z hz ↦ by
      refine hΦ_re z ⟨ball_subset_closedBall hz, ?_⟩
      rintro ⟨ζ, _, rfl⟩; rw [mem_ball_zero_iff, Circle.norm_coe] at hz; exact lt_irrefl _ hz
    have hG_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (ψ ∘ Φ) :=
      ⟨fun z hz ↦ (hψ_diff (hball_re z hz)).comp_differentiableWithinAt z (hΦ_diff z hz),
        1, zero_le_one, fun _ _ ↦ hψ_norm_le⟩
    let g : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hG_bh
    have hg_norm : ‖g‖ ≤ 1 := by
      change ‖g.1‖ ≤ 1
      exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ by
        rw [coe_toHInftyBanachAlg_apply]; exact hψ_norm_le
    refine ⟨g, hg_norm, fun ζ hζ ↦ hasSomeCircleUnrestrictedLimitAt_iff.mpr ?_,
      fun ζ hζF r₀ hr₀ ↦ ?_⟩
    · have hζ_notMem : (ζ : ℂ) ∉ ((↑) '' F : Set ℂ) := by
        rintro ⟨ξ, hξF, hEq⟩; exact hζ (Subtype.val_injective hEq ▸ hξF)
      have hre_ζ : 1 ≤ (Φ (ζ : ℂ)).re := hΦ_re (ζ : ℂ) ⟨sphere_subset_closedBall ζ.2, hζ_notMem⟩
      have hΦ_lim : Tendsto Φ (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)) (𝓝 (Φ (ζ : ℂ))) :=
        (hΦ_cont ζ hζ).mono ball_subset_closedBall
      refine ⟨ψ (Φ (ζ : ℂ)), hasCircleUnrestrictedLimitAt_tendsto_iff.mpr ?_⟩
      refine (((hψ_diff hre_ζ).continuousAt.tendsto).comp hΦ_lim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [bcfZeroExtend_of_mem _ hz, coe_toHInftyBanachAlg_apply]
    · let a₀ : ℝ := (max 0 r₀ + 1) / 2
      have ha₀_gt_max : max 0 r₀ < a₀ := by dsimp only [a₀]; linarith [max_lt zero_lt_one hr₀]
      have ha₀_pos : 0 < a₀ := lt_of_le_of_lt (le_max_left 0 r₀) ha₀_gt_max
      have ha₀_lt_one : a₀ < 1 := by dsimp only [a₀]; linarith [max_lt zero_lt_one hr₀]
      let θ : ℝ → ℝ := fun r ↦ Real.log ‖Φ ((r : ℂ) * (ζ : ℂ))‖
      have hθ_cont : ContinuousOn θ (Ioo 0 1) := fun r hr ↦ by
        have hmem_ball : (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 :=
          ofReal_mul_coe_circle_mem_ball hr.1.le hr.2 ζ
        have hrad_cont : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * (ζ : ℂ)) r :=
          (continuous_ofReal.mul continuous_const).continuousAt
        have hcomp1 : ContinuousAt (fun s : ℝ ↦ Φ ((s : ℂ) * (ζ : ℂ))) r :=
          ContinuousAt.comp (g := Φ) (f := fun s : ℝ ↦ (s : ℂ) * (ζ : ℂ))
            (hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hmem_ball)).continuousAt hrad_cont
        have hnorm_ne : ‖Φ ((r : ℂ) * (ζ : ℂ))‖ ≠ 0 := by
          linarith [(hball_re _ hmem_ball).trans (Complex.re_le_norm _)]
        exact (ContinuousAt.comp (g := Real.log) (f := fun s : ℝ ↦ ‖Φ ((s : ℂ) * (ζ : ℂ))‖)
          (Real.continuousAt_log hnorm_ne) hcomp1.norm).continuousWithinAt
      have hθ_top : Tendsto θ (𝓝[<] (1 : ℝ)) atTop := by
        have hsub : ball (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 \ ((↑) '' F) := fun z hz ↦ by
          refine ⟨ball_subset_closedBall hz, ?_⟩
          rintro ⟨ξ, _, rfl⟩; rw [mem_ball_zero_iff, Circle.norm_coe] at hz; exact lt_irrefl _ hz
        exact Real.tendsto_log_atTop.comp
          (Filter.tendsto_atTop_mono (fun r ↦ Complex.re_le_norm _)
            (((hΦ_blowup ζ hζF).mono_left (nhdsWithin_mono _ hsub)).comp
              (radial_tendsto_nhdsWithin_ball ζ)))
      obtain ⟨k, hk⟩ := exists_nat_gt (θ a₀ / (2 * Real.pi))
      have hk_gt : θ a₀ < 2 * Real.pi * (k : ℝ) := by
        have hmul := (div_lt_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)).mp hk; linarith
      have htarget_lt : 2 * Real.pi * (k : ℝ) < (2 * (k : ℝ) + 1) * Real.pi := by
        nlinarith [Real.pi_pos]
      have hne_lt : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot 1
      have hmem_Ioo : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo a₀ 1 := Ioo_mem_nhdsLT ha₀_lt_one
      obtain ⟨b, hb_Ioo, hb_θ⟩ := (hmem_Ioo.and
        (Filter.tendsto_atTop.mp hθ_top ((2 * (k : ℝ) + 1) * Real.pi + 1))).exists
      have hIcc_sub : Icc a₀ b ⊆ Ioo 0 1 := fun r hr ↦
        ⟨lt_of_lt_of_le ha₀_pos hr.1, lt_of_le_of_lt hr.2 hb_Ioo.2⟩
      have hivt := intermediate_value_Ico hb_Ioo.1.le (hθ_cont.mono hIcc_sub)
      obtain ⟨r₁, hr₁_Ico, hr₁_eq⟩ := hivt ⟨hk_gt.le, by linarith⟩
      obtain ⟨r₂, hr₂_Ico, hr₂_eq⟩ := hivt ⟨(hk_gt.trans htarget_lt).le, by linarith⟩
      have hr₁_01 : r₁ ∈ Ioo 0 1 := hIcc_sub (Ico_subset_Icc_self hr₁_Ico)
      have hr₂_01 : r₂ ∈ Ioo 0 1 := hIcc_sub (Ico_subset_Icc_self hr₂_Ico)
      have hexp1 : Complex.exp ((θ r₁ : ℂ) * I) = 1 := by
        rw [hr₁_eq, show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I =
          (k : ℕ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring,
          Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      have hexp2 : Complex.exp ((θ r₂ : ℂ) * I) = -1 := by
        rw [hr₂_eq, show (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * I =
          (k : ℕ) * (2 * (Real.pi : ℂ) * I) + (Real.pi : ℂ) * I by push_cast; ring,
          Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
          one_mul, Complex.exp_pi_mul_I]
      refine ⟨r₁, ⟨lt_of_lt_of_le ha₀_gt_max hr₁_Ico.1, lt_trans hr₁_Ico.2 hb_Ioo.2⟩,
        r₂, ⟨lt_of_lt_of_le ha₀_gt_max hr₂_Ico.1, lt_trans hr₂_Ico.2 hb_Ioo.2⟩, ?_⟩
      have hval1 : bcfZeroExtend g.1 ((r₁ : ℂ) * (ζ : ℂ)) =
          (Real.exp (-Real.pi - Complex.arg (Φ ((r₁ : ℂ) * (ζ : ℂ)))) : ℂ) := by
        rw [bcfZeroExtend_of_mem _ (ofReal_mul_coe_circle_mem_ball hr₁_01.1.le hr₁_01.2 ζ),
          coe_toHInftyBanachAlg_apply]; dsimp only [Function.comp_apply]
        rw [hψ_eq, show Real.log ‖Φ ((r₁ : ℂ) * (ζ : ℂ))‖ = θ r₁ from rfl, hexp1, mul_one]
      have hval2 : bcfZeroExtend g.1 ((r₂ : ℂ) * (ζ : ℂ)) =
          -((Real.exp (-Real.pi - Complex.arg (Φ ((r₂ : ℂ) * (ζ : ℂ)))) : ℂ)) := by
        rw [bcfZeroExtend_of_mem _ (ofReal_mul_coe_circle_mem_ball hr₂_01.1.le hr₂_01.2 ζ),
          coe_toHInftyBanachAlg_apply]; dsimp only [Function.comp_apply]
        rw [hψ_eq, show Real.log ‖Φ ((r₂ : ℂ) * (ζ : ℂ))‖ = θ r₂ from rfl, hexp2, mul_neg, mul_one]
      rw [hval1, hval2, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith [hψ_mod_ge (Φ ((r₁ : ℂ) * (ζ : ℂ))), hψ_mod_ge (Φ ((r₂ : ℂ) * (ζ : ℂ)))]
  · rw [Set.not_nonempty_iff_eq_empty] at hF_ne; subst hF_ne
    refine ⟨0, by simp, fun ζ _ ↦ hasSomeCircleUnrestrictedLimitAt_iff.mpr
      ⟨0, hasCircleUnrestrictedLimitAt_tendsto_iff.mpr ?_⟩, fun ζ hζ ↦ False.elim hζ⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [bcfZeroExtend_of_mem _ hz]

end Papers.arxiv_2110_10297

end
