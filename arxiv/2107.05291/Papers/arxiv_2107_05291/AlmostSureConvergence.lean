module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05291.StochasticAdaptedness
public import Papers.arxiv_2107_05291.SelfConcordance

import Mathlib.Analysis.PSeries
import Mathlib.Probability.StrongLaw
import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Probability.Martingale.AdaptiveStrongLaw
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Almost Sure Convergence of the SGN Algorithm (`theo:asconvVn`, `cor:convWnas`)

This module proves the almost sure convergence results of Section 3.2 and Section 6.1 of
*A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal transport*
(`arXiv:2107.05291`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
without `InvertibilityAssumption` or `prop:keystone`:

1. `ae_tendsto_sgnV` (`\eqref{eq:convasVn}`): `V̂_n → v*` almost surely via Robbins–Siegmund,
   coercivity on `vJOrth J`, and compactness on sublevel intersections.
2. `ae_tendsto_sgnSBar` (`\eqref{eq:convasSnSGN}`): `S̄_n → G_ε(v*)` almost surely (with `0 < β`)
   via entrywise martingale strong laws (`AdaptiveStrongLaw`), Cesàro averaging (`StolzCesaro`),
   and deterministic decay `n⁻¹ R_n → 0`.
3. `sgn_almostSureConvergence` (`theo:asconvVn`): combined statement under `V₀ ∈ L²(μProb)`.
4. `ae_tendsto_sgnW_of_integrable` (sharp `L¹` hypothesis) & `ae_tendsto_sgnW` (`cor:convWnas`,
   under `c(·, y_j)² ∈ L¹(μ)`), proving `Ŵ_n → W_ε(μ, ν)` almost surely.

## Source correspondence

* Section 3.2 (`theo:asconvVn`, `\eqref{eq:convasVn}`, `\eqref{eq:convasSnSGN}`, `cor:convWnas`),
  Section 6.1 (lines 1280–1396).
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Theorem `theo:asconvVn`: Almost Sure Convergence of `V̂_n` and `S̄_n` -/

section AlmostSureConvergenceVAndS

/-- **Theorem `theo:asconvVn` part (1) (`\eqref{eq:convasVn}`)**: under `0 ≤ α`, `0 ≤ β`,
`α + β < 1/2`, `0 < γ`, and `V₀ ∈ L¹(μProb)` in `vJOrth J`, `V̂_n → v*` almost surely without
assuming `InvertibilityAssumption` or `prop:keystone`. -/
theorem ae_tendsto_sgnV {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {α γ β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hαβ : α + β < 1 / 2) (hγ : 0 < γ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar) :
    ∀ᵐ ω ∂μProb, Tendsto (fun n ↦ sgnV c ε ν Xseq V₀ α γ β n ω) atTop (𝓝 vStar) := by
  have hJ : 0 < J := by
    by_contra h0
    have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
    simp at hν_sum
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hRS := isAlmostSupermartingale_HEps_sgnV c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β
    hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_min
  obtain ⟨hD_sum_ae, hV_conv_ae⟩ := hRS.ae_summable_and_exists_tendsto
    (ae_of_all _ fun _ ↦ summable_zero)
    (ae_of_all _ fun ω ↦ summable_sgn_quad_err hJ c hε hν Xseq V₀ hα hβ0 hαβ hγ ω)
  obtain ⟨a_c, ha_c, C_c, hcoerc⟩ := HEps_linear_coercive_vJOrth c hε μ hν hν_sum hc_int
  have hcont_H : Continuous (HEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasGradientAt_HEps c hε μ hν hν_sum hc_int v).differentiableAt.continuousAt
  have hcont_g : Continuous (gradHEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_aem v).differentiableAt.continuousAt
  have huniq : ∀ v ∈ vJOrth J, gradHEps c ε μ ν v = 0 → v = vStar := fun v hv hg0 ↦ by
    have hv_min : IsMinOn (HEps c ε μ ν) (vJOrth J) v := fun w _ ↦
      (isMinOn_univ_of_gradHEps_eq_zero c hε μ hν hν_sum hc_int hg0) (Set.mem_univ w)
    have hvStar_min' : IsMinOn (HEps c ε μ ν) (vJOrth J) vStar := fun w _ ↦
      hvStar_min (Set.mem_univ w)
    obtain ⟨w, _, hw_uniq⟩ := existsUnique_minimizer_HEps_vJOrth c hε μ hν hν_sum hc_int
    exact (hw_uniq v ⟨hv, hv_min⟩).trans (hw_uniq vStar ⟨hvStar_orth, hvStar_min'⟩).symm
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  let C_S : ℝ := 1 + (4 + 2 * γ * Mν)
  have hMν_nn : 0 ≤ Mν := (hν ⟨0, hJ⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  have hCS_pos : 0 < C_S := by dsimp only [C_S]; positivity
  filter_upwards [hD_sum_ae, hV_conv_ae] with ω hD_sum ⟨L, hL_nn, hH_tendsto⟩
  have hH_bdd : ∃ R : ℝ, ∀ n, ‖sgnV c ε ν Xseq V₀ α γ β n ω‖ ≤ R := by
    obtain ⟨M, hM⟩ := hH_tendsto.bddAbove_range
    refine ⟨(M + HEps c ε μ ν vStar + C_c) / a_c, fun n ↦ ?_⟩
    have hn_le : HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - HEps c ε μ ν vStar ≤ M :=
      hM (Set.mem_range_self n)
    have hco : a_c * ‖sgnV c ε ν Xseq V₀ α γ β n ω‖ - C_c ≤
        HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) :=
      hcoerc _ (sgnV_mem_vJOrth hJ c ε ν Xseq V₀ α γ β hV0_orth n ω)
    exact (le_div_iff₀ ha_c).mpr (by linarith)
  obtain ⟨R, hR⟩ := hH_bdd
  have hL0 : L = 0 := by
    by_contra hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL_ne)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hH_tendsto.eventually (lt_mem_nhds (half_lt_self hL_pos)))
    let K : Set (EuclideanSpace ℝ (Fin J)) :=
      (vJOrth J : Set (EuclideanSpace ℝ (Fin J))) ∩ Metric.closedBall 0 R ∩
        {v | L / 2 ≤ HEps c ε μ ν v - HEps c ε μ ν vStar}
    have hK_comp : IsCompact K := by
      have hK1 : IsCompact ((vJOrth J : Set (EuclideanSpace ℝ (Fin J))) ∩ Metric.closedBall 0 R) :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin J)) R).inter_left
          (Submodule.isClosed_of_finiteDimensional _)
      have hK2 : IsClosed {v : EuclideanSpace ℝ (Fin J) |
          L / 2 ≤ HEps c ε μ ν v - HEps c ε μ ν vStar} :=
        isClosed_le continuous_const (hcont_H.sub continuous_const)
      exact hK1.inter_right hK2
    have hK_ne : K.Nonempty := by
      let N := max N₁ 1
      refine ⟨sgnV c ε ν Xseq V₀ α γ β N ω, ⟨sgnV_mem_vJOrth hJ c ε ν Xseq V₀ α γ β hV0_orth N ω,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hR N⟩,
        (hN₁ N (le_max_left _ _)).le⟩
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont_g.norm.continuousOn
    have hv₀_pos : 0 < ‖gradHEps c ε μ ν v₀‖ := by
      refine norm_pos_iff.mpr fun hg0 ↦ ?_
      have heq : v₀ = vStar := huniq v₀ hv₀_mem.1.1 hg0
      have hge : L / 2 ≤ HEps c ε μ ν v₀ - HEps c ε μ ν vStar := hv₀_mem.2
      rw [heq, sub_self] at hge
      linarith
    let δ : ℝ := ‖gradHEps c ε μ ν v₀‖
    have hharm_le : ∀ n ≥ max N₁ 1,
        (C_S⁻¹ * δ ^ 2) * (n : ℝ)⁻¹ ≤
          (n : ℝ) ^ α * ⟪gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω),
            (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹.toEuclideanLin
              (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω))⟫_ℝ := fun n hn ↦ by
      have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn_mem : sgnV c ε ν Xseq V₀ α γ β n ω ∈ K :=
        ⟨⟨sgnV_mem_vJOrth hJ c ε ν Xseq V₀ α γ β hV0_orth n ω,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hR n⟩,
          (hN₁ n ((le_max_left N₁ 1).trans hn)).le⟩
      have hg_ge : δ ≤ ‖gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω)‖ := hv₀_min hn_mem
      have hg_sq : δ ^ 2 ≤ ‖gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hg_ge 2
      have hmin_Sinv := eigMin_sgnS_inv_ge hJ c ε hν hν_sum Xseq V₀ α hγ.le β hβ0 n ω
      have hden_le : 1 + (4 + 2 * γ * Mν) * (n : ℝ) ≤ C_S * (n : ℝ) := by
        dsimp only [C_S]
        nlinarith [hn_ge1]
      have hSinv_ge : (C_S * (n : ℝ))⁻¹ ≤ eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ :=
        (inv_anti₀ (by positivity) hden_le).trans hmin_Sinv
      have hray := eigMin_mul_norm_sq_le (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹
        (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω))
      have hna_ge1 : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_ge1 hα
      have hinner_ge : (C_S * (n : ℝ))⁻¹ * δ ^ 2 ≤
          ⟪gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω),
            (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹.toEuclideanLin
              (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω))⟫_ℝ :=
        (mul_le_mul hSinv_ge hg_sq (sq_nonneg δ)
          ((inv_nonneg.mpr (mul_nonneg hCS_pos.le hn_pos.le)).trans hSinv_ge)).trans hray
      calc (C_S⁻¹ * δ ^ 2) * (n : ℝ)⁻¹
          = 1 * ((C_S * (n : ℝ))⁻¹ * δ ^ 2) := by
            field_simp [hCS_pos.ne', hn_pos.ne']
        _ ≤ (n : ℝ) ^ α * ⟪gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω),
              (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹.toEuclideanLin
                (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω))⟫_ℝ :=
            mul_le_mul hna_ge1 hinner_ge (by positivity) (Real.rpow_nonneg hn_pos.le α)
    let N := max N₁ 1
    have hsum_harm_shift : Summable (fun k : ℕ ↦ (C_S⁻¹ * δ ^ 2) * ((k + N : ℕ) : ℝ)⁻¹) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ hharm_le (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr hD_sum)
    have hsum_inv : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      have h1 : Summable (fun n : ℕ ↦ (C_S⁻¹ * δ ^ 2) * (n : ℝ)⁻¹) :=
        (summable_nat_add_iff N).mp hsum_harm_shift
      have hpos_c : C_S⁻¹ * δ ^ 2 ≠ 0 := (mul_pos (inv_pos.mpr hCS_pos) (sq_pos_of_pos hv₀_pos)).ne'
      exact (h1.mul_left (C_S⁻¹ * δ ^ 2)⁻¹).congr fun n ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hpos_c, one_mul]
    exact Real.not_summable_natCast_inv hsum_inv
  rw [hL0] at hH_tendsto
  rw [Metric.tendsto_atTop]
  intro η hη
  let K_η : Set (EuclideanSpace ℝ (Fin J)) :=
    (vJOrth J : Set (EuclideanSpace ℝ (Fin J))) ∩ Metric.closedBall 0 R ∩
      {v | η ≤ dist v vStar}
  by_cases hK_ne : K_η.Nonempty
  · have hK_comp : IsCompact K_η := by
      have hK1 : IsCompact ((vJOrth J : Set (EuclideanSpace ℝ (Fin J))) ∩ Metric.closedBall 0 R) :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin J)) R).inter_left
          (Submodule.isClosed_of_finiteDimensional _)
      have hK2 : IsClosed {v : EuclideanSpace ℝ (Fin J) | η ≤ dist v vStar} :=
        isClosed_le continuous_const (continuous_id.dist continuous_const)
      exact hK1.inter_right hK2
    have hdiff_cont : ContinuousOn (fun v ↦ HEps c ε μ ν v - HEps c ε μ ν vStar) K_η :=
      (hcont_H.sub continuous_const).continuousOn
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hK_comp.exists_isMinOn hK_ne hdiff_cont
    have hm_pos : 0 < HEps c ε μ ν w₀ - HEps c ε μ ν vStar := by
      have hle : HEps c ε μ ν vStar ≤ HEps c ε μ ν w₀ := hvStar_min (Set.mem_univ w₀)
      refine lt_of_le_of_ne (sub_nonneg.mpr hle) (fun heq ↦ ?_)
      have heq' : HEps c ε μ ν w₀ = HEps c ε μ ν vStar := sub_eq_zero.mp heq.symm
      have hw₀_min' : IsMinOn (HEps c ε μ ν) (vJOrth J) w₀ := fun v _ ↦
        heq'.le.trans (hvStar_min (Set.mem_univ v))
      have hvStar_min' : IsMinOn (HEps c ε μ ν) (vJOrth J) vStar := fun v _ ↦
        hvStar_min (Set.mem_univ v)
      obtain ⟨u, _, hu_uniq⟩ := existsUnique_minimizer_HEps_vJOrth c hε μ hν hν_sum hc_int
      have hweq : w₀ = vStar := (hu_uniq w₀ ⟨hw₀_mem.1.1, hw₀_min'⟩).trans
        (hu_uniq vStar ⟨hvStar_orth, hvStar_min'⟩).symm
      have hd : η ≤ dist w₀ vStar := hw₀_mem.2
      rw [hweq, dist_self] at hd
      exact absurd hd (not_le_of_gt hη)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hH_tendsto.eventually (gt_mem_nhds hm_pos))
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra! hge
    have hmem : sgnV c ε ν Xseq V₀ α γ β n ω ∈ K_η :=
      ⟨⟨sgnV_mem_vJOrth hJ c ε ν Xseq V₀ α γ β hV0_orth n ω,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hR n⟩, hge⟩
    have hmin : HEps c ε μ ν w₀ - HEps c ε μ ν vStar ≤
        HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - HEps c ε μ ν vStar := hw₀_min hmem
    have hlt : HEps c ε μ ν (sgnV c ε ν Xseq V₀ α γ β n ω) - HEps c ε μ ν vStar <
        HEps c ε μ ν w₀ - HEps c ε μ ν vStar := hN n hn
    exact absurd hmin (not_le_of_gt hlt)
  · refine ⟨0, fun n _ ↦ ?_⟩
    by_contra! hge
    exact hK_ne ⟨sgnV c ε ν Xseq V₀ α γ β n ω,
      ⟨⟨sgnV_mem_vJOrth hJ c ε ν Xseq V₀ α γ β hV0_orth n ω,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hR n⟩, hge⟩⟩

private lemma ae_tendsto_sgnSBar_martingale_entry {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (a b : Fin J) :
    ∀ᵐ ω ∂μProb, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.Icc 1 n,
        ((gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp a *
         (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp b -
         gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) a b)) atTop (𝓝 0) := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hadpV := adapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  have hcont_G : Continuous (gradCov c ε μ ν) := continuous_gradCov c hε μ hν hν_sum hc_aem
  let F : X → EuclideanSpace ℝ (Fin J) → ℝ := fun x v ↦
    (gradhEps c ε ν x v).ofLp a * (gradhEps c ε ν x v).ofLp b
  have hF_comp : ∀ {m : MeasurableSpace Ω} {ξ : Ω → X} {v : Ω → EuclideanSpace ℝ (Fin J)},
      Measurable[m] ξ → Measurable[m] v → Measurable[m] (fun ω ↦ F (ξ ω) (v ω)) := by
    intro m ξ v hξ hv
    have hg := measurable_gradhEps_comp c ε ν hc_meas hξ hv
    exact ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) a).measurable.comp hg).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) b).measurable.comp hg)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hg_m := measurable_gradhEps_comp c ε ν hc_meas measurable_fst measurable_snd
    exact ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) a).measurable.comp hg_m).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) b).measurable.comp hg_m)
  have hF_bdd : ∀ x v, |F x v| ≤ 4 := fun x v ↦ by
    have ha : |(gradhEps c ε ν x v).ofLp a| ≤ 2 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (gradhEps c ε ν x v) a).trans (norm_gradhEps_le c ε hν hν_sum x v)
    have hb : |(gradhEps c ε ν x v).ofLp b| ≤ 2 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (gradhEps c ε ν x v) b).trans (norm_gradhEps_le c ε hν hν_sum x v)
    rw [abs_mul]
    calc |(gradhEps c ε ν x v).ofLp a| * |(gradhEps c ε ν x v).ofLp b|
        ≤ 2 * 2 := mul_le_mul ha hb (abs_nonneg _) zero_le_two
      _ = 4 := by norm_num
  have hG_ab_bdd : ∀ v, |gradCov c ε μ ν v a b| ≤ 4 := fun v ↦ by
    rw [gradCov_apply]
    calc |∫ x, F x v ∂μ| ≤ ∫ x, |F x v| ∂μ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ F x v)
      _ ≤ ∫ _x, (4 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const 4) (ae_of_all _ fun x ↦ hF_bdd x v)
      _ = 4 := by simp
  let e : ℕ → Ω → ℝ := fun k ω ↦
    if k = 0 then 0 else F (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) -
      gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) a b
  have he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)) := fun k ↦ by
    have heq : e (k + 1) = fun ω ↦ F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) -
        gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) a b := by
      ext ω; simp [e]
    rw [heq]
    have hV_k : Measurable[ℱ (k + 1)] (sgnV c ε ν Xseq V₀ α γ β k) :=
      (hadpV k).mono (ℱ.mono k.le_succ) le_rfl
    have h1 := hF_comp (hX_meas k) hV_k
    have hG_cont : Continuous (fun v ↦ gradCov c ε μ ν v a b) :=
      Continuous.matrix_elem hcont_G a b
    have h2 : Measurable[ℱ (k + 1)] (fun ω ↦
        gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) a b) :=
      hG_cont.measurable.comp hV_k
    exact (h1.sub h2).stronglyMeasurable
  have he_bdd_pt : ∀ k ω, |e (k + 1) ω| ≤ 8 := fun k ω ↦ by
    simp only [e, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    calc |F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω) -
            gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) a b|
        ≤ |F (Xseq (k + 1) ω) _| + |gradCov c ε μ ν _ a b| := abs_sub _ _
      _ ≤ 4 + 4 := add_le_add (hF_bdd _ _) (hG_ab_bdd _)
      _ = 8 := by norm_num
  have he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 μProb := fun k ↦
    MemLp.of_bound ((he_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable 8
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using he_bdd_pt k ω)
  have he_cond : ∀ k : ℕ, μProb[e (k + 1) | ℱ k] =ᵐ[μProb] 0 := fun k ↦ by
    have heq : e (k + 1) = (fun ω ↦ F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)) -
        (fun ω ↦ gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) a b) := by
      ext ω; simp [e]
    have hF_int : Integrable (fun ω ↦
        F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)) μProb := by
      have h1 := hF_comp ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl)
        ((hadpV k).mono (ℱ.le k) le_rfl)
      exact Integrable.of_bound h1.stronglyMeasurable.aestronglyMeasurable 4
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hF_bdd _ _)
    have hG_sm : StronglyMeasurable[ℱ k] (fun ω ↦
        gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) a b) :=
      (Continuous.matrix_elem hcont_G a b).comp_stronglyMeasurable (hadpV k).stronglyMeasurable
    have hG_int : Integrable (fun ω ↦
        gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) a b) μProb :=
      Integrable.of_bound (hG_sm.mono (ℱ.le k)).aestronglyMeasurable 4
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hG_ab_bdd _)
    have hcf := condExp_comp_of_indep (ℱ.le k) ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl)
      (hX_law k) (hX_indep k) (hadpV k) hF_meas hF_int
    have hcg : μProb[fun ω ↦ gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) a b | ℱ k] =
        fun ω ↦ gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) a b :=
      condExp_of_stronglyMeasurable (ℱ.le k) hG_sm hG_int
    rw [heq]
    filter_upwards [condExp_sub hF_int hG_int (ℱ k), hcf] with ω hsub h1
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub h1 ⊢
    rw [hsub, h1, hcg, ← gradCov_apply]
    exact sub_self _
  have he_bdd : ∀ᵐ ω ∂μProb, ∃ C : ℝ, ∀ k : ℕ,
      μProb[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C := by
    have hall : ∀ᵐ ω ∂μProb, ∀ k : ℕ,
        μProb[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ 64 := ae_all_iff.mpr fun k ↦ by
      have hm := condExp_mono (m := ℱ k) (he_L2 k).integrable_sq (integrable_const (64 : ℝ))
        (ae_of_all _ fun ω' ↦ by
          have h8 := abs_le.mp (he_bdd_pt k ω')
          have hsq : e (k + 1) ω' ^ 2 ≤ 64 := by nlinarith
          exact hsq)
      rwa [condExp_const (ℱ.le k) (64 : ℝ)] at hm
    exact hall.mono fun ω hω ↦ ⟨64, hω⟩
  let Z : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hZ_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (Z (k + 1)) := fun _ ↦ stronglyMeasurable_const
  have hZ_bdd : ∀ᵐ ω ∂μProb, ∃ M : ℝ, ∀ k : ℕ, |Z (k + 1) ω| ≤ M :=
    ae_of_all _ fun _ ↦ ⟨1, fun _ ↦ by simp [Z]⟩
  have hlaw := ae_tendsto_inv_mul_sum_Icc_mul_zero he_meas he_L2 he_cond he_bdd hZ_meas hZ_bdd
  filter_upwards [hlaw] with ω hω
  refine hω.congr fun n ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  dsimp only [Z, e, F]
  simp only [hk0, ↓reduceIte, one_mul]

private lemma sgnRegMatrix_entry_norm_le {J : ℕ} (hJ : 0 < J) {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n)
    (a b : Fin J) :
    ‖((n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n) a b‖ ≤
      (γ * Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν / (1 - β)) / (n : ℝ) ^ β := by
  open scoped Matrix.Norms.L2Operator in
  exact (Matrix.norm_apply_le_l2_opNorm _ a b).trans
    (norm_inv_smul_sgnRegMatrix_le hJ hν hγ hβ0 hβ1 hn)

/-- **Theorem `theo:asconvVn` part (2) (`\eqref{eq:convasSnSGN}`)**: under `0 ≤ α`, `0 < β`,
`α + β < 1/2`, `0 < γ`, and `V₀ ∈ L¹(μProb)` in `vJOrth J`, `S̄_n → G_ε(v*)` almost surely. -/
theorem ae_tendsto_sgnSBar {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {α γ β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 < β)
    (hαβ : α + β < 1 / 2) (hγ : 0 < γ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar) :
    ∀ᵐ ω ∂μProb,
      Tendsto (fun n ↦ sgnSBar c ε ν Xseq V₀ α γ β n ω) atTop (𝓝 (gradCov c ε μ ν vStar)) := by
  have hJ : 0 < J := by
    by_contra h0
    have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
    simp at hν_sum
  have hβ1 : β < 1 := by linarith
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hV_ae := ae_tendsto_sgnV c hε μProb μ hν hν_sum Xseq V₀ hα hβ0.le hαβ hγ hc_meas hc_int
    hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth hvStar_min
  have hcont_G : Continuous (gradCov c ε μ ν) := continuous_gradCov c hε μ hν hν_sum hc_aem
  have hm_mart : ∀ᵐ ω ∂μProb, ∀ a b : Fin J, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.Icc 1 n,
        ((gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp a *
         (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp b -
         gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) a b)) atTop (𝓝 0) :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      ae_tendsto_sgnSBar_martingale_entry c hε μProb μ hν hν_sum Xseq V₀ α γ β hc_meas hc_int
        hX_meas hX_law hX_indep hV0_meas a b
  have hRn_ab : ∀ a b : Fin J,
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n) a b) atTop (𝓝 0) := fun a b ↦ by
    have hbound : ∀ n : ℕ, 1 ≤ n → ‖((n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n) a b‖ ≤
        (γ * Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν / (1 - β)) / (n : ℝ) ^ β :=
      fun n hn ↦ sgnRegMatrix_entry_norm_le hJ (fun j ↦ (hν j).le) hγ.le hβ0.le hβ1 hn a b
    have hrhs : Tendsto (fun n : ℕ ↦
        (γ * Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν / (1 - β)) / (n : ℝ) ^ β)
        atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ β)⁻¹) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop).congr
          fun n ↦ Real.rpow_neg (Nat.cast_nonneg n) β
      simpa only [div_eq_mul_inv, mul_zero] using hr.const_mul _
    exact squeeze_zero_norm' (eventually_atTop.mpr ⟨1, hbound⟩) hrhs
  filter_upwards [hV_ae, hm_mart] with ω hV_ω hM_ω
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  have hces_ab : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) a b)
      atTop (𝓝 (gradCov c ε μ ν vStar a b)) := by
    let u : ℕ → ℝ := fun k ↦ gradCov c ε μ ν (sgnV c ε ν Xseq V₀ α γ β k ω) a b
    have hu_lim : Tendsto u atTop (𝓝 (gradCov c ε μ ν vStar a b)) :=
      (Continuous.matrix_elem hcont_G a b).continuousAt.tendsto.comp hV_ω
    have hreg := Filter.IsRegularMatrix.tendsto_toeplitzTransform
      (W := Filter.cesaroKernel) hu_lim
    refine hreg.congr fun n ↦ ?_
    rw [Filter.toeplitzTransform_cesaroKernel]
    simp only [smul_eq_mul]
    congr 1
    clear hu_lim hreg
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Finset.sum_range_succ, ih]
      simp [u]
  have hid_ab : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (1 : Matrix (Fin J) (Fin J) ℝ) a b)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ rfl
    simpa only [zero_mul] using hinv.mul_const ((1 : Matrix (Fin J) (Fin J) ℝ) a b)
  have htot := ((hid_ab.add (hM_ω a b)).add hces_ab).add (hRn_ab a b)
  simp only [zero_add, add_zero] at htot
  refine htot.congr fun n ↦ ?_
  rw [sgnSBar_def, sgnS_eq_one_add_sum]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, add_assoc ((n : ℝ)⁻¹ * (1 : Matrix (Fin J) (Fin J) ℝ) a b),
    ← Finset.sum_add_distrib]
  simp_rw [← mul_add, sub_add_cancel]
  rw [← Finset.mul_sum]
  ring

/-- **Combined Theorem `theo:asconvVn` (`\eqref{eq:convasVn}`, `\eqref{eq:convasSnSGN}`)**:
under `0 ≤ α < 1/2`, `0 < β`, `α + β < 1/2`, `0 < γ`, and `V₀ ∈ L²(μProb)` in `vJOrth J`,
`V̂_n → v*` and `S̄_n → G_ε(v*)` almost surely. -/
theorem sgn_almostSureConvergence {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {α γ β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 < β)
    (hαβ : α + β < 1 / 2) (hγ : 0 < γ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_L2 : MemLp V₀ 2 μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar) :
    (∀ᵐ ω ∂μProb, Tendsto (fun n ↦ sgnV c ε ν Xseq V₀ α γ β n ω) atTop (𝓝 vStar)) ∧
      (∀ᵐ ω ∂μProb, Tendsto (fun n ↦ sgnSBar c ε ν Xseq V₀ α γ β n ω) atTop
        (𝓝 (gradCov c ε μ ν vStar))) :=
  ⟨ae_tendsto_sgnV c hε μProb μ hν hν_sum Xseq V₀ hα hβ0.le hαβ hγ hc_meas hc_int
    hX_meas hX_law hX_indep hV0_meas (hV0_L2.integrable one_le_two) hV0_orth hvStar_orth
    hvStar_min,
   ae_tendsto_sgnSBar c hε μProb μ hν hν_sum Xseq V₀ hα hβ0 hαβ hγ hc_meas hc_int
    hX_meas hX_law hX_indep hV0_meas (hV0_L2.integrable one_le_two) hV0_orth hvStar_orth
    hvStar_min⟩

end AlmostSureConvergenceVAndS

/-! ### 2. Corollary `cor:convWnas`: Almost Sure Convergence of `Ŵ_n` -/

section AlmostSureConvergenceW

lemma abs_hEps_sub_le {X : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ}
    (hε : 0 < ε) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (x : X)
    (u v : EuclideanSpace ℝ (Fin J)) :
    |hEps c ε ν x v - hEps c ε ν x u| ≤ 2 * ‖v - u‖ := by
  let w : EuclideanSpace ℝ (Fin J) := v - u
  let φ : ℝ → ℝ := fun t ↦ hEps c ε ν x (u + t • w)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ⟪gradhEps c ε ν x (u + t • w), w⟫_ℝ t := fun t ↦ by
    have hg := (hasGradientAt_hEps hJ c hε.ne' hν x (u + t • w)).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ ↦ u + s • w) w t :=
      (((hasDerivAt_id t).smul_const w).const_add u).congr_deriv (by simp)
    refine (hg.comp_hasDerivAt t hl).congr_deriv ?_
    simp [InnerProductSpace.toDual_apply_apply]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ 2 * ‖w‖ := fun t _ ↦ by
    rw [(hderiv t).deriv, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_gradhEps_le c ε hν hν_sum x _) (norm_nonneg w))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [φ, one_smul, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one,
    w, add_sub_cancel] using hmvt

/-- **Corollary `cor:convWnas` (sharp `L¹` hypothesis)**: under `c(·, y_j) ∈ L¹(μ)`, nonnegativity
`0 ≤ c`, `0 ≤ α`, `0 ≤ β`, `α + β < 1/2`, `0 < γ`, and `V₀ ∈ L¹(μProb)`, `Ŵ_n → W_ε(μ, ν)` a.s.
-/
theorem ae_tendsto_sgnW_of_integrable {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {α γ β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hαβ : α + β < 1 / 2) (hγ : 0 < γ)
    (hc_nonneg : ∀ x j, 0 ≤ c x j) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar) :
    ∀ᵐ ω ∂μProb,
      Tendsto (fun n ↦ sgnW c ε ν Xseq V₀ α γ β n ω) atTop (𝓝 (primalOTCost c ε μ ν)) := by
  have hJ : 0 < J := by
    by_contra h0
    have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
    simp at hν_sum
  have hV_ae := ae_tendsto_sgnV c hε μProb μ hν hν_sum Xseq V₀ hα hβ0 hαβ hγ hc_meas hc_int
    hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth hvStar_min
  let φ : X → ℝ := fun x ↦ hEps c ε ν x vStar
  have hφ_meas : Measurable φ :=
    measurable_hEps_comp c ε ν hc_meas measurable_id measurable_const
  let Y : ℕ → Ω → ℝ := fun k ω ↦ φ (Xseq (k + 1) ω)
  have hφ_int : Integrable φ μ := integrable_hEps hJ c hε μ hν hc_int vStar
  have hY0_int : Integrable (Y 0) μProb := by
    have hX1_meas : Measurable (Xseq 1) := (hX_meas 0).mono (ℱ.le 1) le_rfl
    have hcomp : Integrable (φ ∘ Xseq 1) μProb :=
      (integrable_map_measure hφ_meas.stronglyMeasurable.aestronglyMeasurable
        hX1_meas.aemeasurable).mp (by rwa [hX_law 0])
    exact hcomp
  have hY_indep : Pairwise (fun i j ↦ Y i ⟂ᵢ[μProb] Y j) := fun i j hij ↦
    (pairwise_indepFun_shift hX_meas hX_indep hij).comp hφ_meas hφ_meas
  have hY_ident : ∀ i : ℕ, IdentDistrib (Y i) (Y 0) μProb μProb := fun i ↦ by
    refine ⟨(hφ_meas.comp ((hX_meas i).mono (ℱ.le (i + 1)) le_rfl)).aemeasurable,
      (hφ_meas.comp ((hX_meas 0).mono (ℱ.le 1) le_rfl)).aemeasurable, ?_⟩
    have hm1 : Measure.map (Y i) μProb = Measure.map φ (Measure.map (Xseq (i + 1)) μProb) :=
      (Measure.map_map hφ_meas ((hX_meas i).mono (ℱ.le (i + 1)) le_rfl)).symm
    have hm0 : Measure.map (Y 0) μProb = Measure.map φ (Measure.map (Xseq 1) μProb) :=
      (Measure.map_map hφ_meas ((hX_meas 0).mono (ℱ.le 1) le_rfl)).symm
    rw [hm1, hm0, hX_law i, hX_law 0]
  have hslln := ProbabilityTheory.strong_law_ae Y hY0_int hY_indep hY_ident
  have hEY0 : μProb[Y 0] = HEps c ε μ ν vStar := by
    have hm := integral_map (μ := μProb) ((hX_meas 0).mono (ℱ.le 1) le_rfl).aemeasurable
      hφ_meas.stronglyMeasurable.aestronglyMeasurable
    have hm' : ∫ x, φ x ∂Measure.map (Xseq 1) μProb = μProb[Y 0] := hm
    rw [hX_law 0] at hm'
    rw [← hm', HEps_def]
  rw [hEY0] at hslln
  have hot_eq := primalOTCost_eq_neg_HEps_minimizer c hε μ hν hν_sum hc_nonneg hc_int hvStar_min
  filter_upwards [hV_ae, hslln] with ω hV_ω hslln_ω
  have hnorm_ces : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      ‖sgnV c ε ν Xseq V₀ α γ β (k - 1) ω - vStar‖) atTop (𝓝 0) := by
    let u : ℕ → ℝ := fun k ↦ ‖sgnV c ε ν Xseq V₀ α γ β k ω - vStar‖
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      simpa only [u, sub_self, norm_zero] using (hV_ω.sub (tendsto_const_nhds (x := vStar))).norm
    have hreg := Filter.IsRegularMatrix.tendsto_toeplitzTransform
      (W := Filter.cesaroKernel) hu_lim
    refine hreg.congr fun n ↦ ?_
    rw [Filter.toeplitzTransform_cesaroKernel]
    simp only [smul_eq_mul]
    congr 1
    clear hu_lim hreg
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Finset.sum_range_succ, ih, Nat.add_sub_cancel]
  have hdiff_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      (hEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) -
        hEps c ε ν (Xseq k ω) vStar)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hnorm_ces.const_mul (2 : ℝ))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.Icc 1 n,
            (hEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) -
              hEps c ε ν (Xseq k ω) vStar)|
        ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
            |hEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω) -
              hEps c ε ν (Xseq k ω) vStar| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
            (2 * ‖sgnV c ε ν Xseq V₀ α γ β (k - 1) ω - vStar‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ abs_hEps_sub_le hJ c hε hν hν_sum _ _ _)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
            ‖sgnV c ε ν Xseq V₀ α γ β (k - 1) ω - vStar‖) := by
          rw [← Finset.mul_sum]; ring
  have hslln_Icc : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
      hEps c ε ν (Xseq k ω) vStar) atTop (𝓝 (HEps c ε μ ν vStar)) := by
    refine hslln_ω.congr fun n ↦ ?_
    simp only [smul_eq_mul]
    congr 1
    clear hslln_ω
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
  have hsum_neg := (hdiff_zero.add hslln_Icc).neg
  rw [zero_add, ← hot_eq] at hsum_neg
  refine hsum_neg.congr fun n ↦ ?_
  rw [sgnW_def, ← mul_add, ← Finset.sum_add_distrib]
  simp only [sub_add_cancel]

/-- **Corollary `cor:convWnas`**: under `∫ c(x, y_j)² dμ(x) < ∞` (`\eqref{Integrabilitycost2}`),
`0 ≤ c`, `0 ≤ α < 1/2`, `0 < β`, `α + β < 1/2`, `0 < γ`, and `V₀ ∈ L²(μProb)`,
`Ŵ_n → W_ε(μ, ν)` almost surely. -/
theorem ae_tendsto_sgnW {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {α γ β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 < β)
    (hαβ : α + β < 1 / 2) (hγ : 0 < γ)
    (hc_nonneg : ∀ x j, 0 ≤ c x j) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_sq_int : ∀ j, Integrable (fun x ↦ c x j ^ 2) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_L2 : MemLp V₀ 2 μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar) :
    ∀ᵐ ω ∂μProb,
      Tendsto (fun n ↦ sgnW c ε ν Xseq V₀ α γ β n ω) atTop (𝓝 (primalOTCost c ε μ ν)) := by
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun j ↦ by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hc_sq_int j))
      (hc_meas j).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hc_nonneg x j)]
    have h1 : c x j ≤ 1 + c x j ^ 2 := by nlinarith [sq_nonneg (c x j - 1)]
    simpa using h1
  exact ae_tendsto_sgnW_of_integrable c hε μProb μ hν hν_sum Xseq V₀ hα hβ0.le hαβ hγ
    hc_nonneg hc_meas hc_int hX_meas hX_law hX_indep hV0_meas (hV0_L2.integrable one_le_two)
    hV0_orth hvStar_orth hvStar_min

end AlmostSureConvergenceW

end Papers.arxiv_2107_05291
