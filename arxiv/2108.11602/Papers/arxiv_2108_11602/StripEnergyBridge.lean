module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.StripSemigroup
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Strip Energy Identities, Horizontal Smoothing, and Classical IVP Bridge

All-$L^2$ modewise and full-strip energy dissipation identities for `modePoiseuilleSemigroup` and
`poiseuilleSemigroup`, instantaneous horizontal $H^1_x$ smoothing for $t > 0$, and the uniqueness
bridge from classical solutions of the linearized Poiseuille IVP `\eqref{IVP linearized}` to the
contraction $C_0$-semigroup `poiseuilleSemigroup` under standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- All-$L^2$ modewise energy identity:
  `ae_memModeH1_modePoiseuilleSemigroup`,
  `integrableOn_modeGradNormSq_modePoiseuilleSemigroup`,
  `norm_modePoiseuilleSemigroup_sq_add_integral_eq_all`,
  `integral_modeGradNormSq_modePoiseuilleSemigroup_le`
- All-$L^2$ strip energy identity:
  `ae_memStripH1_poiseuilleSemigroup`,
  `integrableOn_stripGradNormSq_poiseuilleSemigroup`,
  `norm_poiseuilleSemigroup_sq_add_integral_eq`,
  `integral_stripGradNormSq_poiseuilleSemigroup_le`
- Instantaneous horizontal $H^1_x$ smoothing:
  `memStripH1x_poiseuilleSemigroup`,
  `norm_stripPartialX_poiseuilleSemigroup_projModeL2`,
  `norm_stripPartialX_poiseuilleSemigroup_sq_le`,
  `norm_stripPartialX_poiseuilleSemigroup_le_inv_sqrt`
- Classical linearized IVP bridge and non-vacuity:
  `eq_poiseuilleSemigroup_of_mode_hasDerivWithinAt`,
  `exists_nontrivial_poiseuilleSemigroup_nonzero`

## Source correspondence

- Energy dissipation identity `(368)` and `\eqref{primastima}` base:
  `norm_poiseuilleSemigroup_sq_add_integral_eq`, `integral_stripGradNormSq_poiseuilleSemigroup_le`
- Horizontal smoothing from `(375)`:
  `memStripH1x_poiseuilleSemigroup`, `norm_stripPartialX_poiseuilleSemigroup_le_inv_sqrt`
- Linearized IVP `\eqref{IVP linearized}` semigroup identification:
  `eq_poiseuilleSemigroup_of_mode_hasDerivWithinAt`

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. All-$L^2$ Mode Energy Identity -/

private lemma lp_modeL2_norm_sq_eq_integral {μ : Measure ℝ} (f : Lp ModeL2 2 μ) :
    ‖f‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ real_inner_self_eq_norm_sq (f s))

private lemma modeEnergy_approx_pack (ν : ℝ) (hν : 0 < ν) (j : ℤ) {T : ℝ} (hT : 0 ≤ T)
    (w₀ : ModeL2) :
    (∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
      MemModeH1
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)) ∧
      IntegrableOn
        (fun s : ℝ ↦ modeGradNormSq j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
        (Set.Ioc 0 T) volume ∧
      ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator T w₀‖ ^ 2 +
        2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀) =
        ‖w₀‖ ^ 2 := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hdense : Dense ((modePoiseuillePMap ν j).domainPow 2 : Set ModeL2) := by
    rw [← modePoiseuilleSemigroup_generator ν hν j]
    exact S.dense_domainPow 2
  obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp (hdense w₀)
  have hw_dom : ∀ n, w n ∈ modePoiseuilleDomainSubmodule j := fun n ↦ by
    rw [← modePoiseuillePMap_domain ν j]
    exact LinearPMap.domainPow_succ_le_domain _ 1 (hw_mem n)
  have hcont_w : ∀ n, ContinuousOn (fun s : ℝ ↦ S.realOperator s (w n)) (Set.Icc 0 T) :=
    fun n ↦ (S.realOperator_continuousOn_Ici (w n)).mono Icc_subset_Ici_self
  have hcont_dy : ∀ n,
      ContinuousOn (fun s : ℝ ↦ modeDerivY (S.realOperator s (w n))) (Set.Icc 0 T) :=
    fun n ↦ (continuousOn_modeDerivY_modePoiseuilleSemigroup ν hν j (hw_mem n)).mono
      Icc_subset_Ici_self
  have hmem_dy : ∀ n, MemLp (fun s : ℝ ↦ modeDerivY (S.realOperator s (w n))) 2 μ := fun n ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_dy n)
    exact MemLp.of_bound
      (((hcont_dy n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s (Ioc_subset_Icc_self hs))
  let vseq : ℕ → Lp ModeL2 2 μ := fun n ↦ (hmem_dy n).toLp _
  have hv_norm_diff : ∀ m n, ‖vseq m - vseq n‖ ^ 2 ≤ (2 * ν)⁻¹ * ‖w m - w n‖ ^ 2 := by
    intro m n
    have hdiff_dom : w m - w n ∈ modePoiseuilleDomainSubmodule j :=
      (modePoiseuilleDomainSubmodule j).sub_mem (hw_dom m) (hw_dom n)
    have hae : (⇑(vseq m - vseq n) : ℝ → ModeL2) =ᵐ[μ]
        fun s ↦ modeDerivY (S.realOperator s (w m - w n)) := by
      filter_upwards [Lp.coeFn_sub (vseq m) (vseq n), (hmem_dy m).coeFn_toLp,
        (hmem_dy n).coeFn_toLp] with s hsub hm hn
      rw [hsub, Pi.sub_apply]
      change (hmem_dy m).toLp _ s - (hmem_dy n).toLp _ s = _
      rw [hm, hn, map_sub,
        modeDerivY_sub
          (memModeH1_of_memModeH2 ((mem_modePoiseuilleDomainSubmodule j).mp
            (mem_modePoiseuilleDomain_realOperator ν hν j s (hw_dom m))).1)
          (memModeH1_of_memModeH2 ((mem_modePoiseuilleDomainSubmodule j).mp
            (mem_modePoiseuilleDomain_realOperator ν hν j s (hw_dom n))).1)]
    have hnorm_eq : ‖vseq m - vseq n‖ ^ 2 =
        ∫ s in (0 : ℝ)..T, ‖modeDerivY (S.realOperator s (w m - w n))‖ ^ 2 := by
      rw [lp_modeL2_norm_sq_eq_integral, intervalIntegral.integral_of_le hT]
      exact integral_congr_ae (hae.mono fun s hs ↦ congrArg (‖·‖ ^ 2) hs)
    have henergy := norm_modePoiseuilleSemigroup_sq_add_integral_eq ν hν j hdiff_dom hT
    have hcont_wdiff : ContinuousOn (fun s : ℝ ↦ S.realOperator s (w m - w n)) (Set.Icc 0 T) :=
      (S.realOperator_continuousOn_Ici (w m - w n)).mono Icc_subset_Ici_self
    have hcont_dydiff :
        ContinuousOn (fun s : ℝ ↦ modeDerivY (S.realOperator s (w m - w n))) (Set.Icc 0 T) :=
      (continuousOn_modeDerivY_modePoiseuilleSemigroup ν hν j
        ((modePoiseuillePMap ν j).domainPow 2 |>.sub_mem (hw_mem m) (hw_mem n))).mono
          Icc_subset_Ici_self
    have hint_le :
        ∫ s in (0 : ℝ)..T, ‖modeDerivY (S.realOperator s (w m - w n))‖ ^ 2 ≤
          ∫ s in (0 : ℝ)..T,
            ((j : ℝ) ^ 2 * ‖S.realOperator s (w m - w n)‖ ^ 2 +
              ‖modeDerivY (S.realOperator s (w m - w n))‖ ^ 2) :=
      intervalIntegral.integral_mono_on hT
        ((hcont_dydiff.norm.pow 2).intervalIntegrable_of_Icc hT)
        (((continuousOn_const.mul (hcont_wdiff.norm.pow 2)).add
          (hcont_dydiff.norm.pow 2)).intervalIntegrable_of_Icc hT)
        fun s _ ↦ le_add_of_nonneg_left (by positivity)
    have h2ν : 0 < 2 * ν := by positivity
    rw [hnorm_eq]
    have hbound : 2 * ν * ∫ s in (0 : ℝ)..T, ‖modeDerivY (S.realOperator s (w m - w n))‖ ^ 2 ≤
        ‖w m - w n‖ ^ 2 := by
      have hsq_nn : 0 ≤ ‖S.realOperator T (w m - w n)‖ ^ 2 := sq_nonneg _
      nlinarith
    calc ∫ s in (0 : ℝ)..T, ‖modeDerivY (S.realOperator s (w m - w n))‖ ^ 2
        = (2 * ν)⁻¹ * (2 * ν *
            ∫ s in (0 : ℝ)..T, ‖modeDerivY (S.realOperator s (w m - w n))‖ ^ 2) := by
          field_simp [h2ν.ne']
      _ ≤ (2 * ν)⁻¹ * ‖w m - w n‖ ^ 2 := mul_le_mul_of_nonneg_left hbound (by positivity)
  have hv_cauchy : CauchySeq vseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw_lim.cauchySeq (Real.sqrt (2 * ν) * ε)
      (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
    have hdist := hN m hm n hn
    rw [dist_eq_norm] at hdist
    have hsq : ‖w m - w n‖ ^ 2 < 2 * ν * ε ^ 2 := by
      have h1 := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
    calc ‖vseq m - vseq n‖ ^ 2 ≤ (2 * ν)⁻¹ * ‖w m - w n‖ ^ 2 := hv_norm_diff m n
      _ < (2 * ν)⁻¹ * (2 * ν * ε ^ 2) := mul_lt_mul_of_pos_left hsq (by positivity)
      _ = ε ^ 2 := by field_simp [hν.ne']
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hv_meas : TendstoInMeasure μ (fun n ↦ (vseq n : ℝ → ModeL2)) atTop (v : ℝ → ModeL2) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num) ?_
    have hnorm0 : Tendsto (fun n ↦ ‖vseq n - v‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hv_lim)
    have hof : Tendsto (fun n ↦ ENNReal.ofReal ‖vseq n - v‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hnorm0
    refine hof.congr fun n ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (vseq n) v)
  obtain ⟨ns, hns_mono, hns_ae⟩ := hv_meas.exists_seq_tendsto_ae
  have hae_repr : ∀ᵐ s ∂μ, ∀ k : ℕ, vseq (ns k) s = modeDerivY (S.realOperator s (w (ns k))) :=
    ae_all_iff.mpr fun k ↦ (hmem_dy (ns k)).coeFn_toLp
  have hae_h1_eq : ∀ᵐ s ∂μ,
      MemModeH1 (S.realOperator s w₀) ∧ modeDerivY (S.realOperator s w₀) = v s := by
    filter_upwards [hns_ae, hae_repr] with s hs_lim hs_eq
    rw [memModeH1_iff_weakDeriv]
    intro φ
    have hwk : Tendsto (fun k ↦ S.realOperator s (w (ns k))) atTop (𝓝 (S.realOperator s w₀)) :=
      ((S.realOperator s).continuous.tendsto w₀).comp (hw_lim.comp hns_mono.tendsto_atTop)
    have hdyk : Tendsto (fun k ↦ modeDerivY (S.realOperator s (w (ns k)))) atTop (𝓝 (v s)) :=
      hs_lim.congr fun k ↦ hs_eq k
    have hlhs : Tendsto (fun k ↦ ⟪S.realOperator s (w (ns k)),
        modeDerivY (φ.toLp 2 volume)⟫_ℂ) atTop
        (𝓝 ⟪S.realOperator s w₀, modeDerivY (φ.toLp 2 volume)⟫_ℂ) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hwk
    have hrhs : Tendsto (fun k ↦ -⟪modeDerivY (S.realOperator s (w (ns k))),
        φ.toLp 2 volume⟫_ℂ) atTop (𝓝 (-⟪v s, φ.toLp 2 volume⟫_ℂ)) :=
      ((continuous_id.inner continuous_const).neg).continuousAt.tendsto.comp hdyk
    have heq : ∀ k, ⟪S.realOperator s (w (ns k)), modeDerivY (φ.toLp 2 volume)⟫_ℂ =
        -⟪modeDerivY (S.realOperator s (w (ns k))), φ.toLp 2 volume⟫_ℂ := fun k ↦
      (memModeH1_iff_weakDeriv.mp
        ⟨memModeH1_of_memModeH2 ((mem_modePoiseuilleDomainSubmodule j).mp
          (mem_modePoiseuilleDomain_realOperator ν hν j s (hw_dom (ns k)))).1, rfl⟩) φ
    exact tendsto_nhds_unique (hlhs.congr heq) hrhs
  have hae_h1 : ∀ᵐ s ∂μ, MemModeH1 (S.realOperator s w₀) := hae_h1_eq.mono fun _ h ↦ h.1
  have hae_dy : (fun s ↦ modeDerivY (S.realOperator s w₀)) =ᵐ[μ] (v : ℝ → ModeL2) :=
    hae_h1_eq.mono fun _ h ↦ h.2
  have hint_w₀ : IntegrableOn (fun s : ℝ ↦ (j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2)
      (Set.Ioc 0 T) volume :=
    ((continuousOn_const.mul
      (((S.realOperator_continuousOn_Ici w₀).mono Icc_subset_Ici_self).norm.pow 2))
        |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_dy₀ : IntegrableOn (fun s : ℝ ↦ ‖modeDerivY (S.realOperator s w₀)‖ ^ 2)
      (Set.Ioc 0 T) volume := by
    have hv_int : Integrable (fun s : ℝ ↦ ‖v s‖ ^ 2) μ :=
      (L2.integrable_inner (𝕜 := ℝ) v v).congr
        (Eventually.of_forall fun s ↦ real_inner_self_eq_norm_sq (v s))
    exact hv_int.congr (hae_dy.symm.mono fun s hs ↦ congrArg (‖·‖ ^ 2) hs)
  have hint_grad : IntegrableOn (fun s : ℝ ↦ modeGradNormSq j (S.realOperator s w₀))
      (Set.Ioc 0 T) volume := by
    have hfun : (fun s : ℝ ↦ modeGradNormSq j (S.realOperator s w₀)) =
        fun s : ℝ ↦ (j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2 +
          ‖modeDerivY (S.realOperator s w₀)‖ ^ 2 := funext fun _ ↦ modeGradNormSq_def j _
    rw [hfun]
    exact hint_w₀.add hint_dy₀
  have hlim_T : Tendsto (fun n ↦ ‖S.realOperator T (w n)‖ ^ 2) atTop
      (𝓝 (‖S.realOperator T w₀‖ ^ 2)) :=
    (((S.realOperator T).continuous.norm.pow 2).tendsto w₀).comp hw_lim
  have hlim_0 : Tendsto (fun n ↦ ‖w n‖ ^ 2) atTop (𝓝 (‖w₀‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto w₀).comp hw_lim
  have hlim_dy_int : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..T, ‖modeDerivY (S.realOperator s (w n))‖ ^ 2) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, ‖modeDerivY (S.realOperator s w₀)‖ ^ 2)) := by
    have hnorm_lim : Tendsto (fun n ↦ ‖vseq n‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto v).comp hv_lim
    have heq_n : ∀ n, ‖vseq n‖ ^ 2 =
        ∫ s in (0 : ℝ)..T, ‖modeDerivY (S.realOperator s (w n))‖ ^ 2 := fun n ↦ by
      rw [lp_modeL2_norm_sq_eq_integral, intervalIntegral.integral_of_le hT]
      exact integral_congr_ae ((hmem_dy n).coeFn_toLp.mono fun s hs ↦ congrArg (‖·‖ ^ 2) hs)
    have heq_v : ‖v‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖modeDerivY (S.realOperator s w₀)‖ ^ 2 := by
      rw [lp_modeL2_norm_sq_eq_integral, intervalIntegral.integral_of_le hT]
      exact integral_congr_ae (hae_dy.symm.mono fun s hs ↦ congrArg (‖·‖ ^ 2) hs)
    rw [heq_v] at hnorm_lim
    exact hnorm_lim.congr heq_n
  have hlim_w_int : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..T, (j : ℝ) ^ 2 * ‖S.realOperator s (w n)‖ ^ 2) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, (j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2)) := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw_lim 1 one_pos
    set C : ℝ := (∑ k ∈ Finset.range N, ‖w k‖) + ‖w₀‖ + 1
    have hC_nn : 0 ≤ C := by positivity
    have hC : ∀ n, ‖w n‖ ≤ C := fun n ↦ by
      by_cases hn : n < N
      · have h1 : ‖w n‖ ≤ ∑ k ∈ Finset.range N, ‖w k‖ :=
          Finset.single_le_sum (fun k _ ↦ norm_nonneg (w k)) (Finset.mem_range.mpr hn)
        have h2 : 0 ≤ ‖w₀‖ := norm_nonneg _
        linarith
      · have hdist := hN n (Nat.le_of_not_lt hn)
        rw [dist_eq_norm] at hdist
        have htri : ‖w n‖ ≤ ‖w₀‖ + 1 := by
          have := norm_sub_norm_le (w n) w₀
          linarith
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖w k‖ :=
          Finset.sum_nonneg fun k _ ↦ norm_nonneg _
        linarith
    simp_rw [intervalIntegral.integral_of_le hT]
    refine tendsto_integral_of_dominated_convergence
      (fun _ : ℝ ↦ (j : ℝ) ^ 2 * C ^ 2)
      (fun n ↦ ((continuousOn_const.mul ((hcont_w n).norm.pow 2)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun s ↦ ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_modePoiseuilleSemigroup_le ν hν j s (w n)).trans (hC n)) 2
    · exact ((continuous_const.mul
        ((S.realOperator s).continuous.norm.pow 2)).tendsto w₀).comp hw_lim
  have hlim_grad_int : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..T,
        ((j : ℝ) ^ 2 * ‖S.realOperator s (w n)‖ ^ 2 +
          ‖modeDerivY (S.realOperator s (w n))‖ ^ 2)) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, modeGradNormSq j (S.realOperator s w₀))) := by
    have hadd := hlim_w_int.add hlim_dy_int
    have htarget :
        (∫ s in (0 : ℝ)..T, (j : ℝ) ^ 2 * ‖S.realOperator s w₀‖ ^ 2) +
          (∫ s in (0 : ℝ)..T, ‖modeDerivY (S.realOperator s w₀)‖ ^ 2) =
        ∫ s in (0 : ℝ)..T, modeGradNormSq j (S.realOperator s w₀) := by
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT |>.mpr hint_w₀)
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT |>.mpr hint_dy₀)]
      exact intervalIntegral.integral_congr fun s _ ↦ (modeGradNormSq_def j _).symm
    rw [htarget] at hadd
    refine hadd.congr fun n ↦ ?_
    exact (intervalIntegral.integral_add
      ((continuousOn_const.mul ((hcont_w n).norm.pow 2)).intervalIntegrable_of_Icc hT)
      (((hcont_dy n).norm.pow 2).intervalIntegrable_of_Icc hT)).symm
  have hlhs_lim := hlim_T.add (hlim_grad_int.const_mul (2 * ν))
  have henergy_eq :
      ‖S.realOperator T w₀‖ ^ 2 +
        2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j (S.realOperator s w₀) = ‖w₀‖ ^ 2 :=
    tendsto_nhds_unique
      (hlhs_lim.congr fun n ↦ norm_modePoiseuilleSemigroup_sq_add_integral_eq ν hν j (hw_dom n) hT)
      hlim_0
  exact ⟨hae_h1, hint_grad, henergy_eq⟩

/-- Almost-everywhere $H^1(\mathbb{R})$ smoothing along `modePoiseuilleSemigroup` on $(0, T]$ for
every initial datum $w_0 \in L^2(\mathbb{R})$. -/
theorem ae_memModeH1_modePoiseuilleSemigroup (ν : ℝ) (hν : 0 < ν) (j : ℤ) {T : ℝ} (hT : 0 ≤ T)
    (w₀ : ModeL2) :
    ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
      MemModeH1
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀) :=
  (modeEnergy_approx_pack ν hν j hT w₀).1

/-- Integrability of $s \mapsto j^2 \|w(s)\|^2 + \|\partial_y w(s)\|^2$ on $(0, T]$ along
`modePoiseuilleSemigroup` for every $w_0 \in L^2(\mathbb{R})$. -/
theorem integrableOn_modeGradNormSq_modePoiseuilleSemigroup (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {T : ℝ} (hT : 0 ≤ T) (w₀ : ModeL2) :
    IntegrableOn
      (fun s : ℝ ↦ modeGradNormSq j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀))
      (Set.Ioc 0 T) volume :=
  (modeEnergy_approx_pack ν hν j hT w₀).2.1

/-- Full $L^2$ modewise energy dissipation identity for every $w_0 \in L^2(\mathbb{R})$ and
$T \ge 0$:
$\|e^{\mathcal{L}_{\nu, j} T} w_0\|^2 + 2\nu \int_0^T (j^2 \|w(s)\|^2 + \|\partial_y w(s)\|^2)\,ds
= \|w_0\|^2$. -/
theorem norm_modePoiseuilleSemigroup_sq_add_integral_eq_all (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {T : ℝ} (hT : 0 ≤ T) (w₀ : ModeL2) :
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator T w₀‖ ^ 2 +
      2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀) =
      ‖w₀‖ ^ 2 :=
  (modeEnergy_approx_pack ν hν j hT w₀).2.2

/-- Immediate integrated modewise dissipation bound
$\int_0^T (j^2 \|w(s)\|^2 + \|\partial_y w(s)\|^2)\,ds \le (2\nu)^{-1} \|w_0\|^2$. -/
theorem integral_modeGradNormSq_modePoiseuilleSemigroup_le (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {T : ℝ} (hT : 0 ≤ T) (w₀ : ModeL2) :
    ∫ s in (0 : ℝ)..T, modeGradNormSq j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀) ≤
      (2 * ν)⁻¹ * ‖w₀‖ ^ 2 := by
  have heq := norm_modePoiseuilleSemigroup_sq_add_integral_eq_all ν hν j hT w₀
  have h2ν : 0 < 2 * ν := by positivity
  have hle : 2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j
        ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀) ≤
      ‖w₀‖ ^ 2 := by
    have hnn : 0 ≤
        ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator T w₀‖ ^ 2 :=
      sq_nonneg _
    linarith
  calc ∫ s in (0 : ℝ)..T, modeGradNormSq j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)
      = (2 * ν)⁻¹ * (2 * ν * ∫ s in (0 : ℝ)..T, modeGradNormSq j
          ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s w₀)) := by
        field_simp [h2ν.ne']
    _ ≤ (2 * ν)⁻¹ * ‖w₀‖ ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)

/-! ### 2. All-$L^2$ Strip Energy Identity -/

private lemma stripEnergy_pack (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) (g : StripL2) :
    (∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
      MemStripH1 ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g)) ∧
      IntegrableOn
        (fun s : ℝ ↦ stripGradNormSq
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g))
        (Set.Ioc 0 T) volume ∧
      ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator T g‖ ^ 2 +
        2 * ν * ∫ s in (0 : ℝ)..T, stripGradNormSq
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g) =
        ‖g‖ ^ 2 := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let M : ℤ → ℝ → ℝ := fun j s ↦
    modeGradNormSq j ((modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator s
      (stripModeCLM j g))
  have hM_nn : ∀ j s, 0 ≤ M j s := fun j s ↦ modeGradNormSq_nonneg j _
  have hM_int : ∀ j, Integrable (M j) μ := fun j ↦
    integrableOn_modeGradNormSq_modePoiseuilleSemigroup ν hν j hT (stripModeCLM j g)
  have hM_sum_int : Summable (fun j : ℤ ↦ ∫ s in (0 : ℝ)..T, M j s) :=
    ((summable_norm_stripModeCLM_sq g).mul_left (2 * ν)⁻¹).of_nonneg_of_le
      (fun j ↦ intervalIntegral.integral_nonneg hT fun s _ ↦ hM_nn j s)
      (fun j ↦ integral_modeGradNormSq_modePoiseuilleSemigroup_le ν hν j hT (stripModeCLM j g))
  let F : ℤ → ℝ → ℝ≥0∞ := fun j s ↦ ENNReal.ofReal (M j s)
  have hF_meas : ∀ j, AEMeasurable (F j) μ := fun j ↦
    (hM_int j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlint_j : ∀ j, ∫⁻ s, F j s ∂μ = ENNReal.ofReal (∫ s in (0 : ℝ)..T, M j s) := fun j ↦ by
    rw [intervalIntegral.integral_of_le hT]
    exact (ofReal_integral_eq_lintegral_ofReal (hM_int j)
      (Eventually.of_forall fun s ↦ hM_nn j s)).symm
  have hlint_sum : ∫⁻ s, (∑' j : ℤ, F j s) ∂μ =
      ENNReal.ofReal (∑' j : ℤ, ∫ s in (0 : ℝ)..T, M j s) := by
    rw [lintegral_tsum hF_meas]
    simp_rw [hlint_j]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ intervalIntegral.integral_nonneg hT fun s _ ↦ hM_nn j s) hM_sum_int).symm
  have hlint_lt_top : ∫⁻ s, (∑' j : ℤ, F j s) ∂μ < ⊤ := by
    rw [hlint_sum]; exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ s ∂μ, (∑' j : ℤ, F j s) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hF_meas) hlint_lt_top.ne
  have hae_h1_all : ∀ᵐ s ∂μ, ∀ j : ℤ, MemModeH1 (stripModeCLM j (S.realOperator s g)) := by
    refine ae_all_iff.mpr fun j ↦ ?_
    filter_upwards [ae_memModeH1_modePoiseuilleSemigroup ν hν j hT (stripModeCLM j g)] with s hs
    rwa [stripModeCLM_poiseuilleSemigroup]
  have hae_stripH1 : ∀ᵐ s ∂μ, MemStripH1 (S.realOperator s g) := by
    filter_upwards [hae_h1_all, hae_fin] with s hs_h1 hs_fin
    refine memStripH1_iff.mpr ⟨hs_h1, ?_⟩
    have hsum_M : Summable (fun j : ℤ ↦ M j s) := by
      have hto : Summable (fun j : ℤ ↦ (F j s).toReal) := ENNReal.summable_toReal hs_fin.ne
      exact hto.congr fun j ↦ ENNReal.toReal_ofReal (hM_nn j s)
    refine hsum_M.congr fun j ↦ ?_
    dsimp only [M]
    rw [modeGradNormSq_def, stripModeCLM_poiseuilleSemigroup]
  have hae_grad_eq : ∀ᵐ s ∂μ,
      stripGradNormSq (S.realOperator s g) = 2 * Real.pi * (∑' j : ℤ, F j s).toReal := by
    filter_upwards [hae_stripH1, hae_fin] with s hs_h1 hs_fin
    rw [stripGradNormSq_eq_tsum hs_h1]
    congr 1
    rw [ENNReal.tsum_toReal_eq fun j ↦ ENNReal.ofReal_ne_top]
    refine tsum_congr fun j ↦ ?_
    rw [ENNReal.toReal_ofReal (hM_nn j s)]
    dsimp only [M]
    rw [modeGradNormSq_def]
    simp only [S, stripModeCLM_poiseuilleSemigroup]
  have htoReal_int : Integrable (fun s : ℝ ↦ (∑' j : ℤ, F j s).toReal) μ := by
    refine ⟨(AEMeasurable.tsum hF_meas).ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ s, ‖(∑' j : ℤ, F j s).toReal‖ₑ ∂μ ≤ ∫⁻ s, (∑' j : ℤ, F j s) ∂μ := by
      refine lintegral_mono fun s ↦ ?_
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    exact hle.trans_lt hlint_lt_top
  have hgrad_int : IntegrableOn (fun s : ℝ ↦ stripGradNormSq (S.realOperator s g))
      (Set.Ioc 0 T) volume :=
    (htoReal_int.const_mul (2 * Real.pi)).congr (hae_grad_eq.mono fun s hs ↦ hs.symm)
  have hgrad_int_eq : ∫ s in (0 : ℝ)..T, stripGradNormSq (S.realOperator s g) =
      2 * Real.pi * ∑' j : ℤ, ∫ s in (0 : ℝ)..T, M j s := by
    rw [intervalIntegral.integral_of_le hT, integral_congr_ae hae_grad_eq, integral_const_mul]
    congr 1
    have hof := ofReal_integral_eq_lintegral_ofReal htoReal_int
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have hl_eq : ∫⁻ s, ENNReal.ofReal (∑' j : ℤ, F j s).toReal ∂μ =
        ∫⁻ s, (∑' j : ℤ, F j s) ∂μ :=
      lintegral_congr_ae (hae_fin.mono fun s hs ↦ ENNReal.ofReal_toReal hs.ne)
    rw [hl_eq, hlint_sum] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      (tsum_nonneg fun j ↦ intervalIntegral.integral_nonneg hT fun s _ ↦ hM_nn j s)).mp hof
  have henergy : ‖S.realOperator T g‖ ^ 2 +
      2 * ν * ∫ s in (0 : ℝ)..T, stripGradNormSq (S.realOperator s g) = ‖g‖ ^ 2 := by
    rw [norm_stripL2_sq_eq_tsum (S.realOperator T g), norm_stripL2_sq_eq_tsum g, hgrad_int_eq]
    have hsumT : Summable (fun j : ℤ ↦ ‖stripModeCLM j (S.realOperator T g)‖ ^ 2) :=
      summable_norm_stripModeCLM_sq (S.realOperator T g)
    have hcomb :
        (∑' j : ℤ, ‖stripModeCLM j (S.realOperator T g)‖ ^ 2) +
          2 * ν * (∑' j : ℤ, ∫ s in (0 : ℝ)..T, M j s) =
        ∑' j : ℤ, ‖stripModeCLM j g‖ ^ 2 := by
      rw [← tsum_mul_left, ← hsumT.tsum_add (hM_sum_int.mul_left (2 * ν))]
      refine tsum_congr fun j ↦ ?_
      rw [stripModeCLM_poiseuilleSemigroup]
      exact norm_modePoiseuilleSemigroup_sq_add_integral_eq_all ν hν j hT (stripModeCLM j g)
    calc 2 * Real.pi * (∑' j : ℤ, ‖stripModeCLM j (S.realOperator T g)‖ ^ 2) +
          2 * ν * (2 * Real.pi * ∑' j : ℤ, ∫ s in (0 : ℝ)..T, M j s)
        = 2 * Real.pi * ((∑' j : ℤ, ‖stripModeCLM j (S.realOperator T g)‖ ^ 2) +
            2 * ν * ∑' j : ℤ, ∫ s in (0 : ℝ)..T, M j s) := by ring
      _ = 2 * Real.pi * ∑' j : ℤ, ‖stripModeCLM j g‖ ^ 2 := by rw [hcomb]
  exact ⟨hae_stripH1, hgrad_int, henergy⟩

/-- Almost-everywhere $H^1(\mathbb{T} \times \mathbb{R})$ smoothing along `poiseuilleSemigroup`
on $(0, T]$ for every $g \in L^2(\mathbb{T} \times \mathbb{R})$. -/
theorem ae_memStripH1_poiseuilleSemigroup (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) (g : StripL2) :
    ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T),
      MemStripH1 ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g) :=
  (stripEnergy_pack ν hν hT g).1

/-- Integrability of $s \mapsto \|\nabla (e^{\mathcal{L}_\nu s} g)\|_{L^2}^2$ on $(0, T]$ for
every $g \in L^2(\mathbb{T} \times \mathbb{R})$. -/
theorem integrableOn_stripGradNormSq_poiseuilleSemigroup (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    (g : StripL2) :
    IntegrableOn
      (fun s : ℝ ↦ stripGradNormSq
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g))
      (Set.Ioc 0 T) volume :=
  (stripEnergy_pack ν hν hT g).2.1

/-- Full $L^2$ strip energy dissipation identity `(368)` for every $g \in L^2$ and $T \ge 0$:
$\|e^{\mathcal{L}_\nu T} g\|_{L^2}^2 + 2\nu \int_0^T \|\nabla e^{\mathcal{L}_\nu s} g\|_{L^2}^2\,ds
= \|g\|_{L^2}^2$. -/
theorem norm_poiseuilleSemigroup_sq_add_integral_eq (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    (g : StripL2) :
    ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator T g‖ ^ 2 +
      2 * ν * ∫ s in (0 : ℝ)..T, stripGradNormSq
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g) =
      ‖g‖ ^ 2 :=
  (stripEnergy_pack ν hν hT g).2.2

/-- Integrated strip dissipation bound `\eqref{primastima}` base:
$\int_0^T \|\nabla e^{\mathcal{L}_\nu s} g\|_{L^2}^2\,ds \le (2\nu)^{-1} \|g\|_{L^2}^2$. -/
theorem integral_stripGradNormSq_poiseuilleSemigroup_le (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    (g : StripL2) :
    ∫ s in (0 : ℝ)..T, stripGradNormSq
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g) ≤
      (2 * ν)⁻¹ * ‖g‖ ^ 2 := by
  have heq := norm_poiseuilleSemigroup_sq_add_integral_eq ν hν hT g
  have h2ν : 0 < 2 * ν := by positivity
  have hle : 2 * ν * ∫ s in (0 : ℝ)..T, stripGradNormSq
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g) ≤ ‖g‖ ^ 2 := by
    have hnn : 0 ≤
        ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator T g‖ ^ 2 :=
      sq_nonneg _
    linarith
  calc ∫ s in (0 : ℝ)..T, stripGradNormSq
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g)
      = (2 * ν)⁻¹ * (2 * ν * ∫ s in (0 : ℝ)..T, stripGradNormSq
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator s g)) := by
        field_simp [h2ν.ne']
    _ ≤ (2 * ν)⁻¹ * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_left hle (by positivity)

/-! ### 3. Instantaneous Horizontal $H^1_x$ Smoothing ($t > 0$) -/

private lemma mul_exp_neg_two_mul_le (x : ℝ) :
    x * Real.exp (-2 * x) ≤ (2 * Real.exp 1)⁻¹ := by
  have hexp : 2 * x ≤ Real.exp (2 * x - 1) := by
    linarith [Real.add_one_le_exp (2 * x - 1)]
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hprod : 2 * Real.exp 1 * (x * Real.exp (-2 * x)) ≤ 1 := by
    have h1 : 2 * x * Real.exp 1 ≤ Real.exp (2 * x) := by
      have hsub := mul_le_mul_of_nonneg_right hexp (Real.exp_pos 1).le
      rwa [← Real.exp_add, sub_add_cancel] at hsub
    calc 2 * Real.exp 1 * (x * Real.exp (-2 * x))
        = (2 * x * Real.exp 1) * Real.exp (-2 * x) := by ring
      _ ≤ Real.exp (2 * x) * Real.exp (-2 * x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero]
  have h2e : 0 < 2 * Real.exp 1 := by positivity
  calc x * Real.exp (-2 * x)
      = (2 * Real.exp 1)⁻¹ * (2 * Real.exp 1 * (x * Real.exp (-2 * x))) := by
        field_simp [h2e.ne']
    _ ≤ (2 * Real.exp 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (2 * Real.exp 1)⁻¹ := mul_one _

private lemma mode_sq_norm_poiseuilleSemigroup_le (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 < t)
    (g : StripL2) (j : ℤ) :
    (j : ℝ) ^ 2 *
        ‖stripModeCLM j
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ^ 2 ≤
      (2 * Real.exp 1 * ν * t)⁻¹ * ‖stripModeCLM j (projNonzeroL2 g)‖ ^ 2 := by
  by_cases hj : j = 0
  · subst hj
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · simp only [stripModeCLM_poiseuilleSemigroup, stripModeCLM_projNonzeroL2, hj, ↓reduceIte]
    have hmode := pow_le_pow_left₀ (norm_nonneg _)
      (norm_modePoiseuilleSemigroup_le_exp ν hν j ht.le (stripModeCLM j g)) 2
    rw [mul_pow, ← Real.exp_nat_mul] at hmode
    have hfactor : (j : ℝ) ^ 2 * Real.exp ((2 : ℕ) * (-ν * (j : ℝ) ^ 2 * t)) ≤
        (2 * Real.exp 1 * ν * t)⁻¹ := by
      have hνt : 0 < ν * t := mul_pos hν ht
      have hkey := mul_exp_neg_two_mul_le (ν * (j : ℝ) ^ 2 * t)
      have heq1 : (j : ℝ) ^ 2 * Real.exp ((2 : ℕ) * (-ν * (j : ℝ) ^ 2 * t)) =
          (ν * t)⁻¹ * ((ν * (j : ℝ) ^ 2 * t) * Real.exp (-2 * (ν * (j : ℝ) ^ 2 * t))) := by
        have hexp_eq : (2 : ℕ) * (-ν * (j : ℝ) ^ 2 * t) = -2 * (ν * (j : ℝ) ^ 2 * t) := by
          push_cast; ring
        rw [hexp_eq]
        field_simp [hνt.ne']
      rw [heq1]
      calc (ν * t)⁻¹ * ((ν * (j : ℝ) ^ 2 * t) * Real.exp (-2 * (ν * (j : ℝ) ^ 2 * t)))
          ≤ (ν * t)⁻¹ * (2 * Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = (2 * Real.exp 1 * ν * t)⁻¹ := by
            rw [← mul_inv]; congr 1; ring
    calc (j : ℝ) ^ 2 *
          ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
              (stripModeCLM j g)‖ ^ 2
        ≤ (j : ℝ) ^ 2 * (Real.exp ((2 : ℕ) * (-ν * (j : ℝ) ^ 2 * t)) *
            ‖stripModeCLM j g‖ ^ 2) := mul_le_mul_of_nonneg_left hmode (sq_nonneg _)
      _ = ((j : ℝ) ^ 2 * Real.exp ((2 : ℕ) * (-ν * (j : ℝ) ^ 2 * t))) *
            ‖stripModeCLM j g‖ ^ 2 := by ring
      _ ≤ (2 * Real.exp 1 * ν * t)⁻¹ * ‖stripModeCLM j g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)

/-- Instantaneous horizontal $H^1_x$ smoothing: $e^{\mathcal{L}_\nu t} g \in H^1_x$ for every
$g \in L^2$ and $t > 0$. -/
theorem memStripH1x_poiseuilleSemigroup (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 < t) (g : StripL2) :
    MemStripH1x
      ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) :=
  memStripH1x_iff.mpr <|
    ((summable_norm_stripModeCLM_sq (projNonzeroL2 g)).mul_left
      (2 * Real.exp 1 * ν * t)⁻¹).of_nonneg_of_le (fun _ ↦ by positivity)
      (mode_sq_norm_poiseuilleSemigroup_le ν hν ht g)

/-- Exact single-band horizontal derivative norm identity along `poiseuilleSemigroup` for all
$t \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem norm_stripPartialX_poiseuilleSemigroup_projModeL2 (ν : ℝ) (hν : 0 < ν) (t : ℝ) (k : ℕ)
    (g : StripL2) :
    ‖stripPartialX
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
          (projModeL2 k g))‖ =
      (k : ℝ) *
        ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
          (projModeL2 k g)‖ := by
  rw [poiseuilleSemigroup_projModeL2, norm_stripPartialX_projModeL2]

/-- Squared horizontal $H^1_x$ smoothing estimate for $t > 0$:
$\|\partial_x e^{\mathcal{L}_\nu t} g\|_{L^2}^2 \le
(2 e \nu t)^{-1} \|\mathbb{P}_{\neq} g\|_{L^2}^2$. -/
theorem norm_stripPartialX_poiseuilleSemigroup_sq_le (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 < t)
    (g : StripL2) :
    ‖stripPartialX
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ^ 2 ≤
      (2 * Real.exp 1 * ν * t)⁻¹ * ‖projNonzeroL2 g‖ ^ 2 := by
  have hx := memStripH1x_poiseuilleSemigroup ν hν ht g
  rw [norm_stripPartialX_sq hx, norm_stripL2_sq_eq_tsum (projNonzeroL2 g)]
  have htsum :
      (∑' j : ℤ, (j : ℝ) ^ 2 *
        ‖stripModeCLM j
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ^ 2) ≤
      (2 * Real.exp 1 * ν * t)⁻¹ * ∑' j : ℤ, ‖stripModeCLM j (projNonzeroL2 g)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact (memStripH1x_iff.mp hx).tsum_le_tsum (mode_sq_norm_poiseuilleSemigroup_le ν hν ht g)
      ((summable_norm_stripModeCLM_sq (projNonzeroL2 g)).mul_left _)
  calc 2 * Real.pi * ∑' j : ℤ, (j : ℝ) ^ 2 *
          ‖stripModeCLM j
            ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ^ 2
      ≤ 2 * Real.pi * ((2 * Real.exp 1 * ν * t)⁻¹ *
          ∑' j : ℤ, ‖stripModeCLM j (projNonzeroL2 g)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htsum Real.two_pi_pos.le
    _ = (2 * Real.exp 1 * ν * t)⁻¹ *
          (2 * Real.pi * ∑' j : ℤ, ‖stripModeCLM j (projNonzeroL2 g)‖ ^ 2) := by ring

/-- Instantaneous horizontal $H^1_x$ smoothing bound for $t > 0$:
$\|\partial_x e^{\mathcal{L}_\nu t} g\|_{L^2} \le
(2 e \nu t)^{-1/2} \|\mathbb{P}_{\neq} g\|_{L^2}$. -/
theorem norm_stripPartialX_poiseuilleSemigroup_le_inv_sqrt (ν : ℝ) (hν : 0 < ν) {t : ℝ}
    (ht : 0 < t) (g : StripL2) :
    ‖stripPartialX
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ≤
      (Real.sqrt (2 * Real.exp 1 * ν * t))⁻¹ * ‖projNonzeroL2 g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  exact norm_stripPartialX_poiseuilleSemigroup_sq_le ν hν ht g

/-! ### 4. Classical Linearized IVP Bridge & Non-Vacuity -/

private lemma linearPMap_congr_apply {A B : ModeL2 →ₗ.[ℝ] ModeL2} (hAB : A = B) {x : ModeL2}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) : A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB; rfl

private lemma eq_modePoiseuilleSemigroup_of_hasDerivWithinAt (ν : ℝ) (hν : 0 < ν) (j : ℤ)
    {w : ℝ → ModeL2}
    (hdom : ∀ t : ℝ, 0 ≤ t → w t ∈ modePoiseuilleDomainSubmodule j)
    (hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt w (modePoiseuilleApply ν j (w t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    w t = (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t (w 0) := by
  let S := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup
  have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
    (DifferentiableOn.continuousOn fun s hs ↦ (hderiv s hs).differentiableWithinAt).mono
      Icc_subset_Ici_self
  have hzero : ∀ u ∈ Set.Ico (0 : ℝ) t,
      HasDerivWithinAt (fun v : ℝ ↦ S.realOperator (t - v) (w v)) 0 (Set.Ici u) u := by
    intro u hu
    have hrpos : 0 < t - u := sub_pos.mpr hu.2
    have hwu : w u ∈ S.domain := by
      rw [modePoiseuilleSemigroup_domain]; exact hdom u hu.1
    have hgen_eq : S.generator ⟨w u, by rwa [S.generator_domain]⟩ =
        modePoiseuilleApply ν j (w u) := by
      have hdom' : w u ∈ (modePoiseuillePMap ν j).domain := by
        rw [modePoiseuillePMap_domain]; exact hdom u hu.1
      have h := linearPMap_congr_apply (modePoiseuilleSemigroup_generator ν hν j)
        (by rw [S.generator_domain]; exact hwu) hdom'
      rw [h, modePoiseuillePMap_apply]
    have hback : HasDerivAt (fun v : ℝ ↦ S.realOperator (t - v) (w u))
        (-(S.realOperator (t - u) (modePoiseuilleApply ν j (w u)))) u := by
      have hpsi := S.realOperator_hasDerivWithinAt_Ici ⟨w u, hwu⟩ hrpos.le
      rw [S.realOperator_generator_map ⟨w u, hwu⟩] at hpsi
      change HasDerivWithinAt (fun v : ℝ ↦ S.realOperator v (w u))
        (S.realOperator (t - u) (S.generator ⟨w u, by rwa [S.generator_domain]⟩))
        (Set.Ici 0) (t - u) at hpsi
      rw [hgen_eq] at hpsi
      exact (hpsi.hasDerivAt (Ici_mem_nhds hrpos)).comp_const_sub t u
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hslope_w : Tendsto (slope w u) (𝓝[Set.Ici u \ {u}] u)
        (𝓝 (modePoiseuilleApply ν j (w u))) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp ((hderiv u hu.1).mono (Ici_subset_Ici.mpr hu.1)))
    have htime : Tendsto (fun v : ℝ ↦ t - v) (𝓝[Set.Ici u \ {u}] u) (𝓝 (t - u)) :=
      ((continuous_sub_left t).tendsto u).mono_left nhdsWithin_le_nhds
    have hterm1 : Tendsto (fun v : ℝ ↦ S.realOperator (t - v) (slope w u v))
        (𝓝[Set.Ici u \ {u}] u) (𝓝 (S.realOperator (t - u) (modePoiseuilleApply ν j (w u)))) :=
      S.tendsto_realOperator_apply htime hslope_w
    have hterm2 : Tendsto (slope (fun v : ℝ ↦ S.realOperator (t - v) (w u)) u)
        (𝓝[Set.Ici u \ {u}] u)
        (𝓝 (-(S.realOperator (t - u) (modePoiseuilleApply ν j (w u))))) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hback.hasDerivWithinAt
    have hsum : Tendsto
        (fun v : ℝ ↦ S.realOperator (t - v) (slope w u v) +
          slope (fun v : ℝ ↦ S.realOperator (t - v) (w u)) u v)
        (𝓝[Set.Ici u \ {u}] u) (𝓝 0) := by
      simpa only [add_neg_cancel] using hterm1.add hterm2
    refine hsum.congr fun v ↦ ?_
    simp only [slope_def_module, map_smul, map_sub]
    rw [← smul_add, sub_add_sub_cancel]
  have hconst := S.realOperator_apply_eq_of_hasDerivWithinAt_zero (f := fun u ↦ t - u)
    (continuous_sub_left t).continuousOn hw_cont hzero t (right_mem_Icc.mpr ht)
  simpa only [sub_self, sub_zero, S.realOperator_zero_apply] using hconst

/-- Uniqueness bridge for `StripL2`-valued orbits whose Fourier modes lie in
`modePoiseuilleDomainSubmodule j` and satisfy the modewise linearized Poiseuille ODE on
`Set.Ici 0`. -/
theorem eq_poiseuilleSemigroup_of_mode_hasDerivWithinAt (ν : ℝ) (hν : 0 < ν)
    {ωL2 : ℝ → StripL2} {gL2 : StripL2} (h0 : ωL2 0 = gL2)
    (hdom : ∀ j : ℤ, ∀ t : ℝ, 0 ≤ t → stripModeCLM j (ωL2 t) ∈ modePoiseuilleDomainSubmodule j)
    (hderiv : ∀ j : ℤ, ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s : ℝ ↦ stripModeCLM j (ωL2 s))
        (modePoiseuilleApply ν j (stripModeCLM j (ωL2 t))) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ωL2 t = (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t gL2 :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_poiseuilleSemigroup, ← h0]
    exact eq_modePoiseuilleSemigroup_of_hasDerivWithinAt ν hν j (hdom j) (hderiv j) ht

/-- Non-vacuity witness for `poiseuilleSemigroup` on the non-shear subspace
$\mathbb{P}_{\neq} L^2$. -/
theorem exists_nontrivial_poiseuilleSemigroup_nonzero (ν : ℝ) (hν : 0 < ν) :
    ∃ g : StripL2, projNonzeroL2 g = g ∧ g ≠ 0 ∧
      (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator 0 g ≠ 0 := by
  refine ⟨embedModePosCLM 1 modeGaussian, ?_, ?_, ?_⟩
  · refine stripL2_ext_modes fun j ↦ ?_
    rw [stripModeCLM_projNonzeroL2]
    split_ifs with hj
    · subst hj
      exact (stripModeCLM_embedModePosCLM_other one_ne_zero (j := 0) (by decide) modeGaussian).symm
    · rfl
  · intro h0
    have h1 := congrArg (stripModeCLM 1) h0
    rw [map_zero, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      stripModeCLM_embedModePosCLM_pos one_ne_zero modeGaussian] at h1
    exact modeGaussian_ne_zero h1
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero_apply]
    intro h0
    have h1 := congrArg (stripModeCLM 1) h0
    rw [map_zero, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      stripModeCLM_embedModePosCLM_pos one_ne_zero modeGaussian] at h1
    exact modeGaussian_ne_zero h1

end Papers.arxiv_2108_11602
