module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dai Pra Paolo, Sartori Elena, Tolotti
   Marco, "Polarization and coherence in mean field games driven by private and social utility",
   arXiv:2107.06667 (v1), https://arxiv.org/abs/2107.06667. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06667.Defs
public import Papers.arxiv_2107_06667.PolarizedFacts
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polarized Equilibria of the Binary Mean Field Game

This module establishes existence, uniqueness, continuity, and boundary asymptotics of the
critical tangency horizon $T_c^{(1)}(\epsilon, m_0)$, followed by the complete classification of
polarized coherent equilibria ($m \in (\epsilon, 1]$) and polarized incoherent equilibria
($m \in [-1, -\epsilon)$) from `arXiv:2107.06667v1`.

## Main declarations

- `Papers.arxiv_2107_06667.IsCriticalHorizonRegime`,
  `Papers.arxiv_2107_06667.existsUnique_tc1`, `Papers.arxiv_2107_06667.tc1`,
  `Papers.arxiv_2107_06667.tc1_pos`, `Papers.arxiv_2107_06667.tc1_spec`,
  `Papers.arxiv_2107_06667.tc1_unique`, `Papers.arxiv_2107_06667.tc1_lt_tStar`,
  `Papers.arxiv_2107_06667.continuousOn_tc1`,
  `Papers.arxiv_2107_06667.tendsto_tc1_nhdsGT_epsStar1`: critical tangency horizon
  $T_c^{(1)}(\epsilon, m_0)$, its continuity on $(\epsilon_*^{(1)}(m_0), 1)$, and its right-hand
  limit at $\epsilon_*^{(1)}(m_0)$.
- `Papers.arxiv_2107_06667.polarizedCoherentSol`,
  `Papers.arxiv_2107_06667.prop_polarizedCoherent_case_i`,
  `Papers.arxiv_2107_06667.prop_polarizedCoherent_case_ii`,
  `Papers.arxiv_2107_06667.prop_polarizedCoherent_case_iii_le_epsStar1`,
  `Papers.arxiv_2107_06667.prop_polarizedCoherent_case_iii_gt_epsStar1`: classification of
  polarized coherent equilibria (``).
- `Papers.arxiv_2107_06667.prop_polarizedIncoherent_case_i`,
  `Papers.arxiv_2107_06667.prop_polarizedIncoherent_case_ii`: classification of polarized
  incoherent equilibria (``).

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), Section 3
  (``–``) and Appendix A.
-/

public section

namespace Papers.arxiv_2107_06667

open Set Filter Topology

/-! ### Critical tangency horizon $T_c^{(1)}(\epsilon, \mu)$, continuity, and boundary limit -/

/-- Parameter regime in which $T_c^{(1)}(\epsilon, \mu) > 0$ exists uniquely. -/
def IsCriticalHorizonRegime (ε μ : ℝ) : Prop :=
  μ < 1 ∧ ((0 < μ ∧ epsStar1 μ < ε ∧ ε < 1) ∨ (μ ≤ 0 ∧ 0 < ε ∧ ε < 1))

/-- Unfolding characterization of `IsCriticalHorizonRegime`. -/
@[simp] theorem isCriticalHorizonRegime_iff (ε μ : ℝ) :
    IsCriticalHorizonRegime ε μ ↔
      μ < 1 ∧ ((0 < μ ∧ epsStar1 μ < ε ∧ ε < 1) ∨ (μ ≤ 0 ∧ 0 < ε ∧ ε < 1)) := by
  rfl

private theorem regime_bounds {ε μ : ℝ} (h : IsCriticalHorizonRegime ε μ) :
    0 < ε ∧ ε < 1 ∧ μ < ε ∧ μ < 1 := by
  rcases h with ⟨hμ1, ⟨hμ0, hεlo, hε1⟩ | ⟨hμ0, hε0, hε1⟩⟩
  · have hμ_lo := (epsStar1_spec hμ0 hμ1).1.1
    exact ⟨by linarith, hε1, by linarith, hμ1⟩
  · exact ⟨hε0, hε1, by linarith, hμ1⟩

private theorem exists_pos_witness_in_regime {ε μ : ℝ} (h : IsCriticalHorizonRegime ε μ) :
    ∃ Tp mp : ℝ, 0 < Tp ∧ mp ∈ Ioo ε 1 ∧ 0 < consistencyGap mp ε Tp μ := by
  obtain ⟨hε0, hε1, hμε, hμ1⟩ := regime_bounds h
  by_cases hhalf : (1 + μ) / 2 ≤ ε
  · let mp : ℝ := (ε + 1) / 2
    have hmp : mp ∈ Ioo ε 1 := ⟨by dsimp [mp]; linarith, by dsimp [mp]; linarith⟩
    have hlim := tendsto_consistencyGap_atTop (m₀ := μ) hε0 hmp.1
    have h1mp : (0 : ℝ) < 1 - mp := sub_pos.mpr hmp.2
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds h1mp))
    exact ⟨max T₀ 1, mp, by positivity, hmp, hT₀ (max T₀ 1) (le_max_left _ _)⟩
  · push Not at hhalf
    obtain ⟨hTp, _, _⟩ := tStar_pos_and_rad hε0 hμε hhalf
    have hslope : 0 < polarizedBoundarySlope ε (tStar ε μ) μ := by
      rcases h with ⟨_, ⟨hμ0, hεlo, _⟩ | ⟨hμ0, _, _⟩⟩
      · exact (epsStar1_spec hμ0 hμ1).2.2.2 ε ⟨hεlo, hhalf⟩
      · exact polarizedBoundarySlope_tStar_pos_of_nonpos hμ0 hε0 hhalf
    obtain ⟨mp, hmp, hpos⟩ := exists_pos_of_self_nonneg_slope_pos hε0 hε1 hTp
      (le_of_eq (consistencyGap_self_tStar hε0 hμε hhalf).symm) hslope
    exact ⟨tStar ε μ, mp, hTp, hmp, hpos⟩

private theorem exists_neg_witness_in_regime {ε μ : ℝ} (h : IsCriticalHorizonRegime ε μ) :
    ∃ Tm : ℝ, 0 < Tm ∧ ∀ m ∈ Icc ε 1, consistencyGap m ε Tm μ < 0 := by
  obtain ⟨hε0, hε1, hμε, _⟩ := regime_bounds h
  let g : ℝ × ℝ → ℝ := fun p ↦
    1 - p.1 - (1 - μ) * ((1 + p.1 * p.2) ^ 2 + ε ^ 2 * p.2 ^ 2) /
      ((1 + p.1 * p.2) ^ 2 - ε ^ 2 * p.2 ^ 2) ^ 2
  have hcont : ContinuousOn g (Icc ε 1 ×ˢ Icc 0 1) := by
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    rintro ⟨m, T⟩ ⟨hm, hT⟩
    dsimp only at hm hT
    have hdiff : (1 + m * T) ^ 2 - ε ^ 2 * T ^ 2 = ((m + ε) * T + 1) * ((m - ε) * T + 1) := by
      ring
    rw [hdiff]
    have ha : 0 < (m + ε) * T + 1 := by nlinarith [hm.1, hT.1]
    have hb : 0 < (m - ε) * T + 1 := by nlinarith [hm.1, hT.1]
    exact pow_ne_zero 2 (mul_pos ha hb).ne'
  have htube : ∀ m ∈ Icc ε 1, ∃ U ∈ 𝓝 m, ∃ V ∈ 𝓝 (0 : ℝ),
      ∀ p ∈ U ×ˢ V, p ∈ Icc ε 1 ×ˢ Icc 0 1 → g p < 0 := by
    intro m hm
    have hg0 : g (m, 0) < 0 := by
      have hval : g (m, 0) = μ - m := by simp [g]
      linarith [hval, hm.1]
    have hnhds : {p : ℝ × ℝ | g p < 0} ∈ 𝓝[Icc ε 1 ×ˢ Icc 0 1] (m, 0) :=
      (hcont (m, 0) ⟨hm, left_mem_Icc.mpr zero_le_one⟩).eventually (Iio_mem_nhds hg0)
    obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    exact ⟨U, hU, V, hV, fun p hp hmem ↦ hsub ⟨hUV hp, hmem⟩⟩
  obtain ⟨V, hV, hV_prop⟩ := (isCompact_Icc (a := ε) (b := 1)).induction_on
    (p := fun s ↦ ∃ V ∈ 𝓝 (0 : ℝ),
      ∀ m ∈ s, ∀ T ∈ V, (m, T) ∈ Icc ε 1 ×ˢ Icc 0 1 → g (m, T) < 0)
    ⟨univ, univ_mem, fun _ h _ _ _ ↦ False.elim h⟩
    (fun _ _ hsub ⟨V, hV, hP⟩ ↦ ⟨V, hV, fun m hm T hT hmem ↦ hP m (hsub hm) T hT hmem⟩)
    (fun _ _ ⟨V₁, hV₁, hP₁⟩ ⟨V₂, hV₂, hP₂⟩ ↦
      ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, fun m hm T hT hmem ↦
        hm.elim (fun h1 ↦ hP₁ m h1 T hT.1 hmem) (fun h2 ↦ hP₂ m h2 T hT.2 hmem)⟩)
    (fun m hm ↦ by
      obtain ⟨U, hU, V, hV, hP⟩ := htube m hm
      exact ⟨U, nhdsWithin_le_nhds hU, V, hV, fun m' hm' T hT hmem ↦ hP (m', T) ⟨hm', hT⟩ hmem⟩)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
  let Tm : ℝ := min (δ / 2) (1 / 2)
  have hTm : 0 < Tm := lt_min (by linarith) (by norm_num)
  refine ⟨Tm, hTm, fun m hm ↦ ?_⟩
  rw [consistencyGap_eq_polarizedGapSmooth hε0 hTm hm.1,
    polarizedGapSmooth_eq_rational hε0.ne' hTm.ne']
  have hdist : Tm ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hTm]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact hV_prop m hm Tm (hδ hdist) ⟨hm, ⟨hTm.le, le_trans (min_le_right _ _) (by norm_num)⟩⟩

private theorem continuousOn_consistencyGap_Icc {ε T m₀ : ℝ} (hε0 : 0 < ε) (hT : 0 < T) :
    ContinuousOn (fun m ↦ consistencyGap m ε T m₀) (Icc ε 1) := by
  refine ContinuousOn.congr ?_ (fun m hm ↦ by
    rw [consistencyGap_eq_polarizedGapSmooth hε0 hT hm.1, polarizedGapSmooth_apply])
  intro m hm
  have hεT : 0 < ε * T := mul_pos hε0 hT
  have hy : 1 < (1 + m * T) / (ε * T) := by rw [one_lt_div hεT]; nlinarith [hm.1]
  have harg : ContinuousAt (fun m' : ℝ ↦ (1 + m' * T) / (ε * T)) m :=
    ContinuousAt.div (by fun_prop) continuousAt_const hεT.ne'
  have hphi : ContinuousAt (fun m' : ℝ ↦ polarizedPhi ((1 + m' * T) / (ε * T))) m :=
    ContinuousAt.comp (g := polarizedPhi) (f := fun m' : ℝ ↦ (1 + m' * T) / (ε * T))
      (hasDerivAt_polarizedPhi hy).continuousAt harg
  have hsm : ContinuousAt
      (fun m' : ℝ ↦ 1 - m' - ((1 - m₀) / (ε ^ 2 * T ^ 2)) *
        polarizedPhi ((1 + m' * T) / (ε * T))) m :=
    ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_id).sub
      ((continuousAt_const (y := (1 - m₀) / (ε ^ 2 * T ^ 2))).mul hphi)
  exact hsm.continuousWithinAt

/-- Existence and uniqueness of the critical tangency horizon $T_c^{(1)}(\epsilon, \mu) > 0$. -/
theorem existsUnique_tc1 {ε μ : ℝ} (h : IsCriticalHorizonRegime ε μ) :
    ∃! T : ℝ, 0 < T ∧ IsTangentToZeroOn (fun m ↦ consistencyGap m ε T μ) (Ioo ε 1) := by
  obtain ⟨hε0, hε1, hμε, hμ1⟩ := regime_bounds h
  obtain ⟨Tm, hTm, hneg⟩ := exists_neg_witness_in_regime h
  obtain ⟨Tp, mp, hTp, hmp, hpos⟩ := exists_pos_witness_in_regime h
  have hTm_lt : Tm < Tp := by
    by_contra hge; push Not at hge
    have hmono := strictMonoOn_consistencyGap_time (m₀ := μ) hε0 hmp.1 hμ1
    have h1 := hneg mp ⟨le_of_lt hmp.1, le_of_lt hmp.2⟩
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have := hmono hTp.le hTm.le hgt; linarith
  let M : ℝ → ℝ := fun T ↦ sSup ((fun m ↦ consistencyGap m ε T μ) '' Icc ε 1)
  have hne_Icc : (Icc ε 1).Nonempty := ⟨ε, left_mem_Icc.mpr hε1.le⟩
  have hcont_m : ∀ T : ℝ, 0 < T → ContinuousOn (fun m ↦ consistencyGap m ε T μ) (Icc ε 1) :=
    fun _ hT ↦ continuousOn_consistencyGap_Icc hε0 hT
  have hatt : ∀ T : ℝ, 0 < T → ∃ m₀ ∈ Icc ε 1, consistencyGap m₀ ε T μ = M T := by
    intro T hT
    obtain ⟨m₀, hm₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne_Icc (hcont_m T hT)
    exact ⟨m₀, hm₀, le_antisymm
      (le_csSup (isCompact_Icc.bddAbove_image (hcont_m T hT)) (mem_image_of_mem _ hm₀))
      (csSup_le (hne_Icc.image _) (by rintro _ ⟨m, hm, rfl⟩; exact hmax hm))⟩
  have hM_cont : ContinuousOn M (Icc Tm Tp) := by
    let g : ℝ × ℝ → ℝ := fun p ↦ polarizedGapSmooth p.1 ε p.2 μ
    have hg_cont : ContinuousOn g (Icc ε 1 ×ˢ Icc Tm Tp) := by
      refine ContinuousOn.congr ?_ (fun p _ ↦ polarizedGapSmooth_apply p.1 ε p.2 μ)
      rintro ⟨m, T⟩ ⟨hm, hT⟩
      dsimp only at hm hT
      have hTpos : 0 < T := lt_of_lt_of_le hTm hT.1
      have hεT : 0 < ε * T := mul_pos hε0 hTpos
      have hy : 1 < (1 + m * T) / (ε * T) := by rw [one_lt_div hεT]; nlinarith [hm.1]
      have harg : ContinuousAt (fun p : ℝ × ℝ ↦ (1 + p.1 * p.2) / (ε * p.2)) (m, T) :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
      have hphi : ContinuousAt (fun p : ℝ × ℝ ↦ polarizedPhi ((1 + p.1 * p.2) / (ε * p.2)))
          (m, T) :=
        ContinuousAt.comp (g := polarizedPhi) (f := fun p : ℝ × ℝ ↦ (1 + p.1 * p.2) / (ε * p.2))
          (hasDerivAt_polarizedPhi hy).continuousAt harg
      have hpref : ContinuousAt (fun p : ℝ × ℝ ↦ (1 - μ) / (ε ^ 2 * p.2 ^ 2)) (m, T) :=
        ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)
      have hsm : ContinuousAt (fun p : ℝ × ℝ ↦
          1 - p.1 - ((1 - μ) / (ε ^ 2 * p.2 ^ 2)) *
            polarizedPhi ((1 + p.1 * p.2) / (ε * p.2))) (m, T) :=
        ((continuousAt_const (y := (1 : ℝ))).sub continuousAt_fst).sub (hpref.mul hphi)
      exact hsm.continuousWithinAt
    have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont
    rw [Metric.continuousOn_iff]
    intro T₀ hT₀ δ hδ
    obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuousOn_iff.mp hunif (δ / 2) (by linarith)
    refine ⟨η, hη0, fun T hT hdist ↦ ?_⟩
    have hTpos : 0 < T := lt_of_lt_of_le hTm hT.1
    have hT₀pos : 0 < T₀ := lt_of_lt_of_le hTm hT₀.1
    obtain ⟨m₀, hm₀, heq₀⟩ := hatt T₀ hT₀pos
    obtain ⟨m₁, hm₁, heq₁⟩ := hatt T hTpos
    have hd0 : dist (m₀, T₀) (m₀, T) < η := by
      rw [Prod.dist_eq]; dsimp only; rw [dist_self, max_eq_right dist_nonneg, dist_comm]
      exact hdist
    have hd1 : dist (m₁, T) (m₁, T₀) < η := by
      rw [Prod.dist_eq]; dsimp only; rw [dist_self, max_eq_right dist_nonneg]; exact hdist
    have h1 := lt_of_le_of_lt (le_abs_self _) (hη (m₀, T₀) ⟨hm₀, hT₀⟩ (m₀, T) ⟨hm₀, hT⟩ hd0)
    have h2 := lt_of_le_of_lt (le_abs_self _) (hη (m₁, T) ⟨hm₁, hT⟩ (m₁, T₀) ⟨hm₁, hT₀⟩ hd1)
    have hm₀_le : consistencyGap m₀ ε T μ ≤ M T :=
      le_csSup (isCompact_Icc.bddAbove_image (hcont_m T hTpos)) (mem_image_of_mem _ hm₀)
    have hm₁_le : consistencyGap m₁ ε T₀ μ ≤ M T₀ :=
      le_csSup (isCompact_Icc.bddAbove_image (hcont_m T₀ hT₀pos)) (mem_image_of_mem _ hm₁)
    dsimp only [g] at h1 h2
    rw [← consistencyGap_eq_polarizedGapSmooth hε0 hT₀pos hm₀.1, heq₀,
      ← consistencyGap_eq_polarizedGapSmooth hε0 hTpos hm₀.1] at h1
    rw [← consistencyGap_eq_polarizedGapSmooth hε0 hTpos hm₁.1, heq₁,
      ← consistencyGap_eq_polarizedGapSmooth hε0 hT₀pos hm₁.1] at h2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hM_neg : M Tm < 0 := by
    obtain ⟨m₀, hm₀, heq⟩ := hatt Tm hTm; rw [← heq]; exact hneg m₀ hm₀
  have hM_pos : 0 < M Tp := lt_of_lt_of_le hpos
    (le_csSup (isCompact_Icc.bddAbove_image (hcont_m Tp hTp))
      (mem_image_of_mem _ ⟨le_of_lt hmp.1, le_of_lt hmp.2⟩))
  obtain ⟨Tc, hTc_mem, hTc_eq⟩ :=
    intermediate_value_Icc hTm_lt.le hM_cont ⟨le_of_lt hM_neg, le_of_lt hM_pos⟩
  have hTc_pos : 0 < Tc := lt_of_lt_of_le hTm hTc_mem.1
  have hTc_spec : IsTangentToZeroOn (fun m ↦ consistencyGap m ε Tc μ) (Ioo ε 1) := by
    rw [isTangentToZeroOn_consistencyGap_iff hε0 hε1 hTc_pos hμ1]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [← hTc_eq]
      exact le_csSup (isCompact_Icc.bddAbove_image (hcont_m Tc hTc_pos))
        (mem_image_of_mem _ ⟨le_of_lt hm.1, hm.2⟩)
    · obtain ⟨mc, hmc, heq⟩ := hatt Tc hTc_pos
      rw [hTc_eq] at heq
      have hne1 : mc ≠ 1 := by
        intro h1; rw [h1] at heq; linarith [consistencyGap_one_neg hε0 hε1 hTc_pos hμ1]
      have hneε : mc ≠ ε := by
        intro hεeq; rw [hεeq] at heq
        by_cases hhalf : (1 + μ) / 2 ≤ ε
        · have hlim := tendsto_consistencyGap_self_atTop (m₀ := μ) hε0
          have hmono := strictMonoOn_consistencyGap_self_time (m₀ := μ) hε0 hμ1
          have hT1 : 0 < consistencyGap ε ε (Tc + 1) μ := by
            have hstep := hmono hTc_pos.le (by linarith : 0 ≤ Tc + 1) (by linarith : Tc < Tc + 1)
            dsimp only at hstep; linarith
          have hbig : (1 + μ - 2 * ε) / 2 < consistencyGap ε ε (Tc + 1) μ := by linarith
          obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hbig))
          have hstep2 := hmono (by linarith : 0 ≤ Tc + 1)
            (by linarith [le_max_left (Tc + 2) T₃] : 0 ≤ max (Tc + 2) T₃)
            (by linarith [le_max_left (Tc + 2) T₃] : Tc + 1 < max (Tc + 2) T₃)
          dsimp only at hstep2
          have hstep3 := hT₃ (max (Tc + 2) T₃) (le_max_right _ _)
          linarith
        · push Not at hhalf
          have hlt_star : Tc < tStar ε μ := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq' | hgt
            · have hslope : 0 < polarizedBoundarySlope ε (tStar ε μ) μ := by
                rcases h with ⟨_, ⟨hμ0, hεlo, _⟩ | ⟨hμ0, _, _⟩⟩
                · exact (epsStar1_spec hμ0 hμ1).2.2.2 ε ⟨hεlo, hhalf⟩
                · exact polarizedBoundarySlope_tStar_pos_of_nonpos hμ0 hε0 hhalf
              rw [heq'] at hslope
              obtain ⟨m₂, hm₂, hp₂⟩ := exists_pos_of_self_nonneg_slope_pos hε0 hε1 hTc_pos
                (le_of_eq heq.symm) hslope
              have := le_csSup (isCompact_Icc.bddAbove_image (hcont_m Tc hTc_pos))
                (mem_image_of_mem _ ⟨le_of_lt hm₂.1, le_of_lt hm₂.2⟩)
              linarith
            · linarith [((consistencyGap_self_sign_iff hε0 hμε hhalf hTc_pos).2.2).mpr hgt]
          linarith [((consistencyGap_self_sign_iff hε0 hμε hhalf hTc_pos).2.1).mpr hlt_star]
      exact ⟨mc, ⟨lt_of_le_of_ne hmc.1 (Ne.symm hneε), lt_of_le_of_ne hmc.2 hne1⟩, heq⟩
  refine ⟨Tc, ⟨hTc_pos, hTc_spec⟩, ?_⟩
  rintro T' ⟨hT'pos, hT'spec⟩
  rw [isTangentToZeroOn_consistencyGap_iff hε0 hε1 hT'pos hμ1] at hT'spec
  rw [isTangentToZeroOn_consistencyGap_iff hε0 hε1 hTc_pos hμ1] at hTc_spec
  rcases lt_trichotomy T' Tc with hlt | rfl | hgt
  · obtain ⟨m', hm', hz'⟩ := hT'spec.2
    have h1 := strictMonoOn_consistencyGap_time (m₀ := μ) hε0 hm'.1 hμ1 hT'pos.le hTc_pos.le hlt
    have h2 := hTc_spec.1 m' ⟨hm'.1, le_of_lt hm'.2⟩; linarith
  · rfl
  · obtain ⟨mc, hmc, hzc⟩ := hTc_spec.2
    have h1 := strictMonoOn_consistencyGap_time (m₀ := μ) hε0 hmc.1 hμ1 hTc_pos.le hT'pos.le hgt
    have h2 := hT'spec.1 mc ⟨hmc.1, le_of_lt hmc.2⟩; linarith

/-- Critical tangency horizon $T_c^{(1)}(\epsilon, \mu) > 0$ on `IsCriticalHorizonRegime ε μ`. -/
noncomputable def tc1 (ε μ : ℝ) : ℝ :=
  @dite _ (IsCriticalHorizonRegime ε μ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_tc1 h)) (fun _ ↦ 0)

/-- Positivity of $T_c^{(1)}(\epsilon, \mu)$ on `IsCriticalHorizonRegime ε μ`. -/
theorem tc1_pos {ε μ : ℝ} (h : IsCriticalHorizonRegime ε μ) : 0 < tc1 ε μ := by
  simp only [tc1, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec (existsUnique_tc1 h)).1.1

/-- Tangency characterization of $T_c^{(1)}(\epsilon, \mu)$ on `IsCriticalHorizonRegime ε μ`. -/
theorem tc1_spec {ε μ : ℝ} (h : IsCriticalHorizonRegime ε μ) :
    IsTangentToZeroOn (fun m ↦ consistencyGap m ε (tc1 ε μ) μ) (Ioo ε 1) := by
  simp only [tc1, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec (existsUnique_tc1 h)).1.2

/-- Uniqueness of $T_c^{(1)}(\epsilon, \mu)$ as a positive tangency horizon. -/
theorem tc1_unique {ε μ T : ℝ} (h : IsCriticalHorizonRegime ε μ) (hT : 0 < T)
    (htan : IsTangentToZeroOn (fun m ↦ consistencyGap m ε T μ) (Ioo ε 1)) :
    T = tc1 ε μ := by
  simp only [tc1, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec (existsUnique_tc1 h)).2 T ⟨hT, htan⟩

/-- When $\epsilon < (1 + \mu) / 2$ in `IsCriticalHorizonRegime ε μ`, $T_c^{(1)}(\epsilon, \mu) <
T^*(\epsilon, \mu)$. -/
theorem tc1_lt_tStar {ε μ : ℝ} (h : IsCriticalHorizonRegime ε μ) (hhalf : ε < (1 + μ) / 2) :
    tc1 ε μ < tStar ε μ := by
  obtain ⟨hε0, hε1, hμε, hμ1⟩ := regime_bounds h
  have hTc := tc1_pos h
  have htan := (isTangentToZeroOn_consistencyGap_iff hε0 hε1 hTc hμ1).mp (tc1_spec h)
  obtain ⟨mc, hmc, hzc⟩ := htan.2
  have hslope : 0 < polarizedBoundarySlope ε (tStar ε μ) μ := by
    rcases h with ⟨_, ⟨hμ0, hεlo, _⟩ | ⟨hμ0, _, _⟩⟩
    · exact (epsStar1_spec hμ0 hμ1).2.2.2 ε ⟨hεlo, hhalf⟩
    · exact polarizedBoundarySlope_tStar_pos_of_nonpos hμ0 hε0 hhalf
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hgt
  · have hzero := consistencyGap_self_tStar hε0 hμε hhalf
    rw [heq] at hzero hslope
    obtain ⟨m₂, hm₂, hp₂⟩ := exists_pos_of_self_nonneg_slope_pos hε0 hε1 hTc
      (le_of_eq hzero.symm) hslope
    linarith [htan.1 m₂ ⟨hm₂.1, le_of_lt hm₂.2⟩]
  · have hself_pos := ((consistencyGap_self_sign_iff hε0 hμε hhalf hTc).2.2).mpr hgt
    have hlt := (strictConcaveOn_consistencyGap_Ici hε0 hTc hμ1).2
      le_rfl (le_of_lt hmc.1) hmc.1.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    have hmid_mem : (1 / 2 : ℝ) * ε + (1 / 2 : ℝ) * mc ∈ Ioc ε 1 :=
      ⟨by linarith [hmc.1], by linarith [hmc.2]⟩
    have hmid_le := htan.1 _ hmid_mem
    linarith

private theorem tc1_bounds_of_signs {ε μ Tm Tp : ℝ} (h : IsCriticalHorizonRegime ε μ)
    (hTm : 0 < Tm) (hTp : 0 < Tp)
    (hneg : ∀ m ∈ Icc ε 1, consistencyGap m ε Tm μ < 0)
    (hpos : ∃ m ∈ Ioo ε 1, 0 < consistencyGap m ε Tp μ) :
    Tm < tc1 ε μ ∧ tc1 ε μ < Tp := by
  obtain ⟨hε0, hε1, _, hμ1⟩ := regime_bounds h
  have hTc := tc1_pos h
  have htan := (isTangentToZeroOn_consistencyGap_iff hε0 hε1 hTc hμ1).mp (tc1_spec h)
  obtain ⟨mc, hmc, hzc⟩ := htan.2
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hmc_neg := hneg mc ⟨le_of_lt hmc.1, le_of_lt hmc.2⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := strictMonoOn_consistencyGap_time (m₀ := μ) hε0 hmc.1 hμ1 hTc.le hTm.le hlt
      linarith
  · obtain ⟨mp, hmp, hpp⟩ := hpos
    by_contra hge; push Not at hge
    have hmp_le := htan.1 mp ⟨hmp.1, le_of_lt hmp.2⟩
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have := strictMonoOn_consistencyGap_time (m₀ := μ) hε0 hmp.1 hμ1 hTp.le hTc.le hgt
      linarith

private theorem neg_on_Icc_of_param_near {ε₀ T μ : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ < 1)
    (hT : 0 < T) (hneg : ∀ m ∈ Icc ε₀ 1, consistencyGap m ε₀ T μ < 0) :
    ∃ δ > 0, ∀ ε, |ε - ε₀| < δ → 0 < ε → ε < 1 →
      ∀ m ∈ Icc ε 1, consistencyGap m ε T μ < 0 := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    polarizedGapSmooth ((1 - p.1) * p.2 + p.1) p.2 T μ
  have hcont : ContinuousOn g (Icc 0 1 ×ˢ Icc (ε₀ / 2) ((ε₀ + 1) / 2)) := by
    refine ContinuousOn.congr ?_
      (fun p _ ↦ polarizedGapSmooth_apply ((1 - p.1) * p.2 + p.1) p.2 T μ)
    rintro ⟨s, ε⟩ ⟨hs, hε⟩
    dsimp only at hs hε
    have hε0 : 0 < ε := by linarith [hε.1]
    have hεT : 0 < ε * T := mul_pos hε0 hT
    have hm_ge : ε ≤ (1 - s) * ε + s := by nlinarith [hs.1, hs.2, hε.2]
    have hy : 1 < (1 + ((1 - s) * ε + s) * T) / (ε * T) := by
      rw [one_lt_div hεT]; nlinarith
    have harg : ContinuousAt (fun p : ℝ × ℝ ↦
        (1 + ((1 - p.1) * p.2 + p.1) * T) / (p.2 * T)) (s, ε) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hεT.ne'
    have hphi : ContinuousAt (fun p : ℝ × ℝ ↦
        polarizedPhi ((1 + ((1 - p.1) * p.2 + p.1) * T) / (p.2 * T))) (s, ε) :=
      ContinuousAt.comp (g := polarizedPhi)
        (f := fun p : ℝ × ℝ ↦ (1 + ((1 - p.1) * p.2 + p.1) * T) / (p.2 * T))
        (hasDerivAt_polarizedPhi hy).continuousAt harg
    have hlin : ContinuousAt (fun p : ℝ × ℝ ↦ 1 - ((1 - p.1) * p.2 + p.1)) (s, ε) := by fun_prop
    have hpref : ContinuousAt (fun p : ℝ × ℝ ↦ (1 - μ) / (p.2 ^ 2 * T ^ 2)) (s, ε) :=
      ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)
    have hsm : ContinuousAt (fun p : ℝ × ℝ ↦
        1 - ((1 - p.1) * p.2 + p.1) - ((1 - μ) / (p.2 ^ 2 * T ^ 2)) *
          polarizedPhi ((1 + ((1 - p.1) * p.2 + p.1) * T) / (p.2 * T))) (s, ε) :=
      hlin.sub (hpref.mul hphi)
    exact hsm.continuousWithinAt
  have htube : ∀ s ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 s, ∃ V ∈ 𝓝 ε₀,
      ∀ p ∈ U ×ˢ V, p ∈ Icc 0 1 ×ˢ Icc (ε₀ / 2) ((ε₀ + 1) / 2) → g p < 0 := by
    intro s hs
    have hm_mem : (1 - s) * ε₀ + s ∈ Icc ε₀ 1 :=
      ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hg0 : g (s, ε₀) < 0 := by
      dsimp only [g]
      rw [← consistencyGap_eq_polarizedGapSmooth hε₀0 hT hm_mem.1]
      exact hneg _ hm_mem
    have hnhds : {p : ℝ × ℝ | g p < 0} ∈ 𝓝[Icc 0 1 ×ˢ Icc (ε₀ / 2) ((ε₀ + 1) / 2)] (s, ε₀) :=
      (hcont (s, ε₀) ⟨hs, ⟨by linarith, by linarith⟩⟩).eventually (Iio_mem_nhds hg0)
    obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    exact ⟨U, hU, V, hV, fun p hp hmem ↦ hsub ⟨hUV hp, hmem⟩⟩
  obtain ⟨V, hV, hV_prop⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).induction_on
    (p := fun A ↦ ∃ V ∈ 𝓝 ε₀,
      ∀ s ∈ A, ∀ ε ∈ V, (s, ε) ∈ Icc 0 1 ×ˢ Icc (ε₀ / 2) ((ε₀ + 1) / 2) → g (s, ε) < 0)
    ⟨univ, univ_mem, fun _ h _ _ _ ↦ False.elim h⟩
    (fun _ _ hsub ⟨V, hV, hP⟩ ↦ ⟨V, hV, fun s hs ε hε hmem ↦ hP s (hsub hs) ε hε hmem⟩)
    (fun _ _ ⟨V₁, hV₁, hP₁⟩ ⟨V₂, hV₂, hP₂⟩ ↦
      ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, fun s hs ε hε hmem ↦
        hs.elim (fun h1 ↦ hP₁ s h1 ε hε.1 hmem) (fun h2 ↦ hP₂ s h2 ε hε.2 hmem)⟩)
    (fun s hs ↦ by
      obtain ⟨U, hU, V, hV, hP⟩ := htube s hs
      exact ⟨U, nhdsWithin_le_nhds hU, V, hV,
        fun s' hs' ε hε hmem ↦ hP (s', ε) ⟨hs', hε⟩ hmem⟩)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
  refine ⟨min δ (min (ε₀ / 2) ((1 - ε₀) / 2)),
    lt_min hδ0 (lt_min (by linarith) (by linarith)), fun ε hdist hε0 hε1 m hm ↦ ?_⟩
  rw [consistencyGap_eq_polarizedGapSmooth hε0 hT hm.1]
  let s : ℝ := (m - ε) / (1 - ε)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hs_mem : s ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hm.1) h1ε.le,
      (div_le_one h1ε).mpr (by linarith [hm.2])⟩
  have hm_eq : (1 - s) * ε + s = m := by
    dsimp only [s]; field_simp [h1ε.ne']; ring
  have hdist' : ε ∈ Metric.ball ε₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hε_mem : ε ∈ Icc (ε₀ / 2) ((ε₀ + 1) / 2) := by
    have h1 := abs_lt.mp (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
    have h2 := abs_lt.mp (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
    exact ⟨by linarith, by linarith⟩
  have hg_lt := hV_prop s hs_mem ε (hδ hdist') ⟨hs_mem, hε_mem⟩
  dsimp only [g] at hg_lt
  rwa [hm_eq] at hg_lt

/-- Continuity of $\epsilon \mapsto T_c^{(1)}(\epsilon, m_0)$ on $(\epsilon_*^{(1)}(m_0), 1)$
for $m_0 \in [0, 1)$ (``). -/
theorem continuousOn_tc1 {m₀ : ℝ} (hm₀0 : 0 ≤ m₀) (hm₀1 : m₀ < 1) :
    ContinuousOn (fun ε ↦ tc1 ε m₀) (Ioo (epsStar1 m₀) 1) := by
  have hreg : ∀ ε ∈ Ioo (epsStar1 m₀) 1, IsCriticalHorizonRegime ε m₀ := by
    intro ε hε
    rcases eq_or_lt_of_le hm₀0 with rfl | hpos
    · simp only [epsStar1_zero] at hε; exact ⟨hm₀1, Or.inr ⟨le_rfl, hε.1, hε.2⟩⟩
    · exact ⟨hm₀1, Or.inl ⟨hpos, hε.1, hε.2⟩⟩
  rw [Metric.continuousOn_iff]
  intro ε₀ hε₀ δ hδ
  have h0 := hreg ε₀ hε₀
  obtain ⟨hε₀0, hε₀1, hm₀ε₀, _⟩ := regime_bounds h0
  have hTc₀ := tc1_pos h0
  have htan₀ := (isTangentToZeroOn_consistencyGap_iff hε₀0 hε₀1 hTc₀ hm₀1).mp (tc1_spec h0)
  obtain ⟨mc, hmc, hzc⟩ := htan₀.2
  let Tm : ℝ := max (tc1 ε₀ m₀ / 2) (tc1 ε₀ m₀ - δ / 2)
  let Tp : ℝ := tc1 ε₀ m₀ + δ / 2
  have hTm : 0 < Tm := lt_max_of_lt_left (by linarith)
  have hTm_lt : Tm < tc1 ε₀ m₀ := max_lt (by linarith) (by linarith)
  have hTp : 0 < Tp := by dsimp [Tp]; linarith
  have hTp_gt : tc1 ε₀ m₀ < Tp := by dsimp [Tp]; linarith
  have hpos₀ : 0 < consistencyGap mc ε₀ Tp m₀ := by
    have := strictMonoOn_consistencyGap_time (m₀ := m₀) hε₀0 hmc.1 hm₀1 hTc₀.le hTp.le hTp_gt
    linarith
  have hcont_pos : ContinuousAt (fun ε ↦ consistencyGap mc ε Tp m₀) ε₀ := by
    have heq : (fun ε ↦ consistencyGap mc ε Tp m₀) =ᶠ[𝓝 ε₀]
        fun ε ↦ 1 - mc - ((1 - m₀) / (ε ^ 2 * Tp ^ 2)) *
          polarizedPhi ((1 + mc * Tp) / (ε * Tp)) := by
      filter_upwards [eventually_gt_nhds hε₀0, eventually_lt_nhds hmc.1] with ε hε_pos hε_lt
      rw [consistencyGap_eq_polarizedGapSmooth hε_pos hTp (le_of_lt hε_lt),
        polarizedGapSmooth_apply]
    have hsm : ContinuousAt (fun ε : ℝ ↦ 1 - mc - ((1 - m₀) / (ε ^ 2 * Tp ^ 2)) *
        polarizedPhi ((1 + mc * Tp) / (ε * Tp))) ε₀ := by
      have hεT : 0 < ε₀ * Tp := mul_pos hε₀0 hTp
      have hy : 1 < (1 + mc * Tp) / (ε₀ * Tp) := by rw [one_lt_div hεT]; nlinarith [hmc.1]
      have harg : ContinuousAt (fun ε : ℝ ↦ (1 + mc * Tp) / (ε * Tp)) ε₀ :=
        ContinuousAt.div continuousAt_const (by fun_prop) hεT.ne'
      have hphi : ContinuousAt (fun ε : ℝ ↦ polarizedPhi ((1 + mc * Tp) / (ε * Tp))) ε₀ :=
        ContinuousAt.comp (g := polarizedPhi) (f := fun ε : ℝ ↦ (1 + mc * Tp) / (ε * Tp))
          (hasDerivAt_polarizedPhi hy).continuousAt harg
      have hpref : ContinuousAt (fun ε : ℝ ↦ (1 - m₀) / (ε ^ 2 * Tp ^ 2)) ε₀ :=
        ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)
      exact (continuousAt_const (y := 1 - mc)).sub (hpref.mul hphi)
    exact hsm.congr_of_eventuallyEq heq
  obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hcont_pos.eventually (Ioi_mem_nhds hpos₀))
  have hneg₀ : ∀ m ∈ Icc ε₀ 1, consistencyGap m ε₀ Tm m₀ < 0 := by
    intro m hm
    have hm_le : consistencyGap m ε₀ (tc1 ε₀ m₀) m₀ ≤ 0 := by
      rcases eq_or_lt_of_le hm.1 with rfl | hgt
      · by_cases hhalf : (1 + m₀) / 2 ≤ ε₀
        · have hlim := tendsto_consistencyGap_self_atTop (m₀ := m₀) hε₀0
          have hmono := strictMonoOn_consistencyGap_self_time (m₀ := m₀) hε₀0 hm₀1
          by_contra hgt'; push Not at hgt'
          have hbound : (1 + m₀ - 2 * ε₀) / 2 < consistencyGap ε₀ ε₀ (tc1 ε₀ m₀) m₀ := by
            linarith
          obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hbound))
          have hstep := hmono hTc₀.le
            (by linarith [le_max_left (tc1 ε₀ m₀ + 1) T₃] : 0 ≤ max (tc1 ε₀ m₀ + 1) T₃)
            (by linarith [le_max_left (tc1 ε₀ m₀ + 1) T₃] : tc1 ε₀ m₀ < max (tc1 ε₀ m₀ + 1) T₃)
          dsimp only at hstep
          have := hT₃ (max (tc1 ε₀ m₀ + 1) T₃) (le_max_right _ _); linarith
        · push Not at hhalf
          exact le_of_lt (((consistencyGap_self_sign_iff hε₀0 hm₀ε₀ hhalf hTc₀).2.1).mpr
            (tc1_lt_tStar h0 hhalf))
      · exact htan₀.1 m ⟨hgt, hm.2⟩
    rcases eq_or_lt_of_le hm.1 with rfl | hgt
    · have hstep := strictMonoOn_consistencyGap_self_time (m₀ := m₀) hε₀0 hm₀1
        hTm.le hTc₀.le hTm_lt
      dsimp only at hstep; linarith
    · have hstep := strictMonoOn_consistencyGap_time (m₀ := m₀) hε₀0 hgt hm₀1
        hTm.le hTc₀.le hTm_lt
      dsimp only at hstep; linarith
  obtain ⟨δ₂, hδ₂0, hδ₂⟩ := neg_on_Icc_of_param_near hε₀0 hε₀1 hTm hneg₀
  refine ⟨min (min δ₁ δ₂) (mc - ε₀),
    lt_min (lt_min hδ₁0 hδ₂0) (sub_pos.mpr hmc.1), ?_⟩
  intro ε hε hdist
  obtain ⟨hε_pos, _, _, _⟩ := regime_bounds (hreg ε hε)
  rw [Real.dist_eq] at hdist
  have hd1 : ε ∈ Metric.ball ε₀ δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd2 : |ε - ε₀| < δ₂ :=
    lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
  have hεmc : ε < mc := by
    have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2; linarith
  obtain ⟨hlo, hhi⟩ := tc1_bounds_of_signs (hreg ε hε) hTm hTp
    (hδ₂ ε hd2 hε_pos hε.2) ⟨mc, ⟨hεmc, hmc.2⟩, hδ₁ hd1⟩
  rw [Real.dist_eq, abs_lt]
  refine ⟨by dsimp [Tm] at hlo; linarith [le_max_right (tc1 ε₀ m₀ / 2) (tc1 ε₀ m₀ - δ / 2)],
    by dsimp [Tp] at hhi; linarith⟩

/-- Right-hand limit $\lim_{\epsilon \downarrow \epsilon_*^{(1)}(m_0)} T_c^{(1)}(\epsilon, m_0) =
T^*(\epsilon_*^{(1)}(m_0), m_0)$ for $m_0 \in (0, 1)$ (``). -/
theorem tendsto_tc1_nhdsGT_epsStar1 {m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1) :
    Tendsto (fun ε ↦ tc1 ε m₀) (𝓝[>] (epsStar1 m₀)) (𝓝 (tStar (epsStar1 m₀) m₀)) := by
  let ε₀ : ℝ := epsStar1 m₀
  have hspec := epsStar1_spec hm₀0 hm₀1
  have hε₀0 : 0 < ε₀ := by dsimp [ε₀]; linarith [hspec.1.1]
  have hε₀hi : ε₀ < (1 + m₀) / 2 := hspec.1.2
  have hε₀1 : ε₀ < 1 := by linarith
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε₀0 hspec.1.1 hε₀hi
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  let Tm : ℝ := max (tStar ε₀ m₀ / 2) (tStar ε₀ m₀ - δ / 2)
  let Tp : ℝ := tStar ε₀ m₀ + δ / 2
  have hTm : 0 < Tm := lt_max_of_lt_left (by linarith)
  have hTm_lt : Tm < tStar ε₀ m₀ := max_lt (by linarith) (by linarith)
  have hTp : 0 < Tp := by dsimp [Tp]; linarith
  have hTp_gt : tStar ε₀ m₀ < Tp := by dsimp [Tp]; linarith
  have hneg₀ : ∀ m ∈ Icc ε₀ 1, consistencyGap m ε₀ Tm m₀ < 0 := by
    intro m hm
    have hself_neg : consistencyGap ε₀ ε₀ Tm m₀ < 0 :=
      ((consistencyGap_self_sign_iff hε₀0 hspec.1.1 hε₀hi hTm).2.1).mpr hTm_lt
    rcases eq_or_lt_of_le hm.1 with rfl | hgt
    · exact hself_neg
    · have hslope_neg : polarizedBoundarySlope ε₀ Tm m₀ < 0 := by
        rw [← hspec.2.1]
        exact strictMonoOn_polarizedBoundarySlope_time hε₀0 hm₀1 hTm.le hTs_pos.le hTm_lt
      have hsl := tendsto_consistencyGap_slope_nhdsGT (m₀ := m₀) hε₀0 hTm
      have hev : ∀ᶠ x in 𝓝[>] ε₀,
          (consistencyGap x ε₀ Tm m₀ - consistencyGap ε₀ ε₀ Tm m₀) / (x - ε₀) < 0 :=
        hsl.eventually (Iio_mem_nhds hslope_neg)
      obtain ⟨m₁, hm₁_sl, hm₁_gt, hm₁_lt⟩ := (hev.and (Ioo_mem_nhdsGT hgt)).exists
      have hw1 : 0 < (m - m₁) / (m - ε₀) := div_pos (sub_pos.mpr hm₁_lt) (sub_pos.mpr hgt)
      have hw2 : 0 < (m₁ - ε₀) / (m - ε₀) := div_pos (sub_pos.mpr hm₁_gt) (sub_pos.mpr hgt)
      have hconc := (strictConcaveOn_consistencyGap_Ici hε₀0 hTm hm₀1).2
        le_rfl (le_of_lt hgt) hgt.ne hw1 hw2
        (by field_simp [(sub_pos.mpr hgt).ne']; ring)
      have hcomb : ((m - m₁) / (m - ε₀)) • ε₀ + ((m₁ - ε₀) / (m - ε₀)) • m = m₁ := by
        simp only [smul_eq_mul]; field_simp [(sub_pos.mpr hgt).ne']; ring
      rw [hcomb] at hconc
      simp only [smul_eq_mul] at hconc
      by_contra hm_nonneg; push Not at hm_nonneg
      have hm₁_lt_self : consistencyGap m₁ ε₀ Tm m₀ < consistencyGap ε₀ ε₀ Tm m₀ := by
        rw [div_neg_iff] at hm₁_sl
        rcases hm₁_sl with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith [sub_pos.mpr hm₁_gt]
        · linarith
      have hw_sum : (m - m₁) / (m - ε₀) + (m₁ - ε₀) / (m - ε₀) = 1 := by
        field_simp [(sub_pos.mpr hgt).ne']; ring
      have hlin_id : consistencyGap ε₀ ε₀ Tm m₀ =
          (m - m₁) / (m - ε₀) * consistencyGap ε₀ ε₀ Tm m₀ +
            (m₁ - ε₀) / (m - ε₀) * consistencyGap ε₀ ε₀ Tm m₀ := by
        calc consistencyGap ε₀ ε₀ Tm m₀
            = 1 * consistencyGap ε₀ ε₀ Tm m₀ := (one_mul _).symm
          _ = ((m - m₁) / (m - ε₀) + (m₁ - ε₀) / (m - ε₀)) * consistencyGap ε₀ ε₀ Tm m₀ := by
              rw [hw_sum]
          _ = _ := by ring
      have hw2_lt : (m₁ - ε₀) / (m - ε₀) * consistencyGap m ε₀ Tm m₀ <
          (m₁ - ε₀) / (m - ε₀) * consistencyGap ε₀ ε₀ Tm m₀ := by linarith
      have hw2_neg : (m₁ - ε₀) / (m - ε₀) * consistencyGap ε₀ ε₀ Tm m₀ < 0 :=
        mul_neg_of_pos_of_neg hw2 hself_neg
      have hw2_nonneg : 0 ≤ (m₁ - ε₀) / (m - ε₀) * consistencyGap m ε₀ Tm m₀ :=
        mul_nonneg hw2.le hm_nonneg
      linarith
  obtain ⟨δ₂, hδ₂0, hδ₂⟩ := neg_on_Icc_of_param_near hε₀0 hε₀1 hTm hneg₀
  have hpos_self₀ : 0 < consistencyGap ε₀ ε₀ Tp m₀ :=
    ((consistencyGap_self_sign_iff hε₀0 hspec.1.1 hε₀hi hTp).2.2).mpr hTp_gt
  have hcont_self : ContinuousAt (fun ε ↦ consistencyGap ε ε Tp m₀) ε₀ := by
    have heq : (fun ε ↦ consistencyGap ε ε Tp m₀) =ᶠ[𝓝 ε₀]
        fun ε ↦ (1 + m₀) / 2 - (1 - m₀) / (2 * (2 * ε * Tp + 1) ^ 2) - ε := by
      filter_upwards [eventually_gt_nhds hε₀0] with ε hε; exact consistencyGap_self hε hTp.le
    have hden_cont : ContinuousAt (fun ε : ℝ ↦ 2 * (2 * ε * Tp + 1) ^ 2) ε₀ := by fun_prop
    have hne : 2 * (2 * ε₀ * Tp + 1) ^ 2 ≠ 0 := by positivity
    have hdiv_cont : ContinuousAt (fun ε : ℝ ↦ (1 - m₀) / (2 * (2 * ε * Tp + 1) ^ 2)) ε₀ :=
      ContinuousAt.div (continuousAt_const (y := 1 - m₀)) hden_cont hne
    have hsm : ContinuousAt (fun ε : ℝ ↦
        (1 + m₀) / 2 - (1 - m₀) / (2 * (2 * ε * Tp + 1) ^ 2) - ε) ε₀ :=
      ((continuousAt_const (y := (1 + m₀) / 2)).sub hdiv_cont).sub continuousAt_id
    exact hsm.congr_of_eventuallyEq heq
  obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hcont_self.eventually (Ioi_mem_nhds hpos_self₀))
  refine ⟨min (min δ₁ δ₂) ((1 + m₀) / 2 - ε₀),
    lt_min (lt_min hδ₁0 hδ₂0) (sub_pos.mpr hε₀hi), ?_⟩
  intro ε hε hdist
  have hε_gt : ε₀ < ε := mem_Ioi.mp hε
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hε_gt)] at hdist
  have hε_hi : ε < (1 + m₀) / 2 := by
    linarith [lt_of_lt_of_le hdist (min_le_right _ _)]
  have hε1 : ε < 1 := by linarith
  have hreg : IsCriticalHorizonRegime ε m₀ := ⟨hm₀1, Or.inl ⟨hm₀0, hε_gt, hε1⟩⟩
  have hε_pos : 0 < ε := lt_trans hε₀0 hε_gt
  have hm₀ε : m₀ < ε := lt_trans hspec.1.1 hε_gt
  have hd1 : ε ∈ Metric.ball ε₀ δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hε_gt)]
    exact lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd2 : |ε - ε₀| < δ₂ := by
    rw [abs_of_pos (sub_pos.mpr hε_gt)]
    exact lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
  have htStar_lt : tStar ε m₀ < Tp :=
    ((consistencyGap_self_sign_iff hε_pos hm₀ε hε_hi hTp).2.2).mp (hδ₁ hd1)
  obtain ⟨mp, hmp, hpp⟩ := exists_pos_of_self_nonneg_slope_pos hε_pos hε1 hTp
    (le_of_lt (hδ₁ hd1)) (lt_trans (hspec.2.2.2 ε ⟨hε_gt, hε_hi⟩)
      (strictMonoOn_polarizedBoundarySlope_time hε_pos hm₀1
        (tStar_pos_and_rad hε_pos hm₀ε hε_hi).1.le hTp.le htStar_lt))
  obtain ⟨hlo, hhi⟩ := tc1_bounds_of_signs hreg hTm hTp (hδ₂ ε hd2 hε_pos hε1) ⟨mp, hmp, hpp⟩
  rw [Real.dist_eq, abs_lt]
  refine ⟨by dsimp [Tm] at hlo; linarith [le_max_right (tStar ε₀ m₀ / 2) (tStar ε₀ m₀ - δ / 2)],
    by dsimp [Tp] at hhi; linarith⟩

/-! ### Root-counting helpers and Propositions 3.1–3.2 -/

private theorem existsUnique_polarizedCoherent_of_pos_left {ε T m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hT : 0 < T) (hm₀ : m₀ < 1) (hleft : 0 < consistencyGap ε ε T m₀) :
    ∃! m, IsPolarizedCoherentEq ε T m₀ m := by
  have hcont := continuousOn_consistencyGap_Icc (m₀ := m₀) hε0 hT
  have hright := consistencyGap_one_neg hε0 hε1 hT hm₀
  obtain ⟨mStar, hmStar, hzero⟩ :=
    intermediate_value_Icc' hε1.le hcont ⟨le_of_lt hright, le_of_lt hleft⟩
  have hmStar_gt : ε < mStar := lt_of_le_of_ne hmStar.1 (by rintro rfl; linarith)
  refine ⟨mStar, isPolarizedCoherentEq_iff.mpr ⟨⟨hmStar_gt, hmStar.2⟩, hzero⟩, ?_⟩
  intro m hm
  rw [isPolarizedCoherentEq_iff] at hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := strictConcave_neg_right_of_nonneg_nonpos
      (strictConcaveOn_consistencyGap_Ici hε0 hT hm₀)
      le_rfl (le_of_lt hmStar_gt) hm.1.1 hlt (le_of_lt hleft) (le_of_eq hm.2)
    linarith
  · have := strictConcave_neg_right_of_nonneg_nonpos
      (strictConcaveOn_consistencyGap_Ici hε0 hT hm₀)
      le_rfl (le_of_lt hm.1.1) hmStar_gt hgt (le_of_lt hleft) (le_of_eq hzero)
    linarith

private theorem no_polarizedCoherent_of_nonpos_left_slope_nonpos {ε T m₀ : ℝ} (hε0 : 0 < ε)
    (hT : 0 < T) (hm₀ : m₀ < 1) (hleft : consistencyGap ε ε T m₀ ≤ 0)
    (hslope : polarizedBoundarySlope ε T m₀ ≤ 0) :
    ¬ ∃ m, IsPolarizedCoherentEq ε T m₀ m := by
  rintro ⟨m, hm⟩
  rw [isPolarizedCoherentEq_iff] at hm
  let m₁ : ℝ := (ε + m) / 2
  have hm₁_gt : ε < m₁ := by dsimp [m₁]; linarith [hm.1.1]
  have hm₁ε : 0 < m₁ - ε := sub_pos.mpr hm₁_gt
  have hlt := (strictConcaveOn_consistencyGap_Ici hε0 hT hm₀).2
    le_rfl (le_of_lt hm.1.1) hm.1.1.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have heq_m₁ : (1 / 2 : ℝ) * ε + (1 / 2 : ℝ) * m = m₁ := by dsimp [m₁]; ring
  rw [heq_m₁] at hlt
  have hm₁_sec : (consistencyGap m₁ ε T m₀ - consistencyGap ε ε T m₀) / (m₁ - ε) ≤
      polarizedBoundarySlope ε T m₀ := by
    refine ge_of_tendsto (tendsto_consistencyGap_slope_nhdsGT (m₀ := m₀) hε0 hT) ?_
    filter_upwards [Ioo_mem_nhdsGT hm₁_gt] with x hx
    have hxm₁ : 0 < m₁ - x := sub_pos.mpr hx.2
    have hxε : 0 < x - ε := sub_pos.mpr hx.1
    have hcx := (strictConcaveOn_consistencyGap_Ici hε0 hT hm₀).2
      le_rfl (le_of_lt hm₁_gt) hm₁_gt.ne
      (div_pos hxm₁ hm₁ε) (div_pos hxε hm₁ε) (by field_simp [hm₁ε.ne']; ring)
    have hcomb : ((m₁ - x) / (m₁ - ε)) • ε + ((x - ε) / (m₁ - ε)) • m₁ = x := by
      simp only [smul_eq_mul]; field_simp [hm₁ε.ne']; ring
    rw [hcomb] at hcx; simp only [smul_eq_mul] at hcx
    have hcx' := mul_lt_mul_of_pos_left hcx hm₁ε
    have hlhs : (m₁ - ε) * ((m₁ - x) / (m₁ - ε) * consistencyGap ε ε T m₀ +
        (x - ε) / (m₁ - ε) * consistencyGap m₁ ε T m₀) =
        (m₁ - x) * consistencyGap ε ε T m₀ + (x - ε) * consistencyGap m₁ ε T m₀ := by
      field_simp [hm₁ε.ne']
    rw [hlhs] at hcx'
    rw [div_le_div_iff₀ hm₁ε hxε]
    linarith
  rw [div_le_iff₀ hm₁ε] at hm₁_sec
  have : polarizedBoundarySlope ε T m₀ * (m₁ - ε) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hslope hm₁ε.le
  linarith [hm.2]

private theorem existsTwo_polarizedCoherent_of_neg_left {ε T m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hT : 0 < T) (hm₀ : m₀ < 1) (hleft : consistencyGap ε ε T m₀ < 0)
    (hex : ∃ mp ∈ Ioo ε 1, 0 < consistencyGap mp ε T m₀) :
    ∃ m₁ m₂, m₁ < m₂ ∧ ∀ m, IsPolarizedCoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂ := by
  obtain ⟨mp, hmp, hpos⟩ := hex
  have hcont := continuousOn_consistencyGap_Icc (m₀ := m₀) hε0 hT
  obtain ⟨m₁, hm₁, hz₁⟩ := intermediate_value_Icc (le_of_lt hmp.1)
    (hcont.mono (Icc_subset_Icc_right (le_of_lt hmp.2))) ⟨le_of_lt hleft, le_of_lt hpos⟩
  obtain ⟨m₂, hm₂, hz₂⟩ := intermediate_value_Icc' (le_of_lt hmp.2)
    (hcont.mono (Icc_subset_Icc_left (le_of_lt hmp.1)))
    ⟨le_of_lt (consistencyGap_one_neg hε0 hε1 hT hm₀), le_of_lt hpos⟩
  have hm₁_gt : ε < m₁ := lt_of_le_of_ne hm₁.1 (by rintro rfl; linarith)
  have hm₁_lt : m₁ < mp := lt_of_le_of_ne hm₁.2 (by rintro rfl; linarith)
  have hm₂_gt : mp < m₂ := lt_of_le_of_ne hm₂.1 (by rintro rfl; linarith)
  have heq₁ : IsPolarizedCoherentEq ε T m₀ m₁ :=
    isPolarizedCoherentEq_iff.mpr ⟨⟨hm₁_gt, le_of_lt (lt_trans hm₁_lt hmp.2)⟩, hz₁⟩
  have heq₂ : IsPolarizedCoherentEq ε T m₀ m₂ :=
    isPolarizedCoherentEq_iff.mpr ⟨⟨lt_trans hmp.1 hm₂_gt, hm₂.2⟩, hz₂⟩
  refine ⟨m₁, m₂, lt_trans hm₁_lt hm₂_gt, fun m ↦ ⟨fun hm ↦ ?_, ?_⟩⟩
  · by_contra hneither; push Not at hneither
    rcases lt_trichotomy m m₁ with hlt1 | rfl | hgt1
    · exact polarizedCoherentEq_at_most_two hε0 hT hm₀ hm heq₁ heq₂ hlt1 (lt_trans hm₁_lt hm₂_gt)
    · exact hneither.1 rfl
    · rcases lt_trichotomy m m₂ with hlt2 | rfl | hgt2
      · exact polarizedCoherentEq_at_most_two hε0 hT hm₀ heq₁ hm heq₂ hgt1 hlt2
      · exact hneither.2 rfl
      · exact polarizedCoherentEq_at_most_two hε0 hT hm₀ heq₁ heq₂ hm (lt_trans hm₁_lt hm₂_gt) hgt2
  · rintro (rfl | rfl); exacts [heq₁, heq₂]

private theorem existsUnique_polarizedCoherent_of_zero_left {ε T m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hT : 0 < T) (hm₀ : m₀ < 1) (hleft : consistencyGap ε ε T m₀ = 0)
    (hex : ∃ mp ∈ Ioo ε 1, 0 < consistencyGap mp ε T m₀) :
    ∃! m, IsPolarizedCoherentEq ε T m₀ m := by
  obtain ⟨mp, hmp, hpos⟩ := hex
  have hcont := (continuousOn_consistencyGap_Icc (m₀ := m₀) hε0 hT).mono
    (Icc_subset_Icc_left (le_of_lt hmp.1))
  obtain ⟨m₂, hm₂, hz₂⟩ := intermediate_value_Icc' (le_of_lt hmp.2) hcont
    ⟨le_of_lt (consistencyGap_one_neg hε0 hε1 hT hm₀), le_of_lt hpos⟩
  have hm₂_gt : mp < m₂ := lt_of_le_of_ne hm₂.1 (by rintro rfl; linarith)
  have heq₂ : IsPolarizedCoherentEq ε T m₀ m₂ :=
    isPolarizedCoherentEq_iff.mpr ⟨⟨lt_trans hmp.1 hm₂_gt, hm₂.2⟩, hz₂⟩
  refine ⟨m₂, heq₂, fun m hm ↦ ?_⟩
  dsimp only at hm
  rw [isPolarizedCoherentEq_iff] at hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictConcave_no_three_zeros (strictConcaveOn_consistencyGap_Ici hε0 hT hm₀)
      le_rfl (le_trans (le_of_lt hmp.1) hm₂.1) hm.1.1 hlt hleft hm.2 hz₂
  · exact strictConcave_no_three_zeros (strictConcaveOn_consistencyGap_Ici hε0 hT hm₀)
      le_rfl (le_of_lt hm.1.1) (lt_trans hmp.1 hm₂_gt) hgt hleft hz₂ hm.2

/-- Unique polarized coherent equilibrium branch $M(T, \epsilon, m_0) \in (\epsilon, 1]$ when
$\epsilon \le m_0$ (Proposition 3.1(i)). -/
noncomputable def polarizedCoherentSol (T ε m₀ : ℝ) : ℝ :=
  @dite _ (∃ m, IsPolarizedCoherentEq ε T m₀ m) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 1)

/-- Proposition 3.1(i) (``): for $\epsilon \le m_0 \le 1$ and $\epsilon \in
(0, 1)$, there is a unique polarized coherent equilibrium $M(T, \epsilon, m_0) \in (\epsilon, 1]$
for every $T > 0$, and $\lim_{T \to +\infty} M(T, \epsilon, m_0) = 1$. -/
theorem prop_polarizedCoherent_case_i {ε m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm₀1 : m₀ ≤ 1) (hεm₀ : ε ≤ m₀) :
    (∀ T > 0, ∃! m, IsPolarizedCoherentEq ε T m₀ m) ∧
      Tendsto (fun T ↦ polarizedCoherentSol T ε m₀) atTop (𝓝 1) := by
  have hunique : ∀ T > 0, ∃! m, IsPolarizedCoherentEq ε T m₀ m := by
    intro T hT
    rcases eq_or_lt_of_le hm₀1 with rfl | hm₀_lt
    · refine ⟨1, ?_, ?_⟩
      · dsimp only
        rw [isPolarizedCoherentEq_iff]
        refine ⟨⟨hε1, le_rfl⟩, le_antisymm (consistencyGap_one_nonpos hε0 hε1 hT le_rfl) ?_⟩
        have hp : 0 < 1 + ε := by linarith
        have hq : 0 < 1 - ε := by linarith
        simp only [consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
          Real.sign_of_pos hq, abs_of_pos hq]
        have ha : 0 < (1 + ε) * T + 1 := by nlinarith
        have hb : 0 < (1 - ε) * T + 1 := by nlinarith
        have hid : (1 / 2 : ℝ) * (1 * (1 - 1 / ((1 + ε) * T + 1) ^ 2) +
            1 / ((1 + ε) * T + 1) ^ 2 + (1 * (1 - 1 / ((1 - ε) * T + 1) ^ 2) +
            1 / ((1 - ε) * T + 1) ^ 2)) - 1 = 0 := by
          field_simp [ha.ne', hb.ne']; ring
        linarith
      · intro m hm
        rw [isPolarizedCoherentEq_iff] at hm
        by_contra hne
        have hlt : m < 1 := lt_of_le_of_ne hm.1.2 hne
        have hp : 0 < m + ε := by linarith [hm.1.1]
        have hq : 0 < m - ε := sub_pos.mpr hm.1.1
        have ha : 0 < (m + ε) * T + 1 := by nlinarith
        have hb : 0 < (m - ε) * T + 1 := by nlinarith
        have hval : consistencyGap m ε T 1 = 1 - m := by
          simp only [consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
            Real.sign_of_pos hq, abs_of_pos hq]
          field_simp [ha.ne', hb.ne']; ring
        linarith [hm.2]
    · have hleft0 : 0 ≤ consistencyGap ε ε 0 m₀ := by
        rw [consistencyGap_self hε0 le_rfl]; norm_num; linarith
      have hleft : 0 < consistencyGap ε ε T m₀ :=
        lt_of_le_of_lt hleft0 (strictMonoOn_consistencyGap_self_time hε0 hm₀_lt le_rfl hT.le hT)
      exact existsUnique_polarizedCoherent_of_pos_left hε0 hε1 hT hm₀_lt hleft
  have hsol_spec : ∀ T > 0, IsPolarizedCoherentEq ε T m₀ (polarizedCoherentSol T ε m₀) := by
    intro T hT
    obtain ⟨m, hm, _⟩ := hunique T hT
    have hex : ∃ m', IsPolarizedCoherentEq ε T m₀ m' := ⟨m, hm⟩
    simp only [polarizedCoherentSol, dite_eq_left_of_eq_true (eq_true hex)]
    exact Classical.choose_spec hex
  refine ⟨hunique, ?_⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let m' : ℝ := max ((ε + 1) / 2) (1 - δ / 2)
  have hm'_gt : ε < m' := lt_max_of_lt_left (by linarith)
  have hm'_lt : m' < 1 := max_lt (by linarith) (by linarith)
  have hlim := tendsto_consistencyGap_atTop (m₀ := m₀) hε0 hm'_gt
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hm'_lt)))
  refine ⟨max T₀ 1, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hT)
  have hpos_m' : 0 < consistencyGap m' ε T m₀ := hT₀ T (le_trans (le_max_left _ _) hT)
  have hsol := isPolarizedCoherentEq_iff.mp (hsol_spec T hTpos)
  have hm'_lt_sol : m' < polarizedCoherentSol T ε m₀ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hpos_m'; linarith [hsol.2]
    · rcases eq_or_lt_of_le hm₀1 with rfl | hm₀_lt
      · have h1 : IsPolarizedCoherentEq ε T 1 1 := by
          rw [isPolarizedCoherentEq_iff]
          refine ⟨⟨hε1, le_rfl⟩, le_antisymm (consistencyGap_one_nonpos hε0 hε1 hTpos le_rfl) ?_⟩
          have hp : 0 < 1 + ε := by linarith
          have hq : 0 < 1 - ε := by linarith
          simp only [consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp,
            abs_of_pos hp, Real.sign_of_pos hq, abs_of_pos hq]
          have ha : 0 < (1 + ε) * T + 1 := by nlinarith
          have hb : 0 < (1 - ε) * T + 1 := by nlinarith
          have hid : (1 / 2 : ℝ) * (1 * (1 - 1 / ((1 + ε) * T + 1) ^ 2) +
              1 / ((1 + ε) * T + 1) ^ 2 + (1 * (1 - 1 / ((1 - ε) * T + 1) ^ 2) +
              1 / ((1 - ε) * T + 1) ^ 2)) - 1 = 0 := by
            field_simp [ha.ne', hb.ne']; ring
          linarith
        have hsol_eq_one : polarizedCoherentSol T ε 1 = 1 :=
          (hunique T hTpos).unique (hsol_spec T hTpos) h1
        linarith
      · have hleft0 : 0 ≤ consistencyGap ε ε 0 m₀ := by
          rw [consistencyGap_self hε0 le_rfl]; norm_num; linarith
        have hleft : 0 < consistencyGap ε ε T m₀ :=
          lt_of_le_of_lt hleft0
            (strictMonoOn_consistencyGap_self_time hε0 hm₀_lt le_rfl hTpos.le hTpos)
        have := strictConcave_neg_right_of_nonneg_nonpos
          (strictConcaveOn_consistencyGap_Ici hε0 hTpos hm₀_lt)
          le_rfl (le_of_lt hm'_gt) hsol.1.1 hlt (le_of_lt hleft) (le_of_eq hsol.2)
        linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  have : 1 - δ / 2 ≤ m' := le_max_right _ _
  refine ⟨by linarith [hsol.1.2], by linarith⟩

private theorem polarizedCoherent_regime_ge_half {ε μ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ1 : μ < 1) (hhalf : (1 + μ) / 2 ≤ ε) :
    0 < tc1 ε μ ∧
      (∀ T, 0 < T → T < tc1 ε μ → ¬ ∃ m, IsPolarizedCoherentEq ε T μ m) ∧
      (∃! m, IsPolarizedCoherentEq ε (tc1 ε μ) μ m) ∧
      (∀ T, tc1 ε μ < T →
        ∃ m₁ m₂, m₁ < m₂ ∧ ∀ m, IsPolarizedCoherentEq ε T μ m ↔ m = m₁ ∨ m = m₂) := by
  have hμ0_cases : (0 < μ ∧ epsStar1 μ < ε ∧ ε < 1) ∨ (μ ≤ 0 ∧ 0 < ε ∧ ε < 1) := by
    rcases lt_or_ge 0 μ with hpos | hnonpos
    · exact Or.inl ⟨hpos, lt_of_lt_of_le (epsStar1_spec hpos hμ1).1.2 hhalf, hε1⟩
    · exact Or.inr ⟨hnonpos, hε0, hε1⟩
  have hreg : IsCriticalHorizonRegime ε μ := ⟨hμ1, hμ0_cases⟩
  have hTc := tc1_pos hreg
  have htan := (isTangentToZeroOn_consistencyGap_iff hε0 hε1 hTc hμ1).mp (tc1_spec hreg)
  obtain ⟨mc, hmc, hzc⟩ := htan.2
  have hself_neg : ∀ T > 0, consistencyGap ε ε T μ < 0 := by
    intro T hT
    have hlim := tendsto_consistencyGap_self_atTop (m₀ := μ) hε0
    have hmono := strictMonoOn_consistencyGap_self_time (m₀ := μ) hε0 hμ1
    by_contra hge; push Not at hge
    have hT1 := hmono hT.le (by linarith : 0 ≤ T + 1) (by linarith : T < T + 1)
    dsimp only at hT1
    have hbound : (1 + μ - 2 * ε) / 2 < consistencyGap ε ε (T + 1) μ := by linarith
    obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hbound))
    have hstep := hmono (by linarith : 0 ≤ T + 1)
      (by linarith [le_max_left (T + 2) T₃] : 0 ≤ max (T + 2) T₃)
      (by linarith [le_max_left (T + 2) T₃] : T + 1 < max (T + 2) T₃)
    dsimp only at hstep
    have := hT₃ (max (T + 2) T₃) (le_max_right _ _)
    linarith
  refine ⟨hTc, ?_, ?_, ?_⟩
  · intro T hT hT_lt
    rintro ⟨m, hm⟩
    rw [isPolarizedCoherentEq_iff] at hm
    have := strictMonoOn_consistencyGap_time (m₀ := μ) hε0 hm.1.1 hμ1 hT.le hTc.le hT_lt
    linarith [hm.2, htan.1 m hm.1]
  · refine ⟨mc, isPolarizedCoherentEq_iff.mpr ⟨⟨hmc.1, le_of_lt hmc.2⟩, hzc⟩, ?_⟩
    intro m hm
    rw [isPolarizedCoherentEq_iff] at hm
    by_contra hne
    have hmid_eq : consistencyGap ((1 / 2 : ℝ) * m + (1 / 2 : ℝ) * mc) ε (tc1 ε μ) μ ≤ 0 :=
      htan.1 _ ⟨by linarith [hm.1.1, hmc.1], by linarith [hm.1.2, hmc.2]⟩
    have hlt := (strictConcaveOn_consistencyGap_Ioc hε0 hTc hμ1).2
      hm.1 ⟨hmc.1, le_of_lt hmc.2⟩ hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    linarith [hm.2]
  · intro T hT_gt
    have hTpos : 0 < T := lt_trans hTc hT_gt
    have hpos_mc : 0 < consistencyGap mc ε T μ := by
      have := strictMonoOn_consistencyGap_time (m₀ := μ) hε0 hmc.1 hμ1 hTc.le hTpos.le hT_gt
      linarith
    exact existsTwo_polarizedCoherent_of_neg_left hε0 hε1 hTpos hμ1 (hself_neg T hTpos)
      ⟨mc, hmc, hpos_mc⟩

private theorem polarizedCoherent_regime_gt_epsStar1 {ε μ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hμ1 : μ < 1) (hreg_cond : (0 < μ ∧ epsStar1 μ < ε) ∨ (μ ≤ 0 ∧ 0 < ε))
    (hhalf : ε < (1 + μ) / 2) :
    0 < tc1 ε μ ∧ tc1 ε μ < tStar ε μ ∧
      (∀ T, 0 < T → T < tc1 ε μ → ¬ ∃ m, IsPolarizedCoherentEq ε T μ m) ∧
      (∃! m, IsPolarizedCoherentEq ε (tc1 ε μ) μ m) ∧
      (∀ T, tc1 ε μ < T → T < tStar ε μ →
        ∃ m₁ m₂, m₁ < m₂ ∧ ∀ m, IsPolarizedCoherentEq ε T μ m ↔ m = m₁ ∨ m = m₂) ∧
      (∀ T, tStar ε μ ≤ T → ∃! m, IsPolarizedCoherentEq ε T μ m) := by
  have hreg : IsCriticalHorizonRegime ε μ := by
    rcases hreg_cond with ⟨hμ0, hεlo⟩ | ⟨hμ0, hε0'⟩
    · exact ⟨hμ1, Or.inl ⟨hμ0, hεlo, hε1⟩⟩
    · exact ⟨hμ1, Or.inr ⟨hμ0, hε0', hε1⟩⟩
  obtain ⟨_, _, hμε, _⟩ := regime_bounds hreg
  have hTc := tc1_pos hreg
  have hTc_lt := tc1_lt_tStar hreg hhalf
  have htan := (isTangentToZeroOn_consistencyGap_iff hε0 hε1 hTc hμ1).mp (tc1_spec hreg)
  obtain ⟨mc, hmc, hzc⟩ := htan.2
  have hslope_star : 0 < polarizedBoundarySlope ε (tStar ε μ) μ := by
    rcases hreg_cond with ⟨hμ0, hεlo⟩ | ⟨hμ0, _⟩
    · exact (epsStar1_spec hμ0 hμ1).2.2.2 ε ⟨hεlo, hhalf⟩
    · exact polarizedBoundarySlope_tStar_pos_of_nonpos hμ0 hε0 hhalf
  refine ⟨hTc, hTc_lt, ?_, ?_, ?_, ?_⟩
  · intro T hT hT_lt
    rintro ⟨m, hm⟩
    rw [isPolarizedCoherentEq_iff] at hm
    have := strictMonoOn_consistencyGap_time (m₀ := μ) hε0 hm.1.1 hμ1 hT.le hTc.le hT_lt
    linarith [hm.2, htan.1 m hm.1]
  · refine ⟨mc, isPolarizedCoherentEq_iff.mpr ⟨⟨hmc.1, le_of_lt hmc.2⟩, hzc⟩, ?_⟩
    intro m hm
    rw [isPolarizedCoherentEq_iff] at hm
    by_contra hne
    have hmid_eq := htan.1 ((1 / 2 : ℝ) * m + (1 / 2 : ℝ) * mc)
      ⟨by linarith [hm.1.1, hmc.1], by linarith [hm.1.2, hmc.2]⟩
    have hlt := (strictConcaveOn_consistencyGap_Ioc hε0 hTc hμ1).2
      hm.1 ⟨hmc.1, le_of_lt hmc.2⟩ hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    linarith [hm.2]
  · intro T hT_gt hT_lt
    have hTpos : 0 < T := lt_trans hTc hT_gt
    have hleft : consistencyGap ε ε T μ < 0 :=
      ((consistencyGap_self_sign_iff hε0 hμε hhalf hTpos).2.1).mpr hT_lt
    have hpos_mc : 0 < consistencyGap mc ε T μ := by
      have := strictMonoOn_consistencyGap_time (m₀ := μ) hε0 hmc.1 hμ1 hTc.le hTpos.le hT_gt
      linarith
    exact existsTwo_polarizedCoherent_of_neg_left hε0 hε1 hTpos hμ1 hleft ⟨mc, hmc, hpos_mc⟩
  · intro T hT_ge
    obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε0 hμε hhalf
    have hTpos : 0 < T := lt_of_lt_of_le hTs_pos hT_ge
    rcases eq_or_lt_of_le hT_ge with rfl | hT_gt
    · have hzero := consistencyGap_self_tStar hε0 hμε hhalf
      obtain ⟨mp, hmp, hpp⟩ := exists_pos_of_self_nonneg_slope_pos hε0 hε1 hTs_pos
        (le_of_eq hzero.symm) hslope_star
      exact existsUnique_polarizedCoherent_of_zero_left hε0 hε1 hTs_pos hμ1 hzero ⟨mp, hmp, hpp⟩
    · have hleft : 0 < consistencyGap ε ε T μ :=
        ((consistencyGap_self_sign_iff hε0 hμε hhalf hTpos).2.2).mpr hT_gt
      exact existsUnique_polarizedCoherent_of_pos_left hε0 hε1 hTpos hμ1 hleft

/-- Proposition 3.1(ii) (``): polarized coherent equilibria for
$\epsilon \ge (1 + m_0) / 2$. -/
theorem prop_polarizedCoherent_case_ii {ε m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hhalf : (1 + m₀) / 2 ≤ ε) :
    0 < tc1 ε m₀ ∧
      (∀ T, 0 < T → T < tc1 ε m₀ → ¬ ∃ m, IsPolarizedCoherentEq ε T m₀ m) ∧
      (∃! m, IsPolarizedCoherentEq ε (tc1 ε m₀) m₀ m) ∧
      (∀ T, tc1 ε m₀ < T →
        ∃ m₁ m₂, m₁ < m₂ ∧ ∀ m, IsPolarizedCoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂) :=
  polarizedCoherent_regime_ge_half hε0 hε1 (by linarith) hhalf

/-- Proposition 3.1(iii), subcase $m_0 < \epsilon \le \epsilon_*^{(1)}(m_0)$
(for $0 < m_0 < 1$). -/
theorem prop_polarizedCoherent_case_iii_le_epsStar1 {ε m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hε_lo : m₀ < ε) (hε_hi : ε ≤ epsStar1 m₀) :
    0 < tStar ε m₀ ∧
      (∀ T, 0 < T → T ≤ tStar ε m₀ → ¬ ∃ m, IsPolarizedCoherentEq ε T m₀ m) ∧
      (∀ T, tStar ε m₀ < T → ∃! m, IsPolarizedCoherentEq ε T m₀ m) := by
  have hspec := epsStar1_spec hm₀0 hm₀1
  have hε0 : 0 < ε := lt_trans hm₀0 hε_lo
  have hε_half : ε < (1 + m₀) / 2 := lt_of_le_of_lt hε_hi hspec.1.2
  have hε1 : ε < 1 := by linarith
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε0 hε_lo hε_half
  have hslope_star : polarizedBoundarySlope ε (tStar ε m₀) m₀ ≤ 0 := by
    rcases eq_or_lt_of_le hε_hi with rfl | hlt
    · exact le_of_eq hspec.2.1
    · exact le_of_lt (hspec.2.2.1 ε ⟨hε_lo, hlt⟩)
  refine ⟨hTs_pos, ?_, ?_⟩
  · intro T hT hT_le
    have hleft : consistencyGap ε ε T m₀ ≤ 0 := by
      rcases eq_or_lt_of_le hT_le with rfl | hlt
      · exact le_of_eq (consistencyGap_self_tStar hε0 hε_lo hε_half)
      · exact le_of_lt (((consistencyGap_self_sign_iff hε0 hε_lo hε_half hT).2.1).mpr hlt)
    have hslope : polarizedBoundarySlope ε T m₀ ≤ 0 := by
      rcases eq_or_lt_of_le hT_le with rfl | hlt
      · exact hslope_star
      · exact le_trans (le_of_lt (strictMonoOn_polarizedBoundarySlope_time hε0 hm₀1
          hT.le hTs_pos.le hlt)) hslope_star
    exact no_polarizedCoherent_of_nonpos_left_slope_nonpos hε0 hT hm₀1 hleft hslope
  · intro T hT_gt
    have hTpos : 0 < T := lt_trans hTs_pos hT_gt
    have hleft : 0 < consistencyGap ε ε T m₀ :=
      ((consistencyGap_self_sign_iff hε0 hε_lo hε_half hTpos).2.2).mpr hT_gt
    exact existsUnique_polarizedCoherent_of_pos_left hε0 hε1 hTpos hm₀1 hleft

/-- Proposition 3.1(iii), subcase $\epsilon_*^{(1)}(m_0) < \epsilon < (1 + m_0) / 2$ (covering
both $0 < m_0 < 1$ and $m_0 = 0$, where $\epsilon_*^{(1)}(0) = 0$). -/
theorem prop_polarizedCoherent_case_iii_gt_epsStar1 {ε m₀ : ℝ} (hm₀0 : 0 ≤ m₀) (hm₀1 : m₀ < 1)
    (hε_lo : epsStar1 m₀ < ε) (hε_hi : ε < (1 + m₀) / 2) :
    0 < tc1 ε m₀ ∧ tc1 ε m₀ < tStar ε m₀ ∧
      (∀ T, 0 < T → T < tc1 ε m₀ → ¬ ∃ m, IsPolarizedCoherentEq ε T m₀ m) ∧
      (∃! m, IsPolarizedCoherentEq ε (tc1 ε m₀) m₀ m) ∧
      (∀ T, tc1 ε m₀ < T → T < tStar ε m₀ →
        ∃ m₁ m₂, m₁ < m₂ ∧ ∀ m, IsPolarizedCoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂) ∧
      (∀ T, tStar ε m₀ ≤ T → ∃! m, IsPolarizedCoherentEq ε T m₀ m) := by
  have hε0 : 0 < ε := by
    rcases eq_or_lt_of_le hm₀0 with rfl | hpos
    · simpa using hε_lo
    · linarith [(epsStar1_spec hpos hm₀1).1.1]
  have hreg_cond : (0 < m₀ ∧ epsStar1 m₀ < ε) ∨ (m₀ ≤ 0 ∧ 0 < ε) := by
    rcases eq_or_lt_of_le hm₀0 with rfl | hpos
    · exact Or.inr ⟨le_rfl, hε0⟩
    · exact Or.inl ⟨hpos, hε_lo⟩
  exact polarizedCoherent_regime_gt_epsStar1 hε0 (by linarith) hm₀1 hreg_cond hε_hi

/-- Proposition 3.2(i) (``): polarized incoherent equilibria in
$[-1, -\epsilon)$ for $\epsilon \ge (1 - m_0) / 2$ ($m_0 \in [0, 1]$). -/
theorem prop_polarizedIncoherent_case_i {ε m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm₀0 : 0 ≤ m₀) (hhalf : (1 - m₀) / 2 ≤ ε) :
    0 < tc1 ε (-m₀) ∧
      (∀ T, 0 < T → T < tc1 ε (-m₀) → ¬ ∃ m, IsPolarizedIncoherentEq ε T m₀ m) ∧
      (∃! m, IsPolarizedIncoherentEq ε (tc1 ε (-m₀)) m₀ m) ∧
      (∀ T, tc1 ε (-m₀) < T →
        ∃ m₁ m₂, m₁ < m₂ ∧ ∀ m, IsPolarizedIncoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂) := by
  have hμ1 : -m₀ < 1 := by linarith
  have hhalf' : (1 + (-m₀)) / 2 ≤ ε := by linarith
  obtain ⟨hTc, h0, h1, h2⟩ := polarizedCoherent_regime_ge_half hε0 hε1 hμ1 hhalf'
  refine ⟨hTc, ?_, ?_, ?_⟩
  · intro T hT hlt ⟨m, hm⟩
    exact h0 T hT hlt ⟨-m, (isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ m).mp hm⟩
  · obtain ⟨m', hm', hu'⟩ := h1
    refine ⟨-m', (isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε (tc1 ε (-m₀)) m₀ (-m')).mpr
      (by simpa using hm'), fun m hm ↦ ?_⟩
    have := hu' (-m)
      ((isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε (tc1 ε (-m₀)) m₀ m).mp hm)
    linarith
  · intro T hgt
    obtain ⟨m₁, m₂, hlt12, hiff⟩ := h2 T hgt
    refine ⟨-m₂, -m₁, by linarith, fun m ↦ ?_⟩
    rw [isPolarizedIncoherentEq_iff_polarizedCoherent_neg, hiff (-m)]
    constructor <;> (rintro (h | h) <;> [right; left] <;> linarith)

/-- Proposition 3.2(ii) (``): polarized incoherent equilibria in
$[-1, -\epsilon)$ for $0 < \epsilon < (1 - m_0) / 2$ ($m_0 \in [0, 1]$). -/
theorem prop_polarizedIncoherent_case_ii {ε m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm₀0 : 0 ≤ m₀) (hhalf : ε < (1 - m₀) / 2) :
    0 < tc1 ε (-m₀) ∧ tc1 ε (-m₀) < tStar ε (-m₀) ∧
      (∀ T, 0 < T → T < tc1 ε (-m₀) → ¬ ∃ m, IsPolarizedIncoherentEq ε T m₀ m) ∧
      (∃! m, IsPolarizedIncoherentEq ε (tc1 ε (-m₀)) m₀ m) ∧
      (∀ T, tc1 ε (-m₀) < T → T < tStar ε (-m₀) →
        ∃ m₁ m₂, m₁ < m₂ ∧ ∀ m, IsPolarizedIncoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂) ∧
      (∀ T, tStar ε (-m₀) ≤ T → ∃! m, IsPolarizedIncoherentEq ε T m₀ m) := by
  have hμ1 : -m₀ < 1 := by linarith
  have hhalf' : ε < (1 + (-m₀)) / 2 := by linarith
  obtain ⟨hTc, hlt_star, h0, h1, h2, h3⟩ :=
    polarizedCoherent_regime_gt_epsStar1 hε0 hε1 hμ1 (Or.inr ⟨by linarith, hε0⟩) hhalf'
  refine ⟨hTc, hlt_star, ?_, ?_, ?_, ?_⟩
  · intro T hT hlt ⟨m, hm⟩
    exact h0 T hT hlt ⟨-m, (isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ m).mp hm⟩
  · obtain ⟨m', hm', hu'⟩ := h1
    refine ⟨-m', (isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε (tc1 ε (-m₀)) m₀ (-m')).mpr
      (by simpa using hm'), fun m hm ↦ ?_⟩
    have := hu' (-m)
      ((isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε (tc1 ε (-m₀)) m₀ m).mp hm)
    linarith
  · intro T hgt hlt
    obtain ⟨m₁, m₂, hlt12, hiff⟩ := h2 T hgt hlt
    refine ⟨-m₂, -m₁, by linarith, fun m ↦ ?_⟩
    rw [isPolarizedIncoherentEq_iff_polarizedCoherent_neg, hiff (-m)]
    constructor <;> (rintro (h | h) <;> [right; left] <;> linarith)
  · intro T hge
    obtain ⟨m', hm', hu'⟩ := h3 T hge
    refine ⟨-m', (isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ (-m')).mpr
      (by simpa using hm'), fun m hm ↦ ?_⟩
    have := hu' (-m) ((isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ m).mp hm)
    linarith

end Papers.arxiv_2107_06667
