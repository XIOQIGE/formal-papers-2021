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

public import Papers.arxiv_2107_06667.PolarizedEquilibria
public import Papers.arxiv_2107_06667.UnpolarizedLemma
public import Papers.arxiv_2107_06667.IncoherentUnpolarized
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unpolarized Coherent Equilibria and Critical Tangency Horizons

This module establishes the critical tangency horizons $T_c^{(2)}(\epsilon, m_0)$ and
$T_c^{(3)}(\epsilon, m_0)$, the complete classification of unpolarized coherent equilibria in
$(0, \epsilon]$ across all parameter regimes of `arXiv:2107.06667v1` (re-exporting the incoherent
classification, endpoint asymptotics, Appendix polynomial claims, large-heterogeneity regime, and
short-horizon regime from `IncoherentUnpolarized`), the long-horizon zero-bias ($m_0 = 0$)
classification, and critical-horizon boundary counterexamples.

## Main declarations

- `Papers.arxiv_2107_06667.existsUnique_tc2_of_le_m₀`,
  `Papers.arxiv_2107_06667.tc2`, `Papers.arxiv_2107_06667.tc3`,
  `Papers.arxiv_2107_06667.tc2_spec_of_le_m₀`,
  `Papers.arxiv_2107_06667.tc2_spec_case_iii_a`,
  `Papers.arxiv_2107_06667.tc2_tc3_spec_case_iii_b`,
  `Papers.arxiv_2107_06667.tc2_tc3_spec_zero_m₀`: critical unpolarized tangency horizons
  $T_c^{(2)}(\epsilon, m_0)$ and $T_c^{(3)}(\epsilon, m_0)$ and their specifications.
- `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_case_i`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_case_iii_a`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_case_iii_b`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_case_iii_c_gt`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_case_iii_c_crit`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_zero_m₀_gt_tStar`: complete classification of
  unpolarized coherent equilibria across tangency regimes.
- `Papers.arxiv_2107_06667.counterexample_prop3_iii_a_boundary`,
  `Papers.arxiv_2107_06667.counterexample_prop3_iii_b_boundary`,
  `Papers.arxiv_2107_06667.counterexample_prop3_iii_c_epsStar3`: boundary witnesses at
  $T = T_c^{(2)}(\epsilon, m_0)$ and $\epsilon = \epsilon_*^{(3)}(m_0)$.

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), `` (points
  (i) and (iii)) and `` (re-exported via `IncoherentUnpolarized`), together
  with Appendix A (`` and ``).

## Formalization Notes

- In subcases (iii)(a) and (iii)(b) of ``, the printed weak inequalities
  $T \le T_c^{(2)}(\epsilon, m_0)$ overlap the tangency separatrix $T = T_c^{(2)}(\epsilon, m_0)$
  (`counterexample_prop3_iii_a_boundary`, `counterexample_prop3_iii_b_boundary`).
- At the critical threshold $\epsilon = \epsilon_*^{(3)}(m_0)$ in subcase (iii)(c), the two
  tangency branches coalesce at $T = 1 / (2 \epsilon_*^{(3)}(m_0)) > T^*(\epsilon_*^{(3)}(m_0),
  m_0)$, yielding a unique equilibrium there (`counterexample_prop3_iii_c_epsStar3`).
-/

public section

namespace Papers.arxiv_2107_06667

open Set Filter Topology

/-! ### Minimum-gap envelope, convex root-counting, and near-tangency sign transitions -/

private noncomputable def unpolMinGap (ε T m₀ : ℝ) : ℝ :=
  sInf ((fun m ↦ consistencyGap m ε T m₀) '' Icc 0 ε)

private lemma unpolMinGap_attained {ε T m₀ : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    ∃ mc ∈ Icc 0 ε, consistencyGap mc ε T m₀ = unpolMinGap ε T m₀ ∧
      ∀ m ∈ Icc 0 ε, unpolMinGap ε T m₀ ≤ consistencyGap m ε T m₀ := by
  have hne : (Icc 0 ε).Nonempty := ⟨0, left_mem_Icc.mpr hε⟩
  have hcont := continuousOn_consistencyGap_unpol_Icc (m₀ := m₀) hε hT
  obtain ⟨mc, hmc, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hbdd : BddBelow ((fun m ↦ consistencyGap m ε T m₀) '' Icc 0 ε) :=
    isCompact_Icc.bddBelow_image hcont
  have heq : consistencyGap mc ε T m₀ = unpolMinGap ε T m₀ := le_antisymm
    (le_csInf (hne.image _) (by rintro _ ⟨m, hm, rfl⟩; exact hmin hm))
    (csInf_le hbdd (mem_image_of_mem _ hmc))
  exact ⟨mc, hmc, heq, fun m hm ↦ csInf_le hbdd (mem_image_of_mem _ hm)⟩

private lemma continuousOn_unpolMinGap {ε m₀ a b : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) :
    ContinuousOn (fun T ↦ unpolMinGap ε T m₀) (Icc a b) := by
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ consistencyGap p.1 ε p.2 m₀) (Icc 0 ε ×ˢ Icc a b) :=
    continuousOn_consistencyGap_unpol_prod.mono fun p hp ↦
      ⟨⟨by linarith [hp.1.1], hp.1.2⟩, le_trans ha hp.2.1⟩
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.continuousOn_iff]
  intro T₀ hT₀ δ hδ
  obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuousOn_iff.mp hunif (δ / 2) (by linarith)
  refine ⟨η, hη0, fun T hT hdist ↦ ?_⟩
  obtain ⟨m₀', hm₀', heq₀, hle₀⟩ := unpolMinGap_attained (m₀ := m₀) hε (le_trans ha hT₀.1)
  obtain ⟨m₁', hm₁', heq₁, hle₁⟩ := unpolMinGap_attained (m₀ := m₀) hε (le_trans ha hT.1)
  have hd0 : dist (m₀', T) (m₀', T₀) < η := by
    rw [Prod.dist_eq]; dsimp only; rw [dist_self, max_eq_right dist_nonneg]; exact hdist
  have hd1 : dist (m₁', T₀) (m₁', T) < η := by
    rw [Prod.dist_eq]; dsimp only; rw [dist_self, max_eq_right dist_nonneg, dist_comm]; exact hdist
  have h1 := lt_of_le_of_lt (le_abs_self _) (hη (m₀', T) ⟨hm₀', hT⟩ (m₀', T₀) ⟨hm₀', hT₀⟩ hd0)
  have h2 := lt_of_le_of_lt (le_abs_self _) (hη (m₁', T₀) ⟨hm₁', hT₀⟩ (m₁', T) ⟨hm₁', hT⟩ hd1)
  dsimp only [Real.dist_eq] at h1 h2
  have hb0 := hle₁ m₀' hm₀'; have hb1 := hle₀ m₁' hm₁'
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma strictConvex_pos_of_deriv_zero {ε T m₀ mc m : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm₀ : 0 ≤ m₀) (hmc : mc ∈ Ioo 0 ε) (hm : m ∈ Icc 0 ε) (hne : m ≠ mc)
    (h0 : consistencyGap mc ε T m₀ = 0)
    (h1 : deriv (fun m' ↦ consistencyGap m' ε T m₀) mc = 0) :
    0 < consistencyGap m ε T m₀ := by
  have hd0 : HasDerivAt (fun m' ↦ consistencyGap m' ε T m₀) 0 mc := by
    rw [← h1]; exact (hasDerivAt_consistencyGap_unpolarized hε hT
      ⟨by linarith [hmc.1], hmc.2⟩).differentiableAt.hasDerivAt
  have hconv := strictConvexOn_consistencyGap_Icc hε hT hm₀
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsl := hconv.slope_lt_of_hasDerivAt hm (Ioo_subset_Icc_self hmc) hlt hd0
    rw [slope_def_field, div_neg_iff] at hsl
    have : 0 < mc - m := sub_pos.mpr hlt
    rcases hsl with ⟨_, h2⟩ | ⟨h2, _⟩ <;> linarith
  · have hsl := hconv.lt_slope_of_hasDerivAt (Ioo_subset_Icc_self hmc) hm hgt hd0
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hgt)] at hsl; linarith

private lemma unpolMinGap_eq_zero_iff_tangent {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm₀ : 0 ≤ m₀) (hf0 : 0 < consistencyGap 0 ε T m₀) (hfε : 0 < consistencyGap ε ε T m₀) :
    unpolMinGap ε T m₀ = 0 ↔
      IsTangentToZeroOn (fun m ↦ consistencyGap m ε T m₀) (Ioo 0 ε) := by
  rw [isTangentToZeroOn_iff]
  constructor
  · intro hmin0
    obtain ⟨mc, hmc, heq, hle⟩ := unpolMinGap_attained (m₀ := m₀) hε.le hT.le
    rw [hmin0] at heq hle
    have hmc_ioo : mc ∈ Ioo 0 ε := ⟨lt_of_le_of_ne hmc.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hmc.2 (by rintro rfl; linarith)⟩
    have hloc : IsLocalMin (fun m ↦ consistencyGap m ε T m₀) mc := by
      filter_upwards [Ioo_mem_nhds hmc_ioo.1 hmc_ioo.2] with m hm
      rw [heq]; exact hle m (Ioo_subset_Icc_self hm)
    exact ⟨mc, hmc_ioo, heq, hloc.deriv_eq_zero⟩
  · rintro ⟨mc, hmc, h0, h1⟩
    obtain ⟨m', hm', heq', hle'⟩ := unpolMinGap_attained (m₀ := m₀) hε.le hT.le
    have hle0 : unpolMinGap ε T m₀ ≤ 0 := h0 ▸ hle' mc (Ioo_subset_Icc_self hmc)
    have hge0 : 0 ≤ consistencyGap m' ε T m₀ := by
      by_cases hne : m' = mc
      · rw [hne, h0]
      · exact (strictConvex_pos_of_deriv_zero hε hT hm₀ hmc hm' hne h0 h1).le
    linarith

private lemma strictConvex_no_three_zeros {D : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ D f)
    {m₁ m₂ m₃ : ℝ} (hm₁ : m₁ ∈ D) (hm₃ : m₃ ∈ D) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (hz₁ : f m₁ = 0) (hz₂ : f m₂ = 0) (hz₃ : f m₃ = 0) : False :=
  strictConcave_no_three_zeros hf.neg hm₁ hm₃ h12 h23 (by simp [hz₁]) (by simp [hz₂])
    (by simp [hz₃])

private lemma unpolCoherent_of_minGap_pos {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hpos : 0 < unpolMinGap ε T m₀) :
    (¬ ∃ m, IsUnpolarizedCoherentEq ε T m₀ m) ∧
      ∀ m ∈ Icc 0 ε, consistencyGap m ε T m₀ ≠ 0 := by
  obtain ⟨_, _, _, hle⟩ := unpolMinGap_attained (m₀ := m₀) hε.le hT.le
  have hne : ∀ m ∈ Icc 0 ε, consistencyGap m ε T m₀ ≠ 0 :=
    fun m hm ↦ (lt_of_lt_of_le hpos (hle m hm)).ne'
  exact ⟨fun ⟨m, hm⟩ ↦ hne m ⟨(isUnpolarizedCoherentEq_iff.mp hm).1.1.le,
    (isUnpolarizedCoherentEq_iff.mp hm).1.2⟩ (isUnpolarizedCoherentEq_iff.mp hm).2, hne⟩

private lemma unpolCoherent_of_minGap_zero {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm₀ : 0 ≤ m₀) (hf0 : 0 < consistencyGap 0 ε T m₀) (hfε : 0 < consistencyGap ε ε T m₀)
    (hzero : unpolMinGap ε T m₀ = 0) :
    (∃! m, IsUnpolarizedCoherentEq ε T m₀ m) ∧
      ∀ m, IsUnpolarizedCoherentEq ε T m₀ m → m ∈ Ioo 0 ε := by
  obtain ⟨mc, hmc, hz, hd⟩ := isTangentToZeroOn_iff.mp
    ((unpolMinGap_eq_zero_iff_tangent hε hT hm₀ hf0 hfε).mp hzero)
  have heq : IsUnpolarizedCoherentEq ε T m₀ mc :=
    isUnpolarizedCoherentEq_iff.mpr ⟨⟨hmc.1, hmc.2.le⟩, hz⟩
  have huniq : ∀ m, IsUnpolarizedCoherentEq ε T m₀ m → m = mc := by
    intro m hm
    rw [isUnpolarizedCoherentEq_iff] at hm
    by_contra hne
    linarith [strictConvex_pos_of_deriv_zero hε hT hm₀ hmc ⟨hm.1.1.le, hm.1.2⟩ hne hz hd, hm.2]
  exact ⟨⟨mc, heq, huniq⟩, fun m hm ↦ huniq m hm ▸ hmc⟩

private lemma unpolCoherent_of_minGap_neg {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm₀ : 0 ≤ m₀) (hf0 : 0 < consistencyGap 0 ε T m₀) (hfε : 0 < consistencyGap ε ε T m₀)
    (hneg : unpolMinGap ε T m₀ < 0) :
    ∃ m₁ m₂, 0 < m₁ ∧ m₁ < m₂ ∧ m₂ < ε ∧
      ∀ m, IsUnpolarizedCoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂ := by
  obtain ⟨mp, hmp, heq, _⟩ := unpolMinGap_attained (m₀ := m₀) hε.le hT.le
  rw [← heq] at hneg
  have hmp_ioo : mp ∈ Ioo 0 ε := ⟨lt_of_le_of_ne hmp.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hmp.2 (by rintro rfl; linarith)⟩
  have hcont := continuousOn_consistencyGap_unpol_Icc (m₀ := m₀) hε.le hT.le
  obtain ⟨m₁, hm₁, hz₁⟩ := intermediate_value_Icc' hmp_ioo.1.le
    (hcont.mono (Icc_subset_Icc_right hmp_ioo.2.le)) ⟨hneg.le, hf0.le⟩
  obtain ⟨m₂, hm₂, hz₂⟩ := intermediate_value_Icc hmp_ioo.2.le
    (hcont.mono (Icc_subset_Icc_left hmp_ioo.1.le)) ⟨hneg.le, hfε.le⟩
  have hm₁0 : 0 < m₁ := lt_of_le_of_ne hm₁.1 (by rintro rfl; linarith)
  have hm₁p : m₁ < mp := lt_of_le_of_ne hm₁.2 (by rintro rfl; linarith)
  have hm₂p : mp < m₂ := lt_of_le_of_ne hm₂.1 (by rintro rfl; linarith)
  have hm₂ε : m₂ < ε := lt_of_le_of_ne hm₂.2 (by rintro rfl; linarith)
  have hm₁₂ : m₁ < m₂ := lt_trans hm₁p hm₂p
  have heq₁ : IsUnpolarizedCoherentEq ε T m₀ m₁ :=
    isUnpolarizedCoherentEq_iff.mpr ⟨⟨hm₁0, hm₁₂.le.trans hm₂ε.le⟩, hz₁⟩
  have heq₂ : IsUnpolarizedCoherentEq ε T m₀ m₂ :=
    isUnpolarizedCoherentEq_iff.mpr ⟨⟨hm₁0.trans hm₁₂, hm₂ε.le⟩, hz₂⟩
  have hconv := strictConvexOn_consistencyGap_Icc hε hT hm₀
  refine ⟨m₁, m₂, hm₁0, hm₁₂, hm₂ε, fun m ↦ ⟨fun hm ↦ ?_, ?_⟩⟩
  · obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp hm
    have hm_icc : m ∈ Icc 0 ε := ⟨hm_ioc.1.le, hm_ioc.2⟩
    have hm₁_icc : m₁ ∈ Icc 0 ε := ⟨hm₁0.le, hm₁₂.le.trans hm₂ε.le⟩
    have hm₂_icc : m₂ ∈ Icc 0 ε := ⟨(hm₁0.trans hm₁₂).le, hm₂ε.le⟩
    by_contra hne; push Not at hne
    rcases lt_trichotomy m m₁ with h1 | rfl | h2
    · exact strictConvex_no_three_zeros hconv hm_icc hm₂_icc h1 hm₁₂ hzm hz₁ hz₂
    · exact hne.1 rfl
    · rcases lt_trichotomy m m₂ with h3 | rfl | h4
      · exact strictConvex_no_three_zeros hconv hm₁_icc hm₂_icc h2 h3 hz₁ hzm hz₂
      · exact hne.2 rfl
      · exact strictConvex_no_three_zeros hconv hm₁_icc hm_icc hm₁₂ h4 hz₁ hz₂ hzm
  · rintro (rfl | rfl); exacts [heq₁, heq₂]

private lemma continuousAt_unpolTimeDeriv {mc ε Tc m₀ : ℝ} (hε : 0 < ε) (hTc : 0 < Tc)
    (hmc : mc ∈ Ioo 0 ε) :
    ContinuousAt (fun p : ℝ × ℝ ↦ unpolTimeDeriv p.1 ε p.2 m₀) (mc, Tc) := by
  have hd1 : 0 < 1 + ε * Tc := by positivity
  have hz : 1 - (Tc / (1 + ε * Tc) * mc) ^ 2 ≠ 0 := by
    have hlt : Tc / (1 + ε * Tc) * mc < 1 := by
      calc Tc / (1 + ε * Tc) * mc < Tc / (1 + ε * Tc) * ε :=
            mul_lt_mul_of_pos_left hmc.2 (by positivity)
        _ = (ε * Tc) / (1 + ε * Tc) := by ring
        _ < 1 := (div_lt_one hd1).mpr (by linarith)
    have hnn : 0 ≤ Tc / (1 + ε * Tc) * mc := by have := hmc.1; positivity
    nlinarith
  have harg : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 / (1 + ε * p.2) * p.1) (mc, Tc) :=
    (continuousAt_snd.div (continuousAt_const.add (continuousAt_const.mul continuousAt_snd))
      hd1.ne').mul continuousAt_fst
  have hphi : ContinuousAt (fun p : ℝ × ℝ ↦ unpolarizedPhi (p.2 / (1 + ε * p.2) * p.1) m₀)
      (mc, Tc) :=
    ContinuousAt.comp (g := fun z ↦ unpolarizedPhi z m₀)
      (hasDerivAt_unpolarizedPhi hz).continuousAt harg
  have hphid : ContinuousAt (fun p : ℝ × ℝ ↦ unpolarizedPhiDeriv (p.2 / (1 + ε * p.2) * p.1) m₀)
      (mc, Tc) :=
    ContinuousAt.comp (g := fun z ↦ unpolarizedPhiDeriv z m₀)
      (hasDerivAt_unpolarizedPhiDeriv hz).continuousAt harg
  have hp1 : ContinuousAt (fun p : ℝ × ℝ ↦ -2 * ε / (1 + ε * p.2) ^ 3) (mc, Tc) :=
    continuousAt_const.div (by fun_prop) (by positivity)
  have hp2 : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 / (1 + ε * p.2) ^ 4) (mc, Tc) :=
    continuousAt_fst.div (by fun_prop) (by positivity)
  exact ((hp1.mul hphi).add (hp2.mul hphid)).congr
    (Filter.Eventually.of_forall fun p ↦ (unpolTimeDeriv_apply p.1 ε p.2 m₀).symm)

private lemma pos_outside_nbhd_near_tangent {mc ε Tc m₀ η : ℝ} (hε : 0 < ε) (hTc : 0 < Tc)
    (hm₀ : 0 ≤ m₀) (hmc : mc ∈ Ioo 0 ε) (hη : 0 < η) (h0 : consistencyGap mc ε Tc m₀ = 0)
    (h1 : deriv (fun m' ↦ consistencyGap m' ε Tc m₀) mc = 0) :
    ∃ δ > 0, ∀ T, |T - Tc| < δ → 0 ≤ T →
      ∀ m ∈ Icc 0 (mc - η) ∪ Icc (mc + η) ε, 0 < consistencyGap m ε T m₀ := by
  set K : Set ℝ := Icc 0 (mc - η) ∪ Icc (mc + η) ε
  have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · exact ⟨1, zero_lt_one, fun _ _ _ m hm ↦ False.elim (by rw [hK_emp] at hm; exact hm)⟩
  · have hK_sub : K ⊆ Icc 0 ε := union_subset
      (fun m hm ↦ ⟨hm.1, by linarith [hm.2, hmc.2]⟩)
      (fun m hm ↦ ⟨by linarith [hm.1, hmc.1], hm.2⟩)
    obtain ⟨m₀', hm₀', hmin⟩ := hK_comp.exists_isMinOn hK_ne
      ((continuousOn_consistencyGap_unpol_Icc (m₀ := m₀) hε.le hTc.le).mono hK_sub)
    have hm₀'_ne : m₀' ≠ mc := by rintro rfl; rcases hm₀' with h | h <;> linarith [h.1, h.2]
    set c : ℝ := consistencyGap m₀' ε Tc m₀
    have hc_pos : 0 < c :=
      strictConvex_pos_of_deriv_zero hε hTc hm₀ hmc (hK_sub hm₀') hm₀'_ne h0 h1
    have hg : ContinuousOn (fun p : ℝ × ℝ ↦ consistencyGap p.1 ε p.2 m₀)
        (Icc 0 ε ×ˢ Icc (Tc / 2) (Tc + 1)) :=
      continuousOn_consistencyGap_unpol_prod.mono fun p hp ↦
        ⟨⟨by linarith [hp.1.1], hp.1.2⟩, le_trans (by positivity : 0 ≤ Tc / 2) hp.2.1⟩
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg) (c / 2)
      (by positivity)
    refine ⟨min δ₁ (min (Tc / 2) 1), lt_min hδ₁0 (lt_min (by positivity) zero_lt_one),
      fun T hdist _ m hm ↦ ?_⟩
    have hT_icc : T ∈ Icc (Tc / 2) (Tc + 1) := by
      have h1 := abs_lt.mp (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
      have h2 := abs_lt.mp (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
      exact ⟨by linarith, by linarith⟩
    have hd : dist (m, T) (m, Tc) < δ₁ := by
      rw [Prod.dist_eq]; dsimp only; rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact lt_of_lt_of_le hdist (min_le_left _ _)
    have hdiff := hδ₁ (m, T) ⟨hK_sub hm, hT_icc⟩ (m, Tc) ⟨hK_sub hm, ⟨by linarith, by linarith⟩⟩ hd
    rw [Real.dist_eq, abs_lt] at hdiff
    have hge : c ≤ consistencyGap m ε Tc m₀ := hmin hm
    linarith

private lemma minGap_sign_near_tangent_gt_half {mc ε Tc m₀ : ℝ} (hε : 0 < ε) (hTc : 0 < Tc)
    (hm₀ : 0 ≤ m₀) (hmc : mc ∈ Ioo 0 ε) (h0 : consistencyGap mc ε Tc m₀ = 0)
    (h1 : deriv (fun m' ↦ consistencyGap m' ε Tc m₀) mc = 0) (hr : 1 / 2 < ε * Tc) :
    (∃ δ > 0, ∀ T ∈ Ioo (Tc - δ) Tc, 0 < unpolMinGap ε T m₀) ∧
      (∃ δ > 0, ∀ T ∈ Ioo Tc (Tc + δ), unpolMinGap ε T m₀ < 0) := by
  have hd_at := hasDerivAt_consistencyGap_time_at_tangent hε hTc hmc h0 h1
  have hd_eq := (hasDerivAt_consistencyGap_unpol_time (m₀ := m₀) hε hTc
    ⟨by linarith [hmc.1], hmc.2⟩).unique hd_at
  have hL_neg : unpolTimeDeriv mc ε Tc m₀ < 0 := by
    rw [hd_eq]
    have : 1 / (ε * Tc) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    exact mul_neg_of_pos_of_neg (by have := hmc.1; positivity) (by linarith)
  refine ⟨?_, ?_⟩
  · obtain ⟨γ, hγ0, hγ⟩ := Metric.continuousAt_iff.mp
      (continuousAt_unpolTimeDeriv (m₀ := m₀) hε hTc hmc) (-unpolTimeDeriv mc ε Tc m₀ / 2)
      (by linarith)
    set η : ℝ := min (γ / 2) (min (mc / 2) ((ε - mc) / 2))
    have hη0 : 0 < η := lt_min (by positivity) (lt_min (by linarith [hmc.1]) (by linarith [hmc.2]))
    obtain ⟨δ_out, hδ_out0, h_out⟩ := pos_outside_nbhd_near_tangent hε hTc hm₀ hmc hη0 h0 h1
    set δ : ℝ := min δ_out (min (γ / 2) (Tc / 2))
    refine ⟨δ, lt_min hδ_out0 (lt_min (by positivity) (by positivity)), fun T hT ↦ ?_⟩
    have hT_pos : 0 < T := by
      have hδ_le : δ ≤ Tc / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [hT.1]
    obtain ⟨m, hm, heq, _⟩ := unpolMinGap_attained (m₀ := m₀) hε.le hT_pos.le
    rw [← heq]
    by_cases hm_in : m ∈ Icc (mc - η) (mc + η)
    · have hm_ioo : m ∈ Ioo (-ε) ε := by
        have h1' : η ≤ mc / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have h2' : η ≤ (ε - mc) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨by linarith [hm_in.1, hmc.1], by linarith [hm_in.2, hmc.2]⟩
      have hanti : StrictAntiOn (fun t ↦ consistencyGap m ε t m₀) (Icc T Tc) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc T Tc)
          (fun t ht ↦ (hasDerivAt_consistencyGap_unpol_time hε (lt_of_lt_of_le hT_pos ht.1)
            hm_ioo).continuousAt.continuousWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hasDerivAt_consistencyGap_unpol_time hε (lt_trans hT_pos ht.1) hm_ioo).deriv]
        have hd_mt : dist (m, t) (mc, Tc) < γ := by
          rw [Prod.dist_eq]; dsimp only [Real.dist_eq]
          refine max_lt ?_ ?_
          · rw [abs_lt]; have : η ≤ γ / 2 := min_le_left _ _
            exact ⟨by linarith [hm_in.1], by linarith [hm_in.2]⟩
          · rw [abs_of_neg (sub_neg.mpr ht.2)]
            have : δ ≤ γ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
            linarith [hT.1, ht.1, hγ0]
        have hnear := hγ hd_mt; rw [Real.dist_eq, abs_lt] at hnear; linarith [hnear.2]
      have hgt := hanti ⟨le_rfl, hT.2.le⟩ ⟨hT.2.le, le_rfl⟩ hT.2
      have hge0 : 0 ≤ consistencyGap m ε Tc m₀ := by
        by_cases hmeq : m = mc
        · rw [hmeq, h0]
        · exact (strictConvex_pos_of_deriv_zero hε hTc hm₀ hmc hm hmeq h0 h1).le
      linarith
    · have hm_out : m ∈ Icc 0 (mc - η) ∪ Icc (mc + η) ε := by
        simp only [mem_Icc, not_and_or, not_le] at hm_in
        rcases hm_in with hlt | hgt
        · exact Or.inl ⟨hm.1, hlt.le⟩
        · exact Or.inr ⟨hgt.le, hm.2⟩
      have hdist : |T - Tc| < δ_out := by
        rw [abs_of_neg (sub_neg.mpr hT.2)]
        exact lt_of_lt_of_le (by linarith [hT.1]) (min_le_left _ _)
      exact h_out T hdist hT_pos.le m hm_out
  · have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left
      (nhdsWithin_mono Tc (fun t (ht : t ∈ Ioi Tc) ↦ (mem_Ioi.mp ht).ne'))
    obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
      (hsl.eventually (Iio_mem_nhds (by rw [← hd_eq]; exact hL_neg)))
    refine ⟨δ₁, hδ₁0, fun T hT ↦ ?_⟩
    have hmem : T ∈ Metric.ball Tc δ₁ ∩ Ioi Tc := by
      refine ⟨?_, hT.1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hT.1)]; linarith [hT.2]
    have hlt : slope (fun T' ↦ consistencyGap mc ε T' m₀) Tc T < 0 := hδ₁ hmem
    rw [slope_def_field, h0, sub_zero, div_neg_iff] at hlt
    have hneg : consistencyGap mc ε T m₀ < 0 := by
      have : 0 < T - Tc := sub_pos.mpr hT.1
      rcases hlt with ⟨_, h2⟩ | ⟨h2, _⟩ <;> linarith
    obtain ⟨_, _, _, hle⟩ := unpolMinGap_attained (m₀ := m₀) hε.le (lt_trans hTc hT.1).le
    exact lt_of_le_of_lt (hle mc (Ioo_subset_Icc_self hmc)) hneg

private lemma minGap_pos_right_of_r_lt_half {mc ε Tc m₀ : ℝ} (hε : 0 < ε) (hTc : 0 < Tc)
    (hm₀ : 0 ≤ m₀) (hmc : mc ∈ Ioo 0 ε) (h0 : consistencyGap mc ε Tc m₀ = 0)
    (h1 : deriv (fun m' ↦ consistencyGap m' ε Tc m₀) mc = 0) (hr : ε * Tc < 1 / 2) :
    ∃ δ > 0, ∀ T ∈ Ioo Tc (Tc + δ), 0 < unpolMinGap ε T m₀ := by
  have hd_at := hasDerivAt_consistencyGap_time_at_tangent hε hTc hmc h0 h1
  have hd_eq := (hasDerivAt_consistencyGap_unpol_time (m₀ := m₀) hε hTc
    ⟨by linarith [hmc.1], hmc.2⟩).unique hd_at
  have hL_pos : 0 < unpolTimeDeriv mc ε Tc m₀ := by
    rw [hd_eq]
    have : 2 < 1 / (ε * Tc) := (lt_div_iff₀ (mul_pos hε hTc)).mpr (by linarith)
    exact mul_pos (by have := hmc.1; positivity) (by linarith)
  obtain ⟨γ, hγ0, hγ⟩ := Metric.continuousAt_iff.mp
    (continuousAt_unpolTimeDeriv (m₀ := m₀) hε hTc hmc) (unpolTimeDeriv mc ε Tc m₀ / 2)
    (by linarith)
  set η : ℝ := min (γ / 2) (min (mc / 2) ((ε - mc) / 2))
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by linarith [hmc.1]) (by linarith [hmc.2]))
  obtain ⟨δ_out, hδ_out0, h_out⟩ := pos_outside_nbhd_near_tangent hε hTc hm₀ hmc hη0 h0 h1
  set δ : ℝ := min δ_out (γ / 2)
  refine ⟨δ, lt_min hδ_out0 (by positivity), fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_trans hTc hT.1
  obtain ⟨m, hm, heq, _⟩ := unpolMinGap_attained (m₀ := m₀) hε.le hT_pos.le
  rw [← heq]
  by_cases hm_in : m ∈ Icc (mc - η) (mc + η)
  · have hm_ioo : m ∈ Ioo (-ε) ε := by
      have h1' : η ≤ mc / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2' : η ≤ (ε - mc) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [hm_in.1, hmc.1], by linarith [hm_in.2, hmc.2]⟩
    have hmono : StrictMonoOn (fun t ↦ consistencyGap m ε t m₀) (Icc Tc T) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc Tc T)
        (fun t ht ↦ (hasDerivAt_consistencyGap_unpol_time hε (lt_of_lt_of_le hTc ht.1)
          hm_ioo).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_consistencyGap_unpol_time hε (lt_trans hTc ht.1) hm_ioo).deriv]
      have hd_mt : dist (m, t) (mc, Tc) < γ := by
        rw [Prod.dist_eq]; dsimp only [Real.dist_eq]
        refine max_lt ?_ ?_
        · rw [abs_lt]; have : η ≤ γ / 2 := min_le_left _ _
          exact ⟨by linarith [hm_in.1], by linarith [hm_in.2]⟩
        · rw [abs_of_pos (sub_pos.mpr ht.1)]
          have : δ ≤ γ / 2 := min_le_right _ _
          linarith [hT.2, ht.2, hγ0]
      have hnear := hγ hd_mt; rw [Real.dist_eq, abs_lt] at hnear; linarith [hnear.1]
    have hgt := hmono ⟨le_rfl, hT.1.le⟩ ⟨hT.1.le, le_rfl⟩ hT.1
    have hge0 : 0 ≤ consistencyGap m ε Tc m₀ := by
      by_cases hmeq : m = mc
      · rw [hmeq, h0]
      · exact (strictConvex_pos_of_deriv_zero hε hTc hm₀ hmc hm hmeq h0 h1).le
    linarith
  · have hm_out : m ∈ Icc 0 (mc - η) ∪ Icc (mc + η) ε := by
      simp only [mem_Icc, not_and_or, not_le] at hm_in
      rcases hm_in with hlt | hgt
      · exact Or.inl ⟨hm.1, hlt.le⟩
      · exact Or.inr ⟨hgt.le, hm.2⟩
    have hdist : |T - Tc| < δ_out := by
      rw [abs_of_pos (sub_pos.mpr hT.1)]
      exact lt_of_lt_of_le (by linarith [hT.2]) (min_le_left _ _)
    exact h_out T hdist hT_pos.le m hm_out

private lemma unpolMinGap_same_sign {ε m₀ T₀ T : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ min T T₀)
    (hnz : ∀ s ∈ Icc (min T T₀) (max T T₀), unpolMinGap ε s m₀ ≠ 0) :
    (0 < unpolMinGap ε T₀ m₀ → 0 < unpolMinGap ε T m₀) ∧
      (unpolMinGap ε T₀ m₀ < 0 → unpolMinGap ε T m₀ < 0) := by
  have hcont := continuousOn_unpolMinGap (m₀ := m₀) (a := min T T₀) (b := max T T₀) hε h0
  have hle : min T T₀ ≤ max T T₀ := le_trans (min_le_left _ _) (le_max_left _ _)
  refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hnp; push Not at hnp
    rcases le_total T T₀ with hTT₀ | hT₀T
    · obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc hle hcont
        ⟨by simpa [min_eq_left hTT₀] using hnp, by simpa [max_eq_right hTT₀] using hp.le⟩
      exact hnz s hs hzs
    · obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc' hle hcont
        ⟨by simpa [max_eq_left hT₀T] using hnp, by simpa [min_eq_right hT₀T] using hp.le⟩
      exact hnz s hs hzs
  · by_contra hnn; push Not at hnn
    rcases le_total T T₀ with hTT₀ | hT₀T
    · obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc' hle hcont
        ⟨by simpa [max_eq_right hTT₀] using hn.le, by simpa [min_eq_left hTT₀] using hnn⟩
      exact hnz s hs hzs
    · obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc hle hcont
        ⟨by simpa [min_eq_right hT₀T] using hn.le, by simpa [max_eq_left hT₀T] using hnn⟩
      exact hnz s hs hzs

private lemma exists_unpolMinGap_neg_gt {ε m₀ : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ Tp : ℝ, max B 1 < Tp ∧ unpolMinGap ε Tp m₀ < 0 := by
  have hlim := tendsto_consistencyGap_unpolarized_atTop (m := ε / 2) (m₀ := m₀) hε
    ⟨by linarith, by linarith⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by linarith : -(ε / 2) < 0)))
  set Tp : ℝ := max T₀ (max B 1 + 1)
  have hTp_pos : 0 < Tp := lt_of_lt_of_le zero_lt_one
    (le_trans (le_trans (le_max_right B 1) (by linarith)) (le_max_right T₀ _))
  obtain ⟨_, _, _, hle⟩ := unpolMinGap_attained (m₀ := m₀) hε.le hTp_pos.le
  exact ⟨Tp, lt_of_lt_of_le (by linarith) (le_max_right _ _),
    lt_of_le_of_lt (hle (ε / 2) ⟨by linarith, by linarith⟩) (hT₀ Tp (le_max_left _ _))⟩

/-! ### Critical horizons $T_c^{(2)}$, $T_c^{(3)}$ and coherent case (i) ($\epsilon \le m_0$) -/

/-- Existence and uniqueness of the critical tangency horizon $T_c^{(2)}(\epsilon, m_0) > 0$ when
$0 < \epsilon < 1$ and $\epsilon \le m_0 \le 1$. -/
theorem existsUnique_tc2_of_le_m₀ {ε m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεm : ε ≤ m₀)
    (hm₀1 : m₀ ≤ 1) :
    ∃! T : ℝ, 0 < T ∧ IsTangentToZeroOn (fun m ↦ consistencyGap m ε T m₀) (Ioo 0 ε) := by
  have hm₀0 : 0 < m₀ := lt_of_lt_of_le hε0 hεm
  have hpos_le_half : ∀ T, 0 < T → ε * T ≤ 1 / 2 → 0 < unpolMinGap ε T m₀ := by
    intro T hT hr
    obtain ⟨mc, hmc, heq, _⟩ := unpolMinGap_attained (m₀ := m₀) hε0.le hT.le
    rw [← heq]
    rcases eq_or_lt_of_le hmc.1 with rfl | hmc0
    · exact consistencyGap_zero_pos hε0.le hT.le hm₀0
    · rcases eq_or_lt_of_le hmc.2 with rfl | hmcε
      · exact consistencyGap_right_pos_of_le_m₀ hε0 hε1 hεm hm₀1 hT
      · by_contra hnp; push Not at hnp
        have hz0 := consistencyGap_zero_pos hε0.le hT.le hm₀0
        obtain ⟨mr, hmr, hzr⟩ := intermediate_value_Icc' hmc0.le
          ((continuousOn_consistencyGap_unpol_Icc (m₀ := m₀) hε0.le hT.le).mono
            (Icc_subset_Icc_right hmcε.le)) ⟨hnp, hz0.le⟩
        have hmr0 : 0 < mr := lt_of_le_of_ne hmr.1 (by rintro rfl; linarith)
        linarith [appendix_claim_r_gt_half hε0 hεm hm₀1 hT ⟨hmr0, lt_of_le_of_lt hmr.2 hmcε⟩ hzr]
  set Tm : ℝ := 1 / (2 * ε)
  have hTm_pos : 0 < Tm := by simp only [Tm]; positivity
  have hM_Tm : 0 < unpolMinGap ε Tm m₀ :=
    hpos_le_half Tm hTm_pos (by simp only [Tm]; field_simp [hε0.ne']; norm_num)
  obtain ⟨Tp, hTp_gt, hM_Tp⟩ := exists_unpolMinGap_neg_gt (m₀ := m₀) hε0 Tm
  have hTm_lt : Tm < Tp := lt_of_le_of_lt (le_max_left _ _) hTp_gt
  obtain ⟨Tc, hTc_mem, hTc_zero⟩ := intermediate_value_Icc' hTm_lt.le
    (continuousOn_unpolMinGap hε0.le hTm_pos.le) ⟨hM_Tp.le, hM_Tm.le⟩
  have hTc_pos : 0 < Tc := lt_of_lt_of_le hTm_pos hTc_mem.1
  have htan_iff : ∀ T > 0, IsTangentToZeroOn (fun m ↦ consistencyGap m ε T m₀) (Ioo 0 ε) ↔
      unpolMinGap ε T m₀ = 0 := fun T hT ↦
    (unpolMinGap_eq_zero_iff_tangent hε0 hT hm₀0.le (consistencyGap_zero_pos hε0.le hT.le hm₀0)
      (consistencyGap_right_pos_of_le_m₀ hε0 hε1 hεm hm₀1 hT)).symm
  refine ⟨Tc, ⟨hTc_pos, (htan_iff Tc hTc_pos).mpr hTc_zero⟩, fun T' ⟨hT'_pos, hT'_tan⟩ ↦ ?_⟩
  have hT'_zero : unpolMinGap ε T' m₀ = 0 := (htan_iff T' hT'_pos).mp hT'_tan
  have hno_two : ∀ T₁ T₂, 0 < T₁ → T₁ < T₂ → unpolMinGap ε T₁ m₀ = 0 →
      unpolMinGap ε T₂ m₀ = 0 → False := by
    intro T₁ T₂ hT₁ h12 hz₁ hz₂
    have hT₂ : 0 < T₂ := lt_trans hT₁ h12
    obtain ⟨mc₁, hmc₁, hg₁, hd₁⟩ := isTangentToZeroOn_iff.mp ((htan_iff T₁ hT₁).mpr hz₁)
    obtain ⟨mc₂, hmc₂, hg₂, hd₂⟩ := isTangentToZeroOn_iff.mp ((htan_iff T₂ hT₂).mpr hz₂)
    obtain ⟨_, δ₁, hδ₁0, hneg₁⟩ := minGap_sign_near_tangent_gt_half hε0 hT₁ hm₀0.le hmc₁ hg₁ hd₁
      (appendix_claim_r_gt_half hε0 hεm hm₀1 hT₁ hmc₁ hg₁)
    obtain ⟨⟨δ₂, hδ₂0, hpos₂⟩, _⟩ := minGap_sign_near_tangent_gt_half hε0 hT₂ hm₀0.le hmc₂ hg₂ hd₂
      (appendix_claim_r_gt_half hε0 hεm hm₀1 hT₂ hmc₂ hg₂)
    set Ta : ℝ := T₁ + min (δ₁ / 2) ((T₂ - T₁) / 3)
    set Tb : ℝ := T₂ - min (δ₂ / 2) ((T₂ - T₁) / 3)
    have hTa_lt_Tb : Ta < Tb := by
      have h1 : min (δ₁ / 2) ((T₂ - T₁) / 3) ≤ (T₂ - T₁) / 3 := min_le_right _ _
      have h2 : min (δ₂ / 2) ((T₂ - T₁) / 3) ≤ (T₂ - T₁) / 3 := min_le_right _ _
      simp only [Ta, Tb]; linarith
    have hTa_pos : 0 < Ta := by
      have : 0 < min (δ₁ / 2) ((T₂ - T₁) / 3) := lt_min (by positivity) (by linarith)
      simp only [Ta]; linarith
    have hM_Ta : unpolMinGap ε Ta m₀ < 0 := hneg₁ Ta ⟨by
      have : 0 < min (δ₁ / 2) ((T₂ - T₁) / 3) := lt_min (by positivity) (by linarith)
      simp only [Ta]; linarith,
      by simp only [Ta]; linarith [min_le_left (δ₁ / 2) ((T₂ - T₁) / 3)]⟩
    have hM_Tb : 0 < unpolMinGap ε Tb m₀ := hpos₂ Tb ⟨by
      simp only [Tb]; linarith [min_le_left (δ₂ / 2) ((T₂ - T₁) / 3)],
      by have : 0 < min (δ₂ / 2) ((T₂ - T₁) / 3) := lt_min (by positivity) (by linarith)
         simp only [Tb]; linarith⟩
    set Z : Set ℝ := Icc Ta Tb ∩ (fun T ↦ unpolMinGap ε T m₀) ⁻¹' {0}
    have hZ_closed : IsClosed Z :=
      (continuousOn_unpolMinGap hε0.le hTa_pos.le).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton
    obtain ⟨Tz, hTz_icc, hTz0⟩ := intermediate_value_Icc hTa_lt_Tb.le
      (continuousOn_unpolMinGap hε0.le hTa_pos.le) ⟨hM_Ta.le, hM_Tb.le⟩
    have hZ_ne : Z.Nonempty := ⟨Tz, hTz_icc, hTz0⟩
    have hZ_bdd : BddBelow Z := ⟨Ta, fun t ht ↦ ht.1.1⟩
    set Ts : ℝ := sInf Z
    have hTs_mem : Ts ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have hTs_pos : 0 < Ts := lt_of_lt_of_le hTa_pos hTs_mem.1.1
    have hTa_lt_Ts : Ta < Ts := lt_of_le_of_ne hTs_mem.1.1 (fun h ↦ by
      have : unpolMinGap ε Ts m₀ = 0 := hTs_mem.2; rw [← h] at this; linarith)
    obtain ⟨mcs, hmcs, hgs, hds⟩ := isTangentToZeroOn_iff.mp
      ((htan_iff Ts hTs_pos).mpr hTs_mem.2)
    obtain ⟨⟨δs, hδs0, hposs⟩, _⟩ := minGap_sign_near_tangent_gt_half hε0 hTs_pos hm₀0.le
      hmcs hgs hds (appendix_claim_r_gt_half hε0 hεm hm₀1 hTs_pos hmcs hgs)
    by_cases hcase : Ts - δs < Ta
    · linarith [hposs Ta ⟨hcase, hTa_lt_Ts⟩]
    · push Not at hcase
      set Tc' : ℝ := Ts - δs / 2
      have hTc'_lt : Tc' < Ts := by simp only [Tc']; linarith
      have hTa_le : Ta ≤ Tc' := by simp only [Tc']; linarith
      have hM_Tc' : 0 < unpolMinGap ε Tc' m₀ := hposs Tc' ⟨by simp only [Tc']; linarith, hTc'_lt⟩
      obtain ⟨T'', hT''_icc, hT''0⟩ := intermediate_value_Icc hTa_le
        (continuousOn_unpolMinGap hε0.le hTa_pos.le) ⟨hM_Ta.le, hM_Tc'.le⟩
      have hT''_mem : T'' ∈ Z :=
        ⟨⟨hT''_icc.1, le_trans hT''_icc.2 (le_trans hTc'_lt.le hTs_mem.1.2)⟩, hT''0⟩
      linarith [csInf_le hZ_bdd hT''_mem, hT''_icc.2]
  rcases lt_trichotomy T' Tc with hlt | rfl | hgt
  · exact False.elim (hno_two T' Tc hT'_pos hlt hT'_zero hTc_zero)
  · rfl
  · exact False.elim (hno_two Tc T' hTc_pos hgt hTc_zero hT'_zero)

/-- Critical unpolarized tangency horizon $T_c^{(2)}(\epsilon, m_0)$, defined uniformly across
$0 < \epsilon \le m_0 \le 1$ ($\epsilon < 1$), $0 < m_0 < 1$ with $m_0 < \epsilon <
\epsilon_*^{(3)}(m_0)$, and $m_0 = 0$ with $0 < \epsilon < \epsilon_*^{(3)}(0)$. -/
noncomputable def tc2 (ε m₀ : ℝ) : ℝ :=
  @dite _ (0 < ε ∧ ε < 1 ∧ ε ≤ m₀ ∧ m₀ ≤ 1) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_tc2_of_le_m₀ h.1 h.2.1 h.2.2.1 h.2.2.2))
    (fun _ ↦ @dite _ (0 < m₀ ∧ m₀ < 1 ∧ m₀ < ε ∧ ε ≤ epsStar2 m₀) (Classical.propDecidable _)
      (fun h ↦ (Classical.choose (lemma_tec_a h.1 h.2.1 h.2.2.1 h.2.2.2).exists).2)
      (fun _ ↦ @dite _ (0 < m₀ ∧ m₀ < 1 ∧ epsStar2 m₀ < ε ∧ ε < epsStar3 m₀)
        (Classical.propDecidable _)
        (fun h ↦ (Classical.choose (lemma_tec_b h.1 h.2.1 h.2.2.1 h.2.2.2)).2)
        (fun _ ↦ @dite _ (m₀ = 0 ∧ epsStar2 0 < ε ∧ ε < epsStar3 0) (Classical.propDecidable _)
          (fun h ↦ Classical.choose (lemma_tec_zero_m₀_subcrit h.2.1 h.2.2))
          (fun _ ↦ 0))))

/-- Upper critical unpolarized tangency horizon $T_c^{(3)}(\epsilon, m_0)$ on the two-tangency
regime $\epsilon_*^{(2)}(m_0) < \epsilon < \epsilon_*^{(3)}(m_0)$ (including $m_0 = 0$). -/
noncomputable def tc3 (ε m₀ : ℝ) : ℝ :=
  @dite _ (0 < m₀ ∧ m₀ < 1 ∧ epsStar2 m₀ < ε ∧ ε < epsStar3 m₀) (Classical.propDecidable _)
    (fun h ↦ (Classical.choose (Classical.choose_spec
      (lemma_tec_b h.1 h.2.1 h.2.2.1 h.2.2.2))).2)
    (fun _ ↦ @dite _ (m₀ = 0 ∧ epsStar2 0 < ε ∧ ε < epsStar3 0) (Classical.propDecidable _)
      (fun h ↦ Classical.choose (Classical.choose_spec
        (lemma_tec_zero_m₀_subcrit h.2.1 h.2.2)))
      (fun _ ↦ 0))

/-- Positivity and tangency characterization of $T_c^{(2)}(\epsilon, m_0)$ for
$0 < \epsilon < 1$ and $\epsilon \le m_0 \le 1$. -/
theorem tc2_spec_of_le_m₀ {ε m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεm : ε ≤ m₀)
    (hm₀1 : m₀ ≤ 1) :
    0 < tc2 ε m₀ ∧ IsTangentToZeroOn (fun m ↦ consistencyGap m ε (tc2 ε m₀) m₀) (Ioo 0 ε) ∧
      ∀ T, 0 < T → IsTangentToZeroOn (fun m ↦ consistencyGap m ε T m₀) (Ioo 0 ε) →
        T = tc2 ε m₀ := by
  have h : 0 < ε ∧ ε < 1 ∧ ε ≤ m₀ ∧ m₀ ≤ 1 := ⟨hε0, hε1, hεm, hm₀1⟩
  simp only [tc2, dite_eq_left_of_eq_true (eq_true h)]
  have hspec := Classical.choose_spec (existsUnique_tc2_of_le_m₀ hε0 hε1 hεm hm₀1)
  exact ⟨hspec.1.1, hspec.1.2, fun T hT htan ↦ hspec.2 T ⟨hT, htan⟩⟩

/-- Classification of unpolarized coherent equilibria when $0 < \epsilon < 1$ and
$\epsilon \le m_0 \le 1$: zero equilibria for $0 < T < T_c^{(2)}(\epsilon, m_0)$, a unique
equilibrium in $(0, \epsilon)$ at $T = T_c^{(2)}(\epsilon, m_0)$, and two equilibria in
$(0, \epsilon)$ for $T > T_c^{(2)}(\epsilon, m_0)$. -/
theorem prop_unpolarizedCoherent_case_i {ε m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεm : ε ≤ m₀)
    (hm₀1 : m₀ ≤ 1) :
    0 < tc2 ε m₀ ∧
      IsTangentToZeroOn (fun m ↦ consistencyGap m ε (tc2 ε m₀) m₀) (Ioo 0 ε) ∧
      (∀ T, 0 < T → T < tc2 ε m₀ →
        (¬ ∃ m, IsUnpolarizedCoherentEq ε T m₀ m) ∧
          ∀ m ∈ Ioo 0 ε, consistencyGap m ε T m₀ ≠ 0) ∧
      ((∃! m, IsUnpolarizedCoherentEq ε (tc2 ε m₀) m₀ m) ∧
        ∀ m, IsUnpolarizedCoherentEq ε (tc2 ε m₀) m₀ m → m ∈ Ioo 0 ε) ∧
      (∀ T, tc2 ε m₀ < T →
        ∃ m₁ m₂, 0 < m₁ ∧ m₁ < m₂ ∧ m₂ < ε ∧
          ∀ m, IsUnpolarizedCoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂) := by
  have hm₀0 : 0 < m₀ := lt_of_lt_of_le hε0 hεm
  obtain ⟨hTc_pos, hTc_tan, hTc_uniq⟩ := tc2_spec_of_le_m₀ hε0 hε1 hεm hm₀1
  have hM_nz : ∀ T > 0, T ≠ tc2 ε m₀ → unpolMinGap ε T m₀ ≠ 0 := by
    intro T hT hne hz
    exact hne (hTc_uniq T hT ((unpolMinGap_eq_zero_iff_tangent hε0 hT hm₀0.le
      (consistencyGap_zero_pos hε0.le hT.le hm₀0)
      (consistencyGap_right_pos_of_le_m₀ hε0 hε1 hεm hm₀1 hT)).mp hz))
  obtain ⟨mc, hmc, hgc, hdc⟩ := isTangentToZeroOn_iff.mp hTc_tan
  obtain ⟨⟨δ, hδ0, hpos_l⟩, _⟩ := minGap_sign_near_tangent_gt_half hε0 hTc_pos hm₀0.le hmc hgc hdc
    (appendix_claim_r_gt_half hε0 hεm hm₀1 hTc_pos hmc hgc)
  refine ⟨hTc_pos, hTc_tan, ?_, ?_, ?_⟩
  · intro T hT hT_lt
    set T₀ : ℝ := max (T / 2) (tc2 ε m₀ - δ / 2)
    have hT₀_pos : 0 < T₀ := lt_max_of_lt_left (by positivity)
    have hT₀_lt : T₀ < tc2 ε m₀ := max_lt (by linarith) (by linarith)
    have hM_T₀ : 0 < unpolMinGap ε T₀ m₀ := by
      by_cases hcase : tc2 ε m₀ - δ < T / 2
      · exact hpos_l T₀ ⟨lt_of_lt_of_le hcase (le_max_left _ _), hT₀_lt⟩
      · exact hpos_l T₀ ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hT₀_lt⟩
    have hM_T : 0 < unpolMinGap ε T m₀ :=
      (unpolMinGap_same_sign hε0.le (le_min hT.le hT₀_pos.le) fun s hs ↦
        hM_nz s (lt_of_lt_of_le (lt_min hT hT₀_pos) hs.1)
          (lt_of_le_of_lt hs.2 (max_lt hT_lt hT₀_lt)).ne).1 hM_T₀
    obtain ⟨hno, hne_icc⟩ := unpolCoherent_of_minGap_pos hε0 hT hM_T
    exact ⟨hno, fun m hm ↦ hne_icc m (Ioo_subset_Icc_self hm)⟩
  · exact unpolCoherent_of_minGap_zero hε0 hTc_pos hm₀0.le
      (consistencyGap_zero_pos hε0.le hTc_pos.le hm₀0)
      (consistencyGap_right_pos_of_le_m₀ hε0 hε1 hεm hm₀1 hTc_pos)
      ((unpolMinGap_eq_zero_iff_tangent hε0 hTc_pos hm₀0.le
        (consistencyGap_zero_pos hε0.le hTc_pos.le hm₀0)
        (consistencyGap_right_pos_of_le_m₀ hε0 hε1 hεm hm₀1 hTc_pos)).mpr hTc_tan)
  · intro T hT_gt
    have hT_pos : 0 < T := lt_trans hTc_pos hT_gt
    obtain ⟨Tp, hTp_gt, hM_Tp⟩ := exists_unpolMinGap_neg_gt (m₀ := m₀) hε0 T
    have hTp_gt_Tc : tc2 ε m₀ < Tp := lt_trans hT_gt (lt_of_le_of_lt (le_max_left _ _) hTp_gt)
    have hM_T : unpolMinGap ε T m₀ < 0 :=
      (unpolMinGap_same_sign hε0.le (le_min hT_pos.le (lt_trans hTc_pos hTp_gt_Tc).le) fun s hs ↦
        hM_nz s (lt_of_lt_of_le (lt_min hT_pos (lt_trans hTc_pos hTp_gt_Tc)) hs.1)
          (lt_of_lt_of_le (lt_min hT_gt hTp_gt_Tc) hs.1).ne').2 hM_Tp
    exact unpolCoherent_of_minGap_neg hε0 hT_pos hm₀0.le
      (consistencyGap_zero_pos hε0.le hT_pos.le hm₀0)
      (consistencyGap_right_pos_of_le_m₀ hε0 hε1 hεm hm₀1 hT_pos) hM_T

/-! ### Long-horizon coherent case (iii): $m_0 < \epsilon < (1 + m_0) / 2$ and zero-bias regimes -/

private lemma unpolMinGap_tStar_neg_of_gt_epsStar2 {ε m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hε_lo : epsStar2 m₀ < ε) (hε_hi : ε < (1 + m₀) / 2) :
    unpolMinGap ε (tStar ε m₀) m₀ < 0 := by
  have hm₀_ε : m₀ < ε := lt_trans (epsStar2_mem_Ioo hm₀0 hm₀1).1 hε_lo
  have hε0 : 0 < ε := lt_trans hm₀0 hm₀_ε
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε0 hm₀_ε hε_hi
  obtain ⟨m₁, hm₁, huniq, _⟩ :=
    prop_unpolarizedCoherent_case_iii_eq_tStar_gt_epsStar2 hm₀0 hm₀1 hε_lo hε_hi
  have hz₁ : consistencyGap m₁ ε (tStar ε m₀) m₀ = 0 := (huniq m₁ hm₁).mpr rfl
  have hself := consistencyGap_self_tStar hε0 hm₀_ε hε_hi
  set mp : ℝ := (m₁ + ε) / 2
  have hcx := (strictConvexOn_consistencyGap_Icc hε0 hTs_pos hm₀0.le).2
    ⟨hm₁.1.le, hm₁.2.le⟩ ⟨hε0.le, le_rfl⟩ hm₁.2.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * m₁ + (1 / 2 : ℝ) * ε = mp by simp [mp]; ring,
    hz₁, hself, mul_zero, add_zero] at hcx
  obtain ⟨_, _, _, hle⟩ := unpolMinGap_attained (m₀ := m₀) hε0.le hTs_pos.le
  exact lt_of_le_of_lt (hle mp ⟨by simp only [mp]; linarith [hm₁.1],
    by simp only [mp]; linarith [hm₁.2]⟩) hcx

/-- Coherent long-horizon classification at the critical threshold $\epsilon =
\epsilon_*^{(3)}(m_0)$ for $0 < m_0 < 1$: $T^*(\epsilon_*^{(3)}(m_0), m_0) < 1 / (2
\epsilon_*^{(3)}(m_0))$, a unique equilibrium exists at $T = 1 / (2\epsilon_*^{(3)}(m_0))$, and
exact two equilibria exist for every $T > T^*(\epsilon_*^{(3)}(m_0), m_0)$ with $T \ne 1 /
(2\epsilon_*^{(3)}(m_0))$. -/
theorem prop_unpolarizedCoherent_case_iii_c_crit {m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1) :
    let ε₃ := epsStar3 m₀
    tStar ε₃ m₀ < 1 / (2 * ε₃) ∧
      IsTangentToZeroOn (fun m ↦ consistencyGap m ε₃ (1 / (2 * ε₃)) m₀) (Ioo 0 ε₃) ∧
      ((∃! m, IsUnpolarizedCoherentEq ε₃ (1 / (2 * ε₃)) m₀ m) ∧
        ∀ m, IsUnpolarizedCoherentEq ε₃ (1 / (2 * ε₃)) m₀ m → m ∈ Ioo 0 ε₃) ∧
      ∀ T, tStar ε₃ m₀ < T → T ≠ 1 / (2 * ε₃) →
        ∃ m₁ m₂, 0 < m₁ ∧ m₁ < m₂ ∧ m₂ < ε₃ ∧
          ∀ m, IsUnpolarizedCoherentEq ε₃ T m₀ m ↔ m = m₁ ∨ m = m₂ := by
  set ε₃ : ℝ := epsStar3 m₀
  obtain ⟨hm₀_e2, he2_e3, he3_mid⟩ := epsStar2_lt_epsStar3 hm₀0 hm₀1
  have hm₀_e3 : m₀ < ε₃ := lt_trans hm₀_e2 he2_e3
  have hε₃0 : 0 < ε₃ := lt_trans hm₀0 hm₀_e3
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε₃0 hm₀_e3 he3_mid
  obtain ⟨⟨m₃, T₃⟩, ⟨hm₃, hT₃, hg₃, hd₃⟩, hp_uniq⟩ := lemma_tec_crit hm₀0 hm₀1
  dsimp only at hm₃ hT₃ hg₃ hd₃
  have hTs_lt_T₃ : tStar ε₃ m₀ < T₃ :=
    tStar_lt_of_consistencyGap_tangent hε₃0 he3_mid hm₀0.le hm₀1.le hm₃ hT₃ hg₃ hd₃
  have hM_nz : ∀ T > tStar ε₃ m₀, T ≠ T₃ → unpolMinGap ε₃ T m₀ ≠ 0 := by
    intro T hT_gt hne hz
    have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
    obtain ⟨mc, hmc, hgc, hdc⟩ := isTangentToZeroOn_iff.mp
      ((unpolMinGap_eq_zero_iff_tangent hε₃0 hT_pos hm₀0.le
        (consistencyGap_zero_pos hε₃0.le hT_pos.le hm₀0)
        (((consistencyGap_self_sign_iff hε₃0 hm₀_e3 he3_mid hT_pos).2.2).mpr hT_gt)).mp hz)
    have hp_eq := hp_uniq (mc, T) ⟨hmc, hT_pos, hgc, hdc⟩
    exact hne (congrArg Prod.snd hp_eq)
  have hM_Ts_neg : unpolMinGap ε₃ (tStar ε₃ m₀) m₀ < 0 :=
    unpolMinGap_tStar_neg_of_gt_epsStar2 hm₀0 hm₀1 he2_e3 he3_mid
  have hM_lt_neg : ∀ T ∈ Ioo (tStar ε₃ m₀) T₃, unpolMinGap ε₃ T m₀ < 0 := by
    intro T hT
    refine (unpolMinGap_same_sign hε₃0.le (by rw [min_eq_right hT.1.le]; exact hTs_pos.le)
      fun s hs ↦ ?_).2 hM_Ts_neg
    rw [min_eq_right hT.1.le, max_eq_left hT.1.le] at hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact hM_Ts_neg.ne
    · exact hM_nz s hgt (lt_of_le_of_lt hs.2 hT.2).ne
  have hM_gt_neg : ∀ T > T₃, unpolMinGap ε₃ T m₀ < 0 := by
    intro T hT_gt
    obtain ⟨Tp, hTp_gt, hM_Tp⟩ := exists_unpolMinGap_neg_gt (m₀ := m₀) hε₃0 T
    have hTp_gt3 : T₃ < Tp := lt_trans hT_gt (lt_of_le_of_lt (le_max_left _ _) hTp_gt)
    exact (unpolMinGap_same_sign hε₃0.le
      (le_min (lt_trans hT₃ hT_gt).le (lt_trans hT₃ hTp_gt3).le) fun s hs ↦
      hM_nz s (lt_of_lt_of_le (lt_min (lt_trans hTs_lt_T₃ hT_gt) (lt_trans hTs_lt_T₃ hTp_gt3))
        hs.1) (lt_of_lt_of_le (lt_min hT_gt hTp_gt3) hs.1).ne').2 hM_Tp
  have hT₃_eq : T₃ = 1 / (2 * ε₃) := by
    rcases lt_trichotomy (ε₃ * T₃) (1 / 2) with hlt | heq | hgt
    · obtain ⟨δ, hδ0, hpos⟩ := minGap_pos_right_of_r_lt_half hε₃0 hT₃ hm₀0.le hm₃ hg₃ hd₃ hlt
      linarith [hpos (T₃ + δ / 2) ⟨by linarith, by linarith⟩,
        hM_gt_neg (T₃ + δ / 2) (by linarith)]
    · field_simp [hε₃0.ne']; linarith
    · obtain ⟨⟨δ, hδ0, hpos⟩, _⟩ :=
        minGap_sign_near_tangent_gt_half hε₃0 hT₃ hm₀0.le hm₃ hg₃ hd₃ hgt
      set T' : ℝ := max ((tStar ε₃ m₀ + T₃) / 2) (T₃ - δ / 2)
      have hT'_in1 : T' ∈ Ioo (tStar ε₃ m₀) T₃ :=
        ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
      have hT'_in2 : T' ∈ Ioo (T₃ - δ) T₃ :=
        ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hT'_in1.2⟩
      linarith [hpos T' hT'_in2, hM_lt_neg T' hT'_in1]
  have htan₃ : IsTangentToZeroOn (fun m ↦ consistencyGap m ε₃ (1 / (2 * ε₃)) m₀) (Ioo 0 ε₃) :=
    isTangentToZeroOn_iff.mpr ⟨m₃, hm₃, hT₃_eq ▸ hg₃, hT₃_eq ▸ hd₃⟩
  have hT₃_pos : 0 < 1 / (2 * ε₃) := hT₃_eq ▸ hT₃
  refine ⟨hT₃_eq ▸ hTs_lt_T₃, htan₃,
    unpolCoherent_of_minGap_zero hε₃0 hT₃_pos hm₀0.le
      (consistencyGap_zero_pos hε₃0.le hT₃_pos.le hm₀0)
      (((consistencyGap_self_sign_iff hε₃0 hm₀_e3 he3_mid hT₃_pos).2.2).mpr (hT₃_eq ▸ hTs_lt_T₃))
      ((unpolMinGap_eq_zero_iff_tangent hε₃0 hT₃_pos hm₀0.le
        (consistencyGap_zero_pos hε₃0.le hT₃_pos.le hm₀0)
        (((consistencyGap_self_sign_iff hε₃0 hm₀_e3 he3_mid hT₃_pos).2.2).mpr
          (hT₃_eq ▸ hTs_lt_T₃))).mpr htan₃), ?_⟩
  intro T hT_gt hT_ne
  have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
  have hM_neg : unpolMinGap ε₃ T m₀ < 0 := by
    rcases lt_or_gt_of_ne (hT₃_eq.symm ▸ hT_ne) with hlt | hgt
    · exact hM_lt_neg T ⟨hT_gt, hlt⟩
    · exact hM_gt_neg T hgt
  exact unpolCoherent_of_minGap_neg hε₃0 hT_pos hm₀0.le
    (consistencyGap_zero_pos hε₃0.le hT_pos.le hm₀0)
    (((consistencyGap_self_sign_iff hε₃0 hm₀_e3 he3_mid hT_pos).2.2).mpr hT_gt) hM_neg

private lemma unpolMinGap_quarter_pos_of_lt_epsStar3 {m₀ ε : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hε_lo : m₀ < ε) (hε_hi : ε < epsStar3 m₀) :
    tStar ε m₀ < 1 / (2 * ε) ∧ 0 < unpolMinGap ε (1 / (2 * ε)) m₀ := by
  set ε₃ : ℝ := epsStar3 m₀
  obtain ⟨hm₀_e2, he2_e3, he3_mid⟩ := epsStar2_lt_epsStar3 hm₀0 hm₀1
  have hm₀_e3 : m₀ < ε₃ := lt_trans hm₀_e2 he2_e3
  have hε₃0 : 0 < ε₃ := lt_trans hm₀0 hm₀_e3
  have hε0 : 0 < ε := lt_trans hm₀0 hε_lo
  have hε_mid : ε < (1 + m₀) / 2 := lt_trans hε_hi he3_mid
  obtain ⟨hTs3, htan3, _, _⟩ := prop_unpolarizedCoherent_case_iii_c_crit hm₀0 hm₀1
  have hT3_pos : 0 < 1 / (2 * ε₃) := by positivity
  have hM3_zero : unpolMinGap ε₃ (1 / (2 * ε₃)) m₀ = 0 :=
    (unpolMinGap_eq_zero_iff_tangent hε₃0 hT3_pos hm₀0.le
      (consistencyGap_zero_pos hε₃0.le hT3_pos.le hm₀0)
      (((consistencyGap_self_sign_iff hε₃0 hm₀_e3 he3_mid hT3_pos).2.2).mpr hTs3)).mpr htan3
  obtain ⟨_, _, _, hle3⟩ := unpolMinGap_attained (m₀ := m₀) hε₃0.le hT3_pos.le
  have hT_pos : 0 < 1 / (2 * ε) := by positivity
  have hr_eq : ε * (1 / (2 * ε)) = 1 / 2 := by field_simp [hε0.ne']
  have hr3_eq : ε₃ * (1 / (2 * ε₃)) = 1 / 2 := by field_simp [hε₃0.ne']
  have hpos_all : ∀ m ∈ Icc 0 ε, 0 < consistencyGap m ε (1 / (2 * ε)) m₀ := by
    intro m hm
    rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
    · exact consistencyGap_zero_pos hε0.le hT_pos.le hm₀0
    · set u : ℝ := m / ε
      have hu : u ∈ Icc 0 1 := ⟨(div_pos hm_pos hε0).le, (div_le_one hε0).mpr hm.2⟩
      have hm_eq : m = ε * u := (mul_div_cancel₀ m hε0.ne').symm
      have hf3_nn : 0 ≤ consistencyGap (ε₃ * u) ε₃ (1 / (2 * ε₃)) m₀ :=
        hM3_zero ▸ hle3 (ε₃ * u) ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      rw [consistencyGap_mul_eq_unpolarizedPolyU hε₃0 hT3_pos.le hu, hr3_eq] at hf3_nn
      have hd_pos : 0 < ((1 + 1 / 2) ^ 2 - (1 / 2) ^ 2 * u ^ 2) ^ 2 := by
        have : 0 < (1 + 1 / 2 : ℝ) ^ 2 - (1 / 2) ^ 2 * u ^ 2 := by nlinarith [hu.1, hu.2]
        positivity
      have hU3_nn : 0 ≤ unpolarizedPolyU u ε₃ (1 / 2) m₀ := by
        have hmul := mul_nonneg hf3_nn hd_pos.le
        rwa [div_mul_cancel₀ _ hd_pos.ne'] at hmul
      have hU_diff : unpolarizedPolyU u ε (1 / 2) m₀ = unpolarizedPolyU u ε₃ (1 / 2) m₀ +
          (ε₃ - ε) * u * ((1 + 1 / 2) ^ 2 - (1 / 2) ^ 2 * u ^ 2) ^ 2 := by
        rw [unpolarizedPolyU_apply, unpolarizedPolyU_apply]; ring
      have hU_pos : 0 < unpolarizedPolyU u ε (1 / 2) m₀ := by
        rw [hU_diff]
        have : 0 < u := div_pos hm_pos hε0
        have : 0 < ε₃ - ε := sub_pos.mpr hε_hi
        exact add_pos_of_nonneg_of_pos hU3_nn (by positivity)
      rw [hm_eq, consistencyGap_mul_eq_unpolarizedPolyU hε0 hT_pos.le hu, hr_eq]
      exact div_pos hU_pos hd_pos
  obtain ⟨mc, hmc, heq, _⟩ := unpolMinGap_attained (m₀ := m₀) hε0.le hT_pos.le
  have hM_pos : 0 < unpolMinGap ε (1 / (2 * ε)) m₀ := heq ▸ hpos_all mc hmc
  have hTs_lt : tStar ε m₀ < 1 / (2 * ε) :=
    ((consistencyGap_self_sign_iff hε0 hε_lo hε_mid hT_pos).2.2).mp
      (hpos_all ε ⟨hε0.le, le_rfl⟩)
  exact ⟨hTs_lt, hM_pos⟩

/-- Specification of $T_c^{(2)}(\epsilon, m_0)$ in coherent subcase (iii)(a) ($0 < m_0 < 1$,
$m_0 < \epsilon \le \epsilon_*^{(2)}(m_0)$). -/
theorem tc2_spec_case_iii_a {ε m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1) (hε_lo : m₀ < ε)
    (hε_hi : ε ≤ epsStar2 m₀) :
    tStar ε m₀ < tc2 ε m₀ ∧
      IsTangentToZeroOn (fun m ↦ consistencyGap m ε (tc2 ε m₀) m₀) (Ioo 0 ε) ∧
      ∀ T > 0, IsTangentToZeroOn (fun m ↦ consistencyGap m ε T m₀) (Ioo 0 ε) →
        T = tc2 ε m₀ := by
  have hnot1 : ¬(0 < ε ∧ ε < 1 ∧ ε ≤ m₀ ∧ m₀ ≤ 1) := fun h ↦ by linarith [h.2.2.1]
  have h2 : 0 < m₀ ∧ m₀ < 1 ∧ m₀ < ε ∧ ε ≤ epsStar2 m₀ := ⟨hm₀0, hm₀1, hε_lo, hε_hi⟩
  simp only [tc2, dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true h2)]
  set p := Classical.choose (lemma_tec_a hm₀0 hm₀1 hε_lo hε_hi).exists
  have hp_spec := Classical.choose_spec (lemma_tec_a hm₀0 hm₀1 hε_lo hε_hi).exists
  have hε0 : 0 < ε := lt_trans hm₀0 hε_lo
  have hε_mid : ε < (1 + m₀) / 2 := lt_of_le_of_lt hε_hi (epsStar2_mem_Ioo hm₀0 hm₀1).2
  refine ⟨tStar_lt_of_consistencyGap_tangent hε0 hε_mid hm₀0.le hm₀1.le hp_spec.1 hp_spec.2.1
      hp_spec.2.2.1 hp_spec.2.2.2,
    isTangentToZeroOn_iff.mpr ⟨p.1, hp_spec.1, hp_spec.2.2.1, hp_spec.2.2.2⟩, fun T hT htan ↦ ?_⟩
  obtain ⟨m', hm', hg', hd'⟩ := isTangentToZeroOn_iff.mp htan
  exact congrArg Prod.snd ((lemma_tec_a hm₀0 hm₀1 hε_lo hε_hi).unique (y₁ := (m', T)) (y₂ := p)
    ⟨hm', hT, hg', hd'⟩ hp_spec)

/-- Long-horizon classification in subcase (iii)(a) ($0 < m_0 < 1$,
$m_0 < \epsilon \le \epsilon_*^{(2)}(m_0)$): zero equilibria on $(T^*(\epsilon, m_0),
T_c^{(2)}(\epsilon, m_0))$, a unique equilibrium at $T = T_c^{(2)}(\epsilon, m_0)$, and exact two
equilibria for $T > T_c^{(2)}(\epsilon, m_0)$. -/
theorem prop_unpolarizedCoherent_case_iii_a {ε m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hε_lo : m₀ < ε) (hε_hi : ε ≤ epsStar2 m₀) :
    tStar ε m₀ < tc2 ε m₀ ∧
      IsTangentToZeroOn (fun m ↦ consistencyGap m ε (tc2 ε m₀) m₀) (Ioo 0 ε) ∧
      (∀ T, tStar ε m₀ < T → T < tc2 ε m₀ → ¬ ∃ m, IsUnpolarizedCoherentEq ε T m₀ m) ∧
      ((∃! m, IsUnpolarizedCoherentEq ε (tc2 ε m₀) m₀ m) ∧
        ∀ m, IsUnpolarizedCoherentEq ε (tc2 ε m₀) m₀ m → m ∈ Ioo 0 ε) ∧
      (∀ T, tc2 ε m₀ < T →
        ∃ m₁ m₂, 0 < m₁ ∧ m₁ < m₂ ∧ m₂ < ε ∧
          ∀ m, IsUnpolarizedCoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂) := by
  have hε0 : 0 < ε := lt_trans hm₀0 hε_lo
  obtain ⟨hm₀_e2, he2_e3, he3_mid⟩ := epsStar2_lt_epsStar3 hm₀0 hm₀1
  have hε_mid : ε < (1 + m₀) / 2 := lt_of_le_of_lt hε_hi (lt_trans he2_e3 he3_mid)
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε0 hε_lo hε_mid
  obtain ⟨hTs_lt_Tc, hTc_tan, hTc_uniq⟩ := tc2_spec_case_iii_a hm₀0 hm₀1 hε_lo hε_hi
  have hTc_pos : 0 < tc2 ε m₀ := lt_trans hTs_pos hTs_lt_Tc
  have hM_nz : ∀ T > tStar ε m₀, T ≠ tc2 ε m₀ → unpolMinGap ε T m₀ ≠ 0 := by
    intro T hT_gt hne hz
    have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
    exact hne (hTc_uniq T hT_pos ((unpolMinGap_eq_zero_iff_tangent hε0 hT_pos hm₀0.le
      (consistencyGap_zero_pos hε0.le hT_pos.le hm₀0)
      (((consistencyGap_self_sign_iff hε0 hε_lo hε_mid hT_pos).2.2).mpr hT_gt)).mp hz))
  have hM_gt_neg : ∀ T > tc2 ε m₀, unpolMinGap ε T m₀ < 0 := by
    intro T hT_gt
    obtain ⟨Tp, hTp_gt, hM_Tp⟩ := exists_unpolMinGap_neg_gt (m₀ := m₀) hε0 T
    have hTp_gt_Tc : tc2 ε m₀ < Tp := lt_trans hT_gt (lt_of_le_of_lt (le_max_left _ _) hTp_gt)
    exact (unpolMinGap_same_sign hε0.le
      (le_min (lt_trans hTc_pos hT_gt).le (lt_trans hTc_pos hTp_gt_Tc).le) fun s hs ↦
      hM_nz s (lt_of_lt_of_le (lt_min (lt_trans hTs_lt_Tc hT_gt) (lt_trans hTs_lt_Tc hTp_gt_Tc))
        hs.1) (lt_of_lt_of_le (lt_min hT_gt hTp_gt_Tc) hs.1).ne').2 hM_Tp
  obtain ⟨hTs_lt_q, hM_q_pos⟩ := unpolMinGap_quarter_pos_of_lt_epsStar3 hm₀0 hm₀1 hε_lo
    (lt_of_le_of_lt hε_hi he2_e3)
  have hq_lt_Tc : 1 / (2 * ε) < tc2 ε m₀ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have hz := (unpolMinGap_eq_zero_iff_tangent hε0 hTc_pos hm₀0.le
        (consistencyGap_zero_pos hε0.le hTc_pos.le hm₀0)
        (((consistencyGap_self_sign_iff hε0 hε_lo hε_mid hTc_pos).2.2).mpr hTs_lt_Tc)).mpr hTc_tan
      rw [heq] at hz; linarith
    · linarith [hM_gt_neg (1 / (2 * ε)) hgt]
  refine ⟨hTs_lt_Tc, hTc_tan, ?_,
    unpolCoherent_of_minGap_zero hε0 hTc_pos hm₀0.le
      (consistencyGap_zero_pos hε0.le hTc_pos.le hm₀0)
      (((consistencyGap_self_sign_iff hε0 hε_lo hε_mid hTc_pos).2.2).mpr hTs_lt_Tc)
      ((unpolMinGap_eq_zero_iff_tangent hε0 hTc_pos hm₀0.le
        (consistencyGap_zero_pos hε0.le hTc_pos.le hm₀0)
        (((consistencyGap_self_sign_iff hε0 hε_lo hε_mid hTc_pos).2.2).mpr hTs_lt_Tc)).mpr
        hTc_tan),
    fun T hT_gt ↦ unpolCoherent_of_minGap_neg hε0 (lt_trans hTc_pos hT_gt) hm₀0.le
      (consistencyGap_zero_pos hε0.le (lt_trans hTc_pos hT_gt).le hm₀0)
      (((consistencyGap_self_sign_iff hε0 hε_lo hε_mid (lt_trans hTc_pos hT_gt)).2.2).mpr
        (lt_trans hTs_lt_Tc hT_gt)) (hM_gt_neg T hT_gt)⟩
  intro T hT_gt hT_lt
  have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
  have hM_T : 0 < unpolMinGap ε T m₀ :=
    (unpolMinGap_same_sign hε0.le (le_min hT_pos.le (by positivity)) fun s hs ↦
      hM_nz s (lt_of_lt_of_le (lt_min hT_gt hTs_lt_q) hs.1)
        (lt_of_le_of_lt hs.2 (max_lt hT_lt hq_lt_Tc)).ne).1 hM_q_pos
  exact (unpolCoherent_of_minGap_pos hε0 hT_pos hM_T).1

/-- Specification of $T_c^{(2)}(\epsilon, m_0) < T_c^{(3)}(\epsilon, m_0)$ in coherent subcase
(iii)(b) ($0 < m_0 < 1$, $\epsilon_*^{(2)}(m_0) < \epsilon < \epsilon_*^{(3)}(m_0)$). -/
theorem tc2_tc3_spec_case_iii_b {ε m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hε_lo : epsStar2 m₀ < ε) (hε_hi : ε < epsStar3 m₀) :
    tStar ε m₀ < tc2 ε m₀ ∧ tc2 ε m₀ < tc3 ε m₀ ∧
      IsTangentToZeroOn (fun m ↦ consistencyGap m ε (tc2 ε m₀) m₀) (Ioo 0 ε) ∧
      IsTangentToZeroOn (fun m ↦ consistencyGap m ε (tc3 ε m₀) m₀) (Ioo 0 ε) ∧
      ∀ T > 0, IsTangentToZeroOn (fun m ↦ consistencyGap m ε T m₀) (Ioo 0 ε) →
        T = tc2 ε m₀ ∨ T = tc3 ε m₀ := by
  have hm₀_e2 := (epsStar2_mem_Ioo hm₀0 hm₀1).1
  have hnot1 : ¬(0 < ε ∧ ε < 1 ∧ ε ≤ m₀ ∧ m₀ ≤ 1) := fun h ↦ by linarith [h.2.2.1]
  have hnot2 : ¬(0 < m₀ ∧ m₀ < 1 ∧ m₀ < ε ∧ ε ≤ epsStar2 m₀) := fun h ↦ by linarith [h.2.2.2]
  have h3 : 0 < m₀ ∧ m₀ < 1 ∧ epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ := ⟨hm₀0, hm₀1, hε_lo, hε_hi⟩
  simp only [tc2, tc3, dite_eq_right_of_eq_false (eq_false hnot1),
    dite_eq_right_of_eq_false (eq_false hnot2), dite_eq_left_of_eq_true (eq_true h3)]
  have hspec := Classical.choose_spec (Classical.choose_spec (lemma_tec_b hm₀0 hm₀1 hε_lo hε_hi))
  obtain ⟨hm₂, hm₃, hTs_lt, h23, ⟨hg₂, hd₂⟩, ⟨hg₃, hd₃⟩, honly⟩ := hspec
  refine ⟨hTs_lt, h23, isTangentToZeroOn_iff.mpr ⟨_, hm₂, hg₂, hd₂⟩,
    isTangentToZeroOn_iff.mpr ⟨_, hm₃, hg₃, hd₃⟩, fun T hT htan ↦ ?_⟩
  obtain ⟨m, hm, hg, hd⟩ := isTangentToZeroOn_iff.mp htan
  rcases honly (m, T) hm hT hg hd with hp2 | hp3
  · exact Or.inl (congrArg Prod.snd hp2)
  · exact Or.inr (congrArg Prod.snd hp3)

/-- Long-horizon classification in subcase (iii)(b) ($0 < m_0 < 1$,
$\epsilon_*^{(2)}(m_0) < \epsilon < \epsilon_*^{(3)}(m_0)$): two equilibria on
$(T^*(\epsilon, m_0), T_c^{(2)}(\epsilon, m_0))$, a unique equilibrium at $T =
T_c^{(2)}(\epsilon, m_0)$, zero equilibria on $(T_c^{(2)}(\epsilon, m_0),
T_c^{(3)}(\epsilon, m_0))$, a unique equilibrium at $T = T_c^{(3)}(\epsilon, m_0)$, and two
equilibria for $T > T_c^{(3)}(\epsilon, m_0)$. -/
theorem prop_unpolarizedCoherent_case_iii_b {ε m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hε_lo : epsStar2 m₀ < ε) (hε_hi : ε < epsStar3 m₀) :
    tStar ε m₀ < tc2 ε m₀ ∧ tc2 ε m₀ < tc3 ε m₀ ∧
      IsTangentToZeroOn (fun m ↦ consistencyGap m ε (tc2 ε m₀) m₀) (Ioo 0 ε) ∧
      IsTangentToZeroOn (fun m ↦ consistencyGap m ε (tc3 ε m₀) m₀) (Ioo 0 ε) ∧
      (∀ T, tStar ε m₀ < T → T < tc2 ε m₀ →
        ∃ m₁ m₂, 0 < m₁ ∧ m₁ < m₂ ∧ m₂ < ε ∧
          ∀ m, IsUnpolarizedCoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂) ∧
      ((∃! m, IsUnpolarizedCoherentEq ε (tc2 ε m₀) m₀ m) ∧
        ∀ m, IsUnpolarizedCoherentEq ε (tc2 ε m₀) m₀ m → m ∈ Ioo 0 ε) ∧
      (∀ T, tc2 ε m₀ < T → T < tc3 ε m₀ → ¬ ∃ m, IsUnpolarizedCoherentEq ε T m₀ m) ∧
      ((∃! m, IsUnpolarizedCoherentEq ε (tc3 ε m₀) m₀ m) ∧
        ∀ m, IsUnpolarizedCoherentEq ε (tc3 ε m₀) m₀ m → m ∈ Ioo 0 ε) ∧
      (∀ T, tc3 ε m₀ < T →
        ∃ m₁ m₂, 0 < m₁ ∧ m₁ < m₂ ∧ m₂ < ε ∧
          ∀ m, IsUnpolarizedCoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂) := by
  obtain ⟨hm₀_e2, he2_e3, he3_mid⟩ := epsStar2_lt_epsStar3 hm₀0 hm₀1
  have hm₀_ε : m₀ < ε := lt_trans hm₀_e2 hε_lo
  have hε0 : 0 < ε := lt_trans hm₀0 hm₀_ε
  have hε_mid : ε < (1 + m₀) / 2 := lt_trans hε_hi he3_mid
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε0 hm₀_ε hε_mid
  obtain ⟨hTs_lt2, h2_lt3, htan2, htan3, honly⟩ :=
    tc2_tc3_spec_case_iii_b hm₀0 hm₀1 hε_lo hε_hi
  have hTc2_pos : 0 < tc2 ε m₀ := lt_trans hTs_pos hTs_lt2
  have hTc3_pos : 0 < tc3 ε m₀ := lt_trans hTc2_pos h2_lt3
  have hM_nz : ∀ T > tStar ε m₀, T ≠ tc2 ε m₀ → T ≠ tc3 ε m₀ → unpolMinGap ε T m₀ ≠ 0 := by
    intro T hT_gt hne2 hne3 hz
    have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
    rcases honly T hT_pos ((unpolMinGap_eq_zero_iff_tangent hε0 hT_pos hm₀0.le
      (consistencyGap_zero_pos hε0.le hT_pos.le hm₀0)
      (((consistencyGap_self_sign_iff hε0 hm₀_ε hε_mid hT_pos).2.2).mpr hT_gt)).mp hz) with
      h | h <;> contradiction
  have hM_Ts_neg : unpolMinGap ε (tStar ε m₀) m₀ < 0 :=
    unpolMinGap_tStar_neg_of_gt_epsStar2 hm₀0 hm₀1 hε_lo hε_mid
  have hM_lt2_neg : ∀ T ∈ Ioo (tStar ε m₀) (tc2 ε m₀), unpolMinGap ε T m₀ < 0 := by
    intro T hT
    refine (unpolMinGap_same_sign hε0.le (by rw [min_eq_right hT.1.le]; exact hTs_pos.le)
      fun s hs ↦ ?_).2 hM_Ts_neg
    rw [min_eq_right hT.1.le, max_eq_left hT.1.le] at hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact hM_Ts_neg.ne
    · exact hM_nz s hgt (lt_of_le_of_lt hs.2 hT.2).ne
        (lt_trans (lt_of_le_of_lt hs.2 hT.2) h2_lt3).ne
  have hM_gt3_neg : ∀ T > tc3 ε m₀, unpolMinGap ε T m₀ < 0 := by
    intro T hT_gt
    obtain ⟨Tp, hTp_gt, hM_Tp⟩ := exists_unpolMinGap_neg_gt (m₀ := m₀) hε0 T
    have hTp_gt3 : tc3 ε m₀ < Tp := lt_trans hT_gt (lt_of_le_of_lt (le_max_left _ _) hTp_gt)
    exact (unpolMinGap_same_sign hε0.le
      (le_min (lt_trans hTc3_pos hT_gt).le (lt_trans hTc3_pos hTp_gt3).le) fun s hs ↦ by
      have hs_gt3 : tc3 ε m₀ < s := lt_of_lt_of_le (lt_min hT_gt hTp_gt3) hs.1
      exact hM_nz s (lt_trans (lt_trans hTs_lt2 h2_lt3) hs_gt3) (lt_trans h2_lt3 hs_gt3).ne'
        hs_gt3.ne').2 hM_Tp
  obtain ⟨hTs_lt_q, hM_q_pos⟩ :=
    unpolMinGap_quarter_pos_of_lt_epsStar3 hm₀0 hm₀1 hm₀_ε hε_hi
  have hM2_zero : unpolMinGap ε (tc2 ε m₀) m₀ = 0 :=
    (unpolMinGap_eq_zero_iff_tangent hε0 hTc2_pos hm₀0.le
      (consistencyGap_zero_pos hε0.le hTc2_pos.le hm₀0)
      (((consistencyGap_self_sign_iff hε0 hm₀_ε hε_mid hTc2_pos).2.2).mpr hTs_lt2)).mpr htan2
  have hM3_zero : unpolMinGap ε (tc3 ε m₀) m₀ = 0 :=
    (unpolMinGap_eq_zero_iff_tangent hε0 hTc3_pos hm₀0.le
      (consistencyGap_zero_pos hε0.le hTc3_pos.le hm₀0)
      (((consistencyGap_self_sign_iff hε0 hm₀_ε hε_mid hTc3_pos).2.2).mpr
        (lt_trans hTs_lt2 h2_lt3))).mpr htan3
  have hq_in : 1 / (2 * ε) ∈ Ioo (tc2 ε m₀) (tc3 ε m₀) := by
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hM_q_pos; linarith
      · linarith [hM_lt2_neg (1 / (2 * ε)) ⟨hTs_lt_q, hlt⟩]
    · by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq] at hM_q_pos; linarith
      · linarith [hM_gt3_neg (1 / (2 * ε)) hgt]
  refine ⟨hTs_lt2, h2_lt3, htan2, htan3,
    fun T hT_gt hT_lt ↦ unpolCoherent_of_minGap_neg hε0 (lt_trans hTs_pos hT_gt) hm₀0.le
      (consistencyGap_zero_pos hε0.le (lt_trans hTs_pos hT_gt).le hm₀0)
      (((consistencyGap_self_sign_iff hε0 hm₀_ε hε_mid (lt_trans hTs_pos hT_gt)).2.2).mpr hT_gt)
      (hM_lt2_neg T ⟨hT_gt, hT_lt⟩),
    unpolCoherent_of_minGap_zero hε0 hTc2_pos hm₀0.le
      (consistencyGap_zero_pos hε0.le hTc2_pos.le hm₀0)
      (((consistencyGap_self_sign_iff hε0 hm₀_ε hε_mid hTc2_pos).2.2).mpr hTs_lt2) hM2_zero,
    ?_,
    unpolCoherent_of_minGap_zero hε0 hTc3_pos hm₀0.le
      (consistencyGap_zero_pos hε0.le hTc3_pos.le hm₀0)
      (((consistencyGap_self_sign_iff hε0 hm₀_ε hε_mid hTc3_pos).2.2).mpr
        (lt_trans hTs_lt2 h2_lt3)) hM3_zero,
    fun T hT_gt ↦ unpolCoherent_of_minGap_neg hε0 (lt_trans hTc3_pos hT_gt) hm₀0.le
      (consistencyGap_zero_pos hε0.le (lt_trans hTc3_pos hT_gt).le hm₀0)
      (((consistencyGap_self_sign_iff hε0 hm₀_ε hε_mid (lt_trans hTc3_pos hT_gt)).2.2).mpr
        (lt_trans (lt_trans hTs_lt2 h2_lt3) hT_gt)) (hM_gt3_neg T hT_gt)⟩
  intro T hT_gt2 hT_lt3
  have hT_pos : 0 < T := lt_trans hTc2_pos hT_gt2
  have hM_T : 0 < unpolMinGap ε T m₀ :=
    (unpolMinGap_same_sign hε0.le (le_min hT_pos.le (by positivity)) fun s hs ↦ by
      have hs2 : tc2 ε m₀ < s := lt_of_lt_of_le (lt_min hT_gt2 hq_in.1) hs.1
      have hs3 : s < tc3 ε m₀ := lt_of_le_of_lt hs.2 (max_lt hT_lt3 hq_in.2)
      exact hM_nz s (lt_trans hTs_lt2 hs2) hs2.ne' hs3.ne).1 hM_q_pos
  exact (unpolCoherent_of_minGap_pos hε0 hT_pos hM_T).1

/-- Long-horizon classification in supercritical subcase (iii)(c) ($0 < m_0 < 1$,
$\epsilon_*^{(3)}(m_0) < \epsilon < (1 + m_0) / 2$): for every $T > T^*(\epsilon, m_0)$, there
exist exact two unpolarized coherent equilibria in $(0, \epsilon)$. -/
theorem prop_unpolarizedCoherent_case_iii_c_gt {ε m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hε_lo : epsStar3 m₀ < ε) (hε_hi : ε < (1 + m₀) / 2) :
    ∀ T > tStar ε m₀,
      ∃ m₁ m₂, 0 < m₁ ∧ m₁ < m₂ ∧ m₂ < ε ∧
        ∀ m, IsUnpolarizedCoherentEq ε T m₀ m ↔ m = m₁ ∨ m = m₂ := by
  obtain ⟨hm₀_e2, he2_e3, _⟩ := epsStar2_lt_epsStar3 hm₀0 hm₀1
  have hm₀_ε : m₀ < ε := lt_trans (lt_trans hm₀_e2 he2_e3) hε_lo
  have hε0 : 0 < ε := lt_trans hm₀0 hm₀_ε
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε0 hm₀_ε hε_hi
  intro T hT_gt
  have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
  obtain ⟨Tp, hTp_gt, hM_Tp⟩ := exists_unpolMinGap_neg_gt (m₀ := m₀) hε0 T
  have hTp_gt_Ts : tStar ε m₀ < Tp := lt_trans hT_gt (lt_of_le_of_lt (le_max_left _ _) hTp_gt)
  have hM_T : unpolMinGap ε T m₀ < 0 :=
    (unpolMinGap_same_sign hε0.le (le_min hT_pos.le (lt_trans hTs_pos hTp_gt_Ts).le) fun s hs ↦ by
      intro hz
      have hs_gt : tStar ε m₀ < s := lt_of_lt_of_le (lt_min hT_gt hTp_gt_Ts) hs.1
      have hs_pos : 0 < s := lt_trans hTs_pos hs_gt
      obtain ⟨mc, hmc, hgc, hdc⟩ := isTangentToZeroOn_iff.mp
        ((unpolMinGap_eq_zero_iff_tangent hε0 hs_pos hm₀0.le
          (consistencyGap_zero_pos hε0.le hs_pos.le hm₀0)
          (((consistencyGap_self_sign_iff hε0 hm₀_ε hε_hi hs_pos).2.2).mpr hs_gt)).mp hz)
      exact lemma_tec_c hm₀0 hm₀1 hε_lo hε_hi (mc, s) hmc hs_pos ⟨hgc, hdc⟩).2 hM_Tp
  exact unpolCoherent_of_minGap_neg hε0 hT_pos hm₀0.le
    (consistencyGap_zero_pos hε0.le hT_pos.le hm₀0)
    (((consistencyGap_self_sign_iff hε0 hm₀_ε hε_hi hT_pos).2.2).mpr hT_gt) hM_T

/-- Specification of $T_c^{(2)}(\epsilon, 0) < T_c^{(3)}(\epsilon, 0)$ in the zero-bias subcritical
regime $0 < \epsilon < \epsilon_*^{(3)}(0)$. -/
theorem tc2_tc3_spec_zero_m₀ {ε : ℝ} (hε0 : 0 < ε) (hsub : ε < epsStar3 0) :
    tStar ε 0 < tc2 ε 0 ∧ tc2 ε 0 < tc3 ε 0 ∧
      (unpolarizedAuxV ((ε * tc2 ε 0) ^ 2) ε 0 = 0 ∧
        deriv (fun m' ↦ consistencyGap m' ε (tc2 ε 0) 0) 0 = 0) ∧
      (unpolarizedAuxV ((ε * tc3 ε 0) ^ 2) ε 0 = 0 ∧
        deriv (fun m' ↦ consistencyGap m' ε (tc3 ε 0) 0) 0 = 0) ∧
      ∀ T > 0, (unpolarizedAuxV ((ε * T) ^ 2) ε 0 = 0 ∨
        deriv (fun m' ↦ consistencyGap m' ε T 0) 0 = 0) →
        T = tc2 ε 0 ∨ T = tc3 ε 0 := by
  have hnot1 : ¬(0 < ε ∧ ε < 1 ∧ ε ≤ 0 ∧ (0 : ℝ) ≤ 1) := fun h ↦ by linarith [h.1, h.2.2.1]
  have hnot2 : ¬((0 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ 0 < ε ∧ ε ≤ epsStar2 0) := fun h ↦ h.1.false
  have hnot3 : ¬((0 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ epsStar2 0 < ε ∧ ε < epsStar3 0) :=
    fun h ↦ h.1.false
  have h4 : (0 : ℝ) = 0 ∧ epsStar2 0 < ε ∧ ε < epsStar3 0 :=
    ⟨rfl, by rwa [epsStar2_zero], hsub⟩
  have htc2 : tc2 ε 0 = Classical.choose (lemma_tec_zero_m₀_subcrit h4.2.1 h4.2.2) := by
    rw [tc2, dite_eq_right_of_eq_false (eq_false hnot1),
      dite_eq_right_of_eq_false (eq_false hnot2), dite_eq_right_of_eq_false (eq_false hnot3),
      dite_eq_left_of_eq_true (eq_true h4)]
  have htc3 : tc3 ε 0 =
      Classical.choose (Classical.choose_spec (lemma_tec_zero_m₀_subcrit h4.2.1 h4.2.2)) := by
    rw [tc3, dite_eq_right_of_eq_false (eq_false hnot3), dite_eq_left_of_eq_true (eq_true h4)]
  rw [htc2, htc3]
  exact Classical.choose_spec (Classical.choose_spec (lemma_tec_zero_m₀_subcrit h4.2.1 h4.2.2))

/-- Zero-bias ($m_0 = 0$) long-horizon classification across subcritical ($0 < \epsilon < 8/27$),
critical ($\epsilon = 8/27$), and supercritical ($8/27 < \epsilon < 1/2$) regimes. -/
theorem prop_unpolarizedCoherent_zero_m₀_gt_tStar {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 2) :
    (ε < epsStar3 0 → tStar ε 0 < tc2 ε 0 ∧ tc2 ε 0 < tc3 ε 0 ∧
      (∀ T, tStar ε 0 < T → T < tc2 ε 0 → ∃! m, IsUnpolarizedCoherentEq ε T 0 m) ∧
      (∀ T, tc2 ε 0 ≤ T → T ≤ tc3 ε 0 → ¬ ∃ m, IsUnpolarizedCoherentEq ε T 0 m) ∧
      (∀ T, tc3 ε 0 < T → ∃! m, IsUnpolarizedCoherentEq ε T 0 m)) ∧
    (ε = epsStar3 0 → tStar ε 0 < 27 / 16 ∧
      (¬ ∃ m, IsUnpolarizedCoherentEq ε (27 / 16) 0 m) ∧
      ∀ T, tStar ε 0 < T → T ≠ 27 / 16 → ∃! m, IsUnpolarizedCoherentEq ε T 0 m) ∧
    (epsStar3 0 < ε → ∀ T > tStar ε 0, ∃! m, IsUnpolarizedCoherentEq ε T 0 m) := by
  have hε_mid : ε < (1 + 0) / 2 := by linarith
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε0 hε0 hε_mid
  have hgt_lo : ∀ T > tStar ε 0, ε * (1 + 2 * (ε * T)) ^ 2 < 2 * (ε * T) * (1 + ε * T) := by
    intro T hT_gt
    have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
    have hf_pos := ((consistencyGap_self_sign_iff hε0 hε0 hε_mid hT_pos).2.2).mpr hT_gt
    rw [consistencyGap_self hε0 hT_pos.le] at hf_pos
    have : 0 < (1 + 2 * (ε * T)) ^ 2 *
        ((1 + 0) / 2 - (1 - 0) / (2 * (2 * ε * T + 1) ^ 2) - ε) := mul_pos (by positivity) hf_pos
    have hid : (1 + 2 * (ε * T)) ^ 2 *
        ((1 + 0) / 2 - (1 - 0) / (2 * (2 * ε * T + 1) ^ 2) - ε) =
        2 * (ε * T) * (1 + ε * T) - ε * (1 + 2 * (ε * T)) ^ 2 := by
      field_simp [(show 2 * ε * T + 1 ≠ 0 by positivity)]; ring
    linarith
  have hV_iff : ∀ T > tStar ε 0,
      (0 ≤ unpolarizedAuxV ((ε * T) ^ 2) ε 0 → ¬ ∃ m, IsUnpolarizedCoherentEq ε T 0 m) ∧
      (unpolarizedAuxV ((ε * T) ^ 2) ε 0 < 0 → ∃! m, IsUnpolarizedCoherentEq ε T 0 m) := by
    intro T hT_gt
    have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
    have hV_eq : unpolarizedAuxV ((ε * T) ^ 2) ε 0 =
        2 * (ε * T) * (1 + ε * T) - ε * (1 + ε * T) ^ 4 := by
      rw [unpolarizedAuxV_zero_m₀ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    refine ⟨fun hV0 ↦ (unpolarizedCoherent_zero_m₀_iff hε0 hT_pos).2.1 (Or.inr (by linarith)),
      fun hVn ↦ ((unpolarizedCoherent_zero_m₀_iff hε0 hT_pos).2.2 (hgt_lo T hT_gt)
        (by linarith)).1⟩
  refine ⟨fun hsub ↦ ?_, fun hcrit ↦ ?_, fun hsup T hT_gt ↦ ?_⟩
  · obtain ⟨hTs_lt2, h2_lt3, ⟨hV2, _⟩, ⟨hV3, _⟩, honly⟩ := tc2_tc3_spec_zero_m₀ hε0 hsub
    set T₂ := tc2 ε 0
    set T₃ := tc3 ε 0
    have hT₂_pos : 0 < T₂ := lt_trans hTs_pos hTs_lt2
    have hT₃_pos : 0 < T₃ := lt_trans hT₂_pos h2_lt3
    have hconc := strictConcaveOn_unpolarizedAuxV (m₀ := 0) le_rfl hε0 (by linarith)
    rw [zero_div] at hconc
    refine ⟨hTs_lt2, h2_lt3, fun T hT_gt hT_lt2 ↦ ?_, fun T hT_ge2 hT_le3 ↦ ?_,
      fun T hT_gt3 ↦ ?_⟩
    · refine (hV_iff T hT_gt).2 ?_
      have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
      set s : ℝ := (ε * T) ^ 2
      set s₂ : ℝ := (ε * T₂) ^ 2
      set s₃ : ℝ := (ε * T₃) ^ 2
      have hs_lt : s < s₂ :=
        pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hT_lt2 hε0) (by positivity) (by norm_num)
      have hs23 : s₂ < s₃ :=
        pow_lt_pow_left₀ (mul_lt_mul_of_pos_left h2_lt3 hε0) (by positivity) (by norm_num)
      have hs3_pos : 0 < s₃ - s := sub_pos.mpr (lt_trans hs_lt hs23)
      have hcx := hconc.2 (sq_nonneg _) (sq_nonneg _) (lt_trans hs_lt hs23).ne
        (div_pos (sub_pos.mpr hs23) hs3_pos) (div_pos (sub_pos.mpr hs_lt) hs3_pos)
        (by rw [← add_div, sub_add_sub_cancel, div_self hs3_pos.ne'])
      dsimp only at hcx
      have hcomb : ((s₃ - s₂) / (s₃ - s)) • s + ((s₂ - s) / (s₃ - s)) • s₃ = s₂ := by
        simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div]
        rw [div_eq_iff hs3_pos.ne']; ring
      rw [hcomb, hV2, hV3] at hcx; simp only [smul_eq_mul, mul_zero, add_zero] at hcx
      exact neg_of_mul_neg_right hcx (div_pos (sub_pos.mpr hs23) hs3_pos).le
    · refine (hV_iff T (lt_of_lt_of_le hTs_lt2 hT_ge2)).1 ?_
      rcases eq_or_lt_of_le hT_ge2 with heq2 | hgt2
      · rw [← heq2]; exact hV2.symm.le
      · rcases eq_or_lt_of_le hT_le3 with heq3 | hlt3
        · rw [heq3]; exact hV3.symm.le
        · have hT_pos : 0 < T := lt_trans hT₂_pos hgt2
          set s : ℝ := (ε * T) ^ 2
          set s₂ : ℝ := (ε * T₂) ^ 2
          set s₃ : ℝ := (ε * T₃) ^ 2
          have hs2 : s₂ < s :=
            pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hgt2 hε0) (by positivity) (by norm_num)
          have hs3 : s < s₃ :=
            pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hlt3 hε0) (by positivity) (by norm_num)
          have h23_s : 0 < s₃ - s₂ := sub_pos.mpr (lt_trans hs2 hs3)
          have hcx := hconc.2 (sq_nonneg _) (sq_nonneg _) (lt_trans hs2 hs3).ne
            (div_pos (sub_pos.mpr hs3) h23_s) (div_pos (sub_pos.mpr hs2) h23_s)
            (by rw [← add_div, sub_add_sub_cancel, div_self h23_s.ne'])
          dsimp only at hcx
          have hcomb : ((s₃ - s) / (s₃ - s₂)) • s₂ + ((s - s₂) / (s₃ - s₂)) • s₃ = s := by
            simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div]
            rw [div_eq_iff h23_s.ne']; ring
          rw [hcomb, hV2, hV3] at hcx; simp only [smul_eq_mul, mul_zero, add_zero] at hcx
          exact hcx.le
    · refine (hV_iff T (lt_trans (lt_trans hTs_lt2 h2_lt3) hT_gt3)).2 ?_
      have hs23 : (ε * T₂) ^ 2 < (ε * T₃) ^ 2 :=
        pow_lt_pow_left₀ (mul_lt_mul_of_pos_left h2_lt3 hε0) (by positivity) (by norm_num)
      have hs3 : (ε * T₃) ^ 2 < (ε * T) ^ 2 :=
        pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hT_gt3 hε0) (by positivity) (by norm_num)
      exact strictConcave_neg_right_of_nonneg_nonpos hconc (sq_nonneg _) (sq_nonneg _) hs23 hs3
        hV2.symm.le hV3.le
  · subst hcrit; rw [epsStar3_zero] at hε0 hTs_pos hV_iff ⊢
    have hTs_lt : tStar (8 / 27) 0 < 27 / 16 := by
      refine ((consistencyGap_self_sign_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).2.2).mp ?_
      rw [consistencyGap_self (by norm_num) (by norm_num)]; norm_num
    have hV_fac : ∀ T > 0, unpolarizedAuxV ((8 / 27 * T) ^ 2) (8 / 27) 0 =
        -(1 / 27) * (1 + 8 / 27 * T) * (16 / 27 * T - 1) ^ 2 * (16 / 27 * T + 8) := by
      intro T hT
      rw [unpolarizedAuxV_zero_m₀ (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    refine ⟨hTs_lt, (hV_iff (27 / 16) hTs_lt).1 (by rw [hV_fac (27 / 16) (by norm_num)]; norm_num),
      fun T hT_gt hT_ne ↦ (hV_iff T hT_gt).2 ?_⟩
    have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
    rw [hV_fac T hT_pos]
    have hsq_pos : 0 < (16 / 27 * T - 1) ^ 2 :=
      sq_pos_of_ne_zero fun h ↦ hT_ne (by linarith)
    nlinarith [show 0 < (1 + 8 / 27 * T) * (16 / 27 * T + 8) by positivity]
  · refine (hV_iff T hT_gt).2 ?_
    rw [epsStar3_zero] at hsup
    have hT_pos : 0 < T := lt_trans hTs_pos hT_gt
    rw [unpolarizedAuxV_zero_m₀ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    set u : ℝ := ε * T; have hu : 0 < u := mul_pos hε0 hT_pos
    have h1 : 54 * u ≤ 8 * (1 + u) ^ 3 := by
      linarith [show 0 ≤ (2 * u - 1) ^ 2 * (2 * u + 8) by positivity,
        show 8 * (1 + u) ^ 3 - 54 * u = (2 * u - 1) ^ 2 * (2 * u + 8) by ring]
    nlinarith [mul_lt_mul_of_pos_right hsup (by positivity : 0 < (1 + u) ^ 3),
      show 2 * u * (1 + u) - ε * (1 + u) ^ 4 = (1 + u) * (2 * u - ε * (1 + u) ^ 3) by ring]

/-- Counterexample for the boundary $T = T_c^{(2)}(\epsilon, m_0)$ in coherent subcase (iii)(a) at
$m_0 = 1 / 4$ and $\epsilon = \epsilon_*^{(2)}(1 / 4)$: an unpolarized coherent equilibrium exists
at the upper endpoint of $(T^*(\epsilon, m_0), T_c^{(2)}(\epsilon, m_0)]$. -/
theorem counterexample_prop3_iii_a_boundary :
    let ε := epsStar2 (1 / 4)
    (1 / 4 : ℝ) < ε ∧ ε ≤ epsStar2 (1 / 4) ∧
      tStar ε (1 / 4) < tc2 ε (1 / 4) ∧ tc2 ε (1 / 4) ≤ tc2 ε (1 / 4) ∧
      ∃! m, IsUnpolarizedCoherentEq ε (tc2 ε (1 / 4)) (1 / 4) m := by
  have hm := epsStar2_mem_Ioo (m₀ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨hlt, _, _, ⟨huniq, _⟩, _⟩ := prop_unpolarizedCoherent_case_iii_a (m₀ := 1 / 4)
    (ε := epsStar2 (1 / 4)) (by norm_num) (by norm_num) hm.1 le_rfl
  exact ⟨hm.1, le_rfl, hlt, le_rfl, huniq⟩

/-- Counterexample for the boundary $T = T_c^{(2)}(\epsilon, m_0)$ in coherent subcase (iii)(b) at
$m_0 = 1 / 4$ and $\epsilon = (\epsilon_*^{(2)}(1 / 4) + \epsilon_*^{(3)}(1 / 4)) / 2$: only a
single unpolarized coherent equilibrium exists at $T = T_c^{(2)}(\epsilon, m_0)$. -/
theorem counterexample_prop3_iii_b_boundary :
    let ε := (epsStar2 (1 / 4) + epsStar3 (1 / 4)) / 2
    epsStar2 (1 / 4) < ε ∧ ε < epsStar3 (1 / 4) ∧
      tStar ε (1 / 4) < tc2 ε (1 / 4) ∧ tc2 ε (1 / 4) ≤ tc2 ε (1 / 4) ∧
      (∃! m, IsUnpolarizedCoherentEq ε (tc2 ε (1 / 4)) (1 / 4) m) ∧
      ¬ ∃ m₁ m₂, m₁ ≠ m₂ ∧ IsUnpolarizedCoherentEq ε (tc2 ε (1 / 4)) (1 / 4) m₁ ∧
        IsUnpolarizedCoherentEq ε (tc2 ε (1 / 4)) (1 / 4) m₂ := by
  obtain ⟨_, h23, _⟩ := epsStar2_lt_epsStar3 (m₀ := 1 / 4) (by norm_num) (by norm_num)
  set ε : ℝ := (epsStar2 (1 / 4) + epsStar3 (1 / 4)) / 2
  have hlo : epsStar2 (1 / 4) < ε := by simp only [ε]; linarith
  have hhi : ε < epsStar3 (1 / 4) := by simp only [ε]; linarith
  obtain ⟨hlt, _, _, _, _, ⟨huniq, _⟩, _⟩ := prop_unpolarizedCoherent_case_iii_b (m₀ := 1 / 4)
    (by norm_num) (by norm_num) hlo hhi
  exact ⟨hlo, hhi, hlt, le_rfl, huniq, fun ⟨m₁, m₂, hne, h1, h2⟩ ↦ hne (huniq.unique h1 h2)⟩

/-- Counterexample at the critical threshold $\epsilon = \epsilon_*^{(3)}(1 / 4)$ and
$T = 1 / (2 \epsilon_*^{(3)}(1 / 4)) > T^*(\epsilon_*^{(3)}(1 / 4), 1 / 4)$ in coherent subcase
(iii)(c): only a unique unpolarized coherent equilibrium exists rather than two. -/
theorem counterexample_prop3_iii_c_epsStar3 :
    let ε := epsStar3 (1 / 4)
    epsStar3 (1 / 4) ≤ ε ∧ ε < (1 + 1 / 4) / 2 ∧
      tStar ε (1 / 4) < 1 / (2 * ε) ∧
      (∃! m, IsUnpolarizedCoherentEq ε (1 / (2 * ε)) (1 / 4) m) ∧
      ¬ ∃ m₁ m₂, m₁ ≠ m₂ ∧ IsUnpolarizedCoherentEq ε (1 / (2 * ε)) (1 / 4) m₁ ∧
        IsUnpolarizedCoherentEq ε (1 / (2 * ε)) (1 / 4) m₂ := by
  obtain ⟨_, _, hmid⟩ := epsStar2_lt_epsStar3 (m₀ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨hlt, _, ⟨huniq, _⟩, _⟩ := prop_unpolarizedCoherent_case_iii_c_crit (m₀ := 1 / 4)
    (by norm_num) (by norm_num)
  exact ⟨le_rfl, hmid, hlt, huniq, fun ⟨m₁, m₂, hne, h1, h2⟩ ↦ hne (huniq.unique h1 h2)⟩

end Papers.arxiv_2107_06667
