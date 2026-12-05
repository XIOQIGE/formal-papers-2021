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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2107_06667.UnpolarizedEquilibria
import Mathlib.Topology.Order.IntermediateValue

/-!
# Full Phase Diagram Partition, Region Typology, and Non-Monotonicity

This module synthesizes the polarized and unpolarized equilibrium classifications of
`arXiv:2107.06667v1` into the global phase diagram of the mean field game consistency equation:
- every mean field game equilibrium for $0 < m_0 \le 1$, $0 < \epsilon < 1$, and $T > 0$ is
  nonzero and belongs to a unique class among polarized coherent, polarized incoherent,
  unpolarized coherent, and unpolarized incoherent equilibria;
- the total equilibrium set is finite with cardinality at most $5$ (at most $3$ coherent and at
  most $2$ incoherent equilibria), decomposes additively under `Set.ncard`, and always contains at
  least one coherent ($m > 0$) equilibrium;
- the nine open phase regions in $(\epsilon, T)$ are characterized by exact critical-horizon
  inequalities, exhaust the non-critical parameter space for every $m_0 \in (0, 1)$, and are all
  jointly realized at the reference initial bias $m_0 = 1 / 4$, exhibiting non-monotonicity of the
  total number of equilibria both in $T$ and in $\epsilon$.

## Main declarations

- `Papers.arxiv_2107_06667.not_isMFGEquilibrium_zero`,
  `Papers.arxiv_2107_06667.isMFGEquilibrium_iff_four_classes`,
  `Papers.arxiv_2107_06667.disjoint_equilibrium_classes`,
  `Papers.arxiv_2107_06667.finite_isMFGEquilibrium`,
  `Papers.arxiv_2107_06667.ncard_isMFGEquilibrium_eq_sum`,
  `Papers.arxiv_2107_06667.ncard_isMFGEquilibrium_le_five`,
  `Papers.arxiv_2107_06667.exists_coherent_isMFGEquilibrium`: partition, finiteness, sharp
  five-equilibrium upper bound, additive cardinality formula, and coherent equilibrium existence.
- `Papers.arxiv_2107_06667.eqProfile`, `Papers.arxiv_2107_06667.InPhaseRegion1` through
  `Papers.arxiv_2107_06667.InPhaseRegion9`,
  `Papers.arxiv_2107_06667.eqProfile_of_inPhaseRegion1` through
  `Papers.arxiv_2107_06667.eqProfile_of_inPhaseRegion9`,
  `Papers.arxiv_2107_06667.inPhaseRegion_of_noncritical`: equilibrium count profile and complete
  nine-region phase diagram classification.
- `Papers.arxiv_2107_06667.all_nine_profiles_realized_at_quarter`,
  `Papers.arxiv_2107_06667.nonMonotone_numEquilibria_in_T`,
  `Papers.arxiv_2107_06667.nonMonotone_numEquilibria_in_eps`: explicit realization of all nine
  profiles at $m_0 = 1 / 4$ and non-monotonicity of equilibrium counts in $T$ and in $\epsilon$.

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), Section 3 (four-class equilibrium
  decomposition, Figure 1 phase diagram and nine-region equilibrium typology table for
  $m_0 = 1 / 4$, non-monotonicity discussion in $T$ and $\epsilon$, and Propositions 3.1–3.4) and
  Section 4.3 (Property 1 discussion on guaranteed existence of at least one coherent equilibrium).

## Formalization Notes

- Along the critical horizon $T = T^*(\epsilon, -m_0)$ for $0 < \epsilon < (1 - m_0) / 2$, a
  unique polarized incoherent equilibrium in $[-1, -\epsilon)$ coexists with the boundary
  unpolarized incoherent equilibrium $m = -\epsilon \in [-\epsilon, 0)$; the strict open condition
  $T > T^*(\epsilon, -m_0)$ characterizes Regions 1 and 2 where the unpolarized incoherent
  equilibrium lies strictly inside $(-\epsilon, 0)$.
-/

public section

namespace Papers.arxiv_2107_06667

open Set

/-! ### Equilibrium partition, finiteness, cardinality bounds, and coherent existence -/

private noncomputable abbrev polRat (m ε T μ : ℝ) : ℝ :=
  1 - m - (1 - μ) * ((1 + m * T) ^ 2 + ε ^ 2 * T ^ 2) / ((1 + m * T) ^ 2 - ε ^ 2 * T ^ 2) ^ 2

private noncomputable abbrev unpolRat (m ε T m₀ : ℝ) : ℝ :=
  (2 * (ε * T + 1) * T * m + m₀ * ((ε * T + 1) ^ 2 + m ^ 2 * T ^ 2)) /
    ((ε * T + 1) ^ 2 - m ^ 2 * T ^ 2) ^ 2 - m

private noncomputable abbrev selfRat (ε T μ : ℝ) : ℝ :=
  (1 + μ) / 2 - (1 - μ) / (2 * (2 * ε * T + 1) ^ 2) - ε

private lemma polGap_eq_rat {m ε T μ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hm : ε ≤ m) :
    consistencyGap m ε T μ = polRat m ε T μ := by
  rw [consistencyGap_eq_polarizedGapSmooth hε hT hm, polarizedGapSmooth_eq_rational hε.ne' hT.ne']

private lemma continuousOn_polGap_Icc {ε T μ : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ContinuousOn (fun m ↦ consistencyGap m ε T μ) (Icc ε 1) := by
  refine ContinuousOn.congr (f := fun m ↦ polRat m ε T μ) ?_ fun m hm ↦ polGap_eq_rat hε hT hm.1
  refine (ContinuousOn.sub continuousOn_const continuousOn_id).sub
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun m hm ↦ ?_)
  rw [show (1 + m * T) ^ 2 - ε ^ 2 * T ^ 2 = ((m + ε) * T + 1) * ((m - ε) * T + 1) by ring]
  exact pow_ne_zero 2 (mul_pos (by nlinarith [hm.1]) (by nlinarith [hm.1])).ne'

private lemma ncard_le_one_of_subsingleton' {S : Set ℝ} (hss : S.Subsingleton) : S.ncard ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · rw [Subset.antisymm (fun b hb ↦ hss hb ha) (singleton_subset_iff.mpr ha)]; simp

private lemma finite_and_ncard_le_two_of_no_three {S : Set ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → False) :
    S.Finite ∧ S.ncard ≤ 2 := by
  by_cases h2 : ∃ x ∈ S, ∃ y ∈ S, x < y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h2
    have hsub : S = {x, y} := by
      ext z; refine ⟨fun hz ↦ ?_, ?_⟩
      · rcases lt_trichotomy z x with hzx | rfl | hxz
        · exact False.elim (h z hz x hx y hy hzx hxy)
        · exact Or.inl rfl
        · rcases lt_trichotomy z y with hzy | rfl | hyz
          · exact False.elim (h x hx z hz y hy hxz hzy)
          · exact Or.inr rfl
          · exact False.elim (h x hx y hy z hz hxy hyz)
      · rintro (rfl | rfl) <;> assumption
    rw [hsub]; exact ⟨({x, y} : Set ℝ).toFinite, (Set.ncard_pair hxy.ne).le⟩
  · have hss : S.Subsingleton := fun a ha b hb ↦ by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact False.elim (h2 ⟨a, ha, b, hb, hab⟩)
      · rfl
      · exact False.elim (h2 ⟨b, hb, a, ha, hba⟩)
    exact ⟨hss.finite, (ncard_le_one_of_subsingleton' hss).trans (by omega)⟩

private lemma ncard_eq_zero_of_not_exists {P : ℝ → Prop} (h : ¬ ∃ m, P m) :
    {m | P m}.ncard = 0 := by
  have hem : {m | P m} = ∅ := by
    ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun hm ↦ h ⟨m, hm⟩
  rw [hem, Set.ncard_empty]

private lemma finite_and_ncard_eq_one_of_existsUnique {P : ℝ → Prop} (h : ∃! m, P m) :
    {m | P m}.Finite ∧ {m | P m}.ncard = 1 := by
  obtain ⟨m₀, hm₀, huniq⟩ := h
  have hsing : {m | P m} = {m₀} := by ext m; exact ⟨fun hm ↦ huniq m hm, fun hm ↦ hm.symm ▸ hm₀⟩
  rw [hsing]; exact ⟨finite_singleton m₀, Set.ncard_singleton m₀⟩

private lemma ncard_eq_two_of_pair {P : ℝ → Prop}
    (h : ∃ m₁ m₂, m₁ < m₂ ∧ ∀ m, P m ↔ m = m₁ ∨ m = m₂) : {m | P m}.ncard = 2 := by
  obtain ⟨m₁, m₂, hlt, hiff⟩ := h
  have hpair : {m | P m} = {m₁, m₂} := by ext m; exact hiff m
  rw [hpair]; exact Set.ncard_pair hlt.ne

/-- For positive initial bias $m_0 > 0$ and $\epsilon, T \ge 0$, $m = 0$ is never an equilibrium
of the mean field game because $F(0, \epsilon, T, m_0) = m_0 / (\epsilon T + 1)^2 > 0$. -/
theorem not_isMFGEquilibrium_zero {ε T m₀ : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) (hm₀ : 0 < m₀) :
    ¬ IsMFGEquilibrium ε T m₀ 0 := by
  rw [isMFGEquilibrium_iff]; rintro ⟨_, hz⟩; linarith [consistencyGap_zero_pos hε hT hm₀]

/-- For $0 < \epsilon < 1$, $T \ge 0$, and $m_0 > 0$, every mean field game equilibrium belongs to
one of the four canonical classes: polarized coherent, polarized incoherent, unpolarized coherent,
or unpolarized incoherent. -/
theorem isMFGEquilibrium_iff_four_classes {ε T m₀ m : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 ≤ T) (hm₀0 : 0 < m₀) :
    IsMFGEquilibrium ε T m₀ m ↔
      IsPolarizedCoherentEq ε T m₀ m ∨ IsPolarizedIncoherentEq ε T m₀ m ∨
        IsUnpolarizedCoherentEq ε T m₀ m ∨ IsUnpolarizedIncoherentEq ε T m₀ m := by
  simp only [isMFGEquilibrium_iff, isPolarizedCoherentEq_iff, isPolarizedIncoherentEq_iff,
    isUnpolarizedCoherentEq_iff, isUnpolarizedIncoherentEq_iff, mem_Icc, mem_Ioc, mem_Ico]
  refine ⟨fun ⟨⟨hlo, hhi⟩, hz⟩ ↦ ?_, ?_⟩
  · rcases lt_or_ge m (-ε) with h1 | h1
    · exact Or.inr (Or.inl ⟨⟨hlo, h1⟩, hz⟩)
    · rcases lt_trichotomy m 0 with h2 | rfl | h2
      · exact Or.inr (Or.inr (Or.inr ⟨⟨h1, h2⟩, hz⟩))
      · linarith [consistencyGap_zero_pos hε0.le hT hm₀0]
      · rcases le_or_gt m ε with h3 | h3
        · exact Or.inr (Or.inr (Or.inl ⟨⟨h2, h3⟩, hz⟩))
        · exact Or.inl ⟨⟨h3, hhi⟩, hz⟩
  · rintro (⟨⟨h1, h2⟩, hz⟩ | ⟨⟨h1, h2⟩, hz⟩ | ⟨⟨h1, h2⟩, hz⟩ | ⟨⟨h1, h2⟩, hz⟩) <;>
      exact ⟨⟨by linarith, by linarith⟩, hz⟩

/-- For $\epsilon > 0$, the four equilibrium classes are pairwise disjoint subsets of
$\mathbb{R}$. -/
theorem disjoint_equilibrium_classes {ε T m₀ : ℝ} (hε0 : 0 < ε) :
    let S₁ := {m | IsPolarizedCoherentEq ε T m₀ m}
    let S₂ := {m | IsPolarizedIncoherentEq ε T m₀ m}
    let S₃ := {m | IsUnpolarizedCoherentEq ε T m₀ m}
    let S₄ := {m | IsUnpolarizedIncoherentEq ε T m₀ m}
    Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₁ S₄ ∧
      Disjoint S₂ S₃ ∧ Disjoint S₂ S₄ ∧ Disjoint S₃ S₄ := by
  dsimp only
  refine ⟨disjoint_left.mpr fun m h1 h2 ↦ ?_, disjoint_left.mpr fun m h1 h3 ↦ ?_,
    disjoint_left.mpr fun m h1 h4 ↦ ?_, disjoint_left.mpr fun m h2 h3 ↦ ?_,
    disjoint_left.mpr fun m h2 h4 ↦ ?_, disjoint_left.mpr fun m h3 h4 ↦ ?_⟩ <;>
  · simp only [mem_ofPred_eq, isPolarizedCoherentEq_iff, isPolarizedIncoherentEq_iff,
      isUnpolarizedCoherentEq_iff, isUnpolarizedIncoherentEq_iff, mem_Ioc, mem_Ico] at *
    linarith

/-- Set-level partition of all mean field game equilibria into the union of the four equilibrium
classes when $0 < \epsilon < 1$, $T \ge 0$, and $m_0 > 0$. -/
theorem setOf_isMFGEquilibrium_eq_union {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 ≤ T) (hm₀0 : 0 < m₀) :
    {m | IsMFGEquilibrium ε T m₀ m} =
      {m | IsPolarizedCoherentEq ε T m₀ m} ∪ {m | IsPolarizedIncoherentEq ε T m₀ m} ∪
        {m | IsUnpolarizedCoherentEq ε T m₀ m} ∪ {m | IsUnpolarizedIncoherentEq ε T m₀ m} := by
  ext m
  simp only [mem_ofPred_eq, mem_union, isMFGEquilibrium_iff_four_classes hε0 hε1 hT hm₀0]
  tauto

private lemma finite_four_classes {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T) (hm₀0 : 0 < m₀) (hm₀1 : m₀ ≤ 1) :
    {m | IsPolarizedCoherentEq ε T m₀ m}.Finite ∧
      {m | IsPolarizedCoherentEq ε T m₀ m}.ncard ≤ 2 ∧
      {m | IsPolarizedIncoherentEq ε T m₀ m}.Finite ∧
      {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard ≤ 2 ∧
      {m | IsUnpolarizedCoherentEq ε T m₀ m}.Finite ∧
      {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard ≤ 2 ∧
      {m | IsUnpolarizedIncoherentEq ε T m₀ m}.Finite ∧
      {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard ≤ 1 := by
  have h1 : {m | IsPolarizedCoherentEq ε T m₀ m}.Finite ∧
      {m | IsPolarizedCoherentEq ε T m₀ m}.ncard ≤ 2 := by
    rcases eq_or_lt_of_le hm₀1 with rfl | hlt
    · obtain ⟨hf, hc⟩ := finite_and_ncard_eq_one_of_existsUnique
        ((prop_polarizedCoherent_case_i hε0 hε1 le_rfl hε1.le).1 T hT)
      exact ⟨hf, by omega⟩
    · exact finite_and_ncard_le_two_of_no_three fun x hx y hy z hz hxy hyz ↦
        polarizedCoherentEq_at_most_two hε0 hT hlt hx hy hz hxy hyz
  have h2 : {m | IsPolarizedIncoherentEq ε T m₀ m}.Finite ∧
      {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard ≤ 2 :=
    finite_and_ncard_le_two_of_no_three fun x hx y hy z hz hxy hyz ↦
      polarizedCoherentEq_at_most_two hε0 hT (by linarith : -m₀ < 1)
        ((isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ z).mp hz)
        ((isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ y).mp hy)
        ((isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ x).mp hx)
        (by linarith) (by linarith)
  have h3 : {m | IsUnpolarizedCoherentEq ε T m₀ m}.Finite ∧
      {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard ≤ 2 := by
    refine finite_and_ncard_le_two_of_no_three fun x hx y hy z hz hxy hyz ↦ ?_
    rw [mem_ofPred_eq, isUnpolarizedCoherentEq_iff] at hx hy hz
    exact strictConcave_no_three_zeros (strictConvexOn_consistencyGap_Icc hε0 hT hm₀0.le).neg
      ⟨hx.1.1.le, hx.1.2⟩ ⟨hz.1.1.le, hz.1.2⟩ hxy hyz
      (neg_eq_zero.mpr hx.2) (neg_eq_zero.mpr hy.2) (neg_eq_zero.mpr hz.2)
  have h4 : {m | IsUnpolarizedIncoherentEq ε T m₀ m}.Finite ∧
      {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard ≤ 1 := by
    by_cases hhalf : (1 - m₀) / 2 ≤ ε
    · have hc := ncard_eq_zero_of_not_exists
        (prop_unpolarizedIncoherent_case_i hm₀0.le hm₀1 hε0 hhalf hT)
      have hem : {m | IsUnpolarizedIncoherentEq ε T m₀ m} = ∅ := by
        ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hm ↦ prop_unpolarizedIncoherent_case_i hm₀0.le hm₀1 hε0 hhalf hT ⟨m, hm⟩
      exact ⟨hem ▸ finite_empty, by omega⟩
    · push Not at hhalf
      rcases lt_trichotomy T (tStar ε (-m₀)) with hlt | rfl | hgt
      · obtain ⟨hno, hbnd⟩ :=
          prop_unpolarizedIncoherent_case_ii_le_tStar hm₀0.le hm₀1 hε0 hhalf hT hlt.le
        have hem : {m | IsUnpolarizedIncoherentEq ε T m₀ m} = ∅ := by
          ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hm
          obtain ⟨hm_ico, hzm⟩ := isUnpolarizedIncoherentEq_iff.mp hm
          rcases eq_or_lt_of_le hm_ico.1 with rfl | hm_gt
          · exact hlt.ne (hbnd.mp hm)
          · exact hno m ⟨hm_gt, hm_ico.2⟩ hzm
        rw [hem]; simp
      · obtain ⟨hno, hbnd⟩ :=
          prop_unpolarizedIncoherent_case_ii_le_tStar hm₀0.le hm₀1 hε0 hhalf hT le_rfl
        have hsing : {m | IsUnpolarizedIncoherentEq ε (tStar ε (-m₀)) m₀ m} = {-ε} := by
          ext m; refine ⟨fun hm ↦ ?_, fun hm ↦ hm.symm ▸ hbnd.mpr rfl⟩
          obtain ⟨hm_ico, hzm⟩ := isUnpolarizedIncoherentEq_iff.mp hm
          rcases eq_or_lt_of_le hm_ico.1 with rfl | hm_gt
          · rfl
          · exact False.elim (hno m ⟨hm_gt, hm_ico.2⟩ hzm)
        rw [hsing]; simp
      · obtain ⟨hf, hc⟩ := finite_and_ncard_eq_one_of_existsUnique
          (prop_unpolarizedIncoherent_case_ii_gt_tStar hm₀0 hm₀1 hε0 hhalf hgt).1
        exact ⟨hf, hc.le⟩
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2⟩

/-- Finiteness of the set of all mean field game equilibria for $0 < \epsilon < 1$, $T > 0$, and
$0 < m_0 \le 1$. -/
theorem finite_isMFGEquilibrium {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T) (hm₀0 : 0 < m₀) (hm₀1 : m₀ ≤ 1) :
    {m | IsMFGEquilibrium ε T m₀ m}.Finite := by
  obtain ⟨h1, _, h2, _, h3, _, h4, _⟩ := finite_four_classes hε0 hε1 hT hm₀0 hm₀1
  rw [setOf_isMFGEquilibrium_eq_union hε0 hε1 hT.le hm₀0]
  exact ((h1.union h2).union h3).union h4

/-- Additive decomposition of the total number of mean field game equilibria into the cardinalities
of the four pairwise-disjoint polarization/coherence classes. -/
theorem ncard_isMFGEquilibrium_eq_sum {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T) (hm₀0 : 0 < m₀) (hm₀1 : m₀ ≤ 1) :
    {m | IsMFGEquilibrium ε T m₀ m}.ncard =
      {m | IsPolarizedCoherentEq ε T m₀ m}.ncard +
      {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard +
      {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard +
      {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard := by
  obtain ⟨h1, _, h2, _, h3, _, h4, _⟩ := finite_four_classes hε0 hε1 hT hm₀0 hm₀1
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ :=
    disjoint_equilibrium_classes (T := T) (m₀ := m₀) hε0
  rw [setOf_isMFGEquilibrium_eq_union hε0 hε1 hT.le hm₀0,
    Set.ncard_union_eq (Disjoint.union_left (Disjoint.union_left hd14 hd24) hd34)
      ((h1.union h2).union h3) h4,
    Set.ncard_union_eq (Disjoint.union_left hd13 hd23) (h1.union h2) h3,
    Set.ncard_union_eq hd12 h1 h2]

/-- For $0 < \epsilon < 1$, $T > 0$, and $0 < m_0 \le 1$, there are at most $3$ coherent
equilibria, at most $2$ incoherent equilibria, and at most $5$ mean field game equilibria in
total. -/
theorem ncard_isMFGEquilibrium_le_five {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T) (hm₀0 : 0 < m₀) (hm₀1 : m₀ ≤ 1) :
    {m | IsPolarizedCoherentEq ε T m₀ m}.ncard +
        {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard ≤ 3 ∧
      {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard +
        {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard ≤ 2 ∧
      {m | IsMFGEquilibrium ε T m₀ m}.ncard ≤ 5 := by
  obtain ⟨_, hc1, _, hc2, _, hc3, _, hc4⟩ := finite_four_classes hε0 hε1 hT hm₀0 hm₀1
  have hcoh : {m | IsPolarizedCoherentEq ε T m₀ m}.ncard +
      {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard ≤ 3 := by
    rcases eq_or_lt_of_le hm₀1 with rfl | hm₀_lt
    · obtain ⟨_, h1⟩ := finite_and_ncard_eq_one_of_existsUnique
        ((prop_polarizedCoherent_case_i hε0 hε1 le_rfl hε1.le).1 T hT)
      omega
    · rcases le_or_gt 0 (consistencyGap ε ε T m₀) with hself | hself
      · have hss : {m | IsPolarizedCoherentEq ε T m₀ m}.Subsingleton := fun a ha b hb ↦ by
          rw [mem_ofPred_eq, isPolarizedCoherentEq_iff] at ha hb
          rcases lt_trichotomy a b with hab | rfl | hba
          · linarith [strictConcave_neg_right_of_nonneg_nonpos
              (strictConcaveOn_consistencyGap_Ici hε0 hT hm₀_lt)
              le_rfl hb.1.1.le ha.1.1 hab hself ha.2.le, hb.2]
          · rfl
          · linarith [strictConcave_neg_right_of_nonneg_nonpos
              (strictConcaveOn_consistencyGap_Ici hε0 hT hm₀_lt)
              le_rfl ha.1.1.le hb.1.1 hba hself hb.2.le, ha.2]
        have hle1 := ncard_le_one_of_subsingleton' hss; omega
      · have hss : {m | IsUnpolarizedCoherentEq ε T m₀ m}.Subsingleton := fun a ha b hb ↦ by
          rw [mem_ofPred_eq, isUnpolarizedCoherentEq_iff] at ha hb
          have ha_lt : a < ε := lt_of_le_of_ne ha.1.2 (by rintro rfl; linarith [ha.2])
          have hb_lt : b < ε := lt_of_le_of_ne hb.1.2 (by rintro rfl; linarith [hb.2])
          have hconv := (strictConvexOn_consistencyGap_Icc hε0 hT hm₀0.le).neg
          rcases lt_trichotomy a b with hab | rfl | hba
          · have h := strictConcave_neg_right_of_nonneg_nonpos hconv ⟨ha.1.1.le, ha.1.2⟩
              ⟨hε0.le, le_rfl⟩ hab hb_lt (neg_nonneg.mpr ha.2.le) (neg_nonpos.mpr hb.2.symm.le)
            simp only [Pi.neg_apply] at h; linarith
          · rfl
          · have h := strictConcave_neg_right_of_nonneg_nonpos hconv ⟨hb.1.1.le, hb.1.2⟩
              ⟨hε0.le, le_rfl⟩ hba ha_lt (neg_nonneg.mpr hb.2.le) (neg_nonpos.mpr ha.2.symm.le)
            simp only [Pi.neg_apply] at h; linarith
        have hle1 := ncard_le_one_of_subsingleton' hss; omega
  have hinc : {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard +
      {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard ≤ 2 := by
    by_cases hhalf : (1 - m₀) / 2 ≤ ε
    · have hz := ncard_eq_zero_of_not_exists
        (prop_unpolarizedIncoherent_case_i hm₀0.le hm₀1 hε0 hhalf hT)
      omega
    · push Not at hhalf
      rcases lt_or_ge T (tStar ε (-m₀)) with hlt | hge
      · obtain ⟨hno, hbnd⟩ :=
          prop_unpolarizedIncoherent_case_ii_le_tStar hm₀0.le hm₀1 hε0 hhalf hT hlt.le
        have hz : {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard = 0 := by
          refine ncard_eq_zero_of_not_exists fun ⟨m, hm⟩ ↦ ?_
          obtain ⟨hm_ico, hzm⟩ := isUnpolarizedIncoherentEq_iff.mp hm
          rcases eq_or_lt_of_le hm_ico.1 with rfl | hm_gt
          · exact hlt.ne (hbnd.mp hm)
          · exact hno m ⟨hm_gt, hm_ico.2⟩ hzm
        omega
      · obtain ⟨_, h1⟩ := finite_and_ncard_eq_one_of_existsUnique
          ((prop_polarizedIncoherent_case_ii hε0 hε1 hm₀0.le hhalf).2.2.2.2.2 T hge)
        omega
  refine ⟨hcoh, hinc, ?_⟩
  rw [ncard_isMFGEquilibrium_eq_sum hε0 hε1 hT hm₀0 hm₀1]; omega

/-- Five-tuple equilibrium count profile `(total, polCoh, polInc, unpolCoh, unpolInc)` recording
the total number of mean field game equilibria and the cardinalities of the four equilibrium
classes via `Set.ncard`. -/
noncomputable def eqProfile (ε T m₀ : ℝ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ({m | IsMFGEquilibrium ε T m₀ m}.ncard, {m | IsPolarizedCoherentEq ε T m₀ m}.ncard,
   {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard, {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard,
   {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard)

/-- Unapplied definitional equality for `eqProfile`. -/
theorem eqProfile_def :
    eqProfile = fun ε T m₀ ↦
      ({m | IsMFGEquilibrium ε T m₀ m}.ncard, {m | IsPolarizedCoherentEq ε T m₀ m}.ncard,
       {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard, {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard,
       {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard) := by rfl

/-- Evaluation of `eqProfile` into its five `Set.ncard` components. -/
@[simp]
theorem eqProfile_apply (ε T m₀ : ℝ) :
    eqProfile ε T m₀ =
      ({m | IsMFGEquilibrium ε T m₀ m}.ncard, {m | IsPolarizedCoherentEq ε T m₀ m}.ncard,
       {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard, {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard,
       {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard) := by rfl

/-- For all $0 < m_0 \le 1$, $0 < \epsilon < 1$, and $T > 0$, there exists at least one coherent
($m > 0$) mean field game equilibrium. -/
theorem exists_coherent_isMFGEquilibrium {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T) (hm₀0 : 0 < m₀) (hm₀1 : m₀ ≤ 1) :
    ∃ m > 0, IsMFGEquilibrium ε T m₀ m := by
  rcases lt_trichotomy (consistencyGap ε ε T m₀) 0 with hneg | hzero | hpos
  · obtain ⟨m, hm, hzm⟩ := intermediate_value_Icc' hε0.le
      (continuousOn_consistencyGap_unpol_Icc hε0.le hT.le)
      ⟨hneg.le, (consistencyGap_zero_pos hε0.le hT.le hm₀0).le⟩
    have hm_pos : 0 < m := lt_of_le_of_ne hm.1
      (by rintro rfl; linarith [consistencyGap_zero_pos hε0.le hT.le hm₀0])
    exact ⟨m, hm_pos, isMFGEquilibrium_iff.mpr ⟨⟨by linarith, le_trans hm.2 hε1.le⟩, hzm⟩⟩
  · exact ⟨ε, hε0, isMFGEquilibrium_iff.mpr ⟨⟨by linarith, hε1.le⟩, hzero⟩⟩
  · rcases eq_or_lt_of_le hm₀1 with rfl | hm₀_lt
    · obtain ⟨m, hm, _⟩ := (prop_polarizedCoherent_case_i hε0 hε1 le_rfl hε1.le).1 T hT
      obtain ⟨hm_ioc, hzm⟩ := isPolarizedCoherentEq_iff.mp hm
      exact ⟨m, lt_trans hε0 hm_ioc.1,
        isMFGEquilibrium_iff.mpr ⟨⟨by linarith [hm_ioc.1], hm_ioc.2⟩, hzm⟩⟩
    · obtain ⟨m, hm, hzm⟩ := intermediate_value_Icc' hε1.le (continuousOn_polGap_Icc hε0 hT)
        ⟨(consistencyGap_one_neg hε0 hε1 hT hm₀_lt).le, hpos.le⟩
      exact ⟨m, lt_of_lt_of_le hε0 hm.1,
        isMFGEquilibrium_iff.mpr ⟨⟨by linarith [hm.1], hm.2⟩, hzm⟩⟩

/-! ### Exact characterization of the nine phase diagram regions ($0 < m_0 < 1$) -/

private lemma consistencyGap_neg_m₀_lt (m ε : ℝ) {T m₀ : ℝ} (hT : 0 ≤ T) (hm₀ : 0 < m₀) :
    consistencyGap m ε T (-m₀) < consistencyGap m ε T m₀ := by
  have hdiff : consistencyGap m ε T m₀ - consistencyGap m ε T (-m₀) =
      m₀ * (1 / (|m + ε| * T + 1) ^ 2 + 1 / (|m - ε| * T + 1) ^ 2) := by
    simp only [consistencyGap_apply, consistencyLHS_apply]; ring
  linarith [show 0 < m₀ * (1 / (|m + ε| * T + 1) ^ 2 + 1 / (|m - ε| * T + 1) ^ 2) by positivity]

private lemma lt_tc1_neg_of_no_polCoh {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T) (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hno : ¬ ∃ m, IsPolarizedCoherentEq ε T m₀ m) : T < tc1 ε (-m₀) := by
  by_contra hge; push Not at hge
  have hex_inc : ∃ m, IsPolarizedIncoherentEq ε T m₀ m := by
    by_cases hhalf : (1 - m₀) / 2 ≤ ε
    · obtain ⟨_, _, h1, h2⟩ := prop_polarizedIncoherent_case_i hε0 hε1 hm₀0.le hhalf
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact heq ▸ h1.exists
      · obtain ⟨m₁, _, _, hiff⟩ := h2 T hgt; exact ⟨m₁, (hiff m₁).mpr (Or.inl rfl)⟩
    · push Not at hhalf
      obtain ⟨_, _, _, h1, h2, h3⟩ := prop_polarizedIncoherent_case_ii hε0 hε1 hm₀0.le hhalf
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact heq ▸ h1.exists
      · rcases lt_or_ge T (tStar ε (-m₀)) with hlt | hge_s
        · obtain ⟨m₁, _, _, hiff⟩ := h2 T hgt hlt; exact ⟨m₁, (hiff m₁).mpr (Or.inl rfl)⟩
        · exact (h3 T hge_s).exists
  obtain ⟨mi, hmi⟩ := hex_inc
  obtain ⟨hm_ioc, hzm⟩ := isPolarizedCoherentEq_iff.mp
    ((isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ mi).mp hmi)
  have hpos : 0 < consistencyGap (-mi) ε T m₀ := by
    linarith [consistencyGap_neg_m₀_lt (-mi) ε hT.le hm₀0]
  obtain ⟨mc, hmc, hzc⟩ := intermediate_value_Icc' hm_ioc.2
    ((continuousOn_polGap_Icc hε0 hT).mono (Icc_subset_Icc_left hm_ioc.1.le))
    ⟨(consistencyGap_one_neg hε0 hε1 hT hm₀1).le, hpos.le⟩
  exact hno ⟨mc, isPolarizedCoherentEq_iff.mpr ⟨⟨lt_of_lt_of_le hm_ioc.1 hmc.1, hmc.2⟩, hzc⟩⟩

private lemma coherent_counts_1_0 {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T) (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : (ε ≤ m₀ ∧ T < tc2 ε m₀) ∨
      (m₀ < ε ∧ ε ≤ epsStar2 m₀ ∧ tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨
      (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ tc2 ε m₀ < T ∧ T < tc3 ε m₀)) :
    {m | IsPolarizedCoherentEq ε T m₀ m}.ncard = 1 ∧
      {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard = 0 := by
  have hpc_gt : ∀ (hlo : m₀ < ε) (hhi : ε < (1 + m₀) / 2) (hTs : tStar ε m₀ < T),
      {m | IsPolarizedCoherentEq ε T m₀ m}.ncard = 1 := fun hlo hhi hTs ↦ by
    rcases le_or_gt ε (epsStar1 m₀) with hle1 | hgt1
    · exact (finite_and_ncard_eq_one_of_existsUnique
        ((prop_polarizedCoherent_case_iii_le_epsStar1 hm₀0 hm₀1 hlo hle1).2.2 T hTs)).2
    · exact (finite_and_ncard_eq_one_of_existsUnique
        ((prop_polarizedCoherent_case_iii_gt_epsStar1 hm₀0.le hm₀1 hgt1 hhi).2.2.2.2.2 T
          hTs.le)).2
  rcases h with ⟨hεm, hTlt⟩ | ⟨hlo, hhi, hTs, hTlt⟩ | ⟨hlo, hhi, hTgt, hTlt⟩
  · exact ⟨(finite_and_ncard_eq_one_of_existsUnique
        ((prop_polarizedCoherent_case_i hε0 hε1 hm₀1.le hεm).1 T hT)).2,
      ncard_eq_zero_of_not_exists
        ((prop_unpolarizedCoherent_case_i hε0 hε1 hεm hm₀1.le).2.2.1 T hT hTlt).1⟩
  · exact ⟨hpc_gt hlo (lt_of_le_of_lt hhi (epsStar2_mem_Ioo hm₀0 hm₀1).2) hTs,
      ncard_eq_zero_of_not_exists
        ((prop_unpolarizedCoherent_case_iii_a hm₀0 hm₀1 hlo hhi).2.2.1 T hTs hTlt)⟩
  · obtain ⟨hm₀_e2, _, he3_mid⟩ := epsStar2_lt_epsStar3 hm₀0 hm₀1
    have hpb := prop_unpolarizedCoherent_case_iii_b hm₀0 hm₀1 hlo hhi
    exact ⟨hpc_gt (lt_trans hm₀_e2 hlo) (lt_trans hhi he3_mid) (lt_trans hpb.1 hTgt),
      ncard_eq_zero_of_not_exists (hpb.2.2.2.2.2.2.1 T hTgt hTlt)⟩

private lemma coherent_counts_1_2 {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : (ε ≤ epsStar2 m₀ ∧ tc2 ε m₀ < T) ∨
      (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ ((tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨ tc3 ε m₀ < T)) ∨
      (epsStar3 m₀ ≤ ε ∧ ε < (1 + m₀) / 2 ∧ tStar ε m₀ < T ∧
        (ε = epsStar3 m₀ → T ≠ 1 / (2 * ε)))) :
    0 < T ∧ {m | IsPolarizedCoherentEq ε T m₀ m}.ncard = 1 ∧
      {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard = 2 := by
  have hpc_gt : ∀ (hlo : m₀ < ε) (hhi : ε < (1 + m₀) / 2) (hTs : tStar ε m₀ < T),
      0 < T ∧ {m | IsPolarizedCoherentEq ε T m₀ m}.ncard = 1 := fun hlo hhi hTs ↦ by
    have hT : 0 < T := lt_trans (tStar_pos_and_rad hε0 hlo hhi).1 hTs
    rcases le_or_gt ε (epsStar1 m₀) with hle1 | hgt1
    · exact ⟨hT, (finite_and_ncard_eq_one_of_existsUnique
        ((prop_polarizedCoherent_case_iii_le_epsStar1 hm₀0 hm₀1 hlo hle1).2.2 T hTs)).2⟩
    · exact ⟨hT, (finite_and_ncard_eq_one_of_existsUnique
        ((prop_polarizedCoherent_case_iii_gt_epsStar1 hm₀0.le hm₀1 hgt1 hhi).2.2.2.2.2 T
          hTs.le)).2⟩
  rcases h with ⟨hhi, hTgt⟩ | ⟨hlo, hhi, hT_or⟩ | ⟨hlo, hhi, hTs, hne⟩
  · rcases le_or_gt ε m₀ with hεm | hm₀ε
    · have hp := prop_unpolarizedCoherent_case_i hε0 hε1 hεm hm₀1.le
      have hT : 0 < T := lt_trans hp.1 hTgt
      obtain ⟨m₁, m₂, _, h12, _, hiff⟩ := hp.2.2.2.2 T hTgt
      exact ⟨hT, (finite_and_ncard_eq_one_of_existsUnique
          ((prop_polarizedCoherent_case_i hε0 hε1 hm₀1.le hεm).1 T hT)).2,
        ncard_eq_two_of_pair ⟨m₁, m₂, h12, hiff⟩⟩
    · have hpa := prop_unpolarizedCoherent_case_iii_a hm₀0 hm₀1 hm₀ε hhi
      obtain ⟨hT, hpc⟩ := hpc_gt hm₀ε
        (lt_of_le_of_lt hhi (epsStar2_mem_Ioo hm₀0 hm₀1).2) (lt_trans hpa.1 hTgt)
      obtain ⟨m₁, m₂, _, h12, _, hiff⟩ := hpa.2.2.2.2 T hTgt
      exact ⟨hT, hpc, ncard_eq_two_of_pair ⟨m₁, m₂, h12, hiff⟩⟩
  · obtain ⟨hm₀_e2, _, he3_mid⟩ := epsStar2_lt_epsStar3 hm₀0 hm₀1
    have hpb := prop_unpolarizedCoherent_case_iii_b hm₀0 hm₀1 hlo hhi
    rcases hT_or with ⟨hTs, hTlt2⟩ | hTgt3
    · obtain ⟨hT, hpc⟩ := hpc_gt (lt_trans hm₀_e2 hlo) (lt_trans hhi he3_mid) hTs
      obtain ⟨m₁, m₂, _, h12, _, hiff⟩ := hpb.2.2.2.2.1 T hTs hTlt2
      exact ⟨hT, hpc, ncard_eq_two_of_pair ⟨m₁, m₂, h12, hiff⟩⟩
    · obtain ⟨hT, hpc⟩ := hpc_gt (lt_trans hm₀_e2 hlo) (lt_trans hhi he3_mid)
        (lt_trans (lt_trans hpb.1 hpb.2.1) hTgt3)
      obtain ⟨m₁, m₂, _, h12, _, hiff⟩ := hpb.2.2.2.2.2.2.2.2 T hTgt3
      exact ⟨hT, hpc, ncard_eq_two_of_pair ⟨m₁, m₂, h12, hiff⟩⟩
  · obtain ⟨hm₀_e2, he2_e3, _⟩ := epsStar2_lt_epsStar3 hm₀0 hm₀1
    obtain ⟨hT, hpc⟩ := hpc_gt (lt_of_lt_of_le (lt_trans hm₀_e2 he2_e3) hlo) hhi hTs
    rcases eq_or_lt_of_le hlo with hcrit | hsup
    · subst hcrit
      obtain ⟨m₁, m₂, _, h12, _, hiff⟩ :=
        (prop_unpolarizedCoherent_case_iii_c_crit hm₀0 hm₀1).2.2.2 T hTs (hne rfl)
      exact ⟨hT, hpc, ncard_eq_two_of_pair ⟨m₁, m₂, h12, hiff⟩⟩
    · obtain ⟨m₁, m₂, _, h12, _, hiff⟩ :=
        prop_unpolarizedCoherent_case_iii_c_gt hm₀0 hm₀1 hsup hhi T hTs
      exact ⟨hT, hpc, ncard_eq_two_of_pair ⟨m₁, m₂, h12, hiff⟩⟩

private lemma coherent_counts_2_1 {ε T m₀ : ℝ}
    (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1) (hε_lo : epsStar1 m₀ < ε) (hε1 : ε < 1)
    (hTc : tc1 ε m₀ < T) (hTs : ε < (1 + m₀) / 2 → T < tStar ε m₀) :
    0 < ε ∧ 0 < T ∧ {m | IsPolarizedCoherentEq ε T m₀ m}.ncard = 2 ∧
      {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard = 1 := by
  have hm₀ε : m₀ < ε := lt_trans (epsStar1_mem_Ioo hm₀0 hm₀1).1 hε_lo
  have hε0 : 0 < ε := lt_trans hm₀0 hm₀ε
  by_cases hhalf : ε < (1 + m₀) / 2
  · have hp := prop_polarizedCoherent_case_iii_gt_epsStar1 hm₀0.le hm₀1 hε_lo hhalf
    have hT : 0 < T := lt_trans hp.1 hTc
    exact ⟨hε0, hT, ncard_eq_two_of_pair (hp.2.2.2.2.1 T hTc (hTs hhalf)),
      (finite_and_ncard_eq_one_of_existsUnique
        (prop_unpolarizedCoherent_case_iii_lt_tStar hm₀0 hm₀ε hhalf hT (hTs hhalf)).1).2⟩
  · push Not at hhalf
    have hp := prop_polarizedCoherent_case_ii hε0 hε1 hhalf
    have hT : 0 < T := lt_trans hp.1 hTc
    exact ⟨hε0, hT, ncard_eq_two_of_pair (hp.2.2.2 T hTc),
      (finite_and_ncard_eq_one_of_existsUnique
        ((prop_unpolarizedCoherent_case_ii hm₀0 hm₀1 hhalf).1 T hT).1).2⟩

private lemma incoherent_counts_0_0 {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T) (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hTc : T < tc1 ε (-m₀)) :
    {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard = 0 ∧
      {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard = 0 := by
  by_cases hhalf : (1 - m₀) / 2 ≤ ε
  · exact ⟨ncard_eq_zero_of_not_exists
        ((prop_polarizedIncoherent_case_i hε0 hε1 hm₀0.le hhalf).2.1 T hT hTc),
      ncard_eq_zero_of_not_exists
        (prop_unpolarizedIncoherent_case_i hm₀0.le hm₀1.le hε0 hhalf hT)⟩
  · push Not at hhalf
    have hp := prop_polarizedIncoherent_case_ii hε0 hε1 hm₀0.le hhalf
    have hlt_s : T < tStar ε (-m₀) := lt_trans hTc hp.2.1
    obtain ⟨hno, hbnd⟩ :=
      prop_unpolarizedIncoherent_case_ii_le_tStar hm₀0.le hm₀1.le hε0 hhalf hT hlt_s.le
    refine ⟨ncard_eq_zero_of_not_exists (hp.2.2.1 T hT hTc),
      ncard_eq_zero_of_not_exists fun ⟨m, hm⟩ ↦ ?_⟩
    obtain ⟨hm_ico, hzm⟩ := isUnpolarizedIncoherentEq_iff.mp hm
    rcases eq_or_lt_of_le hm_ico.1 with rfl | hm_gt
    · exact hlt_s.ne (hbnd.mp hm)
    · exact hno m ⟨hm_gt, hm_ico.2⟩ hzm

private lemma incoherent_counts_2_0 {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hTc : tc1 ε (-m₀) < T) (hTs : ε < (1 - m₀) / 2 → T < tStar ε (-m₀)) :
    0 < T ∧ {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard = 2 ∧
      {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard = 0 := by
  by_cases hhalf : (1 - m₀) / 2 ≤ ε
  · have hp := prop_polarizedIncoherent_case_i hε0 hε1 hm₀0.le hhalf
    have hT : 0 < T := lt_trans hp.1 hTc
    exact ⟨hT, ncard_eq_two_of_pair (hp.2.2.2 T hTc),
      ncard_eq_zero_of_not_exists
        (prop_unpolarizedIncoherent_case_i hm₀0.le hm₀1.le hε0 hhalf hT)⟩
  · push Not at hhalf
    have hp := prop_polarizedIncoherent_case_ii hε0 hε1 hm₀0.le hhalf
    have hT : 0 < T := lt_trans hp.1 hTc
    have hlt_s : T < tStar ε (-m₀) := hTs hhalf
    obtain ⟨hno, hbnd⟩ :=
      prop_unpolarizedIncoherent_case_ii_le_tStar hm₀0.le hm₀1.le hε0 hhalf hT hlt_s.le
    refine ⟨hT, ncard_eq_two_of_pair (hp.2.2.2.2.1 T hTc hlt_s),
      ncard_eq_zero_of_not_exists fun ⟨m, hm⟩ ↦ ?_⟩
    obtain ⟨hm_ico, hzm⟩ := isUnpolarizedIncoherentEq_iff.mp hm
    rcases eq_or_lt_of_le hm_ico.1 with rfl | hm_gt
    · exact hlt_s.ne (hbnd.mp hm)
    · exact hno m ⟨hm_gt, hm_ico.2⟩ hzm

private lemma incoherent_counts_1_1 {ε T m₀ : ℝ}
    (hε0 : 0 < ε) (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hhalf : ε < (1 - m₀) / 2) (hTs : tStar ε (-m₀) < T) :
    ε < 1 ∧ 0 < T ∧ {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard = 1 ∧
      {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard = 1 := by
  have hε1 : ε < 1 := by linarith
  have hT : 0 < T := lt_trans
    (tStar_pos_and_rad hε0 (by linarith : -m₀ < ε) (by linarith : ε < (1 + -m₀) / 2)).1 hTs
  exact ⟨hε1, hT, (finite_and_ncard_eq_one_of_existsUnique
      ((prop_polarizedIncoherent_case_ii hε0 hε1 hm₀0.le hhalf).2.2.2.2.2 T hTs.le)).2,
    (finite_and_ncard_eq_one_of_existsUnique
      (prop_unpolarizedIncoherent_case_ii_gt_tStar hm₀0 hm₀1.le hε0 hhalf hTs).1).2⟩

private lemma eqProfile_of_counts {ε T m₀ : ℝ} {n n₁ n₂ n₃ n₄ : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T) (hm₀0 : 0 < m₀) (hm₀1 : m₀ ≤ 1)
    (h₁ : {m | IsPolarizedCoherentEq ε T m₀ m}.ncard = n₁)
    (h₂ : {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard = n₂)
    (h₃ : {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard = n₃)
    (h₄ : {m | IsUnpolarizedIncoherentEq ε T m₀ m}.ncard = n₄)
    (hn : n = n₁ + n₂ + n₃ + n₄) : eqProfile ε T m₀ = (n, n₁, n₂, n₃, n₄) := by
  rw [eqProfile_apply, ncard_isMFGEquilibrium_eq_sum hε0 hε1 hT hm₀0 hm₀1, h₁, h₂, h₃, h₄, hn]

/-- Parameter locus of Phase Region 1 (total $3$ equilibria: $1$ polarized coherent, $1$ polarized
incoherent, $0$ unpolarized coherent, and $1$ unpolarized incoherent). -/
def InPhaseRegion1 (ε T m₀ : ℝ) : Prop :=
  0 < ε ∧ ε < (1 - m₀) / 2 ∧ tStar ε (-m₀) < T ∧
    ((ε ≤ m₀ ∧ T < tc2 ε m₀) ∨ (m₀ < ε ∧ ε ≤ epsStar2 m₀ ∧ tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨
      (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ tc2 ε m₀ < T ∧ T < tc3 ε m₀))

@[simp] theorem inPhaseRegion1_iff {ε T m₀ : ℝ} :
    InPhaseRegion1 ε T m₀ ↔ 0 < ε ∧ ε < (1 - m₀) / 2 ∧ tStar ε (-m₀) < T ∧
      ((ε ≤ m₀ ∧ T < tc2 ε m₀) ∨ (m₀ < ε ∧ ε ≤ epsStar2 m₀ ∧ tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨
        (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ tc2 ε m₀ < T ∧ T < tc3 ε m₀)) := by rfl

/-- Parameter locus of Phase Region 2 (total $5$ equilibria: $1$ polarized coherent, $1$ polarized
incoherent, $2$ unpolarized coherent, and $1$ unpolarized incoherent). -/
def InPhaseRegion2 (ε T m₀ : ℝ) : Prop :=
  0 < ε ∧ ε < (1 - m₀) / 2 ∧ tStar ε (-m₀) < T ∧
    ((ε ≤ epsStar2 m₀ ∧ tc2 ε m₀ < T) ∨
      (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ ((tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨ tc3 ε m₀ < T)) ∨
      (epsStar3 m₀ ≤ ε ∧ ε < (1 + m₀) / 2 ∧ tStar ε m₀ < T ∧ (ε = epsStar3 m₀ → T ≠ 1 / (2 * ε))))

@[simp] theorem inPhaseRegion2_iff {ε T m₀ : ℝ} :
    InPhaseRegion2 ε T m₀ ↔ 0 < ε ∧ ε < (1 - m₀) / 2 ∧ tStar ε (-m₀) < T ∧
      ((ε ≤ epsStar2 m₀ ∧ tc2 ε m₀ < T) ∨
        (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ ((tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨ tc3 ε m₀ < T)) ∨
        (epsStar3 m₀ ≤ ε ∧ ε < (1 + m₀) / 2 ∧ tStar ε m₀ < T ∧
          (ε = epsStar3 m₀ → T ≠ 1 / (2 * ε)))) := by rfl

/-- Parameter locus of Phase Region 3 (total $5$ equilibria: $1$ polarized coherent, $2$ polarized
incoherent, $2$ unpolarized coherent, and $0$ unpolarized incoherent). -/
def InPhaseRegion3 (ε T m₀ : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ tc1 ε (-m₀) < T ∧ (ε < (1 - m₀) / 2 → T < tStar ε (-m₀)) ∧
    ((ε ≤ epsStar2 m₀ ∧ tc2 ε m₀ < T) ∨
      (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ ((tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨ tc3 ε m₀ < T)) ∨
      (epsStar3 m₀ ≤ ε ∧ ε < (1 + m₀) / 2 ∧ tStar ε m₀ < T ∧ (ε = epsStar3 m₀ → T ≠ 1 / (2 * ε))))

@[simp] theorem inPhaseRegion3_iff {ε T m₀ : ℝ} :
    InPhaseRegion3 ε T m₀ ↔
      0 < ε ∧ ε < 1 ∧ tc1 ε (-m₀) < T ∧ (ε < (1 - m₀) / 2 → T < tStar ε (-m₀)) ∧
        ((ε ≤ epsStar2 m₀ ∧ tc2 ε m₀ < T) ∨
          (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ ((tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨ tc3 ε m₀ < T)) ∨
          (epsStar3 m₀ ≤ ε ∧ ε < (1 + m₀) / 2 ∧ tStar ε m₀ < T ∧
            (ε = epsStar3 m₀ → T ≠ 1 / (2 * ε)))) := by rfl

/-- Parameter locus of Phase Region 4 (total $5$ equilibria: $2$ polarized coherent, $2$ polarized
incoherent, $1$ unpolarized coherent, and $0$ unpolarized incoherent). -/
def InPhaseRegion4 (ε T m₀ : ℝ) : Prop :=
  epsStar1 m₀ < ε ∧ ε < 1 ∧ tc1 ε m₀ < T ∧ (ε < (1 + m₀) / 2 → T < tStar ε m₀) ∧
    tc1 ε (-m₀) < T ∧ (ε < (1 - m₀) / 2 → T < tStar ε (-m₀))

@[simp] theorem inPhaseRegion4_iff {ε T m₀ : ℝ} :
    InPhaseRegion4 ε T m₀ ↔
      epsStar1 m₀ < ε ∧ ε < 1 ∧ tc1 ε m₀ < T ∧ (ε < (1 + m₀) / 2 → T < tStar ε m₀) ∧
        tc1 ε (-m₀) < T ∧ (ε < (1 - m₀) / 2 → T < tStar ε (-m₀)) := by rfl

/-- Parameter locus of Phase Region 5 (total $3$ equilibria: $1$ polarized coherent, $2$ polarized
incoherent, $0$ unpolarized coherent, and $0$ unpolarized incoherent). -/
def InPhaseRegion5 (ε T m₀ : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ tc1 ε (-m₀) < T ∧ (ε < (1 - m₀) / 2 → T < tStar ε (-m₀)) ∧
    ((ε ≤ m₀ ∧ T < tc2 ε m₀) ∨ (m₀ < ε ∧ ε ≤ epsStar2 m₀ ∧ tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨
      (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ tc2 ε m₀ < T ∧ T < tc3 ε m₀))

@[simp] theorem inPhaseRegion5_iff {ε T m₀ : ℝ} :
    InPhaseRegion5 ε T m₀ ↔
      0 < ε ∧ ε < 1 ∧ tc1 ε (-m₀) < T ∧ (ε < (1 - m₀) / 2 → T < tStar ε (-m₀)) ∧
        ((ε ≤ m₀ ∧ T < tc2 ε m₀) ∨ (m₀ < ε ∧ ε ≤ epsStar2 m₀ ∧ tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨
          (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ tc2 ε m₀ < T ∧ T < tc3 ε m₀)) := by rfl

/-- Parameter locus of Phase Region 6 (unique equilibrium, which is polarized coherent). -/
def InPhaseRegion6 (ε T m₀ : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ 0 < T ∧ T < tc1 ε (-m₀) ∧
    ((ε ≤ m₀ ∧ T < tc2 ε m₀) ∨ (m₀ < ε ∧ ε ≤ epsStar2 m₀ ∧ tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨
      (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ tc2 ε m₀ < T ∧ T < tc3 ε m₀))

@[simp] theorem inPhaseRegion6_iff {ε T m₀ : ℝ} :
    InPhaseRegion6 ε T m₀ ↔ 0 < ε ∧ ε < 1 ∧ 0 < T ∧ T < tc1 ε (-m₀) ∧
      ((ε ≤ m₀ ∧ T < tc2 ε m₀) ∨ (m₀ < ε ∧ ε ≤ epsStar2 m₀ ∧ tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨
        (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ tc2 ε m₀ < T ∧ T < tc3 ε m₀)) := by rfl

/-- Parameter locus of Phase Region 7 (total $3$ equilibria, all coherent: $1$ polarized coherent
and $2$ unpolarized coherent). -/
def InPhaseRegion7 (ε T m₀ : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ 0 < T ∧ T < tc1 ε (-m₀) ∧
    ((ε ≤ epsStar2 m₀ ∧ tc2 ε m₀ < T) ∨
      (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ ((tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨ tc3 ε m₀ < T)) ∨
      (epsStar3 m₀ ≤ ε ∧ ε < (1 + m₀) / 2 ∧ tStar ε m₀ < T ∧ (ε = epsStar3 m₀ → T ≠ 1 / (2 * ε))))

@[simp] theorem inPhaseRegion7_iff {ε T m₀ : ℝ} :
    InPhaseRegion7 ε T m₀ ↔ 0 < ε ∧ ε < 1 ∧ 0 < T ∧ T < tc1 ε (-m₀) ∧
      ((ε ≤ epsStar2 m₀ ∧ tc2 ε m₀ < T) ∨
        (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ ((tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨ tc3 ε m₀ < T)) ∨
        (epsStar3 m₀ ≤ ε ∧ ε < (1 + m₀) / 2 ∧ tStar ε m₀ < T ∧
          (ε = epsStar3 m₀ → T ≠ 1 / (2 * ε)))) := by rfl

/-- Parameter locus of Phase Region 8 (total $3$ equilibria, all coherent: $2$ polarized coherent
and $1$ unpolarized coherent). -/
def InPhaseRegion8 (ε T m₀ : ℝ) : Prop :=
  epsStar1 m₀ < ε ∧ ε < 1 ∧ tc1 ε m₀ < T ∧ T < tc1 ε (-m₀) ∧ (ε < (1 + m₀) / 2 → T < tStar ε m₀)

@[simp] theorem inPhaseRegion8_iff {ε T m₀ : ℝ} :
    InPhaseRegion8 ε T m₀ ↔ epsStar1 m₀ < ε ∧ ε < 1 ∧ tc1 ε m₀ < T ∧ T < tc1 ε (-m₀) ∧
      (ε < (1 + m₀) / 2 → T < tStar ε m₀) := by rfl

/-- Parameter locus of Phase Region 9 (unique equilibrium, which is unpolarized coherent). -/
def InPhaseRegion9 (ε T m₀ : ℝ) : Prop :=
  0 < T ∧ ((m₀ < ε ∧ ε ≤ epsStar1 m₀ ∧ T < tStar ε m₀) ∨ (epsStar1 m₀ < ε ∧ ε < 1 ∧ T < tc1 ε m₀))

@[simp] theorem inPhaseRegion9_iff {ε T m₀ : ℝ} :
    InPhaseRegion9 ε T m₀ ↔ 0 < T ∧ ((m₀ < ε ∧ ε ≤ epsStar1 m₀ ∧ T < tStar ε m₀) ∨
      (epsStar1 m₀ < ε ∧ ε < 1 ∧ T < tc1 ε m₀)) := by rfl

/-- Equilibrium typology `(3, 1, 1, 0, 1)` on `InPhaseRegion1` for $0 < m_0 < 1$. -/
theorem eqProfile_of_inPhaseRegion1 {ε T m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : InPhaseRegion1 ε T m₀) : eqProfile ε T m₀ = (3, 1, 1, 0, 1) := by
  obtain ⟨hε0, hhalf, hTs, hcoh⟩ := inPhaseRegion1_iff.mp h
  obtain ⟨hε1, hT, hpi, hui⟩ := incoherent_counts_1_1 hε0 hm₀0 hm₀1 hhalf hTs
  obtain ⟨hpc, huc⟩ := coherent_counts_1_0 hε0 hε1 hT hm₀0 hm₀1 hcoh
  exact eqProfile_of_counts hε0 hε1 hT hm₀0 hm₀1.le hpc hpi huc hui rfl

/-- Equilibrium typology `(5, 1, 1, 2, 1)` on `InPhaseRegion2` for $0 < m_0 < 1$. -/
theorem eqProfile_of_inPhaseRegion2 {ε T m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : InPhaseRegion2 ε T m₀) : eqProfile ε T m₀ = (5, 1, 1, 2, 1) := by
  obtain ⟨hε0, hhalf, hTs, hcoh⟩ := inPhaseRegion2_iff.mp h
  obtain ⟨hε1, hT, hpi, hui⟩ := incoherent_counts_1_1 hε0 hm₀0 hm₀1 hhalf hTs
  obtain ⟨_, hpc, huc⟩ := coherent_counts_1_2 hε0 hε1 hm₀0 hm₀1 hcoh
  exact eqProfile_of_counts hε0 hε1 hT hm₀0 hm₀1.le hpc hpi huc hui rfl

/-- Equilibrium typology `(5, 1, 2, 2, 0)` on `InPhaseRegion3` for $0 < m_0 < 1$. -/
theorem eqProfile_of_inPhaseRegion3 {ε T m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : InPhaseRegion3 ε T m₀) : eqProfile ε T m₀ = (5, 1, 2, 2, 0) := by
  obtain ⟨hε0, hε1, hTc, hTs, hcoh⟩ := inPhaseRegion3_iff.mp h
  obtain ⟨hT, hpi, hui⟩ := incoherent_counts_2_0 hε0 hε1 hm₀0 hm₀1 hTc hTs
  obtain ⟨_, hpc, huc⟩ := coherent_counts_1_2 hε0 hε1 hm₀0 hm₀1 hcoh
  exact eqProfile_of_counts hε0 hε1 hT hm₀0 hm₀1.le hpc hpi huc hui rfl

/-- Equilibrium typology `(5, 2, 2, 1, 0)` on `InPhaseRegion4` for $0 < m_0 < 1$. -/
theorem eqProfile_of_inPhaseRegion4 {ε T m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : InPhaseRegion4 ε T m₀) : eqProfile ε T m₀ = (5, 2, 2, 1, 0) := by
  obtain ⟨hε_lo, hε1, hTc_p, hTs_p, hTc_n, hTs_n⟩ := inPhaseRegion4_iff.mp h
  obtain ⟨hε0, hT, hpc, huc⟩ := coherent_counts_2_1 hm₀0 hm₀1 hε_lo hε1 hTc_p hTs_p
  obtain ⟨_, hpi, hui⟩ := incoherent_counts_2_0 hε0 hε1 hm₀0 hm₀1 hTc_n hTs_n
  exact eqProfile_of_counts hε0 hε1 hT hm₀0 hm₀1.le hpc hpi huc hui rfl

/-- Equilibrium typology `(3, 1, 2, 0, 0)` on `InPhaseRegion5` for $0 < m_0 < 1$. -/
theorem eqProfile_of_inPhaseRegion5 {ε T m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : InPhaseRegion5 ε T m₀) : eqProfile ε T m₀ = (3, 1, 2, 0, 0) := by
  obtain ⟨hε0, hε1, hTc, hTs, hcoh⟩ := inPhaseRegion5_iff.mp h
  obtain ⟨hT, hpi, hui⟩ := incoherent_counts_2_0 hε0 hε1 hm₀0 hm₀1 hTc hTs
  obtain ⟨hpc, huc⟩ := coherent_counts_1_0 hε0 hε1 hT hm₀0 hm₀1 hcoh
  exact eqProfile_of_counts hε0 hε1 hT hm₀0 hm₀1.le hpc hpi huc hui rfl

/-- Equilibrium typology `(1, 1, 0, 0, 0)` on `InPhaseRegion6` for $0 < m_0 < 1$. -/
theorem eqProfile_of_inPhaseRegion6 {ε T m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : InPhaseRegion6 ε T m₀) : eqProfile ε T m₀ = (1, 1, 0, 0, 0) := by
  obtain ⟨hε0, hε1, hT, hTc, hcoh⟩ := inPhaseRegion6_iff.mp h
  obtain ⟨hpi, hui⟩ := incoherent_counts_0_0 hε0 hε1 hT hm₀0 hm₀1 hTc
  obtain ⟨hpc, huc⟩ := coherent_counts_1_0 hε0 hε1 hT hm₀0 hm₀1 hcoh
  exact eqProfile_of_counts hε0 hε1 hT hm₀0 hm₀1.le hpc hpi huc hui rfl

/-- Equilibrium typology `(3, 1, 0, 2, 0)` on `InPhaseRegion7` for $0 < m_0 < 1$. -/
theorem eqProfile_of_inPhaseRegion7 {ε T m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : InPhaseRegion7 ε T m₀) : eqProfile ε T m₀ = (3, 1, 0, 2, 0) := by
  obtain ⟨hε0, hε1, hT, hTc, hcoh⟩ := inPhaseRegion7_iff.mp h
  obtain ⟨hpi, hui⟩ := incoherent_counts_0_0 hε0 hε1 hT hm₀0 hm₀1 hTc
  obtain ⟨_, hpc, huc⟩ := coherent_counts_1_2 hε0 hε1 hm₀0 hm₀1 hcoh
  exact eqProfile_of_counts hε0 hε1 hT hm₀0 hm₀1.le hpc hpi huc hui rfl

/-- Equilibrium typology `(3, 2, 0, 1, 0)` on `InPhaseRegion8` for $0 < m_0 < 1$. -/
theorem eqProfile_of_inPhaseRegion8 {ε T m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : InPhaseRegion8 ε T m₀) : eqProfile ε T m₀ = (3, 2, 0, 1, 0) := by
  obtain ⟨hε_lo, hε1, hTc_p, hTc_n, hTs_p⟩ := inPhaseRegion8_iff.mp h
  obtain ⟨hε0, hT, hpc, huc⟩ := coherent_counts_2_1 hm₀0 hm₀1 hε_lo hε1 hTc_p hTs_p
  obtain ⟨hpi, hui⟩ := incoherent_counts_0_0 hε0 hε1 hT hm₀0 hm₀1 hTc_n
  exact eqProfile_of_counts hε0 hε1 hT hm₀0 hm₀1.le hpc hpi huc hui rfl

/-- Equilibrium typology `(1, 0, 0, 1, 0)` on `InPhaseRegion9` for $0 < m_0 < 1$. -/
theorem eqProfile_of_inPhaseRegion9 {ε T m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (h : InPhaseRegion9 ε T m₀) : eqProfile ε T m₀ = (1, 0, 0, 1, 0) := by
  obtain ⟨hT, hcases⟩ := inPhaseRegion9_iff.mp h
  rcases hcases with ⟨hlo, hhi, hTs⟩ | ⟨hlo, hhi, hTc⟩
  · have hε0 : 0 < ε := lt_trans hm₀0 hlo
    have hε_mid : ε < (1 + m₀) / 2 := lt_of_le_of_lt hhi (epsStar1_mem_Ioo hm₀0 hm₀1).2
    have hε1 : ε < 1 := by linarith
    have hno := (prop_polarizedCoherent_case_iii_le_epsStar1 hm₀0 hm₀1 hlo hhi).2.1 T hT hTs.le
    obtain ⟨hpi, hui⟩ := incoherent_counts_0_0 hε0 hε1 hT hm₀0 hm₀1
      (lt_tc1_neg_of_no_polCoh hε0 hε1 hT hm₀0 hm₀1 hno)
    have huc := (finite_and_ncard_eq_one_of_existsUnique
      (prop_unpolarizedCoherent_case_iii_lt_tStar hm₀0 hlo hε_mid hT hTs).1).2
    exact eqProfile_of_counts hε0 hε1 hT hm₀0 hm₀1.le
      (ncard_eq_zero_of_not_exists hno) hpi huc hui rfl
  · have hm₀ε : m₀ < ε := lt_trans (epsStar1_mem_Ioo hm₀0 hm₀1).1 hlo
    have hε0 : 0 < ε := lt_trans hm₀0 hm₀ε
    by_cases hhalf : ε < (1 + m₀) / 2
    · have hp := prop_polarizedCoherent_case_iii_gt_epsStar1 hm₀0.le hm₀1 hlo hhalf
      have hno := hp.2.2.1 T hT hTc
      obtain ⟨hpi, hui⟩ := incoherent_counts_0_0 hε0 hhi hT hm₀0 hm₀1
        (lt_tc1_neg_of_no_polCoh hε0 hhi hT hm₀0 hm₀1 hno)
      have huc := (finite_and_ncard_eq_one_of_existsUnique
        (prop_unpolarizedCoherent_case_iii_lt_tStar hm₀0 hm₀ε hhalf hT (lt_trans hTc hp.2.1)).1).2
      exact eqProfile_of_counts hε0 hhi hT hm₀0 hm₀1.le
        (ncard_eq_zero_of_not_exists hno) hpi huc hui rfl
    · push Not at hhalf
      have hno := (prop_polarizedCoherent_case_ii hε0 hhi hhalf).2.1 T hT hTc
      obtain ⟨hpi, hui⟩ := incoherent_counts_0_0 hε0 hhi hT hm₀0 hm₀1
        (lt_tc1_neg_of_no_polCoh hε0 hhi hT hm₀0 hm₀1 hno)
      have huc := (finite_and_ncard_eq_one_of_existsUnique
        ((prop_unpolarizedCoherent_case_ii hm₀0 hm₀1 hhalf).1 T hT).1).2
      exact eqProfile_of_counts hε0 hhi hT hm₀0 hm₀1.le
        (ncard_eq_zero_of_not_exists hno) hpi huc hui rfl

/-- Exhaustiveness of the nine phase regions: for any $0 < m_0 < 1$, $0 < \epsilon < 1$, and
$T > 0$ off the critical transition curves, $(\epsilon, T)$ belongs to one of `InPhaseRegion1`
through `InPhaseRegion9`. -/
theorem inPhaseRegion_of_noncritical {ε T m₀ : ℝ}
    (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T)
    (hne_tc1_neg : T ≠ tc1 ε (-m₀))
    (hne_tStar_neg : ε < (1 - m₀) / 2 → T ≠ tStar ε (-m₀))
    (hne_tStar : m₀ < ε → ε < (1 + m₀) / 2 → T ≠ tStar ε m₀)
    (hne_tc1 : epsStar1 m₀ < ε → T ≠ tc1 ε m₀)
    (hne_tc2_le : ε ≤ epsStar2 m₀ → T ≠ tc2 ε m₀)
    (hne_tc23 : epsStar2 m₀ < ε → ε < epsStar3 m₀ → T ≠ tc2 ε m₀ ∧ T ≠ tc3 ε m₀)
    (hne_crit3 : ε = epsStar3 m₀ → T ≠ 1 / (2 * ε)) :
    InPhaseRegion1 ε T m₀ ∨ InPhaseRegion2 ε T m₀ ∨ InPhaseRegion3 ε T m₀ ∨
      InPhaseRegion4 ε T m₀ ∨ InPhaseRegion5 ε T m₀ ∨ InPhaseRegion6 ε T m₀ ∨
      InPhaseRegion7 ε T m₀ ∨ InPhaseRegion8 ε T m₀ ∨ InPhaseRegion9 ε T m₀ := by
  have hsplit :
      ((ε ≤ m₀ ∧ T < tc2 ε m₀) ∨
        (m₀ < ε ∧ ε ≤ epsStar2 m₀ ∧ tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨
        (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ tc2 ε m₀ < T ∧ T < tc3 ε m₀)) ∨
      ((ε ≤ epsStar2 m₀ ∧ tc2 ε m₀ < T) ∨
        (epsStar2 m₀ < ε ∧ ε < epsStar3 m₀ ∧ ((tStar ε m₀ < T ∧ T < tc2 ε m₀) ∨ tc3 ε m₀ < T)) ∨
        (epsStar3 m₀ ≤ ε ∧ ε < (1 + m₀) / 2 ∧ tStar ε m₀ < T ∧
          (ε = epsStar3 m₀ → T ≠ 1 / (2 * ε)))) →
      InPhaseRegion1 ε T m₀ ∨ InPhaseRegion2 ε T m₀ ∨ InPhaseRegion3 ε T m₀ ∨
        InPhaseRegion4 ε T m₀ ∨ InPhaseRegion5 ε T m₀ ∨ InPhaseRegion6 ε T m₀ ∨
        InPhaseRegion7 ε T m₀ ∨ InPhaseRegion8 ε T m₀ ∨ InPhaseRegion9 ε T m₀ := by
    rintro (h10 | h12)
    · rcases lt_or_gt_of_ne hne_tc1_neg with hlt_n | hgt_n
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hε0, hε1, hT, hlt_n, h10⟩)))))
      · by_cases hhalf : ε < (1 - m₀) / 2
        · rcases lt_or_gt_of_ne (hne_tStar_neg hhalf) with hlt_s | hgt_s
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hε0, hε1, hgt_n, fun _ ↦ hlt_s, h10⟩))))
          · exact Or.inl ⟨hε0, hhalf, hgt_s, h10⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hε0, hε1, hgt_n, fun hh ↦ False.elim (hhalf hh), h10⟩))))
    · rcases lt_or_gt_of_ne hne_tc1_neg with hlt_n | hgt_n
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨hε0, hε1, hT, hlt_n, h12⟩))))))
      · by_cases hhalf : ε < (1 - m₀) / 2
        · rcases lt_or_gt_of_ne (hne_tStar_neg hhalf) with hlt_s | hgt_s
          · exact Or.inr (Or.inr (Or.inl ⟨hε0, hε1, hgt_n, fun _ ↦ hlt_s, h12⟩))
          · exact Or.inr (Or.inl ⟨hε0, hhalf, hgt_s, h12⟩)
        · exact Or.inr (Or.inr (Or.inl
            ⟨hε0, hε1, hgt_n, fun hh ↦ False.elim (hhalf hh), h12⟩))
  rcases le_or_gt ε m₀ with hεm | hm₀ε
  · have hle2 : ε ≤ epsStar2 m₀ := le_trans hεm (epsStar2_mem_Ioo hm₀0 hm₀1).1.le
    rcases lt_or_gt_of_ne (hne_tc2_le hle2) with hlt2 | hgt2
    · exact hsplit (Or.inl (Or.inl ⟨hεm, hlt2⟩))
    · exact hsplit (Or.inr (Or.inl ⟨hle2, hgt2⟩))
  · by_cases hmid : ε < (1 + m₀) / 2
    · rcases lt_or_gt_of_ne (hne_tStar hm₀ε hmid) with hlt_s | hgt_s
      · rcases le_or_gt ε (epsStar1 m₀) with hle1 | hgt1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hT, Or.inl ⟨hm₀ε, hle1, hlt_s⟩⟩)))))))
        · rcases lt_or_gt_of_ne (hne_tc1 hgt1) with hlt1 | hgt1_t
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hT, Or.inr ⟨hgt1, hε1, hlt1⟩⟩)))))))
          · rcases lt_or_gt_of_ne hne_tc1_neg with hlt_n | hgt_n
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hgt1, hε1, hgt1_t, hlt_n, fun _ ↦ hlt_s⟩)))))))
            · refine Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hgt1, hε1, hgt1_t, fun _ ↦ hlt_s, hgt_n, fun hhalf ↦ ?_⟩)))
              have hTs_pos := (tStar_pos_and_rad hε0 hm₀ε hmid).1
              have hneg := (consistencyGap_self_tStar hε0 hm₀ε hmid) ▸
                consistencyGap_neg_m₀_lt ε ε hTs_pos.le hm₀0
              exact lt_trans hlt_s (((consistencyGap_self_sign_iff hε0 (by linarith)
                (by linarith) hTs_pos).2.1).mp hneg)
      · rcases le_or_gt ε (epsStar2 m₀) with hle2 | hgt2
        · rcases lt_or_gt_of_ne (hne_tc2_le hle2) with hlt2 | hgt2_t
          · exact hsplit (Or.inl (Or.inr (Or.inl ⟨hm₀ε, hle2, hgt_s, hlt2⟩)))
          · exact hsplit (Or.inr (Or.inl ⟨hle2, hgt2_t⟩))
        · rcases lt_or_ge ε (epsStar3 m₀) with hlt3 | hge3
          · obtain ⟨hne2, hne3⟩ := hne_tc23 hgt2 hlt3
            rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2_t
            · exact hsplit (Or.inr (Or.inr (Or.inl ⟨hgt2, hlt3, Or.inl ⟨hgt_s, hlt2⟩⟩)))
            · rcases lt_or_gt_of_ne hne3 with hlt3_t | hgt3_t
              · exact hsplit (Or.inl (Or.inr (Or.inr ⟨hgt2, hlt3, hgt2_t, hlt3_t⟩)))
              · exact hsplit (Or.inr (Or.inr (Or.inl ⟨hgt2, hlt3, Or.inr hgt3_t⟩)))
          · exact hsplit (Or.inr (Or.inr (Or.inr ⟨hge3, hmid, hgt_s, hne_crit3⟩)))
    · push Not at hmid
      have hgt1 : epsStar1 m₀ < ε := lt_of_lt_of_le (epsStar1_mem_Ioo hm₀0 hm₀1).2 hmid
      rcases lt_or_gt_of_ne (hne_tc1 hgt1) with hlt1 | hgt1_t
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hT, Or.inr ⟨hgt1, hε1, hlt1⟩⟩)))))))
      · rcases lt_or_gt_of_ne hne_tc1_neg with hlt_n | hgt_n
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hgt1, hε1, hgt1_t, hlt_n, fun hh ↦ False.elim (not_lt_of_ge hmid hh)⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hgt1, hε1, hgt1_t, fun hh ↦ False.elim (not_lt_of_ge hmid hh), hgt_n,
              fun hh ↦ False.elim (by linarith)⟩)))

/-! ### Joint realizability at $m_0 = 1 / 4$ and non-monotonicity in $T$ and $\epsilon$ -/

private lemma concaveOn_neg_of_four_points {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc a d) f) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hb : f b < 0) (hc : f c < 0)
    (h1 : (c - a) * f b - (b - a) * f c < 0)
    (h2 : (c - a) * f b - (c - b) * f a < 0)
    (h3 : (d - b) * f c - (d - c) * f b < 0) : ∀ x ∈ Icc a d, f x < 0 := by
  intro x ⟨hax, hxd⟩
  have hb_mem : b ∈ Icc a d := ⟨hab.le, (lt_trans hbc hcd).le⟩
  have hc_mem : c ∈ Icc a d := ⟨(lt_trans hab hbc).le, hcd.le⟩
  rcases lt_or_ge x b with hxb | hbx
  · have hcx : 0 < c - x := by linarith
    have hineq := hf.2 ⟨hax, hxd⟩ hc_mem (div_nonneg (sub_nonneg.mpr hbc.le) hcx.le)
      (div_nonneg (sub_nonneg.mpr hxb.le) hcx.le)
      (by rw [← add_div, sub_add_sub_cancel, div_self hcx.ne'])
    have hcomb : ((c - b) / (c - x)) • x + ((b - x) / (c - x)) • c = b := by
      simp only [smul_eq_mul]; field_simp [hcx.ne']; ring
    rw [hcomb] at hineq; simp only [smul_eq_mul] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hcx.le
    rw [show (c - x) * ((c - b) / (c - x) * f x + (b - x) / (c - x) * f c) =
        (c - b) * f x + (b - x) * f c by field_simp [hcx.ne']] at hmul
    have hp1 := mul_neg_of_pos_of_neg (sub_pos.mpr hxb) h1
    have hp2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax)
      (mul_neg_of_pos_of_neg (sub_pos.mpr hbc) hb).le
    have hid : (b - a) * ((c - x) * f b - (b - x) * f c) =
        (b - x) * ((c - a) * f b - (b - a) * f c) + (x - a) * ((c - b) * f b) := by ring
    have hrhs := neg_of_mul_neg_right (by linarith : (b - a) * ((c - x) * f b - (b - x) * f c) < 0)
      (sub_pos.mpr hab).le
    exact neg_of_mul_neg_right (by linarith : (c - b) * f x < 0) (sub_pos.mpr hbc).le
  · rcases eq_or_lt_of_le hbx with rfl | hbx_lt
    · exact hb
    · rcases le_or_gt x c with hxc | hcx
      · rcases eq_or_lt_of_le hxc with rfl | hxc_lt
        · exact hc
        · have hxa : 0 < x - a := by linarith
          have hineq := hf.2 ⟨le_rfl, (lt_trans hab (lt_trans hbc hcd)).le⟩ ⟨hax, hxd⟩
            (div_nonneg (sub_nonneg.mpr hbx_lt.le) hxa.le)
            (div_nonneg (sub_nonneg.mpr hab.le) hxa.le)
            (by rw [← add_div, sub_add_sub_cancel, div_self hxa.ne'])
          have hcomb : ((x - b) / (x - a)) • a + ((b - a) / (x - a)) • x = b := by
            simp only [smul_eq_mul]; field_simp [hxa.ne']; ring
          rw [hcomb] at hineq; simp only [smul_eq_mul] at hineq
          have hmul := mul_le_mul_of_nonneg_left hineq hxa.le
          rw [show (x - a) * ((x - b) / (x - a) * f a + (b - a) / (x - a) * f x) =
              (x - b) * f a + (b - a) * f x by field_simp [hxa.ne']] at hmul
          have hp1 := mul_neg_of_pos_of_neg (sub_pos.mpr hbx_lt) h2
          have hp2 := mul_neg_of_pos_of_neg (sub_pos.mpr hxc_lt)
            (mul_neg_of_pos_of_neg (sub_pos.mpr hab) hb)
          have hid : (c - b) * ((x - a) * f b - (x - b) * f a) =
              (x - b) * ((c - a) * f b - (c - b) * f a) + (c - x) * ((b - a) * f b) := by ring
          have hrhs := neg_of_mul_neg_right
            (by linarith : (c - b) * ((x - a) * f b - (x - b) * f a) < 0) (sub_pos.mpr hbc).le
          exact neg_of_mul_neg_right (by linarith : (b - a) * f x < 0) (sub_pos.mpr hab).le
      · have hxb' : 0 < x - b := by linarith
        have hineq := hf.2 hb_mem ⟨hax, hxd⟩ (div_nonneg (sub_nonneg.mpr hcx.le) hxb'.le)
          (div_nonneg (sub_nonneg.mpr hbc.le) hxb'.le)
          (by rw [← add_div, sub_add_sub_cancel, div_self hxb'.ne'])
        have hcomb : ((x - c) / (x - b)) • b + ((c - b) / (x - b)) • x = c := by
          simp only [smul_eq_mul]; field_simp [hxb'.ne']; ring
        rw [hcomb] at hineq; simp only [smul_eq_mul] at hineq
        have hmul := mul_le_mul_of_nonneg_left hineq hxb'.le
        rw [show (x - b) * ((x - c) / (x - b) * f b + (c - b) / (x - b) * f x) =
            (x - c) * f b + (c - b) * f x by field_simp [hxb'.ne']] at hmul
        have hp1 := mul_neg_of_pos_of_neg (sub_pos.mpr hcx) h3
        have hp2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxd)
          (mul_neg_of_pos_of_neg (sub_pos.mpr hbc) hc).le
        have hid : (d - c) * ((x - b) * f c - (x - c) * f b) =
            (x - c) * ((d - b) * f c - (d - c) * f b) + (d - x) * ((c - b) * f c) := by ring
        have hrhs := neg_of_mul_neg_right
          (by linarith : (d - c) * ((x - b) * f c - (x - c) * f b) < 0) (sub_pos.mpr hcd).le
        exact neg_of_mul_neg_right (by linarith : (c - b) * f x < 0) (sub_pos.mpr hbc).le

private lemma pol_neg_of_rat {ε T μ b c : ℝ}
    (h : 0 < ε ∧ 0 < T ∧ μ < 1 ∧ ε < b ∧ b < c ∧ c < 1 ∧ polRat b ε T μ < 0 ∧ polRat c ε T μ < 0 ∧
      (c - ε) * polRat b ε T μ - (b - ε) * polRat c ε T μ < 0 ∧
      (c - ε) * polRat b ε T μ - (c - b) * selfRat ε T μ < 0 ∧
      (1 - b) * polRat c ε T μ - (1 - c) * polRat b ε T μ < 0) :
    ∀ m ∈ Ioc ε 1, consistencyGap m ε T μ < 0 := by
  obtain ⟨hε0, hT, hμ1, hab, hbc, hcd, hb, hc, h1, h2, h3⟩ := h
  rw [← polGap_eq_rat hε0 hT hab.le] at hb h1 h2 h3
  rw [← polGap_eq_rat hε0 hT (lt_trans hab hbc).le] at hc h1 h3
  have hself : consistencyGap ε ε T μ = selfRat ε T μ := consistencyGap_self hε0 hT.le
  rw [← hself] at h2
  have hneg := concaveOn_neg_of_four_points
    ((strictConcaveOn_consistencyGap_Ici hε0 hT hμ1).concaveOn.subset (fun m hm ↦ hm.1)
      (convex_Icc ε 1)) hab hbc hcd hb hc h1 h2 h3
  exact fun m hm ↦ hneg m ⟨hm.1.le, hm.2⟩

private lemma ncard_pol_zero_rat {ε T μ b c : ℝ}
    (h : 0 < ε ∧ 0 < T ∧ μ < 1 ∧ ε < b ∧ b < c ∧ c < 1 ∧ polRat b ε T μ < 0 ∧ polRat c ε T μ < 0 ∧
      (c - ε) * polRat b ε T μ - (b - ε) * polRat c ε T μ < 0 ∧
      (c - ε) * polRat b ε T μ - (c - b) * selfRat ε T μ < 0 ∧
      (1 - b) * polRat c ε T μ - (1 - c) * polRat b ε T μ < 0) :
    {m | IsPolarizedCoherentEq ε T μ m}.ncard = 0 :=
  ncard_eq_zero_of_not_exists fun ⟨m, hm⟩ ↦ by
    obtain ⟨hm_ioc, hzm⟩ := isPolarizedCoherentEq_iff.mp hm
    linarith [pol_neg_of_rat h m hm_ioc]

private lemma ncard_polInc_zero_rat {ε T m₀ b c : ℝ}
    (h : 0 < ε ∧ 0 < T ∧ 0 < m₀ ∧ ε < b ∧ b < c ∧ c < 1 ∧
      polRat b ε T (-m₀) < 0 ∧ polRat c ε T (-m₀) < 0 ∧
      (c - ε) * polRat b ε T (-m₀) - (b - ε) * polRat c ε T (-m₀) < 0 ∧
      (c - ε) * polRat b ε T (-m₀) - (c - b) * selfRat ε T (-m₀) < 0 ∧
      (1 - b) * polRat c ε T (-m₀) - (1 - c) * polRat b ε T (-m₀) < 0) :
    {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard = 0 := by
  obtain ⟨hε0, hT, hm₀0, r1, r2, r3, r4, r5, r6, r7, r8⟩ := h
  have hneg := pol_neg_of_rat ⟨hε0, hT, by linarith, r1, r2, r3, r4, r5, r6, r7, r8⟩
  refine ncard_eq_zero_of_not_exists fun ⟨m, hm⟩ ↦ ?_
  obtain ⟨hm_ioc, hzm⟩ := isPolarizedCoherentEq_iff.mp
    ((isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ m).mp hm)
  linarith [hneg (-m) hm_ioc]

private lemma ncard_pol_one_rat {ε T μ : ℝ}
    (h : 0 < ε ∧ ε < 1 ∧ 0 < T ∧ μ < 1 ∧ 0 < selfRat ε T μ) :
    {m | IsPolarizedCoherentEq ε T μ m}.ncard = 1 := by
  obtain ⟨hε0, hε1, hT, hμ1, hpos⟩ := h
  have hself : consistencyGap ε ε T μ = selfRat ε T μ := consistencyGap_self hε0 hT.le
  rw [← hself] at hpos
  obtain ⟨mc, hmc, hzc⟩ := intermediate_value_Icc' hε1.le (continuousOn_polGap_Icc hε0 hT)
    ⟨(consistencyGap_one_neg hε0 hε1 hT hμ1).le, hpos.le⟩
  have hmc_gt : ε < mc := lt_of_le_of_ne hmc.1 (by rintro rfl; linarith)
  refine (finite_and_ncard_eq_one_of_existsUnique ⟨mc,
    isPolarizedCoherentEq_iff.mpr ⟨⟨hmc_gt, hmc.2⟩, hzc⟩, fun m hm ↦ ?_⟩).2
  obtain ⟨hm_ioc, hzm⟩ := isPolarizedCoherentEq_iff.mp hm
  rcases lt_trichotomy m mc with hlt | rfl | hgt
  · linarith [strictConcave_neg_right_of_nonneg_nonpos
      (strictConcaveOn_consistencyGap_Ici hε0 hT hμ1) le_rfl hmc_gt.le hm_ioc.1 hlt hpos.le hzm.le]
  · rfl
  · linarith [strictConcave_neg_right_of_nonneg_nonpos
      (strictConcaveOn_consistencyGap_Ici hε0 hT hμ1) le_rfl hm_ioc.1.le hmc_gt hgt hpos.le hzc.le]

private lemma ncard_pol_two_rat {ε T μ mp : ℝ}
    (h : 0 < ε ∧ ε < 1 ∧ 0 < T ∧ μ < 1 ∧ ε < mp ∧ mp < 1 ∧
      selfRat ε T μ < 0 ∧ 0 < polRat mp ε T μ) :
    {m | IsPolarizedCoherentEq ε T μ m}.ncard = 2 := by
  obtain ⟨hε0, hε1, hT, hμ1, hmp1, hmp2, hneg, hpos⟩ := h
  have hself : consistencyGap ε ε T μ = selfRat ε T μ := consistencyGap_self hε0 hT.le
  rw [← hself] at hneg
  rw [← polGap_eq_rat hε0 hT hmp1.le] at hpos
  have hcont := continuousOn_polGap_Icc (μ := μ) hε0 hT
  obtain ⟨m₁, hm₁, hz₁⟩ := intermediate_value_Icc hmp1.le
    (hcont.mono (Icc_subset_Icc_right hmp2.le)) ⟨hneg.le, hpos.le⟩
  obtain ⟨m₂, hm₂, hz₂⟩ := intermediate_value_Icc' hmp2.le
    (hcont.mono (Icc_subset_Icc_left hmp1.le))
    ⟨(consistencyGap_one_neg hε0 hε1 hT hμ1).le, hpos.le⟩
  have hm₁_gt : ε < m₁ := lt_of_le_of_ne hm₁.1 (by rintro rfl; linarith)
  have hm₁_lt : m₁ < mp := lt_of_le_of_ne hm₁.2 (by rintro rfl; linarith)
  have hm₂_gt : mp < m₂ := lt_of_le_of_ne hm₂.1 (by rintro rfl; linarith)
  have heq₁ : IsPolarizedCoherentEq ε T μ m₁ :=
    isPolarizedCoherentEq_iff.mpr ⟨⟨hm₁_gt, (lt_trans hm₁_lt hmp2).le⟩, hz₁⟩
  have heq₂ : IsPolarizedCoherentEq ε T μ m₂ :=
    isPolarizedCoherentEq_iff.mpr ⟨⟨lt_trans hmp1 hm₂_gt, hm₂.2⟩, hz₂⟩
  refine ncard_eq_two_of_pair ⟨m₁, m₂, lt_trans hm₁_lt hm₂_gt, fun m ↦ ⟨fun hm ↦ ?_, ?_⟩⟩
  · by_contra hne; push Not at hne
    rcases lt_trichotomy m m₁ with h1 | rfl | h1
    · exact polarizedCoherentEq_at_most_two hε0 hT hμ1 hm heq₁ heq₂ h1 (lt_trans hm₁_lt hm₂_gt)
    · exact hne.1 rfl
    · rcases lt_trichotomy m m₂ with h2 | rfl | h2
      · exact polarizedCoherentEq_at_most_two hε0 hT hμ1 heq₁ hm heq₂ h1 h2
      · exact hne.2 rfl
      · exact polarizedCoherentEq_at_most_two hε0 hT hμ1 heq₁ heq₂ hm (lt_trans hm₁_lt hm₂_gt) h2
  · rintro (rfl | rfl); exacts [heq₁, heq₂]

private lemma ncard_polInc_two_rat {ε T m₀ mp : ℝ}
    (h : 0 < ε ∧ ε < 1 ∧ 0 < T ∧ 0 < m₀ ∧ ε < mp ∧ mp < 1 ∧
      selfRat ε T (-m₀) < 0 ∧ 0 < polRat mp ε T (-m₀)) :
    {m | IsPolarizedIncoherentEq ε T m₀ m}.ncard = 2 := by
  obtain ⟨hε0, hε1, hT, hm₀0, r1, r2, r3, r4⟩ := h
  rw [← ncard_pol_two_rat ⟨hε0, hε1, hT, by linarith, r1, r2, r3, r4⟩]
  refine Set.ncard_congr (fun m _ ↦ -m)
    (fun m hm ↦ (isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ m).mp hm)
    (fun _ _ _ _ h ↦ neg_inj.mp h) fun b hb ↦ ⟨-b, ?_, neg_neg b⟩
  exact (isPolarizedIncoherentEq_iff_polarizedCoherent_neg ε T m₀ (-b)).mpr (by simpa using hb)

private lemma unpolGap_eq_rat {m ε T m₀ : ℝ} (hT : 0 ≤ T) (hm : m ∈ Icc (-ε) ε) :
    consistencyGap m ε T m₀ = unpolRat m ε T m₀ :=
  consistencyGap_eq_unpolarized_rat hT hm

private lemma ncard_unpol_zero_rat {ε T m₀ b c : ℝ}
    (h : 0 < ε ∧ 0 < T ∧ 0 < m₀ ∧ 0 < b ∧ b < c ∧ c < ε ∧
      0 < unpolRat b ε T m₀ ∧ 0 < unpolRat c ε T m₀ ∧
      0 < c * unpolRat b ε T m₀ - b * unpolRat c ε T m₀ ∧
      0 < c * unpolRat b ε T m₀ - (c - b) * (m₀ / (ε * T + 1) ^ 2) ∧
      0 < (ε - b) * unpolRat c ε T m₀ - (ε - c) * unpolRat b ε T m₀) :
    {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard = 0 := by
  obtain ⟨hε0, hT, hm₀0, hab, hbc, hcd, hb, hc, h1, h2, h3⟩ := h
  rw [← unpolGap_eq_rat hT.le ⟨(by linarith : -ε ≤ b), (lt_trans hbc hcd).le⟩] at hb h1 h2 h3
  rw [← unpolGap_eq_rat hT.le ⟨(by linarith : -ε ≤ c), hcd.le⟩] at hc h1 h3
  rw [← consistencyGap_zero hε0.le hT.le] at h2
  have hneg := concaveOn_neg_of_four_points
    (strictConvexOn_consistencyGap_Icc hε0 hT hm₀0.le).neg.concaveOn hab hbc hcd
    (neg_neg_of_pos hb) (neg_neg_of_pos hc)
    (by simp only [Pi.neg_apply]; linarith)
    (by simp only [Pi.neg_apply, sub_zero]; linarith)
    (by simp only [Pi.neg_apply]; linarith)
  refine ncard_eq_zero_of_not_exists fun ⟨m, hm⟩ ↦ ?_
  obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp hm
  have hm_neg := hneg m ⟨hm_ioc.1.le, hm_ioc.2⟩
  simp only [Pi.neg_apply] at hm_neg; linarith

private lemma ncard_unpol_one_rat {ε T m₀ : ℝ}
    (h : 0 < ε ∧ 0 < T ∧ 0 < m₀ ∧ selfRat ε T m₀ < 0) :
    {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard = 1 := by
  obtain ⟨hε0, hT, hm₀0, hneg⟩ := h
  have hself : consistencyGap ε ε T m₀ = selfRat ε T m₀ := consistencyGap_self hε0 hT.le
  rw [← hself] at hneg
  have hf0 := consistencyGap_zero_pos hε0.le hT.le hm₀0
  obtain ⟨mc, hmc, hzc⟩ := intermediate_value_Icc' hε0.le
    (continuousOn_consistencyGap_unpol_Icc hε0.le hT.le) ⟨hneg.le, hf0.le⟩
  have hmc0 : 0 < mc := lt_of_le_of_ne hmc.1 (by rintro rfl; linarith)
  have hmcε : mc < ε := lt_of_le_of_ne hmc.2 (by rintro rfl; linarith)
  refine (finite_and_ncard_eq_one_of_existsUnique ⟨mc,
    isUnpolarizedCoherentEq_iff.mpr ⟨⟨hmc0, hmc.2⟩, hzc⟩, fun m hm ↦ ?_⟩).2
  obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp hm
  have hm_lt : m < ε := lt_of_le_of_ne hm_ioc.2 (by rintro rfl; linarith)
  have hconv := (strictConvexOn_consistencyGap_Icc hε0 hT hm₀0.le).neg
  rcases lt_trichotomy m mc with hlt | rfl | hgt
  · have hv := strictConcave_neg_right_of_nonneg_nonpos hconv ⟨hm_ioc.1.le, hm_ioc.2⟩
      ⟨hε0.le, le_rfl⟩ hlt hmcε (neg_nonneg.mpr hzm.le) (neg_nonpos.mpr hzc.symm.le)
    simp only [Pi.neg_apply] at hv; linarith
  · rfl
  · have hv := strictConcave_neg_right_of_nonneg_nonpos hconv ⟨hmc0.le, hmc.2⟩
      ⟨hε0.le, le_rfl⟩ hgt hm_lt (neg_nonneg.mpr hzc.le) (neg_nonpos.mpr hzm.symm.le)
    simp only [Pi.neg_apply] at hv; linarith

private lemma ncard_unpol_two_rat {ε T m₀ mp : ℝ}
    (h : 0 < ε ∧ 0 < T ∧ 0 < m₀ ∧ 0 < mp ∧ mp < ε ∧ 0 < selfRat ε T m₀ ∧ unpolRat mp ε T m₀ < 0) :
    {m | IsUnpolarizedCoherentEq ε T m₀ m}.ncard = 2 := by
  obtain ⟨hε0, hT, hm₀0, hmp1, hmp2, hpos, hneg⟩ := h
  have hself : consistencyGap ε ε T m₀ = selfRat ε T m₀ := consistencyGap_self hε0 hT.le
  rw [← hself] at hpos
  rw [← unpolGap_eq_rat hT.le ⟨by linarith, hmp2.le⟩] at hneg
  have hf0 := consistencyGap_zero_pos hε0.le hT.le hm₀0
  have hcont := continuousOn_consistencyGap_unpol_Icc (m₀ := m₀) hε0.le hT.le
  obtain ⟨m₁, hm₁, hz₁⟩ := intermediate_value_Icc' hmp1.le
    (hcont.mono (Icc_subset_Icc_right hmp2.le)) ⟨hneg.le, hf0.le⟩
  obtain ⟨m₂, hm₂, hz₂⟩ := intermediate_value_Icc hmp2.le
    (hcont.mono (Icc_subset_Icc_left hmp1.le)) ⟨hneg.le, hpos.le⟩
  have hm₁0 : 0 < m₁ := lt_of_le_of_ne hm₁.1 (by rintro rfl; linarith)
  have hm₁p : m₁ < mp := lt_of_le_of_ne hm₁.2 (by rintro rfl; linarith)
  have hm₂p : mp < m₂ := lt_of_le_of_ne hm₂.1 (by rintro rfl; linarith)
  have hm₂ε : m₂ < ε := lt_of_le_of_ne hm₂.2 (by rintro rfl; linarith)
  have heq₁ : IsUnpolarizedCoherentEq ε T m₀ m₁ :=
    isUnpolarizedCoherentEq_iff.mpr ⟨⟨hm₁0, (lt_trans hm₁p hmp2).le⟩, hz₁⟩
  have heq₂ : IsUnpolarizedCoherentEq ε T m₀ m₂ :=
    isUnpolarizedCoherentEq_iff.mpr ⟨⟨lt_trans hm₁0 (lt_trans hm₁p hm₂p), hm₂ε.le⟩, hz₂⟩
  have hconv := (strictConvexOn_consistencyGap_Icc hε0 hT hm₀0.le).neg
  refine ncard_eq_two_of_pair ⟨m₁, m₂, lt_trans hm₁p hm₂p, fun m ↦ ⟨fun hm ↦ ?_, ?_⟩⟩
  · obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp hm
    by_contra hne; push Not at hne
    rcases lt_trichotomy m m₁ with h1 | rfl | h1
    · exact strictConcave_no_three_zeros hconv ⟨hm_ioc.1.le, hm_ioc.2⟩
        ⟨(lt_trans hm₁0 (lt_trans hm₁p hm₂p)).le, hm₂ε.le⟩ h1 (lt_trans hm₁p hm₂p)
        (neg_eq_zero.mpr hzm) (neg_eq_zero.mpr hz₁) (neg_eq_zero.mpr hz₂)
    · exact hne.1 rfl
    · rcases lt_trichotomy m m₂ with h2 | rfl | h2
      · exact strictConcave_no_three_zeros hconv ⟨hm₁0.le, (lt_trans hm₁p hmp2).le⟩
          ⟨(lt_trans hm₁0 (lt_trans hm₁p hm₂p)).le, hm₂ε.le⟩ h1 h2
          (neg_eq_zero.mpr hz₁) (neg_eq_zero.mpr hzm) (neg_eq_zero.mpr hz₂)
      · exact hne.2 rfl
      · exact strictConcave_no_three_zeros hconv ⟨hm₁0.le, (lt_trans hm₁p hmp2).le⟩
          ⟨hm_ioc.1.le, hm_ioc.2⟩ (lt_trans hm₁p hm₂p) h2
          (neg_eq_zero.mpr hz₁) (neg_eq_zero.mpr hz₂) (neg_eq_zero.mpr hzm)
  · rintro (rfl | rfl); exacts [heq₁, heq₂]

/-- Joint realizability of all nine phase diagram regions and equilibrium typology profiles at the
reference initial bias $m_0 = 1 / 4$. -/
theorem all_nine_profiles_realized_at_quarter :
    (∃ ε ∈ Ioo (0 : ℝ) 1, ∃ T > 0,
      InPhaseRegion1 ε T (1 / 4) ∧ eqProfile ε T (1 / 4) = (3, 1, 1, 0, 1)) ∧
    (∃ ε ∈ Ioo (0 : ℝ) 1, ∃ T > 0,
      InPhaseRegion2 ε T (1 / 4) ∧ eqProfile ε T (1 / 4) = (5, 1, 1, 2, 1)) ∧
    (∃ ε ∈ Ioo (0 : ℝ) 1, ∃ T > 0,
      InPhaseRegion3 ε T (1 / 4) ∧ eqProfile ε T (1 / 4) = (5, 1, 2, 2, 0)) ∧
    (∃ ε ∈ Ioo (0 : ℝ) 1, ∃ T > 0,
      InPhaseRegion4 ε T (1 / 4) ∧ eqProfile ε T (1 / 4) = (5, 2, 2, 1, 0)) ∧
    (∃ ε ∈ Ioo (0 : ℝ) 1, ∃ T > 0,
      InPhaseRegion5 ε T (1 / 4) ∧ eqProfile ε T (1 / 4) = (3, 1, 2, 0, 0)) ∧
    (∃ ε ∈ Ioo (0 : ℝ) 1, ∃ T > 0,
      InPhaseRegion6 ε T (1 / 4) ∧ eqProfile ε T (1 / 4) = (1, 1, 0, 0, 0)) ∧
    (∃ ε ∈ Ioo (0 : ℝ) 1, ∃ T > 0,
      InPhaseRegion7 ε T (1 / 4) ∧ eqProfile ε T (1 / 4) = (3, 1, 0, 2, 0)) ∧
    (∃ ε ∈ Ioo (0 : ℝ) 1, ∃ T > 0,
      InPhaseRegion8 ε T (1 / 4) ∧ eqProfile ε T (1 / 4) = (3, 2, 0, 1, 0)) ∧
    (∃ ε ∈ Ioo (0 : ℝ) 1, ∃ T > 0,
      InPhaseRegion9 ε T (1 / 4) ∧ eqProfile ε T (1 / 4) = (1, 0, 0, 1, 0)) := by
  have hp_lt_tc2 : ∀ {ε T : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεm : ε ≤ 1 / 4) (hT : 0 < T),
      {m | IsUnpolarizedCoherentEq ε T (1 / 4) m}.ncard = 0 → T < tc2 ε (1 / 4) := by
    intro ε T hε0 hε1 hεm hT h0; by_contra hge; push Not at hge
    have hp := prop_unpolarizedCoherent_case_i hε0 hε1 hεm (by norm_num)
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq] at h0; have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.2.1.1).2; omega
    · obtain ⟨m₁, m₂, _, h12, _, hiff⟩ := hp.2.2.2.2 T hgt
      have h2 := ncard_eq_two_of_pair ⟨m₁, m₂, h12, hiff⟩; omega
  have hp_gt_tc2 : ∀ {ε T : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεm : ε ≤ 1 / 4) (hT : 0 < T),
      {m | IsUnpolarizedCoherentEq ε T (1 / 4) m}.ncard = 2 → tc2 ε (1 / 4) < T := by
    intro ε T hε0 hε1 hεm hT h2; by_contra hle; push Not at hle
    have hp := prop_unpolarizedCoherent_case_i hε0 hε1 hεm (by norm_num)
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h0 := ncard_eq_zero_of_not_exists (hp.2.2.1 T hT hlt).1; omega
    · rw [heq] at h2; have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.2.1.1).2; omega
  have hp_coh12 : ∀ {ε T : ℝ} (hlo : 1 / 4 < ε) (hhi : ε < 5 / 8)
      (hTs : tStar ε (1 / 4) < T) (hne : T ≠ 1 / (2 * ε)),
      {m | IsUnpolarizedCoherentEq ε T (1 / 4) m}.ncard = 2 →
      (ε ≤ epsStar2 (1 / 4) ∧ tc2 ε (1 / 4) < T) ∨
        (epsStar2 (1 / 4) < ε ∧ ε < epsStar3 (1 / 4) ∧
          ((tStar ε (1 / 4) < T ∧ T < tc2 ε (1 / 4)) ∨ tc3 ε (1 / 4) < T)) ∨
        (epsStar3 (1 / 4) ≤ ε ∧ ε < (1 + 1 / 4) / 2 ∧ tStar ε (1 / 4) < T ∧
          (ε = epsStar3 (1 / 4) → T ≠ 1 / (2 * ε))) := by
    intro ε T hlo hhi hTs hne h2
    rcases le_or_gt ε (epsStar2 (1 / 4)) with hle2 | hgt2
    · refine Or.inl ⟨hle2, ?_⟩; by_contra hle; push Not at hle
      have hp := prop_unpolarizedCoherent_case_iii_a (by norm_num) (by norm_num) hlo hle2
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h0 := ncard_eq_zero_of_not_exists (hp.2.2.1 T hTs hlt); omega
      · rw [heq] at h2; have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.2.1.1).2; omega
    · rcases lt_or_ge ε (epsStar3 (1 / 4)) with hlt3 | hge3
      · refine Or.inr (Or.inl ⟨hgt2, hlt3, ?_⟩)
        have hp := prop_unpolarizedCoherent_case_iii_b (by norm_num) (by norm_num) hgt2 hlt3
        rcases lt_or_ge T (tc2 ε (1 / 4)) with hlt2 | hge2
        · exact Or.inl ⟨hTs, hlt2⟩
        · refine Or.inr ?_; by_contra hle3; push Not at hle3
          rcases eq_or_lt_of_le hge2 with heq2 | hgt2_t
          · rw [← heq2] at h2
            have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.2.2.2.1.1).2; omega
          · rcases lt_or_eq_of_le hle3 with hlt3_t | heq3
            · have h0 := ncard_eq_zero_of_not_exists (hp.2.2.2.2.2.2.1 T hgt2_t hlt3_t); omega
            · rw [heq3] at h2
              have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.2.2.2.2.2.1.1).2; omega
      · exact Or.inr (Or.inr ⟨hge3, by linarith, hTs, fun _ ↦ hne⟩)
  have hp_gt_tc1_n : ∀ {ε T : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T),
      {m | IsPolarizedIncoherentEq ε T (1 / 4) m}.ncard = 2 → tc1 ε (-(1 / 4 : ℝ)) < T := by
    intro ε T hε0 hε1 hT h2; by_contra hle; push Not at hle
    by_cases hhalf : (1 - (1 / 4 : ℝ)) / 2 ≤ ε
    · have hp := prop_polarizedIncoherent_case_i (m₀ := 1 / 4) hε0 hε1 (by norm_num) hhalf
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h0 := ncard_eq_zero_of_not_exists (hp.2.1 T hT hlt); omega
      · rw [heq] at h2; have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.1).2; omega
    · push Not at hhalf
      have hp := prop_polarizedIncoherent_case_ii (m₀ := 1 / 4) hε0 hε1 (by norm_num) hhalf
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h0 := ncard_eq_zero_of_not_exists (hp.2.2.1 T hT hlt); omega
      · rw [heq] at h2; have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.2.1).2; omega
  have hp_lt_tc1_n : ∀ {ε T : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T),
      {m | IsPolarizedIncoherentEq ε T (1 / 4) m}.ncard = 0 → T < tc1 ε (-(1 / 4 : ℝ)) := by
    intro ε T hε0 hε1 hT h0; by_contra hge; push Not at hge
    by_cases hhalf : (1 - (1 / 4 : ℝ)) / 2 ≤ ε
    · have hp := prop_polarizedIncoherent_case_i (m₀ := 1 / 4) hε0 hε1 (by norm_num) hhalf
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq] at h0; have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.1).2; omega
      · have h2 := ncard_eq_two_of_pair (hp.2.2.2 T hgt); omega
    · push Not at hhalf
      have hp := prop_polarizedIncoherent_case_ii (m₀ := 1 / 4) hε0 hε1 (by norm_num) hhalf
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq] at h0; have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.2.1).2; omega
      · rcases lt_or_ge T (tStar ε (-(1 / 4 : ℝ))) with hlt | hge_s
        · have h2 := ncard_eq_two_of_pair (hp.2.2.2.2.1 T hgt hlt); omega
        · have h1 := (finite_and_ncard_eq_one_of_existsUnique (hp.2.2.2.2.2 T hge_s)).2; omega
  have hp_gt_tc1_p : ∀ {T : ℝ} (hT : 0 < T),
      {m | IsPolarizedCoherentEq (5 / 8) T (1 / 4) m}.ncard = 2 → tc1 (5 / 8) (1 / 4) < T := by
    intro T hT h2; by_contra hle; push Not at hle
    have hp := prop_polarizedCoherent_case_ii (ε := 5 / 8) (m₀ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h0 := ncard_eq_zero_of_not_exists (hp.2.1 T hT hlt); omega
    · rw [heq] at h2; have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.1).2; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hTs_n : tStar (1 / 20) (-(1 / 4 : ℝ)) < 4 :=
      ((consistencyGap_self_sign_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).2.2).mp (by rw [consistencyGap_self (by norm_num) (by norm_num)]; norm_num)
    have hreg : InPhaseRegion1 (1 / 20) 4 (1 / 4) :=
      ⟨by norm_num, by norm_num, hTs_n, Or.inl ⟨by norm_num, hp_lt_tc2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (ncard_unpol_zero_rat (b := 1 / 200) (c := 1 / 100)
          (by norm_num))⟩⟩
    exact ⟨1 / 20, ⟨by norm_num, by norm_num⟩, 4, by norm_num, hreg,
      eqProfile_of_inPhaseRegion1 (by norm_num) (by norm_num) hreg⟩
  · have hTs_n : tStar (1 / 8) (-(1 / 4 : ℝ)) < 30 :=
      ((consistencyGap_self_sign_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).2.2).mp (by rw [consistencyGap_self (by norm_num) (by norm_num)]; norm_num)
    have hle2 : (1 / 8 : ℝ) ≤ epsStar2 (1 / 4) := le_trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
      (epsStar2_mem_Ioo (by norm_num) (by norm_num)).1.le
    have hreg : InPhaseRegion2 (1 / 8) 30 (1 / 4) :=
      ⟨by norm_num, by norm_num, hTs_n, Or.inl ⟨hle2, hp_gt_tc2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (ncard_unpol_two_rat (mp := 3 / 80) (by norm_num))⟩⟩
    exact ⟨1 / 8, ⟨by norm_num, by norm_num⟩, 30, by norm_num, hreg,
      eqProfile_of_inPhaseRegion2 (by norm_num) (by norm_num) hreg⟩
  · have hTs_p : tStar (2 / 5) (1 / 4) < 5 :=
      ((consistencyGap_self_sign_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).2.2).mp (by rw [consistencyGap_self (by norm_num) (by norm_num)]; norm_num)
    have hreg : InPhaseRegion3 (2 / 5) 5 (1 / 4) :=
      ⟨by norm_num, by norm_num, hp_gt_tc1_n (by norm_num) (by norm_num) (by norm_num)
          (ncard_polInc_two_rat (mp := 11 / 20) (by norm_num)),
        fun hh ↦ False.elim (by norm_num at hh), hp_coh12 (by norm_num) (by norm_num) hTs_p
          (by norm_num) (ncard_unpol_two_rat (mp := 6 / 25) (by norm_num))⟩
    exact ⟨2 / 5, ⟨by norm_num, by norm_num⟩, 5, by norm_num, hreg,
      eqProfile_of_inPhaseRegion3 (by norm_num) (by norm_num) hreg⟩
  · have hreg : InPhaseRegion4 (5 / 8) 5 (1 / 4) :=
      ⟨lt_of_lt_of_le (epsStar1_mem_Ioo (by norm_num) (by norm_num)).2 (by norm_num),
        by norm_num, hp_gt_tc1_p (by norm_num) (ncard_pol_two_rat (mp := 3 / 4) (by norm_num)),
        fun hh ↦ False.elim (by norm_num at hh),
        hp_gt_tc1_n (by norm_num) (by norm_num) (by norm_num)
          (ncard_polInc_two_rat (mp := 4 / 5) (by norm_num)),
        fun hh ↦ False.elim (by norm_num at hh)⟩
    exact ⟨5 / 8, ⟨by norm_num, by norm_num⟩, 5, by norm_num, hreg,
      eqProfile_of_inPhaseRegion4 (by norm_num) (by norm_num) hreg⟩
  · have hTs_n : (6 / 5 : ℝ) < tStar (1 / 20) (-(1 / 4 : ℝ)) :=
      ((consistencyGap_self_sign_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).2.1).mp (by rw [consistencyGap_self (by norm_num) (by norm_num)]; norm_num)
    have hreg : InPhaseRegion5 (1 / 20) (6 / 5) (1 / 4) :=
      ⟨by norm_num, by norm_num, hp_gt_tc1_n (by norm_num) (by norm_num) (by norm_num)
          (ncard_polInc_two_rat (mp := 7 / 20) (by norm_num)), fun _ ↦ hTs_n,
        Or.inl ⟨by norm_num, hp_lt_tc2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (ncard_unpol_zero_rat (b := 1 / 200) (c := 1 / 100) (by norm_num))⟩⟩
    exact ⟨1 / 20, ⟨by norm_num, by norm_num⟩, 6 / 5, by norm_num, hreg,
      eqProfile_of_inPhaseRegion5 (by norm_num) (by norm_num) hreg⟩
  · have hreg : InPhaseRegion6 (1 / 20) (1 / 10) (1 / 4) :=
      ⟨by norm_num, by norm_num, by norm_num, hp_lt_tc1_n (by norm_num) (by norm_num) (by norm_num)
          (ncard_polInc_zero_rat (b := 29 / 200) (c := 6 / 25) (by norm_num)),
        Or.inl ⟨by norm_num, hp_lt_tc2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (ncard_unpol_zero_rat (b := 1 / 200) (c := 1 / 100) (by norm_num))⟩⟩
    exact ⟨1 / 20, ⟨by norm_num, by norm_num⟩, 1 / 10, by norm_num, hreg,
      eqProfile_of_inPhaseRegion6 (by norm_num) (by norm_num) hreg⟩
  · have hTs_p : tStar (1 / 2) (1 / 4) < 2 :=
      ((consistencyGap_self_sign_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).2.2).mp (by rw [consistencyGap_self (by norm_num) (by norm_num)]; norm_num)
    have hreg : InPhaseRegion7 (1 / 2) 2 (1 / 4) :=
      ⟨by norm_num, by norm_num, by norm_num, hp_lt_tc1_n (by norm_num) (by norm_num) (by norm_num)
          (ncard_polInc_zero_rat (b := 13 / 20) (c := 7 / 10) (by norm_num)),
        hp_coh12 (by norm_num) (by norm_num) hTs_p (by norm_num)
          (ncard_unpol_two_rat (mp := 3 / 10) (by norm_num))⟩
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 2, by norm_num, hreg,
      eqProfile_of_inPhaseRegion7 (by norm_num) (by norm_num) hreg⟩
  · have hreg : InPhaseRegion8 (5 / 8) 3 (1 / 4) :=
      ⟨lt_of_lt_of_le (epsStar1_mem_Ioo (by norm_num) (by norm_num)).2 (by norm_num),
        by norm_num, hp_gt_tc1_p (by norm_num) (ncard_pol_two_rat (mp := 3 / 4) (by norm_num)),
        hp_lt_tc1_n (by norm_num) (by norm_num) (by norm_num)
          (ncard_polInc_zero_rat (b := 59 / 80) (c := 31 / 40) (by norm_num)),
        fun hh ↦ False.elim (by norm_num at hh)⟩
    exact ⟨5 / 8, ⟨by norm_num, by norm_num⟩, 3, by norm_num, hreg,
      eqProfile_of_inPhaseRegion8 (by norm_num) (by norm_num) hreg⟩
  · have hpc0 := ncard_pol_zero_rat (ε := 1 / 2) (T := 1 / 10) (μ := 1 / 4)
      (b := 11 / 20) (c := 3 / 5) (by norm_num)
    have hTs_p : (1 / 10 : ℝ) < tStar (1 / 2) (1 / 4) :=
      ((consistencyGap_self_sign_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).2.1).mp (by rw [consistencyGap_self (by norm_num) (by norm_num)]; norm_num)
    have hreg : InPhaseRegion9 (1 / 2) (1 / 10) (1 / 4) := by
      refine ⟨by norm_num, ?_⟩
      rcases le_or_gt (1 / 2 : ℝ) (epsStar1 (1 / 4)) with hle1 | hgt1
      · exact Or.inl ⟨by norm_num, hle1, hTs_p⟩
      · refine Or.inr ⟨hgt1, by norm_num, ?_⟩; by_contra hge; push Not at hge
        have hp := prop_polarizedCoherent_case_iii_gt_epsStar1 (m₀ := 1 / 4) (ε := 1 / 2)
          (by norm_num) (by norm_num) hgt1 (by norm_num)
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [← heq] at hpc0; have h1 := (finite_and_ncard_eq_one_of_existsUnique hp.2.2.2.1).2
          omega
        · have h2 := ncard_eq_two_of_pair (hp.2.2.2.2.1 (1 / 10) hgt hTs_p); omega
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 10, by norm_num, hreg,
      eqProfile_of_inPhaseRegion9 (by norm_num) (by norm_num) hreg⟩

/-- Non-monotonicity of the total number of equilibria in the time horizon $T$ at fixed
$\epsilon = 51 / 100$ and $m_0 = 1 / 4$: across $1 / 5 < 4 / 5 < 1 < 2 < 5$, the total equilibrium
count transitions $1 \to 3 \to 1 \to 3 \to 5$. -/
theorem nonMonotone_numEquilibria_in_T :
    eqProfile (51 / 100) (1 / 5) (1 / 4) = (1, 0, 0, 1, 0) ∧
    eqProfile (51 / 100) (4 / 5) (1 / 4) = (3, 1, 0, 2, 0) ∧
    eqProfile (51 / 100) 1 (1 / 4) = (1, 1, 0, 0, 0) ∧
    eqProfile (51 / 100) 2 (1 / 4) = (3, 1, 0, 2, 0) ∧
    eqProfile (51 / 100) 5 (1 / 4) = (5, 1, 2, 2, 0) := by
  have hui0 : ∀ T > 0, {m | IsUnpolarizedIncoherentEq (51 / 100) T (1 / 4) m}.ncard = 0 :=
    fun T hT ↦ ncard_eq_zero_of_not_exists
      (prop_unpolarizedIncoherent_case_i (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT)
  exact ⟨eqProfile_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ncard_pol_zero_rat (b := 11 / 20) (c := 3 / 5) (by norm_num))
      (ncard_polInc_zero_rat (b := 11 / 20) (c := 3 / 5) (by norm_num))
      (ncard_unpol_one_rat (by norm_num)) (hui0 (1 / 5) (by norm_num)) rfl,
    eqProfile_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ncard_pol_one_rat (by norm_num))
      (ncard_polInc_zero_rat (b := 11 / 20) (c := 3 / 5) (by norm_num))
      (ncard_unpol_two_rat (mp := 9 / 20) (by norm_num)) (hui0 (4 / 5) (by norm_num)) rfl,
    eqProfile_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ncard_pol_one_rat (by norm_num))
      (ncard_polInc_zero_rat (b := 11 / 20) (c := 3 / 5) (by norm_num))
      (ncard_unpol_zero_rat (b := 37 / 100) (c := 19 / 50) (by norm_num))
      (hui0 1 (by norm_num)) rfl,
    eqProfile_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ncard_pol_one_rat (by norm_num))
      (ncard_polInc_zero_rat (b := 13 / 20) (c := 7 / 10) (by norm_num))
      (ncard_unpol_two_rat (mp := 3 / 10) (by norm_num)) (hui0 2 (by norm_num)) rfl,
    eqProfile_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ncard_pol_one_rat (by norm_num))
      (ncard_polInc_two_rat (mp := 7 / 10) (by norm_num))
      (ncard_unpol_two_rat (mp := 3 / 10) (by norm_num)) (hui0 5 (by norm_num)) rfl⟩

/-- Non-monotonicity of the total number of equilibria in $\epsilon$ at fixed $T = 3$ and
$m_0 = 1 / 4$: across $1 / 8 < 2 / 5 < 5 / 8 < 4 / 5$, the total equilibrium count transitions
$3 \to 5 \to 3 \to 1$. -/
theorem nonMonotone_numEquilibria_in_eps :
    eqProfile (1 / 8) 3 (1 / 4) = (3, 1, 1, 0, 1) ∧
    eqProfile (2 / 5) 3 (1 / 4) = (5, 1, 2, 2, 0) ∧
    eqProfile (5 / 8) 3 (1 / 4) = (3, 2, 0, 1, 0) ∧
    eqProfile (4 / 5) 3 (1 / 4) = (1, 0, 0, 1, 0) := by
  have hTs_n : tStar (1 / 8) (-(1 / 4 : ℝ)) < 3 :=
    ((consistencyGap_self_sign_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2.2).mp (by rw [consistencyGap_self (by norm_num) (by norm_num)]; norm_num)
  obtain ⟨_, _, hpi1, hui1⟩ :=
    incoherent_counts_1_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hTs_n
  have hui_ge : ∀ {ε : ℝ}, 3 / 8 ≤ ε → {m | IsUnpolarizedIncoherentEq ε 3 (1 / 4) m}.ncard = 0 :=
    fun hge ↦ ncard_eq_zero_of_not_exists
      (prop_unpolarizedIncoherent_case_i (by norm_num) (by norm_num) (by linarith)
        (by linarith) (by norm_num))
  exact ⟨eqProfile_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ncard_pol_one_rat (by norm_num)) hpi1
      (ncard_unpol_zero_rat (b := 1 / 40) (c := 1 / 20) (by norm_num)) hui1 rfl,
    eqProfile_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ncard_pol_one_rat (by norm_num))
      (ncard_polInc_two_rat (mp := 3 / 5) (by norm_num))
      (ncard_unpol_two_rat (mp := 1 / 5) (by norm_num)) (hui_ge (by norm_num)) rfl,
    eqProfile_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ncard_pol_two_rat (mp := 3 / 4) (by norm_num))
      (ncard_polInc_zero_rat (b := 59 / 80) (c := 31 / 40) (by norm_num))
      (ncard_unpol_one_rat (by norm_num)) (hui_ge (by norm_num)) rfl,
    eqProfile_of_counts (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ncard_pol_zero_rat (b := 41 / 50) (c := 21 / 25) (by norm_num))
      (ncard_polInc_zero_rat (b := 41 / 50) (c := 21 / 25) (by norm_num))
      (ncard_unpol_one_rat (by norm_num)) (hui_ge (by norm_num)) rfl⟩

end Papers.arxiv_2107_06667
