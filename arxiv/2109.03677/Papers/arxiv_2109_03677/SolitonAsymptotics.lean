module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03677.OdeCorrespondence
public import Papers.arxiv_2109_03677.OdeLimitsAndEnds

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Soliton ODE and Curvature Asymptotics ($c = 0$)

Formalization of the soliton ($c = 0$) asymptotic classification for nontrivial solutions of
`\eqref{s2}` in $H \cup C$ (`Lemma c40l5`) and in $S$ (`Lemma c40l8`), together with the
consequent curvature asymptotics for self-similar soliton curves on $Q_+^2$
(`Corollary coroc3_4`).

## Main declarations

- `lem_c40l5`: for $c = 0$ and $\psi(0) \in H \cup C$, global right extension
  $\omega_+ = +\infty$, $\lim_{s \to +\infty} \tau(s) = 0$, and
  $\lim_{s \to \omega_-} \tau(s) = +\infty$.
- `lem_c40l8`: for $c = 0$ and $\psi(0) \in S$, endpoint dichotomy at both $\omega_-$ and
  $\omega_+$ between $(\pm \eta, \tau) \to (+\infty, +\infty)$ and global decay
  $(\eta, \tau) \to (0, 0)$.
- `cor_c3_4`: curvature asymptotics at both ends for soliton curves on $Q_+^2$ corresponding to
  nontrivial solutions of `\eqref{s2}` ($c = 0$).

## Source correspondence & errata

- `Self_similar_cone2021.tex` Section 2 (`Lemma c40l5`, `Lemma c40l8`, `Corollary coroc3_4`,
  lines 788–826).
- Proof of `Lemma c40l5` (line 799): the source writes
  $\eta(s) = \tau'(s) - \alpha(s)\tau(s)$ omitting the factor $a$ in $-a\alpha(s)\tau(s)$; the
  formalization uses the exact equation $\eta(s) = a\tau(s)\alpha(s) - \tau'(s)$ from
  `\eqref{s2}`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2109_03677

/-! ### 1. Monotone-Limit, Derivative-Vanishing, and Tail Helpers -/

private lemma exists_tendsto_atTop_of_antitoneOn_bdd {f : ℝ → ℝ} {a L : ℝ}
    (hant : AntitoneOn f (Ici a)) (hbdd : ∀ t ∈ Ici a, L ≤ f t) :
    ∃ l : ℝ, Tendsto f atTop (𝓝 l) := by
  let S : Set ℝ := f '' Ici a
  have hSne : S.Nonempty := ⟨f a, a, mem_Ici.mpr le_rfl, rfl⟩
  have hSbdd : BddBelow S := ⟨L, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  refine ⟨sInf S, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) hε)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hta : t ∈ Ici a := ht₀.trans ht
  have h1 : sInf S ≤ f t := csInf_le hSbdd ⟨t, hta, rfl⟩
  have h2 : f t ≤ f t₀ := hant ht₀ hta ht
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

private lemma exists_tendsto_atTop_of_mono_bdd {f : ℝ → ℝ} {a M : ℝ}
    (hm : MonotoneOn f (Ici a) ∨ AntitoneOn f (Ici a))
    (hbdd : ∀ t ∈ Ici a, |f t| ≤ M) :
    ∃ l : ℝ, Tendsto f atTop (𝓝 l) := by
  rcases hm with hmon | hant
  · obtain ⟨l, hl⟩ := exists_tendsto_atTop_of_antitoneOn_bdd hmon.neg (L := -M) fun t ht ↦ by
      linarith [(abs_le.mp (hbdd t ht)).2]
    exact ⟨-l, by simpa only [neg_neg] using hl.neg⟩
  · exact exists_tendsto_atTop_of_antitoneOn_bdd hant (L := -M) fun t ht ↦
      (abs_le.mp (hbdd t ht)).1

private lemma tendsto_deriv_eq_zero_atTop {f f' : ℝ → ℝ} {a L L' : ℝ}
    (hd : ∀ t ∈ Ici a, HasDerivAt f (f' t) t)
    (hf : Tendsto f atTop (𝓝 L)) (hf' : Tendsto f' atTop (𝓝 L')) : L' = 0 := by
  by_contra hne
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hf (|L'| / 4) (by positivity)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hf' (|L'| / 2) (by positivity)
  let T := max a (max T₁ T₂)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one T)
    (fun t ht ↦ (hd t ((le_max_left a _).trans ht.1)).continuousAt.continuousWithinAt)
    fun t ht ↦ hd t ((le_max_left a _).trans ht.1.le)
  have hdiff : f' ξ = f (T + 1) - f T := by
    have hne1 : T + 1 - T ≠ 0 := by linarith
    rw [eq_div_iff hne1] at hslope
    linarith
  have h1 := hT₁ (T + 1) ((le_max_left T₁ T₂).trans (le_max_right a _) |>.trans (by linarith))
  have h2 := hT₁ T ((le_max_left T₁ T₂).trans (le_max_right a _))
  have h3 := hT₂ ξ (le_trans ((le_max_right T₁ T₂).trans (le_max_right a _)) hξ.1.le)
  rw [Real.dist_eq] at h1 h2 h3
  have htri1 : |f' ξ| ≤ |f (T + 1) - L| + |f T - L| := by
    rw [hdiff, show f (T + 1) - f T = (f (T + 1) - L) - (f T - L) by ring]
    exact abs_sub _ _
  have htri2 : |L'| ≤ |f' ξ - L'| + |f' ξ| := by
    have h := abs_sub (f' ξ) (f' ξ - L')
    rw [sub_sub_cancel] at h
    linarith
  linarith

private lemma not_tendsto_eta_atBot_zero {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} {s₁ : ℝ}
    (hIic : Iic s₁ ⊆ I) (hstrict : StrictAntiOn (fun t ↦ (ψ t).2.2) I)
    (hη_nn : 0 ≤ (ψ s₁).2.2) (hη_lim : Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0)) : False := by
  have hs₁ : s₁ ∈ I := hIic (mem_Iic.mpr le_rfl)
  have hm1_lt : s₁ - 1 < s₁ := sub_one_lt s₁
  have hm1_I : s₁ - 1 ∈ I := hIic (mem_Iic.mpr hm1_lt.le)
  have hm1_pos : 0 < (ψ (s₁ - 1)).2.2 := hη_nn.trans_lt (hstrict hm1_I hs₁ hm1_lt)
  obtain ⟨s, hs_lt, hs_le⟩ := ((hη_lim.eventually (eventually_lt_nhds hm1_pos)).and
    (eventually_le_atBot (s₁ - 1))).exists
  have hs_I : s ∈ I := hIic (mem_Iic.mpr (hs_le.trans hm1_lt.le))
  linarith [hstrict.antitoneOn hs_I hm1_I hs_le]

private lemma not_bdd_on_Iio_of_tendsto_abs_leftEnd {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : Tendsto (fun s ↦ |f s|) (leftEnd I) atTop)
    {sbar : ℝ} (hsbar : sbar ∈ I) : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, |f s| ≤ M := by
  intro ⟨M, hM⟩
  have hne : (leftEnd I).NeBot := leftEnd_neBot hI ⟨sbar, hsbar⟩
  obtain ⟨s, hgt, hs⟩ := ((hf.eventually (eventually_gt_atTop M)).and
    ((leftEnd_hasBasis ⟨sbar, hsbar⟩).mem_iff.mpr ⟨sbar, hsbar, fun _ h ↦ h⟩)).exists
  linarith [hM s hs]

private lemma tendsto_tau_leftEnd_atTop_of_tail {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hsol : IsSsSolOn a 0 ψ I) {s₁ : ℝ} (hs₁ : s₁ ∈ I)
    (hm_α : MonotoneOn (fun t ↦ (ψ t).1) (I ∩ Iio s₁) ∨
      AntitoneOn (fun t ↦ (ψ t).1) (I ∩ Iio s₁))
    (hunbdd_α : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio s₁, |(ψ s).1| ≤ M)
    (hα_nonpos : ∀ᶠ s in leftEnd I, (ψ s).1 ≤ 0)
    (hτ_abs : Tendsto (fun s ↦ |0 + a * (ψ s).2.1|) (leftEnd I) atTop) :
    Tendsto (fun s ↦ (ψ s).2.1) (leftEnd I) atTop := by
  have hne : I.Nonempty := ⟨s₁, hs₁⟩
  have hneBot : (leftEnd I).NeBot := leftEnd_neBot hsol.isOpen hne
  have hcont_α : ContinuousOn (fun t ↦ (ψ t).1) I :=
    continuous_fst.comp_continuousOn hsol.continuousOn
  rcases exists_forall_le_or_ge_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁ hcont_α hm_α
      hunbdd_α with ⟨hmon, _⟩ | ⟨_, htop⟩
  · have hτ_nn : ∀ s ∈ I ∩ Iio s₁, 0 ≤ (ψ s).2.1 := fun s hs ↦
      deriv_nonneg_of_monotoneOn hsol.isOpen hmon (fun t ht ↦ hasDerivAt_alpha hsol ht.1) hs
    have hev_aτ : (fun s ↦ |0 + a * (ψ s).2.1|) =ᶠ[leftEnd I] fun s ↦ a * (ψ s).2.1 := by
      filter_upwards [(leftEnd_hasBasis hne).mem_iff.mpr ⟨s₁, hs₁, fun _ h ↦ h⟩] with s hs
      rw [zero_add, abs_of_nonneg (mul_nonneg ha.le (hτ_nn s hs))]
    have haτ_top : Tendsto (fun s ↦ a * (ψ s).2.1) (leftEnd I) atTop := hτ_abs.congr' hev_aτ
    exact (haτ_top.const_mul_atTop (inv_pos.mpr ha)).congr fun s ↦ by
      rw [inv_mul_cancel_left₀ ha.ne']
  · obtain ⟨u, hu, hge⟩ := htop 1
    have hev_u : ∀ᶠ s in leftEnd I, s ∈ I ∩ Iio u :=
      (leftEnd_hasBasis hne).mem_iff.mpr ⟨u, hu.1, fun _ h ↦ h⟩
    obtain ⟨s, hs_le, hs_u⟩ := (hα_nonpos.and hev_u).exists
    linarith [hge s hs_u]

/-! ### 2. Solitons in $H \cup C$ (`Lemma c40l5`) -/

/-- **Lemma `c40l5`** (`\label{c40l5}`, lines 792–800): for a nontrivial maximal solution $\psi$
of `\eqref{s2}` with $a > 0$, $c = 0$, and $\psi(0) \in H \cup C$, we have $\omega_+ = +\infty$,
$\lim_{s \to +\infty} \tau(s) = 0$, and $\lim_{s \to \omega_-} \tau(s) = +\infty$. -/
theorem lem_c40l5 {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a 0 ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC) :
    Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
    Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) ∧
    Tendsto (fun s ↦ (ψ s).2.1) (leftEnd I) atTop := by
  have hsol := hmax.isSsSolOn
  have h0_all : ψ 0 ∈ setH ∪ setC ∪ setS := Or.inl h0
  have hη_strict := strictAntiOn_eta_of_c_eq_zero ha hsol hnontriv
  have hα_nonpos : ∀ s ∈ I, (ψ s).1 ≤ 0 := fun s hs ↦
    h0.elim (fun hH ↦ (mem_setH_iff.mp (mem_setH_of_isSsSolOn hsol hH hs)).2.le)
      (fun hC ↦ (mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC hs)).2.2.1)
  have hη_nonneg : ∀ s ∈ I, 0 ≤ (ψ s).2.2 := fun s hs ↦
    h0.elim (fun hH ↦ (setH_eta_pos (mem_setH_of_isSsSolOn hsol hH hs)).le)
      (fun hC ↦ (mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC hs)).2.2.2)
  obtain ⟨s₁, hs₁, s₂, hs₂, _, hm₁, hm₂⟩ := (lem_ln6 ha hmax hnontriv h0_all).1 le_rfl
  -- Right tail: `0 ≤ η(s) ≤ η(s₂)` on `I ∩ Ioi s₂`, giving global right extension and `τ → 0`
  have hη_bdd_r : ∃ Mη : ℝ, ∀ s ∈ I ∩ Ioi s₂, |(ψ s).2.2| ≤ Mη :=
    ⟨(ψ s₂).2.2, fun s hs ↦ by
      rw [abs_of_nonneg (hη_nonneg s hs.1)]
      exact (hη_strict hs₂ hs.1 hs.2).le⟩
  obtain ⟨⟨Mτ, hMτ⟩, hIci₂, hunbdd_r⟩ := lem_c41_ii_right ha hmax hnontriv h0_all hs₂ hη_bdd_r
  have hIci₀ : Ici 0 ⊆ I := fun s hs ↦ by
    obtain ⟨t, ht, hst⟩ := not_bddAbove_iff.mp hunbdd_r s
    exact hsol.ordConnected.out hsol.zero_mem ht ⟨hs, hst.le⟩
  have hτ_right : Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) := by
    let b := s₂ + 1
    have hb_gt : s₂ < b := lt_add_one s₂
    have hsub : ∀ t ∈ Ici b, t ∈ I ∩ Ioi s₂ := fun t ht ↦
      ⟨hIci₂ (hb_gt.le.trans (mem_Ici.mp ht)), hb_gt.trans_le (mem_Ici.mp ht)⟩
    have hm_sub : ∀ {g : ℝ → ℝ},
        (MonotoneOn g (I ∩ Ioi s₂) ∨ AntitoneOn g (I ∩ Ioi s₂)) →
        MonotoneOn g (Ici b) ∨ AntitoneOn g (Ici b) := fun hg ↦
      hg.elim (fun m ↦ Or.inl (m.mono hsub)) (fun a' ↦ Or.inr (a'.mono hsub))
    obtain ⟨Lτ, hLτ⟩ :=
      exists_tendsto_atTop_of_mono_bdd (hm_sub hm₂.2.1) fun t ht ↦ hMτ t (hsub t ht)
    obtain ⟨Lη, hLη⟩ := exists_tendsto_atTop_of_mono_bdd (hm_sub hm₂.2.2) fun t ht ↦ by
      rw [abs_of_nonneg (hη_nonneg t (hsub t ht).1)]
      exact (hη_strict hs₂ (hsub t ht).1 (hsub t ht).2).le
    have hη'_lim : Tendsto (fun s ↦ -(0 + a * (ψ s).2.1) * (ψ s).2.1)
        atTop (𝓝 (-(0 + a * Lτ) * Lτ)) :=
      ((tendsto_const_nhds.add (hLτ.const_mul a)).neg).mul hLτ
    have hprod0 : -(0 + a * Lτ) * Lτ = 0 :=
      tendsto_deriv_eq_zero_atTop (fun t ht ↦ hasDerivAt_eta hsol (hsub t ht).1) hLη hη'_lim
    have hLτ0 : Lτ = 0 := by
      have hsq : Lτ ^ 2 = 0 := by nlinarith [ha, hprod0]
      exact sq_eq_zero_iff.mp hsq
    rwa [hLτ0] at hLτ
  -- Left tail: rule out bounded `α` and the `atBot` branch of `lem_g3_left`, then deduce `τ → +∞`
  have hunbdd_α₁ : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio s₁, |(ψ s).1| ≤ Mα := fun ⟨Mα, hMα⟩ ↦ by
    obtain ⟨hIic₁, _, hτ_bot, hτ'_bot⟩ := lem_g2_left ha hmax hnontriv h0_all hs₁ ⟨Mα, hMα⟩
    have hm1_mem : s₁ - 1 ∈ I ∩ Iio s₁ := ⟨hIic₁ (sub_one_lt s₁).le, sub_one_lt s₁⟩
    have hMα_nn : 0 ≤ Mα := (abs_nonneg _).trans (hMα (s₁ - 1) hm1_mem)
    have hmul_lim : Tendsto (fun s ↦ (0 + a * (ψ s).2.1) * (ψ s).1) atBot (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [abs_zero, mul_zero] using hτ_bot.abs.const_mul (a * Mα))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_lt_atBot s₁] with s hs
      have hα_bd := hMα s ⟨hIic₁ hs.le, hs⟩
      rw [Real.norm_eq_abs, zero_add, abs_mul, abs_mul, abs_of_pos ha]
      calc a * |(ψ s).2.1| * |(ψ s).1|
          ≤ a * |(ψ s).2.1| * Mα := by gcongr
        _ = a * Mα * |(ψ s).2.1| := by ring
    have hη_bot : Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0) := by
      have hsub_lim :
          Tendsto (fun s ↦ (0 + a * (ψ s).2.1) * (ψ s).1 - deriv (fun t ↦ (ψ t).2.1) s)
            atBot (𝓝 0) := by
        simpa only [sub_zero] using hmul_lim.sub hτ'_bot
      refine hsub_lim.congr' ?_
      filter_upwards [eventually_lt_atBot s₁] with s hs
      have hd := deriv_tau_eq hsol (hIic₁ hs.le)
      linarith
    exact not_tendsto_eta_atBot_zero hIic₁ hη_strict (hη_nonneg s₁ hs₁) hη_bot
  have hτ_left : Tendsto (fun s ↦ (ψ s).2.1) (leftEnd I) atTop := by
    rcases lem_g3_left ha hmax hnontriv h0_all hs₁ hunbdd_α₁ with
      ⟨_, hτ_abs⟩ | ⟨hIic₁, _, hη_bot, _⟩
    · have hα_ev : ∀ᶠ s in leftEnd I, (ψ s).1 ≤ 0 :=
        (leftEnd_hasBasis ⟨s₁, hs₁⟩).mem_iff.mpr ⟨s₁, hs₁, fun s hs ↦ hα_nonpos s hs.1⟩
      exact tendsto_tau_leftEnd_atTop_of_tail ha hsol hs₁ hm₁.1 hunbdd_α₁ hα_ev hτ_abs
    · exact False.elim (not_tendsto_eta_atBot_zero hIic₁ hη_strict (hη_nonneg s₁ hs₁) hη_bot)
  exact ⟨hIci₀, hunbdd_r, hτ_right, hτ_left⟩

/-! ### 3. Solitons in $S$ (`Lemma c40l8`) -/

private lemma lem_c40l8_left {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a 0 ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (hS : ψ 0 ∈ setS) :
    (Tendsto (fun s ↦ (ψ s).2.2) (leftEnd I) atTop ∧
      Tendsto (fun s ↦ (ψ s).2.1) (leftEnd I) atTop) ∨
    (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧
      Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0) ∧
      Tendsto (fun s ↦ (ψ s).2.1) atBot (𝓝 0)) := by
  have hsol := hmax.isSsSolOn
  have h0 : ψ 0 ∈ setH ∪ setC ∪ setS := Or.inr hS
  have hα_end := ((lem_c40l4extra ha hmax hnontriv).2 le_rfl hS).1
  have hunbdd_α₀ : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio (0 : ℝ), |(ψ s).1| ≤ Mα :=
    not_bdd_on_Iio_of_tendsto_abs_leftEnd hsol.isOpen hα_end hsol.zero_mem
  rcases lem_g3_left ha hmax hnontriv h0 hsol.zero_mem hunbdd_α₀ with
    ⟨hη_abs, hτ_abs⟩ | ⟨hIic, hnb, hη_bot, hcab_bot⟩
  · left
    have hη_strict := strictAntiOn_eta_of_c_eq_zero ha hsol hnontriv
    have hη_top : Tendsto (fun s ↦ (ψ s).2.2) (leftEnd I) atTop := by
      refine hη_abs.congr' ?_
      filter_upwards [(leftEnd_hasBasis ⟨0, hsol.zero_mem⟩).mem_iff.mpr
          ⟨0, hsol.zero_mem, fun _ h ↦ h⟩,
        hη_abs.eventually (eventually_ge_atTop (|(ψ 0).2.2| + 1))] with s hs hη_big
      have hη_gt : (ψ 0).2.2 < (ψ s).2.2 := hη_strict hs.1 hsol.zero_mem hs.2
      have hη_pos : 0 < (ψ s).2.2 := by
        by_contra hle
        rw [abs_of_nonpos (not_lt.mp hle)] at hη_big
        linarith [neg_abs_le (ψ 0).2.2]
      exact abs_of_pos hη_pos
    have hα_nonpos : ∀ᶠ s in leftEnd I, (ψ s).1 ≤ 0 := by
      filter_upwards [(leftEnd_hasBasis ⟨0, hsol.zero_mem⟩).mem_iff.mpr
          ⟨0, hsol.zero_mem, fun _ h ↦ h⟩,
        hη_top.eventually (eventually_ge_atTop (1 : ℝ)),
        hα_end.eventually (eventually_ge_atTop (1 : ℝ))] with s hs hη1 hα1
      have hinv := mem_setS_iff.mp (mem_setS_of_isSsSolOn hsol hS hs.1)
      rw [ssInvariant_def] at hinv
      by_contra hpos
      have hα_pos := not_le.mp hpos
      rw [abs_of_pos hα_pos] at hα1
      nlinarith [sq_nonneg (ψ s).2.1]
    obtain ⟨s₁, hs₁, _, _, _, hm₁, _⟩ := (lem_ln6 ha hmax hnontriv h0).1 le_rfl
    have hunbdd_α₁ := not_bdd_on_Iio_of_tendsto_abs_leftEnd hsol.isOpen hα_end hs₁
    exact ⟨hη_top,
      tendsto_tau_leftEnd_atTop_of_tail ha hsol hs₁ hm₁.1 hunbdd_α₁ hα_nonpos hτ_abs⟩
  · right
    have hτ_bot : Tendsto (fun s ↦ (ψ s).2.1) atBot (𝓝 0) := by
      have hmul : Tendsto (fun s ↦ a⁻¹ * (0 + a * (ψ s).2.1)) atBot (𝓝 0) := by
        simpa only [mul_zero] using hcab_bot.const_mul a⁻¹
      refine hmul.congr fun s ↦ ?_
      rw [zero_add, inv_mul_cancel_left₀ ha.ne']
    exact ⟨hIic, hnb, hη_bot, hτ_bot⟩

/-- **Lemma `c40l8`** (`\label{c40l8}`, lines 804–814): for a nontrivial maximal solution $\psi$
of `\eqref{s2}` with $a > 0$, $c = 0$, and $\psi(0) \in S$:
(i) at $\omega_-$, either $(\eta, \tau) \to (+\infty, +\infty)$ or $\omega_- = -\infty$ and
$(\eta, \tau) \to (0, 0)$;
(ii) at $\omega_+$, either $(-\eta, \tau) \to (+\infty, +\infty)$ or $\omega_+ = +\infty$ and
$(\eta, \tau) \to (0, 0)$. -/
theorem lem_c40l8 {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a 0 ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (hS : ψ 0 ∈ setS) :
    ((Tendsto (fun s ↦ (ψ s).2.2) (leftEnd I) atTop ∧
      Tendsto (fun s ↦ (ψ s).2.1) (leftEnd I) atTop) ∨
     (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧
      Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0) ∧
      Tendsto (fun s ↦ (ψ s).2.1) atBot (𝓝 0))) ∧
    ((Tendsto (fun s ↦ -(ψ s).2.2) (rightEnd I) atTop ∧
      Tendsto (fun s ↦ (ψ s).2.1) (rightEnd I) atTop) ∨
     (Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
      Tendsto (fun s ↦ (ψ s).2.2) atTop (𝓝 0) ∧
      Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0))) := by
  refine ⟨lem_c40l8_left ha hmax hnontriv hS, ?_⟩
  have hS_rev : revSsSol ψ 0 ∈ setS := by
    rw [mem_setS_iff, ssInvariant_rev, neg_zero]
    exact mem_setS_iff.mp hS
  have hne : I.Nonempty := ⟨0, hmax.isSsSolOn.zero_mem⟩
  rcases lem_c40l8_left ha (isMaximalSsSol_rev hmax) (isTrivialSsSol_rev_iff.not.mpr hnontriv)
      hS_rev with ⟨hη_rev, hτ_rev⟩ | ⟨hIic, hnb, hη_rev, hτ_rev⟩
  · left
    exact ⟨(tendsto_leftEnd_rev_iff hne (f := fun s ↦ -(ψ s).2.2)).mp
        (by simpa only [revSsSol_snd_snd] using hη_rev),
      (tendsto_leftEnd_rev_iff hne (f := fun s ↦ (ψ s).2.1)).mp
        (by simpa only [revSsSol_snd_fst] using hτ_rev)⟩
  · right
    refine ⟨fun s hs ↦ by simpa using hIic (show -s ≤ 0 by linarith [mem_Ici.mp hs]),
      fun ⟨B, hB⟩ ↦ hnb ⟨-B, fun u hu ↦ by linarith [hB (show -u ∈ I from hu)]⟩, ?_, ?_⟩
    · simpa only [revSsSol_snd_snd, Function.comp_def, neg_neg, neg_zero] using
        (hη_rev.comp tendsto_neg_atTop_atBot).neg
    · simpa only [revSsSol_snd_fst, Function.comp_def, neg_neg] using
        hτ_rev.comp tendsto_neg_atTop_atBot

/-! ### 4. Curvature Asymptotics for Soliton Curves (`Corollary coroc3_4`) -/

/-- **Corollary `coroc3_4`** (`\label{coroc3_4}`, lines 818–826): for any smooth spacelike curve
$X : I \to Q_+^2$ with curvature $k(s) = a \tau(s)$ ($a > 0$) corresponding to a nontrivial
maximal solution $\psi$ of `\eqref{s2}` ($c = 0$) with $\psi(0) \in H \cup C \cup S$
(generalizing the arc-length-parametrized statement; `curvature` is parameterization-invariant):
(i) if $\psi(0) \in H \cup C$, then $\omega_+ = +\infty$, $\lim_{s \to \omega_-} k(s) = +\infty$,
and $\lim_{s \to +\infty} k(s) = 0$;
(ii) if $\psi(0) \in S$, then at each end of $I$, $k(s)$ tends to $+\infty$ or converges to $0$.
-/
theorem cor_c3_4 {a : ℝ} {X : ℝ → Fin 3 → ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (ha : 0 < a)
    (hmax : IsMaximalSsSol a 0 ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) (hk : ∀ s ∈ I, curvature X s = a * (ψ s).2.1) :
    (ψ 0 ∈ setH ∪ setC →
      Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
      Tendsto (curvature X) (leftEnd I) atTop ∧
      Tendsto (curvature X) atTop (𝓝 0)) ∧
    (ψ 0 ∈ setS →
      (Tendsto (curvature X) (leftEnd I) atTop ∨
        (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧ Tendsto (curvature X) atBot (𝓝 0))) ∧
      (Tendsto (curvature X) (rightEnd I) atTop ∨
        (Ici 0 ⊆ I ∧ ¬ BddAbove I ∧ Tendsto (curvature X) atTop (𝓝 0)))) := by
  have hk_l : (fun s ↦ a * (ψ s).2.1) =ᶠ[leftEnd I] curvature X := by
    filter_upwards [(leftEnd_hasBasis hX.nonempty).mem_iff.mpr
      ⟨0, hmax.isSsSolOn.zero_mem, fun _ h ↦ h.1⟩] with s hs
    exact (hk s hs).symm
  have hk_r : (fun s ↦ a * (ψ s).2.1) =ᶠ[rightEnd I] curvature X := by
    filter_upwards [(rightEnd_hasBasis hX.nonempty).mem_iff.mpr
      ⟨0, hmax.isSsSolOn.zero_mem, fun _ h ↦ h.1⟩] with s hs
    exact (hk s hs).symm
  rcases h0 with hHC | hS
  · refine ⟨fun _ ↦ ?_, fun hS ↦ False.elim ?_⟩
    · obtain ⟨hIci, hnb, hτ_top, hτ_left⟩ := lem_c40l5 ha hmax hnontriv hHC
      refine ⟨hIci, hnb, (hτ_left.const_mul_atTop ha).congr' hk_l, ?_⟩
      have hlim : Tendsto (fun s ↦ a * (ψ s).2.1) atTop (𝓝 0) := by
        simpa only [mul_zero] using hτ_top.const_mul a
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact (hk s (hIci hs)).symm
    · exact hHC.elim (fun hH ↦ Set.disjoint_left.mp disjoint_setH_setS hH hS)
        (fun hC ↦ Set.disjoint_left.mp disjoint_setC_setS hC hS)
  · refine ⟨fun hHC ↦ False.elim ?_, fun _ ↦ ?_⟩
    · exact hHC.elim (fun hH ↦ Set.disjoint_left.mp disjoint_setH_setS hH hS)
        (fun hC ↦ Set.disjoint_left.mp disjoint_setC_setS hC hS)
    · obtain ⟨hL, hR⟩ := lem_c40l8 ha hmax hnontriv hS
      refine ⟨?_, ?_⟩
      · rcases hL with ⟨_, hτ_left⟩ | ⟨hIic, hnb, _, hτ_bot⟩
        · exact Or.inl ((hτ_left.const_mul_atTop ha).congr' hk_l)
        · refine Or.inr ⟨hIic, hnb, ?_⟩
          have hlim : Tendsto (fun s ↦ a * (ψ s).2.1) atBot (𝓝 0) := by
            simpa only [mul_zero] using hτ_bot.const_mul a
          refine hlim.congr' ?_
          filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
          exact (hk s (hIic hs)).symm
      · rcases hR with ⟨_, hτ_right⟩ | ⟨hIci, hnb, _, hτ_top⟩
        · exact Or.inl ((hτ_right.const_mul_atTop ha).congr' hk_r)
        · refine Or.inr ⟨hIci, hnb, ?_⟩
          have hlim : Tendsto (fun s ↦ a * (ψ s).2.1) atTop (𝓝 0) := by
            simpa only [mul_zero] using hτ_top.const_mul a
          refine hlim.congr' ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          exact (hk s (hIci hs)).symm

end Papers.arxiv_2109_03677
