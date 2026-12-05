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

public import Papers.arxiv_2109_03677.OdeBoundsAndEnds

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Endpoint Limits, Global Unboundedness, and Global Maxima (`g2`, `g3`, `c40l3`, `c40l4extra`)

Formalization of Lemmas `g2`, `g3`, `c40l4extra`, and `c40l3` from Section 2 of
`Self_similar_cone2021.tex` (`lines 724–786`).

## Main declarations

- `lem_g2_left`, `lem_g2_right`, `lem_g2`: Barbalat vanishing of $\tau, \tau'$ when $\alpha$ is
  bounded on a tail.
- `lem_g3_left`, `lem_g3_right`, `lem_g3`: asymptotic dichotomy for $(c + a\tau, \eta)$ when
  $\alpha$ is unbounded on a tail.
- `lem_c40l4extra`: unboundedness of $\alpha$ at both ends when $c \ge 0$ in $H$ or $c \le 0$ in
  $S$.
- `lem_c40l3`: existence, uniqueness, and sign properties of the global maximum point of $\alpha$
  when $c \ge 0$ in $H$.

## Source correspondence

- `Self_similar_cone2021.tex` Section 2 (`Lemma g2`, `Lemma g3`, `Lemma c40l3`,
  `Lemma c40l4extra`, lines 724–786).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2109_03677

/-! ### 1. Monotone Tail Limits and Barbalat Helpers -/

private lemma exists_tendsto_atTop_of_antitoneOn_bdd {f : ℝ → ℝ} {a L : ℝ}
    (hant : AntitoneOn f (Ici a)) (hbdd : ∀ t ∈ Ici a, L ≤ f t) :
    ∃ l : ℝ, Tendsto f atTop (𝓝 l) := by
  let S : Set ℝ := f '' Ici a
  have hSne : S.Nonempty := ⟨f a, a, mem_Ici.mpr le_rfl, rfl⟩
  have hSbdd : BddBelow S := ⟨L, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  refine ⟨sInf S, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) hε)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hta : t ∈ Ici a := ht₀.trans ht
  have h1 : sInf S ≤ f t := csInf_le hSbdd ⟨t, hta, rfl⟩
  have h2 : f t ≤ f t₀ := hant ht₀ hta ht
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

private lemma exists_tendsto_atTop_of_monotoneOn_bdd {f : ℝ → ℝ} {a U : ℝ}
    (hmon : MonotoneOn f (Ici a)) (hbdd : ∀ t ∈ Ici a, f t ≤ U) :
    ∃ l : ℝ, Tendsto f atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := exists_tendsto_atTop_of_antitoneOn_bdd hmon.neg
    (L := -U) (fun t ht ↦ neg_le_neg (hbdd t ht))
  exact ⟨-l, by simpa only [neg_neg] using hl.neg⟩

private lemma exists_tendsto_atBot_of_mono_bdd {f : ℝ → ℝ} {b M : ℝ}
    (hm : MonotoneOn f (Iic b) ∨ AntitoneOn f (Iic b))
    (hbdd : ∀ s ∈ Iic b, |f s| ≤ M) :
    ∃ l : ℝ, Tendsto f atBot (𝓝 l) := by
  let g : ℝ → ℝ := fun t ↦ f (-t)
  have hbdd' : ∀ t ∈ Ici (-b), -M ≤ g t ∧ g t ≤ M := fun t ht ↦
    abs_le.mp (hbdd (-t) (neg_le.mp ht))
  have hex : ∃ l : ℝ, Tendsto g atTop (𝓝 l) := by
    rcases hm with hmon | hant
    · refine exists_tendsto_atTop_of_antitoneOn_bdd (fun x hx y hy hxy ↦ ?_)
        fun t ht ↦ (hbdd' t ht).1
      exact hmon (neg_le.mp hy) (neg_le.mp hx) (neg_le_neg hxy)
    · refine exists_tendsto_atTop_of_monotoneOn_bdd (fun x hx y hy hxy ↦ ?_)
        fun t ht ↦ (hbdd' t ht).2
      exact hant (neg_le.mp hy) (neg_le.mp hx) (neg_le_neg hxy)
  obtain ⟨l, hl⟩ := hex
  exact ⟨l, by simpa only [g, Function.comp_def, neg_neg] using hl.comp tendsto_neg_atBot_atTop⟩

private lemma tendsto_deriv_eq_zero_of_tendsto_of_tendsto {f f' : ℝ → ℝ} {a L L' : ℝ}
    (hd : ∀ t ∈ Ici a, HasDerivAt f (f' t) t)
    (hf : Tendsto f atTop (𝓝 L)) (hf' : Tendsto f' atTop (𝓝 L')) : L' = 0 := by
  by_contra hne
  have hε : 0 < |L'| / 4 := by positivity
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hf (|L'| / 4) hε
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hf' (|L'| / 2) (by positivity)
  let T := max a (max T₁ T₂)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one T)
    (fun t ht ↦ (hd t ((le_max_left a _).trans ht.1)).continuousAt.continuousWithinAt)
    fun t ht ↦ hd t ((le_max_left a _).trans ht.1.le)
  have hdiff : f' ξ = f (T + 1) - f T := by
    have hne1 : T + 1 - T ≠ 0 := by linarith
    rw [eq_div_iff hne1] at hslope
    linarith
  have h1 := hT₁ (T + 1) (le_trans (le_max_left T₁ T₂) (le_max_right a _) |>.trans (by linarith))
  have h2 := hT₁ T ((le_max_left T₁ T₂).trans (le_max_right a _))
  have h3 := hT₂ ξ (le_trans ((le_max_right T₁ T₂).trans (le_max_right a _)) hξ.1.le)
  rw [Real.dist_eq] at h1 h2 h3
  have htri1 : |f' ξ| ≤ |f (T + 1) - L| + |f T - L| := by
    rw [hdiff, show f (T + 1) - f T = (f (T + 1) - L) - (f T - L) by ring]
    exact abs_sub _ _
  have htri2 : |L'| ≤ |f' ξ - L'| + |f' ξ| := by
    have h := abs_sub (f' ξ) (f' ξ - L')
    rw [sub_sub_cancel] at h; linarith
  linarith

private lemma tendsto_deriv_eq_zero_atBot_of_tendsto {f f' : ℝ → ℝ} {b L L' : ℝ}
    (hd : ∀ s ∈ Iic b, HasDerivAt f (f' s) s)
    (hf : Tendsto f atBot (𝓝 L)) (hf' : Tendsto f' atBot (𝓝 L')) : L' = 0 := by
  let g : ℝ → ℝ := fun t ↦ f (-t)
  let g' : ℝ → ℝ := fun t ↦ -f' (-t)
  have hgd : ∀ t ∈ Ici (-b), HasDerivAt g (g' t) t := fun t ht ↦
    ((hd (-t) (neg_le.mp ht)).scomp t (hasDerivAt_neg t)).congr_deriv (by dsimp [g']; ring)
  have hg : Tendsto g atTop (𝓝 L) := hf.comp tendsto_neg_atTop_atBot
  have hg' : Tendsto g' atTop (𝓝 (-L')) := (hf'.comp tendsto_neg_atTop_atBot).neg
  have heq := tendsto_deriv_eq_zero_of_tendsto_of_tendsto hgd hg hg'
  linarith

private lemma tendsto_deriv_eq_zero_of_tendsto_of_deriv2_bdd {f f' f'' : ℝ → ℝ} {a M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hf : Tendsto f atTop (𝓝 0))
    (hd1 : ∀ t ∈ Ici a, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Ici a, HasDerivAt f' (f'' t) t)
    (hbdd : ∀ t ∈ Ici a, |f'' t| ≤ M₂) : Tendsto f' atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let h : ℝ := min 1 (ε / (2 * (M₂ + 1)))
  have hh_pos : 0 < h := lt_min zero_lt_one (by positivity)
  have hh_le : h ≤ ε / (2 * (M₂ + 1)) := min_le_right _ _
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hf (ε * h / 4) (by positivity)
  refine ⟨max a T₀, fun s hs ↦ ?_⟩
  have hsa : a ≤ s := (le_max_left a T₀).trans hs
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_of_pos_right s hh_pos)
    (fun t ht ↦ (hd1 t (hsa.trans ht.1)).continuousAt.continuousWithinAt)
    fun t ht ↦ hd1 t (hsa.trans ht.1.le)
  have h1 := hT₀ (s + h) ((le_max_right a T₀).trans (hs.trans (le_add_of_nonneg_right hh_pos.le)))
  have h2 := hT₀ s ((le_max_right a T₀).trans hs)
  rw [Real.dist_eq, sub_zero] at h1 h2
  have hdiff_f : f (s + h) - f s = f' ξ * h := by
    have hne : s + h - s ≠ 0 := by linarith
    rw [eq_div_iff hne] at hslope
    linarith
  have hmul_lt : |f' ξ| * h < (ε / 2) * h := by
    calc |f' ξ| * h = |f' ξ * h| := by rw [abs_mul, abs_of_pos hh_pos]
      _ = |f (s + h) - f s| := by rw [hdiff_f]
      _ ≤ |f (s + h)| + |f s| := abs_sub _ _
      _ < ε * h / 4 + ε * h / 4 := add_lt_add h1 h2
      _ = (ε / 2) * h := by ring
  have hξ_bd : |f' ξ| < ε / 2 := (mul_lt_mul_iff_left₀ hh_pos).mp hmul_lt
  have hdiff_bd : |f' ξ - f' s| ≤ M₂ * (ξ - s) :=
    abs_sub_le_mul_of_hasDerivAt_le hξ.1.le (fun t ht ↦ hd2 t (hsa.trans ht.1))
      fun t ht ↦ hbdd t (hsa.trans ht.1)
  have hM₂h : M₂ * (ξ - s) < ε / 2 := by
    have h1' : M₂ * (ξ - s) ≤ M₂ * h := mul_le_mul_of_nonneg_left (by linarith [hξ.2]) hM₂
    have h2' : M₂ * h ≤ M₂ * (ε / (2 * (M₂ + 1))) := mul_le_mul_of_nonneg_left hh_le hM₂
    have h3' : M₂ * (ε / (2 * (M₂ + 1))) < (M₂ + 1) * (ε / (2 * (M₂ + 1))) :=
      mul_lt_mul_of_pos_right (lt_add_one M₂) (by positivity)
    have h4' : (M₂ + 1) * (ε / (2 * (M₂ + 1))) = ε / 2 := by field_simp
    linarith
  rw [Real.dist_eq, sub_zero]
  have htri : |f' s| ≤ |f' ξ - f' s| + |f' ξ| := by
    have h := abs_sub (f' ξ) (f' ξ - f' s)
    rw [sub_sub_cancel] at h; linarith
  linarith

private lemma deriv_rev_tau {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSsSolOn a c ψ I) {s : ℝ} (hs : -s ∈ I) :
    deriv (fun t ↦ (revSsSol ψ t).2.1) s = -deriv (fun t ↦ (ψ t).2.1) (-s) := by
  have h1 := ((hasDerivAt_tau hsol hs).scomp s (hasDerivAt_neg s)).deriv
  have h2 := (hasDerivAt_tau hsol hs).deriv
  simpa only [revSsSol_snd_fst, Function.comp_def] using h1.trans (by rw [← h2]; ring)

private lemma hγ_abs_le_one {ψ₀ : ℝ × ℝ × ℝ} (h0 : ψ₀ ∈ setH ∪ setC ∪ setS) :
    |ssInvariant ψ₀| ≤ 1 := by
  rcases h0 with (hH | hC) | hS
  · rw [(mem_setH_iff.mp hH).1]; norm_num
  · rw [(mem_setC_iff.mp hC).2.1]; norm_num
  · rw [mem_setS_iff.mp hS]; norm_num

private lemma bdd_on_Ici_of_bdd_on_Ioi {f : ℝ → ℝ} {sbar M : ℝ}
    (hf : ∀ s ∈ Ioi sbar, |f s| ≤ M) :
    ∀ s ∈ Ici sbar, |f s| ≤ max M |f sbar| := fun s hs ↦
  (eq_or_lt_of_le hs).elim (fun h ↦ h ▸ le_max_right _ _) fun h ↦ (hf s h).trans (le_max_left _ _)

private lemma tendsto_abs_leftEnd_of_mono_unbdd {I : Set ℝ} (hI : IsOpen I)
    (hord : I.OrdConnected) {s₁ : ℝ} (hs₁ : s₁ ∈ I) {f : ℝ → ℝ} (hcont : ContinuousOn f I)
    (hm : MonotoneOn f (I ∩ Iio s₁) ∨ AntitoneOn f (I ∩ Iio s₁))
    (hunbdd : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio s₁, |f s| ≤ M) :
    Tendsto (fun s ↦ |f s|) (leftEnd I) atTop := by
  rw [tendsto_leftEnd_atTop_iff ⟨s₁, hs₁⟩]
  intro M
  rcases exists_forall_le_or_ge_of_mono_unbdd hI hord hs₁ hcont hm hunbdd with
    ⟨_, hbot⟩ | ⟨_, htop⟩
  · obtain ⟨u, hu, hfu⟩ := hbot (-M)
    exact ⟨u, hu.1, fun s hs ↦ (le_neg.mp (hfu s hs)).trans (neg_le_abs (f s))⟩
  · obtain ⟨u, hu, hfu⟩ := htop M
    exact ⟨u, hu.1, fun s hs ↦ (hfu s hs).trans (le_abs_self (f s))⟩

private lemma tendsto_abs_rightEnd_of_mono_unbdd {I : Set ℝ} (hI : IsOpen I)
    (hord : I.OrdConnected) {s₂ : ℝ} (hs₂ : s₂ ∈ I) {f : ℝ → ℝ} (hcont : ContinuousOn f I)
    (hm : MonotoneOn f (I ∩ Ioi s₂) ∨ AntitoneOn f (I ∩ Ioi s₂))
    (hunbdd : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi s₂, |f s| ≤ M) :
    Tendsto (fun s ↦ |f s|) (rightEnd I) atTop := by
  let J : Set ℝ := Neg.neg ⁻¹' I
  have hJ_open : IsOpen J := hI.preimage continuous_neg
  have hJ_ord : J.OrdConnected := ⟨fun _ hu₁ _ hu₂ _ hu ↦
    hord.out hu₂ hu₁ ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩⟩
  let g : ℝ → ℝ := fun t ↦ f (-t)
  have hg_cont : ContinuousOn g J := hcont.comp continuous_neg.continuousOn fun _ ht ↦ ht
  have hg_hm : MonotoneOn g (J ∩ Iio (-s₂)) ∨ AntitoneOn g (J ∩ Iio (-s₂)) := by
    let sw {a : ℝ} (ha : a ∈ J ∩ Iio (-s₂)) : -a ∈ I ∩ Ioi s₂ := ⟨ha.1, lt_neg.mp ha.2⟩
    exact hm.elim (fun m ↦ Or.inr fun _ hx _ hy hxy ↦ m (sw hy) (sw hx) (neg_le_neg hxy))
      fun a ↦ Or.inl fun _ hx _ hy hxy ↦ a (sw hy) (sw hx) (neg_le_neg hxy)
  have hg_unbdd : ¬ ∃ M : ℝ, ∀ t ∈ J ∩ Iio (-s₂), |g t| ≤ M := fun ⟨M, hM⟩ ↦
    hunbdd ⟨M, fun s hs ↦ by
      simpa only [g, neg_neg] using hM (-s) ⟨by simpa [J] using hs.1, neg_lt_neg hs.2⟩⟩
  exact (tendsto_leftEnd_rev_iff ⟨s₂, hs₂⟩ (f := fun s ↦ |f s|)).mp
    (tendsto_abs_leftEnd_of_mono_unbdd hJ_open hJ_ord (by simpa [J] using hs₂)
      hg_cont hg_hm hg_unbdd)

private lemma exists_forall_le_or_ge_of_mono_unbdd_right {I : Set ℝ} (hI : IsOpen I)
    (hord : I.OrdConnected) {s₂ : ℝ} (hs₂ : s₂ ∈ I) {f : ℝ → ℝ} (hcont : ContinuousOn f I)
    (hm : MonotoneOn f (I ∩ Ioi s₂) ∨ AntitoneOn f (I ∩ Ioi s₂))
    (hunbdd : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi s₂, |f s| ≤ M) :
    (MonotoneOn f (I ∩ Ioi s₂) ∧ ∀ B : ℝ, ∃ u ∈ I ∩ Ioi s₂, ∀ s ∈ I ∩ Ioi u, B ≤ f s) ∨
    (AntitoneOn f (I ∩ Ioi s₂) ∧ ∀ B : ℝ, ∃ u ∈ I ∩ Ioi s₂, ∀ s ∈ I ∩ Ioi u, f s ≤ B) := by
  let J : Set ℝ := Neg.neg ⁻¹' I
  have hJ_open : IsOpen J := hI.preimage continuous_neg
  have hJ_ord : J.OrdConnected := ⟨fun _ hu₁ _ hu₂ _ hu ↦
    hord.out hu₂ hu₁ ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩⟩
  let g : ℝ → ℝ := fun t ↦ f (-t)
  have hg_cont : ContinuousOn g J := hcont.comp continuous_neg.continuousOn fun _ ht ↦ ht
  have hg_hm : MonotoneOn g (J ∩ Iio (-s₂)) ∨ AntitoneOn g (J ∩ Iio (-s₂)) := by
    let sw {a : ℝ} (ha : a ∈ J ∩ Iio (-s₂)) : -a ∈ I ∩ Ioi s₂ := ⟨ha.1, lt_neg.mp ha.2⟩
    exact hm.elim (fun m ↦ Or.inr fun _ hx _ hy hxy ↦ m (sw hy) (sw hx) (neg_le_neg hxy))
      fun a ↦ Or.inl fun _ hx _ hy hxy ↦ a (sw hy) (sw hx) (neg_le_neg hxy)
  have hg_unbdd : ¬ ∃ M : ℝ, ∀ t ∈ J ∩ Iio (-s₂), |g t| ≤ M := fun ⟨M, hM⟩ ↦
    hunbdd ⟨M, fun s hs ↦ by
      simpa only [g, neg_neg] using hM (-s) ⟨by simpa [J] using hs.1, neg_lt_neg hs.2⟩⟩
  rcases exists_forall_le_or_ge_of_mono_unbdd hJ_open hJ_ord (by simpa [J] using hs₂)
      hg_cont hg_hm hg_unbdd with ⟨hg_mon, htop⟩ | ⟨hg_anti, hbot⟩
  · refine Or.inr ⟨fun x hx y hy hxy ↦ by
        simpa only [g, neg_neg] using hg_mon ⟨by simpa [J] using hy.1, neg_lt_neg hy.2⟩
          ⟨by simpa [J] using hx.1, neg_lt_neg hx.2⟩ (neg_le_neg hxy), fun B ↦ ?_⟩
    obtain ⟨u, hu, hgu⟩ := htop B
    exact ⟨-u, ⟨hu.1, lt_neg.mp hu.2⟩, fun s hs ↦ by
      simpa only [g, neg_neg] using hgu (-s) ⟨by simpa [J] using hs.1, neg_lt.mp hs.2⟩⟩
  · refine Or.inl ⟨fun x hx y hy hxy ↦ by
        simpa only [g, neg_neg] using hg_anti ⟨by simpa [J] using hy.1, neg_lt_neg hy.2⟩
          ⟨by simpa [J] using hx.1, neg_lt_neg hx.2⟩ (neg_le_neg hxy), fun B ↦ ?_⟩
    obtain ⟨u, hu, hgu⟩ := hbot B
    exact ⟨-u, ⟨hu.1, lt_neg.mp hu.2⟩, fun s hs ↦ by
      simpa only [g, neg_neg] using hgu (-s) ⟨by simpa [J] using hs.1, neg_lt.mp hs.2⟩⟩

/-! ### 2. Lemma `g2` (`\label{g2}`) -/

private lemma tau_tendsto_zero_of_Ici_bdd {a c : ℝ} (ha : 0 < a)
    {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hsol : IsSsSolOn a c ψ I) {sbar : ℝ}
    (hIci : Ici sbar ⊆ I) {Mα Mτ Mη : ℝ}
    (hMα : ∀ s ∈ Ici sbar, |(ψ s).1| ≤ Mα)
    (hMτ : ∀ s ∈ Ici sbar, |(ψ s).2.1| ≤ Mτ)
    (hMη : ∀ s ∈ Ici sbar, |(ψ s).2.2| ≤ Mη) :
    Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) ∧
    Tendsto (fun s ↦ deriv (fun t ↦ (ψ t).2.1) s) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ lyapG c (ψ (sbar + t))
  let g' : ℝ → ℝ := fun t ↦ -a * (ψ (sbar + t)).2.1 ^ 2
  have hgd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have hs : sbar + t ∈ Ici sbar := mem_Ici.mpr (by linarith [mem_Ici.mp ht])
    simpa only [g, g', Function.comp_def, smul_eq_mul, one_mul] using
      (hasDerivAt_lyapG hsol (hIci hs)).scomp t ((hasDerivAt_id' t).const_add sbar)
  have hg_anti : AntitoneOn g (Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos ordConnected_Ici.convex (f' := g')
      (fun t ht ↦ (hgd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hgd t (interior_subset ht)).hasDerivWithinAt)
      fun t _ ↦ by dsimp [g']; nlinarith [ha.le, sq_nonneg (ψ (sbar + t)).2.1]
  have hg_bdd : ∀ t ∈ Ici (0 : ℝ), -(|c| * Mα + Mη) ≤ g t := fun t ht ↦ by
    have hs : sbar + t ∈ Ici sbar := mem_Ici.mpr (by linarith [mem_Ici.mp ht])
    have h1 := (abs_le.mp (hMα _ hs)).1
    have h2 := (abs_le.mp (hMα _ hs)).2
    have h3 := (abs_le.mp (hMη _ hs)).1
    dsimp [g]; rw [lyapG_def]
    rcases le_or_gt c 0 with hc | hc
    · rw [abs_of_nonpos hc] at *; nlinarith
    · rw [abs_of_pos hc] at *; nlinarith
  obtain ⟨l, hl⟩ := exists_tendsto_atTop_of_antitoneOn_bdd hg_anti hg_bdd
  have hg'_int : IntegrableOn g' (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos' hgd
      (fun t _ ↦ by dsimp [g']; nlinarith [ha.le, sq_nonneg (ψ (sbar + t)).2.1]) hl
  let u : ℝ → ℝ := fun t ↦ (ψ (sbar + t)).2.1 ^ 2
  have hu_int : IntegrableOn u (Ici (0 : ℝ)) := by
    have heq : u = fun t ↦ (-a)⁻¹ * g' t := by
      funext t; dsimp [u, g']; field_simp [ha.ne']
    rw [heq, integrableOn_Ici_iff_integrableOn_Ioi]
    exact hg'_int.const_mul (-a)⁻¹
  let u' : ℝ → ℝ := fun t ↦
    2 * (ψ (sbar + t)).2.1 * ((c + a * (ψ (sbar + t)).2.1) * (ψ (sbar + t)).1 - (ψ (sbar + t)).2.2)
  have hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt u ((0 : ℝ) + u' t) t := fun t ht ↦ by
    have hs : sbar + t ∈ I := hIci (mem_Ici.mpr (by linarith))
    have hτd : HasDerivAt (fun r ↦ (ψ (sbar + r)).2.1)
        ((c + a * (ψ (sbar + t)).2.1) * (ψ (sbar + t)).1 - (ψ (sbar + t)).2.2) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_tau hsol hs).scomp t ((hasDerivAt_id' t).const_add sbar)
    refine (hτd.pow 2).congr_deriv ?_
    dsimp [u']; ring
  have hu'_cont : ContinuousOn u' (Ici (0 : ℝ)) := fun t ht ↦ by
    have hs : sbar + t ∈ Ici sbar := mem_Ici.mpr (by linarith [mem_Ici.mp ht])
    have hdt : HasDerivAt (fun r ↦ (ψ (sbar + r)).2.1)
        ((c + a * (ψ (sbar + t)).2.1) * (ψ (sbar + t)).1 - (ψ (sbar + t)).2.2) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_tau hsol (hIci hs)).scomp t ((hasDerivAt_id' t).const_add sbar)
    have hda : HasDerivAt (fun r ↦ (ψ (sbar + r)).1) (ψ (sbar + t)).2.1 t := by
      simpa [Function.comp_def] using
        (hasDerivAt_alpha hsol (hIci hs)).scomp t ((hasDerivAt_id' t).const_add sbar)
    have hde : HasDerivAt (fun r ↦ (ψ (sbar + r)).2.2)
        (-(c + a * (ψ (sbar + t)).2.1) * (ψ (sbar + t)).2.1) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_eta hsol (hIci hs)).scomp t ((hasDerivAt_id' t).const_add sbar)
    exact ((hdt.continuousAt.continuousWithinAt.const_mul 2).mul
      (((continuousWithinAt_const.add (hdt.continuousAt.continuousWithinAt.const_mul a)).mul
        hda.continuousAt.continuousWithinAt).sub hde.continuousAt.continuousWithinAt))
  have hu'_meas : AEStronglyMeasurable u' (volume.restrict (Ici (0 : ℝ))) :=
    hu'_cont.aestronglyMeasurable measurableSet_Ici
  have hMα_nn : 0 ≤ Mα := (abs_nonneg _).trans (hMα sbar (mem_Ici.mpr le_rfl))
  have hMτ_nn : 0 ≤ Mτ := (abs_nonneg _).trans (hMτ sbar (mem_Ici.mpr le_rfl))
  have hMη_nn : 0 ≤ Mη := (abs_nonneg _).trans (hMη sbar (mem_Ici.mpr le_rfl))
  have hu'_bd : ∀ t ≥ (0 : ℝ), ‖u' t‖ ≤ 2 * Mτ * ((|c| + a * Mτ) * Mα + Mη) := fun t ht ↦ by
    have hs : sbar + t ∈ Ici sbar := mem_Ici.mpr (by linarith)
    have h1 := hMα _ hs
    have h2 := hMτ _ hs
    have h3 := hMη _ hs
    have hcab : |c + a * (ψ (sbar + t)).2.1| ≤ |c| + a * Mτ :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos ha]; gcongr)
    rw [Real.norm_eq_abs]; dsimp only [u']
    rw [abs_mul, abs_mul, abs_two]
    refine mul_le_mul (mul_le_mul_of_nonneg_left h2 two_pos.le) ?_ (abs_nonneg _)
      (by positivity)
    refine (abs_sub _ _).trans (add_le_add ?_ h3)
    rw [abs_mul]
    exact mul_le_mul hcab h1 (abs_nonneg _) (by positivity)
  have hu_tendsto := (ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound hu_int hu_deriv
    integrableOn_zero hu'_meas hu'_bd).2
  have hτ_shift : Tendsto (fun t ↦ (ψ (sbar + t)).2.1) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hu_tendsto ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := hu_tendsto (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hsq := hT t ht
    rw [Real.dist_eq, sub_zero, abs_sq] at hsq
    rw [← sq_abs] at hsq
    rw [Real.dist_eq, sub_zero]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hτ_tendsto : Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) := by
    have hshift : Tendsto (fun s : ℝ ↦ s - sbar) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-sbar) tendsto_id
    simpa only [Function.comp_def, add_sub_cancel] using hτ_shift.comp hshift
  let M₂ : ℝ := a * Mα * ((|c| + a * Mτ) * Mα + Mη) + 2 * (|c| + a * Mτ) * Mτ
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hτ'_tendsto : Tendsto (fun s ↦ deriv (fun t ↦ (ψ t).2.1) s) atTop (𝓝 0) := by
    refine tendsto_deriv_eq_zero_of_tendsto_of_deriv2_bdd hM₂_nn hτ_tendsto
      (fun s hs ↦ by
        rw [deriv_tau_eq hsol (hIci hs)]
        exact hasDerivAt_tau hsol (hIci hs))
      (fun s hs ↦ hasDerivAt2_tau hsol (hIci hs))
      fun s hs ↦ ?_
    have h1 := hMα s hs
    have h2 := hMτ s hs
    have h3 := hMη s hs
    have hcab : |c + a * (ψ s).2.1| ≤ |c| + a * Mτ :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos ha]; gcongr)
    have hsub : |(c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2| ≤ (|c| + a * Mτ) * Mα + Mη := by
      refine (abs_sub _ _).trans (add_le_add ?_ h3)
      rw [abs_mul]
      exact mul_le_mul hcab h1 (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos ha]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 ha.le) hsub (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hcab two_pos.le) h2 (abs_nonneg _) (by positivity)
  exact ⟨hτ_tendsto, hτ'_tendsto⟩

/-- **Lemma `g2` (right tail)**: if $\alpha$ is bounded on $(\bar{s}, \omega_+)$, then
$\omega_+ = +\infty$ and $\lim_{s \to +\infty} \tau(s) = \lim_{s \to +\infty} \tau'(s) = 0$. -/
theorem lem_g2_right {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hα_bdd : ∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).1| ≤ Mα) :
    Ici sbar ⊆ I ∧ ¬ BddAbove I ∧
    Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) ∧
    Tendsto (fun s ↦ deriv (fun t ↦ (ψ t).2.1) s) atTop (𝓝 0) := by
  have hsol := hmax.isSsSolOn
  obtain ⟨⟨Mτ₀, hMτ₀⟩, ⟨Mη₀, hMη₀⟩, hIci, hunbdd⟩ :=
    lem_c41_i_right ha hmax hnontriv h0 hsbar hα_bdd
  obtain ⟨Mα₀, hMα₀⟩ := hα_bdd
  obtain ⟨hτ, hτ'⟩ := tau_tendsto_zero_of_Ici_bdd ha hsol hIci
    (bdd_on_Ici_of_bdd_on_Ioi fun s hs ↦ hMα₀ s ⟨hIci hs.le, hs⟩)
    (bdd_on_Ici_of_bdd_on_Ioi fun s hs ↦ hMτ₀ s ⟨hIci hs.le, hs⟩)
    (bdd_on_Ici_of_bdd_on_Ioi fun s hs ↦ hMη₀ s ⟨hIci hs.le, hs⟩)
  exact ⟨hIci, hunbdd, hτ, hτ'⟩

/-- **Lemma `g2` (left tail)**: if $\alpha$ is bounded on $(\omega_-, \bar{s})$, then
$\omega_- = -\infty$ and $\lim_{s \to -\infty} \tau(s) = \lim_{s \to -\infty} \tau'(s) = 0$. -/
theorem lem_g2_left {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hα_bdd : ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα) :
    Iic sbar ⊆ I ∧ ¬ BddBelow I ∧
    Tendsto (fun s ↦ (ψ s).2.1) atBot (𝓝 0) ∧
    Tendsto (fun s ↦ deriv (fun t ↦ (ψ t).2.1) s) atBot (𝓝 0) := by
  have hsol := hmax.isSsSolOn
  obtain ⟨⟨Mτ₀, hMτ₀⟩, ⟨Mη₀, hMη₀⟩, hIic, hunbdd⟩ :=
    lem_c41_i_left ha hmax hnontriv h0 hsbar hα_bdd
  obtain ⟨Mα₀, hMα₀⟩ := hα_bdd
  have hIci_rev : Ici (-sbar) ⊆ Neg.neg ⁻¹' I := fun t ht ↦ hIic (neg_le.mp ht)
  have hMα_rev : ∀ t ∈ Ici (-sbar), |(revSsSol ψ t).1| ≤ max Mα₀ |(ψ sbar).1| := fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
    · simp [revSsSol_fst]
    · have hle : |(ψ (-t)).1| ≤ Mα₀ := hMα₀ (-t) ⟨hIic (neg_le.mp hlt.le), neg_lt.mp hlt⟩
      rw [revSsSol_fst, abs_neg]
      exact hle.trans (le_max_left _ _)
  have hMτ_rev : ∀ t ∈ Ici (-sbar), |(revSsSol ψ t).2.1| ≤ max Mτ₀ |(ψ sbar).2.1| :=
    fun t ht ↦ by
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
      · simp [revSsSol_snd_fst]
      · have hle : |(ψ (-t)).2.1| ≤ Mτ₀ := hMτ₀ (-t) ⟨hIic (neg_le.mp hlt.le), neg_lt.mp hlt⟩
        rw [revSsSol_snd_fst]
        exact hle.trans (le_max_left _ _)
  have hMη_rev : ∀ t ∈ Ici (-sbar), |(revSsSol ψ t).2.2| ≤ max Mη₀ |(ψ sbar).2.2| :=
    fun t ht ↦ by
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
      · simp [revSsSol_snd_snd]
      · have hle : |(ψ (-t)).2.2| ≤ Mη₀ := hMη₀ (-t) ⟨hIic (neg_le.mp hlt.le), neg_lt.mp hlt⟩
        rw [revSsSol_snd_snd, abs_neg]
        exact hle.trans (le_max_left _ _)
  obtain ⟨hτ_rev, hτ'_rev⟩ := tau_tendsto_zero_of_Ici_bdd ha (isSsSolOn_rev hsol) hIci_rev
    hMα_rev hMτ_rev hMη_rev
  have hτ : Tendsto (fun s ↦ (ψ s).2.1) atBot (𝓝 0) := by
    simpa only [revSsSol_snd_fst, Function.comp_def, neg_neg] using
      hτ_rev.comp tendsto_neg_atBot_atTop
  have hτ'_neg : Tendsto (fun s ↦ -deriv (fun t ↦ (revSsSol ψ t).2.1) (-s)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, neg_zero] using (hτ'_rev.comp tendsto_neg_atBot_atTop).neg
  have hτ' : Tendsto (fun s ↦ deriv (fun t ↦ (ψ t).2.1) s) atBot (𝓝 0) := by
    refine hτ'_neg.congr' (eventually_atBot.mpr ⟨sbar, fun s hs ↦ ?_⟩)
    rw [deriv_rev_tau hsol (by simpa using hIic hs), neg_neg, neg_neg]
  exact ⟨hIic, hunbdd, hτ, hτ'⟩

/-- **Lemma `g2`** (`\label{g2}`): boundedness of $\alpha$ on either tail implies global
extension of that end and $\tau, \tau' \to 0$. -/
theorem lem_g2 {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I) :
    ((∃ Mα : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα) →
      Iic sbar ⊆ I ∧ ¬ BddBelow I ∧
      Tendsto (fun s ↦ (ψ s).2.1) atBot (𝓝 0) ∧
      Tendsto (fun s ↦ deriv (fun t ↦ (ψ t).2.1) s) atBot (𝓝 0)) ∧
    ((∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).1| ≤ Mα) →
      Ici sbar ⊆ I ∧ ¬ BddAbove I ∧
      Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) ∧
      Tendsto (fun s ↦ deriv (fun t ↦ (ψ t).2.1) s) atTop (𝓝 0)) :=
  ⟨lem_g2_left ha hmax hnontriv h0 hsbar, lem_g2_right ha hmax hnontriv h0 hsbar⟩

/-! ### 3. Lemma `g3` (`\label{g3}`) -/

private lemma lem_g3_left_core {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSsSolOn a c ψ I) (hγ : |ssInvariant (ψ 0)| ≤ 1)
    (hmono : ∀ tbar ∈ I, (¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio tbar, ‖ψ s‖ ≤ M) →
      ∃ s₁ ∈ I, s₁ ≤ tbar ∧ TailMono3 ψ (I ∩ Iio s₁))
    (hc41_ii : ∀ tbar ∈ I, (∃ Mη : ℝ, ∀ s ∈ I ∩ Iio tbar, |(ψ s).2.2| ≤ Mη) →
      (∃ Mτ : ℝ, ∀ s ∈ I ∩ Iio tbar, |(ψ s).2.1| ≤ Mτ) ∧ Iic tbar ⊆ I ∧ ¬ BddBelow I)
    {sbar : ℝ} (hsbar : sbar ∈ I)
    (hunbdd : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα) :
    (Tendsto (fun s ↦ |(ψ s).2.2|) (leftEnd I) atTop ∧
      Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (leftEnd I) atTop) ∨
    (Iic sbar ⊆ I ∧ ¬ BddBelow I ∧
      Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0) ∧
      Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 0)) := by
  have hunbdd_ψ : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M := fun ⟨M, hM⟩ ↦
    hunbdd ⟨M, fun s hs ↦ by
      have h := hM s hs
      rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at h
      exact h.1⟩
  obtain ⟨s₁, hs₁, hs₁_le, hm⟩ := hmono sbar hsbar hunbdd_ψ
  have hcont_α : ContinuousOn (fun s ↦ (ψ s).1) I :=
    continuous_fst.comp_continuousOn hsol.continuousOn
  have hcont_η : ContinuousOn (fun s ↦ (ψ s).2.2) I :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hunbdd_α₁ : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio s₁, |(ψ s).1| ≤ M :=
    tail_unbdd_of_left_unbdd hsol hs₁ hsbar hcont_α hunbdd
  have hα_end : Tendsto (fun s ↦ |(ψ s).1|) (leftEnd I) atTop :=
    tendsto_abs_leftEnd_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁ hcont_α hm.1 hunbdd_α₁
  by_cases hη_bdd : ∃ Mη : ℝ, ∀ s ∈ I ∩ Iio s₁, |(ψ s).2.2| ≤ Mη
  · right
    obtain ⟨⟨Mτ, hMτ⟩, hIic₁, hunbdd_low⟩ := hc41_ii s₁ hs₁ hη_bdd
    obtain ⟨Mη, hMη⟩ := hη_bdd
    have hIic_bar : Iic sbar ⊆ I := fun s hs ↦ by
      rcases le_total s s₁ with hle | hle
      · exact hIic₁ hle
      · exact hsol.ordConnected.out hs₁ hsbar ⟨hle, hs⟩
    let b := s₁ - 1
    have hb_lt : b < s₁ := sub_one_lt s₁
    have hIic_b : ∀ s ∈ Iic b, s ∈ I ∩ Iio s₁ := fun s hs ↦
      ⟨hIic₁ (hs.trans hb_lt.le), hs.trans_lt hb_lt⟩
    have hm_sub : ∀ {g : ℝ → ℝ},
        (MonotoneOn g (I ∩ Iio s₁) ∨ AntitoneOn g (I ∩ Iio s₁)) →
        MonotoneOn g (Iic b) ∨ AntitoneOn g (Iic b) := fun hg ↦
      hg.elim (fun m ↦ Or.inl (m.mono hIic_b)) (fun a' ↦ Or.inr (a'.mono hIic_b))
    obtain ⟨Lτ, hLτ⟩ := exists_tendsto_atBot_of_mono_bdd (hm_sub hm.2.1) fun s hs ↦
      hMτ s (hIic_b s hs)
    obtain ⟨Lη, hLη⟩ := exists_tendsto_atBot_of_mono_bdd (hm_sub hm.2.2) fun s hs ↦
      hMη s (hIic_b s hs)
    have hη' : Tendsto (fun s ↦ -(c + a * (ψ s).2.1) * (ψ s).2.1)
        atBot (𝓝 (-(c + a * Lτ) * Lτ)) :=
      ((tendsto_const_nhds.add (hLτ.const_mul a)).neg).mul hLτ
    have hprod0 : -(c + a * Lτ) * Lτ = 0 :=
      tendsto_deriv_eq_zero_atBot_of_tendsto
        (fun s hs ↦ hasDerivAt_eta hsol (hIic_b s hs).1) hLη hη'
    have hleft_eq : leftEnd I = atBot :=
      leftEnd_eq_atBot hsol.ordConnected ⟨s₁, hs₁⟩ hunbdd_low
    have hα_atBot : Tendsto (fun s ↦ |(ψ s).1|) atBot atTop := hleft_eq ▸ hα_end
    have hcab0 : c + a * Lτ = 0 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · rcases mul_eq_zero.mp hprod0 with h | h <;> simp_all
      · have hLτ_ne : Lτ ≠ 0 := by
          intro h0; subst h0
          have hc_pos : 0 < |c| := abs_pos.mpr hc0
          have hcab_lim : Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 c) := by
            simpa using (tendsto_const_nhds (x := c)).add (hLτ.const_mul a)
          have hev1 : ∀ᶠ s in atBot, |c| / 2 ≤ |c + a * (ψ s).2.1| := by
            filter_upwards [(hcab_lim.abs).eventually
              (eventually_ge_nhds (show |c| / 2 < |c| by linarith))] with s hs using hs
          have hev2 : ∀ᶠ s in atBot, 2 * (Mη + 1) / |c| ≤ |(ψ s).1| :=
            hα_atBot.eventually (eventually_ge_atTop _)
          have hev3 : ∀ᶠ s in atBot, |(ψ s).2.1| < 1 / 4 :=
            (hLτ.abs).eventually (eventually_lt_nhds (by norm_num))
          have hev4 : ∀ᶠ s in atBot, s ≤ b := eventually_le_atBot b
          have hev_all : ∀ᶠ s in atBot, |c| / 2 ≤ |c + a * (ψ s).2.1| ∧
              2 * (Mη + 1) / |c| ≤ |(ψ s).1| ∧ |(ψ s).2.1| < 1 / 4 ∧ s ≤ b :=
            hev1.and (hev2.and (hev3.and hev4))
          obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp hev_all
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (ψ t).2.1)
            (fun t ↦ (c + a * (ψ t).2.1) * (ψ t).1 - (ψ t).2.2) (sub_one_lt T₀)
            (fun t ht ↦ (hasDerivAt_tau hsol (hIic_b t (ht.2.trans (hT₀ T₀ le_rfl).2.2.2)).1)
              |>.continuousAt.continuousWithinAt)
            fun t ht ↦ hasDerivAt_tau hsol (hIic_b t (ht.2.le.trans (hT₀ T₀ le_rfl).2.2.2)).1
          have hT_bd := hT₀ T₀ le_rfl
          have hTm1_bd := hT₀ (T₀ - 1) (by linarith)
          have hξ_bd := hT₀ ξ (hξ.2.le)
          have hdiff : (c + a * (ψ ξ).2.1) * (ψ ξ).1 - (ψ ξ).2.2 =
              (ψ T₀).2.1 - (ψ (T₀ - 1)).2.1 := by
            have hne : T₀ - (T₀ - 1) ≠ 0 := by norm_num
            rw [eq_div_iff hne] at hslope; linarith
          have hτ_small : |(c + a * (ψ ξ).2.1) * (ψ ξ).1 - (ψ ξ).2.2| < 1 / 2 := by
            rw [hdiff]
            exact (abs_sub _ _).trans_lt (by linarith [hT_bd.2.2.1, hTm1_bd.2.2.1])
          have hη_ξ : |(ψ ξ).2.2| ≤ Mη := hMη ξ (hIic_b ξ hξ_bd.2.2.2)
          have hMη_nn : 0 ≤ Mη := (abs_nonneg _).trans hη_ξ
          have hmul_big : Mη + 1 ≤ |c + a * (ψ ξ).2.1| * |(ψ ξ).1| := by
            calc Mη + 1 = (|c| / 2) * (2 * (Mη + 1) / |c|) := by field_simp [hc_pos.ne']
              _ ≤ |c + a * (ψ ξ).2.1| * |(ψ ξ).1| :=
                mul_le_mul hξ_bd.1 hξ_bd.2.1 (by positivity) (by positivity)
          have hlb : 1 ≤ |(c + a * (ψ ξ).2.1) * (ψ ξ).1 - (ψ ξ).2.2| := by
            have htri := abs_sub_abs_le_abs_sub ((c + a * (ψ ξ).2.1) * (ψ ξ).1) (ψ ξ).2.2
            rw [abs_mul] at htri
            linarith
          linarith
        exact (neg_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hLτ_ne))
    have hcab_lim : Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 0) := by
      simpa [hcab0] using (tendsto_const_nhds (x := c)).add (hLτ.const_mul a)
    have hη_zero : Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0) := by
      have hnum_bdd : ∀ᶠ s in atBot,
          |ssInvariant (ψ 0) - (ψ s).2.1 ^ 2| ≤ 1 + (|Lτ| + 1) ^ 2 := by
        filter_upwards [(hLτ.abs).eventually (eventually_lt_nhds (lt_add_one |Lτ|))] with s hs
        have h1 : |ssInvariant (ψ 0) - (ψ s).2.1 ^ 2| ≤
            |ssInvariant (ψ 0)| + |(ψ s).2.1| ^ 2 := by
          rw [← abs_pow]; exact abs_sub _ _
        have hsq : |(ψ s).2.1| ^ 2 ≤ (|Lτ| + 1) ^ 2 := by
          nlinarith [abs_nonneg (ψ s).2.1, abs_nonneg Lτ]
        linarith [hγ]
      have hquot : Tendsto (fun s ↦ (1 + (|Lτ| + 1) ^ 2) / (2 * |(ψ s).1|)) atBot (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos hα_atBot)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hquot
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hnum_bdd, hα_atBot.eventually (eventually_ge_atTop 1),
        eventually_le_atBot b] with s hnum hα1 hs_b
      have hinv := ssInvariant_eq_of_isSsSolOn hsol (hIic_b s hs_b).1
      rw [ssInvariant_def] at hinv
      have heq : 2 * |(ψ s).1| * |(ψ s).2.2| = |ssInvariant (ψ 0) - (ψ s).2.1 ^ 2| := by
        rw [← abs_two, ← abs_mul, ← abs_mul, mul_assoc]
        congr 1; linarith
      rw [Real.norm_eq_abs, le_div_iff₀ (by positivity : 0 < 2 * |(ψ s).1|), mul_comm]
      exact heq.le.trans hnum
    exact ⟨hIic_bar, hunbdd_low, hη_zero, hcab_lim⟩
  · left
    have hη_end : Tendsto (fun s ↦ |(ψ s).2.2|) (leftEnd I) atTop :=
      tendsto_abs_leftEnd_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁ hcont_η hm.2.2 hη_bdd
    have hτ_end : Tendsto (fun s ↦ |(ψ s).2.1|) (leftEnd I) atTop := by
      have : (leftEnd I).NeBot := leftEnd_neBot hsol.isOpen ⟨s₁, hs₁⟩
      have hsq_tend : Tendsto (fun s ↦ (ψ s).2.1 ^ 2) (leftEnd I) atTop := by
        rw [tendsto_atTop]
        intro R
        have hmem_I : ∀ᶠ s in leftEnd I, s ∈ I :=
          (leftEnd_hasBasis ⟨s₁, hs₁⟩).mem_iff.mpr ⟨s₁, hs₁, fun _ h ↦ h.1⟩
        filter_upwards [hmem_I, hα_end.eventually (eventually_ge_atTop 1),
          hη_end.eventually (eventually_ge_atTop (max R 1))] with s hsI hα1 hη1
        have hinv := ssInvariant_eq_of_isSsSolOn hsol hsI
        rw [ssInvariant_def] at hinv
        have hmul_pos : 1 < 2 * |(ψ s).1| * |(ψ s).2.2| := by
          have h1 : 1 ≤ |(ψ s).2.2| := (le_max_right R 1).trans hη1
          nlinarith
        have hneg : (ψ s).1 * (ψ s).2.2 < 0 := by
          by_contra hnn; have hnn' := not_lt.mp hnn
          have heq : |(ψ s).1| * |(ψ s).2.2| = (ψ s).1 * (ψ s).2.2 := by
            rw [← abs_mul, abs_of_nonneg hnn']
          have hγ1 : ssInvariant (ψ 0) ≤ 1 := (abs_le.mp hγ).2
          nlinarith [sq_nonneg (ψ s).2.1]
        have heq_neg : -(2 * (ψ s).1 * (ψ s).2.2) = 2 * |(ψ s).1| * |(ψ s).2.2| := by
          have h2 : |(ψ s).1| * |(ψ s).2.2| = -((ψ s).1 * (ψ s).2.2) := by
            rw [← abs_mul, abs_of_neg hneg]
          linarith
        have hγ_lb : -1 ≤ ssInvariant (ψ 0) := (abs_le.mp hγ).1
        have h2R : R ≤ 2 * |(ψ s).1| * |(ψ s).2.2| - 1 := by
          have h1 : R ≤ |(ψ s).2.2| := (le_max_left R 1).trans hη1
          have h1' : 1 ≤ |(ψ s).2.2| := (le_max_right R 1).trans hη1
          nlinarith [abs_nonneg (ψ s).1, abs_nonneg (ψ s).2.2]
        linarith
      rw [tendsto_atTop] at hsq_tend ⊢
      intro M
      filter_upwards [hsq_tend (max M 0 ^ 2)] with s hs
      have hm_nn : 0 ≤ max M 0 := le_max_right _ _
      have hle : max M 0 ≤ |(ψ s).2.1| := by
        nlinarith [sq_abs (ψ s).2.1, abs_nonneg (ψ s).2.1]
      exact (le_max_left M 0).trans hle
    have hcab_end : Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (leftEnd I) atTop := by
      rw [tendsto_atTop]
      intro M
      filter_upwards [hτ_end.eventually (eventually_ge_atTop ((M + |c|) / a))] with s hs
      have h1 : M + |c| ≤ a * |(ψ s).2.1| := by
        rw [mul_comm]; exact (div_le_iff₀ ha).mp hs
      have htri := abs_sub_abs_le_abs_sub (a * (ψ s).2.1) (-c)
      rw [abs_neg, abs_mul, abs_of_pos ha, show a * (ψ s).2.1 - -c = c + a * (ψ s).2.1 by ring]
        at htri
      linarith
    exact ⟨hη_end, hcab_end⟩

/-- **Lemma `g3` (left tail)**: if $\alpha$ is unbounded on $(\omega_-, \bar{s})$, then either
$(|\eta|, |c + a\tau|) \to (+\infty, +\infty)$ at $\omega_-$ or $\omega_- = -\infty$ and
$(\eta, c + a\tau) \to (0, 0)$ as $s \to -\infty$. -/
theorem lem_g3_left {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hunbdd : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα) :
    (Tendsto (fun s ↦ |(ψ s).2.2|) (leftEnd I) atTop ∧
      Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (leftEnd I) atTop) ∨
    (Iic sbar ⊆ I ∧ ¬ BddBelow I ∧
      Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0) ∧
      Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 0)) :=
  lem_g3_left_core ha hmax.isSsSolOn (hγ_abs_le_one h0)
    (fun _ htbar h ↦ tailMono3_of_unbdd_left ha hmax hnontriv h0 htbar h)
    (fun _ htbar h ↦ lem_c41_ii_left ha hmax hnontriv h0 htbar h) hsbar hunbdd

/-- **Lemma `g3` (right tail)**: if $\alpha$ is unbounded on $(\bar{s}, \omega_+)$, then either
$(|\eta|, |c + a\tau|) \to (+\infty, +\infty)$ at $\omega_+$ or $\omega_+ = +\infty$ and
$(\eta, c + a\tau) \to (0, 0)$ as $s \to +\infty$. -/
theorem lem_g3_right {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hunbdd : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).1| ≤ Mα) :
    (Tendsto (fun s ↦ |(ψ s).2.2|) (rightEnd I) atTop ∧
      Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (rightEnd I) atTop) ∨
    (Ici sbar ⊆ I ∧ ¬ BddAbove I ∧
      Tendsto (fun s ↦ (ψ s).2.2) atTop (𝓝 0) ∧
      Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 0)) := by
  let J : Set ℝ := Neg.neg ⁻¹' I
  have hγ : |ssInvariant (revSsSol ψ 0)| ≤ 1 := by
    rw [ssInvariant_rev, neg_zero]; exact hγ_abs_le_one h0
  have hmono : ∀ tbar ∈ J, (¬ ∃ M : ℝ, ∀ u ∈ J ∩ Iio tbar, ‖revSsSol ψ u‖ ≤ M) →
      ∃ s₁ ∈ J, s₁ ≤ tbar ∧ TailMono3 (revSsSol ψ) (J ∩ Iio s₁) := fun tbar htbar h ↦ by
    have hunbdd' : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi (-tbar), ‖ψ s‖ ≤ M := fun ⟨M, hM⟩ ↦ h ⟨M, fun u hu ↦ by
      simpa only [revSsSol_fst, revSsSol_snd_fst, revSsSol_snd_snd, Prod.norm_def,
        Real.norm_eq_abs, abs_neg] using hM (-u) ⟨hu.1, neg_lt_neg hu.2⟩⟩
    obtain ⟨s₂, hs₂, hsbar_le, hm⟩ :=
      tailMono3_of_unbdd_right ha hmax hnontriv h0 (by simpa [J] using htbar) hunbdd'
    exact ⟨-s₂, by simpa [J] using hs₂, neg_le.mp hsbar_le, tailMono3_rev hm⟩
  have hc41_ii : ∀ tbar ∈ J, (∃ Mη : ℝ, ∀ u ∈ J ∩ Iio tbar, |(revSsSol ψ u).2.2| ≤ Mη) →
      (∃ Mτ : ℝ, ∀ u ∈ J ∩ Iio tbar, |(revSsSol ψ u).2.1| ≤ Mτ) ∧
        Iic tbar ⊆ J ∧ ¬ BddBelow J := fun tbar htbar ⟨Mη, hMη⟩ ↦ by
    have hη' : ∃ Mη : ℝ, ∀ s ∈ I ∩ Ioi (-tbar), |(ψ s).2.2| ≤ Mη :=
      ⟨Mη, fun s hs ↦ by
        simpa only [revSsSol_snd_snd, abs_neg, neg_neg] using
          hMη (-s) ⟨by simpa [J] using hs.1, neg_lt.mp hs.2⟩⟩
    obtain ⟨⟨Mτ, hMτ⟩, hIci, hnb⟩ :=
      lem_c41_ii_right ha hmax hnontriv h0 (by simpa [J] using htbar) hη'
    exact ⟨⟨Mτ, fun u hu ↦ by
        simpa only [revSsSol_snd_fst] using hMτ (-u) ⟨hu.1, neg_lt_neg hu.2⟩⟩,
      fun u hu ↦ hIci (neg_le_neg hu), fun ⟨B, hB⟩ ↦ hnb ⟨-B, fun s hs ↦
        by linarith [hB (show -s ∈ J by simpa [J] using hs)]⟩⟩
  have hunbdd_rev : ¬ ∃ Mα : ℝ, ∀ u ∈ J ∩ Iio (-sbar), |(revSsSol ψ u).1| ≤ Mα := fun ⟨Mα, hMα⟩ ↦
    hunbdd ⟨Mα, fun s hs ↦ by
      simpa only [revSsSol_fst, abs_neg, neg_neg] using
        hMα (-s) ⟨by simpa [J] using hs.1, neg_lt_neg hs.2⟩⟩
  rcases lem_g3_left_core ha (isSsSolOn_rev hmax.isSsSolOn) hγ hmono hc41_ii
      (by simpa [J] using hsbar) hunbdd_rev with ⟨hη_rev, hcab_rev⟩ | ⟨hIic, hnb, hη_rev, hcab_rev⟩
  · left
    have hne : I.Nonempty := ⟨sbar, hsbar⟩
    exact ⟨(tendsto_leftEnd_rev_iff hne (f := fun s ↦ |(ψ s).2.2|)).mp
        (by simpa [revSsSol_snd_snd, abs_neg] using hη_rev),
      (tendsto_leftEnd_rev_iff hne (f := fun s ↦ |c + a * (ψ s).2.1|)).mp
        (by simpa [revSsSol_snd_fst] using hcab_rev)⟩
  · right
    refine ⟨fun s hs ↦ by simpa [J] using hIic (neg_le_neg hs),
      fun ⟨B, hB⟩ ↦ hnb ⟨-B, fun u hu ↦ by linarith [hB hu]⟩, ?_, ?_⟩
    · simpa only [revSsSol_snd_snd, Function.comp_def, neg_neg, neg_zero] using
        (hη_rev.comp tendsto_neg_atTop_atBot).neg
    · simpa only [revSsSol_snd_fst, Function.comp_def, neg_neg] using
        hcab_rev.comp tendsto_neg_atTop_atBot

/-- **Lemma `g3`** (`\label{g3}`): asymptotic dichotomy for $(\eta, c + a\tau)$ when $\alpha$ is
unbounded on either tail. -/
theorem lem_g3 {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {sbar : ℝ} (hsbar : sbar ∈ I) :
    ((¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα) →
      (Tendsto (fun s ↦ |(ψ s).2.2|) (leftEnd I) atTop ∧
        Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (leftEnd I) atTop) ∨
      (Iic sbar ⊆ I ∧ ¬ BddBelow I ∧
        Tendsto (fun s ↦ (ψ s).2.2) atBot (𝓝 0) ∧
        Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 0))) ∧
    ((¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).1| ≤ Mα) →
      (Tendsto (fun s ↦ |(ψ s).2.2|) (rightEnd I) atTop ∧
        Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (rightEnd I) atTop) ∨
      (Ici sbar ⊆ I ∧ ¬ BddAbove I ∧
        Tendsto (fun s ↦ (ψ s).2.2) atTop (𝓝 0) ∧
        Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 0))) :=
  ⟨lem_g3_left ha hmax hnontriv h0 hsbar, lem_g3_right ha hmax hnontriv h0 hsbar⟩

/-! ### 4. Lemmas `c40l4extra` and `c40l3` (`\label{c40l4extra}`, `\label{c40l3}`) -/

private lemma tail_unbdd_of_right_unbdd {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSsSolOn a c ψ I) {s₂ sbar : ℝ} (hs₂ : s₂ ∈ I) (hsbar : sbar ∈ I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) (hunbdd : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, |f s| ≤ M) :
    ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi s₂, |f s| ≤ M := by
  intro ⟨M, hM⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (hsol.ordConnected.out hsbar hs₂))
  refine hunbdd ⟨max M M₀, fun s hs ↦ ?_⟩
  rcases le_or_gt s s₂ with hle | hgt
  · have hbd := hM₀ s ⟨hs.2.le, hle⟩
    rw [Real.norm_eq_abs] at hbd
    exact hbd.trans (le_max_right _ _)
  · exact (hM s ⟨hs.1, hgt⟩).trans (le_max_left _ _)

private lemma novo_contradicts_tau_tendsto_zero {a c Mα : ℝ} (ha : 0 < a)
    {ψ : ℝ → ℝ × ℝ × ℝ} {I S : Set ℝ} {F : Filter ℝ} [NeBot F]
    (hF_sub : ∀ᶠ s in F, s ∈ I ∩ S) (hMα : ∀ s ∈ I ∩ S, |(ψ s).1| ≤ Mα)
    (hτ : Tendsto (fun s ↦ (ψ s).2.1) F (𝓝 0))
    (hτ' : Tendsto (fun s ↦ deriv (fun t ↦ (ψ t).2.1) s) F (𝓝 0))
    (hnovo : (∀ s ∈ I, (c + a * (ψ s).2.1) * (ψ s).1 ^ 2 -
      (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s + (ψ s).2.1 ^ 2 / 2 = -(1 / 2) ∧ 0 ≤ c) ∨
      (∀ s ∈ I, (c + a * (ψ s).2.1) * (ψ s).1 ^ 2 -
        (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s + (ψ s).2.1 ^ 2 / 2 = 1 / 2 ∧ c ≤ 0)) :
    False := by
  have hMα_nn : 0 ≤ Mα := by
    obtain ⟨s, hs⟩ := hF_sub.exists
    exact (abs_nonneg _).trans (hMα s hs)
  have hbd : ∀ᶠ s in F,
      |a * (ψ s).2.1 * (ψ s).1 ^ 2 - (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s +
        (ψ s).2.1 ^ 2 / 2| ≤
        a * Mα ^ 2 * |(ψ s).2.1| + Mα * |deriv (fun t ↦ (ψ t).2.1) s| +
          |(ψ s).2.1| ^ 2 / 2 := by
    filter_upwards [hF_sub] with s hs
    have hα := hMα s hs
    have hα2 : (ψ s).1 ^ 2 ≤ Mα ^ 2 := by
      rw [← sq_abs (ψ s).1]; nlinarith [abs_nonneg (ψ s).1]
    calc |a * (ψ s).2.1 * (ψ s).1 ^ 2 - (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s +
            (ψ s).2.1 ^ 2 / 2|
        ≤ |a * (ψ s).2.1 * (ψ s).1 ^ 2 - (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s| +
            |(ψ s).2.1 ^ 2 / 2| := abs_add_le _ _
      _ ≤ |a * (ψ s).2.1 * (ψ s).1 ^ 2| + |(ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s| +
            |(ψ s).2.1 ^ 2 / 2| := by gcongr; exact abs_sub _ _
      _ = a * |(ψ s).2.1| * (ψ s).1 ^ 2 + |(ψ s).1| * |deriv (fun t ↦ (ψ t).2.1) s| +
            |(ψ s).2.1| ^ 2 / 2 := by
          rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg (sq_nonneg (ψ s).1),
            abs_mul, abs_div, abs_two, abs_pow]
      _ ≤ a * |(ψ s).2.1| * Mα ^ 2 + Mα * |deriv (fun t ↦ (ψ t).2.1) s| +
            |(ψ s).2.1| ^ 2 / 2 := by gcongr
      _ = _ := by ring
  have h0' : Tendsto (fun s ↦ a * Mα ^ 2 * |(ψ s).2.1| +
      Mα * |deriv (fun t ↦ (ψ t).2.1) s| + |(ψ s).2.1| ^ 2 / 2) F (𝓝 0) := by
    simpa using (((hτ.abs.const_mul (a * Mα ^ 2)).add
      (hτ'.abs.const_mul Mα)).add (((hτ.abs.pow 2).div_const 2)))
  have hlim : Tendsto (fun s ↦ a * (ψ s).2.1 * (ψ s).1 ^ 2 -
      (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s + (ψ s).2.1 ^ 2 / 2) F (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hbd))
  have hlim_abs : Tendsto (fun s ↦ |a * (ψ s).2.1 * (ψ s).1 ^ 2 -
      (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s + (ψ s).2.1 ^ 2 / 2|) F (𝓝 0) := by
    simpa only [abs_zero] using hlim.abs
  obtain ⟨s, hs_lt, hs_mem⟩ :=
    ((hlim_abs.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and hF_sub).exists
  rcases hnovo with hH | hS
  · obtain ⟨heq, hc⟩ := hH s hs_mem.1
    have h1 : c * (ψ s).1 ^ 2 < 0 := by
      have hsub := (abs_lt.mp hs_lt).1
      linarith [show (c + a * (ψ s).2.1) * (ψ s).1 ^ 2 =
        c * (ψ s).1 ^ 2 + a * (ψ s).2.1 * (ψ s).1 ^ 2 by ring]
    nlinarith [sq_nonneg (ψ s).1]
  · obtain ⟨heq, hc⟩ := hS s hs_mem.1
    have h1 : 0 < c * (ψ s).1 ^ 2 := by
      have hsub := (abs_lt.mp hs_lt).2
      linarith [show (c + a * (ψ s).2.1) * (ψ s).1 ^ 2 =
        c * (ψ s).1 ^ 2 + a * (ψ s).2.1 * (ψ s).1 ^ 2 by ring]
    nlinarith [sq_nonneg (ψ s).1]

/-- **Lemma `c40l4extra`** (`\label{c40l4extra}`):
(i) if $c \ge 0$ and $\psi(0) \in H$, then
$\lim_{s \to \omega_-} \alpha(s) = \lim_{s \to \omega_+} \alpha(s) = -\infty$;
(ii) if $c \le 0$ and $\psi(0) \in S$, then
$\lim_{s \to \omega_-} |\alpha(s)| = \lim_{s \to \omega_+} |\alpha(s)| = +\infty$. -/
theorem lem_c40l4extra {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I) :
    (0 ≤ c → ψ 0 ∈ setH →
      Tendsto (fun s ↦ (ψ s).1) (leftEnd I) atBot ∧
      Tendsto (fun s ↦ (ψ s).1) (rightEnd I) atBot) ∧
    (c ≤ 0 → ψ 0 ∈ setS →
      Tendsto (fun s ↦ |(ψ s).1|) (leftEnd I) atTop ∧
      Tendsto (fun s ↦ |(ψ s).1|) (rightEnd I) atTop) := by
  have hsol := hmax.isSsSolOn
  have hcont_α : ContinuousOn (fun s ↦ (ψ s).1) I :=
    continuous_fst.comp_continuousOn hsol.continuousOn
  constructor
  · intro hc hH
    have h0 : ψ 0 ∈ setH ∪ setC ∪ setS := Or.inl (Or.inl hH)
    have hunbdd_l : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio (0 : ℝ), |(ψ s).1| ≤ Mα := fun ⟨Mα, hMα⟩ ↦ by
      obtain ⟨hIic, _, hτ, hτ'⟩ := lem_g2_left ha hmax hnontriv h0 hsol.zero_mem ⟨Mα, hMα⟩
      refine novo_contradicts_tau_tendsto_zero ha (F := atBot) (S := Iio 0) ?_ hMα hτ hτ'
        (Or.inl fun s hs ↦ ⟨(lem_novo_setH hsol hH hs).1, hc⟩)
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
      exact ⟨hIic hs.le, hs⟩
    have hunbdd_r : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi (0 : ℝ), |(ψ s).1| ≤ Mα := fun ⟨Mα, hMα⟩ ↦ by
      obtain ⟨hIci, _, hτ, hτ'⟩ := lem_g2_right ha hmax hnontriv h0 hsol.zero_mem ⟨Mα, hMα⟩
      refine novo_contradicts_tau_tendsto_zero ha (F := atTop) (S := Ioi 0) ?_ hMα hτ hτ'
        (Or.inl fun s hs ↦ ⟨(lem_novo_setH hsol hH hs).1, hc⟩)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact ⟨hIci hs.le, hs⟩
    obtain ⟨s₁, hs₁, s₂, hs₂, _, hm₁, hm₂⟩ := (lem_ln6 ha hmax hnontriv h0).1 hc
    have hunbdd_l₁ := tail_unbdd_of_left_unbdd hsol hs₁ hsol.zero_mem hcont_α hunbdd_l
    have hunbdd_r₂ := tail_unbdd_of_right_unbdd hsol hs₂ hsol.zero_mem hcont_α hunbdd_r
    refine ⟨(tendsto_leftEnd_atBot_iff ⟨0, hsol.zero_mem⟩).mpr fun B ↦ ?_,
      (tendsto_rightEnd_atBot_iff ⟨0, hsol.zero_mem⟩).mpr fun B ↦ ?_⟩
    · rcases exists_forall_le_or_ge_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁ hcont_α hm₁.1
          hunbdd_l₁ with ⟨_, hbot⟩ | ⟨_, htop⟩
      · obtain ⟨u, hu, hfu⟩ := hbot B
        exact ⟨u, hu.1, hfu⟩
      · obtain ⟨u, hu, hfu⟩ := htop 1
        obtain ⟨s, hs⟩ := exists_mem_I_inter_Iio hsol.isOpen hu.1
        have hneg := (mem_setH_iff.mp (mem_setH_of_isSsSolOn hsol hH hs.1)).2
        linarith [hfu s hs]
    · rcases exists_forall_le_or_ge_of_mono_unbdd_right hsol.isOpen hsol.ordConnected hs₂ hcont_α
          hm₂.1 hunbdd_r₂ with ⟨_, htop⟩ | ⟨_, hbot⟩
      · obtain ⟨u, hu, hfu⟩ := htop 1
        obtain ⟨s, hs⟩ := exists_mem_I_inter_Ioi hsol.isOpen hu.1
        have hneg := (mem_setH_iff.mp (mem_setH_of_isSsSolOn hsol hH hs.1)).2
        linarith [hfu s hs]
      · obtain ⟨u, hu, hfu⟩ := hbot B
        exact ⟨u, hu.1, hfu⟩
  · intro hc hS
    have h0 : ψ 0 ∈ setH ∪ setC ∪ setS := Or.inr hS
    have hunbdd_l : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio (0 : ℝ), |(ψ s).1| ≤ Mα := fun ⟨Mα, hMα⟩ ↦ by
      obtain ⟨hIic, _, hτ, hτ'⟩ := lem_g2_left ha hmax hnontriv h0 hsol.zero_mem ⟨Mα, hMα⟩
      refine novo_contradicts_tau_tendsto_zero ha (F := atBot) (S := Iio 0) ?_ hMα hτ hτ'
        (Or.inr fun s hs ↦ ⟨(lem_novo_setS hsol hS hs).1, hc⟩)
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
      exact ⟨hIic hs.le, hs⟩
    have hunbdd_r : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi (0 : ℝ), |(ψ s).1| ≤ Mα := fun ⟨Mα, hMα⟩ ↦ by
      obtain ⟨hIci, _, hτ, hτ'⟩ := lem_g2_right ha hmax hnontriv h0 hsol.zero_mem ⟨Mα, hMα⟩
      refine novo_contradicts_tau_tendsto_zero ha (F := atTop) (S := Ioi 0) ?_ hMα hτ hτ'
        (Or.inr fun s hs ↦ ⟨(lem_novo_setS hsol hS hs).1, hc⟩)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact ⟨hIci hs.le, hs⟩
    have hunbdd_ψl : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio (0 : ℝ), ‖ψ s‖ ≤ M := fun ⟨M, hM⟩ ↦
      hunbdd_l ⟨M, fun s hs ↦ by
        have := hM s hs; rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at this; exact this.1⟩
    have hunbdd_ψr : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi (0 : ℝ), ‖ψ s‖ ≤ M := fun ⟨M, hM⟩ ↦
      hunbdd_r ⟨M, fun s hs ↦ by
        have := hM s hs; rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at this; exact this.1⟩
    obtain ⟨s₁, hs₁, _, hm₁⟩ := tailMono3_of_unbdd_left ha hmax hnontriv h0 hsol.zero_mem hunbdd_ψl
    obtain ⟨s₂, hs₂, _, hm₂⟩ := tailMono3_of_unbdd_right ha hmax hnontriv h0 hsol.zero_mem hunbdd_ψr
    exact ⟨tendsto_abs_leftEnd_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁ hcont_α hm₁.1
        (tail_unbdd_of_left_unbdd hsol hs₁ hsol.zero_mem hcont_α hunbdd_l),
      tendsto_abs_rightEnd_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₂ hcont_α hm₂.1
        (tail_unbdd_of_right_unbdd hsol hs₂ hsol.zero_mem hcont_α hunbdd_r)⟩

/-- **Lemma `c40l3`** (`\label{c40l3}`): if $c \ge 0$ and $\psi(0) \in H$, then $\alpha$ has a
unique critical point $s_0 \in I$, which is its global maximum on $I$, with $\tau > 0$ on
$I \cap (-\infty, s_0)$ and $\tau < 0$ on $I \cap (s_0, +\infty)$. -/
theorem lem_c40l3 {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (hH : ψ 0 ∈ setH) :
    ∃ s₀ ∈ I, IsMaxOn (fun t ↦ (ψ t).1) I s₀ ∧
      deriv (fun t ↦ (ψ t).1) s₀ = 0 ∧ (ψ s₀).2.1 = 0 ∧
      (∀ s ∈ I, (ψ s).2.1 = 0 → s = s₀) ∧
      (∀ s ∈ I, s < s₀ → 0 < (ψ s).2.1) ∧
      (∀ s ∈ I, s₀ < s → (ψ s).2.1 < 0) := by
  have hsol := hmax.isSsSolOn
  have hcont_α : ContinuousOn (fun s ↦ (ψ s).1) I :=
    continuous_fst.comp_continuousOn hsol.continuousOn
  have hcont_τ : ContinuousOn (fun s ↦ (ψ s).2.1) I :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  obtain ⟨hl_bot, hr_bot⟩ := (lem_c40l4extra ha hmax hnontriv).1 hc hH
  obtain ⟨u₁, hu₁, hbot⟩ :=
    (tendsto_leftEnd_atBot_iff ⟨0, hsol.zero_mem⟩).mp hl_bot ((ψ 0).1 - 1)
  obtain ⟨u₂, hu₂, htop⟩ :=
    (tendsto_rightEnd_atBot_iff ⟨0, hsol.zero_mem⟩).mp hr_bot ((ψ 0).1 - 1)
  have hmin_mem : min u₁ 0 ∈ I := by
    rcases le_total u₁ 0 with h | h <;> simp [h, hu₁, hsol.zero_mem]
  have hmax_mem : max u₂ 0 ∈ I := by
    rcases le_total u₂ 0 with h | h <;> simp [h, hu₂, hsol.zero_mem]
  obtain ⟨a₁, ha₁_I, ha₁_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen hmin_mem
  obtain ⟨a₂, ha₂_I, ha₂_gt⟩ := exists_mem_I_inter_Ioi hsol.isOpen hmax_mem
  have ha₁_neg : a₁ < 0 := ha₁_lt.trans_le (min_le_right u₁ 0)
  have ha₂_pos : 0 < a₂ := (le_max_right u₂ 0).trans_lt ha₂_gt
  have ha₁_val : (ψ a₁).1 ≤ (ψ 0).1 - 1 :=
    hbot a₁ ⟨ha₁_I, ha₁_lt.trans_le (min_le_left u₁ 0)⟩
  have ha₂_val : (ψ a₂).1 ≤ (ψ 0).1 - 1 :=
    htop a₂ ⟨ha₂_I, (le_max_left u₂ 0).trans_lt ha₂_gt⟩
  have hsub := hsol.ordConnected.out ha₁_I ha₂_I
  obtain ⟨s₀, hs₀_cc, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ha₁_neg.le, ha₂_pos.le⟩ (hcont_α.mono hsub)
  have hs₀_oo : s₀ ∈ Ioo a₁ a₂ := by
    have h0_le : (ψ 0).1 ≤ (ψ s₀).1 := hs₀_max ⟨ha₁_neg.le, ha₂_pos.le⟩
    exact ⟨lt_of_le_of_ne hs₀_cc.1 fun heq ↦ by rw [← heq] at h0_le; linarith,
      lt_of_le_of_ne hs₀_cc.2 fun heq ↦ by rw [heq] at h0_le; linarith⟩
  have hs₀ : s₀ ∈ I := hsub hs₀_cc
  have hloc₀ : IsLocalMax (fun t ↦ (ψ t).1) s₀ :=
    hs₀_max.isLocalMax (mem_of_superset (Ioo_mem_nhds hs₀_oo.1 hs₀_oo.2) Ioo_subset_Icc_self)
  have hcrit₀ : deriv (fun t ↦ (ψ t).1) s₀ = 0 := hloc₀.deriv_eq_zero
  have hτ₀ : (ψ s₀).2.1 = 0 := by rw [← deriv_alpha_eq hsol hs₀]; exact hcrit₀
  have hmax_all : IsMaxOn (fun t ↦ (ψ t).1) I s₀ :=
    (lem_ln1 hmax hnontriv hs₀ hcrit₀).2.2.2.1 hc (Or.inl hH)
  have hcrit_neg : ∀ m ∈ I, (ψ m).2.1 = 0 →
      c * (ψ m).1 - (ψ m).2.2 < 0 ∧
      HasDerivAt (deriv (fun t ↦ (ψ t).1)) (c * (ψ m).1 - (ψ m).2.2) m := fun m hm hτm ↦ by
    have hmH := mem_setH_of_isSsSolOn hsol hH hm
    have hneg : c * (ψ m).1 - (ψ m).2.2 < 0 := by
      nlinarith [(mem_setH_iff.mp hmH).2, setH_eta_pos hmH, hc]
    refine ⟨hneg, by simpa [hτm] using hasDerivAt2_alpha hsol hm⟩
  have hno_two_zeros : ∀ u ∈ I, ∀ v ∈ I, u < v → (ψ u).2.1 = 0 → (ψ v).2.1 = 0 → False :=
    fun u hu v hv huv hτu hτv ↦ by
      have hcrit_u : deriv (fun t ↦ (ψ t).1) u = 0 := by rw [deriv_alpha_eq hsol hu, hτu]
      have hcrit_v : deriv (fun t ↦ (ψ t).1) v = 0 := by rw [deriv_alpha_eq hsol hv, hτv]
      have hmax_u : IsMaxOn (fun t ↦ (ψ t).1) I u :=
        (lem_ln1 hmax hnontriv hu hcrit_u).2.2.2.1 hc (Or.inl hH)
      have hmax_v : IsMaxOn (fun t ↦ (ψ t).1) I v :=
        (lem_ln1 hmax hnontriv hv hcrit_v).2.2.2.1 hc (Or.inl hH)
      obtain ⟨hneg_u, hd2_u⟩ := hcrit_neg u hu hτu
      have hstrict_u := strictLocalMax_of_hasDerivAt2_neg (hasDerivAt_alpha hsol hu).continuousAt
        hcrit_u hd2_u hneg_u
      have hev_gt : ∀ᶠ t in 𝓝[>] u, (ψ t).1 < (ψ u).1 := (nhdsGT_le_nhdsNE u) hstrict_u
      obtain ⟨ε, hε, hball⟩ := (nhdsGT_basis u).eventually_iff.mp hev_gt
      let t₀ := (u + min v ε) / 2
      have ht₀_oo : t₀ ∈ Ioo u v :=
        ⟨by dsimp [t₀]; linarith [lt_min huv hε], by dsimp [t₀]; linarith [min_le_left v ε]⟩
      have ht₀_lt : (ψ t₀).1 < (ψ u).1 :=
        hball ⟨ht₀_oo.1, by dsimp [t₀]; linarith [lt_min huv hε, min_le_right v ε]⟩
      have hsub_s : Icc u v ⊆ I := hsol.ordConnected.out hu hv
      obtain ⟨m, hm_cc, hm_min⟩ := isCompact_Icc.exists_isMinOn
        ⟨u, le_rfl, huv.le⟩ (hcont_α.mono hsub_s)
      have hm_le : (ψ m).1 ≤ (ψ t₀).1 := hm_min ⟨ht₀_oo.1.le, ht₀_oo.2.le⟩
      have heq_end : (ψ u).1 = (ψ v).1 := le_antisymm (hmax_v hu) (hmax_u hv)
      have hm_oo : m ∈ Ioo u v :=
        ⟨lt_of_le_of_ne hm_cc.1 fun heq ↦ by rw [← heq] at hm_le; linarith,
         lt_of_le_of_ne hm_cc.2 fun heq ↦ by rw [heq, ← heq_end] at hm_le; linarith⟩
      have hm_I : m ∈ I := hsub_s hm_cc
      have hloc_m : IsLocalMin (fun t ↦ (ψ t).1) m :=
        hm_min.isLocalMin (mem_of_superset (Ioo_mem_nhds hm_oo.1 hm_oo.2) Ioo_subset_Icc_self)
      have hm_crit : deriv (fun t ↦ (ψ t).1) m = 0 := hloc_m.deriv_eq_zero
      have hm_τ : (ψ m).2.1 = 0 := by rw [← deriv_alpha_eq hsol hm_I]; exact hm_crit
      have hpos := (lem_ln1 hmax hnontriv hm_I hm_crit).2.1.mp hloc_m
      linarith [(hcrit_neg m hm_I hm_τ).1]
  have huniq : ∀ s ∈ I, (ψ s).2.1 = 0 → s = s₀ := fun s hs hτs ↦ by
    rcases lt_trichotomy s s₀ with hlt | rfl | hgt
    · exact False.elim (hno_two_zeros s hs s₀ hs₀ hlt hτs hτ₀)
    · rfl
    · exact False.elim (hno_two_zeros s₀ hs₀ s hs hgt hτ₀ hτs)
  have hpos_left : ∀ s ∈ I, s < s₀ → 0 < (ψ s).2.1 := fun s hs hlt ↦ by
    by_contra hle; have hle' := not_lt.mp hle
    have hα_lt : (ψ s).1 < (ψ s₀).1 := lt_of_le_of_ne (hmax_all hs) fun heq ↦ by
      obtain ⟨r, hr, hdr⟩ := exists_deriv_eq_zero hlt (hcont_α.mono (hsol.ordConnected.out hs hs₀))
        heq
      have hrI := hsol.ordConnected.out hs hs₀ ⟨hr.1.le, hr.2.le⟩
      exact hr.2.ne (huniq r hrI (by rw [← deriv_alpha_eq hsol hrI]; exact hdr))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (ψ t).1) (fun t ↦ (ψ t).2.1) hlt
      (hcont_α.mono (hsol.ordConnected.out hs hs₀))
      fun t ht ↦ hasDerivAt_alpha hsol (hsol.ordConnected.out hs hs₀ ⟨ht.1.le, ht.2.le⟩)
    have hξ_pos : 0 < (ψ ξ).2.1 := by
      have := div_pos (sub_pos.mpr hα_lt) (sub_pos.mpr hlt)
      linarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hξ.1.le
      (hcont_τ.mono ((Icc_subset_Icc_right hξ.2.le).trans (hsol.ordConnected.out hs hs₀)))
      ⟨hle', hξ_pos.le⟩
    have hzI := hsol.ordConnected.out hs hs₀ ⟨hz.1, hz.2.trans hξ.2.le⟩
    exact (hz.2.trans_lt hξ.2).ne (huniq z hzI hz0)
  have hneg_right : ∀ s ∈ I, s₀ < s → (ψ s).2.1 < 0 := fun s hs hlt ↦ by
    by_contra hge; have hge' := not_lt.mp hge
    have hα_lt : (ψ s).1 < (ψ s₀).1 := lt_of_le_of_ne (hmax_all hs) fun heq ↦ by
      obtain ⟨r, hr, hdr⟩ := exists_deriv_eq_zero hlt
        (hcont_α.mono (hsol.ordConnected.out hs₀ hs)) heq.symm
      have hrI := hsol.ordConnected.out hs₀ hs ⟨hr.1.le, hr.2.le⟩
      exact hr.1.ne' (huniq r hrI (by rw [← deriv_alpha_eq hsol hrI]; exact hdr))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (ψ t).1) (fun t ↦ (ψ t).2.1) hlt
      (hcont_α.mono (hsol.ordConnected.out hs₀ hs))
      fun t ht ↦ hasDerivAt_alpha hsol (hsol.ordConnected.out hs₀ hs ⟨ht.1.le, ht.2.le⟩)
    have hξ_neg : (ψ ξ).2.1 < 0 := by
      have := div_neg_of_neg_of_pos (sub_neg.mpr hα_lt) (sub_pos.mpr hlt)
      linarith
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hξ.2.le
      (hcont_τ.mono ((Icc_subset_Icc_left hξ.1.le).trans (hsol.ordConnected.out hs₀ hs)))
      ⟨hξ_neg.le, hge'⟩
    have hzI := hsol.ordConnected.out hs₀ hs ⟨hξ.1.le.trans hz.1, hz.2⟩
    exact (hξ.1.trans_le hz.1).ne' (huniq z hzI hz0)
  exact ⟨s₀, hs₀, hmax_all, hcrit₀, hτ₀, huniq, hpos_left, hneg_right⟩

end Papers.arxiv_2109_03677
