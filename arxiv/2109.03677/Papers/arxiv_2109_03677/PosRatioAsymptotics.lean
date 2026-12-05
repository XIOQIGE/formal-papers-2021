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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2109_03677.OdeCorrespondence
public import Papers.arxiv_2109_03677.OdeLimitsAndEnds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt

/-!
# Asymptotic Behavior for Positive Ratio ($c > 0$)

Formalization of the $c > 0$ asymptotic classification of self-similar curvature-flow ODE
solutions `\eqref{s2}` in $H, C, S$, saddle-point linearization on $S$, stable/unstable sets
`\eqref{w2}`, and curvature asymptotics from Section 2 of `Self_similar_cone2021.tex`
(`lines 901–999`).

## Main declarations

- `lem_c41l8`: right global extension, $(\eta, c + a\tau) \to (0, 0)$ at $+\infty$, and
  $(\tau, \eta) \to (+\infty, +\infty)$ at $\omega_-$ for $c > 0$ in $H$.
- `lem_c41l9`: left and right asymptotics (blow-up or convergence to $0$) for $c > 0$ in $C$.
- `posRatioSaddlePt`, `tangentS`, `lem_c41ld1`: saddle singularities $\pm p \in S$, tangent
  planes $T_{\pm p} S$, and repaired eigenvalues of $d\Phi_{\pm p}$.
- `stableSet`, `unstableSet`, `stableSetPm`, `unstableSetPm`: stable and unstable sets
  `\eqref{w2}` of $\pm p$ in $S$.
- `lem_c41ld7d8`: blow-up of $|\alpha|$ off $W^{u/s}(\pm p)$ and endpoint dichotomy for
  $c + a\tau$ in $S$.
- `cor_c10_11_12`: curvature endpoint behavior for self-similar CF solutions with $c > 0$.

## Source correspondence & errata

- `Self_similar_cone2021.tex` Section 2 (`Lemma c41l8`, `Lemma c41l9`, `Lemma c41ld1`,
  `\eqref{w2}`, `Lemma c41ld7d8`, `Corollary coroc10_11_12`, lines 901–999).
- `Lemma c41ld1` (`\eqref{la}`, line 936): the source swaps the signs of the eigenvalues at $p$
  and $-p$; `lem_c41ld1` states the true signs
  $(-a \pm \sqrt{a^2 + 16c^2}) / (2\sqrt{2c})$ at $p$ and
  $(a \pm \sqrt{a^2 + 16c^2}) / (2\sqrt{2c})$ at $-p$.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2109_03677

/-! ### 1. Endpoint, Calculus, and Convergence Helpers -/

private lemma tail_unbdd_of_right_unbdd {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hsol : IsSsSolOn a c ψ I) {s₂ sbar : ℝ} (hs₂ : s₂ ∈ I) (hsbar : sbar ∈ I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hunbdd : ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, |f s| ≤ M) :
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

private lemma deriv_nonpos_of_antitoneOn_right {I : Set ℝ} (hI : IsOpen I) {s₂ : ℝ}
    {f f' : ℝ → ℝ} (ha : AntitoneOn f (I ∩ Ioi s₂))
    (hd : ∀ s ∈ I ∩ Ioi s₂, HasDerivAt f (f' s) s) {s : ℝ} (hs : s ∈ I ∩ Ioi s₂) :
    f' s ≤ 0 := by
  have hslope : ∀ᶠ t in 𝓝[>] s, slope f s t ≤ 0 := by
    filter_upwards [nhdsWithin_le_nhds ((hI.inter isOpen_Ioi).mem_nhds hs),
      self_mem_nhdsWithin] with t ht (hst : s < t)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha hs ht hst.le)) (sub_pos.mpr hst).le
  exact le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (hd s hs)).mono_left
    (nhdsGT_le_nhdsNE s)) hslope

private lemma not_bdd_left_of_tendsto_atBot {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : Tendsto f (leftEnd I) atBot) {sbar : ℝ} (hsbar : sbar ∈ I) :
    ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, |f s| ≤ M := by
  intro ⟨M, hM⟩
  obtain ⟨u, hu, hfu⟩ := (tendsto_leftEnd_atBot_iff ⟨sbar, hsbar⟩).mp hf (-(M + 1))
  have hmin : min u sbar ∈ I := by
    rcases le_total u sbar with h | h <;> simp [h, hu, hsbar]
  obtain ⟨s, hsI, hs_lt⟩ := exists_mem_I_inter_Iio hI hmin
  have h1 := hfu s ⟨hsI, hs_lt.trans_le (min_le_left u sbar)⟩
  have h2 := (abs_le.mp (hM s ⟨hsI, hs_lt.trans_le (min_le_right u sbar)⟩)).1
  linarith

private lemma not_bdd_left_of_tendsto_atTop {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : Tendsto f (leftEnd I) atTop) {sbar : ℝ} (hsbar : sbar ∈ I) :
    ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Iio sbar, |f s| ≤ M := by
  intro ⟨M, hM⟩
  obtain ⟨u, hu, hfu⟩ := (tendsto_leftEnd_atTop_iff ⟨sbar, hsbar⟩).mp hf (M + 1)
  have hmin : min u sbar ∈ I := by
    rcases le_total u sbar with h | h <;> simp [h, hu, hsbar]
  obtain ⟨s, hsI, hs_lt⟩ := exists_mem_I_inter_Iio hI hmin
  have h1 := hfu s ⟨hsI, hs_lt.trans_le (min_le_left u sbar)⟩
  have h2 := (abs_le.mp (hM s ⟨hsI, hs_lt.trans_le (min_le_right u sbar)⟩)).2
  linarith

private lemma not_bdd_right_of_tendsto_atBot {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : Tendsto f (rightEnd I) atBot) {sbar : ℝ} (hsbar : sbar ∈ I) :
    ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, |f s| ≤ M := by
  intro ⟨M, hM⟩
  obtain ⟨u, hu, hfu⟩ := (tendsto_rightEnd_atBot_iff ⟨sbar, hsbar⟩).mp hf (-(M + 1))
  have hmax : max u sbar ∈ I := by
    rcases le_total u sbar with h | h <;> simp [h, hu, hsbar]
  obtain ⟨s, hsI, hs_gt⟩ := exists_mem_I_inter_Ioi hI hmax
  have h1 := hfu s ⟨hsI, (le_max_left u sbar).trans_lt hs_gt⟩
  have h2 := (abs_le.mp (hM s ⟨hsI, (le_max_right u sbar).trans_lt hs_gt⟩)).1
  linarith

private lemma not_bdd_right_of_tendsto_atTop {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → ℝ} (hf : Tendsto f (rightEnd I) atTop) {sbar : ℝ} (hsbar : sbar ∈ I) :
    ¬ ∃ M : ℝ, ∀ s ∈ I ∩ Ioi sbar, |f s| ≤ M := by
  intro ⟨M, hM⟩
  obtain ⟨u, hu, hfu⟩ := (tendsto_rightEnd_atTop_iff ⟨sbar, hsbar⟩).mp hf (M + 1)
  have hmax : max u sbar ∈ I := by
    rcases le_total u sbar with h | h <;> simp [h, hu, hsbar]
  obtain ⟨s, hsI, hs_gt⟩ := exists_mem_I_inter_Ioi hI hmax
  have h1 := hfu s ⟨hsI, (le_max_left u sbar).trans_lt hs_gt⟩
  have h2 := (abs_le.mp (hM s ⟨hsI, (le_max_right u sbar).trans_lt hs_gt⟩)).2
  linarith

private lemma ici_zero_subset_of_ici_subset {I : Set ℝ} (hord : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {sbar : ℝ} (hsbar : sbar ∈ I) (hsub : Ici sbar ⊆ I) :
    Ici 0 ⊆ I := fun s hs ↦ by
  rcases le_or_gt sbar s with hle | hlt
  · exact hsub hle
  · exact hord.out h0 hsbar ⟨hs, hlt.le⟩

private lemma iic_zero_subset_of_iic_subset {I : Set ℝ} (hord : I.OrdConnected)
    (h0 : (0 : ℝ) ∈ I) {sbar : ℝ} (hsbar : sbar ∈ I) (hsub : Iic sbar ⊆ I) :
    Iic 0 ⊆ I := fun s hs ↦ by
  rcases le_or_gt s sbar with hle | hlt
  · exact hsub hle
  · exact hord.out hsbar h0 ⟨hlt.le, hs⟩

private lemma not_bddBelow_of_iic_subset {I : Set ℝ} {sbar : ℝ} (hsub : Iic sbar ⊆ I) :
    ¬ BddBelow I := fun ⟨B, hB⟩ ↦ by
  have hmem := hsub (min_le_left sbar (B - 1))
  linarith [hB hmem, min_le_right sbar (B - 1)]

private lemma not_bddAbove_of_ici_subset {I : Set ℝ} {sbar : ℝ} (hsub : Ici sbar ⊆ I) :
    ¬ BddAbove I := fun ⟨B, hB⟩ ↦ by
  have hmem := hsub (le_max_left sbar (B + 1))
  linarith [hB hmem, le_max_right sbar (B + 1)]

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

private lemma tendsto_zero_of_sq_tendsto_zero {f : ℝ → ℝ} {F : Filter ℝ}
    (hf2 : Tendsto (fun s ↦ f s ^ 2) F (𝓝 0)) : Tendsto f F (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  rw [Metric.tendsto_nhds] at hf2 ⊢
  intro ε hε
  filter_upwards [hf2 (ε ^ 2) (sq_pos_of_pos hε)] with s hs
  rw [Real.dist_eq, sub_zero, abs_sq, ← sq_abs] at hs
  rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hs

/-! ### 2. Lemma `c41l8`: Asymptotics for $c > 0$ in $H$ -/

/-- **Lemma `c41l8`** (`\label{c41l8}`, lines 905–915): if $a > 0$, $c > 0$, and $\psi$ is a
non-trivial maximal solution of `\eqref{s2}` with $\psi(0) \in H$, then $\omega_+ = +\infty$,
$\lim_{s \to +\infty} (c + a\tau(s)) = \lim_{s \to +\infty} \eta(s) = 0$, and
$\lim_{s \to \omega_-} \tau(s) = \lim_{s \to \omega_-} \eta(s) = +\infty$. -/
theorem lem_c41l8 {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I) (hH : ψ 0 ∈ setH) :
    Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
    Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 0) ∧
    Tendsto (fun s ↦ (ψ s).2.2) atTop (𝓝 0) ∧
    Tendsto (fun s ↦ (ψ s).2.1) (leftEnd I) atTop ∧
    Tendsto (fun s ↦ (ψ s).2.2) (leftEnd I) atTop := by
  have hsol := hmax.isSsSolOn
  have h0 : ψ 0 ∈ setH ∪ setC ∪ setS := Or.inl (Or.inl hH)
  obtain ⟨s₀, hs₀, _, _, hτ₀, _, hpos_left, hneg_right⟩ :=
    lem_c40l3 ha hc.le hmax hnontriv hH
  obtain ⟨hα_left, hα_right⟩ := (lem_c40l4extra ha hmax hnontriv).1 hc.le hH
  have hα_neg : ∀ s ∈ I, (ψ s).1 < 0 :=
    fun s hs ↦ (mem_setH_iff.mp (mem_setH_of_isSsSolOn hsol hH hs)).2
  have hη_pos : ∀ s ∈ I, 0 < (ψ s).2.2 :=
    fun s hs ↦ setH_eta_pos (mem_setH_of_isSsSolOn hsol hH hs)
  have hinv_eq : ∀ s ∈ I, 2 * (ψ s).1 * (ψ s).2.2 + (ψ s).2.1 ^ 2 = -1 := fun s hs ↦ by
    have h := (mem_setH_iff.mp (mem_setH_of_isSsSolOn hsol hH hs)).1
    rwa [ssInvariant_def] at h
  have hcont_τ : ContinuousOn (fun s ↦ (ψ s).2.1) I :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hcont_η : ContinuousOn (fun s ↦ (ψ s).2.2) I :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hsol.continuousOn
  let k : ℝ → ℝ := fun s ↦ c + a * (ψ s).2.1
  have hcont_k : ContinuousOn k I := continuousOn_const.add (continuousOn_const.mul hcont_τ)
  have hη₀_pos : 0 < (ψ s₀).2.2 := hη_pos s₀ hs₀
  have hex_neg : ∃ r ∈ I ∩ Ioi s₀, k r < 0 := by
    by_contra hnot
    push Not at hnot
    have hη_mono : MonotoneOn (fun s ↦ (ψ s).2.2) (I ∩ Ici s₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (hsol.ordConnected.inter ordConnected_Ici).convex
        (hcont_η.mono inter_subset_left)
        (fun s hs ↦ (hasDerivAt_eta hsol (interior_subset hs).1).hasDerivWithinAt)
        fun s hs ↦ by
          rcases eq_or_lt_of_le (interior_subset hs).2 with heq | hgt
          · rw [← heq, hτ₀, mul_zero]
          · have hs_gt : s ∈ I ∩ Ioi s₀ := ⟨(interior_subset hs).1, hgt⟩
            have hks : 0 ≤ c + a * (ψ s).2.1 := hnot s hs_gt
            nlinarith [hneg_right s hs_gt.1 hgt]
    obtain ⟨u, hu, hαu⟩ :=
      (tendsto_rightEnd_atBot_iff ⟨s₀, hs₀⟩).mp hα_right
        (-((1 + (c / a) ^ 2) / (2 * (ψ s₀).2.2)) - 1)
    have hmax_u : max u s₀ ∈ I := by rcases le_total u s₀ with h | h <;> simp [h, hu, hs₀]
    obtain ⟨s, hsI, hs_gt⟩ := exists_mem_I_inter_Ioi hsol.isOpen hmax_u
    have hs_u : s ∈ I ∩ Ioi u := ⟨hsI, (le_max_left u s₀).trans_lt hs_gt⟩
    have hs_s₀ : s ∈ I ∩ Ioi s₀ := ⟨hsI, (le_max_right u s₀).trans_lt hs_gt⟩
    have hαs := hαu s hs_u
    have hηs : (ψ s₀).2.2 ≤ (ψ s).2.2 := hη_mono ⟨hs₀, le_rfl⟩ ⟨hsI, hs_s₀.2.le⟩ hs_s₀.2.le
    have hk_nn : 0 ≤ c + a * (ψ s).2.1 := hnot s hs_s₀
    have hτ_neg : (ψ s).2.1 < 0 := hneg_right s hsI hs_s₀.2
    have hτ_lb : -(c / a) ≤ (ψ s).2.1 := by
      rw [← neg_div, div_le_iff₀ ha, mul_comm]; linarith
    have hτ_sq : (ψ s).2.1 ^ 2 ≤ (c / a) ^ 2 := by nlinarith
    have hprod_lt : 2 * (ψ s).1 * (ψ s).2.2 < -(1 + (c / a) ^ 2) := by
      have h1 : 2 * (ψ s).1 * (ψ s₀).2.2 ≤
          2 * (-((1 + (c / a) ^ 2) / (2 * (ψ s₀).2.2)) - 1) * (ψ s₀).2.2 := by nlinarith
      have h2 : 2 * (ψ s).1 * (ψ s).2.2 ≤ 2 * (ψ s).1 * (ψ s₀).2.2 := by
        nlinarith [hα_neg s hsI]
      have h3 : 2 * (-((1 + (c / a) ^ 2) / (2 * (ψ s₀).2.2)) - 1) * (ψ s₀).2.2 =
          -(1 + (c / a) ^ 2) - 2 * (ψ s₀).2.2 := by field_simp [hη₀_pos.ne']
      linarith
    linarith [hinv_eq s hsI]
  obtain ⟨r, hr, hkr⟩ := hex_neg
  have hks₀ : k s₀ = c := by simp [k, hτ₀]
  obtain ⟨s₁, hs₁_cc, hks₁⟩ := intermediate_value_Icc' hr.2.le
    (hcont_k.mono (hsol.ordConnected.out hs₀ hr.1)) ⟨hkr.le, hks₀ ▸ hc.le⟩
  have hs₁I : s₁ ∈ I := hsol.ordConnected.out hs₀ hr.1 hs₁_cc
  have hs₁_gt : s₀ < s₁ := lt_of_le_of_ne hs₁_cc.1 fun h ↦ by
    rw [← h, hks₀] at hks₁; exact hc.ne' hks₁
  have hk_d : ∀ s ∈ I, HasDerivAt k (a * ((c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2)) s :=
    fun s hs ↦ ((hasDerivAt_tau hsol hs).const_mul a).const_add c
  have hk_zero_deriv : ∀ s ∈ I, k s = 0 → deriv k s = -a * (ψ s).2.2 ∧ deriv k s < 0 :=
    fun s hs hkz ↦ by
      have hdk : deriv k s = -a * (ψ s).2.2 := by
        rw [(hk_d s hs).deriv]
        change a * (k s * (ψ s).1 - (ψ s).2.2) = -a * (ψ s).2.2
        rw [hkz, zero_mul, zero_sub]; ring
      exact ⟨hdk, hdk ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (hη_pos s hs)⟩
  have hk_neg_right : ∀ s ∈ I ∩ Ioi s₁, k s < 0 := by
    intro s hs
    by_contra hnot
    have hks : 0 ≤ k s := not_lt.mp hnot
    have hk'_s₁ : a * ((c + a * (ψ s₁).2.1) * (ψ s₁).1 - (ψ s₁).2.2) < 0 := by
      rw [← (hk_d s₁ hs₁I).deriv]
      exact (hk_zero_deriv s₁ hs₁I hks₁).2
    have hslope_lt : ∀ᶠ t in 𝓝[>] s₁, slope k s₁ t < 0 :=
      ((hasDerivAt_iff_tendsto_slope.mp (hk_d s₁ hs₁I)).mono_left
        (nhdsGT_le_nhdsNE s₁)).eventually (eventually_lt_nhds hk'_s₁)
    obtain ⟨d, hd, hball⟩ := (nhdsGT_basis s₁).eventually_iff.mp hslope_lt
    let t := (s₁ + min s d) / 2
    have hts₁ : s₁ < t := by dsimp [t]; linarith [lt_min hs.2 hd]
    have hts : t < s := by dsimp [t]; linarith [min_le_left s d, lt_min hs.2 hd]
    have htd : t < d := by dsimp [t]; linarith [min_le_right s d, lt_min hs.2 hd]
    have htI : t ∈ I := hsol.ordConnected.out hs₁I hs.1 ⟨hts₁.le, hts.le⟩
    have hsl : slope k s₁ t < 0 := hball ⟨hts₁, htd⟩
    rw [slope_def_field, hks₁, sub_zero] at hsl
    have hkt : k t < 0 := (div_neg_iff.mp hsl).elim (fun h ↦ by linarith) fun h ↦ h.1
    have hsub_ts : Icc t s ⊆ I := hsol.ordConnected.out htI hs.1
    have hfin := finite_zeros_of_compact
      (fun x hx ↦ (hk_d x (hsub_ts hx)).differentiableAt)
      (fun x hx hkx ↦ (hk_zero_deriv x (hsub_ts hx) hkx).2.ne)
    obtain ⟨z, hz, hkz⟩ := intermediate_value_Icc hts.le (hcont_k.mono hsub_ts) ⟨hkt.le, hks⟩
    let F := hfin.toFinset
    have hF_ne : F.Nonempty := ⟨z, hfin.mem_toFinset.mpr ⟨hz, hkz⟩⟩
    let z₀ := F.min' hF_ne
    have hz₀_mem := hfin.mem_toFinset.mp (F.min'_mem hF_ne)
    have hz₀I : z₀ ∈ I := hsub_ts hz₀_mem.1
    have hz₀_k : k z₀ = 0 := hz₀_mem.2
    have htz₀ : t < z₀ :=
      lt_of_le_of_ne hz₀_mem.1.1 fun h ↦ by rw [h] at hkt; linarith [hz₀_k]
    have hk_neg_oo : ∀ x ∈ Ioo t z₀, k x < 0 := fun x hx ↦ by
      by_contra hx_nn
      obtain ⟨w, hw, hkw⟩ := intermediate_value_Icc hx.1.le
        (hcont_k.mono ((Icc_subset_Icc_right (hx.2.le.trans hz₀_mem.1.2)).trans hsub_ts))
        ⟨hkt.le, not_lt.mp hx_nn⟩
      have hwF : w ∈ F := hfin.mem_toFinset.mpr
        ⟨⟨hw.1, hw.2.trans (hx.2.le.trans hz₀_mem.1.2)⟩, hkw⟩
      exact (hw.2.trans_lt hx.2).not_ge (F.min'_le w hwF)
    have hslope_pos : ∀ᶠ x in 𝓝[<] z₀, 0 ≤ slope k z₀ x := by
      filter_upwards [Ioo_mem_nhdsLT htz₀] with x hx
      rw [slope_def_field, hz₀_k, sub_zero]
      exact (div_pos_of_neg_of_neg (hk_neg_oo x hx) (sub_neg.mpr hx.2)).le
    have hderiv_nn : 0 ≤ deriv k z₀ := by
      rw [(hk_d z₀ hz₀I).deriv]
      exact ge_of_tendsto
        ((hasDerivAt_iff_tendsto_slope.mp (hk_d z₀ hz₀I)).mono_left (nhdsLT_le_nhdsNE z₀))
        hslope_pos
    linarith [(hk_zero_deriv z₀ hz₀I hz₀_mem.2).2]
  have hη_anti_r : AntitoneOn (fun s ↦ (ψ s).2.2) (I ∩ Ici s₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (hsol.ordConnected.inter ordConnected_Ici).convex
      (hcont_η.mono inter_subset_left)
      (fun s hs ↦ (hasDerivAt_eta hsol (interior_subset hs).1).hasDerivWithinAt)
      fun s hs ↦ by
        rcases eq_or_lt_of_le (interior_subset hs).2 with heq | hgt
        · rw [← heq]
          change -k s₁ * (ψ s₁).2.1 ≤ 0
          rw [hks₁, neg_zero, zero_mul]
        · have hs_gt : s ∈ I ∩ Ioi s₁ := ⟨(interior_subset hs).1, hgt⟩
          have hτ_neg : (ψ s).2.1 < 0 := hneg_right s hs_gt.1 (hs₁_gt.trans hgt)
          exact mul_nonpos_of_nonneg_of_nonpos
            (neg_nonneg.mpr (hk_neg_right s hs_gt).le) hτ_neg.le
  have hη_bdd_r : ∀ s ∈ I ∩ Ioi s₁, |(ψ s).2.2| ≤ (ψ s₁).2.2 := fun s hs ↦ by
    rw [abs_of_pos (hη_pos s hs.1)]
    exact hη_anti_r ⟨hs₁I, le_rfl⟩ ⟨hs.1, hs.2.le⟩ hs.2.le
  have hunbdd_α_r : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi s₁, |(ψ s).1| ≤ Mα :=
    not_bdd_right_of_tendsto_atBot hsol.isOpen hα_right hs₁I
  obtain ⟨hη_top_r, _⟩ | ⟨hIci₁, hunbdd_above, hη_lim_r, hk_lim_r⟩ :=
    lem_g3_right ha hmax hnontriv h0 hs₁I hunbdd_α_r
  · exfalso
    exact not_bdd_right_of_tendsto_atTop hsol.isOpen hη_top_r hs₁I
      ⟨(ψ s₁).2.2, fun s hs ↦ by rw [abs_abs]; exact hη_bdd_r s hs⟩
  have hIci0 : Ici 0 ⊆ I :=
    ici_zero_subset_of_ici_subset hsol.ordConnected hsol.zero_mem hs₁I hIci₁
  have hη_anti_l : AntitoneOn (fun s ↦ (ψ s).2.2) (I ∩ Iic s₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (hsol.ordConnected.inter ordConnected_Iic).convex
      (hcont_η.mono inter_subset_left)
      (fun s hs ↦ (hasDerivAt_eta hsol (interior_subset hs).1).hasDerivWithinAt)
      fun s hs ↦ by
        rcases eq_or_lt_of_le (interior_subset hs).2 with heq | hlt
        · rw [heq, hτ₀, mul_zero]
        · have hτ_pos := hpos_left s (interior_subset hs).1 hlt
          have hk_pos : 0 < c + a * (ψ s).2.1 := by nlinarith
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk_pos.le) hτ_pos.le
  have hτ_left : Tendsto (fun s ↦ (ψ s).2.1) (leftEnd I) atTop := by
    rw [tendsto_leftEnd_atTop_iff ⟨s₀, hs₀⟩]
    intro M
    let m := max M 0
    obtain ⟨u, hu, hαu⟩ := (tendsto_leftEnd_atBot_iff ⟨s₀, hs₀⟩).mp hα_left
      (-((m ^ 2 + 1) / (2 * (ψ s₀).2.2)) - 1)
    have hmin : min u s₀ ∈ I := by rcases le_total u s₀ with h | h <;> simp [h, hu, hs₀]
    refine ⟨min u s₀, hmin, fun s hs ↦ ?_⟩
    have hs_u : s ∈ I ∩ Iio u := ⟨hs.1, hs.2.trans_le (min_le_left u s₀)⟩
    have hs_s₀ : s < s₀ := hs.2.trans_le (min_le_right u s₀)
    have hαs := hαu s hs_u
    have hηs : (ψ s₀).2.2 ≤ (ψ s).2.2 := hη_anti_l ⟨hs.1, hs_s₀.le⟩ ⟨hs₀, le_rfl⟩ hs_s₀.le
    have hτs := hpos_left s hs.1 hs_s₀
    have hprod_gt : m ^ 2 + 1 < -(2 * (ψ s).1 * (ψ s).2.2) := by
      have h1 : 2 * (ψ s).1 * (ψ s₀).2.2 ≤
          2 * (-((m ^ 2 + 1) / (2 * (ψ s₀).2.2)) - 1) * (ψ s₀).2.2 := by nlinarith
      have h2 : 2 * (ψ s).1 * (ψ s).2.2 ≤ 2 * (ψ s).1 * (ψ s₀).2.2 := by
        nlinarith [hα_neg s hs.1]
      have h3 : 2 * (-((m ^ 2 + 1) / (2 * (ψ s₀).2.2)) - 1) * (ψ s₀).2.2 =
          -(m ^ 2 + 1) - 2 * (ψ s₀).2.2 := by field_simp [hη₀_pos.ne']
      linarith
    have hsq_gt : m ^ 2 < (ψ s).2.1 ^ 2 := by linarith [hinv_eq s hs.1]
    have hm_lt : m < (ψ s).2.1 := by nlinarith [le_max_right M 0]
    exact (le_max_left M 0).trans hm_lt.le
  have hunbdd_α_l : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio s₀, |(ψ s).1| ≤ Mα :=
    not_bdd_left_of_tendsto_atBot hsol.isOpen hα_left hs₀
  have hη_left : Tendsto (fun s ↦ (ψ s).2.2) (leftEnd I) atTop := by
    have : (leftEnd I).NeBot := leftEnd_neBot hsol.isOpen ⟨0, hsol.zero_mem⟩
    rcases lem_g3_left ha hmax hnontriv h0 hs₀ hunbdd_α_l with
      ⟨hη_abs, _⟩ | ⟨_, hunbdd_below, _, hk_bot⟩
    · refine hη_abs.congr' ?_
      filter_upwards [(leftEnd_hasBasis ⟨0, hsol.zero_mem⟩).mem_iff.mpr
        ⟨0, hsol.zero_mem, fun _ h ↦ h.1⟩] with s hs
      exact abs_of_pos (hη_pos s hs)
    · exfalso
      have hleft_eq : leftEnd I = atBot :=
        leftEnd_eq_atBot hsol.ordConnected ⟨0, hsol.zero_mem⟩ hunbdd_below
      have hk_top : Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot atTop :=
        hleft_eq ▸ (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop ha hτ_left))
      exact not_tendsto_atTop_of_tendsto_nhds hk_bot hk_top
  exact ⟨hIci0, hunbdd_above, hk_lim_r, hη_lim_r, hτ_left, hη_left⟩

/-! ### 3. Lemma `c41l9`: Asymptotics for $c > 0$ in $C$ -/

private lemma tendsto_zero_setC_of_bdd {a c Mα Mη : ℝ} (ha : 0 < a) (hc : 0 < c)
    {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hsol : IsSsSolOn a c ψ I) (hC : ψ 0 ∈ setC)
    {F : Filter ℝ} (hFI : ∀ᶠ s in F, s ∈ I)
    (hMα : ∀ᶠ s in F, |(ψ s).1| ≤ Mα) (hMη : ∀ᶠ s in F, |(ψ s).2.2| ≤ Mη)
    (hτ : Tendsto (fun s ↦ (ψ s).2.1) F (𝓝 0))
    (hτ' : Tendsto (fun s ↦ deriv (fun t ↦ (ψ t).2.1) s) F (𝓝 0)) :
    Tendsto ψ F (𝓝 0) := by
  have hrem1 : Tendsto (fun s ↦ -a * (ψ s).2.1 * (ψ s).1 ^ 2 +
      (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s - (ψ s).2.1 ^ 2 / 2) F (𝓝 0) := by
    have hbd : ∀ᶠ s in F, ‖-a * (ψ s).2.1 * (ψ s).1 ^ 2 +
        (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s - (ψ s).2.1 ^ 2 / 2‖ ≤
        a * Mα ^ 2 * |(ψ s).2.1| + Mα * |deriv (fun t ↦ (ψ t).2.1) s| + |(ψ s).2.1| ^ 2 / 2 := by
      filter_upwards [hMα] with s hs
      have hα2 : (ψ s).1 ^ 2 ≤ Mα ^ 2 := by rw [← sq_abs (ψ s).1]; nlinarith [abs_nonneg (ψ s).1]
      rw [Real.norm_eq_abs]
      calc |-a * (ψ s).2.1 * (ψ s).1 ^ 2 + (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s -
              (ψ s).2.1 ^ 2 / 2|
          ≤ |-a * (ψ s).2.1 * (ψ s).1 ^ 2 + (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s| +
              |(ψ s).2.1 ^ 2 / 2| := abs_sub _ _
        _ ≤ |-a * (ψ s).2.1 * (ψ s).1 ^ 2| + |(ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s| +
              |(ψ s).2.1 ^ 2 / 2| := by gcongr; exact abs_add_le _ _
        _ = a * |(ψ s).2.1| * (ψ s).1 ^ 2 + |(ψ s).1| * |deriv (fun t ↦ (ψ t).2.1) s| +
              |(ψ s).2.1| ^ 2 / 2 := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos ha, abs_of_nonneg (sq_nonneg (ψ s).1),
              abs_mul, abs_div, abs_two, abs_pow]
        _ ≤ a * |(ψ s).2.1| * Mα ^ 2 + Mα * |deriv (fun t ↦ (ψ t).2.1) s| +
              |(ψ s).2.1| ^ 2 / 2 := by gcongr
        _ = _ := by ring
    have h0' : Tendsto (fun s ↦ a * Mα ^ 2 * |(ψ s).2.1| +
        Mα * |deriv (fun t ↦ (ψ t).2.1) s| + |(ψ s).2.1| ^ 2 / 2) F (𝓝 0) := by
      simpa using ((hτ.abs.const_mul (a * Mα ^ 2)).add (hτ'.abs.const_mul Mα)).add
        ((hτ.abs.pow 2).div_const 2)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h0' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd)
  have hα2 : Tendsto (fun s ↦ (ψ s).1 ^ 2) F (𝓝 0) := by
    have heq : (fun s ↦ c * (ψ s).1 ^ 2) =ᶠ[F] fun s ↦ -a * (ψ s).2.1 * (ψ s).1 ^ 2 +
        (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s - (ψ s).2.1 ^ 2 / 2 := by
      filter_upwards [hFI] with s hs
      linarith [(lem_novo_setC hsol hC hs).1]
    have hcα2 : Tendsto (fun s ↦ c * (ψ s).1 ^ 2) F (𝓝 0) := hrem1.congr' heq.symm
    simpa [hc.ne'] using (hcα2.div_const c)
  have hα : Tendsto (fun s ↦ (ψ s).1) F (𝓝 0) := tendsto_zero_of_sq_tendsto_zero hα2
  have hrem2 : Tendsto (fun s ↦ -(ψ s).2.2 * deriv (fun t ↦ (ψ t).2.1) s -
      (c + a * (ψ s).2.1) * (ψ s).2.1 ^ 2 / 2) F (𝓝 0) := by
    have h1 : Tendsto (fun s ↦ -(ψ s).2.2 * deriv (fun t ↦ (ψ t).2.1) s) F (𝓝 0) := by
      have hbd : ∀ᶠ s in F, ‖-(ψ s).2.2 * deriv (fun t ↦ (ψ t).2.1) s‖ ≤
          Mη * |deriv (fun t ↦ (ψ t).2.1) s| := by
        filter_upwards [hMη] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      have h0' : Tendsto (fun s ↦ Mη * |deriv (fun t ↦ (ψ t).2.1) s|) F (𝓝 0) := by
        simpa using hτ'.abs.const_mul Mη
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h0' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd)
    have h2 : Tendsto (fun s ↦ (c + a * (ψ s).2.1) * (ψ s).2.1 ^ 2 / 2) F (𝓝 0) := by
      simpa using (((tendsto_const_nhds.add (hτ.const_mul a)).mul (hτ.pow 2)).div_const 2)
    simpa using h1.sub h2
  have hη2 : Tendsto (fun s ↦ (ψ s).2.2 ^ 2) F (𝓝 0) := by
    have heq : (fun s ↦ (ψ s).2.2 ^ 2) =ᶠ[F] fun s ↦ -(ψ s).2.2 * deriv (fun t ↦ (ψ t).2.1) s -
        (c + a * (ψ s).2.1) * (ψ s).2.1 ^ 2 / 2 := by
      filter_upwards [hFI] with s hs
      linarith [(lem_novo_setC hsol hC hs).2]
    exact hrem2.congr' heq.symm
  have hη : Tendsto (fun s ↦ (ψ s).2.2) F (𝓝 0) := tendsto_zero_of_sq_tendsto_zero hη2
  rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl, nhds_prod_eq, nhds_prod_eq]
  exact hα.prodMk (hτ.prodMk hη)

private lemma lem_c41l9_left_of_bdd {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (hC : ψ 0 ∈ setC) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hα_bdd : ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα) :
    Iic sbar ⊆ I ∧ ¬ BddBelow I ∧ Tendsto ψ atBot (𝓝 0) := by
  have hsol := hmax.isSsSolOn
  have h0 : ψ 0 ∈ setH ∪ setC ∪ setS := Or.inl (Or.inr hC)
  obtain ⟨hIic, hnb, hτ, hτ'⟩ := lem_g2_left ha hmax hnontriv h0 hsbar hα_bdd
  obtain ⟨_, ⟨Mη, hMη⟩, _, _⟩ := lem_c41_i_left ha hmax hnontriv h0 hsbar hα_bdd
  obtain ⟨Mα, hMα⟩ := hα_bdd
  have hev : ∀ᶠ s in atBot, s ∈ I ∩ Iio sbar := by
    filter_upwards [eventually_lt_atBot sbar] with s hs
    exact ⟨hIic hs.le, hs⟩
  exact ⟨hIic, hnb, tendsto_zero_setC_of_bdd ha hc hsol hC
    (hev.mono fun _ h ↦ h.1) (hev.mono hMα) (hev.mono hMη) hτ hτ'⟩

private lemma lem_c41l9_right_of_bdd {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (hC : ψ 0 ∈ setC) {sbar : ℝ} (hsbar : sbar ∈ I)
    (hα_bdd : ∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).1| ≤ Mα) :
    Ici sbar ⊆ I ∧ ¬ BddAbove I ∧ Tendsto ψ atTop (𝓝 0) := by
  have hsol := hmax.isSsSolOn
  have h0 : ψ 0 ∈ setH ∪ setC ∪ setS := Or.inl (Or.inr hC)
  obtain ⟨hIci, hna, hτ, hτ'⟩ := lem_g2_right ha hmax hnontriv h0 hsbar hα_bdd
  obtain ⟨_, ⟨Mη, hMη⟩, _, _⟩ := lem_c41_i_right ha hmax hnontriv h0 hsbar hα_bdd
  obtain ⟨Mα, hMα⟩ := hα_bdd
  have hev : ∀ᶠ s in atTop, s ∈ I ∩ Ioi sbar := by
    filter_upwards [eventually_gt_atTop sbar] with s hs
    exact ⟨hIci hs.le, hs⟩
  exact ⟨hIci, hna, tendsto_zero_setC_of_bdd ha hc hsol hC
    (hev.mono fun _ h ↦ h.1) (hev.mono hMα) (hev.mono hMη) hτ hτ'⟩

/-- **Lemma `c41l9`** (`\label{c41l9}`, lines 917–928): if $a > 0$, $c > 0$, and $\psi$ is a
non-trivial maximal solution of `\eqref{s2}` with $\psi(0) \in C$, then at $\omega_-$ either
$(\eta, c + a\tau) \to (+\infty, +\infty)$ or $\omega_- = -\infty$ and $\psi \to 0$ (hence
$c + a\tau \to c$); at $\omega_+$ we always have $\omega_+ = +\infty$ and $c + a\tau \to 0$ or
$\psi \to 0$ (hence $c + a\tau \to c$); and boundedness of $\alpha$ on any tail implies global
extension and $\psi \to 0$. -/
theorem lem_c41l9 {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I) (hC : ψ 0 ∈ setC) :
    ((Tendsto (fun s ↦ (ψ s).2.2) (leftEnd I) atTop ∧
      Tendsto (fun s ↦ c + a * (ψ s).2.1) (leftEnd I) atTop) ∨
      (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧ Tendsto ψ atBot (𝓝 0) ∧
        Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 c))) ∧
    Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
    (Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 0) ∨
      (Tendsto ψ atTop (𝓝 0) ∧ Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 c))) ∧
    (∀ sbar ∈ I,
      ((∃ Mα : ℝ, ∀ s ∈ I ∩ Iio sbar, |(ψ s).1| ≤ Mα) →
        Iic sbar ⊆ I ∧ ¬ BddBelow I ∧ Tendsto ψ atBot (𝓝 0)) ∧
      ((∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi sbar, |(ψ s).1| ≤ Mα) →
        Ici sbar ⊆ I ∧ ¬ BddAbove I ∧ Tendsto ψ atTop (𝓝 0))) := by
  have hsol := hmax.isSsSolOn
  have h0 : ψ 0 ∈ setH ∪ setC ∪ setS := Or.inl (Or.inr hC)
  have hα_le : ∀ s ∈ I, (ψ s).1 ≤ 0 := fun s hs ↦
    (mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC hs)).2.2.1
  have hη_ge : ∀ s ∈ I, 0 ≤ (ψ s).2.2 := fun s hs ↦
    (mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC hs)).2.2.2
  have hinv_eq : ∀ s ∈ I, 2 * (ψ s).1 * (ψ s).2.2 + (ψ s).2.1 ^ 2 = 0 := fun s hs ↦ by
    have h := (mem_setC_iff.mp (mem_setC_of_isSsSolOn hsol hC hs)).2.1
    rwa [ssInvariant_def] at h
  have hcont_α : ContinuousOn (fun s ↦ (ψ s).1) I :=
    continuous_fst.comp_continuousOn hsol.continuousOn
  have hcont_τ : ContinuousOn (fun s ↦ (ψ s).2.1) I :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hcont_η : ContinuousOn (fun s ↦ (ψ s).2.2) I :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hsol.continuousOn
  obtain ⟨s₁, hs₁, s₂, hs₂, _, hm₁, hm₂⟩ := (lem_ln6 ha hmax hnontriv h0).1 hc.le
  have hleft : (Tendsto (fun s ↦ (ψ s).2.2) (leftEnd I) atTop ∧
      Tendsto (fun s ↦ c + a * (ψ s).2.1) (leftEnd I) atTop) ∨
      (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧ Tendsto ψ atBot (𝓝 0) ∧
        Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 c)) := by
    by_cases hα_bdd : ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio s₁, |(ψ s).1| ≤ Mα
    · right
      obtain ⟨hIic₁, hnb, hlim⟩ := lem_c41l9_left_of_bdd ha hc hmax hnontriv hC hs₁ hα_bdd
      have hτ_lim : Tendsto (fun s ↦ (ψ s).2.1) atBot (𝓝 0) :=
        ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim)
      have hcab : Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 c) := by
        simpa using tendsto_const_nhds.add (hτ_lim.const_mul a)
      exact ⟨iic_zero_subset_of_iic_subset hsol.ordConnected hsol.zero_mem hs₁ hIic₁, hnb, hlim,
        hcab⟩
    · left
      have hα_mon : MonotoneOn (fun s ↦ (ψ s).1) (I ∩ Iio s₁) := by
        rcases exists_forall_le_or_ge_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁ hcont_α
            hm₁.1 hα_bdd with ⟨hm, _⟩ | ⟨_, htop⟩
        · exact hm
        · exfalso
          obtain ⟨u, hu, hfu⟩ := htop 1
          obtain ⟨s, hs⟩ := exists_mem_I_inter_Iio hsol.isOpen hu.1
          linarith [hα_le s hs.1, hfu s hs]
      have hτ_nn : ∀ s ∈ I ∩ Iio s₁, 0 ≤ (ψ s).2.1 := fun s hs ↦
        deriv_nonneg_of_monotoneOn hsol.isOpen hα_mon (fun t ht ↦ hasDerivAt_alpha hsol ht.1) hs
      rcases lem_g3_left ha hmax hnontriv h0 hs₁ hα_bdd with
        ⟨hη_abs, hcab_abs⟩ | ⟨hIic₁, _, _, hcab0⟩
      · have hη_ev : ∀ᶠ s in leftEnd I, |(ψ s).2.2| = (ψ s).2.2 := by
          filter_upwards [(leftEnd_hasBasis ⟨s₁, hs₁⟩).mem_iff.mpr ⟨s₁, hs₁, fun _ h ↦ h.1⟩]
            with s hs using abs_of_nonneg (hη_ge s hs)
        have hcab_ev : ∀ᶠ s in leftEnd I, |c + a * (ψ s).2.1| = c + a * (ψ s).2.1 := by
          filter_upwards [(leftEnd_hasBasis ⟨s₁, hs₁⟩).mem_iff.mpr ⟨s₁, hs₁, fun _ h ↦ h⟩]
            with s hs
          exact abs_of_pos (by nlinarith [hτ_nn s hs])
        exact ⟨hη_abs.congr' hη_ev, hcab_abs.congr' hcab_ev⟩
      · exfalso
        have hc_le0 : c ≤ 0 := ge_of_tendsto hcab0 (eventually_lt_atBot s₁ |>.mono fun s hs ↦ by
          have hs_mem : s ∈ I ∩ Iio s₁ := ⟨hIic₁ hs.le, hs⟩
          nlinarith [hτ_nn s hs_mem])
        linarith
  have hright : Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
      (Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 0) ∨
        (Tendsto ψ atTop (𝓝 0) ∧ Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 c))) := by
    by_cases hα_bdd : ∃ Mα : ℝ, ∀ s ∈ I ∩ Ioi s₂, |(ψ s).1| ≤ Mα
    · obtain ⟨hIci₂, hna, hlim⟩ := lem_c41l9_right_of_bdd ha hc hmax hnontriv hC hs₂ hα_bdd
      have hτ_lim : Tendsto (fun s ↦ (ψ s).2.1) atTop (𝓝 0) :=
        ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim)
      have hcab : Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 c) := by
        simpa using tendsto_const_nhds.add (hτ_lim.const_mul a)
      exact ⟨ici_zero_subset_of_ici_subset hsol.ordConnected hsol.zero_mem hs₂ hIci₂, hna,
        Or.inr ⟨hlim, hcab⟩⟩
    · have hα_bot : AntitoneOn (fun s ↦ (ψ s).1) (I ∩ Ioi s₂) ∧
          ∀ B : ℝ, ∃ u ∈ I ∩ Ioi s₂, ∀ s ∈ I ∩ Ioi u, (ψ s).1 ≤ B := by
        rcases exists_forall_le_or_ge_of_mono_unbdd_right hsol.isOpen hsol.ordConnected hs₂
            hcont_α hm₂.1 hα_bdd with ⟨_, htop⟩ | ⟨hant, hbot⟩
        · exfalso
          obtain ⟨u, hu, hfu⟩ := htop 1
          obtain ⟨s, hs⟩ := exists_mem_I_inter_Ioi hsol.isOpen hu.1
          linarith [hα_le s hs.1, hfu s hs]
        · exact ⟨hant, hbot⟩
      obtain ⟨hα_anti, hα_toBot⟩ := hα_bot
      have hτ_np : ∀ s ∈ I ∩ Ioi s₂, (ψ s).2.1 ≤ 0 := fun s hs ↦
        deriv_nonpos_of_antitoneOn_right hsol.isOpen hα_anti
          (fun t ht ↦ hasDerivAt_alpha hsol ht.1) hs
      have hτ_bdd : ∃ Mτ : ℝ, ∀ s ∈ I ∩ Ioi s₂, |(ψ s).2.1| ≤ Mτ := by
        by_contra hunbdd_τ
        obtain ⟨s₃, hs₃, hτ_s₃⟩ : ∃ s₃ ∈ I ∩ Ioi s₂,
            ∀ s ∈ I ∩ Ioi s₃, (ψ s).2.1 ≤ -(c / a) - 1 := by
          rcases exists_forall_le_or_ge_of_mono_unbdd_right hsol.isOpen hsol.ordConnected hs₂
              hcont_τ hm₂.2.1 hunbdd_τ with ⟨_, htop⟩ | ⟨_, hbot⟩
          · exfalso
            obtain ⟨u, hu, hfu⟩ := htop 1
            obtain ⟨s, hs⟩ := exists_mem_I_inter_Ioi hsol.isOpen hu.1
            linarith [hτ_np s ⟨hs.1, hu.2.trans hs.2⟩, hfu s hs]
          · exact hbot (-(c / a) - 1)
        obtain ⟨s₄, hs₄I, hs₄_gt⟩ := exists_mem_I_inter_Ioi hsol.isOpen hs₃.1
        have hη_anti : AntitoneOn (fun s ↦ (ψ s).2.2) (I ∩ Ici s₄) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (hsol.ordConnected.inter ordConnected_Ici).convex
            (hcont_η.mono inter_subset_left)
            (fun s hs ↦ (hasDerivAt_eta hsol (interior_subset hs).1).hasDerivWithinAt)
            fun s hs ↦ by
              have hs_gt : s ∈ I ∩ Ioi s₃ :=
                ⟨(interior_subset hs).1, hs₄_gt.trans_le (interior_subset hs).2⟩
              have hτs := hτ_s₃ s ⟨hs_gt.1, hs_gt.2⟩
              have hcab_neg : c + a * (ψ s).2.1 ≤ -a := by
                have h1 : a * (ψ s).2.1 ≤ a * (-(c / a) - 1) :=
                  mul_le_mul_of_nonneg_left hτs ha.le
                have h2 : a * (-(c / a) - 1) = -c - a := by field_simp [ha.ne']
                linarith
              have hτ_neg : (ψ s).2.1 < 0 := by
                have : 0 < c / a := div_pos hc ha
                linarith
              exact mul_nonpos_of_nonneg_of_nonpos
                (neg_nonneg.mpr (hcab_neg.trans (neg_nonpos.mpr ha.le))) hτ_neg.le
        have hη_bdd : ∃ Mη : ℝ, ∀ s ∈ I ∩ Ioi s₄, |(ψ s).2.2| ≤ Mη :=
          ⟨(ψ s₄).2.2, fun s hs ↦ by
            rw [abs_of_nonneg (hη_ge s hs.1)]
            exact hη_anti ⟨hs₄I, le_rfl⟩ ⟨hs.1, hs.2.le⟩ hs.2.le⟩
        obtain ⟨hτ_bdd4, _, _⟩ := lem_c41_ii_right ha hmax hnontriv h0 hs₄I hη_bdd
        exact tail_unbdd_of_right_unbdd hsol hs₄I hs₂ hcont_τ hunbdd_τ hτ_bdd4
      obtain ⟨Mτ, hMτ⟩ := hτ_bdd
      obtain ⟨u, hu, hαu⟩ := hα_toBot (-1)
      have huI : u ∈ I := hu.1
      have hα_neg1 : ∀ s ∈ I ∩ Ioi u, (ψ s).1 ≤ -1 := hαu
      have hη_bdd_u : ∀ s ∈ I ∩ Ioi u, |(ψ s).2.2| ≤ Mτ ^ 2 / 2 := fun s hs ↦ by
        have hs₂_mem : s ∈ I ∩ Ioi s₂ := ⟨hs.1, hu.2.trans hs.2⟩
        have hτs := hMτ s hs₂_mem
        have hτsq : (ψ s).2.1 ^ 2 ≤ Mτ ^ 2 := by
          rw [← sq_abs (ψ s).2.1]; nlinarith [abs_nonneg (ψ s).2.1]
        have h1 : 2 * (ψ s).2.2 ≤ -2 * (ψ s).1 * (ψ s).2.2 := by
          have hα1 := hα_neg1 s hs
          have hηnn := hη_ge s hs.1
          nlinarith
        have hinv := hinv_eq s hs.1
        rw [abs_of_nonneg (hη_ge s hs.1)]
        linarith
      have hunbdd_u := tail_unbdd_of_right_unbdd hsol huI hs₂ hcont_α hα_bdd
      rcases lem_g3_right ha hmax hnontriv h0 huI hunbdd_u with
        ⟨hη_top, _⟩ | ⟨hIci_u, hna, _, hcab0⟩
      · exfalso
        exact not_bdd_right_of_tendsto_atTop hsol.isOpen hη_top huI
          ⟨Mτ ^ 2 / 2, fun s hs ↦ by rw [abs_abs]; exact hη_bdd_u s hs⟩
      · exact ⟨ici_zero_subset_of_ici_subset hsol.ordConnected hsol.zero_mem huI hIci_u, hna,
          Or.inl hcab0⟩
  exact ⟨hleft, hright.1, hright.2.1, hright.2.2, fun sbar hsbar ↦
    ⟨lem_c41l9_left_of_bdd ha hc hmax hnontriv hC hsbar,
     lem_c41l9_right_of_bdd ha hc hmax hnontriv hC hsbar⟩⟩

/-! ### 4. Saddle Points $\pm p \in S$ and Linearization (`Lemma c41ld1`) -/

/-- Positive-ratio saddle singularity $p = (-1/\sqrt{2c}, 0, -c/\sqrt{2c}) \in S$
(`Lemma c41ld1`). -/
noncomputable def posRatioSaddlePt (c : ℝ) : ℝ × ℝ × ℝ :=
  (-1 / Real.sqrt (2 * c), 0, -c / Real.sqrt (2 * c))

lemma posRatioSaddlePt_def (c : ℝ) :
    posRatioSaddlePt c = (-1 / Real.sqrt (2 * c), 0, -c / Real.sqrt (2 * c)) := by rfl

@[simp] lemma posRatioSaddlePt_fst (c : ℝ) :
    (posRatioSaddlePt c).1 = -1 / Real.sqrt (2 * c) := by rfl

@[simp] lemma posRatioSaddlePt_snd_fst (c : ℝ) :
    (posRatioSaddlePt c).2.1 = 0 := by rfl

@[simp] lemma posRatioSaddlePt_snd_snd (c : ℝ) :
    (posRatioSaddlePt c).2.2 = -c / Real.sqrt (2 * c) := by rfl

/-- Tangent plane $T_{\pm p} S = \{w \in \mathbb{R}^3 \mid w_3 = -c w_1\}$ to the hyperboloid
$S = \{2\alpha\eta + \tau^2 = 1\}$ at $\pm p$. -/
def tangentS (c : ℝ) : Submodule ℝ (ℝ × ℝ × ℝ) where
  carrier := {w | w.2.2 = -c * w.1}
  add_mem' {u v} hu hv := by
    change (u + v).2.2 = -c * (u + v).1
    simp only [Prod.snd_add, Prod.fst_add]
    rw [hu, hv]; ring
  zero_mem' := by change (0 : ℝ) = -c * 0; ring
  smul_mem' r {u} hu := by
    change (r • u).2.2 = -c * (r • u).1
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    rw [hu]; ring

@[simp] lemma mem_tangentS_iff {c : ℝ} {w : ℝ × ℝ × ℝ} :
    w ∈ tangentS c ↔ w.2.2 = -c * w.1 := Iff.rfl

private noncomputable def coordFstCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private noncomputable def coordSndCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private noncomputable def coordTrdCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private lemma fderiv_ssInvariant_at_eq (q : ℝ × ℝ × ℝ) :
    fderiv ℝ ssInvariant q =
      (2 * q.2.2) • coordFstCLM + (2 * q.2.1) • coordSndCLM + (2 * q.1) • coordTrdCLM := by
  have heq : ssInvariant = fun ψ : ℝ × ℝ × ℝ ↦ 2 * ψ.1 * ψ.2.2 + ψ.2.1 ^ 2 := by
    funext ψ; exact ssInvariant_def ψ
  have hα : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ ψ.1) coordFstCLM q :=
    coordFstCLM.hasFDerivAt
  have hτ : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ ψ.2.1) coordSndCLM q :=
    coordSndCLM.hasFDerivAt
  have hη : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ ψ.2.2) coordTrdCLM q :=
    coordTrdCLM.hasFDerivAt
  have h1 : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ 2 * ψ.1) ((2 : ℝ) • coordFstCLM) q :=
    hα.const_mul 2
  have h2 : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ 2 * ψ.1 * ψ.2.2)
      ((2 * q.1) • coordTrdCLM + q.2.2 • ((2 : ℝ) • coordFstCLM)) q :=
    h1.fun_mul hη
  have h3 : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ ψ.2.1 ^ 2)
      (q.2.1 • coordSndCLM + q.2.1 • coordSndCLM) q := by
    simpa only [sq] using hτ.fun_mul hτ
  have hsum : HasFDerivAt ssInvariant
      (((2 * q.1) • coordTrdCLM + q.2.2 • ((2 : ℝ) • coordFstCLM)) +
        (q.2.1 • coordSndCLM + q.2.1 • coordSndCLM)) q :=
    heq ▸ h2.fun_add h3
  rw [hsum.fderiv]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp [coordFstCLM, coordSndCLM, coordTrdCLM]
  ring

private lemma fderiv_ssVecField_at_eq (a c : ℝ) (q : ℝ × ℝ × ℝ) (hqτ : q.2.1 = 0) :
    fderiv ℝ (ssVecField a c) q =
      coordSndCLM.prod ((c • coordFstCLM + (a * q.1) • coordSndCLM - coordTrdCLM).prod
        ((-c) • coordSndCLM)) := by
  have heq : ssVecField a c = fun ψ : ℝ × ℝ × ℝ ↦
      (ψ.2.1, (c + a * ψ.2.1) * ψ.1 - ψ.2.2, -(c + a * ψ.2.1) * ψ.2.1) := by
    funext ψ; exact ssVecField_def a c ψ
  have hα : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ ψ.1) coordFstCLM q :=
    coordFstCLM.hasFDerivAt
  have hτ : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ ψ.2.1) coordSndCLM q :=
    coordSndCLM.hasFDerivAt
  have hη : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ ψ.2.2) coordTrdCLM q :=
    coordTrdCLM.hasFDerivAt
  have hcab : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ c + a * ψ.2.1) (a • coordSndCLM) q :=
    (hτ.const_mul a).const_add c
  have h2 : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ (c + a * ψ.2.1) * ψ.1 - ψ.2.2)
      (((c + a * q.2.1) • coordFstCLM + q.1 • (a • coordSndCLM)) - coordTrdCLM) q :=
    (hcab.fun_mul hα).fun_sub hη
  have h3 : HasFDerivAt (fun ψ : ℝ × ℝ × ℝ ↦ -(c + a * ψ.2.1) * ψ.2.1)
      ((-(c + a * q.2.1)) • coordSndCLM + q.2.1 • (-(a • coordSndCLM))) q :=
    hcab.fun_neg.fun_mul hτ
  have hall : HasFDerivAt (ssVecField a c) (coordSndCLM.prod
      ((((c + a * q.2.1) • coordFstCLM + q.1 • (a • coordSndCLM)) - coordTrdCLM).prod
      ((-(c + a * q.2.1)) • coordSndCLM + q.2.1 • (-(a • coordSndCLM))))) q :=
    heq ▸ hτ.prodMk (h2.prodMk h3)
  rw [hall.fderiv]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  ext <;> simp [coordFstCLM, coordSndCLM, coordTrdCLM, hqτ]; ring

private lemma fderiv_ssVecField_apply_of_tau_zero {a c : ℝ} {q w : ℝ × ℝ × ℝ}
    (hqτ : q.2.1 = 0) :
    fderiv ℝ (ssVecField a c) q w = (w.2.1, c * w.1 + a * q.1 * w.2.1 - w.2.2, -c * w.2.1) := by
  rw [fderiv_ssVecField_at_eq a c q hqτ]
  ext <;> simp [coordFstCLM, coordSndCLM, coordTrdCLM]

/-- **Lemma `c41ld1`** (`\label{c41ld1}`, lines 932–953, with repaired signs in `\eqref{la}`):
for $a > 0$ and $c > 0$, $\pm p = \pm (-1/\sqrt{2c}, 0, -c/\sqrt{2c})$ are the unique singular
points of `\eqref{s2}` in $S$, their tangent planes
$T_{\pm p} S = \ker d(2\alpha\eta + \tau^2)_{\pm p}$ are `tangentS c` and invariant under
$d\Phi_{\pm p}$, and the eigenvalues of $d\Phi_p|_{T_p S}$ and $d\Phi_{-p}|_{T_{-p} S}$ are
respectively $(-a \pm \sqrt{a^2 + 16c^2})/(2\sqrt{2c})$ and
$(a \pm \sqrt{a^2 + 16c^2})/(2\sqrt{2c})$. -/
theorem lem_c41ld1 {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    let p := posRatioSaddlePt c
    p ∈ setS ∧ (-p) ∈ setS ∧ ssVecField a c p = 0 ∧ ssVecField a c (-p) = 0 ∧
    (∀ q ∈ setS, ssVecField a c q = 0 ↔ q = p ∨ q = -p) ∧
    tangentS c = LinearMap.ker (fderiv ℝ ssInvariant p).toLinearMap ∧
    tangentS c = LinearMap.ker (fderiv ℝ ssInvariant (-p)).toLinearMap ∧
    (∀ w ∈ tangentS c,
      fderiv ℝ (ssVecField a c) p w ∈ tangentS c ∧
      fderiv ℝ (ssVecField a c) (-p) w ∈ tangentS c) ∧
    (∀ μ : ℝ,
      (∃ w ∈ tangentS c, w ≠ 0 ∧ fderiv ℝ (ssVecField a c) p w = μ • w) ↔
        μ = (-a + Real.sqrt (a ^ 2 + 16 * c ^ 2)) / (2 * Real.sqrt (2 * c)) ∨
        μ = (-a - Real.sqrt (a ^ 2 + 16 * c ^ 2)) / (2 * Real.sqrt (2 * c))) ∧
    (∀ μ : ℝ,
      (∃ w ∈ tangentS c, w ≠ 0 ∧ fderiv ℝ (ssVecField a c) (-p) w = μ • w) ↔
        μ = (a + Real.sqrt (a ^ 2 + 16 * c ^ 2)) / (2 * Real.sqrt (2 * c)) ∨
        μ = (a - Real.sqrt (a ^ 2 + 16 * c ^ 2)) / (2 * Real.sqrt (2 * c))) := by
  intro p
  let r := Real.sqrt (2 * c)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = 2 * c := Real.sq_sqrt (by linarith)
  have hp_eq : p = (-1 / r, 0, -c / r) := rfl
  have hnp_eq : -p = (1 / r, 0, c / r) := by
    rw [hp_eq]; ext <;> simp [neg_div]
  have hpS : p ∈ setS := by
    rw [mem_setS_iff, hp_eq, ssInvariant_mk]
    field_simp [hr_pos.ne']
    rw [hr_sq]; ring
  have hnpS : (-p) ∈ setS := by
    rw [mem_setS_iff, hnp_eq, ssInvariant_mk]
    field_simp [hr_pos.ne']
    rw [hr_sq]; ring
  have hp_zero : ssVecField a c p = 0 := by
    rw [ssVecField_def, hp_eq]
    ext <;> simp; ring
  have hnp_zero : ssVecField a c (-p) = 0 := by
    rw [ssVecField_def, hnp_eq]
    ext <;> simp; ring
  have huniq : ∀ q ∈ setS, ssVecField a c q = 0 ↔ q = p ∨ q = -p := fun q hqS ↦ by
    constructor
    · intro hqz
      rw [ssVecField_def] at hqz
      have hτ : q.2.1 = 0 := congrArg Prod.fst hqz
      have hη : q.2.2 = c * q.1 := by
        have h := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hqz
        dsimp only at h
        simp only [Prod.snd_zero, Prod.fst_zero, hτ, mul_zero, add_zero] at h
        linarith
      have hinv := mem_setS_iff.mp hqS
      rw [ssInvariant_def, hτ, hη, sq, mul_zero, add_zero] at hinv
      have hprod : (q.1 - 1 / r) * (q.1 + 1 / r) = 0 := by
        have h2 : 2 * c * q.1 ^ 2 = 1 := by linarith
        have h3 : (1 / r) ^ 2 = 1 / (2 * c) := by rw [one_div_pow, hr_sq]
        nlinarith [show 2 * c * ((1 / r) ^ 2) = 1 by rw [h3]; field_simp [hc.ne']]
      rcases mul_eq_zero.mp hprod with h1 | h1
      · right
        have hα : q.1 = 1 / r := sub_eq_zero.mp h1
        rw [hnp_eq]; ext <;> simp [hα, hτ, hη]; ring
      · left
        have hα : q.1 = -1 / r := by rw [eq_neg_of_add_eq_zero_left h1]; ring
        rw [hp_eq]; ext <;> simp [hα, hτ, hη]; ring
    · rintro (rfl | rfl) <;> [exact hp_zero; exact hnp_zero]
  have hker_eq : ∀ q : ℝ × ℝ × ℝ, q.1 ≠ 0 → q.2.1 = 0 → q.2.2 = c * q.1 →
      tangentS c = LinearMap.ker (fderiv ℝ ssInvariant q).toLinearMap := fun q hq1 hq2 hq3 ↦ by
    ext w
    rw [mem_tangentS_iff, LinearMap.mem_ker]
    change w.2.2 = -c * w.1 ↔ (fderiv ℝ ssInvariant q) w = 0
    rw [fderiv_ssInvariant_at_eq q]
    simp only [add_apply, smul_apply, smul_eq_mul,
      coordFstCLM, coordSndCLM, coordTrdCLM, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hq2, hq3]
    constructor
    · intro hw; rw [hw]; ring
    · intro hw
      have hmul : (2 * q.1) * (c * w.1 + w.2.2) = 0 := by linarith
      have hsum : c * w.1 + w.2.2 = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hq1)
      linarith
  have hker_p : tangentS c = LinearMap.ker (fderiv ℝ ssInvariant p).toLinearMap :=
    hker_eq p (by rw [hp_eq]; dsimp; exact div_ne_zero (by norm_num) hr_pos.ne')
      rfl (by rw [hp_eq]; dsimp; ring)
  have hker_np : tangentS c = LinearMap.ker (fderiv ℝ ssInvariant (-p)).toLinearMap :=
    hker_eq (-p) (by rw [hnp_eq]; dsimp; exact div_ne_zero one_ne_zero hr_pos.ne')
      (by rw [hnp_eq]) (by rw [hnp_eq]; dsimp; ring)
  have hinv_T : ∀ w ∈ tangentS c,
      fderiv ℝ (ssVecField a c) p w ∈ tangentS c ∧
      fderiv ℝ (ssVecField a c) (-p) w ∈ tangentS c := fun w _ ↦ by
    rw [mem_tangentS_iff, mem_tangentS_iff,
      fderiv_ssVecField_apply_of_tau_zero (q := p) rfl,
      fderiv_ssVecField_apply_of_tau_zero (q := -p) (by rw [hnp_eq])]
    exact ⟨rfl, rfl⟩
  have heig_char : ∀ (q : ℝ × ℝ × ℝ), q.2.1 = 0 → ∀ μ : ℝ,
      (∃ w ∈ tangentS c, w ≠ 0 ∧ fderiv ℝ (ssVecField a c) q w = μ • w) ↔
        μ ^ 2 - a * q.1 * μ - 2 * c = 0 := fun q hqτ μ ↦ by
    constructor
    · rintro ⟨w, hwT, hw0, hweq⟩
      rw [mem_tangentS_iff] at hwT
      rw [fderiv_ssVecField_apply_of_tau_zero hqτ] at hweq
      have h1 : w.2.1 = μ * w.1 := congrArg Prod.fst hweq
      have h2 : c * w.1 + a * q.1 * w.2.1 - w.2.2 = μ * w.2.1 :=
        congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hweq
      have hw1_ne : w.1 ≠ 0 := fun h0 ↦ hw0 (by ext <;> simp [h0, h1, hwT])
      have hquad : (μ ^ 2 - a * q.1 * μ - 2 * c) * w.1 = 0 := by
        linear_combination (a * q.1 - μ) * h1 - h2 - hwT
      exact (mul_eq_zero.mp hquad).resolve_right hw1_ne
    · intro hquad
      refine ⟨(1, μ, -c), by rw [mem_tangentS_iff]; simp, fun h0 ↦ by
          simpa using congrArg Prod.fst h0, ?_⟩
      rw [fderiv_ssVecField_apply_of_tau_zero hqτ]
      ext <;> simp [smul_eq_mul]
      · linear_combination -hquad
      · ring
  have hdisc_pos : 0 < a ^ 2 + 16 * c ^ 2 :=
    add_pos (sq_pos_of_pos ha) (mul_pos (by norm_num) (sq_pos_of_pos hc))
  let d := Real.sqrt (a ^ 2 + 16 * c ^ 2)
  have hd_sq : d ^ 2 = a ^ 2 + 16 * c ^ 2 := Real.sq_sqrt hdisc_pos.le
  have hroots_p : ∀ μ : ℝ,
      (∃ w ∈ tangentS c, w ≠ 0 ∧ fderiv ℝ (ssVecField a c) p w = μ • w) ↔
        μ = (-a + d) / (2 * r) ∨ μ = (-a - d) / (2 * r) := fun μ ↦ by
    rw [heig_char p rfl μ]
    have hfact : 4 * r ^ 2 * (μ ^ 2 - a * p.1 * μ - 2 * c) =
        (2 * r * μ + a - d) * (2 * r * μ + a + d) := by
      have hp1 : p.1 = -1 / r := rfl
      rw [hp1]
      have h1 : 4 * r ^ 2 * (μ ^ 2 - a * (-1 / r) * μ - 2 * c) =
          4 * r ^ 2 * μ ^ 2 + 4 * a * r * μ - 8 * c * r ^ 2 := by
        field_simp [hr_pos.ne']; ring
      rw [h1, show (2 * r * μ + a - d) * (2 * r * μ + a + d) =
        4 * r ^ 2 * μ ^ 2 + 4 * a * r * μ + a ^ 2 - d ^ 2 by ring, hd_sq, hr_sq]
      ring
    have h4r2 : 4 * r ^ 2 ≠ 0 := by positivity
    constructor
    · intro h
      have h0 : (2 * r * μ + a - d) * (2 * r * μ + a + d) = 0 := by rw [← hfact, h, mul_zero]
      rcases mul_eq_zero.mp h0 with hm | hm
      · left; exact (eq_div_iff (by positivity)).mpr (by linarith)
      · right; exact (eq_div_iff (by positivity)).mpr (by linarith)
    · intro h
      have h0 : (2 * r * μ + a - d) * (2 * r * μ + a + d) = 0 := by
        rcases h with rfl | rfl <;> field_simp [hr_pos.ne'] <;> ring
      rw [← hfact] at h0
      exact (mul_eq_zero.mp h0).resolve_left h4r2
  have hroots_np : ∀ μ : ℝ,
      (∃ w ∈ tangentS c, w ≠ 0 ∧ fderiv ℝ (ssVecField a c) (-p) w = μ • w) ↔
        μ = (a + d) / (2 * r) ∨ μ = (a - d) / (2 * r) := fun μ ↦ by
    rw [heig_char (-p) (by rw [hnp_eq]) μ]
    have hfact : 4 * r ^ 2 * (μ ^ 2 - a * (-p).1 * μ - 2 * c) =
        (2 * r * μ - a - d) * (2 * r * μ - a + d) := by
      have hnp1 : (-p).1 = 1 / r := by rw [hnp_eq]
      rw [hnp1]
      have h1 : 4 * r ^ 2 * (μ ^ 2 - a * (1 / r) * μ - 2 * c) =
          4 * r ^ 2 * μ ^ 2 - 4 * a * r * μ - 8 * c * r ^ 2 := by
        field_simp [hr_pos.ne']; ring
      rw [h1, show (2 * r * μ - a - d) * (2 * r * μ - a + d) =
        4 * r ^ 2 * μ ^ 2 - 4 * a * r * μ + a ^ 2 - d ^ 2 by ring, hd_sq, hr_sq]
      ring
    have h4r2 : 4 * r ^ 2 ≠ 0 := by positivity
    constructor
    · intro h
      have h0 : (2 * r * μ - a - d) * (2 * r * μ - a + d) = 0 := by rw [← hfact, h, mul_zero]
      rcases mul_eq_zero.mp h0 with hm | hm
      · left; exact (eq_div_iff (by positivity)).mpr (by linarith)
      · right; exact (eq_div_iff (by positivity)).mpr (by linarith)
    · intro h
      have h0 : (2 * r * μ - a - d) * (2 * r * μ - a + d) = 0 := by
        rcases h with rfl | rfl <;> field_simp [hr_pos.ne'] <;> ring
      rw [← hfact] at h0
      exact (mul_eq_zero.mp h0).resolve_left h4r2
  exact ⟨hpS, hnpS, hp_zero, hnp_zero, huniq, hker_p, hker_np, hinv_T, hroots_p, hroots_np⟩

/-! ### 5. Stable and Unstable Sets `\eqref{w2}` and `Lemma c41ld7d8` -/

/-- Stable set
$W^s(p_0) = \{q \in S \mid [0, +\infty) \subseteq I,\ \lim_{s \to +\infty} \psi(s, q) = p_0\}$
(`\eqref{w2}`, line 960). -/
def stableSet (a c : ℝ) (p₀ : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q ∈ setS | ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
    ψ 0 = q ∧ IsMaximalSsSol a c ψ I ∧ Ici 0 ⊆ I ∧ Tendsto ψ atTop (𝓝 p₀)}

/-- Unstable set
$W^u(p_0) = \{q \in S \mid (-\infty, 0] \subseteq I,\ \lim_{s \to -\infty} \psi(s, q) = p_0\}$
(`\eqref{w2}`, line 961). -/
def unstableSet (a c : ℝ) (p₀ : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q ∈ setS | ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
    ψ 0 = q ∧ IsMaximalSsSol a c ψ I ∧ Iic 0 ⊆ I ∧ Tendsto ψ atBot (𝓝 p₀)}

/-- Combined stable set $W^s(\pm p) = W^s(p) \cup W^s(-p)$ (`\eqref{w2}`). -/
noncomputable def stableSetPm (a c : ℝ) : Set (ℝ × ℝ × ℝ) :=
  stableSet a c (posRatioSaddlePt c) ∪ stableSet a c (-posRatioSaddlePt c)

/-- Combined unstable set $W^u(\pm p) = W^u(p) \cup W^u(-p)$ (`\eqref{w2}`). -/
noncomputable def unstableSetPm (a c : ℝ) : Set (ℝ × ℝ × ℝ) :=
  unstableSet a c (posRatioSaddlePt c) ∪ unstableSet a c (-posRatioSaddlePt c)

lemma mem_stableSet_iff {a c : ℝ} {p₀ q : ℝ × ℝ × ℝ} :
    q ∈ stableSet a c p₀ ↔ q ∈ setS ∧ ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      ψ 0 = q ∧ IsMaximalSsSol a c ψ I ∧ Ici 0 ⊆ I ∧ Tendsto ψ atTop (𝓝 p₀) := by rfl

lemma mem_unstableSet_iff {a c : ℝ} {p₀ q : ℝ × ℝ × ℝ} :
    q ∈ unstableSet a c p₀ ↔ q ∈ setS ∧ ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      ψ 0 = q ∧ IsMaximalSsSol a c ψ I ∧ Iic 0 ⊆ I ∧ Tendsto ψ atBot (𝓝 p₀) := by rfl

lemma mem_stableSetPm_iff {a c : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ stableSetPm a c ↔ q ∈ stableSet a c (posRatioSaddlePt c) ∨
      q ∈ stableSet a c (-posRatioSaddlePt c) := by rfl

lemma mem_unstableSetPm_iff {a c : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ unstableSetPm a c ↔ q ∈ unstableSet a c (posRatioSaddlePt c) ∨
      q ∈ unstableSet a c (-posRatioSaddlePt c) := by rfl

lemma mem_stableSet_iff_of_isMaximalSsSol {a c : ℝ} {p₀ : ℝ × ℝ × ℝ}
    {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hmax : IsMaximalSsSol a c ψ I) (hS : ψ 0 ∈ setS) :
    ψ 0 ∈ stableSet a c p₀ ↔ Ici 0 ⊆ I ∧ Tendsto ψ atTop (𝓝 p₀) := by
  constructor
  · rintro ⟨_, J, δ, hδ0, hδmax, hJci, hδlim⟩
    obtain ⟨hJI, heq⟩ := hmax.maximal hδmax.isSsSolOn hδ0
    refine ⟨hJci.trans hJI, hδlim.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact heq (hJci hs)
  · rintro ⟨hIci, hlim⟩
    exact ⟨hS, I, ψ, rfl, hmax, hIci, hlim⟩

lemma mem_unstableSet_iff_of_isMaximalSsSol {a c : ℝ} {p₀ : ℝ × ℝ × ℝ}
    {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hmax : IsMaximalSsSol a c ψ I) (hS : ψ 0 ∈ setS) :
    ψ 0 ∈ unstableSet a c p₀ ↔ Iic 0 ⊆ I ∧ Tendsto ψ atBot (𝓝 p₀) := by
  constructor
  · rintro ⟨_, J, δ, hδ0, hδmax, hJic, hδlim⟩
    obtain ⟨hJI, heq⟩ := hmax.maximal hδmax.isSsSolOn hδ0
    refine ⟨hJic.trans hJI, hδlim.congr' ?_⟩
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    exact heq (hJic hs)
  · rintro ⟨hIic, hlim⟩
    exact ⟨hS, I, ψ, rfl, hmax, hIic, hlim⟩

private lemma revSsSol_mem_unstableSet_iff {a c : ℝ} {p₀ : ℝ × ℝ × ℝ}
    {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hmax : IsMaximalSsSol a c ψ I) (hS : ψ 0 ∈ setS)
    (hp₀ : p₀.2.1 = 0) :
    revSsSol ψ 0 ∈ unstableSet a c p₀ ↔ ψ 0 ∈ stableSet a c (-p₀) := by
  have hS' : revSsSol ψ 0 ∈ setS := by
    rw [mem_setS_iff, ssInvariant_rev, neg_zero]
    exact mem_setS_iff.mp hS
  rw [mem_unstableSet_iff_of_isMaximalSsSol (isMaximalSsSol_rev hmax) hS',
    mem_stableSet_iff_of_isMaximalSsSol hmax hS]
  have hsub_iff : Iic (0 : ℝ) ⊆ Neg.neg ⁻¹' I ↔ Ici (0 : ℝ) ⊆ I :=
    ⟨fun h s hs ↦ by simpa using h (neg_nonpos.mpr hs),
     fun h s hs ↦ h (neg_nonneg.mpr hs)⟩
  have hlim_iff : Tendsto (revSsSol ψ) atBot (𝓝 p₀) ↔ Tendsto ψ atTop (𝓝 (-p₀)) := by
    let flip : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦ (-x.1, x.2.1, -x.2.2)
    have hflip_cont : Continuous flip :=
      continuous_fst.neg.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd).neg)
    have hflip_p : flip p₀ = -p₀ := by ext <;> simp [flip, hp₀]
    have hflip_np : flip (-p₀) = p₀ := by ext <;> simp [flip, hp₀]
    constructor
    · intro h
      have h' : Tendsto (fun s ↦ flip (revSsSol ψ (-s))) atTop (𝓝 (flip p₀)) :=
        (hflip_cont.continuousAt.tendsto.comp h).comp tendsto_neg_atTop_atBot
      rw [hflip_p] at h'
      refine h'.congr fun s ↦ ?_
      ext <;> simp [flip]
    · intro h
      have h' : Tendsto (fun s ↦ flip (ψ (-s))) atBot (𝓝 (flip (-p₀))) :=
        (hflip_cont.continuousAt.tendsto.comp h).comp tendsto_neg_atBot_atTop
      rw [hflip_np] at h'
      refine h'.congr fun s ↦ ?_
      ext <;> simp [flip]
  exact and_congr hsub_iff hlim_iff

private lemma revSsSol_mem_unstableSetPm_iff {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hS : ψ 0 ∈ setS) :
    revSsSol ψ 0 ∈ unstableSetPm a c ↔ ψ 0 ∈ stableSetPm a c := by
  rw [mem_unstableSetPm_iff, mem_stableSetPm_iff,
    revSsSol_mem_unstableSet_iff hmax hS rfl,
    revSsSol_mem_unstableSet_iff hmax hS (by simp), neg_neg, or_comm]

private lemma mem_unstableSetPm_of_alpha_left_bdd {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hmax : IsMaximalSsSol a c ψ I)
    (hnontriv : ¬ IsTrivialSsSol ψ I) (hS : ψ 0 ∈ setS)
    (hα_bdd : ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio (0 : ℝ), |(ψ s).1| ≤ Mα) :
    ψ 0 ∈ unstableSetPm a c := by
  have hsol := hmax.isSsSolOn
  have h0 : ψ 0 ∈ setH ∪ setC ∪ setS := Or.inr hS
  obtain ⟨hIic, _, hτ, hτ'⟩ := lem_g2_left ha hmax hnontriv h0 hsol.zero_mem hα_bdd
  obtain ⟨_, ⟨Mη, hMη⟩, _, _⟩ := lem_c41_i_left ha hmax hnontriv h0 hsol.zero_mem hα_bdd
  obtain ⟨Mα, hMα⟩ := hα_bdd
  obtain ⟨s₁, hs₁, _, _, _, hm₁, _⟩ := (lem_ln6 ha hmax hnontriv h0).1 hc.le
  let b := min (s₁ - 1) (-1)
  have hb_lt0 : b < 0 := (min_le_right _ _).trans_lt (by norm_num)
  have hb_lts₁ : b < s₁ := (min_le_left _ _).trans_lt (sub_one_lt s₁)
  have hIic_b : ∀ s ∈ Iic b, s ∈ I ∩ Iio s₁ ∧ s ∈ I ∩ Iio (0 : ℝ) := fun s hs ↦
    ⟨⟨hIic (hs.trans hb_lt0.le), hs.trans_lt hb_lts₁⟩,
      ⟨hIic (hs.trans hb_lt0.le), hs.trans_lt hb_lt0⟩⟩
  have hm_sub : ∀ {g : ℝ → ℝ}, (MonotoneOn g (I ∩ Iio s₁) ∨ AntitoneOn g (I ∩ Iio s₁)) →
      MonotoneOn g (Iic b) ∨ AntitoneOn g (Iic b) := fun hg ↦
    hg.elim (fun m ↦ Or.inl (m.mono fun s hs ↦ (hIic_b s hs).1))
      fun a' ↦ Or.inr (a'.mono fun s hs ↦ (hIic_b s hs).1)
  obtain ⟨Lα, hLα⟩ := exists_tendsto_atBot_of_mono_bdd (hm_sub hm₁.1) fun s hs ↦
    hMα s (hIic_b s hs).2
  obtain ⟨Lη, hLη⟩ := exists_tendsto_atBot_of_mono_bdd (hm_sub hm₁.2.2) fun s hs ↦
    hMη s (hIic_b s hs).2
  have hα_sq : c * Lα ^ 2 = 1 / 2 := by
    have hrem : Tendsto (fun s ↦ -a * (ψ s).2.1 * (ψ s).1 ^ 2 +
        (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s - (ψ s).2.1 ^ 2 / 2) atBot (𝓝 0) := by
      simpa using (((hτ.const_mul (-a)).mul (hLα.pow 2)).add (hLα.mul hτ')).sub
        ((hτ.pow 2).div_const 2)
    have hnovo : Tendsto (fun s ↦ c * (ψ s).1 ^ 2) atBot (𝓝 (1 / 2)) := by
      have hev : (fun s ↦ c * (ψ s).1 ^ 2) =ᶠ[atBot] fun s ↦ 1 / 2 +
          (-a * (ψ s).2.1 * (ψ s).1 ^ 2 + (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s -
            (ψ s).2.1 ^ 2 / 2) := by
        filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
        linarith [(lem_novo_setS hsol hS (hIic hs)).1]
      have hsum : Tendsto (fun s ↦ 1 / 2 +
          (-a * (ψ s).2.1 * (ψ s).1 ^ 2 + (ψ s).1 * deriv (fun t ↦ (ψ t).2.1) s -
            (ψ s).2.1 ^ 2 / 2)) atBot (𝓝 (1 / 2)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hrem
      exact hsum.congr' hev.symm
    exact tendsto_nhds_unique (hLα.pow 2 |>.const_mul c) hnovo
  have hinv_lim : 2 * Lα * Lη = 1 := by
    have hinv_ev :
        (fun s ↦ 2 * (ψ s).1 * (ψ s).2.2 + (ψ s).2.1 ^ 2) =ᶠ[atBot] fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
      have h := mem_setS_iff.mp (mem_setS_of_isSsSolOn hsol hS (hIic hs))
      rwa [ssInvariant_def] at h
    have hlim1 : Tendsto (fun s ↦ 2 * (ψ s).1 * (ψ s).2.2 + (ψ s).2.1 ^ 2) atBot
        (𝓝 (2 * Lα * Lη + 0 ^ 2)) :=
      ((hLα.const_mul 2).mul hLη).add (hτ.pow 2)
    have heq := tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr' hinv_ev.symm)
    linarith
  let r := Real.sqrt (2 * c)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = 2 * c := Real.sq_sqrt (by linarith)
  have hLα_cases : Lα = -1 / r ∨ Lα = 1 / r := by
    have hprod : (Lα - 1 / r) * (Lα + 1 / r) = 0 := by
      have h1 : (1 / r) ^ 2 = 1 / (2 * c) := by rw [one_div_pow, hr_sq]
      nlinarith [show 2 * c * (1 / r) ^ 2 = 1 by rw [h1]; field_simp [hc.ne']]
    rcases mul_eq_zero.mp hprod with h | h
    · right; exact sub_eq_zero.mp h
    · left; rw [eq_neg_of_add_eq_zero_left h]; ring
  have hψ_lim : Tendsto ψ atBot (𝓝 (Lα, 0, Lη)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact hLα.prodMk (hτ.prodMk hLη)
  rw [mem_unstableSetPm_iff,
    mem_unstableSet_iff_of_isMaximalSsSol hmax hS,
    mem_unstableSet_iff_of_isMaximalSsSol hmax hS]
  rcases hLα_cases with hL | hL
  · left
    have hLη_eq : Lη = -c / r := by
      rw [hL] at hinv_lim
      have h1 : r * (2 * (-1 / r) * Lη) = r * 1 := congrArg (r * ·) hinv_lim
      have h2 : -2 * Lη = r := by
        calc -2 * Lη = r * (2 * (-1 / r) * Lη) := by field_simp [hr_pos.ne']
          _ = r := by rw [h1, mul_one]
      calc Lη = -r / 2 := by linarith
        _ = -r * r / (2 * r) := by field_simp [hr_pos.ne']
        _ = -c / r := by
            have h3 : r * r = 2 * c := by rw [← sq, hr_sq]
            rw [show -r * r = -(r * r) by ring, h3]
            field_simp [hr_pos.ne']
    refine ⟨hIic, ?_⟩
    have hpt : (Lα, 0, Lη) = posRatioSaddlePt c := by
      rw [posRatioSaddlePt_def, hL, hLη_eq]
    exact hpt ▸ hψ_lim
  · right
    have hLη_eq : Lη = c / r := by
      rw [hL] at hinv_lim
      have h1 : r * (2 * (1 / r) * Lη) = r * 1 := congrArg (r * ·) hinv_lim
      have h2 : 2 * Lη = r := by
        calc 2 * Lη = r * (2 * (1 / r) * Lη) := by field_simp [hr_pos.ne']
          _ = r := by rw [h1, mul_one]
      calc Lη = r / 2 := by linarith
        _ = r * r / (2 * r) := by field_simp [hr_pos.ne']
        _ = c / r := by
            have h3 : r * r = 2 * c := by rw [← sq, hr_sq]
            rw [h3]; field_simp [hr_pos.ne']
    refine ⟨hIic, ?_⟩
    have hpt : (Lα, 0, Lη) = -posRatioSaddlePt c := by
      rw [posRatioSaddlePt_def, hL, hLη_eq]
      ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> ring
    exact hpt ▸ hψ_lim

private lemma lem_c41ld7d8_left {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {ψ : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (hS : ψ 0 ∈ setS) :
    (ψ 0 ∈ setS \ unstableSetPm a c → Tendsto (fun s ↦ |(ψ s).1|) (leftEnd I) atTop) ∧
    ((Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (leftEnd I) atTop) ∨
      (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧
        (Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 0) ∨
         Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 c)))) := by
  have hsol := hmax.isSsSolOn
  have h0 : ψ 0 ∈ setH ∪ setC ∪ setS := Or.inr hS
  have hcont_α : ContinuousOn (fun s ↦ (ψ s).1) I :=
    continuous_fst.comp_continuousOn hsol.continuousOn
  have hα_off : ψ 0 ∈ setS \ unstableSetPm a c →
      Tendsto (fun s ↦ |(ψ s).1|) (leftEnd I) atTop := fun hnot ↦ by
    have hunbdd_α : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio (0 : ℝ), |(ψ s).1| ≤ Mα := fun hbdd ↦
      hnot.2 (mem_unstableSetPm_of_alpha_left_bdd ha hc hmax hnontriv hS hbdd)
    obtain ⟨s₁, hs₁, _, _, _, hm₁, _⟩ := (lem_ln6 ha hmax hnontriv h0).1 hc.le
    exact tendsto_abs_leftEnd_of_mono_unbdd hsol.isOpen hsol.ordConnected hs₁ hcont_α hm₁.1
      (tail_unbdd_of_left_unbdd hsol hs₁ hsol.zero_mem hcont_α hunbdd_α)
  have hcab_left : (Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (leftEnd I) atTop) ∨
      (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧
        (Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 0) ∨
         Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 c))) := by
    by_cases hu : ψ 0 ∈ unstableSetPm a c
    · right
      have hbranch : Iic 0 ⊆ I ∧ Tendsto (fun s ↦ (ψ s).2.1) atBot (𝓝 0) := by
        rw [mem_unstableSetPm_iff, mem_unstableSet_iff_of_isMaximalSsSol hmax hS,
          mem_unstableSet_iff_of_isMaximalSsSol hmax hS] at hu
        rcases hu with ⟨hIic, hlim⟩ | ⟨hIic, hlim⟩
        · exact ⟨hIic, by
            simpa only [Function.comp_def, posRatioSaddlePt_snd_fst] using
              (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim⟩
        · exact ⟨hIic, by
            simpa only [Function.comp_def, Prod.snd_neg, Prod.fst_neg,
              posRatioSaddlePt_snd_fst, neg_zero] using
              (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim⟩
      have hcab : Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 c) := by
        simpa using tendsto_const_nhds.add (hbranch.2.const_mul a)
      exact ⟨hbranch.1, not_bddBelow_of_iic_subset hbranch.1, Or.inr hcab⟩
    · have hα_top := hα_off ⟨hS, hu⟩
      have hunbdd_α : ¬ ∃ Mα : ℝ, ∀ s ∈ I ∩ Iio (0 : ℝ), |(ψ s).1| ≤ Mα :=
        fun ⟨Mα, hMα⟩ ↦ by
          obtain ⟨u, huI, hfu⟩ :=
            (tendsto_leftEnd_atTop_iff ⟨0, hsol.zero_mem⟩).mp hα_top (Mα + 1)
          have hmin : min u 0 ∈ I := by
            rcases le_total u 0 with h | h <;> simp [h, huI, hsol.zero_mem]
          obtain ⟨s, hsI, hs_lt⟩ := exists_mem_I_inter_Iio hsol.isOpen hmin
          have h1 := hfu s ⟨hsI, hs_lt.trans_le (min_le_left u 0)⟩
          have h2 := hMα s ⟨hsI, hs_lt.trans_le (min_le_right u 0)⟩
          linarith
      rcases lem_g3_left ha hmax hnontriv h0 hsol.zero_mem hunbdd_α with
        ⟨_, hcab_top⟩ | ⟨hIic, hnb, _, hcab0⟩
      · exact Or.inl hcab_top
      · exact Or.inr ⟨hIic, hnb, Or.inl hcab0⟩
  exact ⟨hα_off, hcab_left⟩

/-- **Lemma `c41ld7d8`** (`\label{c41ld7d8}`, lines 969–982): if $a > 0$, $c > 0$, and $\psi$ is a
non-trivial maximal solution of `\eqref{s2}` with $\psi(0) \in S$, then $|\alpha| \to +\infty$ at
$\omega_-$ (resp. $\omega_+$) whenever $\psi(0) \notin W^u(\pm p)$ (resp. $W^s(\pm p)$), and at
each endpoint either $|c + a\tau| \to +\infty$ or the interval extends globally and
$c + a\tau \to \beta \in \{0, c\}$. -/
theorem lem_c41ld7d8 {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I) (hS : ψ 0 ∈ setS) :
    (ψ 0 ∈ setS \ unstableSetPm a c → Tendsto (fun s ↦ |(ψ s).1|) (leftEnd I) atTop) ∧
    (ψ 0 ∈ setS \ stableSetPm a c → Tendsto (fun s ↦ |(ψ s).1|) (rightEnd I) atTop) ∧
    ((Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (leftEnd I) atTop) ∨
      (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧
        (Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 0) ∨
         Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 c)))) ∧
    ((Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (rightEnd I) atTop) ∨
      (Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
        (Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 0) ∨
         Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 c)))) := by
  have hsol := hmax.isSsSolOn
  obtain ⟨hα_l, hcab_l⟩ := lem_c41ld7d8_left ha hc hmax hnontriv hS
  have hS' : revSsSol ψ 0 ∈ setS := by
    rw [mem_setS_iff, ssInvariant_rev, neg_zero]
    exact mem_setS_iff.mp hS
  obtain ⟨hα_r', hcab_r'⟩ := lem_c41ld7d8_left ha hc (isMaximalSsSol_rev hmax)
    (isTrivialSsSol_rev_iff.not.mpr hnontriv) hS'
  have hα_r : ψ 0 ∈ setS \ stableSetPm a c → Tendsto (fun s ↦ |(ψ s).1|) (rightEnd I) atTop :=
    fun hnot ↦ by
      have hnot' : revSsSol ψ 0 ∈ setS \ unstableSetPm a c :=
        ⟨hS', fun hu ↦ hnot.2 ((revSsSol_mem_unstableSetPm_iff hmax hS).mp hu)⟩
      have hten := hα_r' hnot'
      rw [← tendsto_leftEnd_rev_iff ⟨0, hsol.zero_mem⟩]
      simpa only [revSsSol_fst, abs_neg] using hten
  have hcab_r : (Tendsto (fun s ↦ |c + a * (ψ s).2.1|) (rightEnd I) atTop) ∨
      (Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
        (Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 0) ∨
         Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 c))) := by
    rcases hcab_r' with htop | ⟨hIic', _, hlim⟩
    · left
      rw [← tendsto_leftEnd_rev_iff ⟨0, hsol.zero_mem⟩]
      simpa only [revSsSol_snd_fst] using htop
    · right
      have hIci : Ici 0 ⊆ I := fun s hs ↦ by simpa using hIic' (neg_nonpos.mpr hs)
      refine ⟨hIci, not_bddAbove_of_ici_subset hIci, ?_⟩
      rcases hlim with h0 | hc_lim
      · left
        simpa only [revSsSol_snd_fst, Function.comp_def, neg_neg] using
          h0.comp tendsto_neg_atTop_atBot
      · right
        simpa only [revSsSol_snd_fst, Function.comp_def, neg_neg] using
          hc_lim.comp tendsto_neg_atTop_atBot
  exact ⟨hα_l, hα_r, hcab_l, hcab_r⟩

/-! ### 6. Curvature Endpoint Asymptotics for $c > 0$ (`Corollary coroc10_11_12`) -/

/-- **Corollary `coroc10_11_12`** (`\label{coroc10_11_12}`, lines 987–999): for a self-similar
curvature-flow spacelike curve $X : I \to Q_+^2$ with $k(s) = c + a\tau(s)$, $a > 0$, $c > 0$,
corresponding to a non-trivial maximal solution $\psi$ of `\eqref{s2}` with
$\psi(0) \in H \cup C \cup S$ (generalizing the arc-length-parametrized statement; `curvature`
is parameterization-invariant):
(i) if $\psi(0) \in H$, then $\omega_+ = +\infty$, $\lim_{s \to \omega_-} k(s) = +\infty$, and
$\lim_{s \to +\infty} k(s) = 0$;
(ii) if $\psi(0) \in C \cup S$, then at each end either $k(s)$ is unbounded or converges to $0$
or $c$. -/
theorem cor_c10_11_12 {a c : ℝ} {X : ℝ → Fin 3 → ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) (ha : 0 < a) (hc : 0 < c)
    (hmax : IsMaximalSsSol a c ψ I) (hnontriv : ¬ IsTrivialSsSol ψ I)
    (h0 : ψ 0 ∈ setH ∪ setC ∪ setS)
    (hk : ∀ s ∈ I, curvature X s = c + a * (ψ s).2.1) :
    (ψ 0 ∈ setH → Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
      Tendsto (curvature X) (leftEnd I) atTop ∧ Tendsto (curvature X) atTop (𝓝 0)) ∧
    (ψ 0 ∈ setC ∪ setS →
      (Tendsto (fun s ↦ |curvature X s|) (leftEnd I) atTop ∨
        (Iic 0 ⊆ I ∧ ¬ BddBelow I ∧
          (Tendsto (curvature X) atBot (𝓝 0) ∨ Tendsto (curvature X) atBot (𝓝 c)))) ∧
      (Tendsto (fun s ↦ |curvature X s|) (rightEnd I) atTop ∨
        (Ici 0 ⊆ I ∧ ¬ BddAbove I ∧
          (Tendsto (curvature X) atTop (𝓝 0) ∨ Tendsto (curvature X) atTop (𝓝 c))))) := by
  have hsol := hmax.isSsSolOn
  have h_eq_left : curvature X =ᶠ[leftEnd I] fun s ↦ c + a * (ψ s).2.1 :=
    (leftEnd_hasBasis hX.nonempty).eventually_iff.mpr
      ⟨0, hsol.zero_mem, fun s hs ↦ hk s hs.1⟩
  have h_eq_right : curvature X =ᶠ[rightEnd I] fun s ↦ c + a * (ψ s).2.1 :=
    (rightEnd_hasBasis hX.nonempty).eventually_iff.mpr
      ⟨0, hsol.zero_mem, fun s hs ↦ hk s hs.1⟩
  have h_abs_left : (fun s ↦ |curvature X s|) =ᶠ[leftEnd I] fun s ↦ |c + a * (ψ s).2.1| :=
    h_eq_left.mono fun _ h ↦ congrArg abs h
  have h_abs_right : (fun s ↦ |curvature X s|) =ᶠ[rightEnd I] fun s ↦ |c + a * (ψ s).2.1| :=
    h_eq_right.mono fun _ h ↦ congrArg abs h
  have hcongr_top : ∀ {L : ℝ}, Ici 0 ⊆ I →
      Tendsto (fun s ↦ c + a * (ψ s).2.1) atTop (𝓝 L) → Tendsto (curvature X) atTop (𝓝 L) :=
    fun hIci h ↦ h.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ (hk s (hIci hs)).symm)
  have hcongr_bot : ∀ {L : ℝ}, Iic 0 ⊆ I →
      Tendsto (fun s ↦ c + a * (ψ s).2.1) atBot (𝓝 L) → Tendsto (curvature X) atBot (𝓝 L) :=
    fun hIic h ↦ h.congr' (eventually_le_atBot (0 : ℝ) |>.mono fun s hs ↦ (hk s (hIic hs)).symm)
  rcases h0 with (hH0 | hC0) | hS0
  · refine ⟨fun _ ↦ ?_, fun hCS ↦ False.elim (hCS.elim
      (fun hC ↦ Set.disjoint_left.mp disjoint_setH_setC hH0 hC)
      fun hS ↦ Set.disjoint_left.mp disjoint_setH_setS hH0 hS)⟩
    obtain ⟨hIci, hna, hcab_top, _, hτ_left, _⟩ := lem_c41l8 ha hc hmax hnontriv hH0
    have hk_left : Tendsto (fun s ↦ c + a * (ψ s).2.1) (leftEnd I) atTop :=
      tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop ha hτ_left)
    exact ⟨hIci, hna, hk_left.congr' h_eq_left.symm, hcongr_top hIci hcab_top⟩
  · refine ⟨fun hH ↦ False.elim (Set.disjoint_left.mp disjoint_setH_setC hH hC0), fun _ ↦ ?_⟩
    obtain ⟨hleft, hIci, hna, hright, _⟩ := lem_c41l9 ha hc hmax hnontriv hC0
    refine ⟨?_, ?_⟩
    · rcases hleft with ⟨_, hcab_left⟩ | ⟨hIic, hnb, _, hcab_bot⟩
      · exact Or.inl ((tendsto_abs_atTop_atTop.comp hcab_left).congr' h_abs_left.symm)
      · exact Or.inr ⟨hIic, hnb, Or.inr (hcongr_bot hIic hcab_bot)⟩
    · rcases hright with h0_top | ⟨_, hc_top⟩
      · exact Or.inr ⟨hIci, hna, Or.inl (hcongr_top hIci h0_top)⟩
      · exact Or.inr ⟨hIci, hna, Or.inr (hcongr_top hIci hc_top)⟩
  · refine ⟨fun hH ↦ False.elim (Set.disjoint_left.mp disjoint_setH_setS hH hS0), fun _ ↦ ?_⟩
    obtain ⟨_, _, hleft, hright⟩ := lem_c41ld7d8 ha hc hmax hnontriv hS0
    refine ⟨?_, ?_⟩
    · rcases hleft with htop | ⟨hIic, hnb, h0_bot | hc_bot⟩
      · exact Or.inl (htop.congr' h_abs_left.symm)
      · exact Or.inr ⟨hIic, hnb, Or.inl (hcongr_bot hIic h0_bot)⟩
      · exact Or.inr ⟨hIic, hnb, Or.inr (hcongr_bot hIic hc_bot)⟩
    · rcases hright with htop | ⟨hIci, hna, h0_top | hc_top⟩
      · exact Or.inl (htop.congr' h_abs_right.symm)
      · exact Or.inr ⟨hIci, hna, Or.inl (hcongr_top hIci h0_top)⟩
      · exact Or.inr ⟨hIci, hna, Or.inr (hcongr_top hIci hc_top)⟩

end Papers.arxiv_2109_03677
