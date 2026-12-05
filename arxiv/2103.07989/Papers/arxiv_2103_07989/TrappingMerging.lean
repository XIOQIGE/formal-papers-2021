module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07989.TrappingDomain

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# First-Hit Arc Merging and Peak Equality on `Q_ε` (`\label{imp}`, `\label{bc1}`, `\label{bc2}`)

Formalization of the first-hit merging implication `\label{imp}` (`\label{bll}`–`\label{bc2}`,
lines 1084–1209 of Appendix 6.4 in `arXiv:2103.07989v1` by Dmitrii Rachinskii and Samiha Rouf),
under standard Lean axioms:

- `first_hit_S_ge_perturbedPeak_S`: if `I(t) < I^ε_M` on `[0, t_hat)` and `I(t_hat) = I^ε_M`, then
  `S^ε_M ≤ S(t_hat)` (`\label{bll}`–`\label{bnn}`).
- `first_hit_eq_perturbedPeak`: if `(I 0, S 0) ∈ trappingDomain Rnat Rint ρ hq ε`, then any first
  hit at `I = I^ε_M` occurs at `M_ε = (I^ε_M, S^ε_M)` (`\label{imp}`).
- `first_hit_arc_merges`: if `(I 0, S 0) ∈ trappingDomain Rnat Rint ρ hq ε` lies strictly below
  `Γ_ε`, the trajectory merges with `Γ_ε` at some `t' ∈ (0, t_hat]` with
  `R₀(t') = R̂⁰(I(t'))` (`\label{intersect}`, `\label{bc1}`) and coincides with `Γ_ε` on
  `[t', t_hat]` (`\label{bc2}`).
- `first_hit_peakI_eq_perturbedPeak`: `t_hat` is both an isolated strict local maximum and the
  global maximum `sSup (I '' Ioi 0) = I^ε_M`.
-/

public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2103_07989

private lemma upperEnvelopeR0_pos' {Rnat Rint : ℝ} (hRint : 0 < Rint) (hR : Rint ≤ Rnat)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (I : ℝ) :
    0 < upperEnvelopeR0 Rnat Rint q I := by
  have hb := envelopeR0_bounds hR hq I
  linarith [hb.1, hb.2.1]

private lemma hasDerivAt_slope_right_lt_zero' {f : ℝ → ℝ} {t₀ f' : ℝ}
    (hf : HasDerivWithinAt f f' (Ici t₀) t₀) (hf0 : f t₀ = 0) (hf' : f' < 0) :
    ∃ δ > 0, ∀ t ∈ Ioo t₀ (t₀ + δ), f t < 0 := by
  have hlim : Tendsto (slope f t₀) (𝓝[>] t₀) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono t₀ fun _ (ht : t₀ < _) ↦ ⟨ht.le, ne_of_gt ht⟩)
  obtain ⟨δ, hδ, hm⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hlim.eventually (Iio_mem_nhds hf')))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hsl := hm (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]) ht.1
  rwa [slope_def_field, hf0, sub_zero, div_lt_iff₀ (sub_pos.mpr ht.1), zero_mul] at hsl

private lemma hasDerivWithinAt_lip_comp_zero' {f g : ℝ → ℝ} {S : Set ℝ} {t₀ L : ℝ}
    (hg : ∀ u v, |g u - g v| ≤ L * |u - v|) (hf : HasDerivWithinAt f 0 S t₀) :
    HasDerivWithinAt (fun t ↦ g (f t)) 0 S t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using
        (tendsto_const_nhds (x := L)).mul (tendsto_zero_iff_norm_tendsto_zero.mp hf))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
  simp only [slope_def_field, Real.norm_eq_abs, abs_div]
  calc |g (f t) - g (f t₀)| / |t - t₀|
      ≤ (L * |f t - f t₀|) / |t - t₀| :=
        div_le_div_of_nonneg_right (hg (f t) (f t₀)) (abs_nonneg _)
    _ = L * (|f t - f t₀| / |t - t₀|) := by ring

private lemma deriv_nonneg_of_neg_on_Ioo {f : ℝ → ℝ} {a t' d : ℝ} (hat : a < t')
    (hf0 : f t' = 0) (hneg : ∀ s ∈ Ioo a t', f s < 0) (hd : HasDerivAt f d t') : 0 ≤ d := by
  have hlim : Tendsto (slope f t') (𝓝[Ioo a t'] t') (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono t' fun _ hs ↦ ne_of_lt hs.2)
  have : (𝓝[Ioo a t'] t').NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hat]; infer_instance
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  rw [slope_def_field, hf0, sub_zero]
  exact div_nonneg_of_nonpos (hneg s hs).le (sub_nonpos.mpr hs.2.le)

/-- **Susceptible lower bound at first hitting of `I = I^ε_M` (`\label{bll}`–`\label{bnn}`)**:
if `I(t) < I^ε_M` on `[0, t_hat)` and `I(t_hat) = I^ε_M`, then `S^ε_M ≤ S(t_hat)`. -/
theorem first_hit_S_ge_perturbedPeak_S {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint))
    {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} (hr₀ : IsCompatibleInit (I 0) r₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q r₀ I S)
    (h0_mem : (I 0, S 0) ∈ trappingDomain Rnat Rint ρ hq ε)
    {t_hat : ℝ} (ht_pos : 0 < t_hat)
    (hbefore : ∀ t ∈ Ico 0 t_hat, I t < (perturbedPeak Rnat Rint ρ hq ε).1)
    (hhit : I t_hat = (perturbedPeak Rnat Rint ρ hq ε).1) :
    (perturbedPeak Rnat Rint ρ hq ε).2 ≤ S t_hat := by
  have hsolD := hsol; rw [isPreisachSIRSolution_def] at hsolD
  have h0_mem' := (mem_trappingDomain hq).mp h0_mem
  set M_ε := perturbedPeak Rnat Rint ρ hq ε
  obtain ⟨_, _, _, _, h_cross, _, _, _⟩ := perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  have hpos := preisachSIRSolution_pos_and_sum_lt_one (by linarith) hR.le hρ hρ₁ hq hr₀
    (trappingDomain_subset_sirSimplex Rnat Rint ρ hq ε h0_mem) h0_mem'.1 hsol
  by_contra hlt; push Not at hlt
  have hψc : ContinuousOn (fun t ↦ S t - 1 / upperEnvelopeR0 Rnat Rint q (I t)) (Ici 0) :=
    hsolD.2.1.sub (continuousOn_const.div
      ((continuous_upperEnvelopeR0 Rnat Rint hq).comp_continuousOn hsolD.1)
      fun t _ ↦ (upperEnvelopeR0_pos' (by linarith) hR.le hq (I t)).ne')
  have hψt : S t_hat - 1 / upperEnvelopeR0 Rnat Rint q (I t_hat) < 0 := by
    rw [hhit, ← h_cross]; exact sub_neg.mpr hlt
  have hψ_at := (hψc t_hat ht_pos.le).continuousAt (Ici_mem_nhds ht_pos)
  obtain ⟨δ₀, hδ₀, hδ_m⟩ := Metric.eventually_nhds_iff.mp
    (hψ_at.eventually (Iio_mem_nhds hψt))
  let δ : ℝ := min (t_hat / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ht_pos) (half_pos hδ₀)
  have hsub : Icc (t_hat - δ) t_hat ⊆ Ici 0 := fun _ ht ↦
    le_trans (by dsimp [δ]; linarith [min_le_left (t_hat / 2) (δ₀ / 2)]) ht.1
  have hanti : AntitoneOn I (Icc (t_hat - δ) t_hat) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (t_hat - δ) t_hat)
      (hsolD.1.mono hsub)
      (fun t ht ↦ ((hsolD.2.2 t (hsub (interior_subset ht))).1.mono
        (interior_subset.trans hsub)))
      (fun t ht ↦ by
        have ht_icc := interior_subset ht
        have hdist : dist t t_hat < δ₀ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_icc.2)]
          dsimp [δ] at ht_icc; linarith [ht_icc.1, min_le_right (t_hat / 2) (δ₀ / 2)]
        have hSt_lt : S t < 1 / upperEnvelopeR0 Rnat Rint q (I t) := sub_neg.mp (hδ_m hdist)
        have ht0 := hsub ht_icc
        have hRpos := upperEnvelopeR0_pos' (by linarith) hR.le hq (I t)
        have hRle := (preisachOp_le_upperEnvelopeR0 hR.le hq ht0
          (hsolD.1.mono Icc_subset_Ici_self) hr₀).2
        have hRS_lt : upperEnvelopeR0 Rnat Rint q (I t) * S t < 1 := by
          have := mul_lt_mul_of_pos_left hSt_lt hRpos
          rwa [mul_one_div_cancel hRpos.ne'] at this
        have hI_pos : 0 < I t := hpos.1 t ht0
        have hS_pos : 0 < S t := hpos.2.2 h0_mem'.2.2.1 t ht0
        have hRS_le : preisachOp Rnat Rint q r₀ I t * S t ≤
            upperEnvelopeR0 Rnat Rint q (I t) * S t :=
          mul_le_mul_of_nonneg_right hRle hS_pos.le
        nlinarith)
  have hdec := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hbef := hbefore (t_hat - δ)
    ⟨by dsimp [δ]; linarith [min_le_left (t_hat / 2) (δ₀ / 2)], by linarith⟩
  change I (t_hat - δ) < M_ε.1 at hbef
  linarith [hhit]

/-- **First-hit implication (`\label{imp}`)**: for a solution starting in `Q_ε`, any first hit
of `I = I^ε_M` occurs at `M_ε = (I^ε_M, S^ε_M)`. -/
theorem first_hit_eq_perturbedPeak {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint))
    {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} (hr₀ : IsCompatibleInit (I 0) r₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q r₀ I S)
    (h0_mem : (I 0, S 0) ∈ trappingDomain Rnat Rint ρ hq ε)
    {t_hat : ℝ} (ht_pos : 0 < t_hat)
    (hbefore : ∀ t ∈ Ico 0 t_hat, I t < (perturbedPeak Rnat Rint ρ hq ε).1)
    (hhit : I t_hat = (perturbedPeak Rnat Rint ρ hq ε).1) :
    (I t_hat, S t_hat) = perturbedPeak Rnat Rint ρ hq ε := by
  set M_ε := perturbedPeak Rnat Rint ρ hq ε
  obtain ⟨htMp, _, _, _, _, h_xm, _, _⟩ := perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  obtain ⟨_, hγM, _, _, _, _⟩ := perturbedArcGraph_spec hRint hR hρ hρ₁ hq hfoc hε
  have hε_lt_M : ε < M_ε.1 := by
    have h0 := h_xm ⟨le_rfl, htMp.le⟩ ⟨htMp.le, le_rfl⟩ htMp
    dsimp only at h0; rwa [perturbedTrajectory_zero, ← perturbedPeak_def] at h0
  have hS_ge := first_hit_S_ge_perturbedPeak_S hRint hR hρ hρ₁ hq hfoc hε hr₀ hsol h0_mem
    ht_pos hbefore hhit
  have ht_mem := (mem_trappingDomain hq).mp <| trappingDomain_invariant hRint hR hρ hρ₁ hq hfoc hε
    hr₀ hsol h0_mem t_hat ht_pos.le
  have hS_le : S t_hat ≤ M_ε.2 := by
    have := ht_mem.2.2.2.2 (hhit ▸ hε_lt_M.le)
    rwa [hhit, hγM] at this
  exact Prod.ext hhit (le_antisymm hS_le hS_ge)

/-- **Arc-merging theorem (`\label{intersect}`, `\label{bc1}`, `\label{bc2}`)**: if a global
SIR–Preisach solution starts in `Q_ε` strictly outside the arc `Γ_ε` and first hits `I = I^ε_M` at
`t_hat > 0`, then there is a first intersection time `t' ∈ (0, t_hat]` at which `(I(t'), S(t'))`
merges onto `Γ_ε`, `R₀(t') = R̂⁰(I(t'))`, and `(I, S)` coincides with `Γ_ε` on `[t', t_hat]`. -/
theorem first_hit_arc_merges {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint))
    {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} (hr₀ : IsCompatibleInit (I 0) r₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q r₀ I S)
    (h0_mem : (I 0, S 0) ∈ trappingDomain Rnat Rint ρ hq ε)
    (h0_not_on : (I 0, S 0) ∉
      (fun s ↦ perturbedTrajectory Rnat Rint ρ hq ε s) ''
        Icc 0 (perturbedPeakTime Rnat Rint ρ hq ε))
    {t_hat : ℝ} (ht_pos : 0 < t_hat)
    (hbefore : ∀ t ∈ Ico 0 t_hat, I t < (perturbedPeak Rnat Rint ρ hq ε).1)
    (hhit : I t_hat = (perturbedPeak Rnat Rint ρ hq ε).1) :
    let x := perturbedTrajectory Rnat Rint ρ hq ε
    let tM := perturbedPeakTime Rnat Rint ρ hq ε
    let M_ε := perturbedPeak Rnat Rint ρ hq ε
    ∃ t' ∈ Ioc 0 t_hat, ∃ s₀ ∈ Icc 0 tM,
      ε ≤ I t' ∧ (I t', S t') = x s₀ ∧
      preisachOp Rnat Rint q r₀ I t' = upperEnvelopeR0 Rnat Rint q (I t') ∧
      (∀ t ∈ Ico 0 t', I t < M_ε.1 ∧ (I t, S t) ∉ x '' Icc 0 tM) ∧
      t_hat = t' + (tM - s₀) ∧
      ∀ u ∈ Icc 0 (t_hat - t'), I (t' + u) = (x (s₀ + u)).1 ∧ S (t' + u) = (x (s₀ + u)).2 := by
  intro x tM M_ε
  have hsolD := hsol; rw [isPreisachSIRSolution_def] at hsolD
  set γ := perturbedArcGraph Rnat Rint ρ hq ε
  obtain ⟨htMp, _, _, _, h_cross, h_xm, _, _⟩ :=
    perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  obtain ⟨hγ0, hγM, hγc, hγ_eq, _, hγ_spec⟩ :=
    perturbedArcGraph_spec hRint hR hρ hρ₁ hq hfoc hε
  have hε_lt_M : ε < M_ε.1 := by
    have h0 := h_xm ⟨le_rfl, htMp.le⟩ ⟨htMp.le, le_rfl⟩ htMp
    dsimp only at h0; rwa [perturbedTrajectory_zero, ← perturbedPeak_def] at h0
  have h0_mem' := (mem_trappingDomain hq).mp h0_mem
  have hx_sol := perturbedTrajectory_isGlobalForwardODESol hRint hR hρ hρ₁ hq hε
  have hpos := preisachSIRSolution_pos_and_sum_lt_one (by linarith) hR.le hρ hρ₁ hq hr₀
    (trappingDomain_subset_sirSimplex Rnat Rint ρ hq ε h0_mem) h0_mem'.1 hsol
  have hinv := trappingDomain_invariant hRint hR hρ hρ₁ hq hfoc hε hr₀ hsol h0_mem
  have hsurj : SurjOn (fun s ↦ (x s).1) (Icc 0 tM) (Icc ε M_ε.1) := by
    have h0 : (x 0).1 = ε := by simp [x]
    have hM : (x tM).1 = M_ε.1 := (congrArg Prod.fst (perturbedPeak_def Rnat Rint ρ hq ε)).symm
    rw [← h0, ← hM]
    exact intermediate_value_Icc htMp.le
      (continuous_fst.comp_continuousOn (hx_sol.continuousOn.mono Icc_subset_Ici_self))
  have h_arc_range : ∀ s ∈ Icc 0 tM, ε ≤ (x s).1 ∧ (x s).1 ≤ M_ε.1 := fun s hs ↦ by
    have h0 : (x 0).1 = ε := by simp [x]
    have hM : (x tM).1 = M_ε.1 := (congrArg Prod.fst (perturbedPeak_def Rnat Rint ρ hq ε)).symm
    exact ⟨h0 ▸ h_xm.monotoneOn ⟨le_rfl, htMp.le⟩ hs hs.1,
      hM ▸ h_xm.monotoneOn hs ⟨htMp.le, le_rfl⟩ hs.2⟩
  let clampγ : ℝ → ℝ := fun u ↦ γ (max ε (min M_ε.1 u))
  have hclamp_cont : Continuous clampγ :=
    hγc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun u ↦ ⟨le_max_left _ _, max_le hε_lt_M.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ Icc ε M_ε.1, clampγ u = γ u := fun u hu ↦ by
    dsimp [clampγ]; rw [min_eq_right hu.2, max_eq_right hu.1]
  let ψ_bd : ℝ → ℝ := fun u ↦ if u ≤ ε then 1 - u else clampγ u
  have hψ_cont : Continuous ψ_bd := Continuous.if_le (by fun_prop) hclamp_cont continuous_id
    continuous_const fun u hu ↦ by
      rw [hu, hclamp_eq ε ⟨le_rfl, hε_lt_M.le⟩]
      exact hγ0.symm
  have h_not_on_of_lt : ∀ t ≥ 0, S t < ψ_bd (I t) → (I t, S t) ∉ x '' Icc 0 tM := by
    rintro t ht hlt ⟨s, hs, hpt⟩
    have hr := h_arc_range s hs
    have hI_eq : (x s).1 = I t := congrArg Prod.fst hpt
    have hS_eq : (x s).2 = S t := congrArg Prod.snd hpt
    have hεI : ε ≤ I t := hI_eq ▸ hr.1
    have hIM : I t ≤ M_ε.1 := hI_eq ▸ hr.2
    have hγ_t : S t = γ (I t) := by
      have hg := hγ_eq s hs; change (x s).2 = γ (x s).1 at hg; rwa [hI_eq, hS_eq] at hg
    dsimp [ψ_bd] at hlt
    rcases hεI.eq_or_lt with heq | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq.ge h)] at hlt
      change S t = perturbedArcGraph Rnat Rint ρ hq ε (I t) at hγ_t
      rw [← heq, hγ0] at hγ_t; linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.not_ge),
        hclamp_eq (I t) ⟨hgt.le, hIM⟩] at hlt
      linarith
  have hδ₁ : ∃ δ₁ ∈ Ico 0 t_hat, S δ₁ < ψ_bd (I δ₁) ∧
      ∀ t ∈ Icc 0 δ₁, (I t, S t) ∉ x '' Icc 0 tM := by
    rcases lt_or_ge (I 0) ε with h0_lt | h0_ge
    · obtain ⟨δ₀, hδ₀, hI_lt⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp ((hsolD.1 0 le_rfl).eventually (Iio_mem_nhds h0_lt)))
      let δ₁ : ℝ := min (t_hat / 2) (δ₀ / 2)
      have hδ₁_pos : 0 < δ₁ := lt_min (half_pos ht_pos) (half_pos hδ₀)
      have hδ₁_lt : δ₁ < t_hat := (min_le_left _ _).trans_lt (half_lt_self ht_pos)
      have hsub_lt : ∀ t ∈ Icc 0 δ₁, I t < ε := fun t ht ↦
        hI_lt (y := t) (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          dsimp [δ₁] at ht; linarith [ht.2, min_le_right (t_hat / 2) (δ₀ / 2)]) ht.1
      have hIδ₁ : I δ₁ < ε := hsub_lt δ₁ ⟨hδ₁_pos.le, le_rfl⟩
      have hsum : I δ₁ + S δ₁ < 1 := (hpos.2.1 δ₁ hδ₁_pos).2
      refine ⟨δ₁, ⟨hδ₁_pos.le, hδ₁_lt⟩, ?_, fun t ht ⟨s, hs, hpt⟩ ↦ ?_⟩
      · dsimp [ψ_bd]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hIδ₁.le h)]; linarith
      · have hI_eq : (x s).1 = I t := congrArg Prod.fst hpt
        linarith [(h_arc_range s hs).1, hsub_lt t ht]
    · have hS0_lt : S 0 < ψ_bd (I 0) := by
        have hIM0 : I 0 < M_ε.1 := hbefore 0 ⟨le_rfl, ht_pos⟩
        have hS0_le : S 0 ≤ γ (I 0) := h0_mem'.2.2.2.2 h0_ge
        have hS0_ne : S 0 ≠ γ (I 0) := fun heq ↦ by
          obtain ⟨s, hs, hse⟩ := hsurj ⟨h0_ge, hIM0.le⟩
          dsimp only at hse
          have hg := hγ_eq s hs; change (x s).2 = γ (x s).1 at hg
          exact h0_not_on ⟨s, hs, Prod.ext hse (by rw [hg, hse, heq])⟩
        have hlt : S 0 < γ (I 0) := lt_of_le_of_ne hS0_le hS0_ne
        dsimp [ψ_bd]
        rcases h0_ge.eq_or_lt with heq | hgt
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq.ge h)]
          change S 0 < perturbedArcGraph Rnat Rint ρ hq ε (I 0) at hlt
          rw [← heq, hγ0] at hlt; rwa [← heq]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.not_ge),
            hclamp_eq (I 0) ⟨hgt.le, hIM0.le⟩]; exact hlt
      exact ⟨0, ⟨le_rfl, ht_pos⟩, hS0_lt, fun t ht ↦ by
        rw [le_antisymm ht.2 ht.1]; exact h0_not_on⟩
  obtain ⟨δ₁, hδ₁_mem, hδ₁_lt, hδ₁_out⟩ := hδ₁
  have hpeak_eq := first_hit_eq_perturbedPeak hRint hR hρ hρ₁ hq hfoc hε hr₀ hsol h0_mem
    ht_pos hbefore hhit
  let g : ℝ → ℝ := fun t ↦ ψ_bd (I t) - S t
  have hg_cont : ContinuousOn g (Icc δ₁ t_hat) :=
    (hψ_cont.comp_continuousOn
        (hsolD.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hδ₁_mem.1)))).sub
      (hsolD.2.1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hδ₁_mem.1)))
  let t' : ℝ := sInf {t ∈ Icc δ₁ t_hat | g t ≤ 0}
  have hcl : IsClosed {t ∈ Icc δ₁ t_hat | g t ≤ 0} :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hhat_mem : t_hat ∈ {t ∈ Icc δ₁ t_hat | g t ≤ 0} := by
    refine ⟨⟨hδ₁_mem.2.le, le_rfl⟩, ?_⟩
    have hS_hat : S t_hat = M_ε.2 := congrArg Prod.snd hpeak_eq
    dsimp [g, ψ_bd]
    rw [hhit, ite_eq_right hε_lt_M.not_ge, hclamp_eq M_ε.1 ⟨hε_lt_M.le, le_rfl⟩]
    dsimp [γ]; rw [hγM, hS_hat, sub_self]
  have ht'_mem : t' ∈ {t ∈ Icc δ₁ t_hat | g t ≤ 0} :=
    hcl.csInf_mem ⟨t_hat, hhat_mem⟩ ⟨δ₁, fun _ h ↦ h.1.1⟩
  have hδ₁_lt_t' : δ₁ < t' := lt_of_le_of_ne ht'_mem.1.1 fun h ↦ by
    have : g δ₁ ≤ 0 := h ▸ ht'_mem.2; dsimp [g] at this; linarith
  have ht'_pos : 0 < t' := hδ₁_mem.1.trans_lt hδ₁_lt_t'
  have hg_pos_before : ∀ t ∈ Ico δ₁ t', 0 < g t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact not_le_of_gt ht.2 (csInf_le ⟨δ₁, fun _ h ↦ h.1.1⟩
      ⟨⟨ht.1, ht.2.le.trans ht'_mem.1.2⟩, hle⟩)
  have hg_zero : g t' = 0 := by
    have hcont : ContinuousWithinAt g (Ico δ₁ t') t' :=
      (hg_cont t' ht'_mem.1).mono fun _ h ↦ ⟨h.1, h.2.le.trans ht'_mem.1.2⟩
    have : (𝓝[Ico δ₁ t'] t').NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hδ₁_lt_t']; infer_instance
    exact le_antisymm ht'_mem.2
      (le_of_tendsto_of_tendsto tendsto_const_nhds hcont
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hg_pos_before t ht).le))
  have hI'_gt_ε : ε < I t' := by
    by_contra hle; push Not at hle
    have hsum : I t' + S t' < 1 := (hpos.2.1 t' ht'_pos).2
    have hgt0 : 0 < g t' := by
      dsimp [g, ψ_bd]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]; linarith
    linarith [hg_zero]
  have hI'_le_M : I t' ≤ M_ε.1 := ht'_mem.1.2.eq_or_lt.elim
    (fun h ↦ h ▸ hhit.le) fun h ↦ (hbefore t' ⟨ht'_pos.le, h⟩).le
  have hS'_eq : S t' = γ (I t') := by
    have hz : ψ_bd (I t') = S t' := sub_eq_zero.mp hg_zero
    dsimp [ψ_bd] at hz
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hI'_gt_ε.not_ge),
      hclamp_eq (I t') ⟨hI'_gt_ε.le, hI'_le_M⟩] at hz
    exact hz.symm
  have hR_le : preisachOp Rnat Rint q r₀ I t' ≤ upperEnvelopeR0 Rnat Rint q (I t') :=
    (preisachOp_le_upperEnvelopeR0 hR.le hq ht'_pos.le (hsolD.1.mono Icc_subset_Ici_self) hr₀).2
  have hR_eq : preisachOp Rnat Rint q r₀ I t' = upperEnvelopeR0 Rnat Rint q (I t') := by
    refine le_antisymm hR_le ?_
    by_contra hR_lt; push Not at hR_lt
    rcases hI'_le_M.eq_or_lt with hI'_eq_M | hI'_lt_M
    · have ht'_hat : t' = t_hat := le_antisymm ht'_mem.1.2 <| by
        by_contra hlt; exact (hbefore t' ⟨ht'_pos.le, not_le.mp hlt⟩).ne hI'_eq_M
      have hS'_M : S t' = M_ε.2 := by rw [ht'_hat]; exact congrArg Prod.snd hpeak_eq
      have hd_I : HasDerivAt I (preisachOp Rnat Rint q r₀ I t' * S t' * I t' - I t') t' :=
        (hsolD.2.2 t' ht'_pos.le).1.hasDerivAt (Ici_mem_nhds ht'_pos)
      have hd_I_nn : 0 ≤ preisachOp Rnat Rint q r₀ I t' * S t' * I t' - I t' :=
        deriv_nonneg_of_neg_on_Ioo (a := 0) ht'_pos (by rw [hI'_eq_M, sub_self])
          (fun s hs ↦ sub_neg.mpr (hbefore s ⟨hs.1.le, hs.2.trans_le ht'_mem.1.2⟩))
          (hd_I.sub_const M_ε.1)
      have hRp := upperEnvelopeR0_pos' (by linarith) hR.le hq M_ε.1
      have hRM_prod : upperEnvelopeR0 Rnat Rint q M_ε.1 * M_ε.2 = 1 := by
        rw [h_cross, mul_one_div_cancel hRp.ne']
      have hS_pos : 0 < M_ε.2 := h_cross ▸ div_pos zero_lt_one hRp
      have hRS_lt : preisachOp Rnat Rint q r₀ I t' * M_ε.2 < 1 := by
        have := mul_lt_mul_of_pos_right (hI'_eq_M ▸ hR_lt) hS_pos
        rwa [hRM_prod] at this
      have hI'_pos : 0 < M_ε.1 := hε.1.trans hε_lt_M
      rw [hI'_eq_M, hS'_M] at hd_I_nn
      nlinarith
    · let γ_ext : ℝ → ℝ := fun u ↦
        if u < ε then γ ε + envelopePhaseSlope Rnat Rint ρ q ε (γ ε) * (u - ε)
        else if M_ε.1 < u then γ M_ε.1 else γ u
      obtain ⟨hγ_d, _⟩ := perturbedArcGraph_ext_hasDerivAt hRint hR hρ hρ₁ hq hfoc hε
        ⟨hI'_gt_ε.le, hI'_lt_M⟩
      have hγ_ext_eq : γ_ext (I t') = γ (I t') := by
        dsimp [γ_ext]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hI'_gt_ε.le.not_gt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hI'_lt_M.not_gt)]
      have hIe_pos : 0 < upperEnvelopeR0 Rnat Rint q (I t') * γ (I t') * I t' - I t' := by
        have hab := (hγ_spec (I t') ⟨hI'_gt_ε.le, hI'_lt_M⟩).1
        have hRp := upperEnvelopeR0_pos' (by linarith) hR.le hq (I t')
        have hRS := mul_lt_mul_of_pos_left hab hRp
        rw [mul_one_div_cancel hRp.ne'] at hRS
        have hI'_p : 0 < I t' := hε.1.trans hI'_gt_ε
        nlinarith
      have hdet_neg := (envelopePreisachDeterminant_nonpos_on_perturbedArcGraph hRint hR hρ
        hρ₁ hq hfoc hε ⟨hI'_gt_ε.le, hI'_lt_M.le⟩ hR_le).2 hR_lt
      have hd_I := (hsolD.2.2 t' ht'_pos.le).1.hasDerivAt (Ici_mem_nhds ht'_pos)
      have hd_S := (hsolD.2.2 t' ht'_pos.le).2.hasDerivAt (Ici_mem_nhds ht'_pos)
      have hd_comp : HasDerivAt (fun t ↦ S t - γ_ext (I t))
          ((-preisachOp Rnat Rint q r₀ I t' * S t' * I t' - ρ * S t' + ρ) -
            envelopePhaseSlope Rnat Rint ρ q (I t') (γ (I t')) *
              (preisachOp Rnat Rint q r₀ I t' * S t' * I t' - I t')) t' :=
        hd_S.sub (hγ_d.comp t' hd_I)
      have hslope_neg :
          (-preisachOp Rnat Rint q r₀ I t' * S t' * I t' - ρ * S t' + ρ) -
            envelopePhaseSlope Rnat Rint ρ q (I t') (γ (I t')) *
              (preisachOp Rnat Rint q r₀ I t' * S t' * I t' - I t') < 0 := by
        have hid :
            (-preisachOp Rnat Rint q r₀ I t' * S t' * I t' - ρ * S t' + ρ) -
              envelopePhaseSlope Rnat Rint ρ q (I t') (γ (I t')) *
                (preisachOp Rnat Rint q r₀ I t' * S t' * I t' - I t') =
            envelopePreisachDeterminant Rnat Rint ρ q (preisachOp Rnat Rint q r₀ I t')
              (I t') (γ (I t')) /
              (upperEnvelopeR0 Rnat Rint q (I t') * γ (I t') * I t' - I t') := by
          rw [envelopePhaseSlope_def, envelopePreisachDeterminant_eq]
          dsimp only [γ] at hIe_pos ⊢
          set d := upperEnvelopeR0 Rnat Rint q (I t') *
            perturbedArcGraph Rnat Rint ρ hq ε (I t') * I t' - I t'
          have hd_eq : I t' * (upperEnvelopeR0 Rnat Rint q (I t') *
              perturbedArcGraph Rnat Rint ρ hq ε (I t') - 1) = d := by ring
          have hdiv := div_mul_cancel₀
            (-upperEnvelopeR0 Rnat Rint q (I t') *
              perturbedArcGraph Rnat Rint ρ hq ε (I t') * I t' +
              (1 - perturbedArcGraph Rnat Rint ρ hq ε (I t')) * ρ) hIe_pos.ne'
          rw [hS'_eq, hd_eq, eq_div_iff hIe_pos.ne']
          linear_combination
            -(preisachOp Rnat Rint q r₀ I t' *
              perturbedArcGraph Rnat Rint ρ hq ε (I t') * I t' - I t') * hdiv
        rw [hid]
        exact div_neg_of_neg_of_pos hdet_neg hIe_pos
      obtain ⟨δ₂, hδ₂, hI_in⟩ := Metric.eventually_nhds_iff.mp
        (hd_I.continuousAt.eventually (Ioo_mem_nhds hI'_gt_ε hI'_lt_M))
      let a : ℝ := max δ₁ (t' - δ₂ / 2)
      have ha_lt : a < t' := max_lt hδ₁_lt_t' (by linarith)
      have hneg_before : ∀ t ∈ Ioo a t', S t - γ_ext (I t) < 0 := fun t ht ↦ by
        have hI_t := hI_in (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
          dsimp [a] at ht; linarith [ht.1, le_max_right δ₁ (t' - δ₂ / 2)])
        have hψ_t : ψ_bd (I t) = γ_ext (I t) := by
          dsimp [ψ_bd, γ_ext]
          rw [ite_eq_right hI_t.1.not_ge, ite_eq_right hI_t.1.not_gt,
            ite_eq_right hI_t.2.not_gt, hclamp_eq (I t) ⟨hI_t.1.le, hI_t.2.le⟩]
        have hgp := hg_pos_before t ⟨(le_max_left δ₁ (t' - δ₂ / 2)).trans ht.1.le, ht.2⟩
        dsimp [g] at hgp; linarith
      have hd_nn := deriv_nonneg_of_neg_on_Ioo ha_lt
        (by rw [hγ_ext_eq, hS'_eq, sub_self]) hneg_before hd_comp
      linarith
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := hsurj ⟨hI'_gt_ε.le, hI'_le_M⟩
  dsimp only at hs₀_eq
  have hpt : (I t', S t') = x s₀ := by
    have hg := hγ_eq s₀ hs₀; dsimp only [x] at hs₀_eq ⊢
    exact Prod.ext hs₀_eq.symm (by rw [hS'_eq, ← hs₀_eq]; dsimp only [γ]; rw [← hg])
  have hcoinc := preisach_coincides_perturbedArc_from hRint hR hρ hρ₁ hq hfoc hε hr₀ hsol
    ht'_pos.le hs₀ (trappingDomain_subset_sirSimplex Rnat Rint ρ hq ε (hinv t' ht'_pos.le))
    hpt hR_eq
  have h_not_before : ∀ t ∈ Ico 0 t', I t < M_ε.1 ∧ (I t, S t) ∉ x '' Icc 0 tM := by
    intro t ht
    refine ⟨hbefore t ⟨ht.1, ht.2.trans_le ht'_mem.1.2⟩, ?_⟩
    rcases le_or_gt t δ₁ with hle | hgt
    · exact hδ₁_out t ⟨ht.1, hle⟩
    · refine h_not_on_of_lt t ht.1 ?_
      have hgp := hg_pos_before t ⟨hgt.le, ht.2⟩
      dsimp [g] at hgp; linarith
  have h_eq_hat : t_hat = t' + (tM - s₀) := by
    rcases lt_trichotomy t_hat (t' + (tM - s₀)) with hlt | heq | hgt
    · have hu : t_hat - t' ∈ Icc 0 (tM - s₀) :=
        ⟨sub_nonneg.mpr ht'_mem.1.2, by linarith⟩
      have hI_eq := (hcoinc (t_hat - t') hu).1
      rw [add_sub_cancel] at hI_eq
      have hs_lt : s₀ + (t_hat - t') < tM := by linarith
      have hs_mem : s₀ + (t_hat - t') ∈ Icc 0 tM := ⟨add_nonneg hs₀.1 hu.1, hs_lt.le⟩
      have hI_lt : (x (s₀ + (t_hat - t'))).1 < (x tM).1 :=
        h_xm hs_mem ⟨htMp.le, le_rfl⟩ hs_lt
      have hM : (x tM).1 = M_ε.1 := (congrArg Prod.fst (perturbedPeak_def Rnat Rint ρ hq ε)).symm
      dsimp only [x] at hI_eq hI_lt hM; linarith
    · exact heq
    · have hI_eq := (hcoinc (tM - s₀) ⟨sub_nonneg.mpr hs₀.2, le_rfl⟩).1
      rw [add_sub_cancel] at hI_eq
      have hbef := hbefore (t' + (tM - s₀)) ⟨by linarith [hs₀.2], hgt⟩
      have hM : (x tM).1 = M_ε.1 := (congrArg Prod.fst (perturbedPeak_def Rnat Rint ρ hq ε)).symm
      dsimp only [x] at hI_eq hM; linarith
  refine ⟨t', ⟨ht'_pos, ht'_mem.1.2⟩, s₀, hs₀, hI'_gt_ε.le, hpt, hR_eq, h_not_before, h_eq_hat,
    fun u hu ↦ hcoinc u ⟨hu.1, by linarith [hu.2, h_eq_hat]⟩⟩

/-- **First-hit global and strict isolated local maximum (`\label{imp}` & `\label{III}`)**: if a
global SIR–Preisach solution starting in `Q_ε` hits `I = I^ε_M` for the first time at `t_hat > 0`,
then `(I(t_hat), S(t_hat)) = M_ε`, `sSup (I '' Ioi 0) = I^ε_M`,
`(⨆ t : {t : ℝ // 0 < t}, I t.1) = I^ε_M`, and `t_hat` is an isolated strict local maximum of
`I`. -/
theorem first_hit_peakI_eq_perturbedPeak {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint))
    {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} (hr₀ : IsCompatibleInit (I 0) r₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q r₀ I S)
    (h0_mem : (I 0, S 0) ∈ trappingDomain Rnat Rint ρ hq ε)
    {t_hat : ℝ} (ht_pos : 0 < t_hat)
    (hbefore : ∀ t ∈ Ico 0 t_hat, I t < (perturbedPeak Rnat Rint ρ hq ε).1)
    (hhit : I t_hat = (perturbedPeak Rnat Rint ρ hq ε).1) :
    let M_ε := perturbedPeak Rnat Rint ρ hq ε
    (I t_hat, S t_hat) = M_ε ∧
      (∀ t ≥ 0, I t ≤ M_ε.1) ∧
      sSup (I '' Ioi 0) = M_ε.1 ∧
      (⨆ t : {t : ℝ // 0 < t}, I t.1) = M_ε.1 ∧
      ∃ δ > 0, ∀ t ∈ Ioo t_hat (t_hat + δ), I t < M_ε.1 := by
  intro M_ε
  have hsolD := hsol; rw [isPreisachSIRSolution_def] at hsolD
  set tM := perturbedPeakTime Rnat Rint ρ hq ε
  obtain ⟨htMp, _, _, _, h_cross, _, h_ln, _⟩ :=
    perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  have hpeak := first_hit_eq_perturbedPeak hRint hR hρ hρ₁ hq hfoc hε hr₀ hsol h0_mem
    ht_pos hbefore hhit
  have hS_hat : S t_hat = M_ε.2 := congrArg Prod.snd hpeak
  have h0_mem' := (mem_trappingDomain hq).mp h0_mem
  have hinv := trappingDomain_invariant hRint hR hρ hρ₁ hq hfoc hε hr₀ hsol h0_mem
  have hle_all : ∀ t ≥ 0, I t ≤ M_ε.1 := fun t ht ↦ ((mem_trappingDomain hq).mp (hinv t ht)).2.1
  have hbdd : BddAbove (I '' Ioi 0) := ⟨M_ε.1, fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hle_all t ht.le⟩
  have hsup_eq : sSup (I '' Ioi 0) = M_ε.1 := le_antisymm
    (csSup_le ⟨I t_hat, t_hat, ht_pos, rfl⟩ fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hle_all t ht.le)
    (hhit ▸ le_csSup hbdd ⟨t_hat, ht_pos, rfl⟩)
  have hiSup_eq : (⨆ t : {t : ℝ // 0 < t}, I t.1) = M_ε.1 := by
    have hbdd_r : BddAbove (range fun t : {t : ℝ // 0 < t} ↦ I t.1) :=
      ⟨M_ε.1, fun _ ⟨t, hy⟩ ↦ hy ▸ hle_all t.1 t.2.le⟩
    have : Nonempty {t : ℝ // 0 < t} := ⟨⟨t_hat, ht_pos⟩⟩
    exact le_antisymm (ciSup_le fun t ↦ hle_all t.1 t.2.le)
      (hhit ▸ le_ciSup hbdd_r ⟨t_hat, ht_pos⟩)
  have hRp := upperEnvelopeR0_pos' (by linarith) hR.le hq M_ε.1
  have hRM_prod : upperEnvelopeR0 Rnat Rint q M_ε.1 * M_ε.2 = 1 := by
    rw [h_cross, mul_one_div_cancel hRp.ne']
  have hR_le : preisachOp Rnat Rint q r₀ I t_hat ≤ upperEnvelopeR0 Rnat Rint q (I t_hat) :=
    (preisachOp_le_upperEnvelopeR0 hR.le hq ht_pos.le (hsolD.1.mono Icc_subset_Ici_self) hr₀).2
  have hstrict_after : ∃ δ > 0, ∀ t ∈ Ioo t_hat (t_hat + δ), I t < M_ε.1 := by
    rcases (hhit ▸ hR_le).eq_or_lt with hR_eq | hR_lt
    · have hIp_zero : preisachOp Rnat Rint q r₀ I t_hat * S t_hat * I t_hat - I t_hat = 0 := by
        rw [hhit, hS_hat, hR_eq]; linear_combination M_ε.1 * hRM_prod
      have hd_I0 : HasDerivWithinAt I 0 (Ici t_hat) t_hat := by
        simpa [hIp_zero] using (hsolD.2.2 t_hat ht_pos.le).1.mono (Ici_subset_Ici.mpr ht_pos.le)
      have hSp_eq : -preisachOp Rnat Rint q r₀ I t_hat * S t_hat * I t_hat - ρ * S t_hat + ρ =
          (1 - M_ε.2) * ρ - M_ε.1 := by
        rw [hhit, hS_hat, hR_eq]; linear_combination -M_ε.1 * hRM_prod
      have hMx : perturbedTrajectory Rnat Rint ρ hq ε tM = M_ε :=
        (perturbedPeak_def Rnat Rint ρ hq ε).symm
      have hSp_neg : (1 - M_ε.2) * ρ - M_ε.1 < 0 := by
        simpa only [hMx] using h_ln tM ⟨htMp.le, le_rfl⟩
      have hd_S : HasDerivWithinAt S ((1 - M_ε.2) * ρ - M_ε.1) (Ici t_hat) t_hat :=
        ((hsolD.2.2 t_hat ht_pos.le).2.mono (Ici_subset_Ici.mpr ht_pos.le)).congr_deriv hSp_eq
      let ψ : ℝ → ℝ := fun t ↦ upperEnvelopeR0 Rnat Rint q (I t) * S t - 1
      have hd_R : HasDerivWithinAt (fun t ↦ upperEnvelopeR0 Rnat Rint q (I t)) 0 (Ici t_hat)
          t_hat :=
        hasDerivWithinAt_lip_comp_zero' (abs_upperEnvelopeR0_sub_le Rnat Rint hq) hd_I0
      have hd_ψ : HasDerivWithinAt ψ
          (upperEnvelopeR0 Rnat Rint q M_ε.1 * ((1 - M_ε.2) * ρ - M_ε.1)) (Ici t_hat) t_hat :=
        ((hd_R.mul hd_S).sub_const 1).congr_deriv (by rw [hhit]; ring)
      obtain ⟨δ, hδ, hψ_neg⟩ := hasDerivAt_slope_right_lt_zero' hd_ψ
        (by dsimp [ψ]; rw [hhit, hS_hat, hRM_prod, sub_self])
        (mul_neg_of_pos_of_neg hRp hSp_neg)
      have hanti : StrictAntiOn I (Ico t_hat (t_hat + δ)) :=
        strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico t_hat (t_hat + δ))
          (hsolD.1.mono fun _ h ↦ ht_pos.le.trans h.1)
          (fun t ht ↦ ((hsolD.2.2 t (ht_pos.le.trans (interior_subset ht).1)).1.mono
            (interior_subset.trans fun _ (h : _ ∈ Ico t_hat (t_hat + δ)) ↦ ht_pos.le.trans h.1)))
          (fun t ht ↦ by
            have hto : t ∈ Ioo t_hat (t_hat + δ) := by rwa [interior_Ico] at ht
            have hψt := hψ_neg t hto
            have hpos := preisachSIRSolution_pos_and_sum_lt_one (by linarith) hR.le hρ hρ₁ hq hr₀
              (trappingDomain_subset_sirSimplex Rnat Rint ρ hq ε h0_mem) h0_mem'.1 hsol
            have ht0 := ht_pos.le.trans hto.1.le
            have hRt := (preisachOp_le_upperEnvelopeR0 hR.le hq ht0
              (hsolD.1.mono Icc_subset_Ici_self) hr₀).2
            dsimp [ψ] at hψt
            have hprod_lt : preisachOp Rnat Rint q r₀ I t * S t < 1 := by
              nlinarith [mul_le_mul_of_nonneg_right hRt (hpos.2.2 h0_mem'.2.2.1 t ht0).le]
            nlinarith [hpos.1 t ht0])
      exact ⟨δ, hδ, fun t ht ↦ hhit ▸ hanti ⟨le_rfl, by linarith⟩ ⟨ht.1.le, ht.2⟩ ht.1⟩
    · have hS_pos : 0 < M_ε.2 := by rw [h_cross]; exact div_pos zero_lt_one hRp
      have hRS_lt : preisachOp Rnat Rint q r₀ I t_hat * S t_hat < 1 := by
        have := mul_lt_mul_of_pos_right hR_lt hS_pos
        rw [hRM_prod] at this; rwa [hS_hat]
      have hd_I := (hsolD.2.2 t_hat ht_pos.le).1.mono (Ici_subset_Ici.mpr ht_pos.le)
      have hIp_neg : preisachOp Rnat Rint q r₀ I t_hat * S t_hat * I t_hat - I t_hat < 0 := by
        have hI_pos : 0 < I t_hat := ((mem_trappingDomain hq).mp (hinv t_hat ht_pos.le)).1
        nlinarith
      obtain ⟨δ, hδ, hneg⟩ := hasDerivAt_slope_right_lt_zero' (hd_I.sub_const M_ε.1)
        (sub_eq_zero.mpr hhit) hIp_neg
      exact ⟨δ, hδ, fun t ht ↦ by linarith [hneg t ht]⟩
  exact ⟨hpeak, hle_all, hsup_eq, hiSup_eq, hstrict_after⟩

end Papers.arxiv_2103_07989
