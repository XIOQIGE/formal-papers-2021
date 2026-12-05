module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.MomentumSupportBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Propagation of the $L^\infty$ Moment, Momentum Support Bounds, and Density Estimates

This module formalizes Section 4 of Jang, Strain, and Wong (`arXiv:2111.04583`), proving backward
characteristic tracing for classical IBVP solutions with zero incoming plasma flux, propagation of
the $L^\infty$ norm and non-negativity of the distribution function (`\eqref{propagationLinfty}`),
spatial confinement of the plasma support, the repaired momentum support radius bound
(`momentumSupportRadius_le`, Lemma 4.2 / `\label{momsupp}`), the repaired $L^\infty$ bounds on the
charge density $\rho$ and current vector $\vec{j}$ (`chargeDensity_and_current_le`, Corollary 4.3 /
`\label{rhojbound}`), and a counterexample demonstrating why the adjusted field amplitude
$\bar{C}(t) = E_{r,\max} + \tilde{C}(t)$ is required in Lemma 4.2.

## Main declarations

- `Papers.«arxiv-2111.04583».exists_backward_characteristic_of_vlasov_ne_zero`:
  backward characteristic trajectory tracing from any point $(t, r, p)$ with $f(t, r, p) \ne 0$
  to initial time $0$.
- `Papers.«arxiv-2111.04583».initialVlasovSup`,
  `Papers.«arxiv-2111.04583».initialVlasovSup_apply`,
  `Papers.«arxiv-2111.04583».vlasov_abs_le_initial_sup`,
  `Papers.«arxiv-2111.04583».vlasov_nonneg_of_nonneg`:
  preservation of $\|f\|_{L^\infty}$ (`\eqref{propagationLinfty}`) and non-negativity.
- `Papers.«arxiv-2111.04583».confined_support_of_ibvp`:
  confinement of $\mathrm{supp}_x(f)(t)$ inside $U_{\delta_0}(t)$ and vanishing of $f$ on
  $\partial\Omega$.
- `Papers.«arxiv-2111.04583».momentumSupportRadius_le`:
  repaired Lemma 4.2 (`\label{momsupp}`) bounding $M(t) \le M_0 + 4\bar{C}(t) e^{C(t) t} / C(t)$.
- `Papers.«arxiv-2111.04583».chargeDensity_and_current_le`:
  repaired Corollary 4.3 (`\label{rhojbound}`) bounding $|\rho(t, r)|$ and $\|\vec{j}(t, r)\|$ by
  $\pi \|f^0\|_{L^\infty} (M_0 + 4\bar{C}(t) e^{C(t) t} / C(t))^2$.
- `Papers.«arxiv-2111.04583».exists_counterexample_lemma4_2_unadjusted_amp`:
  explicit vacuum-field counterexample showing Lemma 4.2 fails with $\tilde{C}(t)$ in place of
  $\bar{C}(t) = E_{r,\max} + \tilde{C}(t)$.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- `\eqref{propagationLinfty}`, `\label{M.def}`, `\label{momsupp}`, `\label{rhojbound}`:
  Section 4 $L^\infty$ moment propagation, momentum support radius bound, and charge/current
  bounds.

## Formalization notes

- In Lemma 4.2 (`\label{momsupp}`, `mainNoColors.tex:1212-1224`) and Corollary 4.3
  (`\label{rhojbound}`, `mainNoColors.tex:1229-1238`), the radial electric field bound $E_{r,\max}$
  scales linearly in $|\lambda|$ while $\tilde{C}(t)$ scales quadratically in $|\lambda|$ when
  $E_\theta^0 = B^0 = E_\theta^b = 0$, so `totalFieldAmp` ($\bar{C}(t) = E_{r,\max} + \tilde{C}(t)$)
  is required (`exists_counterexample_lemma4_2_unadjusted_amp`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Backward characteristic tracing and $L^\infty$ moment propagation -/

private lemma hasDerivWithinAt_integral_Icc_mb {a b c x : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hc : c ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ ∫ y in c..s, g y) (g x) (Icc a b) x := by
  let gExt : ℝ → ℝ := fun y ↦ g (projIcc a b hab y)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun y ↦ (projIcc a b hab y).2
  have hprim : HasDerivAt (fun s ↦ ∫ y in c..s, gExt y) (g x) x := by
    simpa only [gExt, projIcc_of_mem hab hx] using (hgExt.integral_hasStrictDerivAt c x).hasDerivAt
  have hEq : ∀ s ∈ Icc a b, (∫ y in c..s, g y) = ∫ y in c..s, gExt y := fun s hs ↦
    intervalIntegral.integral_congr fun y hy ↦ by
      simp only [gExt, projIcc_of_mem hab (uIcc_subset_Icc hc hs hy)]
  exact hprim.hasDerivWithinAt.congr hEq (hEq x hx)

private lemma eq_of_hasDerivWithinAt_zero_mb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {g : ℝ → E} (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g 0 (Icc a b) s)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : g y = g x := by
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg
    (fun _ _ ↦ by simp) (convex_Icc a b) hx hy
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc_mb {a b u v : ℝ} {g g' : ℝ → ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hg : ∀ y ∈ Icc a b, HasDerivWithinAt g (g' y) (Icc a b) y)
    (hg' : ContinuousOn g' (Icc a b)) :
    (∫ y in u..v, g' y) = g v - g u := by
  have hab : a ≤ b := hu.1.trans hu.2
  have hconst : ∀ s ∈ Icc a b, HasDerivWithinAt (fun y ↦ g y - ∫ z in u..y, g' z) 0 (Icc a b) s :=
    fun s hs ↦ by
      have hsub := (hg s hs).sub (hasDerivWithinAt_integral_Icc_mb hab hu hg' hs)
      rw [sub_self] at hsub
      exact hsub
  have heq := eq_of_hasDerivWithinAt_zero_mb hconst hu hv
  simp only [intervalIntegral.integral_same, sub_zero] at heq
  linarith

private lemma backward_momentum_bound {r₁ r₂ a t ME : ℝ}
    {Er Eθ Bbar : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {P : ℝ → Vec2}
    (hat : a ≤ t) (hME : 0 ≤ ME)
    (hchar : IsCharacteristicOn r₁ r₂ a t Er Eθ Bbar R P)
    (hEr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc a t ×ˢ Icc r₁ r₂))
    (hEθ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc a t ×ˢ Icc r₁ r₂))
    (hE : ∀ τ ∈ Icc a t, Real.sqrt (Er τ (R τ) ^ 2 + Eθ τ (R τ) ^ 2) ≤ ME) :
    ∀ τ ∈ Icc a t, ‖P τ‖ ≤ ‖P t‖ + 2 * ME * (t - a) := by
  intro τ hτ
  rcases eq_or_lt_of_le hat with rfl | hat_lt
  · have hτa : τ = a := le_antisymm hτ.2 hτ.1
    subst hτa
    simp
  have hP_cont : ContinuousOn P (Icc a t) := hchar.continuousOn_P
  have hnorm_cont : ContinuousOn (fun u ↦ ‖P u‖) (Icc a t) :=
    continuous_norm.comp_continuousOn hP_cont
  have hne : ((fun u ↦ ‖P u‖) '' Icc a t).Nonempty := ⟨‖P t‖, t, right_mem_Icc.mpr hat, rfl⟩
  have hbdd : BddAbove ((fun u ↦ ‖P u‖) '' Icc a t) := isCompact_Icc.bddAbove_image hnorm_cont
  let MP : ℝ := sSup ((fun u ↦ ‖P u‖) '' Icc a t)
  have hle_MP : ∀ u ∈ Icc a t, ‖P u‖ ≤ MP := fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩
  let g : ℝ → ℝ := fun u ↦ 2 * (P u 0 * Er u (R u) + P u 1 * Eθ u (R u))
  have hErR_cont : ContinuousOn (fun u ↦ Er u (R u)) (Icc a t) :=
    hEr_cont.comp (continuousOn_id.prodMk hchar.continuousOn_R) fun u hu ↦ ⟨hu, (hchar u hu).1⟩
  have hEθR_cont : ContinuousOn (fun u ↦ Eθ u (R u)) (Icc a t) :=
    hEθ_cont.comp (continuousOn_id.prodMk hchar.continuousOn_R) fun u hu ↦ ⟨hu, (hchar u hu).1⟩
  have hP0_cont : ContinuousOn (fun u ↦ P u 0) (Icc a t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hP_cont
  have hP1_cont : ContinuousOn (fun u ↦ P u 1) (Icc a t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hP_cont
  have hg_cont : ContinuousOn g (Icc a t) :=
    continuousOn_const.mul ((hP0_cont.mul hErR_cont).add (hP1_cont.mul hEθR_cont))
  have hg_bound : ∀ u ∈ Icc a t, |g u| ≤ 2 * ME * MP := fun u hu ↦ by
    have hinner : |P u 0 * Er u (R u) + P u 1 * Eθ u (R u)| ≤
        ‖vec2 (Er u (R u)) (Eθ u (R u))‖ * ‖P u‖ := by
      have hcs := abs_real_inner_le_norm (vec2 (Er u (R u)) (Eθ u (R u))) (P u)
      rw [inner_vec2_eq, vec2_zero_apply, vec2_one_apply, mul_comm (Er u (R u)),
        mul_comm (Eθ u (R u))] at hcs
      exact hcs
    have hE_norm : ‖vec2 (Er u (R u)) (Eθ u (R u))‖ ≤ ME := by
      rw [norm_vec2]
      exact hE u hu
    have hprod : ‖vec2 (Er u (R u)) (Eθ u (R u))‖ * ‖P u‖ ≤ ME * MP :=
      mul_le_mul hE_norm (hle_MP u hu) (norm_nonneg _) hME
    dsimp only [g]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsq_le : ∀ u ∈ Icc a t, ‖P u‖ ^ 2 ≤ ‖P t‖ ^ 2 + 2 * ME * MP * (t - a) := fun u hu ↦ by
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc_mb hu (right_mem_Icc.mpr hat)
      (fun _ hs ↦ hasDerivWithinAt_norm_momentum_sq hchar hs) hg_cont
    have hlow : -(2 * ME * MP) * (t - u) ≤ ∫ s in u..t, g s := by
      have hmono := intervalIntegral.integral_mono_on hu.2 (intervalIntegrable_const (μ := volume))
        ((hg_cont.mono (Icc_subset_Icc_left hu.1)).intervalIntegrable_of_Icc hu.2) fun s hs ↦
          neg_le_of_abs_le (hg_bound s ⟨hu.1.trans hs.1, hs.2⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hsub_le : t - u ≤ t - a := sub_le_sub_left hu.1 t
    have hC_nn : 0 ≤ 2 * ME * MP := by
      have hMP_nn : 0 ≤ MP := (norm_nonneg _).trans (hle_MP t (right_mem_Icc.mpr hat))
      positivity
    nlinarith
  obtain ⟨τ₀, hτ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, right_mem_Icc.mpr hat⟩ hnorm_cont
  have hMP_eq : MP = ‖P τ₀‖ :=
    le_antisymm (csSup_le hne fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hmax hu) (le_csSup hbdd ⟨τ₀, hτ₀, rfl⟩)
  have hMP_le : MP ≤ ‖P t‖ + 2 * ME * (t - a) := by
    by_cases hle0 : MP ≤ ‖P t‖
    · have : 0 ≤ 2 * ME * (t - a) := by positivity
      linarith
    · push Not at hle0
      have hMP_pos : 0 < MP := lt_of_le_of_lt (norm_nonneg _) hle0
      have hquad : MP * MP ≤ (‖P t‖ + 2 * ME * (t - a)) * MP := by
        have hq := hsq_le τ₀ hτ₀
        have hsq_id : MP ^ 2 = MP * MP := sq MP
        have hpt_sq : ‖P t‖ ^ 2 = ‖P t‖ * ‖P t‖ := sq ‖P t‖
        rw [← hMP_eq, hsq_id, hpt_sq] at hq
        have hpt_le : ‖P t‖ * ‖P t‖ ≤ ‖P t‖ * MP :=
          mul_le_mul_of_nonneg_left hle0.le (norm_nonneg _)
        linarith
      exact le_of_mul_le_mul_right hquad hMP_pos
  exact (hle_MP τ hτ).trans hMP_le

private lemma bbar_c1_of_psiext {r₁ r₂ T : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    {ψext B : ℝ → ℝ → ℝ}
    (hψext : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Ici 0 ×ˢ Icc r₁ r₂))
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂)) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2 + externalMagField r₁ r₂ ψext q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
  have hψ_T : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    hψext.mono fun q hq ↦ ⟨hq.1.1, hq.2⟩
  have hH_c2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ q.2 * ψext q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    contDiffOn_snd.mul hψ_T
  have hUS : UniqueDiffOn ℝ (Icc 0 T ×ˢ Icc r₁ r₂) :=
    (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hr)
  have hd_c1 : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ s * ψext q.1 s) (Icc r₁ r₂) q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) := by
    have hf1 : ContDiffOn ℝ 1 (fderivWithin ℝ (fun q : ℝ × ℝ ↦ q.2 * ψext q.1 q.2)
        (Icc 0 T ×ˢ Icc r₁ r₂)) (Icc 0 T ×ˢ Icc r₁ r₂) :=
      hH_c2.fderivWithin hUS le_rfl
    have heq : EqOn (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ s * ψext q.1 s) (Icc r₁ r₂) q.2)
        (fun q : ℝ × ℝ ↦ fderivWithin ℝ (fun w : ℝ × ℝ ↦ w.2 * ψext w.1 w.2)
          (Icc 0 T ×ˢ Icc r₁ r₂) q (0, 1)) (Icc 0 T ×ˢ Icc r₁ r₂) :=
      fun q hq ↦ by
        have hin : HasDerivWithinAt (fun s : ℝ ↦ (q.1, s)) (0, 1) (Icc r₁ r₂) q.2 :=
          (hasDerivWithinAt_const q.2 (Icc r₁ r₂) q.1).prodMk (hasDerivWithinAt_id q.2 (Icc r₁ r₂))
        have hmaps : MapsTo (fun s : ℝ ↦ (q.1, s)) (Icc r₁ r₂) (Icc 0 T ×ˢ Icc r₁ r₂) :=
          fun s hs ↦ ⟨hq.1, hs⟩
        have hcomp : HasDerivWithinAt
            ((fun w : ℝ × ℝ ↦ w.2 * ψext w.1 w.2) ∘ fun s : ℝ ↦ (q.1, s))
            (fderivWithin ℝ (fun w : ℝ × ℝ ↦ w.2 * ψext w.1 w.2) (Icc 0 T ×ˢ Icc r₁ r₂) q (0, 1))
            (Icc r₁ r₂) q.2 :=
          HasFDerivWithinAt.comp_hasDerivWithinAt q.2
            (hH_c2.differentiableOn (by norm_num) q hq).hasFDerivWithinAt hin hmaps
        exact hcomp.derivWithin (uniqueDiffOn_Icc hr q.2 hq.2)
    exact (hf1.clm_apply contDiffOn_const).congr heq
  have hinv_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ 1 / q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    contDiffOn_const.div contDiffOn_snd fun q hq ↦ (hr₁.trans_le hq.2.1).ne'
  exact hB.add ((hinv_c1.mul hd_c1).congr fun q _ ↦ externalMagField_apply r₁ r₂ ψext q.1 q.2)

/-- Backward characteristic tracing from any point $(t, r, p) \in [0, T] \times [r_1, r_2] \times
\mathbb{R}^2$ where $f(t, r, p) \ne 0$: for a classical IBVP solution with zero incoming plasma
flux on $\partial\Omega$, the backward characteristic trajectory stays in $[r_1, r_2]$ all the way
back to time $0$, and $f$ is constant along it. -/
theorem exists_backward_characteristic_of_vlasov_ne_zero {r₁ r₂ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hψext : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Ici 0 ×ˢ Icc r₁ r₂))
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext) f Er Eθ B)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) {p : Vec2}
    (hf_ne : f t r p ≠ 0) :
    ∃ (R : ℝ → ℝ) (P : ℝ → Vec2),
      IsCharacteristicOn r₁ r₂ 0 t Er Eθ
        (fun τ s ↦ B τ s + externalMagField r₁ r₂ ψext τ s) R P ∧
      R t = r ∧ P t = p ∧
      ∀ τ ∈ Icc 0 t, f τ (R τ) (P τ) = f t r p := by
  let Bbar : ℝ → ℝ → ℝ := fun τ s ↦ B τ s + externalMagField r₁ r₂ ψext τ s
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · refine ⟨fun _ ↦ r, fun _ ↦ p, fun τ hτ ↦ ?_, rfl, rfl, fun τ hτ ↦ ?_⟩
    · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0
      have hbot : nhdsWithin (0 : ℝ) (Icc 0 0 \ {0}) = ⊥ := by simp
      have hd_r : HasDerivWithinAt (fun _ : ℝ ↦ r) (relVelR p) (Icc 0 0) 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope, hbot]
        exact tendsto_bot
      have hd_p : HasDerivWithinAt (fun _ : ℝ ↦ p)
          (vec2 (radialForce (Er 0 r) (Bbar 0 r) r p) (angularForce (Eθ 0 r) (Bbar 0 r) r p))
          (Icc 0 0) 0 := by
        rw [hasDerivWithinAt_iff_tendsto_slope, hbot]
        exact tendsto_bot
      exact ⟨hr_mem, hd_r, hd_p⟩
    · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0
      rfl
  have hT_pos : 0 < T := lt_of_lt_of_le ht_pos ht.2
  have hvlasov := hibvp.1
  have hmax := hibvp.2.1
  have hbc := hibvp.2.2.2.2.2.2.2
  have hEr_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    hmax.1.continuousOn
  have hEθ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    hmax.2.1.continuousOn
  have hE_norm_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Real.sqrt (Er q.1 q.2 ^ 2 + Eθ q.1 q.2 ^ 2))
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    ((hEr_cont.pow 2).add (hEθ_cont.pow 2)).sqrt
  obtain ⟨ME₀, hME₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hE_norm_cont
  let ME : ℝ := max ME₀ 0
  have hME_nn : 0 ≤ ME := le_max_right _ _
  have hE_bound : ∀ q ∈ Icc 0 T ×ˢ Icc r₁ r₂, Real.sqrt (Er q.1 q.2 ^ 2 + Eθ q.1 q.2 ^ 2) ≤ ME :=
    fun q hq ↦ (Real.le_norm_self _).trans ((hME₀ q hq).trans (le_max_left _ _))
  let p_max : ℝ := ‖p‖ + 2 * ME * t + 1
  have hp_max_nn : 0 ≤ p_max := by dsimp only [p_max]; positivity
  let F := clampedCharField r₁ r₂ r₁ r₂ p_max Er Eθ Bbar
  have hBbar_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Bbar q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    bbar_c1_of_psiext hr₁ hr hT_pos hψext hmax.2.2.1
  obtain ⟨hF_cont, K, hK_nn, hF_lip⟩ :=
    continuousOn_and_lipschitz_clampedCharField hr₁ hr hT_pos hp_max_nn hmax.1 hmax.2.1 hBbar_c1
  let γ : ℝ → ℝ × Vec2 := ODE.nonautFlow F 0 T t (r, p)
  let R : ℝ → ℝ := fun τ ↦ (γ τ).1
  let P : ℝ → Vec2 := fun τ ↦ (γ τ).2
  have hγ_init : γ t = (r, p) := ODE.nonautFlow_init F ht (r, p)
  have hγ_cont : ContinuousOn γ (Icc 0 T) := ODE.continuousOn_nonautFlow ht hF_cont hF_lip (r, p)
  have hR_cont : ContinuousOn R (Icc 0 T) := continuous_fst.comp_continuousOn hγ_cont
  have hP_cont : ContinuousOn P (Icc 0 T) := continuous_snd.comp_continuousOn hγ_cont
  have hγ_deriv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt γ (F τ (γ τ)) (Icc 0 T) τ :=
    fun τ hτ ↦ ODE.hasDerivWithinAt_nonautFlow ht hF_cont hF_lip (r, p) hτ
  have hRt : R t = r := congrArg Prod.fst hγ_init
  have hPt : P t = p := congrArg Prod.snd hγ_init
  have hchar_on_sub : ∀ {a : ℝ}, a ∈ Icc 0 t →
      (∀ τ ∈ Icc a t, R τ ∈ Icc r₁ r₂ ∧ ‖P τ‖ ≤ p_max) →
      IsCharacteristicOn r₁ r₂ a t Er Eθ Bbar R P :=
    fun {a} ha hbox τ hτ ↦ by
      have hτT : τ ∈ Icc 0 T := ⟨ha.1.trans hτ.1, hτ.2.trans ht.2⟩
      have hsub : Icc a t ⊆ Icc 0 T := fun u hu ↦ ⟨ha.1.trans hu.1, hu.2.trans ht.2⟩
      have hd := ((hγ_deriv τ hτT).mono hsub)
      dsimp only [F] at hd
      rw [clampedCharField_eq_of_mem le_rfl le_rfl hp_max_nn Er Eθ Bbar τ
        (hbox τ hτ).1 (hbox τ hτ).2] at hd
      exact ⟨(hbox τ hτ).1,
        (ContinuousLinearMap.fst ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt τ hd,
        (ContinuousLinearMap.snd ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt τ hd⟩
  let G : Set ℝ := {a ∈ Icc 0 t | ∀ τ ∈ Icc a t, R τ ∈ Icc r₁ r₂ ∧ ‖P τ‖ ≤ p_max}
  have ht_mem_G : t ∈ G := by
    refine ⟨right_mem_Icc.mpr ht_pos.le, fun τ hτ ↦ ?_⟩
    have hτt : τ = t := le_antisymm hτ.2 hτ.1
    subst τ
    refine ⟨hRt ▸ hr_mem, ?_⟩
    rw [hPt]
    dsimp only [p_max]
    have : 0 ≤ 2 * ME * t := mul_nonneg (mul_nonneg zero_le_two hME_nn) ht_pos.le
    linarith
  have hG_bdd : BddBelow G := ⟨0, fun _ ha ↦ ha.1.1⟩
  let aStar : ℝ := sInf G
  have haStar_Icc : aStar ∈ Icc 0 t :=
    ⟨le_csInf ⟨t, ht_mem_G⟩ fun _ ha ↦ ha.1.1, csInf_le hG_bdd ht_mem_G⟩
  have hIoc_aStar : ∀ τ ∈ Ioc aStar t, R τ ∈ Icc r₁ r₂ ∧ ‖P τ‖ ≤ p_max := fun τ hτ ↦ by
    obtain ⟨a, haG, hlt⟩ := (csInf_lt_iff hG_bdd ⟨t, ht_mem_G⟩).mp hτ.1
    exact haG.2 τ ⟨hlt.le, hτ.2⟩
  have haStar_in_G : aStar ∈ G := by
    rcases eq_or_lt_of_le haStar_Icc.2 with hteq | haStar_lt_t
    · exact hteq ▸ ht_mem_G
    · have hIcc_gt : Icc 0 T ∈ 𝓝[>] aStar :=
        Filter.mem_of_superset (Icc_mem_nhdsGT haStar_lt_t)
          fun _ hu ↦ ⟨haStar_Icc.1.trans hu.1, hu.2.trans ht.2⟩
      have hR_lim : Tendsto R (𝓝[>] aStar) (𝓝 (R aStar)) :=
        (hR_cont aStar ⟨haStar_Icc.1, haStar_Icc.2.trans ht.2⟩).mono_of_mem_nhdsWithin hIcc_gt
      have hP_lim : Tendsto (fun u ↦ ‖P u‖) (𝓝[>] aStar) (𝓝 ‖P aStar‖) :=
        ((continuous_norm.comp_continuousOn hP_cont) aStar
          ⟨haStar_Icc.1, haStar_Icc.2.trans ht.2⟩).mono_of_mem_nhdsWithin hIcc_gt
      have hR_aStar : R aStar ∈ Icc r₁ r₂ :=
        isClosed_Icc.mem_of_tendsto hR_lim
          (Filter.Eventually.mono (Ioc_mem_nhdsGT haStar_lt_t) fun u hu ↦ (hIoc_aStar u hu).1)
      have hP_aStar : ‖P aStar‖ ≤ p_max :=
        isClosed_Iic.mem_of_tendsto hP_lim
          (Filter.Eventually.mono (Ioc_mem_nhdsGT haStar_lt_t) fun u hu ↦ (hIoc_aStar u hu).2)
      refine ⟨haStar_Icc, fun τ hτ ↦ ?_⟩
      rcases eq_or_lt_of_le hτ.1 with rfl | hgt
      · exact ⟨hR_aStar, hP_aStar⟩
      · exact hIoc_aStar τ ⟨hgt, hτ.2⟩
  have haStar_eq_zero : aStar = 0 := by
    by_contra hne
    have haStar_pos : 0 < aStar := lt_of_le_of_ne haStar_Icc.1 (Ne.symm hne)
    have haStar_T : aStar ∈ Icc 0 T := ⟨haStar_Icc.1, haStar_Icc.2.trans ht.2⟩
    have hchar_aStar := hchar_on_sub haStar_Icc haStar_in_G.2
    have hconst_aStar : ∀ τ ∈ Icc aStar t, f τ (R τ) (P τ) = f t r p := fun τ hτ ↦ by
      have hv := vlasov_const_along_characteristic hr haStar_Icc.2
        (fun u hu ↦ ⟨haStar_Icc.1.trans hu.1, hu.2.trans ht.2⟩) hvlasov hchar_aStar
      rw [← hRt, ← hPt]
      exact (hv τ hτ).trans (hv t (right_mem_Icc.mpr haStar_Icc.2)).symm
    have hf_aStar_ne : f aStar (R aStar) (P aStar) ≠ 0 := by
      rw [hconst_aStar aStar (left_mem_Icc.mpr haStar_Icc.2)]
      exact hf_ne
    have hsub_prod : Icc aStar t ×ˢ Icc r₁ r₂ ⊆ Icc 0 T ×ˢ Icc r₁ r₂ :=
      fun q hq ↦ ⟨⟨haStar_Icc.1.trans hq.1.1, hq.1.2.trans ht.2⟩, hq.2⟩
    have hPaStar_bd : ‖P aStar‖ ≤ ‖p‖ + 2 * ME * t := by
      have hb := backward_momentum_bound haStar_Icc.2 hME_nn hchar_aStar
        (hEr_cont.mono hsub_prod) (hEθ_cont.mono hsub_prod)
        (fun τ hτ ↦ hE_bound (τ, R τ) ⟨⟨haStar_Icc.1.trans hτ.1, hτ.2.trans ht.2⟩,
          (hchar_aStar τ hτ).1⟩)
        aStar (left_mem_Icc.mpr haStar_Icc.2)
      rw [hPt] at hb
      have : 2 * ME * (t - aStar) ≤ 2 * ME * t := by nlinarith
      linarith
    have hIcc_lt : Icc 0 T ∈ 𝓝[<] aStar :=
      Filter.mem_of_superset (Icc_mem_nhdsLT haStar_pos)
        fun _ hu ↦ ⟨hu.1, hu.2.trans haStar_T.2⟩
    have hR_lim : Tendsto R (𝓝[<] aStar) (𝓝 (R aStar)) :=
      (hR_cont aStar haStar_T).mono_of_mem_nhdsWithin hIcc_lt
    have hP_ev : ∀ᶠ τ in 𝓝[<] aStar, ‖P τ‖ ≤ p_max := by
      have hP_lim : Tendsto (fun u ↦ ‖P u‖) (𝓝[<] aStar) (𝓝 ‖P aStar‖) :=
        ((continuous_norm.comp_continuousOn hP_cont) aStar haStar_T).mono_of_mem_nhdsWithin hIcc_lt
      exact (hP_lim.eventually (Iio_mem_nhds (by dsimp only [p_max]; linarith))).mono
        fun _ h ↦ h.le
    have hRaStar_mem : R aStar ∈ Icc r₁ r₂ :=
      (haStar_in_G.2 aStar (left_mem_Icc.mpr haStar_Icc.2)).1
    have hslope_lim : Tendsto (slope R aStar) (𝓝[<] aStar) (𝓝 (relVelR (P aStar))) := by
      have hdT := (ContinuousLinearMap.fst ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt aStar
        (hγ_deriv aStar haStar_T)
      dsimp only [F] at hdT
      rw [clampedCharField_eq_of_mem le_rfl le_rfl hp_max_nn Er Eθ Bbar aStar
        hRaStar_mem (haStar_in_G.2 aStar (left_mem_Icc.mpr haStar_Icc.2)).2] at hdT
      have hle_nhds : 𝓝[<] aStar ≤ 𝓝[Icc 0 T \ {aStar}] aStar :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT haStar_pos)
          fun u hu ↦ ⟨⟨hu.1.le, hu.2.le.trans haStar_T.2⟩, hu.2.ne⟩)
      exact (hasDerivWithinAt_iff_tendsto_slope.mp hdT).mono_left hle_nhds
    have hR_ev : ∀ᶠ τ in 𝓝[<] aStar, R τ ∈ Icc r₁ r₂ := by
      rcases eq_or_lt_of_le hRaStar_mem.1 with hr1_eq | hr1_lt
      · have hP0_neg : P aStar 0 < 0 := by
          by_contra hge
          push Not at hge
          have hzero := (hbc aStar haStar_T (P aStar)).1 hge
          rw [hr1_eq] at hzero
          exact hf_aStar_ne hzero
        have hvel_neg : relVelR (P aStar) < 0 := by
          rw [relVelR_apply]
          exact div_neg_of_neg_of_pos hP0_neg (MeasureTheory.lorentzFactor_pos (P aStar))
        have hlt_r2 : ∀ᶠ τ in 𝓝[<] aStar, R τ < r₂ :=
          hR_lim.eventually (Iio_mem_nhds (hr1_eq ▸ hr))
        have hsl_neg : ∀ᶠ τ in 𝓝[<] aStar, slope R aStar τ < 0 :=
          hslope_lim.eventually (Iio_mem_nhds hvel_neg)
        exact ((hsl_neg.and self_mem_nhdsWithin).and hlt_r2).mono
          fun τ ⟨⟨hsl, hτ_lt⟩, hr2⟩ ↦ by
          rw [slope_def_field] at hsl
          have hsub_neg : τ - aStar < 0 := sub_neg.mpr hτ_lt
          have hnum_pos : 0 < R τ - R aStar := by
            rcases div_neg_iff.mp hsl with ⟨ha, _⟩ | ⟨_, hb⟩
            · exact ha
            · linarith
          exact ⟨by linarith [hr1_eq], hr2.le⟩
      · rcases eq_or_lt_of_le hRaStar_mem.2 with hr2_eq | hr2_lt
        · have hP0_pos : 0 < P aStar 0 := by
            by_contra hle
            push Not at hle
            have hzero := (hbc aStar haStar_T (P aStar)).2 hle
            rw [← hr2_eq] at hzero
            exact hf_aStar_ne hzero
          have hvel_pos : 0 < relVelR (P aStar) := by
            rw [relVelR_apply]
            exact div_pos hP0_pos (MeasureTheory.lorentzFactor_pos (P aStar))
          have hgt_r1 : ∀ᶠ τ in 𝓝[<] aStar, r₁ < R τ :=
            hR_lim.eventually (Ioi_mem_nhds (hr2_eq ▸ hr))
          have hsl_pos : ∀ᶠ τ in 𝓝[<] aStar, 0 < slope R aStar τ :=
            hslope_lim.eventually (Ioi_mem_nhds hvel_pos)
          exact ((hsl_pos.and self_mem_nhdsWithin).and hgt_r1).mono
            fun τ ⟨⟨hsl, hτ_lt⟩, hr1⟩ ↦ by
            rw [slope_def_field] at hsl
            have hsub_neg : τ - aStar < 0 := sub_neg.mpr hτ_lt
            have hnum_neg : R τ - R aStar < 0 := by
              rcases div_pos_iff.mp hsl with ⟨_, hb⟩ | ⟨ha, _⟩
              · linarith
              · exact ha
            exact ⟨hr1.le, by linarith [hr2_eq]⟩
        · exact (hR_lim.eventually (Ioo_mem_nhds hr1_lt hr2_lt)).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp (hR_ev.and hP_ev)
    let b : ℝ := aStar - ε
    have hb_lt : b < aStar := by dsimp only [b]; linarith
    let a' : ℝ := max 0 ((b + aStar) / 2)
    have ha'_lt : a' < aStar := max_lt haStar_pos (by linarith)
    have ha'_mem_G : a' ∈ G := by
      refine ⟨⟨le_max_left _ _, ha'_lt.le.trans haStar_Icc.2⟩, fun τ hτ ↦ ?_⟩
      rcases le_or_gt aStar τ with hge | hlt
      · exact haStar_in_G.2 τ ⟨hge, hτ.2⟩
      · have hb_lt_τ : b < τ :=
          lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_right 0 _)) hτ.1
        have hdist : dist τ aStar < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
          dsimp only [b] at hb_lt_τ
          linarith
        exact hε ⟨Metric.mem_ball.mpr hdist, hlt⟩
    exact not_lt_of_ge (csInf_le hG_bdd ha'_mem_G) ha'_lt
  have h0_in_G : 0 ∈ G := haStar_eq_zero ▸ haStar_in_G
  have hchar_0 := hchar_on_sub (left_mem_Icc.mpr ht_pos.le) h0_in_G.2
  refine ⟨R, P, hchar_0, hRt, hPt, fun τ hτ ↦ ?_⟩
  have hv := vlasov_const_along_characteristic hr ht_pos.le
    (Icc_subset_Icc_right ht.2) hvlasov hchar_0
  rw [← hRt, ← hPt]
  exact (hv τ hτ).trans (hv t (right_mem_Icc.mpr ht_pos.le)).symm

/-- Spatial-momentum supremum norm $\|f^0\|_{L^\infty([r_1, r_2] \times \mathbb{R}^2)}$ of the
initial distribution function. -/
def initialVlasovSup (r₁ r₂ : ℝ) (f₀ : ℝ → Vec2 → ℝ) : ℝ :=
  sSup ((fun z : ℝ × Vec2 ↦ |f₀ z.1 z.2|) '' (Icc r₁ r₂ ×ˢ univ))

theorem initialVlasovSup_apply (r₁ r₂ : ℝ) (f₀ : ℝ → Vec2 → ℝ) :
    initialVlasovSup r₁ r₂ f₀ =
      sSup ((fun z : ℝ × Vec2 ↦ |f₀ z.1 z.2|) '' (Icc r₁ r₂ ×ˢ univ)) := rfl

private lemma bddAbove_initialVlasovSup {r₁ r₂ T δ₀ M₀ : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {f : ℝ → ℝ → Vec2 → ℝ}
    (hT : 0 ≤ T)
    (hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T ×ˢ Icc r₁ r₂ ×ˢ univ))
    (hf0 : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f 0 r p = f₀ r p)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀) :
    BddAbove ((fun z : ℝ × Vec2 ↦ |f₀ z.1 z.2|) '' (Icc r₁ r₂ ×ˢ univ)) := by
  have hf0_cont : ContinuousOn (fun z : ℝ × Vec2 ↦ |f₀ z.1 z.2|) (Icc r₁ r₂ ×ˢ univ) := by
    have hc : ContinuousOn (fun z : ℝ × Vec2 ↦ |f 0 z.1 z.2|) (Icc r₁ r₂ ×ˢ univ) :=
      (hf_c1.continuousOn.comp
        (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
        (fun (z : ℝ × Vec2) (hz : z ∈ Icc r₁ r₂ ×ˢ univ) ↦
          ⟨left_mem_Icc.mpr hT, hz.1, mem_univ _⟩)).abs
    exact hc.congr fun (z : ℝ × Vec2) (hz : z ∈ Icc r₁ r₂ ×ˢ univ) ↦ by
      dsimp only
      rw [hf0 z.1 hz.1 z.2]
  have hcomp : IsCompact (Icc r₁ r₂ ×ˢ closedBall (0 : Vec2) M₀) :=
    isCompact_Icc.prod (isCompact_closedBall 0 M₀)
  obtain ⟨B₀, hB₀⟩ := hcomp.exists_bound_of_continuousOn
    (hf0_cont.mono (Set.prod_mono Subset.rfl (subset_univ _)))
  refine ⟨max B₀ 0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  by_cases hp : ‖z.2‖ ≤ M₀
  · have hz_ball : z ∈ Icc r₁ r₂ ×ˢ closedBall (0 : Vec2) M₀ :=
      ⟨hz.1, by simpa only [mem_closedBall, dist_zero_right] using hp⟩
    exact (Real.le_norm_self _).trans ((hB₀ z hz_ball).trans (le_max_left _ _))
  · push Not at hp
    have hf_zero : f₀ z.1 z.2 = 0 := by
      by_contra hne
      linarith [(hsupp₀ z.1 z.2 hne).2]
    dsimp only
    rw [hf_zero, abs_zero]
    exact le_max_right _ _

private lemma initialVlasovSup_nonneg_of_bdd {r₁ r₂ : ℝ} (hr : r₁ < r₂) {f₀ : ℝ → Vec2 → ℝ}
    (hbdd : BddAbove ((fun z : ℝ × Vec2 ↦ |f₀ z.1 z.2|) '' (Icc r₁ r₂ ×ˢ univ))) :
    0 ≤ initialVlasovSup r₁ r₂ f₀ := by
  rw [initialVlasovSup_apply]
  exact (abs_nonneg (f₀ r₁ 0)).trans
    (le_csSup hbdd ⟨(r₁, 0), ⟨left_mem_Icc.mpr hr.le, mem_univ _⟩, rfl⟩)

/-- Propagation of the $L^\infty$ moment (`\eqref{propagationLinfty}`): for a classical IBVP
solution with compact initial support and zero incoming flux on $\partial\Omega$,
$|f(t, r, p)| \le \|f^0\|_{L^\infty([r_1, r_2] \times \mathbb{R}^2)}$ for all
$(t, r, p) \in [0, T] \times [r_1, r_2] \times \mathbb{R}^2$. -/
theorem vlasov_abs_le_initial_sup {r₁ r₂ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 ≤ T)
    (hψext : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Ici 0 ×ˢ Icc r₁ r₂))
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) (p : Vec2) :
    |f t r p| ≤ initialVlasovSup r₁ r₂ f₀ := by
  have hbdd := bddAbove_initialVlasovSup hT hibvp.1.1 hibvp.2.2.1 hsupp₀
  by_cases hf0 : f t r p = 0
  · rw [hf0, abs_zero]
    exact initialVlasovSup_nonneg_of_bdd hr hbdd
  · obtain ⟨R, P, hchar, _, _, hconst⟩ :=
      exists_backward_characteristic_of_vlasov_ne_zero hr₁ hr hψext hibvp ht hr_mem hf0
    have h0 := hconst 0 (left_mem_Icc.mpr ht.1)
    rw [hibvp.2.2.1 (R 0) (hchar 0 (left_mem_Icc.mpr ht.1)).1 (P 0)] at h0
    rw [← h0, initialVlasovSup_apply]
    exact le_csSup hbdd ⟨(R 0, P 0), ⟨(hchar 0 (left_mem_Icc.mpr ht.1)).1, mem_univ _⟩, rfl⟩

/-- Non-negativity propagation along backward characteristics: if $f^0 \ge 0$ on
$[r_1, r_2] \times \mathbb{R}^2$, then $f(t, r, p) \ge 0$ for all
$(t, r, p) \in [0, T] \times [r_1, r_2] \times \mathbb{R}^2$. -/
theorem vlasov_nonneg_of_nonneg {r₁ r₂ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hψext : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ ψext q.1 q.2) (Ici 0 ×ˢ Icc r₁ r₂))
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hf₀_nn : ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f₀ r p)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) (p : Vec2) :
    0 ≤ f t r p := by
  by_cases hf0 : f t r p = 0
  · exact hf0.ge
  · obtain ⟨R, P, hchar, _, _, hconst⟩ :=
      exists_backward_characteristic_of_vlasov_ne_zero hr₁ hr hψext hibvp ht hr_mem hf0
    have h0 := hconst 0 (left_mem_Icc.mpr ht.1)
    rw [hibvp.2.2.1 (R 0) (hchar 0 (left_mem_Icc.mpr ht.1)).1 (P 0)] at h0
    rw [← h0]
    exact hf₀_nn (R 0) (hchar 0 (left_mem_Icc.mpr ht.1)).1 (P 0)

/-! ### 2. Spatial support confinement and repaired momentum support bound (Lemma 4.2) -/

private lemma totalFieldAmp_nonneg_of_bound {r₁ r₂ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ}
    {Er Eθ B : ℝ → ℝ → ℝ} (hr : r₁ < r₂)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t := by
  have h0 := (hEB t ht 0 (left_mem_Icc.mpr ht.1) r₁ (left_mem_Icc.mpr hr.le)).2
  rw [mul_zero, Real.exp_zero, mul_one] at h0
  exact (abs_nonneg _).trans h0

private lemma pointwise_support_and_momentum_bound {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hM₀ : 0 ≤ M₀)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) {p : Vec2}
    (hf_ne : f t r p ≠ 0) :
    r • radialUnit 0 ∈ confinementRegion r₁ r₂ δ δ₀ M₀ ψbase (fieldGrowthRate r₁ r₂ Eb t)
        (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) t ∧
      ‖p‖ ≤ M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
        Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) / fieldGrowthRate r₁ r₂ Eb t := by
  have hr : r₁ < r₂ := by linarith
  have hr₂ : 0 < r₂ := hr₁.trans hr
  obtain ⟨R, P, hchar, hRt, hPt, hconst⟩ :=
    exists_backward_characteristic_of_vlasov_ne_zero hr₁ hr hψext.2.1 hibvp ht hr_mem hf_ne
  have hf0_ne : f₀ (R 0) (P 0) ≠ 0 := by
    have h0 := hconst 0 (left_mem_Icc.mpr ht.1)
    rw [hibvp.2.2.1 (R 0) (hchar 0 (left_mem_Icc.mpr ht.1)).1 (P 0)] at h0
    exact h0 ▸ hf_ne
  obtain ⟨hR0_supp, hP0_supp⟩ := hsupp₀ (R 0) (P 0) hf0_ne
  have hCt := totalFieldAmp_nonneg_of_bound hr hEB ht
  have hC : 0 < fieldGrowthRate r₁ r₂ Eb t := fieldGrowthRate_pos hr₁ hr Eb ht.1
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hr_supp : r ∈ Icc (r₁ + δ₀) (r₂ - δ₀) := hRt ▸ hR0_supp
    have hp_supp : ‖p‖ ≤ M₀ := hPt ▸ hP0_supp
    have hr_pos : 0 < r := hr₁.trans_le hr_mem.1
    have hnorm_rad : ‖r • radialUnit 0‖ = r := by
      rw [norm_smul, norm_radialUnit, mul_one, Real.norm_of_nonneg hr_pos.le]
    have hsup_nn : 0 ≤ supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) :=
      supNormIcc_nonneg (by linarith)
    have hK_nn : 0 ≤ confinementConstK r₁ r₂ M₀ (fieldGrowthRate r₁ r₂ Eb 0)
        (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb 0) := by
      rw [confinementConstK_apply, medianRadius_apply]
      have : 0 ≤ 2 * r₂ - r₁ := by linarith
      have : 0 ≤ r₁ + r₂ := by positivity
      positivity
    have hψ_le : |ψbase r| ≤ confinementThreshold r₁ r₂ δ₀ M₀ ψbase
        (fieldGrowthRate r₁ r₂ Eb 0) (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb 0) 0 := by
      rw [confinementThreshold_apply, mul_zero, Real.exp_zero, mul_one]
      have h1 : |ψbase r| ≤ supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) :=
        le_supNormIcc_of_continuousOn
          (hψext.1.1.continuousOn.mono (Icc_subset_Ioo (by linarith) (by linarith))) hr_supp
      have h2 : supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) ≤
          (r₂ / r₁) * supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) :=
        le_mul_of_one_le_left hsup_nn ((one_le_div hr₁).mpr hr.le)
      have h3 : 0 ≤ confinementConstK r₁ r₂ M₀ (fieldGrowthRate r₁ r₂ Eb 0)
          (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb 0) / r₁ := by positivity
      linarith
    refine ⟨?_, ?_⟩
    · rw [mem_confinementRegion_iff, mem_annulus_iff, hnorm_rad]
      exact ⟨⟨by linarith [hr_supp.1], by linarith [hr_supp.2]⟩,
        ⟨by linarith [hr_supp.1], by linarith [hr_supp.2]⟩, hψ_le⟩
    · have htail : 0 ≤ 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb 0 *
          Real.exp (fieldGrowthRate r₁ r₂ Eb 0 * 0) / fieldGrowthRate r₁ r₂ Eb 0 := by positivity
      linarith
  · have hmax := hibvp.2.1
    have hdt_eq : ∀ {τ s : ℝ}, τ ∈ Icc 0 t → s ∈ Icc r₁ r₂ →
        ∀ {g : ℝ → ℝ → ℝ}, ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) →
        derivWithin (fun u ↦ g u s) (Icc 0 t) τ = derivWithin (fun u ↦ g u s) (Icc 0 T) τ :=
      fun {τ s} hτ hs {g} hg ↦ by
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
        have hslice : ContDiffOn ℝ 1 (fun u ↦ g u s) (Icc 0 T) :=
          hg.comp (contDiffOn_id.prodMk contDiffOn_const) fun u hu ↦ ⟨hu, hs⟩
        have hdT : HasDerivWithinAt (fun u ↦ g u s) (derivWithin (fun u ↦ g u s) (Icc 0 T) τ)
            (Icc 0 T) τ :=
          (hslice.differentiableOn one_ne_zero τ hτT).hasDerivWithinAt
        exact (hdT.mono (Icc_subset_Icc_right ht.2)).derivWithin (uniqueDiffOn_Icc ht_pos τ hτ)
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hprod : Icc 0 t ×ˢ Icc r₁ r₂ ⊆ Icc 0 T ×ˢ Icc r₁ r₂ := Set.prod_mono hsub Subset.rfl
    have hmax_t : IsMaxwellSolutionOn r₁ r₂ t f Er Eθ B :=
      ⟨hmax.1.mono hprod, hmax.2.1.mono hprod, hmax.2.2.1.mono hprod,
        fun τ hτ s hs ↦ hmax.2.2.2.1 τ (hsub hτ) s hs,
        fun τ hτ s hs ↦ by rw [hdt_eq hτ hs hmax.1]; exact hmax.2.2.2.2.1 τ (hsub hτ) s hs,
        fun τ hτ s hs ↦ by rw [hdt_eq hτ hs hmax.2.1]; exact hmax.2.2.2.2.2.1 τ (hsub hτ) s hs,
        fun τ hτ s hs ↦ by rw [hdt_eq hτ hs hmax.2.2.1]; exact hmax.2.2.2.2.2.2 τ (hsub hτ) s hs⟩
    have hconf := magnetic_confinement_truncated hr₁ hδ hδ₀ hδ₀_lt ht.1 hM₀ hmax_t
      (fun s hs τ hτ y hy ↦ hEB s ⟨hs.1, hs.2.trans ht.2⟩ τ hτ y hy)
      hψext hchar hR0_supp hP0_supp t (right_mem_Icc.mpr ht.1) 0
    have hp_bd := characteristic_momentum_bound_four ht.1 hC hCt hchar
      (fun τ hτ ↦ (hEB t ht τ hτ (R τ) (hchar τ hτ).1).1) t (right_mem_Icc.mpr ht.1)
    rw [hRt] at hconf
    rw [hPt] at hp_bd
    exact ⟨hconf.2.2.1, hp_bd.trans (add_le_add_left hP0_supp _)⟩

/-- Confinement of the spatial support $\mathrm{supp}_x(f)(t) \subseteq U_{\delta_0}(t)$ and
vanishing of $f(t, r_1, p) = f(t, r_2, p) = 0$ on $\partial\Omega$ for every $t \in [0, T]$ under a
truncated external magnetic potential. -/
theorem confined_support_of_ibvp {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hM₀ : 0 ≤ M₀)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    spatialSupport r₁ r₂ f t ⊆
        confinementRegion r₁ r₂ δ δ₀ M₀ ψbase (fieldGrowthRate r₁ r₂ Eb t)
          (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) t ∧
      ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0 := by
  have hr : r₁ < r₂ := by linarith
  refine ⟨fun x hx ↦ ?_, fun p ↦ ⟨?_, ?_⟩⟩
  · rw [mem_spatialSupport_iff] at hx
    obtain ⟨hx_ann, p, hp_ne⟩ := hx
    have hx_Icc : ‖x‖ ∈ Icc r₁ r₂ := ⟨hx_ann.1.le, hx_ann.2.le⟩
    have hx_pos : 0 < ‖x‖ := hr₁.trans_le hx_Icc.1
    have hconf := (pointwise_support_and_momentum_bound hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp
      hsupp₀ ht hx_Icc hp_ne).1
    rw [mem_confinementRegion_iff, norm_smul, norm_radialUnit, mul_one,
      Real.norm_of_nonneg hx_pos.le] at hconf
    rw [mem_confinementRegion_iff]
    exact ⟨hx_ann, hconf.2.1, hconf.2.2⟩
  · by_contra hne
    have hconf := (pointwise_support_and_momentum_bound hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp
      hsupp₀ ht (left_mem_Icc.mpr hr.le) hne).1
    rw [mem_confinementRegion_iff, norm_smul, norm_radialUnit, mul_one,
      Real.norm_of_nonneg hr₁.le] at hconf
    linarith [hconf.2.1.1]
  · by_contra hne
    have hr₂ : 0 < r₂ := hr₁.trans hr
    have hconf := (pointwise_support_and_momentum_bound hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp
      hsupp₀ ht (right_mem_Icc.mpr hr.le) hne).1
    rw [mem_confinementRegion_iff, norm_smul, norm_radialUnit, mul_one,
      Real.norm_of_nonneg hr₂.le] at hconf
    linarith [hconf.2.1.2]

/-- Repaired Lemma 4.2 (`\label{momsupp}`): for a classical Vlasov–Maxwell IBVP solution with
compact initial support and truncated external confining magnetic potential, the momentum-support
radius $M(t)$ satisfies $M(t) \le M_0 + 4\bar{C}(t) e^{C(t) t} / C(t)$, where
$\bar{C}(t) = E_{r,\max} + \tilde{C}(t)$ (`totalFieldAmp`) bounds both $\vec{E}$ and $B$. -/
theorem momentumSupportRadius_le {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hM₀ : 0 ≤ M₀)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    momentumSupportRadius r₁ r₂ f t ≤
      M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
        Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) / fieldGrowthRate r₁ r₂ Eb t := by
  have hr : r₁ < r₂ := by linarith
  have hCt := totalFieldAmp_nonneg_of_bound hr hEB ht
  have hC : 0 < fieldGrowthRate r₁ r₂ Eb t := fieldGrowthRate_pos hr₁ hr Eb ht.1
  let Rp : ℝ := M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
    Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) / fieldGrowthRate r₁ r₂ Eb t
  have hRp_nn : 0 ≤ Rp := by dsimp only [Rp]; positivity
  rw [momentumSupportRadius_apply]
  rcases (norm '' momentumSupport r₁ r₂ f t).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
    exact hRp_nn
  · refine csSup_le hne ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_momentumSupport_iff] at hp
    obtain ⟨r, hr_mem, hf_ne⟩ := hp
    exact (pointwise_support_and_momentum_bound hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp
      hsupp₀ ht hr_mem hf_ne).2

/-! ### 3. Repaired $L^\infty$ bounds on the charge and current densities (Corollary 4.3) -/

/-- Repaired Corollary 4.3 (`\label{rhojbound}`): $L^\infty$ bounds on the macroscopic charge
density $\rho(t, r)$ and current vector $\vec{j}(t, r)$ in terms of $\|f^0\|_{L^\infty}$ and the
repaired momentum-support bound $M_0 + 4\bar{C}(t) e^{C(t) t} / C(t)$. -/
theorem chargeDensity_and_current_le {r₁ r₂ δ δ₀ M₀ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb ψext : ℝ → ℝ → ℝ} {ψbase : ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hδ₀_lt : δ₀ < (r₂ - r₁) / 2)
    (hM₀ : 0 ≤ M₀)
    (hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ))
    (hψext : IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext) f Er Eθ B)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    {t r : ℝ} (ht : t ∈ Icc 0 T) (hr_mem : r ∈ Icc r₁ r₂) :
    let Rp : ℝ := M₀ + 4 * totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
      Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) / fieldGrowthRate r₁ r₂ Eb t
    |chargeDensity f t r| ≤ Real.pi * initialVlasovSup r₁ r₂ f₀ * Rp ^ 2 ∧
      ‖currentVec f t r‖ ≤ Real.pi * initialVlasovSup r₁ r₂ f₀ * Rp ^ 2 := by
  intro Rp
  have hr : r₁ < r₂ := by linarith
  have hCt := totalFieldAmp_nonneg_of_bound hr hEB ht
  have hC : 0 < fieldGrowthRate r₁ r₂ Eb t := fieldGrowthRate_pos hr₁ hr Eb ht.1
  have hRp_nn : 0 ≤ Rp := by dsimp only [Rp]; positivity
  have hf_zero_outside : ∀ p ∉ closedBall (0 : Vec2) Rp, f t r p = 0 := by
    intro p hp_out
    by_contra hf_ne
    have hle := (pointwise_support_and_momentum_bound hr₁ hδ hδ₀ hδ₀_lt hM₀ hEB hψext hibvp
      hsupp₀ ht hr_mem hf_ne).2
    apply hp_out
    simpa only [mem_closedBall, dist_zero_right] using hle
  have hf_sup : ∀ p : Vec2, |f t r p| ≤ initialVlasovSup r₁ r₂ f₀ := fun p ↦
    vlasov_abs_le_initial_sup hr₁ hr (ht.1.trans ht.2) hψext.2.1 hibvp hsupp₀ ht hr_mem p
  have hvol : volume.real (closedBall (0 : Vec2) Rp) = Real.pi * Rp ^ 2 := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two (0 : Vec2) Rp,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hRp_nn,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  refine ⟨?_, ?_⟩
  · rw [chargeDensity_apply, ← Real.norm_eq_abs,
      ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hf_zero_outside]
    have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (s := closedBall (0 : Vec2) Rp)
      (measure_closedBall_lt_top (μ := volume) (x := (0 : Vec2)) (r := Rp))
      (fun p _ ↦ show ‖f t r p‖ ≤ initialVlasovSup r₁ r₂ f₀ by
        rw [Real.norm_eq_abs]; exact hf_sup p)
    rw [hvol] at hbd
    linarith
  · let velVec : Vec2 → Vec2 := fun p ↦ MeasureTheory.relativisticVelocity p
    have hvel_cont : Continuous velVec := by
      have hγ_cont : Continuous (fun p : Vec2 ↦ MeasureTheory.lorentzFactor p) :=
        (continuous_const.add (continuous_norm.pow 2)).sqrt
      have heq : velVec = fun p : Vec2 ↦ (MeasureTheory.lorentzFactor p)⁻¹ • p := by
        ext p i
        simp [velVec, MeasureTheory.relativisticVelocity_def]
      rw [heq]
      exact (hγ_cont.inv₀ (fun p ↦ (MeasureTheory.lorentzFactor_pos p).ne')).smul continuous_id
    have hvel_le : ∀ p : Vec2, ‖velVec p‖ ≤ 1 := fun p ↦
      (MeasureTheory.norm_relativisticVelocity_lt_one p).le
    have hf_cont : Continuous (fun p : Vec2 ↦ f t r p) :=
      continuousOn_univ.mp
        (hibvp.1.1.continuousOn.comp
          (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
          fun p _ ↦ ⟨ht, hr_mem, mem_univ _⟩)
    have hprod_cont : Continuous (fun p : Vec2 ↦ f t r p • velVec p) := hf_cont.smul hvel_cont
    have hprod_zero_outside : ∀ p ∉ closedBall (0 : Vec2) Rp, f t r p • velVec p = 0 :=
      fun p hp ↦ by rw [hf_zero_outside p hp, zero_smul]
    have hprod_int : Integrable (fun p : Vec2 ↦ f t r p • velVec p) := by
      have hsupp_sub : Function.support (fun p : Vec2 ↦ f t r p • velVec p) ⊆
          closedBall (0 : Vec2) Rp := fun p hp ↦ by
        by_contra hnot
        exact hp (hprod_zero_outside p hnot)
      exact (integrableOn_iff_integrable_of_support_subset hsupp_sub).mp
        (hprod_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec2) Rp))
    have hcur_eq : currentVec f t r = ∫ p : Vec2, f t r p • velVec p := by
      ext i
      fin_cases i
      · change (vec2 (radialCurrent f t r) (angularCurrent f t r)) 0 =
          (∫ p : Vec2, f t r p • velVec p) 0
        rw [vec2_zero_apply, radialCurrent_apply]
        have hproj := ContinuousLinearMap.integral_comp_comm
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) hprod_int
        have hint_eq : (∫ p : Vec2, relVelR p * f t r p) =
            ∫ p : Vec2, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (f t r p • velVec p) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
            change relVelR p * f t r p = (f t r p • velVec p) 0
            rw [relVelR_apply]
            dsimp only [velVec]
            rw [MeasureTheory.relativisticVelocity_def, PiLp.smul_apply, PiLp.smul_apply,
              smul_eq_mul, smul_eq_mul]
            ring)
        exact hint_eq.trans hproj
      · change (vec2 (radialCurrent f t r) (angularCurrent f t r)) 1 =
          (∫ p : Vec2, f t r p • velVec p) 1
        rw [vec2_one_apply, angularCurrent_apply]
        have hproj := ContinuousLinearMap.integral_comp_comm
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) hprod_int
        have hint_eq : (∫ p : Vec2, relVelTheta p * f t r p) =
            ∫ p : Vec2, (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (f t r p • velVec p) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
            change relVelTheta p * f t r p = (f t r p • velVec p) 1
            rw [relVelTheta_apply]
            dsimp only [velVec]
            rw [MeasureTheory.relativisticVelocity_def, PiLp.smul_apply, PiLp.smul_apply,
              smul_eq_mul, smul_eq_mul]
            ring)
        exact hint_eq.trans hproj
    rw [hcur_eq,
      ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hprod_zero_outside]
    have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (s := closedBall (0 : Vec2) Rp)
      (measure_closedBall_lt_top (μ := volume) (x := (0 : Vec2)) (r := Rp))
      (fun p _ ↦ show ‖f t r p • velVec p‖ ≤ initialVlasovSup r₁ r₂ f₀ by
        rw [norm_smul, Real.norm_eq_abs]
        calc |f t r p| * ‖velVec p‖ ≤ |f t r p| * 1 :=
              mul_le_mul_of_nonneg_left (hvel_le p) (abs_nonneg _)
          _ = |f t r p| := mul_one _
          _ ≤ initialVlasovSup r₁ r₂ f₀ := hf_sup p)
    rw [hvol] at hbd
    linarith

/-! ### 4. Errata Item 3 counterexample: necessity of $\bar{C}(t) = E_{r,\max} + \tilde{C}(t)$ -/

/-- Counterexample showing that Lemma 4.2 (`\label{momsupp}`) fails if the adjusted pre-exponential
amplitude $\bar{C}(t) = E_{r,\max} + \tilde{C}(t)$ (`totalFieldAmp`) is replaced by the
unadjusted field amplitude $\tilde{C}(t)$ (`fieldGrowthAmp`): even for vacuum data
$(f^0, E_\theta^0, B^0, E_\theta^b) = (0, 0, 0, 0)$ with nonzero radial charge parameter
$\lambda = 10^{-3}$, a characteristic starting in the initial support attains momentum norm
strictly larger than $M_0 + 4\tilde{C}(s) e^{C(s) s} / C(s)$ at $s = 1/8$. -/
theorem exists_counterexample_lemma4_2_unadjusted_amp :
    ∃ (r₁ r₂ δ δ₀ M₀ lam T : ℝ) (f₀ : ℝ → Vec2 → ℝ) (Eθ₀ B₀ : ℝ → ℝ)
      (Eb ψext : ℝ → ℝ → ℝ) (ψbase : ℝ → ℝ) (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ)
      (r₀ : ℝ) (p₀ : Vec2) (R : ℝ → ℝ) (P : ℝ → Vec2) (s : ℝ),
      0 < r₁ ∧ 0 < δ ∧ δ < δ₀ ∧ δ₀ < (r₂ - r₁) / 2 ∧ 0 < T ∧ 0 < M₀ ∧
      IsExternalPotential r₁ r₂ δ δ₀ M₀ lam f₀ Eθ₀ B₀ Eb ψbase ψext ∧
      IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb (externalMagField r₁ r₂ ψext) f Er Eθ B ∧
      HasInitialSupport r₁ r₂ δ₀ M₀ f₀ ∧
      r₀ ∈ Icc (r₁ + δ₀) (r₂ - δ₀) ∧ ‖p₀‖ ≤ M₀ ∧
      IsCharacteristicOn r₁ r₂ 0 T Er Eθ
        (fun τ r ↦ B τ r + externalMagField r₁ r₂ ψext τ r) R P ∧
      R 0 = r₀ ∧ P 0 = p₀ ∧ s ∈ Icc 0 T ∧
      M₀ + 4 * fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s *
          Real.exp (fieldGrowthRate r₁ r₂ Eb s * s) / fieldGrowthRate r₁ r₂ Eb s < ‖P s‖ := by
  let r₁ : ℝ := 1
  let r₂ : ℝ := 2
  let δ : ℝ := 1 / 4
  let δ₀ : ℝ := 3 / 8
  let M₀ : ℝ := 1
  let lam : ℝ := 1 / 1000
  let T : ℝ := 1
  let f₀ : ℝ → Vec2 → ℝ := fun _ _ ↦ 0
  let Eθ₀ : ℝ → ℝ := fun _ ↦ 0
  let B₀ : ℝ → ℝ := fun _ ↦ 0
  let Eb : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let f : ℝ → ℝ → Vec2 → ℝ := fun _ _ _ ↦ 0
  let Er : ℝ → ℝ → ℝ := fun _ r ↦ (1 / r) * (1 / 1000)
  let Eθ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let ψcsc : ℝ → ℝ := shiftedCscBasePotential 1 2 (1 / 4)
  let ψbase : ℝ → ℝ := fun r ↦
    (1 - Real.smoothTransition (16 * (r - 41 / 32))) * ψcsc r +
      Real.smoothTransition (16 * (r - 53 / 32)) * ψcsc r
  have hψcsc : IsBasePotential 1 2 (1 / 4) ψcsc :=
    isBasePotential_shiftedCscBasePotential (r₁ := 1) (r₂ := 2) (δ := 1 / 4) (by norm_num)
  have hψbase : IsBasePotential 1 2 (1 / 4) ψbase := by
    refine ⟨?_, ?_, ?_⟩
    · have hst1 : ContDiffOn ℝ 2 (fun r : ℝ ↦ 1 - Real.smoothTransition (16 * (r - 41 / 32)))
          (Ioo (1 + 1 / 4) (2 - 1 / 4)) :=
        contDiffOn_const.sub ((Real.smoothTransition.contDiff (n := 2)).comp_contDiffOn
          (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)))
      have hst2 : ContDiffOn ℝ 2 (fun r : ℝ ↦ Real.smoothTransition (16 * (r - 53 / 32)))
          (Ioo (1 + 1 / 4) (2 - 1 / 4)) :=
        (Real.smoothTransition.contDiff (n := 2)).comp_contDiffOn
          (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
      exact (hst1.mul hψcsc.1).add (hst2.mul hψcsc.1)
    · have hev : (fun r ↦ |ψbase r|) =ᶠ[𝓝[>] (1 + 1 / 4)] (fun r ↦ |ψcsc r|) := by
        have hlt : Iio (41 / 32 : ℝ) ∈ 𝓝[>] (1 + 1 / 4 : ℝ) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
        exact Filter.Eventually.mono hlt fun r (hr : r < 41 / 32) ↦ by
          dsimp only [ψbase]
          rw [Real.smoothTransition.zero_of_nonpos (by linarith),
            Real.smoothTransition.zero_of_nonpos (by linarith)]
          ring_nf
      exact hψcsc.2.1.congr' hev.symm
    · have hev : (fun r ↦ |ψbase r|) =ᶠ[𝓝[<] (2 - 1 / 4)] (fun r ↦ |ψcsc r|) := by
        have hgt : Ioi (55 / 32 : ℝ) ∈ 𝓝[<] (2 - 1 / 4 : ℝ) :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
        exact Filter.Eventually.mono hgt fun r (hr : 55 / 32 < r) ↦ by
          dsimp only [ψbase]
          rw [Real.smoothTransition.one_of_one_le (by linarith),
            Real.smoothTransition.one_of_one_le (by linarith)]
          ring_nf
      exact hψcsc.2.2.congr' hev.symm
  obtain ⟨ψext, hψext⟩ := exists_smooth_externalPotential
    (r₁ := r₁) (r₂ := r₂) (δ := δ) (δ₀ := δ₀) (M₀ := M₀)
    (by dsimp only [r₁]; norm_num) (by dsimp only [δ]; norm_num)
    (by dsimp only [δ, δ₀]; norm_num) (by dsimp only [δ₀, r₁, r₂]; norm_num)
    (by dsimp only [M₀]; norm_num) (lam := lam)
    f₀ Eθ₀ B₀ Eb ⟨continuousOn_const, continuousOn_const⟩ hψbase
  have hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb
      (externalMagField r₁ r₂ ψext) f Er Eθ B := by
    refine ⟨⟨contDiffOn_const, fun t _ r _ p ↦ ?_⟩,
      ⟨?_, contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_⟩,
      fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_,
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    · simp [f]
    · have hinv : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (1 : ℝ) / q.2) (Icc 0 T ×ˢ Icc r₁ r₂) :=
        contDiffOn_const.div contDiffOn_snd fun q hq ↦ by dsimp only [r₁] at hq; linarith [hq.2.1]
      exact hinv.mul contDiffOn_const
    · intro t _ r hr_mem
      have hconst : EqOn (fun s ↦ s * Er t s) (fun _ ↦ (1 : ℝ) / 1000) (Icc r₁ r₂) :=
        fun s hs ↦ by
          have hs_pos : 0 < s := by dsimp only [r₁] at hs; linarith [hs.1]
          dsimp only [Er]
          field_simp [hs_pos.ne']
      simp [derivWithin_congr hconst (hconst hr_mem), chargeDensity_apply, f]
    · intro t _ r _
      simp [Er, radialCurrent_apply, f]
    · intro t _ r _
      simp [angularCurrent_apply, f, Eθ, B]
    · intro t _ r _
      have hzero : (fun s ↦ s * Eθ t s) = fun _ ↦ (0 : ℝ) := by ext s; simp [Eθ]
      simp [hzero, B]
    · dsimp only [Er, r₁, lam]
      norm_num
  have hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀ := fun _ _ hne ↦ False.elim (hne rfl)
  have hEB : ∀ s ∈ Icc 0 T, ∀ τ ∈ Icc 0 s, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er τ r ^ 2 + Eθ τ r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) ∧
      |B τ r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) := by
    intro s hs τ hτ r hr_mem
    have hr_ge1 : (1 : ℝ) ≤ r := hr_mem.1
    have hEr_nonneg : 0 ≤ (1 / r) * (1 / 1000) := by positivity
    have hEr_le : (1 / r) * (1 / 1000) ≤ 1 / 1000 := by
      have : 1 / r ≤ 1 := (div_le_one (by linarith)).mpr hr_ge1
      linarith
    have htot_ge : 1 / 1000 ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s := by
      rw [totalFieldAmp_apply, fieldGrowthAmp_apply, radialFieldBound_apply, radialMassL1_apply,
        radialEnergyL1_apply]
      have hmass : (∫ y in r₁..r₂, ∫ p : Vec2, y * |f₀ y p|) = 0 := by simp [f₀]
      have henerg : (∫ y in r₁..r₂, ∫ p : Vec2,
          y * MeasureTheory.lorentzFactor p * |f₀ y p|) = 0 := by
        simp [f₀]
      have hsupE : supNormIcc Eθ₀ r₁ r₂ = 0 := by
        have h_eq : ((fun x ↦ |Eθ₀ x|) '' Icc r₁ r₂) = {0} := by
          ext y
          simp only [mem_image, mem_Icc, Eθ₀, abs_zero, mem_singleton_iff]
          exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨1, ⟨by norm_num, by norm_num⟩, hy.symm⟩⟩
        rw [supNormIcc_apply, h_eq, csSup_singleton]
      have hsupB : supNormIcc B₀ r₁ r₂ = 0 := by
        have h_eq : ((fun x ↦ |B₀ x|) '' Icc r₁ r₂) = {0} := by
          ext y
          simp only [mem_image, mem_Icc, B₀, abs_zero, mem_singleton_iff]
          exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨1, ⟨by norm_num, by norm_num⟩, hy.symm⟩⟩
        rw [supNormIcc_apply, h_eq, csSup_singleton]
      have hbn : boundarySupNorm r₁ r₂ Eb s = 0 := by
        simp [Eb, (nonempty_Icc.mpr hs.1).image_const]
      simp only [hmass, henerg, hsupE, hsupB, hbn]
      dsimp only [lam, r₁, r₂]
      norm_num
    have hC_pos : 0 < fieldGrowthRate r₁ r₂ Eb s :=
      fieldGrowthRate_pos (by norm_num) (by norm_num) Eb hs.1
    have hexp_ge1 : 1 ≤ Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) :=
      Real.one_le_exp (mul_nonneg hC_pos.le hτ.1)
    have hprod_ge : 1 / 1000 ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) := by
      calc (1 : ℝ) / 1000 = (1 / 1000) * 1 := (mul_one _).symm
        _ ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (fieldGrowthRate r₁ r₂ Eb s * τ) :=
            mul_le_mul htot_ge hexp_ge1 zero_le_one (by linarith)
    refine ⟨?_, ?_⟩
    · dsimp only [Er, Eθ]
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hEr_nonneg]
      exact hEr_le.trans hprod_ge
    · dsimp only [B]
      rw [abs_zero]
      linarith
  let r₀ : ℝ := 3 / 2
  let p₀ : Vec2 := vec2 1 0
  have hr₀_mem : r₀ ∈ Icc (r₁ + δ₀) (r₂ - δ₀) := by
    dsimp only [r₀, r₁, r₂, δ₀]
    constructor <;> norm_num
  have hp₀_norm : ‖p₀‖ ≤ M₀ := by
    have : ‖p₀‖ = 1 := by
      rw [norm_vec2]
      norm_num
    rw [this]
  obtain ⟨R, P, hchar, hR0, hP0, _, _⟩ := exists_unique_confined_characteristic
    (by dsimp only [r₁]; norm_num : (0 : ℝ) < r₁)
    (by dsimp only [δ]; norm_num : 0 < δ)
    (by dsimp only [δ, δ₀]; norm_num : δ < δ₀)
    (by dsimp only [δ₀, r₁, r₂]; norm_num : δ₀ < (r₂ - r₁) / 2)
    (by dsimp only [T]; norm_num : 0 < T)
    (by dsimp only [M₀]; norm_num : 0 ≤ M₀)
    hibvp.2.1 hψext hEB hr₀_mem hp₀_norm
  let s : ℝ := 1 / 8
  have hs_mem : s ∈ Icc 0 T := by dsimp only [s, T]; constructor <;> norm_num
  have hsub_s : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs_mem.2
  have hchar_s := hchar.mono hsub_s
  have hR_Icc : ∀ τ ∈ Icc 0 s, R τ ∈ Icc (11 / 8) (13 / 8) := fun τ hτ ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc 0 s) (C := 1)
      (fun u hu ↦ (hchar_s u hu).2.1)
      (fun u _ ↦ by rw [Real.norm_eq_abs]; exact abs_relVelR_le_one (P u))
      (convex_Icc 0 s) (left_mem_Icc.mpr hs_mem.1) hτ
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hτ.1, one_mul, hR0] at hmv
    have hab := abs_le.mp hmv
    dsimp only [r₀, s] at hab hτ
    exact ⟨by linarith [hab.1, hτ.2], by linarith [hab.2, hτ.2]⟩
  have hBext_zero : ∀ τ ∈ Icc 0 s, externalMagField r₁ r₂ ψext τ (R τ) = 0 := fun τ hτ ↦ by
    have hR_rng := hR_Icc τ hτ
    have hτ_nn : 0 ≤ τ := hτ.1
    have hψ_flat : EqOn (fun r ↦ r * ψext τ r) (fun _ ↦ (0 : ℝ)) (Ioo (43 / 32) (53 / 32)) := by
      intro r hr_oo
      have hψb_zero : ψbase r = 0 := by
        dsimp only [ψbase]
        rw [Real.smoothTransition.one_of_one_le (by linarith [hr_oo.1]),
          Real.smoothTransition.zero_of_nonpos (by linarith [hr_oo.2])]
        ring
      have hthr_nn : 0 ≤ confinementThreshold r₁ r₂ δ₀ M₀ ψbase (fieldGrowthRate r₁ r₂ Eb τ)
          (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb τ) τ := by
        rw [confinementThreshold_apply]
        have : 0 ≤ supNormIcc ψbase (r₁ + δ₀) (r₂ - δ₀) := supNormIcc_nonneg (by norm_num)
        have hC_pos : 0 < fieldGrowthRate r₁ r₂ Eb τ :=
          fieldGrowthRate_pos (by norm_num) (by norm_num) Eb hτ_nn
        have hCt_nn : 0 ≤ totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb τ := by
          have h0 := (hEB τ (hsub_s hτ) 0 (left_mem_Icc.mpr hτ_nn) r₁
            (left_mem_Icc.mpr (by norm_num))).2
          rw [mul_zero, Real.exp_zero, mul_one] at h0
          exact (abs_nonneg _).trans h0
        have : 0 ≤ confinementConstK r₁ r₂ M₀ (fieldGrowthRate r₁ r₂ Eb τ)
            (totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb τ) := by
          rw [confinementConstK_apply, medianRadius_apply]
          dsimp only [r₁, r₂, M₀]
          positivity
        dsimp only [r₁, r₂]
        positivity
      have hext_eq := (hψext.2.2 τ hτ_nn r
        ⟨by dsimp only [r₁, δ]; linarith [hr_oo.1], by dsimp only [r₂, δ]; linarith [hr_oo.2]⟩
        (by rw [hψb_zero, abs_zero]; exact hthr_nn)).1
      dsimp only
      rw [hext_eq, hψb_zero, mul_zero]
    have hopen : Ioo (43 / 32 : ℝ) (53 / 32) ∈ 𝓝 (R τ) :=
      Ioo_mem_nhds (by linarith [hR_rng.1]) (by linarith [hR_rng.2])
    have hd_within : derivWithin (fun r ↦ r * ψext τ r) (Icc r₁ r₂) (R τ) =
        derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc r₁ r₂) (R τ) :=
      (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds hopen) hψ_flat).derivWithin_eq
        (hψ_flat ⟨by linarith [hR_rng.1], by linarith [hR_rng.2]⟩)
    rw [externalMagField_apply, hd_within]
    simp
  have hP0_deriv : ∀ u ∈ Icc 0 s, HasDerivWithinAt (fun v ↦ P v 0)
      ((1 / R u) * (1 / 1000) + (P u 1) ^ 2 / (R u * MeasureTheory.lorentzFactor (P u)))
      (Icc 0 s) u := fun u hu ↦ by
    have hd0 : HasDerivWithinAt (fun v ↦ P v 0)
        (radialForce (Er u (R u)) (B u (R u) + externalMagField r₁ r₂ ψext u (R u))
          (R u) (P u)) (Icc 0 s) u := by
      change HasDerivWithinAt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ P)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
          (vec2 (radialForce (Er u (R u)) (B u (R u) + externalMagField r₁ r₂ ψext u (R u))
            (R u) (P u))
            (angularForce (Eθ u (R u)) (B u (R u) + externalMagField r₁ r₂ ψext u (R u))
              (R u) (P u)))) (Icc 0 s) u
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt u
        (hchar_s u hu).2.2
    rw [radialForce_eq_div_lorentzFactor, hBext_zero u hu] at hd0
    dsimp only [Er, B] at hd0
    simpa only [add_zero, relVelTheta_apply, mul_zero] using hd0
  have hP0_cont : ContinuousOn (fun u ↦ P u 0) (Icc 0 s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hchar_s.continuousOn_P
  have hP1_cont : ContinuousOn (fun u ↦ P u 1) (Icc 0 s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hchar_s.continuousOn_P
  have hγ_cont : ContinuousOn (fun u ↦ MeasureTheory.lorentzFactor (P u)) (Icc 0 s) :=
    (continuous_const.add (continuous_norm.pow 2)).sqrt.comp_continuousOn hchar_s.continuousOn_P
  have hP0_ge : ∀ τ ∈ Icc 0 s, 1 ≤ P τ 0 := fun τ hτ ↦ by
    have hg'_cont : ContinuousOn (fun u ↦ (1 / R u) * (1 / 1000) +
        (P u 1) ^ 2 / (R u * MeasureTheory.lorentzFactor (P u))) (Icc 0 s) := by
      have hR_ne : ∀ u ∈ Icc 0 s, R u ≠ 0 := fun u hu ↦ by linarith [(hR_Icc u hu).1]
      have hden_ne : ∀ u ∈ Icc 0 s, R u * MeasureTheory.lorentzFactor (P u) ≠ 0 := fun u hu ↦
        mul_ne_zero (hR_ne u hu) (MeasureTheory.lorentzFactor_pos (P u)).ne'
      exact ((continuousOn_const.div hchar_s.continuousOn_R hR_ne).mul continuousOn_const).add
        ((hP1_cont.pow 2).div (hchar_s.continuousOn_R.mul hγ_cont) hden_ne)
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc_mb
      (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
      (fun u hu ↦ (hP0_deriv u ⟨hu.1, hu.2.trans hτ.2⟩).mono (Icc_subset_Icc_right hτ.2))
      (hg'_cont.mono (Icc_subset_Icc_right hτ.2))
    have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..τ, ((1 / R u) * (1 / 1000) +
        (P u 1) ^ 2 / (R u * MeasureTheory.lorentzFactor (P u))) :=
      intervalIntegral.integral_nonneg hτ.1 fun u hu ↦ by
        have hR_pos : 0 < R u := by linarith [(hR_Icc u ⟨hu.1, hu.2.trans hτ.2⟩).1]
        have hγ_pos : 0 < MeasureTheory.lorentzFactor (P u) := MeasureTheory.lorentzFactor_pos (P u)
        positivity
    have hP00 : P 0 0 = 1 := by rw [hP0]; dsimp only [p₀]; exact vec2_zero_apply 1 0
    linarith
  have hP1_eq : ∀ τ ∈ Icc 0 s, P τ 1 = 0 := fun τ hτ ↦ by
    have hd_sq : ∀ u ∈ Icc 0 s, HasDerivWithinAt (fun v ↦ (P v 1) ^ 2)
        (-2 * (P u 0 / (R u * MeasureTheory.lorentzFactor (P u))) * (P u 1) ^ 2)
        (Icc 0 s) u := fun u hu ↦ by
      have hd1 : HasDerivWithinAt (fun v ↦ P v 1)
          (angularForce (Eθ u (R u)) (B u (R u) + externalMagField r₁ r₂ ψext u (R u))
            (R u) (P u)) (Icc 0 s) u := by
        change HasDerivWithinAt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ P)
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
            (vec2 (radialForce (Er u (R u)) (B u (R u) + externalMagField r₁ r₂ ψext u (R u))
              (R u) (P u))
              (angularForce (Eθ u (R u)) (B u (R u) + externalMagField r₁ r₂ ψext u (R u))
                (R u) (P u)))) (Icc 0 s) u
        exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt u
          (hchar_s u hu).2.2
      rw [angularForce_eq_div_lorentzFactor, hBext_zero u hu] at hd1
      dsimp only [Eθ, B] at hd1
      simp only [add_zero, relVelR_apply, mul_zero, zero_sub] at hd1
      have hsq := hd1.pow 2
      convert hsq using 1
      ring
    have hg'_cont : ContinuousOn (fun u ↦
        -2 * (P u 0 / (R u * MeasureTheory.lorentzFactor (P u))) * (P u 1) ^ 2) (Icc 0 s) := by
      have hden_ne : ∀ u ∈ Icc 0 s, R u * MeasureTheory.lorentzFactor (P u) ≠ 0 := fun u hu ↦
        mul_ne_zero (by linarith [(hR_Icc u hu).1]) (MeasureTheory.lorentzFactor_pos (P u)).ne'
      exact (continuousOn_const.mul
        (hP0_cont.div (hchar_s.continuousOn_R.mul hγ_cont) hden_ne)).mul (hP1_cont.pow 2)
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc_mb
      (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1)
      (fun u hu ↦ (hd_sq u ⟨hu.1, hu.2.trans hτ.2⟩).mono (Icc_subset_Icc_right hτ.2))
      (hg'_cont.mono (Icc_subset_Icc_right hτ.2))
    have hnonpos : (∫ u in (0 : ℝ)..τ,
        -2 * (P u 0 / (R u * MeasureTheory.lorentzFactor (P u))) * (P u 1) ^ 2) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hτ.1 fun u hu ↦ by
        have hu_s : u ∈ Icc 0 s := ⟨hu.1, hu.2.trans hτ.2⟩
        have hR_pos : 0 < R u := by linarith [(hR_Icc u hu_s).1]
        have hγ_pos : 0 < MeasureTheory.lorentzFactor (P u) := MeasureTheory.lorentzFactor_pos (P u)
        have hP0_pos : 0 < P u 0 := lt_of_lt_of_le zero_lt_one (hP0_ge u hu_s)
        have hcoeff : 0 ≤ (P u 0 / (R u * MeasureTheory.lorentzFactor (P u))) * (P u 1) ^ 2 := by
          positivity
        dsimp only
        linarith
    have hP01 : P 0 1 = 0 := by rw [hP0]; dsimp only [p₀]; exact vec2_one_apply 1 0
    rw [hP01, zero_pow two_ne_zero, sub_zero] at hint
    have hsq_zero : (P τ 1) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq_zero
  have hPs0_ge : 1 + 1 / 16000 ≤ P s 0 := by
    have hd_s : ∀ u ∈ Icc 0 s, HasDerivWithinAt (fun v ↦ P v 0)
        ((1 / R u) * (1 / 1000)) (Icc 0 s) u := fun u hu ↦ by
      have hd := hP0_deriv u hu
      rw [hP1_eq u hu, zero_pow two_ne_zero, zero_div, add_zero] at hd
      exact hd
    have hg'_cont : ContinuousOn (fun u ↦ (1 / R u) * (1 / 1000)) (Icc 0 s) :=
      (continuousOn_const.div hchar_s.continuousOn_R fun u hu ↦ by linarith [(hR_Icc u hu).1]).mul
        continuousOn_const
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc_mb
      (left_mem_Icc.mpr hs_mem.1) (right_mem_Icc.mpr hs_mem.1) hd_s hg'_cont
    have hmono := intervalIntegral.integral_mono_on (f := fun _ : ℝ ↦ (1 : ℝ) / 2000)
      hs_mem.1 (intervalIntegrable_const (μ := volume))
      (hg'_cont.intervalIntegrable_of_Icc hs_mem.1) fun u hu ↦ by
        have hR_pos : 0 < R u := by linarith [(hR_Icc u hu).1]
        have hR_le2 : R u ≤ 2 := by linarith [(hR_Icc u hu).2]
        have h1 : (1 : ℝ) / 2 ≤ 1 / R u := one_div_le_one_div_of_le hR_pos hR_le2
        linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hP00 : P 0 0 = 1 := by rw [hP0]; dsimp only [p₀]; exact vec2_zero_apply 1 0
    dsimp only [s] at hint hmono
    linarith
  have hPs_norm : 1 + 1 / 16000 ≤ ‖P s‖ :=
    hPs0_ge.trans ((le_abs_self (P s 0)).trans (abs_coord_zero_le_norm (P s)))
  have hrate_eq : fieldGrowthRate r₁ r₂ Eb s = 1 := by
    have hbn : boundarySupNorm r₁ r₂ Eb s = 0 := by
      simp [Eb, (nonempty_Icc.mpr hs_mem.1).image_const]
    rw [fieldGrowthRate_apply, hbn]
    dsimp only [r₁]
    norm_num
  have hamp_le : fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s ≤ 4 / 1000000 := by
    rw [fieldGrowthAmp_apply, radialFieldBound_apply, radialMassL1_apply, radialEnergyL1_apply]
    have hmass : (∫ y in r₁..r₂, ∫ p : Vec2, y * |f₀ y p|) = 0 := by simp [f₀]
    have henerg : (∫ y in r₁..r₂, ∫ p : Vec2,
        y * MeasureTheory.lorentzFactor p * |f₀ y p|) = 0 := by
      simp [f₀]
    have hsupE : supNormIcc Eθ₀ r₁ r₂ = 0 := by
      have h_eq : ((fun x ↦ |Eθ₀ x|) '' Icc r₁ r₂) = {0} := by
        ext y
        simp only [mem_image, mem_Icc, Eθ₀, abs_zero, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨1, ⟨by norm_num, by norm_num⟩, hy.symm⟩⟩
      rw [supNormIcc_apply, h_eq, csSup_singleton]
    have hsupB : supNormIcc B₀ r₁ r₂ = 0 := by
      have h_eq : ((fun x ↦ |B₀ x|) '' Icc r₁ r₂) = {0} := by
        ext y
        simp only [mem_image, mem_Icc, B₀, abs_zero, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨1, ⟨by norm_num, by norm_num⟩, hy.symm⟩⟩
      rw [supNormIcc_apply, h_eq, csSup_singleton]
    have hbn : boundarySupNorm r₁ r₂ Eb s = 0 := by
      simp [Eb, (nonempty_Icc.mpr hs_mem.1).image_const]
    have hceil : (⌈s / (r₂ - r₁)⌉₊ : ℝ) = 1 := by
      have hc1 : ⌈s / (r₂ - r₁)⌉₊ = 1 := by
        rw [Nat.ceil_eq_iff (by norm_num)]
        dsimp only [s, r₁, r₂]
        norm_num
      exact_mod_cast hc1
    simp only [hmass, henerg, hsupE, hsupB, hbn, hceil]
    dsimp only [r₁, r₂, lam]
    norm_num
  have hexp_lt : Real.exp (fieldGrowthRate r₁ r₂ Eb s * s) < 3 := by
    rw [hrate_eq, one_mul]
    have hle1 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr (by dsimp only [s]; norm_num)
    linarith [Real.exp_one_lt_d9]
  refine ⟨r₁, r₂, δ, δ₀, M₀, lam, T, f₀, Eθ₀, B₀, Eb, ψext, ψbase, f, Er, Eθ, B,
    r₀, p₀, R, P, s,
    by dsimp only [r₁]; norm_num,
    by dsimp only [δ]; norm_num,
    by dsimp only [δ, δ₀]; norm_num,
    by dsimp only [δ₀, r₁, r₂]; norm_num,
    by dsimp only [T]; norm_num,
    by dsimp only [M₀]; norm_num,
    hψext, hibvp, hsupp₀, hr₀_mem, hp₀_norm, hchar, hR0, hP0, hs_mem, ?_⟩
  rw [hrate_eq, div_one, mul_assoc]
  rw [hrate_eq] at hexp_lt
  have hprod : fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (1 * s) ≤ 12 / 1000000 :=
    (mul_le_mul hamp_le hexp_lt.le (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have h4 : 1 + 4 * (fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s * Real.exp (1 * s)) ≤
      1 + 4 * (12 / 1000000) := by linarith
  have hnum : (1 : ℝ) + 4 * (12 / 1000000) < 1 + 1 / 16000 := by norm_num
  dsimp only [M₀]
  exact lt_of_lt_of_le (h4.trans_lt hnum) hPs_norm

end Papers.arxiv_2111_04583
