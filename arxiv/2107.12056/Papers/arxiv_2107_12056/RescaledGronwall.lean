module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12056.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2107_12056.SubsonicEstimates

/-!
# Rescaled Subsonic System and Quantitative Grönwall Stability

This module formalizes the rescaled sonic-coordinate system $z = y / y_*$ and the quantitative
backwards Grönwall stability and subsonicity bootstrap of Appendix D in `arXiv:2107.12056v1` under
standard Lean axioms, stated directly on canonical `IsEulerPoissonSolOn` trajectories.

## Main declarations

- `rescaledG`, `rescaledG_def`, `rescaledG_zero_z`, `rescaledG_one_z`: rescaled sonic denominator
  $\mathcal{G}(z; r, w) = G(y_* z, r, w) = \gamma r^{\gamma - 1} - y_*^2 z^2 w^2$ and its
  simplification rules (`\label{app:continuity}`).
- `subsonic_rescaled_gronwall_stability`: quantitative rescaled Grönwall continuous-dependence and
  uniform subsonicity bootstrap $\tilde{\mathcal{G}}(z) \ge \eta / 2$ across perturbed sonic
  parameters $y_*, \tilde y_* \in [y_f(\gamma), y_F(\gamma)]$ (`\label{app:continuity}`).
- `witness_rescaled_gronwall_friedman`: concrete non-vacuity witness instantiating the rescaled
  Grönwall stability theorem at $\gamma = 7/6$ across genuinely distinct sonic parameters
  $\tilde y_* < y_F(7/6)$.

## Source correspondence

Corresponds to Appendix D of `Arxiv_v1.tex` (`arXiv:2107.12056v1`,
lines 3818–4015): `\label{app:continuity}`, `\label{E:REQN}`, `\label{E:OEQN}`, `\label{E:RLB}`,
`\label{E:GDIFF}`, `\label{E:GDIFF2}`, `\label{E:GLB}`, `\label{E:GUNIF}`, and
`\label{E:GOODFORPARTTHREE}`.

## Formalization notes

None in the section formalized by this module.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2107_12056

/-! ### 1. Rescaled Sonic Denominator and Lipschitz Estimates -/

section RescaledGronwall

/-- Rescaled sonic denominator $\mathcal{G}(z; r, w) = G(y_* z, r, w) =
\gamma r^{\gamma - 1} - y_*^2 z^2 w^2$ (`\label{app:continuity}`). -/
def rescaledG (γ y_star z r w : ℝ) : ℝ := epG γ (y_star * z) r w

/-- Unfolded definition of `rescaledG` in terms of `epG`. -/
theorem rescaledG_def (γ y_star z r w : ℝ) :
    rescaledG γ y_star z r w = epG γ (y_star * z) r w := rfl

/-- Evaluation of `rescaledG` at the scaling origin $z = 0$. -/
@[simp, grind =]
theorem rescaledG_zero_z (γ y_star r w : ℝ) :
    rescaledG γ y_star 0 r w = γ * r ^ (γ - 1) := by
  simp [rescaledG_def]

/-- Evaluation of `rescaledG` at the rescaled sonic point $z = 1$. -/
@[simp, grind =]
theorem rescaledG_one_z (γ y_star r w : ℝ) :
    rescaledG γ y_star 1 r w = epG γ y_star r w := by
  simp [rescaledG_def]

private lemma rpow_sub_abs_le {γ r r_tilde c_lb : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hc : 0 < c_lb)
    (hr : c_lb ≤ r) (hrt : c_lb ≤ r_tilde) :
    |r ^ (γ - 1) - r_tilde ^ (γ - 1)| ≤ (γ - 1) * c_lb ^ (γ - 2) * |r - r_tilde| := by
  have hderiv : ∀ x ∈ Set.Icc (min r r_tilde) (max r r_tilde),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ (γ - 1)) ((γ - 1) * x ^ (γ - 2))
        (Set.Icc (min r r_tilde) (max r r_tilde)) x := fun x hx ↦
    ((Real.hasDerivAt_rpow_const (p := γ - 1)
      (Or.inl (lt_of_lt_of_le hc ((le_min hr hrt).trans hx.1)).ne')).hasDerivWithinAt).congr_deriv
      (by rw [show γ - 1 - 1 = γ - 2 by ring])
  have hbound : ∀ x ∈ Set.Icc (min r r_tilde) (max r r_tilde),
      ‖(γ - 1) * x ^ (γ - 2)‖ ≤ (γ - 1) * c_lb ^ (γ - 2) := fun x hx ↦ by
    have hx_ge : c_lb ≤ x := (le_min hr hrt).trans hx.1
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (lt_of_lt_of_le hc hx_ge).le _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hc hx_ge (by linarith)) (by linarith)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    hbound (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩

private lemma epH_sub_abs_le {γ M r r_tilde w w_tilde : ℝ}
    (hγ2 : γ < 4 / 3) (hr : |r| ≤ M) (hw : |w| ≤ M) (hwt : |w_tilde| ≤ M) :
    |epH γ r w - epH γ r_tilde w_tilde| ≤
      (4 * M + |γ - 1| + 4 * π / (4 - 3 * γ) * M) * (|r - r_tilde| + |w - w_tilde|) := by
  have hM : 0 ≤ M := (abs_nonneg r).trans hr
  rw [show epH γ r w - epH γ r_tilde w_tilde =
    (2 * (w + w_tilde) + (γ - 1) - 4 * π / (4 - 3 * γ) * r) * (w - w_tilde) -
      (4 * π / (4 - 3 * γ) * w_tilde) * (r - r_tilde) by rw [epH_def, epH_def]; ring]
  have hc : 0 < 4 * π / (4 - 3 * γ) := div_pos (by positivity) (by linarith)
  have h1 : |2 * (w + w_tilde) + (γ - 1) - 4 * π / (4 - 3 * γ) * r| ≤
      4 * M + |γ - 1| + 4 * π / (4 - 3 * γ) * M := by
    have hd : |2 * (w + w_tilde)| ≤ 4 * M := by
      rw [abs_mul, abs_of_pos two_pos]; linarith [abs_add_le w w_tilde]
    have he : |4 * π / (4 - 3 * γ) * r| ≤ 4 * π / (4 - 3 * γ) * M := by
      rw [abs_mul, abs_of_pos hc]; exact mul_le_mul_of_nonneg_left hr hc.le
    linarith [abs_sub (2 * (w + w_tilde) + (γ - 1)) (4 * π / (4 - 3 * γ) * r),
      abs_add_le (2 * (w + w_tilde)) (γ - 1)]
  have h2 : |4 * π / (4 - 3 * γ) * w_tilde| ≤ 4 * M + |γ - 1| + 4 * π / (4 - 3 * γ) * M := by
    rw [abs_mul, abs_of_pos hc]
    linarith [mul_le_mul_of_nonneg_left hwt hc.le, abs_nonneg (γ - 1)]
  have htri : |(2 * (w + w_tilde) + (γ - 1) - 4 * π / (4 - 3 * γ) * r) * (w - w_tilde) -
        (4 * π / (4 - 3 * γ) * w_tilde) * (r - r_tilde)| ≤
      |2 * (w + w_tilde) + (γ - 1) - 4 * π / (4 - 3 * γ) * r| * |w - w_tilde| +
        |4 * π / (4 - 3 * γ) * w_tilde| * |r - r_tilde| := by
    rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
  calc _ ≤ _ := htri
    _ ≤ (4 * M + |γ - 1| + 4 * π / (4 - 3 * γ) * M) * |w - w_tilde| +
          (4 * M + |γ - 1| + 4 * π / (4 - 3 * γ) * M) * |r - r_tilde| :=
        add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    _ = _ := by ring

private lemma gronwall_backwards_l1 {f₁ f₂ f₁' f₂' : ℝ → ℝ} {a b K E : ℝ}
    (hK : 0 < K) (hE : 0 ≤ E)
    (hf₁ : ContinuousOn f₁ (Set.Icc a b)) (hf₂ : ContinuousOn f₂ (Set.Icc a b))
    (hd₁ : ∀ z ∈ Set.Icc a b, HasDerivWithinAt f₁ (f₁' z) (Set.Icc a b) z)
    (hd₂ : ∀ z ∈ Set.Icc a b, HasDerivWithinAt f₂ (f₂' z) (Set.Icc a b) z)
    (hbound : ∀ z ∈ Set.Icc a b, |f₁' z| + |f₂' z| ≤ K * (|f₁ z| + |f₂ z|) + E) :
    ∀ z ∈ Set.Icc a b,
      |f₁ z| + |f₂ z| ≤ (|f₁ b| + |f₂ b| + E / K) * Real.exp (K * (b - z)) := by
  let g : ℝ → ℝ := fun t ↦ |f₁ (b - t)| + |f₂ (b - t)|
  let g' : ℝ → ℝ := fun t ↦ |f₁' (b - t)| + |f₂' (b - t)|
  have hmap : MapsTo (fun t : ℝ ↦ b - t) (Set.Icc 0 (b - a)) (Set.Icc a b) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_cont : ContinuousOn g (Set.Icc 0 (b - a)) :=
    ((hf₁.comp (continuousOn_const.sub continuousOn_id) hmap).abs).add
      ((hf₂.comp (continuousOn_const.sub continuousOn_id) hmap).abs)
  have hg_liminf : ∀ t ∈ Set.Ico 0 (b - a), ∀ r, g' t < r →
      ∃ᶠ s in 𝓝[>] t, (s - t)⁻¹ * (g s - g t) < r := by
    intro t ht r hr
    have hbt : b - t ∈ Set.Icc a b := hmap ⟨ht.1, ht.2.le⟩
    have hφ : HasDerivAt (fun s : ℝ ↦ b - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub b
    have hd1_t : HasDerivWithinAt (fun s ↦ f₁ (b - s)) (-f₁' (b - t)) (Set.Ici t) t :=
      ((hd₁ (b - t) hbt).scomp t hφ.hasDerivWithinAt hmap).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht) |>.congr_deriv (by ring)
    have hd2_t : HasDerivWithinAt (fun s ↦ f₂ (b - s)) (-f₂' (b - t)) (Set.Ici t) t :=
      ((hd₂ (b - t) hbt).scomp t hφ.hasDerivWithinAt hmap).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht) |>.congr_deriv (by ring)
    have hε : 0 < (r - g' t) / 2 := by linarith
    have hsub_nhds : Set.Ioi t ⊆ Set.Ici t \ {t} := fun s hs ↦ ⟨hs.le, hs.ne'⟩
    have h1 := ((hasDerivWithinAt_iff_tendsto_slope.mp hd1_t).mono_left
      (nhdsWithin_mono t hsub_nhds)).eventually (Metric.ball_mem_nhds (-f₁' (b - t)) hε)
    have h2 := ((hasDerivWithinAt_iff_tendsto_slope.mp hd2_t).mono_left
      (nhdsWithin_mono t hsub_nhds)).eventually (Metric.ball_mem_nhds (-f₂' (b - t)) hε)
    refine ((h1.and h2).and self_mem_nhdsWithin).frequently.mono ?_
    rintro s ⟨⟨hs1, hs2⟩, hgt⟩
    have hpos : 0 < s - t := sub_pos.mpr hgt
    rw [Real.dist_eq, slope_def_field] at hs1 hs2
    have hq : ∀ f : ℝ → ℝ, (s - t)⁻¹ * (|f (b - s)| - |f (b - t)|) ≤
        |(f (b - s) - f (b - t)) / (s - t)| := fun f ↦ by
      rw [← div_eq_inv_mul, abs_div, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (abs_sub_abs_le_abs_sub _ _) hpos.le
    have ha1 : |(f₁ (b - s) - f₁ (b - t)) / (s - t)| < |f₁' (b - t)| + (r - g' t) / 2 := by
      have := abs_sub_abs_le_abs_sub ((f₁ (b - s) - f₁ (b - t)) / (s - t)) (-f₁' (b - t))
      rw [abs_neg] at this; linarith
    have ha2 : |(f₂ (b - s) - f₂ (b - t)) / (s - t)| < |f₂' (b - t)| + (r - g' t) / 2 := by
      have := abs_sub_abs_le_abs_sub ((f₂ (b - s) - f₂ (b - t)) / (s - t)) (-f₂' (b - t))
      rw [abs_neg] at this; linarith
    have hsum : (s - t)⁻¹ * (g s - g t) =
        (s - t)⁻¹ * (|f₁ (b - s)| - |f₁ (b - t)|) +
          (s - t)⁻¹ * (|f₂ (b - s)| - |f₂ (b - t)|) := by
      dsimp [g]; ring
    dsimp [g'] at ha1 ha2; linarith [hq f₁, hq f₂]
  have hgb := le_gronwallBound_of_liminf_deriv_right_le hg_cont hg_liminf
    (by simp [g] : g 0 ≤ |f₁ b| + |f₂ b|) (fun t ht ↦ hbound (b - t) (hmap ⟨ht.1, ht.2.le⟩))
  intro z hz
  have h := hgb (b - z) ⟨sub_nonneg.mpr hz.2, sub_le_sub_left hz.1 b⟩
  simp only [g, sub_sub_cancel, sub_zero, gronwallBound_of_K_ne_0 hK.ne'] at h
  have h1 : E / K * (Real.exp (K * (b - z)) - 1) ≤ E / K * Real.exp (K * (b - z)) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hE hK.le)
  linarith [show (|f₁ b| + |f₂ b| + E / K) * Real.exp (K * (b - z)) =
    (|f₁ b| + |f₂ b|) * Real.exp (K * (b - z)) + E / K * Real.exp (K * (b - z)) by ring]

private lemma rescaledG_diff_le {γ yF M c_lb y_star y_tilde z r rt w wt : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hc : 0 < c_lb) (hM : 0 < M)
    (hys_pos : 0 < y_star) (hyt_pos : 0 < y_tilde) (hys_le : y_star ≤ yF) (hyt_le : y_tilde ≤ yF)
    (hz_pos : 0 < z) (hz_le : z ≤ 1) (hr : c_lb ≤ r) (hrt : c_lb ≤ rt)
    (hw : |w| ≤ M) (hwt : |wt| ≤ M) :
    |rescaledG γ y_star z r w - rescaledG γ y_tilde z rt wt| ≤
      (γ * (γ - 1) * c_lb ^ (γ - 2) + 2 * yF ^ 2 * M) * (|r - rt| + |w - wt|) +
        (2 * yF * M ^ 2) * |y_star - y_tilde| := by
  have hγpos : 0 < γ := by linarith
  have hquad : |(y_star * z) ^ 2 * w ^ 2 - (y_tilde * z) ^ 2 * wt ^ 2| ≤
      2 * yF ^ 2 * M * |w - wt| + 2 * yF * M ^ 2 * |y_star - y_tilde| := by
    rw [show (y_star * z) ^ 2 * w ^ 2 - (y_tilde * z) ^ 2 * wt ^ 2 =
      z ^ 2 * ((y_star ^ 2 * (w + wt)) * (w - wt) +
        (wt ^ 2 * (y_star + y_tilde)) * (y_star - y_tilde)) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg z)]
    have hz2_le : z ^ 2 ≤ 1 := by nlinarith
    have hA : |y_star ^ 2 * (w + wt)| ≤ 2 * yF ^ 2 * M := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hy2 : y_star ^ 2 ≤ yF ^ 2 := by nlinarith
      have hws : |w + wt| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg (w + wt)]
    have hB : |wt ^ 2 * (y_star + y_tilde)| ≤ 2 * yF * M ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (add_pos hys_pos hyt_pos)]
      have hwt2 : wt ^ 2 ≤ M ^ 2 := by rw [← sq_abs wt]; nlinarith [abs_nonneg wt]
      nlinarith [sq_nonneg wt]
    have hstep : |(y_star ^ 2 * (w + wt)) * (w - wt) +
          (wt ^ 2 * (y_star + y_tilde)) * (y_star - y_tilde)| ≤
        2 * yF ^ 2 * M * |w - wt| + 2 * yF * M ^ 2 * |y_star - y_tilde| := by
      have ht := abs_add_le ((y_star ^ 2 * (w + wt)) * (w - wt))
        ((wt ^ 2 * (y_star + y_tilde)) * (y_star - y_tilde))
      rw [abs_mul (y_star ^ 2 * (w + wt)) (w - wt),
        abs_mul (wt ^ 2 * (y_star + y_tilde)) (y_star - y_tilde)] at ht
      exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hB (abs_nonneg _)))
    have hnn : 0 ≤ 2 * yF ^ 2 * M * |w - wt| + 2 * yF * M ^ 2 * |y_star - y_tilde| := by
      have hyF_nn : 0 ≤ yF := hys_pos.le.trans hys_le; positivity
    exact (mul_le_mul_of_nonneg_left hstep (sq_nonneg z)).trans (by nlinarith)
  rw [rescaledG_def, rescaledG_def, epG_def, epG_def,
    show γ * r ^ (γ - 1) - (y_star * z) ^ 2 * w ^ 2 -
      (γ * rt ^ (γ - 1) - (y_tilde * z) ^ 2 * wt ^ 2) =
      γ * (r ^ (γ - 1) - rt ^ (γ - 1)) -
        ((y_star * z) ^ 2 * w ^ 2 - (y_tilde * z) ^ 2 * wt ^ 2) by ring]
  have htri := abs_sub (γ * (r ^ (γ - 1) - rt ^ (γ - 1)))
    ((y_star * z) ^ 2 * w ^ 2 - (y_tilde * z) ^ 2 * wt ^ 2)
  rw [abs_mul, abs_of_pos hγpos] at htri
  have h1 := mul_le_mul_of_nonneg_left (rpow_sub_abs_le hγ1 hγ2 hc hr hrt) hγpos.le
  have hpos1 : 0 ≤ γ * (γ - 1) * c_lb ^ (γ - 2) := by positivity
  have hpos2 : 0 ≤ 2 * yF ^ 2 * M := by positivity
  nlinarith [abs_nonneg (r - rt), abs_nonneg (w - wt)]

private lemma epH_abs_le_of_bounds {γ M u v : ℝ}
    (hγ2 : γ < 4 / 3) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |epH γ u v| ≤ 2 * M ^ 2 + |γ - 1| * M + |γ - 1| * |2 - γ| + 4 * π / (4 - 3 * γ) * M ^ 2 := by
  have h43 : 0 < 4 - 3 * γ := by linarith
  rw [epH_def]
  have h1 : |2 * v ^ 2| ≤ 2 * M ^ 2 := by
    rw [abs_mul, abs_of_pos two_pos, abs_pow]; nlinarith [abs_nonneg v]
  have h2 : |(γ - 1) * v| ≤ |γ - 1| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have h3 : |(γ - 1) * (2 - γ)| = |γ - 1| * |2 - γ| := abs_mul _ _
  have h4 : |4 * π / (4 - 3 * γ) * u * v| ≤ 4 * π / (4 - 3 * γ) * M ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos (by positivity) h43)]
    have : |u| * |v| ≤ M ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg v]
    nlinarith [div_pos (show 0 < 4 * π by positivity) h43]
  linarith [abs_sub (2 * v ^ 2 + (γ - 1) * v + (γ - 1) * (2 - γ)) (4 * π / (4 - 3 * γ) * u * v),
    abs_add_le (2 * v ^ 2 + (γ - 1) * v) ((γ - 1) * (2 - γ)),
    abs_add_le (2 * v ^ 2) ((γ - 1) * v)]

private lemma rescaled_term_scale_le
    {γ yF M η K_G K_Gy H_max L_H C_I_g C_I_y z y_star y_tilde r rt w wt u u_t g_z : ℝ}
    (hγpos : 0 < γ) (hγ2 : γ < 4 / 3) (hη : 0 < η) (hM : 0 < M)
    (hys_pos : 0 < y_star) (hyt_pos : 0 < y_tilde)
    (hys_le : y_star ≤ yF) (hyt_le : y_tilde ≤ yF)
    (hz_pos : 0 < z) (hz_le_1 : z ≤ 1)
    (hr_le : |r| ≤ M) (hrt_le : |rt| ≤ M) (hw_le : |w| ≤ M) (hwt_le : |wt| ≤ M)
    (hG_ge : η ≤ rescaledG γ y_star z r w)
    (hGt_ge : η / 4 ≤ rescaledG γ y_tilde z rt wt)
    (hG_le : rescaledG γ y_star z r w ≤ γ * M ^ (γ - 1))
    (hg_eq : g_z = |r - rt| + |w - wt|)
    (hG_d : |rescaledG γ y_star z r w - rescaledG γ y_tilde z rt wt| ≤
      K_G * g_z + K_Gy * |y_star - y_tilde|)
    (hK_G : 0 < K_G) (hK_Gy : 0 < K_Gy)
    (hH_max_eq : H_max =
      2 * M ^ 2 + |γ - 1| * M + |γ - 1| * |2 - γ| + 4 * π / (4 - 3 * γ) * M ^ 2)
    (hL_H_eq : L_H = 4 * M + |γ - 1| + 4 * π / (4 - 3 * γ) * M)
    (hCIg_eq : C_I_g = (M * H_max * K_G + γ * M ^ (γ - 1) * (M * L_H + H_max)) / (η * (η / 4)))
    (hCIy_eq : C_I_y = M * H_max * K_Gy / (η * (η / 4)))
    (hu : |u| ≤ M) (hut : |u_t| ≤ M) (hu_d : |u - u_t| ≤ g_z) :
    |y_star ^ 2 * (z * u * epH γ r w / rescaledG γ y_star z r w) -
      y_tilde ^ 2 * (z * u_t * epH γ rt wt / rescaledG γ y_tilde z rt wt)| ≤
      yF ^ 2 * (C_I_g * g_z + C_I_y * |y_star - y_tilde|) +
        (2 * yF * M * H_max / (η / 4)) * |y_star - y_tilde| := by
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hH_max : 0 < H_max := by rw [hH_max_eq]; positivity
  have hL_H_nn : 0 ≤ L_H := by rw [hL_H_eq]; positivity
  have hg_nn : 0 ≤ g_z := by rw [hg_eq]; positivity
  set Gv := rescaledG γ y_star z r w
  set Gtv := rescaledG γ y_tilde z rt wt
  set Hv := epH γ r w
  set Htv := epH γ rt wt
  set A := z * u * Hv / Gv
  set At := z * u_t * Htv / Gtv
  have hG_pos : 0 < Gv := lt_of_lt_of_le hη hG_ge
  have hGt_pos : 0 < Gtv := lt_of_lt_of_le (by positivity) hGt_ge
  have hHv_le : |Hv| ≤ H_max := hH_max_eq ▸ epH_abs_le_of_bounds hγ2 hr_le hw_le
  have hHtv_le : |Htv| ≤ H_max := hH_max_eq ▸ epH_abs_le_of_bounds hγ2 hrt_le hwt_le
  have hH_d : |Hv - Htv| ≤ L_H * g_z := by
    rw [hL_H_eq, hg_eq]; exact epH_sub_abs_le (r_tilde := rt) hγ2 hr_le hw_le hwt_le
  have hIJ : |A - At| ≤ C_I_g * g_z + C_I_y * |y_star - y_tilde| := by
    have hid : A - At =
        z * (u * Hv * (Gtv - Gv) + Gv * (u * (Hv - Htv) + Htv * (u - u_t))) /
          (Gv * Gtv) := by dsimp [A, At]; field_simp [hG_pos.ne', hGt_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos (mul_pos hG_pos hGt_pos), abs_mul, abs_of_pos hz_pos]
    have hden : η * (η / 4) ≤ Gv * Gtv := mul_le_mul hG_ge hGt_ge (by positivity) hG_pos.le
    have ht1 : |u * Hv * (Gtv - Gv)| ≤
        M * H_max * (K_G * g_z + K_Gy * |y_star - y_tilde|) := by
      rw [abs_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul (mul_le_mul hu hHv_le (abs_nonneg _) hM.le) hG_d
        (abs_nonneg _) (by positivity)
    have ht2 : |Gv * (u * (Hv - Htv) + Htv * (u - u_t))| ≤
        γ * M ^ (γ - 1) * (M * L_H + H_max) * g_z := by
      rw [abs_mul, abs_of_pos hG_pos]
      have hA' : |u * (Hv - Htv)| ≤ M * L_H * g_z := by
        rw [abs_mul]; exact (mul_le_mul hu hH_d (abs_nonneg _) hM.le).trans_eq (by ring)
      have hB' : |Htv * (u - u_t)| ≤ H_max * g_z := by
        rw [abs_mul]; exact mul_le_mul hHtv_le hu_d (abs_nonneg _) hH_max.le
      have hinner : |u * (Hv - Htv) + Htv * (u - u_t)| ≤ (M * L_H + H_max) * g_z := by
        linarith [abs_add_le (u * (Hv - Htv)) (Htv * (u - u_t))]
      exact (mul_le_mul hG_le hinner (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hnum : |u * Hv * (Gtv - Gv) + Gv * (u * (Hv - Htv) + Htv * (u - u_t))| ≤
        (M * H_max * K_G + γ * M ^ (γ - 1) * (M * L_H + H_max)) * g_z +
          M * H_max * K_Gy * |y_star - y_tilde| := by
      linarith [abs_add_le (u * Hv * (Gtv - Gv)) (Gv * (u * (Hv - Htv) + Htv * (u - u_t)))]
    have hnn : 0 ≤ (M * H_max * K_G + γ * M ^ (γ - 1) * (M * L_H + H_max)) * g_z +
        M * H_max * K_Gy * |y_star - y_tilde| := by positivity
    exact (div_le_div₀ hnn ((mul_le_of_le_one_left (abs_nonneg _) hz_le_1).trans hnum)
      (by positivity) hden).trans_eq (by rw [hCIg_eq, hCIy_eq]; ring)
  rw [show y_star ^ 2 * A - y_tilde ^ 2 * At =
    y_star ^ 2 * (A - At) + (y_star + y_tilde) * (y_star - y_tilde) * At by ring]
  have h1 : |y_star ^ 2 * (A - At)| ≤
      yF ^ 2 * (C_I_g * g_z + C_I_y * |y_star - y_tilde|) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ hys_pos.le hys_le 2) hIJ (abs_nonneg _) (sq_nonneg _)
  have hAt : |At| ≤ M * H_max / (η / 4) := by
    dsimp [At]; rw [abs_div, abs_of_pos hGt_pos, abs_mul, abs_mul, abs_of_pos hz_pos, mul_assoc]
    have h1' := mul_le_mul hut hHtv_le (abs_nonneg _) hM.le
    exact div_le_div₀ (by positivity)
      ((mul_le_of_le_one_left (by positivity) hz_le_1).trans h1') (by positivity) hGt_ge
  have h2 : |(y_star + y_tilde) * (y_star - y_tilde) * At| ≤
      (2 * yF * M * H_max / (η / 4)) * |y_star - y_tilde| := by
    rw [abs_mul, abs_mul, abs_of_pos (add_pos hys_pos hyt_pos)]
    exact (by ring : _ = (y_star + y_tilde) * |At| * |y_star - y_tilde|).trans_le
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul (show y_star + y_tilde ≤ 2 * yF by linarith) hAt
          (abs_nonneg _) (by linarith)) (abs_nonneg _)).trans_eq (by ring))
  linarith [abs_add_le (y_star ^ 2 * (A - At)) ((y_star + y_tilde) * (y_star - y_tilde) * At)]

/-! ### 2. Quantitative Rescaled Grönwall Stability (`\label{app:continuity}`) -/

/-- **Quantitative rescaled Grönwall stability and subsonicity bootstrap**
(`\label{app:continuity}`): for fixed $\gamma \in (1, 4/3)$, $0 < z_0 < z_1 < 1$, $\eta > 0$,
and $M > 0$, there exist uniform constants $\delta_{\mathrm{param}} > 0$,
$\delta_{\mathrm{init}} > 0$, and $L > 0$ such that whenever
$y_*, \tilde y_* \in [y_f(\gamma), y_F(\gamma)]$ satisfy
$|y_* - \tilde y_*| < \delta_{\mathrm{param}}$, $(\rho, \omega)$ is a bounded solution on
$[y_* z_0, y_* z_1]$ with $G \ge \eta$, and $(\tilde\rho, \tilde\omega)$ is a bounded solution on
$(\tilde y_* Z, \tilde y_* z_1]$ ($z_0 \le Z < z_1$) with initial discrepancy
$< \delta_{\mathrm{init}}$ at $z_1$, then for all $z \in (Z, z_1]$ the rescaled discrepancy
satisfies the Grönwall bound with constant $L$ and $\tilde{\mathcal{G}}(z) =
\mathrm{rescaledG}(\gamma, \tilde y_*, z, \tilde\rho(\tilde y_* z), \tilde\omega(\tilde y_* z))
\ge \eta / 2$. -/
theorem subsonic_rescaled_gronwall_stability {γ z₀ z₁ η M : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hz₀ : 0 < z₀) (hz₀₁ : z₀ < z₁) (hz₁ : z₁ < 1)
    (hη : 0 < η) (hM : 0 < M) :
    ∃ δ_param > 0, ∃ δ_init > 0, ∃ L > 0,
      ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
        ∀ y_tilde ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
          |y_star - y_tilde| < δ_param →
          ∀ Z ∈ Set.Ico z₀ z₁, ∀ ρ ω ρ_tilde ω_tilde : ℝ → ℝ,
            IsEulerPoissonSolOn γ (Set.Icc (y_star * z₀) (y_star * z₁)) ρ ω →
            (∀ y ∈ Set.Icc (y_star * z₀) (y_star * z₁),
              η ≤ epG γ y (ρ y) (ω y) ∧ ρ y ≤ M ∧ |ω y| ≤ M) →
            IsEulerPoissonSolOn γ (Set.Ioc (y_tilde * Z) (y_tilde * z₁)) ρ_tilde ω_tilde →
            (∀ y ∈ Set.Ioc (y_tilde * Z) (y_tilde * z₁), ρ_tilde y ≤ M ∧ |ω_tilde y| ≤ M) →
            |ρ (y_star * z₁) - ρ_tilde (y_tilde * z₁)| +
              |ω (y_star * z₁) - ω_tilde (y_tilde * z₁)| < δ_init →
            ∀ z ∈ Set.Ioc Z z₁,
              (|ρ (y_star * z) - ρ_tilde (y_tilde * z)| +
                |ω (y_star * z) - ω_tilde (y_tilde * z)| ≤
                (|ρ (y_star * z₁) - ρ_tilde (y_tilde * z₁)| +
                  |ω (y_star * z₁) - ω_tilde (y_tilde * z₁)| + L * |y_star - y_tilde|) *
                  Real.exp (L * (z₁ - z))) ∧
              η / 2 ≤ rescaledG γ y_tilde z (ρ_tilde (y_tilde * z)) (ω_tilde (y_tilde * z)) := by
  have hγpos : 0 < γ := by linarith
  have hγm1 : 0 < γ - 1 := by linarith
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hyF_pos : 0 < friedmanSonicPoint γ := friedmanSonicPoint_pos hγ1 hγ2
  let yF := friedmanSonicPoint γ
  let c_lb : ℝ := (η / γ) ^ (1 / (γ - 1)) / 2
  have hc_lb : 0 < c_lb := div_pos (Real.rpow_pos_of_pos (div_pos hη hγpos) _) two_pos
  let K_G : ℝ := γ * (γ - 1) * c_lb ^ (γ - 2) + 2 * yF ^ 2 * M
  let K_Gy : ℝ := 2 * yF * M ^ 2
  have hK_G : 0 < K_G := add_pos (mul_pos (mul_pos hγpos hγm1) (Real.rpow_pos_of_pos hc_lb _))
    (by positivity)
  have hK_Gy : 0 < K_Gy := by positivity
  let H_max : ℝ := 2 * M ^ 2 + |γ - 1| * M + |γ - 1| * |2 - γ| + 4 * π / (4 - 3 * γ) * M ^ 2
  let L_H : ℝ := 4 * M + |γ - 1| + 4 * π / (4 - 3 * γ) * M
  have hH_max : 0 < H_max := by positivity
  let C_I_g : ℝ := (M * H_max * K_G + γ * M ^ (γ - 1) * (M * L_H + H_max)) / (η * (η / 4))
  let C_I_y : ℝ := M * H_max * K_Gy / (η * (η / 4))
  have hCIg_pos : 0 < C_I_g := by
    have : 0 ≤ L_H := by positivity
    positivity
  have hCIy_pos : 0 < C_I_y := by positivity
  let K_gron : ℝ := 2 * yF ^ 2 * C_I_g + 3 / z₀ + 1
  let E_gron : ℝ := 2 * yF ^ 2 * C_I_y + 4 * yF * M * H_max / (η / 4) + 1
  have hK_gron : 0 < K_gron := by positivity
  have hE_gron : 0 < E_gron := by positivity
  let L : ℝ := max K_gron (E_gron / K_gron)
  have hL_pos : 0 < L := lt_of_lt_of_le hK_gron (le_max_left _ _)
  let ε_boot : ℝ := min (c_lb / 2) (η / (8 * K_G))
  have hε_boot : 0 < ε_boot := lt_min (by positivity) (div_pos hη (by positivity))
  let δ_init : ℝ := ε_boot / (2 * Real.exp (L * z₁))
  let δ_param : ℝ := min (η / (8 * K_Gy)) (ε_boot / (2 * L * Real.exp (L * z₁)))
  refine ⟨δ_param, lt_min (div_pos hη (by positivity))
    (div_pos hε_boot (mul_pos (mul_pos two_pos hL_pos) (Real.exp_pos _))),
    δ_init, div_pos hε_boot (mul_pos two_pos (Real.exp_pos _)), L, hL_pos, ?_⟩
  intro y_star hy_star y_tilde hy_tilde hy_diff Z hZ ρ ω ρ_tilde ω_tilde hsol hbd hsol_t hbd_t
    hinit
  have hys_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_star.1
  have hyt_pos : 0 < y_tilde := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_tilde.1
  let r : ℝ → ℝ := fun z ↦ ρ (y_star * z)
  let w : ℝ → ℝ := fun z ↦ ω (y_star * z)
  let rt : ℝ → ℝ := fun z ↦ ρ_tilde (y_tilde * z)
  let wt : ℝ → ℝ := fun z ↦ ω_tilde (y_tilde * z)
  let g : ℝ → ℝ := fun z ↦ |r z - rt z| + |w z - wt z|
  have hG_diff_pt : ∀ z ∈ Set.Ioc Z z₁, g z ≤ c_lb →
      |rescaledG γ y_star z (r z) (w z) - rescaledG γ y_tilde z (rt z) (wt z)| ≤
        K_G * g z + K_Gy * |y_star - y_tilde| := by
    intro z hz hgz
    have hz_Icc : y_star * z ∈ Set.Icc (y_star * z₀) (y_star * z₁) :=
      ⟨mul_le_mul_of_nonneg_left (hZ.1.trans hz.1.le) hys_pos.le,
       mul_le_mul_of_nonneg_left hz.2 hys_pos.le⟩
    have hzt_Ioc : y_tilde * z ∈ Set.Ioc (y_tilde * Z) (y_tilde * z₁) :=
      ⟨mul_lt_mul_of_pos_left hz.1 hyt_pos, mul_le_mul_of_nonneg_left hz.2 hyt_pos.le⟩
    have hr_ge : 2 * c_lb ≤ r z := by
      have := rho_ge_of_epG_ge hγ1 hη (hsol.2.2 _ hz_Icc).2.1 (hbd _ hz_Icc).1
      dsimp [c_lb]; linarith
    have hrt_ge : c_lb ≤ rt z := by
      linarith [(abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hgz)).2]
    exact rescaledG_diff_le hγ1 hγ2 hc_lb hM hys_pos hyt_pos hy_star.2 hy_tilde.2
      (lt_trans (lt_of_lt_of_le hz₀ hZ.1) hz.1) (hz.2.trans hz₁.le) (by linarith) hrt_ge
      (hbd _ hz_Icc).2.2 (hbd_t _ hzt_Ioc).2
  have hgron_sub : ∀ a ∈ Set.Ioc Z z₁,
      (∀ z ∈ Set.Icc a z₁, g z ≤ c_lb ∧ η / 4 ≤ rescaledG γ y_tilde z (rt z) (wt z)) →
      ∀ z ∈ Set.Icc a z₁, g z ≤ (g z₁ + L * |y_star - y_tilde|) * Real.exp (L * (z₁ - z)) := by
    intro a ha hboot
    let dr : ℝ → ℝ := fun z ↦ y_star * epRhoRHS γ (y_star * z) (r z) (w z)
    let drt : ℝ → ℝ := fun z ↦ y_tilde * epRhoRHS γ (y_tilde * z) (rt z) (wt z)
    let dw : ℝ → ℝ := fun z ↦ y_star * epOmegaRHS γ (y_star * z) (r z) (w z)
    let dwt : ℝ → ℝ := fun z ↦ y_tilde * epOmegaRHS γ (y_tilde * z) (rt z) (wt z)
    have hmap_r : MapsTo (fun z ↦ y_star * z) (Set.Icc a z₁)
        (Set.Icc (y_star * z₀) (y_star * z₁)) := fun z hz ↦
      ⟨mul_le_mul_of_nonneg_left (hZ.1.trans (ha.1.le.trans hz.1)) hys_pos.le,
       mul_le_mul_of_nonneg_left hz.2 hys_pos.le⟩
    have hmap_rt : MapsTo (fun z ↦ y_tilde * z) (Set.Icc a z₁)
        (Set.Ioc (y_tilde * Z) (y_tilde * z₁)) := fun z hz ↦
      ⟨mul_lt_mul_of_pos_left (lt_of_lt_of_le ha.1 hz.1) hyt_pos,
       mul_le_mul_of_nonneg_left hz.2 hyt_pos.le⟩
    have hmul_ys : ∀ z : ℝ, HasDerivAt (fun t ↦ y_star * t) y_star z := fun z ↦ by
      simpa using (hasDerivAt_id z).const_mul y_star
    have hmul_yt : ∀ z : ℝ, HasDerivAt (fun t ↦ y_tilde * t) y_tilde z := fun z ↦ by
      simpa using (hasDerivAt_id z).const_mul y_tilde
    have hd_r : ∀ z ∈ Set.Icc a z₁, HasDerivWithinAt r (dr z) (Set.Icc a z₁) z := fun z hz ↦
      ((hsol.2.2 _ (hmap_r hz)).2.2.2.1.scomp z (hmul_ys z).hasDerivWithinAt hmap_r).congr_deriv
        (smul_eq_mul _ _)
    have hd_rt : ∀ z ∈ Set.Icc a z₁, HasDerivWithinAt rt (drt z) (Set.Icc a z₁) z := fun z hz ↦
      ((hsol_t.2.2 _ (hmap_rt hz)).2.2.2.1.scomp z
        (hmul_yt z).hasDerivWithinAt hmap_rt).congr_deriv (smul_eq_mul _ _)
    have hd_w : ∀ z ∈ Set.Icc a z₁, HasDerivWithinAt w (dw z) (Set.Icc a z₁) z := fun z hz ↦
      ((hsol.2.2 _ (hmap_r hz)).2.2.2.2.scomp z (hmul_ys z).hasDerivWithinAt hmap_r).congr_deriv
        (smul_eq_mul _ _)
    have hd_wt : ∀ z ∈ Set.Icc a z₁, HasDerivWithinAt wt (dwt z) (Set.Icc a z₁) z := fun z hz ↦
      ((hsol_t.2.2 _ (hmap_rt hz)).2.2.2.2.scomp z
        (hmul_yt z).hasDerivWithinAt hmap_rt).congr_deriv (smul_eq_mul _ _)
    have hdiff_bound : ∀ z ∈ Set.Icc a z₁,
        |dr z - drt z| + |dw z - dwt z| ≤ K_gron * g z + E_gron * |y_star - y_tilde| := by
      intro z hz
      have hz_Ioc : z ∈ Set.Ioc Z z₁ := ⟨lt_of_lt_of_le ha.1 hz.1, hz.2⟩
      have hz_pos : 0 < z := lt_trans (lt_of_lt_of_le hz₀ hZ.1) hz_Ioc.1
      have hz_le_1 : z ≤ 1 := hz.2.trans hz₁.le
      have hr_pos : 0 < r z := (hsol.2.2 _ (hmap_r hz)).2.1
      have hr_le : |r z| ≤ M := by rw [abs_of_pos hr_pos]; exact (hbd _ (hmap_r hz)).2.1
      have hrt_le : |rt z| ≤ M := by
        rw [abs_of_pos (hsol_t.2.2 _ (hmap_rt hz)).2.1]; exact (hbd_t _ (hmap_rt hz)).1
      have hw_le : |w z| ≤ M := (hbd _ (hmap_r hz)).2.2
      have hwt_le : |wt z| ≤ M := (hbd_t _ (hmap_rt hz)).2
      have hG_ge : η ≤ rescaledG γ y_star z (r z) (w z) := (hbd _ (hmap_r hz)).1
      have hGt_ge : η / 4 ≤ rescaledG γ y_tilde z (rt z) (wt z) := (hboot z hz).2
      have hG_le : rescaledG γ y_star z (r z) (w z) ≤ γ * M ^ (γ - 1) := by
        rw [rescaledG_def, epG_def]
        have hrpow := Real.rpow_le_rpow hr_pos.le (hbd _ (hmap_r hz)).2.1 hγm1.le
        have hsq : 0 ≤ (y_star * z) ^ 2 * w z ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith [mul_le_mul_of_nonneg_left hrpow hγpos.le]
      have hG_d := hG_diff_pt z hz_Ioc (hboot z hz).1
      have hdr_eq : dr z - drt z =
          y_star ^ 2 * (z * r z * epH γ (r z) (w z) / rescaledG γ y_star z (r z) (w z)) -
            y_tilde ^ 2 * (z * rt z * epH γ (rt z) (wt z) /
              rescaledG γ y_tilde z (rt z) (wt z)) := by
        dsimp [dr, drt]; rw [epRhoRHS_def, epRhoRHS_def, rescaledG_def, rescaledG_def]; ring
      have hdw_eq : dw z - dwt z = -3 / z * (w z - wt z) -
          (y_star ^ 2 * (z * w z * epH γ (r z) (w z) / rescaledG γ y_star z (r z) (w z)) -
            y_tilde ^ 2 * (z * wt z * epH γ (rt z) (wt z) /
              rescaledG γ y_tilde z (rt z) (wt z))) := by
        dsimp [dw, dwt]; rw [epOmegaRHS_def, epOmegaRHS_def, rescaledG_def, rescaledG_def]
        field_simp [hys_pos.ne', hyt_pos.ne', hz_pos.ne']; ring
      have hdr_bd := hdr_eq ▸ rescaled_term_scale_le hγpos hγ2 hη hM hys_pos hyt_pos
        hy_star.2 hy_tilde.2 hz_pos hz_le_1 hr_le hrt_le hw_le hwt_le hG_ge hGt_ge hG_le rfl hG_d
        hK_G hK_Gy rfl rfl rfl rfl hr_le hrt_le (le_add_of_nonneg_right (abs_nonneg _))
      have hdw_main := rescaled_term_scale_le hγpos hγ2 hη hM hys_pos hyt_pos
        hy_star.2 hy_tilde.2 hz_pos hz_le_1 hr_le hrt_le hw_le hwt_le hG_ge hGt_ge hG_le rfl hG_d
        hK_G hK_Gy rfl rfl rfl rfl hw_le hwt_le (le_add_of_nonneg_left (abs_nonneg _))
      have hdw_lin : |-3 / z * (w z - wt z)| ≤ 3 / z₀ * g z := by
        rw [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hz_pos]
        exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hz₀ (hZ.1.trans hz_Ioc.1.le))
          (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _) (by positivity)
      have hdw_bd : |dw z - dwt z| ≤ 3 / z₀ * g z +
          yF ^ 2 * (C_I_g * g z + C_I_y * |y_star - y_tilde|) +
            (2 * yF * M * H_max / (η / 4)) * |y_star - y_tilde| := by
        rw [hdw_eq, add_assoc]; exact (abs_sub _ _).trans (add_le_add hdw_lin hdw_main)
      have hg_nn : 0 ≤ g z := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hy_nn : 0 ≤ |y_star - y_tilde| := abs_nonneg _
      have hsum_eq :
          yF ^ 2 * (C_I_g * g z + C_I_y * |y_star - y_tilde|) +
            (2 * yF * M * H_max / (η / 4)) * |y_star - y_tilde| +
          (3 / z₀ * g z + yF ^ 2 * (C_I_g * g z + C_I_y * |y_star - y_tilde|) +
            (2 * yF * M * H_max / (η / 4)) * |y_star - y_tilde|) =
          (2 * yF ^ 2 * C_I_g + 3 / z₀) * g z +
            (2 * yF ^ 2 * C_I_y + 4 * yF * M * H_max / (η / 4)) * |y_star - y_tilde| := by ring
      have hextra :
          (2 * yF ^ 2 * C_I_g + 3 / z₀) * g z +
            (2 * yF ^ 2 * C_I_y + 4 * yF * M * H_max / (η / 4)) * |y_star - y_tilde| ≤
          K_gron * g z + E_gron * |y_star - y_tilde| := by
        dsimp only [K_gron, E_gron]; linarith
      exact (add_le_add hdr_bd hdw_bd).trans (hsum_eq.trans_le hextra)
    have hg_res := gronwall_backwards_l1 hK_gron (mul_nonneg hE_gron.le (abs_nonneg _))
      (fun z hz ↦ ((hd_r z hz).sub (hd_rt z hz)).continuousWithinAt)
      (fun z hz ↦ ((hd_w z hz).sub (hd_wt z hz)).continuousWithinAt)
      (fun z hz ↦ (hd_r z hz).sub (hd_rt z hz))
      (fun z hz ↦ (hd_w z hz).sub (hd_wt z hz)) hdiff_bound
    intro z hz
    have hcoeff : g z₁ + E_gron * |y_star - y_tilde| / K_gron ≤ g z₁ + L * |y_star - y_tilde| := by
      rw [mul_div_right_comm]
      have hle := mul_le_mul_of_nonneg_right
        (show E_gron / K_gron ≤ L from le_max_right K_gron (E_gron / K_gron))
        (abs_nonneg (y_star - y_tilde))
      linarith
    exact (hg_res z hz).trans (mul_le_mul hcoeff (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left K_gron (E_gron / K_gron)) (sub_nonneg.mpr hz.2)))
      (Real.exp_pos _).le (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg hL_pos.le (abs_nonneg _))))
  have hgron_small : (g z₁ + L * |y_star - y_tilde|) * Real.exp (L * z₁) < ε_boot := by
    have h1 : g z₁ * Real.exp (L * z₁) < ε_boot / 2 := by
      have h := mul_lt_mul_of_pos_right hinit (Real.exp_pos (L * z₁))
      dsimp only [δ_init] at h
      linarith [show ε_boot / (2 * Real.exp (L * z₁)) * Real.exp (L * z₁) = ε_boot / 2 by
        field_simp [(Real.exp_pos _).ne']]
    have h2 : L * |y_star - y_tilde| * Real.exp (L * z₁) < ε_boot / 2 := by
      have h := mul_lt_mul_of_pos_left (lt_of_lt_of_le hy_diff (min_le_right _ _))
        (mul_pos hL_pos (Real.exp_pos (L * z₁)))
      linarith [show L * Real.exp (L * z₁) * (ε_boot / (2 * L * Real.exp (L * z₁))) =
        ε_boot / 2 by field_simp [hL_pos.ne', (Real.exp_pos _).ne']]
    linarith
  have hG_ge_half_of_g : ∀ z ∈ Set.Ioc Z z₁, g z ≤ ε_boot →
      η / 2 ≤ rescaledG γ y_tilde z (rt z) (wt z) := by
    intro z hz hgz
    have hdiff := hG_diff_pt z hz (hgz.trans ((min_le_left _ _).trans (by linarith)))
    have h1 : K_G * g z ≤ η / 8 := by
      have h := mul_le_mul_of_nonneg_left (hgz.trans (min_le_right _ _)) hK_G.le
      rwa [show K_G * (η / (8 * K_G)) = η / 8 by field_simp [hK_G.ne']] at h
    have h2 : K_Gy * |y_star - y_tilde| ≤ η / 8 := by
      have h := mul_le_mul_of_nonneg_left (hy_diff.le.trans (min_le_left _ _)) hK_Gy.le
      rwa [show K_Gy * (η / (8 * K_Gy)) = η / 8 by field_simp [hK_Gy.ne']] at h
    have hG_ge : η ≤ rescaledG γ y_star z (r z) (w z) :=
      (hbd _ ⟨mul_le_mul_of_nonneg_left (hZ.1.trans hz.1.le) hys_pos.le,
        mul_le_mul_of_nonneg_left hz.2 hys_pos.le⟩).1
    linarith [(abs_le.mp hdiff).2]
  have hg_boot : ∀ z ∈ Set.Ioc Z z₁, g z < ε_boot := by
    by_contra hnot; push Not at hnot
    obtain ⟨z_bad, hz_bad, hgz_bad⟩ := hnot
    let S_bad : Set ℝ := Set.Icc z_bad z₁ ∩ g ⁻¹' Set.Ici ε_boot
    have hS_ne : S_bad.Nonempty := ⟨z_bad, ⟨le_rfl, hz_bad.2⟩, hgz_bad⟩
    have hS_bdd : BddAbove S_bad := ⟨z₁, fun _ hz ↦ hz.1.2⟩
    let z_star : ℝ := sSup S_bad
    have hz_star_Icc : z_star ∈ Set.Icc z_bad z₁ :=
      ⟨le_csSup hS_bdd ⟨⟨le_rfl, hz_bad.2⟩, hgz_bad⟩, csSup_le hS_ne fun _ hz ↦ hz.1.2⟩
    have hmap_r : MapsTo (fun z ↦ y_star * z) (Set.Icc z_bad z₁)
        (Set.Icc (y_star * z₀) (y_star * z₁)) := fun z hz ↦
      ⟨mul_le_mul_of_nonneg_left (hZ.1.trans (hz_bad.1.le.trans hz.1)) hys_pos.le,
       mul_le_mul_of_nonneg_left hz.2 hys_pos.le⟩
    have hmap_rt : MapsTo (fun z ↦ y_tilde * z) (Set.Icc z_bad z₁)
        (Set.Ioc (y_tilde * Z) (y_tilde * z₁)) := fun z hz ↦
      ⟨mul_lt_mul_of_pos_left (lt_of_lt_of_le hz_bad.1 hz.1) hyt_pos,
       mul_le_mul_of_nonneg_left hz.2 hyt_pos.le⟩
    have hg_cont : ContinuousOn g (Set.Icc z_bad z₁) :=
      (((hsol.1.continuousOn.comp (continuousOn_const.mul continuousOn_id) hmap_r).sub
        (hsol_t.1.continuousOn.comp (continuousOn_const.mul continuousOn_id) hmap_rt)).abs).add
      (((hsol.2.1.continuousOn.comp (continuousOn_const.mul continuousOn_id) hmap_r).sub
        (hsol_t.2.1.continuousOn.comp (continuousOn_const.mul continuousOn_id) hmap_rt)).abs)
    have hz_star_S : z_star ∈ S_bad :=
      (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem hS_ne hS_bdd
    have hgz₁_lt : g z₁ < ε_boot := by
      have h1 : 1 ≤ Real.exp (L * z₁) :=
        Real.one_le_exp (mul_nonneg hL_pos.le (hz₀.trans hz₀₁).le)
      have hnn : 0 ≤ g z₁ + L * |y_star - y_tilde| :=
        add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hL_pos.le (abs_nonneg _))
      have hle1 : g z₁ ≤ g z₁ + L * |y_star - y_tilde| :=
        le_add_of_nonneg_right (mul_nonneg hL_pos.le (abs_nonneg _))
      exact (hle1.trans (le_mul_of_one_le_right hnn h1)).trans_lt hgron_small
    have hz_star_lt : z_star < z₁ :=
      (eq_or_lt_of_le hz_star_Icc.2).elim
        (fun h ↦ by linarith [show ε_boot ≤ g z₁ from h ▸ hz_star_S.2]) id
    have hg_le_above : ∀ z ∈ Set.Icc z_star z₁, g z ≤ ε_boot := fun z hz ↦ by
      rcases eq_or_lt_of_le hz.1 with rfl | hgt
      · exact ContinuousWithinAt.closure_le (s := Set.Ioc z_star z₁)
          (by rw [closure_Ioc hz_star_lt.ne]; exact ⟨le_rfl, hz_star_lt.le⟩)
          ((hg_cont z_star hz_star_Icc).mono fun t ht ↦ ⟨hz_star_Icc.1.trans ht.1.le, ht.2⟩)
          continuousWithinAt_const fun t ht ↦ by
            by_contra h; push Not at h
            linarith [le_csSup hS_bdd ⟨⟨hz_star_Icc.1.trans ht.1.le, ht.2⟩, h.le⟩, ht.1]
      · by_contra h; push Not at h
        linarith [le_csSup hS_bdd ⟨⟨hz_star_Icc.1.trans hgt.le, hz.2⟩, h.le⟩, hgt]
    have hboot_star : ∀ z ∈ Set.Icc z_star z₁,
        g z ≤ c_lb ∧ η / 4 ≤ rescaledG γ y_tilde z (rt z) (wt z) := fun z hz ↦ by
      have hG_half := hG_ge_half_of_g z ⟨lt_of_lt_of_le hz_bad.1 (hz_star_Icc.1.trans hz.1), hz.2⟩
        (hg_le_above z hz)
      exact ⟨(hg_le_above z hz).trans ((min_le_left _ _).trans (by linarith)), by linarith⟩
    have hbd_star := hgron_sub z_star ⟨lt_of_lt_of_le hz_bad.1 hz_star_Icc.1, hz_star_Icc.2⟩
      hboot_star z_star ⟨le_rfl, hz_star_Icc.2⟩
    have hz_star_pos : 0 < z_star :=
      lt_trans (lt_of_lt_of_le hz₀ hZ.1) (lt_of_lt_of_le hz_bad.1 hz_star_Icc.1)
    have hexp_le : Real.exp (L * (z₁ - z_star)) ≤ Real.exp (L * z₁) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hL_pos.le)
    have hlt_eps : g z_star < ε_boot :=
      hbd_star.trans_lt ((mul_le_mul_of_nonneg_left hexp_le
        (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_nonneg hL_pos.le (abs_nonneg _)))).trans_lt hgron_small)
    linarith [show ε_boot ≤ g z_star from hz_star_S.2]
  intro z hz
  have hboot_z : ∀ t ∈ Set.Icc z z₁,
      g t ≤ c_lb ∧ η / 4 ≤ rescaledG γ y_tilde t (rt t) (wt t) := fun t ht ↦ by
    have ht_Ioc : t ∈ Set.Ioc Z z₁ := ⟨lt_of_lt_of_le hz.1 ht.1, ht.2⟩
    have hG_half := hG_ge_half_of_g t ht_Ioc (hg_boot t ht_Ioc).le
    exact ⟨(hg_boot t ht_Ioc).le.trans ((min_le_left _ _).trans (by linarith)), by linarith⟩
  exact ⟨hgron_sub z hz hboot_z z ⟨le_rfl, hz.2⟩, hG_ge_half_of_g z hz (hg_boot z hz).le⟩

end RescaledGronwall

/-! ### 3. Concrete Non-Vacuity Witness on Perturbed Rescaled Subsonic Trajectories -/

section Witness

/-- Concrete witness instantiating `subsonic_rescaled_gronwall_stability` at $\gamma = 7/6$ on
$[1/4, 3/4]$ around the Friedman sonic point $y_F(7/6)$ with a genuinely perturbed parameter
$\tilde y_* \in [y_f(7/6), y_F(7/6))$ ($\tilde y_* < y_F(7/6)$), establishing a uniform positive
rescaled subsonicity lower bound $\tilde{\mathcal{G}}(z) \ge \eta / 2 > 0$. -/
theorem witness_rescaled_gronwall_friedman :
    let γ : ℝ := 7 / 6
    let yf : ℝ := farFieldSonicPoint γ
    let yF : ℝ := friedmanSonicPoint γ
    let η : ℝ := 7 / 16 * yF ^ 2 * friedmanOmega γ ^ 2
    0 < η ∧
    ∃ y_tilde ∈ Set.Icc yf yF, y_tilde < yF ∧
      ∀ z ∈ Set.Ioc (1 / 4 : ℝ) (3 / 4),
        η / 2 ≤ rescaledG γ y_tilde z friedmanRho (friedmanOmega γ) := by
  intro γ yf yF η
  have hγ1 : 1 < γ := by norm_num [γ]
  have hγ2 : γ < 4 / 3 := by norm_num [γ]
  have hyf_pos : 0 < yf := farFieldSonicPoint_pos hγ1 hγ2
  have hyf_lt_yF : yf < yF := farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2
  have hyF_pos : 0 < yF := hyf_pos.trans hyf_lt_yF
  have hω_pos : 0 < friedmanOmega γ := friedmanOmega_pos hγ2
  have hη_pos : 0 < η := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hyF_pos))
    (sq_pos_of_pos hω_pos)
  let M : ℝ := max friedmanRho (friedmanOmega γ) + 1
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (lt_of_lt_of_le hω_pos (le_max_right friedmanRho _)) (by dsimp [M]; linarith)
  obtain ⟨δ_param, hδ_param, δ_init, hδ_init, L, _, hstab⟩ :=
    subsonic_rescaled_gronwall_stability hγ1 hγ2
      (z₀ := 1 / 4) (z₁ := 3 / 4) (by norm_num) (by norm_num) (by norm_num) hη_pos hM_pos
  let y_tilde : ℝ := max yf (yF - δ_param / 2)
  have hyt_mem : y_tilde ∈ Set.Icc yf yF :=
    ⟨le_max_left _ _, max_le hyf_lt_yF.le (by linarith)⟩
  have hyt_lt : y_tilde < yF := max_lt hyf_lt_yF (by linarith)
  have hyt_pos : 0 < y_tilde := lt_of_lt_of_le hyf_pos hyt_mem.1
  have hy_diff : |yF - y_tilde| < δ_param := by
    rw [abs_of_nonneg (sub_nonneg.mpr hyt_lt.le)]
    linarith [le_max_right yf (yF - δ_param / 2)]
  have hsol_base := witness_friedman_subsonic_not_sonic.2.1
  have hsol_ref : IsEulerPoissonSolOn γ (Set.Icc (yF * (1 / 4)) (yF * (3 / 4)))
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega γ) :=
    isEulerPoissonSolOn_mono_sub hsol_base fun y hy ↦
      ⟨lt_of_lt_of_le (by positivity) hy.1, lt_of_le_of_lt hy.2 (by linarith)⟩
  have hsol_t : IsEulerPoissonSolOn γ (Set.Ioc (y_tilde * (1 / 4)) (y_tilde * (3 / 4)))
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega γ) :=
    isEulerPoissonSolOn_mono_sub hsol_base fun y hy ↦
      ⟨lt_trans (by positivity) hy.1, lt_of_le_of_lt hy.2 (by linarith)⟩
  have hsonic := isSonicPoint_friedman (by norm_num [γ]) hγ2
  rw [isSonicPoint_iff, epG_def, sub_eq_zero] at hsonic
  have hρ_le_M : friedmanRho ≤ M :=
    (le_max_left friedmanRho (friedmanOmega γ)).trans (by dsimp [M]; linarith)
  have hω_le_M : |friedmanOmega γ| ≤ M := by
    rw [abs_of_pos hω_pos]
    exact (le_max_right friedmanRho (friedmanOmega γ)).trans (by dsimp [M]; linarith)
  have hbd_ref : ∀ y ∈ Set.Icc (yF * (1 / 4)) (yF * (3 / 4)),
      η ≤ epG γ y friedmanRho (friedmanOmega γ) ∧ friedmanRho ≤ M ∧ |friedmanOmega γ| ≤ M := by
    intro y hy
    refine ⟨?_, hρ_le_M, hω_le_M⟩
    rw [epG_def, hsonic]
    have hy_nn : 0 ≤ y := le_trans (by positivity) hy.1
    have hy_sq : y ^ 2 ≤ (9 / 16) * yF ^ 2 := by nlinarith [hy.2]
    have hdiff : (7 / 16) * yF ^ 2 ≤ yF ^ 2 - y ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff (sq_nonneg (friedmanOmega γ))
    dsimp [η]; linarith
  have hres := hstab yF ⟨hyf_lt_yF.le, le_rfl⟩ y_tilde hyt_mem hy_diff (1 / 4)
    ⟨le_rfl, by norm_num⟩ (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega γ)
    (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega γ) hsol_ref hbd_ref hsol_t
    (fun _ _ ↦ ⟨hρ_le_M, hω_le_M⟩) (by simp [hδ_init])
  exact ⟨hη_pos, y_tilde, hyt_mem, hyt_lt, fun z hz ↦ (hres z hz).2⟩

end Witness

end Papers.arxiv_2107_12056
