/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "A Dynamical approach to
   Quasi-Analytic type Problems", arXiv:2103.16343v2, https://arxiv.org/abs/2103.16343v2. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16343.Lyapunov
public import Papers.arxiv_2103_16343.OneDim

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Multi-Dimensional Dynamical Flat-Function Vanishing (Theorem 2, `G.S.` Operators, and Example)

Formalization of Theorem 2, the multi-dimensional `G.S.` operator theorem at a
hyperbolic sink or source, the radial Example, and the 2D rotational-source non-vacuity witness for
Ali Taghavi, *"A Dynamical Approach to Quasi-Analytic type Problems"* (`arXiv:2103.16343v2`):

1. **Multi-dimensional `G.S.` operator theorem (`isGSOperatorAt_of_isHyperbolicSink`,
   `isGSOperatorAt_of_isHyperbolicSource`)**:
   the derivational operator `D(f) = X.f` is a `G.S.` operator at `0` whenever `0` is a
   hyperbolic sink or hyperbolic source of a `C^1` vector field `X` (`main.tex`, line 126).
2. **Theorem 2 (`multidim_vanishing_of_flat`)**:
   if `h` is `C^1` on `ball 0 R` with `⟪h x, x⟫ > 0` for `x ∈ ball 0 R \ {0}` and all eigenvalues
   of `Jh(0)` have positive real part, then every `C^1` function `f` on `ball 0 R` flat at `0`
   satisfying `|∑ i, h_i(x) ∂ᵢf(x)| ≤ c |f(x)|` vanishes identically on `ball 0 R` (proved via the
   global Lyapunov ball forward flow in `Papers.arxiv_2103_16343.Lyapunov` and local hyperbolic
   sink contraction in `Papers.arxiv_2103_16343.HyperbolicSink`).
3. **Radial Example and Formalization-Note Counterexample (`example_radial_vanishing`,
   `counterexample_printed_example_bound`)**:
   proof of the radial Example (`h(x) = x`) under the corrected inequality
   `|∑ i, xᵢ ∂ᵢf(x)| ≤ c |f(x)|`, together with a smooth flat counterexample
   `f(x) = expNegInvGlue (‖x‖ ^ 2)` refuting both the misprinted bound `|∑ i, xᵢ ∂ᵢf(x)| ≤ c |x|`
   in the Example (`main.tex`, line 47) and the literal printed `|D(f)(x)| ≤ c|x|` in the `G.S.`
   operator discussion (`main.tex`, line 126) on every neighborhood of `0`.
4. **Intended-domain non-vacuity witness (`witness_multidim_rotational_source`)**:
   explicit non-radial 2D rotational-expansion vector field `h(x₁, x₂) = (x₁ - x₂, x₁ + x₂)`
   satisfying all hypotheses of Theorem 2 (`multidim_vanishing_of_flat`), `IsHyperbolicSource`,
   `IsHyperbolicSink`, `IsLyapunovFunction`, and `IsGSOperatorAt`.

## Main declarations

* `Papers.arxiv_2103_16343.isGSOperatorAt_of_isHyperbolicSink`,
  `Papers.arxiv_2103_16343.isGSOperatorAt_of_isHyperbolicSource`: `G.S.` operator property at a
  hyperbolic sink or source (`main.tex`, line 126).
* `Papers.arxiv_2103_16343.multidim_vanishing_of_flat`: Theorem 2.
* `Papers.arxiv_2103_16343.example_radial_vanishing`: radial Example (`main.tex`, lines 46–48).
* `Papers.arxiv_2103_16343.counterexample_printed_example_bound`: counterexample showing that
  replacing `c |f(x)|` by `c |x|` in the Example (`main.tex`, line 47) and `G.S.` operator
  definition (`main.tex`, line 126) fails on every neighborhood of `0`.
* `Papers.arxiv_2103_16343.witness_multidim_rotational_source`: 2D rotational-expansion witness
  inhabiting all Theorem 2, hyperbolicity, Lyapunov, and `G.S.` operator hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2103.16343v2`):
  * Theorem 2 (lines 43–44) and Proof of Theorem 2 (lines 104–119):
    `multidim_vanishing_of_flat`.
  * Section "Discussions and further Researches" (line 126): `isGSOperatorAt_of_isHyperbolicSink`,
    `isGSOperatorAt_of_isHyperbolicSource`.
  * Example (lines 46–48): `example_radial_vanishing`, `counterexample_printed_example_bound`.

## Formalization notes

* `main.tex`, lines 47 and 126: the inequality is printed as
  `|∑ i, xᵢ ∂ᵢf(x)| ≤ c|x|` (and `|D(f)(x)| ≤ c|x|`) rather
  than `≤ c|f(x)|`. `counterexample_printed_example_bound` formalizes the counterexample
  `f(x) = expNegInvGlue (‖x‖ ^ 2)` (not vanishing near `0`), and `example_radial_vanishing` proves
  the intended claim under `≤ c |f(x)|`. See `README.md#formalization-notes`.
-/

noncomputable section

public section

open Filter Metric Set Topology
open scoped ContDiff Manifold NNReal RealInnerProductSpace

namespace Papers.arxiv_2103_16343

section Helpers

variable {n : ℕ}

/-- Along a forward trajectory on `[0, ∞)` satisfying `|u'(t)| ≤ c * |u(t)|`, positive initial
value `0 < u 0` persists as `u 0 * Real.exp (-c * t) ≤ u t` for all `t ≥ 0`. -/
private lemma exp_lower_bound_of_abs_deriv_le {u u' : ℝ → ℝ} {c : ℝ}
    (hu_cont : ContinuousOn u (Ici 0))
    (hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t)
    (hu_ineq : ∀ t ∈ Ioi (0 : ℝ), |u' t| ≤ c * |u t|)
    (hu0 : 0 < u 0) :
    ∀ t ∈ Ici (0 : ℝ), u 0 * Real.exp (-c * t) ≤ u t := by
  have hpos_all : ∀ t ∈ Ici (0 : ℝ), 0 < u t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁_nonneg, ht₁_le⟩ := hnot
    let Z₁ : Set ℝ := {t ∈ Icc (0 : ℝ) t₁ | u t ≤ 0}
    have hZ₁_closed : IsClosed Z₁ :=
      (hu_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZ₁_comp : IsCompact Z₁ := isCompact_Icc.of_isClosed_subset hZ₁_closed fun _ ht ↦ ht.1
    have hZ₁_ne : Z₁.Nonempty := ⟨t₁, ⟨ht₁_nonneg, le_rfl⟩, ht₁_le⟩
    obtain ⟨t₀, ht₀_mem, ht₀_least⟩ := hZ₁_comp.exists_isLeast hZ₁_ne
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_mem.1.1 fun h ↦ ?_
      have h2 := ht₀_mem.2
      rw [← h] at h2
      linarith
    have hu_pos_ioo : ∀ s ∈ Ioo 0 t₀, 0 < u s := by
      intro s hs
      by_contra hle
      push Not at hle
      have hs_mem : s ∈ Z₁ := ⟨⟨hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩, hle⟩
      have hs_ge : t₀ ≤ s := ht₀_least hs_mem
      linarith [hs.2]
    have hgr := gronwall_const (u := fun s ↦ -u s) (u' := fun s ↦ -u' s) (c := -c)
      ht₀_mem.1.1 (hu_cont.mono Icc_subset_Ici_self).neg
      (fun s hs ↦ (hu_deriv s hs.1).neg)
      (fun s hs ↦ by
        have h1 : -u' s ≤ |u' s| := neg_le_abs _
        have h2 : |u' s| ≤ c * |u s| := hu_ineq s hs.1
        have h3 : |u s| = u s := abs_of_pos (hu_pos_ioo s hs)
        rw [h3] at h2
        linarith)
      t₀ (right_mem_Icc.mpr ht₀_mem.1.1)
    simp only [sub_zero] at hgr
    have hpos_lhs : 0 < u 0 * Real.exp (-c * t₀) := mul_pos hu0 (Real.exp_pos _)
    linarith [ht₀_mem.2]
  intro t ht
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | ht_pos
  · simp
  · have hgr := gronwall_const (u := fun s ↦ -u s) (u' := fun s ↦ -u' s) (c := -c)
      ht_pos.le (hu_cont.mono Icc_subset_Ici_self).neg
      (fun s hs ↦ (hu_deriv s hs.1).neg)
      (fun s hs ↦ by
        have h1 : -u' s ≤ |u' s| := neg_le_abs _
        have h2 : |u' s| ≤ c * |u s| := hu_ineq s hs.1
        have h3 : |u s| = u s := abs_of_pos (hpos_all s hs.1.le)
        rw [h3] at h2
        linarith)
      t (right_mem_Icc.mpr ht_pos.le)
    simp only [sub_zero] at hgr
    linarith

/-- If `f` is smooth and flat at `0` on `EuclideanSpace ℝ (Fin n)` and `φ t → 0` as `t → +∞` with
`‖φ t‖ ≤ M * Real.exp (-lam * t)` (`M ≥ 0`, `lam > 0`), then `f (φ t)` cannot dominate
`a * Real.exp (-c * t)` (`a > 0`) for large `t`. -/
private lemma not_exp_lower_bound_of_isFlatAt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hflat : ContDiff.IsFlatAt f 0)
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ_tend : Tendsto φ atTop (𝓝 0))
    {M lam a c : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam) (ha : 0 < a)
    (hbound : ∀ t ∈ Ici (0 : ℝ),
      a * Real.exp (-c * t) ≤ f (φ t) ∧ ‖φ t‖ ≤ M * Real.exp (-lam * t)) :
    False := by
  have hf0 : f 0 = 0 := by simpa using congr_arg norm (hflat.2 0)
  obtain ⟨k, hk⟩ := exists_nat_gt (c / lam)
  have hck : c < (k : ℝ) * lam := (div_lt_iff₀ hlam).mp hk
  have hMk_pos : 0 < (M + 1) ^ k := pow_pos (by linarith) k
  have hlim_flat := (hflat.1.forall_iteratedFDeriv_eq_zero_iff_tendsto_div_pow.mp hflat.2).2 k
  have hne_ev : ∀ᶠ t : ℝ in atTop, φ t ≠ 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht h0
    have hpos : 0 < f (φ t) := lt_of_lt_of_le (mul_pos ha (Real.exp_pos _)) (hbound t ht).1
    rw [h0, hf0] at hpos
    exact lt_irrefl 0 hpos
  have htend_nhdsWithin : Tendsto φ atTop (𝓝[≠] (0 : EuclideanSpace ℝ (Fin n))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_tend, hne_ev⟩
  have hratio_zero : Tendsto (fun t : ℝ ↦ ‖f (φ t)‖ / ‖φ t - 0‖ ^ k) atTop (𝓝 0) :=
    hlim_flat.comp htend_nhdsWithin
  have hratio_ge : ∀ᶠ t : ℝ in atTop,
      (a / (M + 1) ^ k) * Real.exp (((k : ℝ) * lam - c) * t) ≤
        ‖f (φ t)‖ / ‖φ t - 0‖ ^ k := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hne_ev] with t ht hne
    obtain ⟨hft, hφt⟩ := hbound t ht
    have hφ_pos : 0 < ‖φ t‖ := norm_pos_iff.mpr hne
    have hf_pos : 0 < f (φ t) := lt_of_lt_of_le (mul_pos ha (Real.exp_pos _)) hft
    have hpow_le : ‖φ t‖ ^ k ≤ (M + 1) ^ k * Real.exp (-((k : ℝ) * lam * t)) := by
      have h1 : ‖φ t‖ ≤ (M + 1) * Real.exp (-lam * t) :=
        hφt.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      calc ‖φ t‖ ^ k ≤ ((M + 1) * Real.exp (-lam * t)) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) h1 k
        _ = (M + 1) ^ k * (Real.exp (-lam * t)) ^ k := mul_pow _ _ k
        _ = (M + 1) ^ k * Real.exp (-((k : ℝ) * lam * t)) := by
            rw [← Real.exp_nat_mul]
            congr 2
            ring
    rw [sub_zero, Real.norm_of_nonneg hf_pos.le]
    calc (a / (M + 1) ^ k) * Real.exp (((k : ℝ) * lam - c) * t)
        = (a / (M + 1) ^ k) * (Real.exp (-c * t) / Real.exp (-((k : ℝ) * lam * t))) := by
          rw [← Real.exp_sub]
          congr 2
          ring
      _ = (a * Real.exp (-c * t)) / ((M + 1) ^ k * Real.exp (-((k : ℝ) * lam * t))) :=
          div_mul_div_comm _ _ _ _
      _ ≤ f (φ t) / ((M + 1) ^ k * Real.exp (-((k : ℝ) * lam * t))) :=
          div_le_div_of_nonneg_right hft (by positivity)
      _ ≤ f (φ t) / ‖φ t‖ ^ k :=
          div_le_div_of_nonneg_left hf_pos.le (pow_pos hφ_pos k) hpow_le
  have hblow : Tendsto (fun t : ℝ ↦ (a / (M + 1) ^ k) * Real.exp (((k : ℝ) * lam - c) * t))
      atTop atTop :=
    Tendsto.const_mul_atTop (div_pos ha hMk_pos)
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hck)))
  have htop : Tendsto (fun t : ℝ ↦ ‖f (φ t)‖ / ‖φ t - 0‖ ^ k) atTop atTop :=
    tendsto_atTop_mono' atTop hratio_ge hblow
  exact not_tendsto_nhds_of_tendsto_atTop htop 0 hratio_zero

end Helpers

/-! ### 1. Multi-Dimensional `G.S.` Operator Theorem (`arXiv:2103.16343v2`, Section 3) -/

section GSOperator

variable {n : ℕ}

/-- **Multi-dimensional `G.S.` operator theorem at a hyperbolic sink (`arXiv:2103.16343v2`,
line 126)**: if `X` is `C^1` on an open neighborhood `U` of `0 ∈ EuclideanSpace ℝ (Fin n)` and
`0` is a hyperbolic sink of `X`, then `derivationalOp X` is a `G.S.` operator at `0`. -/
theorem isGSOperatorAt_of_isHyperbolicSink
    {U : Set (EuclideanSpace ℝ (Fin n))} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U)
    (hX : ContDiffOn ℝ 1 X U) (hsink : IsHyperbolicSink X 0) :
    IsGSOperatorAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (derivationalOp X) 0 := by
  rw [isGSOperatorAt_modelSpace_iff]
  intro f c hflat hineq
  obtain ⟨W_f, hWf_nhds, hWf_cd⟩ :=
    hflat.1.contDiffOn (m := (1 : ℕ)) (WithTop.coe_le_coe.mpr le_top) (by simp)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp hWf_nhds
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.nhds_basis_ball.mem_iff.mp hineq
  let U' : Set (EuclideanSpace ℝ (Fin n)) := U ∩ ball 0 (min r₁ r₂)
  have hU'_open : IsOpen U' := hU.inter isOpen_ball
  have hU'_0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U' := ⟨h0, mem_ball_self (lt_min hr₁ hr₂)⟩
  obtain ⟨V, hV_open, hV0, _, θ, lam, hθ, hlam, hex_traj⟩ :=
    hyperbolicSink_exists_exp_decay hU'_open hU'_0 (hX.mono inter_subset_left) hsink
  filter_upwards [hV_open.mem_nhds hV0] with x hxV
  by_contra hfx_ne
  obtain ⟨φ, hφ0, hφ_ic, hφ_U', hφ_dec, _⟩ := hex_traj x hxV
  simp only [sub_zero] at hφ_dec
  have hφ_tend : Tendsto φ atTop (𝓝 0) := by
    have hmul_tend : Tendsto (fun t : ℝ ↦ θ * Real.exp (-lam * t) * ‖x‖) atTop (𝓝 0) := by
      have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
      simpa using (hexp_tend.const_mul θ).mul_const ‖x‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hφ_dec t ht) hmul_tend)
  have hφ_cont : ContinuousOn φ (Ici 0) := hφ_ic.continuousOn
  have hf_diff_traj : ∀ t ∈ Ici (0 : ℝ), DifferentiableAt ℝ f (φ t) := by
    intro t ht
    have hmem1 : φ t ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ :=
      ball_subset_ball (min_le_left r₁ r₂) (hφ_U' t ht).2
    exact (hWf_cd.differentiableOn one_ne_zero (φ t) (hball₁ hmem1)).differentiableAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hmem1) hball₁)
  suffices hpos_case : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff.IsFlatAt g 0 →
      (∀ t ∈ Ici (0 : ℝ), DifferentiableAt ℝ g (φ t)) →
      (∀ t ∈ Ici (0 : ℝ), |derivationalOp X g (φ t)| ≤ c * |g (φ t)|) →
      0 < g x → False by
    rcases lt_or_gt_of_ne hfx_ne with hneg | hpos
    · refine hpos_case (-f)
        ⟨hflat.1.neg, fun k ↦ by simp [iteratedFDeriv_neg, hflat.2 k]⟩
        (fun t ht ↦ (hf_diff_traj t ht).neg) (fun t ht ↦ ?_) (neg_pos.mpr hneg)
      have hop_neg : derivationalOp X (-f) (φ t) = -derivationalOp X f (φ t) := by
        rw [derivationalOp_eq_fderiv, derivationalOp_eq_fderiv, fderiv_neg]
        simp
      rw [hop_neg, Pi.neg_apply, abs_neg, abs_neg]
      exact hball₂ (ball_subset_ball (min_le_right r₁ r₂) (hφ_U' t ht).2)
    · exact hpos_case f hflat hf_diff_traj
        (fun t ht ↦ hball₂ (ball_subset_ball (min_le_right r₁ r₂) (hφ_U' t ht).2)) hpos
  intro g hg_flat hg_diff hg_ineq hgx_pos
  let u : ℝ → ℝ := fun t ↦ g (φ t)
  have hu_cont : ContinuousOn u (Ici 0) :=
    ContinuousOn.comp (fun y hy ↦ by
      rcases hy with ⟨t, ht, rfl⟩
      exact (hg_diff t ht).continuousAt.continuousWithinAt) hφ_cont (mapsTo_image φ (Ici 0))
  have hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (derivationalOp X g (φ t)) t :=
    fun t ht ↦ hasDerivAt_comp_integralCurve hφ_ic (Ici_mem_nhds ht) (hg_diff t ht.le)
  have hu0 : 0 < u 0 := by simpa [u, hφ0] using hgx_pos
  have hlow := exp_lower_bound_of_abs_deriv_le hu_cont hu_deriv (fun t ht ↦ hg_ineq t ht.le) hu0
  refine not_exp_lower_bound_of_isFlatAt hg_flat hφ_tend
    (M := θ * ‖x‖) (lam := lam) (a := u 0) (c := c)
    (by positivity) hlam hu0 fun t ht ↦ ⟨hlow t ht, ?_⟩
  calc ‖φ t‖ ≤ θ * Real.exp (-lam * t) * ‖x‖ := hφ_dec t ht
    _ = θ * ‖x‖ * Real.exp (-lam * t) := by ring

/-- **Multi-dimensional `G.S.` operator theorem at a hyperbolic source (`arXiv:2103.16343v2`,
line 126)**: if `X` is `C^1` on an open neighborhood `U` of `0 ∈ EuclideanSpace ℝ (Fin n)` and
`0` is a hyperbolic source of `X`, then `derivationalOp X` is a `G.S.` operator at `0`. -/
theorem isGSOperatorAt_of_isHyperbolicSource
    {U : Set (EuclideanSpace ℝ (Fin n))} {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U)
    (hX : ContDiffOn ℝ 1 X U) (hsource : IsHyperbolicSource X 0) :
    IsGSOperatorAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (derivationalOp X) 0 := by
  rw [isGSOperatorAt_modelSpace_iff]
  intro f c hflat hineq
  have hsink : IsHyperbolicSink (-X) 0 :=
    (isHyperbolicSource_iff_neg_isHyperbolicSink X 0).mp hsource
  refine (isGSOperatorAt_modelSpace_iff (derivationalOp (-X)) 0).mp
    (isGSOperatorAt_of_isHyperbolicSink hU h0 hX.neg hsink) f c hflat ?_
  filter_upwards [hineq] with x hx
  have hop_neg : derivationalOp (-X) f x = -derivationalOp X f x := by
    rw [derivationalOp_def, derivationalOp_def]
    simp
  change |derivationalOp (-X) f x| ≤ c * |f x|
  rw [hop_neg, abs_neg]
  exact hx

end GSOperator

/-! ### 2. Theorem 2, Radial Example, and Formalization-Note Counterexample -/

section Theorem2

variable {n : ℕ}

/-- **Theorem 2 (`arXiv:2103.16343v2`, lines 43–44)**: let `U = ball 0 R` (`R > 0`)
be an open ball around `0 ∈ EuclideanSpace ℝ (Fin n)` and let `h : U → EuclideanSpace ℝ (Fin n)`
be a `C^1` map satisfying `⟪h x, x⟫ > 0` for all `x ∈ U \ {0}` and such that every complex
eigenvalue of the Jacobian matrix `Jh(0)` has positive real part. If `f : U → ℝ` is `C^1` on `U`,
flat at `0` (`ContDiff.IsFlatAt f 0`), and satisfies `|∑ i, h_i(x) ∂ᵢf(x)| ≤ c |f(x)|` on `U`,
then `f x = 0` for every `x ∈ U`. -/
theorem multidim_vanishing_of_flat {R c : ℝ} (hR : 0 < R)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : ContDiffOn ℝ 1 h (ball 0 R))
    (hinner : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, x ≠ 0 → 0 < ⟪h x, x⟫)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLin' ((jacobianMatrix h 0).map (algebraMap ℝ ℂ))) μ → 0 < μ.re)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (ball 0 R))
    (hflat : ContDiff.IsFlatAt f 0)
    (hineq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, |derivationalOp h f x| ≤ c * |f x|) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, f x = 0 := by
  -- First deduce `h 0 = 0` from continuity of `h` and `⟪h x, x⟫ > 0` on `ball 0 R \ {0}`.
  have hh0 : h 0 = 0 := by
    ext i
    let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have hei_ne : ei ≠ 0 := by
      intro h0
      have := congr_fun (congr_arg WithLp.ofLp h0) i
      simp [ei] at this
    have hei_norm : ‖ei‖ = 1 := by simp [ei]
    have hh_cont0 : ContinuousAt h 0 :=
      (hh.continuousOn).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
    have h_nonneg : 0 ≤ ⟪h 0, ei⟫ := by
      have htend : Tendsto (fun t : ℝ ↦ ⟪h (t • ei), ei⟫) (𝓝[>] 0) (𝓝 ⟪h 0, ei⟫) := by
        have hc : ContinuousAt (fun t : ℝ ↦ ⟪h (t • ei), ei⟫) (0 : ℝ) := by
          have hcurve : ContinuousAt (fun t : ℝ ↦ t • ei) (0 : ℝ) :=
            (continuousAt_id (x := (0 : ℝ))).smul (continuousAt_const (x := (0 : ℝ)))
          have hh0_smul : ContinuousAt h ((0 : ℝ) • ei) := by simpa using hh_cont0
          have hcomp : ContinuousAt (fun t : ℝ ↦ h (t • ei)) (0 : ℝ) :=
            ContinuousAt.comp (g := h) (f := fun t : ℝ ↦ t • ei) hh0_smul hcurve
          exact hcomp.inner continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with t ht
      have hmem : t • ei ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        rw [mem_ball, dist_zero_right, norm_smul, hei_norm, mul_one, Real.norm_eq_abs,
          abs_of_pos ht.1]
        exact ht.2
      have hne : t • ei ≠ 0 := smul_ne_zero ht.1.ne' hei_ne
      have hpos := hinner (t • ei) hmem hne
      rw [real_inner_smul_right] at hpos
      exact ((mul_pos_iff_of_pos_left ht.1).mp hpos).le
    have h_nonpos : ⟪h 0, ei⟫ ≤ 0 := by
      have htend : Tendsto (fun t : ℝ ↦ ⟪h ((-t) • ei), ei⟫) (𝓝[>] 0) (𝓝 ⟪h 0, ei⟫) := by
        have hc : ContinuousAt (fun t : ℝ ↦ ⟪h ((-t) • ei), ei⟫) (0 : ℝ) := by
          have hcurve : ContinuousAt (fun t : ℝ ↦ (-t) • ei) (0 : ℝ) :=
            (continuousAt_id (x := (0 : ℝ))).neg.smul (continuousAt_const (x := (0 : ℝ)))
          have hh0_smul : ContinuousAt h ((-0 : ℝ) • ei) := by simpa using hh_cont0
          have hcomp : ContinuousAt (fun t : ℝ ↦ h ((-t) • ei)) (0 : ℝ) :=
            ContinuousAt.comp (g := h) (f := fun t : ℝ ↦ (-t) • ei) hh0_smul hcurve
          exact hcomp.inner continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with t ht
      have hmem : (-t) • ei ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        rw [mem_ball, dist_zero_right, norm_smul, hei_norm, mul_one, Real.norm_eq_abs,
          abs_neg, abs_of_pos ht.1]
        exact ht.2
      have hne : (-t) • ei ≠ 0 := smul_ne_zero (neg_ne_zero.mpr ht.1.ne') hei_ne
      have hpos := hinner ((-t) • ei) hmem hne
      rw [real_inner_smul_right] at hpos
      have hneg_t : -t < 0 := neg_lt_zero.mpr ht.1
      have : ⟪h ((-t) • ei), ei⟫ < 0 := by nlinarith
      exact this.le
    have hi : ⟪h 0, ei⟫ = h 0 i := by
      simp [ei, PiLp.inner_apply, PiLp.single_apply]
    have h0i : (0 : EuclideanSpace ℝ (Fin n)) i = 0 := rfl
    rw [h0i]
    linarith
  let Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := -h
  have hY_cd : ContDiffOn ℝ 1 Y (ball 0 R) := hh.neg
  have hY0 : Y 0 = 0 := by simp [Y, hh0]
  have hY_lyap : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, x ≠ 0 → ⟪Y x, x⟫ < 0 := by
    intro x hx hne
    simpa [Y, inner_neg_left] using hinner x hx hne
  have hsource : IsHyperbolicSource h 0 := by
    refine ⟨(hh.differentiableOn one_ne_zero 0 (mem_ball_self hR)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self hR)), hh0, fun μ hμ ↦ ?_⟩
    exact heig μ ((hasEigenvalue_jacobianMatrix_iff h 0 μ).mpr hμ)
  have hsink : IsHyperbolicSink Y 0 := (isHyperbolicSource_iff_neg_isHyperbolicSink h 0).mp hsource
  obtain ⟨V, hV_open, hV0, _, θ, lam, hθ, hlam, hex_traj⟩ :=
    hyperbolicSink_exists_exp_decay isOpen_ball (mem_ball_self hR) hY_cd hsink
  intro p hp
  by_contra hfp_ne
  obtain ⟨φ, hφ0, hφ_ic, hφ_norm_le, _, hφ_tend, _⟩ :=
    lyapunov_ball_exists_forward_flow hY_cd hY0 hY_lyap hp
  have hp_norm : ‖p‖ < R := by simpa [mem_ball, dist_zero_right] using hp
  have hφ_ball : ∀ t ∈ Ici (0 : ℝ), φ t ∈ ball 0 R := by
    intro t ht
    rw [mem_ball, dist_zero_right]
    exact (hφ_norm_le t ht).trans_lt hp_norm
  have hφ_cont : ContinuousOn φ (Ici 0) := hφ_ic.continuousOn
  have hf_diff_traj : ∀ t ∈ Ici (0 : ℝ), DifferentiableAt ℝ f (φ t) := fun t ht ↦
    (hf1.differentiableOn one_ne_zero (φ t) (hφ_ball t ht)).differentiableAt
      (isOpen_ball.mem_nhds (hφ_ball t ht))
  suffices hpos_case : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff.IsFlatAt g 0 →
      (∀ t ∈ Ici (0 : ℝ), DifferentiableAt ℝ g (φ t)) →
      (∀ t ∈ Ici (0 : ℝ), |derivationalOp Y g (φ t)| ≤ c * |g (φ t)|) →
      0 < g p → False by
    rcases lt_or_gt_of_ne hfp_ne with hneg | hpos
    · refine hpos_case (-f)
        ⟨hflat.1.neg, fun k ↦ by simp [iteratedFDeriv_neg, hflat.2 k]⟩
        (fun t ht ↦ (hf_diff_traj t ht).neg) (fun t ht ↦ ?_) (neg_pos.mpr hneg)
      have hop_neg : derivationalOp Y (-f) (φ t) = derivationalOp h f (φ t) := by
        rw [derivationalOp_eq_fderiv, derivationalOp_eq_fderiv, fderiv_neg]
        simp [Y]
      rw [hop_neg, Pi.neg_apply, abs_neg]
      exact hineq (φ t) (hφ_ball t ht)
    · refine hpos_case f hflat hf_diff_traj (fun t ht ↦ ?_) hpos
      have hop_neg : derivationalOp Y f (φ t) = -derivationalOp h f (φ t) := by
        rw [derivationalOp_def, derivationalOp_def]
        simp [Y]
      rw [hop_neg, abs_neg]
      exact hineq (φ t) (hφ_ball t ht)
  intro g hg_flat hg_diff hg_ineq hgp_pos
  let u : ℝ → ℝ := fun t ↦ g (φ t)
  have hu_cont : ContinuousOn u (Ici 0) :=
    ContinuousOn.comp (fun y hy ↦ by
      rcases hy with ⟨t, ht, rfl⟩
      exact (hg_diff t ht).continuousAt.continuousWithinAt) hφ_cont (mapsTo_image φ (Ici 0))
  have hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (derivationalOp Y g (φ t)) t :=
    fun t ht ↦ hasDerivAt_comp_integralCurve hφ_ic (Ici_mem_nhds ht) (hg_diff t ht.le)
  have hu0 : 0 < u 0 := by simpa [u, hφ0] using hgp_pos
  have hlow := exp_lower_bound_of_abs_deriv_le hu_cont hu_deriv (fun t ht ↦ hg_ineq t ht.le) hu0
  -- Choose `T₀ ≥ 0` so that `φ T₀ ∈ V`, and identify `s ↦ φ (T₀ + s)` with the unique sink flow.
  obtain ⟨T₀_raw, hT₀_raw⟩ :=
    eventually_atTop.mp (hφ_tend.eventually (hV_open.mem_nhds hV0))
  let T₀ : ℝ := max T₀_raw 0
  have hT₀_nonneg : 0 ≤ T₀ := le_max_right _ _
  have hφT₀_V : φ T₀ ∈ V := hT₀_raw T₀ (le_max_left _ _)
  obtain ⟨φ_V, _, _, _, hφV_dec, hφV_uniq⟩ := hex_traj (φ T₀) hφT₀_V
  simp only [sub_zero] at hφV_dec
  let ψ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ φ (T₀ + s)
  have h0_ψ : ψ 0 = φ T₀ := by simp [ψ]
  have hψ_ic : IsIntegralCurveOn ψ (fun _ ↦ Y) (Ici 0) := by
    intro s hs
    have hshift : HasDerivWithinAt (fun r : ℝ ↦ T₀ + r) 1 (Ici 0) s :=
      ((hasDerivAt_id s).const_add T₀).hasDerivWithinAt
    have hmap : MapsTo (fun r : ℝ ↦ T₀ + r) (Ici 0) (Ici 0) :=
      fun r hr ↦ add_nonneg hT₀_nonneg hr
    exact (HasDerivWithinAt.scomp s
      (hφ_ic (T₀ + s) (add_nonneg hT₀_nonneg hs)) hshift hmap).congr_deriv (one_smul _ _)
  have hψ_eq : EqOn ψ φ_V (Ici 0) := hφV_uniq ψ h0_ψ hψ_ic
  have hψ_decay : ∀ s ∈ Ici (0 : ℝ), ‖ψ s‖ ≤ θ * Real.exp (-lam * s) * ‖φ T₀‖ := fun s hs ↦ by
    rw [hψ_eq hs]
    exact hφV_dec s hs
  have hψ_tend : Tendsto ψ atTop (𝓝 0) :=
    hφ_tend.comp (tendsto_atTop_add_const_left atTop T₀ tendsto_id)
  have hq_pos : 0 < u 0 * Real.exp (-c * T₀) := mul_pos hu0 (Real.exp_pos _)
  refine not_exp_lower_bound_of_isFlatAt hg_flat hψ_tend
    (M := θ * ‖φ T₀‖) (lam := lam) (a := u 0 * Real.exp (-c * T₀)) (c := c)
    (by positivity) hlam hq_pos fun s hs ↦ ⟨?_, ?_⟩
  · have h1 := hlow (T₀ + s) (add_nonneg hT₀_nonneg hs)
    calc (u 0 * Real.exp (-c * T₀)) * Real.exp (-c * s)
        = u 0 * Real.exp (-c * (T₀ + s)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ g (ψ s) := h1
  · calc ‖ψ s‖ ≤ θ * Real.exp (-lam * s) * ‖φ T₀‖ := hψ_decay s hs
      _ = θ * ‖φ T₀‖ * Real.exp (-lam * s) := by ring

/-- **Repaired Example (`arXiv:2103.16343v2`, lines 46–48)**: if `f : EuclideanSpace ℝ (Fin n) → ℝ`
is smooth (`ContDiff ℝ ∞ f`), flat at `0` (`ContDiff.IsFlatAt f 0`), and satisfies
`|∑ i, x_i ∂ᵢf(x)| ≤ c |f(x)|` for some `c : ℝ` and all `x ∈ EuclideanSpace ℝ (Fin n)`, then
`f x = 0` for all `x`. -/
theorem example_radial_vanishing {c : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hflat : ContDiff.IsFlatAt f 0)
    (hineq : ∀ x : EuclideanSpace ℝ (Fin n), |derivationalOp id f x| ≤ c * |f x|) :
    ∀ x : EuclideanSpace ℝ (Fin n), f x = 0 := by
  intro x
  let R : ℝ := ‖x‖ + 1
  have hR : 0 < R := by positivity
  have hx_mem : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [mem_ball, dist_zero_right]
    linarith
  let idE : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := id
  have hid_cd : ContDiffOn ℝ 1 idE (ball 0 R) := contDiff_id.contDiffOn
  have hid_inner : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, y ≠ 0 → 0 < ⟪idE y, y⟫ := by
    intro y _ hy
    change 0 < ⟪y, y⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hid_eig : ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLin' ((jacobianMatrix idE 0).map (algebraMap ℝ ℂ))) μ → 0 < μ.re := by
    intro μ hμ
    rw [hasEigenvalue_jacobianMatrix_iff] at hμ
    rw [Module.End.hasEigenvalue_iff] at hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hbase1 : ((fderiv ℝ idE 0).toLinearMap.baseChange ℂ) = LinearMap.id := by
      ext w
      simp [idE, fderiv_id]
    rw [hbase1, LinearMap.id_apply] at hv_mem
    have hμ1 : μ = 1 := by
      have hsub : (μ - (1 : ℂ)) • v = 0 := by
        rw [sub_smul, one_smul, ← hv_mem, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | hv0
      · exact sub_eq_zero.mp h0
      · exact absurd hv0 hv_ne
    rw [hμ1]
    simp
  exact multidim_vanishing_of_flat hR hid_cd hid_inner hid_eig
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hflat
    (fun y _ ↦ hineq y) x hx_mem

/-- **Counterexample to the misprinted inequality (`arXiv:2103.16343v2`, lines 47 & 126)**: for
every
`n ≥ 1`, `f(x) = expNegInvGlue (‖x‖ ^ 2)` on `EuclideanSpace ℝ (Fin n)` is smooth
(`ContDiff ℝ ∞ f`), flat at `0` (`ContDiff.IsFlatAt f 0`), and satisfies
`|∑ i, x_i ∂ᵢf(x)| ≤ 4 * ‖x‖` everywhere on `EuclideanSpace ℝ (Fin n)`, yet `f` neither vanishes
on any neighborhood of `0` nor is identically zero. -/
theorem counterexample_printed_example_bound (hn : 1 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ f ∧
      ContDiff.IsFlatAt f 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin n), |derivationalOp id f x| ≤ 4 * ‖x‖) ∧
      ¬ (f =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] 0) ∧
      ∃ x : EuclideanSpace ℝ (Fin n), f x ≠ 0 := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ expNegInvGlue (‖x‖ ^ 2)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨f, (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_norm_sq ℝ),
    ContDiff.isFlatAt_expNegInvGlue_norm_sq n, fun x ↦ ?_, ?_, ⟨e₀, ?_⟩⟩
  · have hsq_deriv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ x)) x := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, y⟫)
          (fderivInnerCLM ℝ (x, x) ∘SL
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x :=
        HasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_id x) (hasFDerivAt_id x)
      simp only [real_inner_self_eq_norm_sq] at h1
      refine h1.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul, real_inner_comm v x]
      ring
    have hf_deriv : HasFDerivAt f
        (((‖x‖ ^ 2)⁻¹ ^ 2 * expNegInvGlue (‖x‖ ^ 2)) • ((2 : ℝ) • (innerSL ℝ x))) x := by
      change HasFDerivAt (expNegInvGlue ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) _ x
      exact (expNegInvGlue.hasDerivAt (‖x‖ ^ 2)).comp_hasFDerivAt x hsq_deriv
    rw [derivationalOp_eq_fderiv, id_eq, hf_deriv.fderiv]
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
      have hglue : expNegInvGlue (‖x‖ ^ 2) = Real.exp (-(‖x‖ ^ 2)⁻¹) := by
        simp [expNegInvGlue, not_le.mpr hx2_pos]
      let r : ℝ := ‖x‖⁻¹
      have hr_pos : 0 < r := inv_pos.mpr hx_pos
      have hr_sq : (‖x‖ ^ 2)⁻¹ = r ^ 2 := by
        dsimp only [r]
        rw [inv_pow]
      have hexp_ge : 1 + r ^ 2 + (r ^ 2) ^ 2 / 2 ≤ Real.exp (r ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg r) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        linarith
      have hr3_le : r ^ 3 ≤ 2 * Real.exp (r ^ 2) := by
        nlinarith [sq_nonneg r, sq_nonneg (r - 1), sq_nonneg (r ^ 2 - 1)]
      have hprod_le : r ^ 3 * Real.exp (-(r ^ 2)) ≤ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        exact hr3_le
      have hval : ((‖x‖ ^ 2)⁻¹ ^ 2 * expNegInvGlue (‖x‖ ^ 2)) * (2 * ‖x‖ ^ 2) =
          2 * ‖x‖ * (r ^ 3 * Real.exp (-(r ^ 2))) := by
        rw [hglue, hr_sq]
        have hx_ne : ‖x‖ ≠ 0 := hx_pos.ne'
        dsimp only [r]
        field_simp [hx_ne]
      rw [hval, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg x]
  · intro hev
    obtain ⟨δ, hδ_pos, hδ_eq⟩ := Metric.eventually_nhds_iff.mp hev
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have hdist : dist (t • e₀) 0 < δ := by
      rw [dist_zero_right, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos]
      dsimp only [t]
      linarith
    have hzero : f (t • e₀) = 0 := hδ_eq hdist
    have hnorm_sq : ‖t • e₀‖ ^ 2 = t ^ 2 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hpos : 0 < f (t • e₀) := by
      dsimp only [f]
      rw [hnorm_sq]
      exact expNegInvGlue.pos_of_pos (sq_pos_of_pos ht_pos)
    linarith
  · have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀]
    dsimp only [f]
    rw [he₀]
    exact (expNegInvGlue.pos_of_pos zero_lt_one).ne'

end Theorem2

/-! ### 4. Intended-Domain Non-Vacuity Witness (Dimension 2) -/

section Witness

/-- **Intended-domain non-vacuity witness (dimension 2)**: the non-radial rotational-expansion
vector field `h(x₁, x₂) = (x₁ - x₂, x₁ + x₂)` on `EuclideanSpace ℝ (Fin 2)` has Jacobian eigenvalues
`1 ± i` (real part `1 > 0`), satisfies `⟪h x, x⟫ = ‖x‖ ^ 2 > 0` for `x ≠ 0`, makes `0` a
hyperbolic source of `h` and a hyperbolic sink of `-h` with strict Lyapunov function `‖x‖ ^ 2`, and
yields `G.S.` operators `derivationalOp h` and `derivationalOp (-h)` at `0`. -/
theorem witness_multidim_rotational_source :
    ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiffOn ℝ 1 h (ball 0 1) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, x ≠ 0 → 0 < ⟪h x, x⟫) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((jacobianMatrix h 0).map (algebraMap ℝ ℂ))) μ → 0 < μ.re) ∧
      IsHyperbolicSource h 0 ∧
      IsHyperbolicSink (-h) 0 ∧
      IsLyapunovFunction (-h) (fun x ↦ ‖x‖ ^ 2) (ball 0 1) 0 ∧
      IsGSOperatorAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (derivationalOp h) 0 ∧
      IsGSOperatorAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (derivationalOp (-h)) 0 := by
  let H_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 - x 1, x 0 + x 1]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := H_lin.toContinuousLinearMap
  let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := H
  have hh_cd : ContDiffOn ℝ 1 h (ball 0 1) := H.contDiff.contDiffOn
  have hinner : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, x ≠ 0 → 0 < ⟪h x, x⟫ := by
    intro x _ hx
    have hval : ⟪h x, x⟫ = x 0 ^ 2 + x 1 ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, h, H, LinearMap.coe_toContinuousLinearMap',
        H_lin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [hval]
    by_contra hle
    push Not at hle
    apply hx
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have heig : ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLin' ((jacobianMatrix h 0).map (algebraMap ℝ ℂ))) μ → 0 < μ.re := by
    have hfd0 : fderiv ℝ h 0 = H := H.fderiv
    have hJ00 : jacobianMatrix h 0 0 0 = 1 := by
      simp [jacobianMatrix_def, LinearMap.toMatrix_apply, hfd0, H, H_lin]
    have hJ01 : jacobianMatrix h 0 0 1 = -1 := by
      simp [jacobianMatrix_def, LinearMap.toMatrix_apply, hfd0, H, H_lin]
    have hJ10 : jacobianMatrix h 0 1 0 = 1 := by
      simp [jacobianMatrix_def, LinearMap.toMatrix_apply, hfd0, H, H_lin]
    have hJ11 : jacobianMatrix h 0 1 1 = 1 := by
      simp [jacobianMatrix_def, LinearMap.toMatrix_apply, hfd0, H, H_lin]
    intro μ hμ
    rw [Module.End.hasEigenvalue_iff] at hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have h0 : v 0 - v 1 = μ * v 0 := by
      have hc := congr_fun hv_mem 0
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, hJ00, hJ01, map_one, map_neg, Pi.smul_apply, smul_eq_mul] at hc
      linear_combination hc
    have h1 : v 0 + v 1 = μ * v 1 := by
      have hc := congr_fun hv_mem 1
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, hJ10, hJ11, map_one, Pi.smul_apply, smul_eq_mul] at hc
      linear_combination hc
    have hq0 : ((μ - 1) ^ 2 + 1) * v 0 = 0 := by
      linear_combination (μ - 1) * (-h0) + h1
    have hq1 : ((μ - 1) ^ 2 + 1) * v 1 = 0 := by
      linear_combination (μ - 1) * (-h1) - h0
    have hquad : (μ - 1) ^ 2 + 1 = 0 := by
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv_ne (by ext i; fin_cases i <;> simp [hv0, hv1])
        exact (mul_eq_zero.mp hq1).resolve_right hv1
      · exact (mul_eq_zero.mp hq0).resolve_right hv0
    have hre : (μ.re - 1) ^ 2 - μ.im ^ 2 + 1 = 0 := by
      have hc := congr_arg Complex.re hquad
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.zero_re] at hc
      linarith
    have him : 2 * (μ.re - 1) * μ.im = 0 := by
      have hc := congr_arg Complex.im hquad
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.zero_im] at hc
      linarith
    rcases mul_eq_zero.mp him with h2 | him0
    · linarith
    · rw [him0] at hre
      nlinarith [sq_nonneg (μ.re - 1)]
  have hsource : IsHyperbolicSource h 0 :=
    ⟨H.differentiableAt, map_zero H,
      fun μ hμ ↦ heig μ ((hasEigenvalue_jacobianMatrix_iff h 0 μ).mpr hμ)⟩
  have hsink : IsHyperbolicSink (-h) 0 :=
    (isHyperbolicSource_iff_neg_isHyperbolicSink h 0).mp hsource
  have hlyap : IsLyapunovFunction (-h) (fun x ↦ ‖x‖ ^ 2) (ball 0 1) 0 := by
    refine ⟨isOpen_ball, mem_ball_self zero_lt_one, hsink.2.1,
      ((contDiff_norm_sq ℝ).of_le le_top).contDiffOn,
      fun x _ hx ↦ by simpa using sq_pos_of_pos (norm_pos_iff.mpr hx),
      fun x hx hne ↦ ?_⟩
    rw [derivationalOp_norm_sq (-h) x]
    simp only [Pi.neg_apply, inner_neg_left]
    linarith [hinner x hx hne]
  exact ⟨h, hh_cd, hinner, heig, hsource, hsink, hlyap,
    isGSOperatorAt_of_isHyperbolicSource isOpen_ball (mem_ball_self zero_lt_one) hh_cd hsource,
    isGSOperatorAt_of_isHyperbolicSink isOpen_ball (mem_ball_self zero_lt_one) hh_cd.neg hsink⟩

end Witness

end Papers.arxiv_2103_16343

end
