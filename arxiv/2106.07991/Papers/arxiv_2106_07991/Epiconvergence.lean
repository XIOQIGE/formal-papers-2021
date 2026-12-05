module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Xiaoming Yuan,
   Shangzhi Zeng, Jin Zhang, "A Value-Function-based Interior-point Method for Non-convex
   Bi-level Optimization", arXiv:2106.07991, https://arxiv.org/abs/2106.07991. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07991.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

/-!
# Epiconvergence and Global Convergence Analysis for BVFIM

Formalizes Section 4 and Appendix Section B of Liu, Liu, Yuan, Zeng, and Zhang
(`arXiv:2106.07991`): upper semicontinuity bound on the regularized lower-level value function
(Lemma 1), lower semicontinuity bound on the relaxed value function (Lemma 2), upper bound on
the log-barrier smoothed value function (Lemma 3), epiconvergence of the penalized barrier
functions (Proposition 2), and convergence of global minimizers and optimal values (Theorem 1).

## Main declarations

- `limsup_regLLValueEReal_le`, `limsup_regLLValue_eventually_le`: Lemma 1.
- `le_liminf_relaxedValue`: Lemma 2.
- `limsup_barrierValue_le`, `limsup_constrainedBarrierValue_le`: Lemma 3.
- `epiconverges_barrierValue_add_indicator_of_boundedBelow`,
  `epiconverges_barrierValue_add_indicator_of_f_levelBounded`,
  `epiconverges_constrainedBarrierValue_add_indicator`: sharp repaired Proposition 2.
- `limsup_iInf_barrierValue_le`, `tendsto_argmin_of_epiconverges`,
  `bvfi_convergence_of_boundedBelow`, `bvfi_convergence_of_f_levelBounded`,
  `bvfi_constrained_convergence`: Theorem 1.

## Source correspondence

Corresponds to `BIM0611.tex`:
- Section 4 & Appendix B.1: `limsup_regLLValueEReal_le`.
- Section 4 & Appendix B.2: `le_liminf_relaxedValue`.
- Section 4 & Appendix B.3: `limsup_barrierValue_le`.
- Section 4 & Appendix B.4:
  `epiconverges_barrierValue_add_indicator_of_boundedBelow`,
  `epiconverges_barrierValue_add_indicator_of_f_levelBounded`,
  `epiconverges_constrainedBarrierValue_add_indicator`.
- Section 4 & Appendix B.5: `limsup_iInf_barrierValue_le`,
  `tendsto_argmin_of_epiconverges`, `bvfi_convergence_of_boundedBelow`,
  `bvfi_convergence_of_f_levelBounded`, `bvfi_constrained_convergence`.

## Formalization Notes

In `arXiv:2106.07991`, Proposition 2 bounds $\psi_{\mu_k}(x_k) \le \varphi_k(x_k)$
by restricting to $-1 \le f(x_k, y) - f^*_{\mu_k}(x_k) < 0$. When only $F$ (and not $f$) is
locally uniformly level-bounded, $f^*_{\mu_k}(x_k) - f(x_k, y)$ can grow super-exponentially as
$x_k \to \bar{x}$ (see `WitnessesAndErrata.lean` and `README.md#formalization-notes`). Both sharp
repairs are
proved here: adding `IsLocallyUniformlyBoundedBelowOn f X` (automatic when $f$ is locally
uniformly level-bounded) or restricting the barrier slack via `constrainedBarrierValue`.
-/

public section

namespace Papers.arxiv_2106_07991

open Filter Topology

section Lemma1

variable {m n : ℕ}

/-- **Lemma 1**: if $\{\mu_k\} = \{(\mu_{k,1}, \mu_{k,2})\}$ is nonnegative and
tends to $(0, 0)$, and $x_k \to \bar{x}$, then $\limsup_{k \to \infty} f^*_{\mu_k}(x_k) \le
f^*(\bar{x})$ in $\overline{\mathbb{R}}$. -/
theorem limsup_regLLValueEReal_le
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hfCont : Continuous f)
    {μ₁ μ₂ : ℕ → ℝ} (hμ₁_nonneg : ∀ k, 0 ≤ μ₁ k) (hμ₂_nonneg : ∀ k, 0 ≤ μ₂ k)
    (hμ₁ : Tendsto μ₁ atTop (𝓝 0)) (hμ₂ : Tendsto μ₂ atTop (𝓝 0))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin m)} {xBar : EuclideanSpace ℝ (Fin m)}
    (hx : Tendsto xSeq atTop (𝓝 xBar)) :
    limsup (fun k ↦ regLLValueEReal f (μ₁ k, μ₂ k) (xSeq k)) atTop ≤
      llValueEReal f xBar := by
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  cases z with
  | top => exact le_top
  | bot => exact (not_lt_bot hz).elim
  | coe b =>
    rw [llValueEReal_def, iInf_lt_iff] at hz
    rcases hz with ⟨yBar, hyBar⟩
    rw [EReal.coe_lt_coe_iff] at hyBar
    set ε : ℝ := (b - f (xBar, yBar)) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hfTendsto : Tendsto (fun k ↦ f (xSeq k, yBar)) atTop (𝓝 (f (xBar, yBar))) :=
      hfCont.continuousAt.tendsto.comp (hx.prodMk_nhds tendsto_const_nhds)
    have hQuadTendsto : Tendsto (fun k ↦ (μ₁ k / 2) * ‖yBar‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hμ₁.div_const 2).mul_const (‖yBar‖ ^ 2)
    have hEv1 : ∀ᶠ k in atTop, f (xSeq k, yBar) ≤ f (xBar, yBar) + ε :=
      (hfTendsto.eventually (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    have hEv2 : ∀ᶠ k in atTop, (μ₁ k / 2) * ‖yBar‖ ^ 2 ≤ ε :=
      (hQuadTendsto.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le
    have hEv3 : ∀ᶠ k in atTop, μ₂ k ≤ ε :=
      (hμ₂.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le
    have _ := hμ₁_nonneg
    have _ := hμ₂_nonneg
    have hEvBound : ∀ᶠ k in atTop, regLLValueEReal f (μ₁ k, μ₂ k) (xSeq k) ≤ (b : EReal) := by
      filter_upwards [hEv1, hEv2, hEv3] with k h1 h2 h3
      rw [regLLValueEReal_def]
      refine (iInf_le _ yBar).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [regLLObj_def]
      dsimp only [ε] at h1 h2 h3
      linarith
    exact limsup_le_of_le (by isBoundedDefault) hEvBound

/-- Real-valued eventual upper bound corresponding to Lemma 1 when the
lower-level solution sets are nonempty at $\bar{x}$ and along $\{x_k\}$. -/
lemma eventually_regLLValue_le_add
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hfCont : Continuous f)
    {μ₁ μ₂ : ℕ → ℝ} (hμ₁_nonneg : ∀ k, 0 ≤ μ₁ k)
    (hμ₁ : Tendsto μ₁ atTop (𝓝 0)) (hμ₂ : Tendsto μ₂ atTop (𝓝 0))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin m)} {xBar : EuclideanSpace ℝ (Fin m)}
    (hx : Tendsto xSeq atTop (𝓝 xBar))
    (hSBar : (llSolSet f xBar).Nonempty)
    (hSk : ∀ᶠ k in atTop, (llSolSet f (xSeq k)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, regLLValue f (μ₁ k, μ₂ k) (xSeq k) ≤ llValue f xBar + ε := by
  rcases hSBar with ⟨yBar, hyBar⟩
  have hfTendsto : Tendsto (fun k ↦ f (xSeq k, yBar)) atTop (𝓝 (f (xBar, yBar))) :=
    hfCont.continuousAt.tendsto.comp (hx.prodMk_nhds tendsto_const_nhds)
  have hQuadTendsto : Tendsto (fun k ↦ (μ₁ k / 2) * ‖yBar‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hμ₁.div_const 2).mul_const (‖yBar‖ ^ 2)
  have hEv1 : ∀ᶠ k in atTop, f (xSeq k, yBar) ≤ f (xBar, yBar) + ε / 3 :=
    (hfTendsto.eventually (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hEv2 : ∀ᶠ k in atTop, (μ₁ k / 2) * ‖yBar‖ ^ 2 ≤ ε / 3 :=
    (hQuadTendsto.eventually (gt_mem_nhds (by positivity))).mono fun _ h ↦ h.le
  have hEv3 : ∀ᶠ k in atTop, μ₂ k ≤ ε / 3 :=
    (hμ₂.eventually (gt_mem_nhds (by positivity))).mono fun _ h ↦ h.le
  filter_upwards [hSk, hEv1, hEv2, hEv3] with k hSk_k h1 h2 h3
  have hbReg : BddBelow (Set.range (regLLObj f (μ₁ k, μ₂ k) (xSeq k))) :=
    bddBelow_range_regLLObj (bddBelow_range_of_llSolSet_nonempty hSk_k) (hμ₁_nonneg k)
  calc
    regLLValue f (μ₁ k, μ₂ k) (xSeq k)
      ≤ regLLObj f (μ₁ k, μ₂ k) (xSeq k) yBar := regLLValue_le hbReg yBar
    _ = f (xSeq k, yBar) + (μ₁ k / 2) * ‖yBar‖ ^ 2 + μ₂ k :=
        regLLObj_def f (μ₁ k, μ₂ k) (xSeq k) yBar
    _ ≤ f (xBar, yBar) + ε := by linarith
    _ = llValue f xBar + ε := by rw [llValue_eq_of_mem_llSolSet hyBar]

end Lemma1

section Lemma2

variable {m n : ℕ}

private lemma exists_closedBall_of_subseq_levelBounded
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hfCont : Continuous f)
    (hS : ∀ x ∈ X, (llSolSet f x).Nonempty)
    {xBar : EuclideanSpace ℝ (Fin m)} (hxBar : xBar ∈ X)
    (hlb : IsLevelBoundedLocallyUniformlyAt F X xBar ∨
      IsLevelBoundedLocallyUniformlyAt f X xBar)
    {μ₁ μ₂ : ℕ → ℝ} (hμ₁_nonneg : ∀ k, 0 ≤ μ₁ k)
    (hμ₁ : Tendsto μ₁ atTop (𝓝 0)) (hμ₂ : Tendsto μ₂ atTop (𝓝 0))
    {xSub : ℕ → EuclideanSpace ℝ (Fin m)}
    (hxMem : ∀ t, xSub t ∈ X) (hxSub : Tendsto xSub atTop (𝓝 xBar))
    {ySub : ℕ → EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hfSub : ∀ t, f (xSub t, ySub t) ≤ regLLValue f (μ₁ t, μ₂ t) (xSub t))
    (hFSub : ∀ t, F (xSub t, ySub t) ≤ b) :
    ∃ R : ℝ, ∀ t : ℕ, ySub t ∈ Metric.closedBall 0 R := by
  have hUnifTail : ∃ T₀ : ℕ, ∃ R₀ : ℝ, ∀ t ≥ T₀, ySub t ∈ Metric.closedBall 0 R₀ := by
    rcases hlb with hlbF | hlbf
    · rw [isLevelBoundedLocallyUniformlyAt_def] at hlbF
      rcases hlbF b with ⟨δ, hδ, B, hB, hsub⟩
      rcases hB.subset_closedBall 0 with ⟨R₀, hBR₀⟩
      have hxMetric := Metric.tendsto_nhds.mp hxSub δ hδ
      rcases eventually_atTop.mp hxMetric with ⟨T₀, hT₀⟩
      refine ⟨T₀, R₀, fun t ht ↦ ?_⟩
      have hxBall : xSub t ∈ Metric.ball xBar δ ∩ X :=
        ⟨Metric.mem_ball.mpr (hT₀ t ht), hxMem t⟩
      exact hBR₀ (hsub (xSub t) hxBall (ySub t) (hFSub t))
    · rw [isLevelBoundedLocallyUniformlyAt_def] at hlbf
      rcases hlbf (llValue f xBar + 1) with ⟨δ, hδ, B, hB, hsub⟩
      rcases hB.subset_closedBall 0 with ⟨R₀, hBR₀⟩
      have hxMetric := Metric.tendsto_nhds.mp hxSub δ hδ
      rcases eventually_atTop.mp hxMetric with ⟨T₁, hT₁⟩
      have hEvReg := eventually_regLLValue_le_add hfCont hμ₁_nonneg hμ₁ hμ₂ hxSub
        (hS xBar hxBar) (Eventually.of_forall fun t ↦ hS (xSub t) (hxMem t)) zero_lt_one
      rcases eventually_atTop.mp hEvReg with ⟨T₂, hT₂⟩
      refine ⟨max T₁ T₂, R₀, fun t ht ↦ ?_⟩
      have hxBall : xSub t ∈ Metric.ball xBar δ ∩ X :=
        ⟨Metric.mem_ball.mpr (hT₁ t (le_of_max_le_left ht)), hxMem t⟩
      have hfle : f (xSub t, ySub t) ≤ llValue f xBar + 1 :=
        (hfSub t).trans (hT₂ t (le_of_max_le_right ht))
      exact hBR₀ (hsub (xSub t) hxBall (ySub t) hfle)
  rcases hUnifTail with ⟨T₀, R₀, hTail⟩
  let R : ℝ := (∑ i ∈ Finset.range T₀, ‖ySub i‖) + max R₀ 0
  refine ⟨R, fun t ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  dsimp only [R]
  by_cases ht : t < T₀
  · have hle : ‖ySub t‖ ≤ ∑ i ∈ Finset.range T₀, ‖ySub i‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr ht)
    have hnonneg : 0 ≤ max R₀ 0 := le_max_right R₀ 0
    linarith
  · push Not at ht
    have hle : ‖ySub t‖ ≤ R₀ := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp (hTail t ht)
    have hsum : 0 ≤ ∑ i ∈ Finset.range T₀, ‖ySub i‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hmax : R₀ ≤ max R₀ 0 := le_max_left R₀ 0
    linarith

/-- **Lemma 2**: given $\bar{x} \in \mathcal{X}$, if either $F$ or $f$ is
level-bounded in $y$ locally uniformly at $\bar{x}$, $\{\mu_k\} \to 0$ with $\mu_{k,1} \ge 0$, and
$\{x_k\} \subseteq \mathcal{X}$ converges to $\bar{x}$, then
$\varphi(\bar{x}) \le \liminf_{k \to \infty} \psi_{\mu_k}(x_k)$. -/
theorem le_liminf_relaxedValue
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hFCont : Continuous F) (hfCont : Continuous f)
    (hS : ∀ x ∈ X, (llSolSet f x).Nonempty)
    {xBar : EuclideanSpace ℝ (Fin m)} (hxBar : xBar ∈ X)
    (hlb : IsLevelBoundedLocallyUniformlyAt F X xBar ∨
      IsLevelBoundedLocallyUniformlyAt f X xBar)
    {μ₁ μ₂ : ℕ → ℝ} (hμ₁_nonneg : ∀ k, 0 ≤ μ₁ k)
    (hμ₁ : Tendsto μ₁ atTop (𝓝 0)) (hμ₂ : Tendsto μ₂ atTop (𝓝 0))
    {xSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hxMem : ∀ k, xSeq k ∈ X) (hx : Tendsto xSeq atTop (𝓝 xBar)) :
    bilevelValue F f xBar ≤
      liminf (fun k ↦ relaxedValue F f (μ₁ k, μ₂ k) (xSeq k)) atTop := by
  by_contra hlt
  push Not at hlt
  rcases EReal.lt_iff_exists_real_btwn.mp hlt with ⟨b, hbLow, hbHigh⟩
  have hFreq : ∃ᶠ k in atTop, relaxedValue F f (μ₁ k, μ₂ k) (xSeq k) < (b : EReal) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hbLow
  rcases extraction_of_frequently_atTop hFreq with ⟨σ, hσMono, hσ⟩
  have hExY : ∀ t : ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
      f (xSeq (σ t), y) ≤ regLLValue f (μ₁ (σ t), μ₂ (σ t)) (xSeq (σ t)) ∧
      F (xSeq (σ t), y) < b := by
    intro t
    have ht := hσ t
    rw [relaxedValue_def] at ht
    simp only [iInf_lt_iff] at ht
    rcases ht with ⟨y, ⟨_, hyUpper⟩, hyF⟩
    rw [EReal.coe_lt_coe_iff] at hyF
    exact ⟨y, sub_nonpos.mp hyUpper, hyF⟩
  choose ySeq hyf hyF using hExY
  rcases exists_closedBall_of_subseq_levelBounded hfCont hS hxBar hlb
    (fun t ↦ hμ₁_nonneg (σ t)) (hμ₁.comp hσMono.tendsto_atTop) (hμ₂.comp hσMono.tendsto_atTop)
    (fun t ↦ hxMem (σ t)) (hx.comp hσMono.tendsto_atTop) hyf
    (fun t ↦ (hyF t).le) with ⟨R, hyBall⟩
  rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq hyBall with
    ⟨yHat, _, τ, hτMono, hyHat⟩
  let ρ : ℕ → ℕ := σ ∘ τ
  have hρMono : StrictMono ρ := hσMono.comp hτMono
  have hxρ : Tendsto (fun t ↦ xSeq (ρ t)) atTop (𝓝 xBar) :=
    hx.comp hρMono.tendsto_atTop
  have hyHatSol : yHat ∈ llSolSet f xBar := by
    rw [mem_llSolSet_iff_le_llValue (bddBelow_range_of_llSolSet_nonempty (hS xBar hxBar))]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfTendsto : Tendsto (fun t ↦ f (xSeq (ρ t), ySeq (τ t))) atTop (𝓝 (f (xBar, yHat))) :=
      hfCont.continuousAt.tendsto.comp (hxρ.prodMk_nhds hyHat)
    have hEvReg := eventually_regLLValue_le_add hfCont (fun t ↦ hμ₁_nonneg (ρ t))
      (hμ₁.comp hρMono.tendsto_atTop) (hμ₂.comp hρMono.tendsto_atTop) hxρ
      (hS xBar hxBar) (Eventually.of_forall fun t ↦ hS (xSeq (ρ t)) (hxMem (ρ t)))
      (half_pos hε)
    have hEvF : ∀ᶠ t in atTop, f (xBar, yHat) - ε / 2 ≤ f (xSeq (ρ t), ySeq (τ t)) :=
      (hfTendsto.eventually (lt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    rcases (hEvReg.and hEvF).exists with ⟨t, h1, h2⟩
    have h3 : f (xSeq (ρ t), ySeq (τ t)) ≤ regLLValue f (μ₁ (ρ t), μ₂ (ρ t)) (xSeq (ρ t)) :=
      hyf (τ t)
    have h123 : f (xBar, yHat) - ε / 2 ≤ llValue f xBar + ε / 2 := (h2.trans h3).trans h1
    linarith
  have hFTendsto : Tendsto (fun t ↦ F (xSeq (ρ t), ySeq (τ t))) atTop (𝓝 (F (xBar, yHat))) :=
    hFCont.continuousAt.tendsto.comp (hxρ.prodMk_nhds hyHat)
  have hFb : F (xBar, yHat) ≤ b :=
    le_of_tendsto hFTendsto (Eventually.of_forall fun t ↦ (hyF (τ t)).le)
  have hContra : bilevelValue F f xBar ≤ (b : EReal) :=
    (bilevelValue_le_of_mem_llSolSet hyHatSol).trans (EReal.coe_le_coe_iff.mpr hFb)
  exact not_lt_of_ge hContra hbHigh

end Lemma2

section Lemma3

variable {m n : ℕ}

/-- **Lemma 3**: for any $x \in \mathcal{X}$ and vanishing positive
parameters $(\mu_k, \theta_k, \tau_k) \to 0$ with $\tau_k \ln \mu_{k,2} \to 0$,
$\limsup_{k \to \infty} \varphi_k(x) \le \varphi(x)$. -/
theorem limsup_barrierValue_le
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)}
    (p : BVFIParameterSeq) :
    limsup (fun k ↦ barrierValue F f (p.μ k) (p.θ k) (p.τ k) x) atTop ≤
      bilevelValue F f x := by
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  cases z with
  | top => exact le_top
  | bot => exact (not_lt_bot hz).elim
  | coe b =>
    rw [bilevelValue_def] at hz
    simp only [iInf_lt_iff] at hz
    rcases hz with ⟨yBar, hyBarSol, hyBarF⟩
    rw [EReal.coe_lt_coe_iff] at hyBarF
    have hRhsTendsto :
        Tendsto (fun k ↦ F (x, yBar) + (p.θ k / 2) * ‖yBar‖ ^ 2 -
          p.τ k * Real.log (p.μ₂ k)) atTop (𝓝 (F (x, yBar))) := by
      have h1 : Tendsto (fun k ↦ (p.θ k / 2) * ‖yBar‖ ^ 2) atTop (𝓝 0) := by
        simpa using (p.tendsto_θ.div_const 2).mul_const (‖yBar‖ ^ 2)
      simpa using (tendsto_const_nhds.add h1).sub p.tendsto_τ_mul_log_μ₂
    have hEv : ∀ᶠ k in atTop,
        barrierValue F f (p.μ k) (p.θ k) (p.τ k) x ≤ (b : EReal) := by
      refine (hRhsTendsto.eventually (gt_mem_nhds hyBarF)).mono fun k hk ↦ ?_
      have hMu1Nonneg : 0 ≤ (p.μ k).1 := by
        rw [BVFIParameterSeq.μ_fst]; exact (p.μ₁_pos k).le
      have hMu2Pos : 0 < (p.μ k).2 := by
        rw [BVFIParameterSeq.μ_snd]; exact p.μ₂_pos k
      have hSlack := sub_regLLValue_pos_of_mem_llSolSet (μ := p.μ k) hyBarSol hMu1Nonneg hMu2Pos
      have hSlack1 : p.μ₂ k ≤ regLLValue f (p.μ k) x - f (x, yBar) := by
        simpa only [BVFIParameterSeq.μ_snd] using hSlack.1
      have hLogLe : Real.log (p.μ₂ k) ≤ Real.log (regLLValue f (p.μ k) x - f (x, yBar)) :=
        Real.log_le_log (p.μ₂_pos k) hSlack1
      have hTauLog :
          p.τ k * Real.log (p.μ₂ k) ≤
            p.τ k * Real.log (regLLValue f (p.μ k) x - f (x, yBar)) :=
        mul_le_mul_of_nonneg_left hLogLe (p.τ_pos k).le
      refine (barrierValue_le hSlack.2).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [barrierObj_def]
      linarith
    exact limsup_le_of_le (by isBoundedDefault) hEv

/-- Upper bound analogous to Lemma 3 for the slack-constrained log-barrier
value function `constrainedBarrierValue`. -/
theorem limsup_constrainedBarrierValue_le
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hS : (llSolSet f x).Nonempty)
    (p : BVFIParameterSeq) :
    limsup (fun k ↦ constrainedBarrierValue F f (p.μ k) (p.θ k) (p.τ k) x) atTop ≤
      bilevelValue F f x := by
  refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
  cases z with
  | top => exact le_top
  | bot => exact (not_lt_bot hz).elim
  | coe b =>
    rw [bilevelValue_def] at hz
    simp only [iInf_lt_iff] at hz
    rcases hz with ⟨yBar, hyBarSol, hyBarF⟩
    rw [EReal.coe_lt_coe_iff] at hyBarF
    have hRhsTendsto :
        Tendsto (fun k ↦ F (x, yBar) + (p.θ k / 2) * ‖yBar‖ ^ 2 -
          p.τ k * Real.log (p.μ₂ k)) atTop (𝓝 (F (x, yBar))) := by
      have h1 : Tendsto (fun k ↦ (p.θ k / 2) * ‖yBar‖ ^ 2) atTop (𝓝 0) := by
        simpa using (p.tendsto_θ.div_const 2).mul_const (‖yBar‖ ^ 2)
      simpa using (tendsto_const_nhds.add h1).sub p.tendsto_τ_mul_log_μ₂
    have hQuadTendsto : Tendsto (fun k ↦ (p.μ₁ k / 2) * ‖yBar‖ ^ 2 + p.μ₂ k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (p.μ₁ k / 2) * ‖yBar‖ ^ 2) atTop (𝓝 0) := by
        simpa using (p.tendsto_μ₁.div_const 2).mul_const (‖yBar‖ ^ 2)
      simpa using h1.add p.tendsto_μ₂
    have hEvSlack : ∀ᶠ k in atTop, (p.μ₁ k / 2) * ‖yBar‖ ^ 2 + p.μ₂ k ≤ 1 :=
      (hQuadTendsto.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    have hEv : ∀ᶠ k in atTop,
        constrainedBarrierValue F f (p.μ k) (p.θ k) (p.τ k) x ≤ (b : EReal) := by
      filter_upwards [hRhsTendsto.eventually (gt_mem_nhds hyBarF), hEvSlack] with k hk hSl
      have hMu1Nonneg : 0 ≤ (p.μ k).1 := by
        rw [BVFIParameterSeq.μ_fst]; exact (p.μ₁_pos k).le
      have hMu2Pos : 0 < (p.μ k).2 := by
        rw [BVFIParameterSeq.μ_snd]; exact p.μ₂_pos k
      have hSlack := sub_regLLValue_pos_of_mem_llSolSet (μ := p.μ k) hyBarSol hMu1Nonneg hMu2Pos
      have hSlack1 : p.μ₂ k ≤ regLLValue f (p.μ k) x - f (x, yBar) := by
        simpa only [BVFIParameterSeq.μ_snd] using hSlack.1
      have hbReg : BddBelow (Set.range (regLLObj f (p.μ k) x)) :=
        bddBelow_range_regLLObj (bddBelow_range_of_llSolSet_nonempty hS) hMu1Nonneg
      have hRegLe : regLLValue f (p.μ k) x ≤ f (x, yBar) + 1 := by
        have h1 := regLLValue_le hbReg yBar
        rw [regLLObj_def, BVFIParameterSeq.μ_fst, BVFIParameterSeq.μ_snd] at h1
        exact h1.trans (by linarith [hSl])
      have hLower : -1 ≤ f (x, yBar) - regLLValue f (p.μ k) x := by linarith
      have hLogLe : Real.log (p.μ₂ k) ≤ Real.log (regLLValue f (p.μ k) x - f (x, yBar)) :=
        Real.log_le_log (p.μ₂_pos k) hSlack1
      have hTauLog :
          p.τ k * Real.log (p.μ₂ k) ≤
            p.τ k * Real.log (regLLValue f (p.μ k) x - f (x, yBar)) :=
        mul_le_mul_of_nonneg_left hLogLe (p.τ_pos k).le
      rw [constrainedBarrierValue_def]
      refine (iInf₂_le yBar ⟨hLower, hSlack.2⟩).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [barrierObj_def]
      linarith
    exact limsup_le_of_le (by isBoundedDefault) hEv

end Lemma3

section Proposition2

variable {m n : ℕ}

private def BVFIParameterSeq.subseq (p : BVFIParameterSeq) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    BVFIParameterSeq where
  μ₁ := p.μ₁ ∘ σ
  μ₂ := p.μ₂ ∘ σ
  θ := p.θ ∘ σ
  τ := p.τ ∘ σ
  μ₁_pos t := p.μ₁_pos (σ t)
  μ₂_pos t := p.μ₂_pos (σ t)
  θ_pos t := p.θ_pos (σ t)
  τ_pos t := p.τ_pos (σ t)
  tendsto_μ₁ := p.tendsto_μ₁.comp hσ.tendsto_atTop
  tendsto_μ₂ := p.tendsto_μ₂.comp hσ.tendsto_atTop
  tendsto_θ := p.tendsto_θ.comp hσ.tendsto_atTop
  tendsto_τ := p.tendsto_τ.comp hσ.tendsto_atTop
  tendsto_τ_mul_log_μ₂ := p.tendsto_τ_mul_log_μ₂.comp hσ.tendsto_atTop

private lemma BVFIParameterSeq.μ_subseq
    (p : BVFIParameterSeq) {σ : ℕ → ℕ} (hσ : StrictMono σ) (t : ℕ) :
    (p.subseq hσ).μ t = p.μ (σ t) := by
  rw [BVFIParameterSeq.μ_def, BVFIParameterSeq.μ_def]
  rfl

private lemma le_liminf_barrierValue_of_locallyBoundedBelow
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hFCont : Continuous F) (hfCont : Continuous f)
    (hS : ∀ x ∈ X, (llSolSet f x).Nonempty)
    {xBar : EuclideanSpace ℝ (Fin m)} (hxBar : xBar ∈ X)
    (hlb : IsLevelBoundedLocallyUniformlyAt F X xBar ∨
      IsLevelBoundedLocallyUniformlyAt f X xBar)
    (hfb : ∃ δ > 0, ∃ M : ℝ,
      ∀ x ∈ Metric.ball xBar δ ∩ X, ∀ y : EuclideanSpace ℝ (Fin n), M ≤ f (x, y))
    (p : BVFIParameterSeq)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hxMem : ∀ k, xSeq k ∈ X) (hx : Tendsto xSeq atTop (𝓝 xBar)) :
    bilevelValue F f xBar ≤
      liminf (fun k ↦ barrierValue F f (p.μ k) (p.θ k) (p.τ k) (xSeq k)) atTop := by
  rcases hfb with ⟨δ₀, hδ₀, M, hM⟩
  let C : ℝ := max 1 (llValue f xBar + 1 - M)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hEvBall : ∀ᶠ k in atTop, xSeq k ∈ Metric.ball xBar δ₀ ∩ X := by
    have hxMetric := Metric.tendsto_nhds.mp hx δ₀ hδ₀
    exact hxMetric.mono fun k hk ↦ ⟨Metric.mem_ball.mpr hk, hxMem k⟩
  have hEvReg : ∀ᶠ k in atTop, regLLValue f (p.μ k) (xSeq k) ≤ llValue f xBar + 1 := by
    have h0 := eventually_regLLValue_le_add hfCont (fun k ↦ (p.μ₁_pos k).le)
      p.tendsto_μ₁ p.tendsto_μ₂ hx (hS xBar hxBar)
      (Eventually.of_forall fun k ↦ hS (xSeq k) (hxMem k)) zero_lt_one
    exact h0.mono fun k hk ↦ by simpa only [← BVFIParameterSeq.μ_def] using hk
  by_contra hlt
  push Not at hlt
  rcases EReal.lt_iff_exists_real_btwn.mp hlt with ⟨b, hbLow, hbHigh⟩
  have hFreq : ∃ᶠ k in atTop,
      barrierValue F f (p.μ k) (p.θ k) (p.τ k) (xSeq k) < (b : EReal) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hbLow
  have hFreqAll : ∃ᶠ k in atTop,
      barrierValue F f (p.μ k) (p.θ k) (p.τ k) (xSeq k) < (b : EReal) ∧
        xSeq k ∈ Metric.ball xBar δ₀ ∩ X ∧
        regLLValue f (p.μ k) (xSeq k) ≤ llValue f xBar + 1 :=
    hFreq.and_eventually (hEvBall.and hEvReg)
  rcases extraction_of_frequently_atTop hFreqAll with ⟨σ, hσMono, hσ⟩
  have hExY : ∀ t : ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
      f (xSeq (σ t), y) ≤ regLLValue f (p.μ (σ t)) (xSeq (σ t)) ∧
      F (xSeq (σ t), y) - p.τ (σ t) * Real.log C ≤ b := by
    intro t
    rcases hσ t with ⟨htVal, htBall, htReg⟩
    rw [barrierValue_def] at htVal
    simp only [iInf_lt_iff, EReal.coe_lt_coe_iff] at htVal
    rcases htVal with ⟨y, hySlack, hyObj⟩
    have hDiffPos : 0 < regLLValue f (p.μ (σ t)) (xSeq (σ t)) - f (xSeq (σ t), y) :=
      sub_pos.mpr hySlack
    have hDiffLe : regLLValue f (p.μ (σ t)) (xSeq (σ t)) - f (xSeq (σ t), y) ≤ C := by
      have hMy : M ≤ f (xSeq (σ t), y) := hM (xSeq (σ t)) htBall y
      exact (by linarith : regLLValue f (p.μ (σ t)) (xSeq (σ t)) - f (xSeq (σ t), y) ≤
        llValue f xBar + 1 - M).trans (le_max_right 1 _)
    have hLog :
        Real.log (regLLValue f (p.μ (σ t)) (xSeq (σ t)) - f (xSeq (σ t), y)) ≤ Real.log C :=
      Real.log_le_log hDiffPos hDiffLe
    have hQuadNonneg : 0 ≤ (p.θ (σ t) / 2) * ‖y‖ ^ 2 := by
      have := (p.θ_pos (σ t)).le
      positivity
    have hTauLog :
        p.τ (σ t) * Real.log (regLLValue f (p.μ (σ t)) (xSeq (σ t)) - f (xSeq (σ t), y)) ≤
          p.τ (σ t) * Real.log C :=
      mul_le_mul_of_nonneg_left hLog (p.τ_pos (σ t)).le
    rw [barrierObj_def] at hyObj
    exact ⟨y, hySlack.le, by linarith⟩
  choose ySeq hyf hyF using hExY
  have hTauLogTendsto : Tendsto (fun t ↦ p.τ (σ t) * Real.log C) atTop (𝓝 0) := by
    simpa using (p.tendsto_τ.comp hσMono.tendsto_atTop).mul_const (Real.log C)
  rcases eventually_atTop.mp (hTauLogTendsto.eventually (gt_mem_nhds zero_lt_one)) with ⟨T₀, hT₀⟩
  have hFBound : ∀ t : ℕ, F (xSeq (σ t), ySeq t) ≤
      b + 1 + ∑ i ∈ Finset.range T₀, |p.τ (σ i) * Real.log C| := by
    intro t
    by_cases ht : t < T₀
    · have hle : p.τ (σ t) * Real.log C ≤ |p.τ (σ t) * Real.log C| := le_abs_self _
      have hsum : |p.τ (σ t) * Real.log C| ≤
          ∑ i ∈ Finset.range T₀, |p.τ (σ i) * Real.log C| :=
        Finset.single_le_sum (f := fun i ↦ |p.τ (σ i) * Real.log C|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr ht)
      linarith [hyF t]
    · push Not at ht
      have hsum : 0 ≤ ∑ i ∈ Finset.range T₀, |p.τ (σ i) * Real.log C| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [hyF t, hT₀ t ht]
  have hyf' : ∀ t : ℕ,
      f (xSeq (σ t), ySeq t) ≤ regLLValue f (p.μ₁ (σ t), (p.μ₂ ∘ σ) t) (xSeq (σ t)) := by
    intro t
    simpa only [Function.comp_apply, ← BVFIParameterSeq.μ_def] using hyf t
  rcases exists_closedBall_of_subseq_levelBounded hfCont hS hxBar hlb
    (fun t ↦ (p.μ₁_pos (σ t)).le)
    (p.tendsto_μ₁.comp hσMono.tendsto_atTop) (p.tendsto_μ₂.comp hσMono.tendsto_atTop)
    (fun t ↦ hxMem (σ t)) (hx.comp hσMono.tendsto_atTop) hyf' hFBound with ⟨R, hyBall⟩
  rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq hyBall with
    ⟨yHat, _, τSub, hτMono, hyHat⟩
  let ρ : ℕ → ℕ := σ ∘ τSub
  have hρMono : StrictMono ρ := hσMono.comp hτMono
  have hxρ : Tendsto (fun t ↦ xSeq (ρ t)) atTop (𝓝 xBar) := hx.comp hρMono.tendsto_atTop
  have hyHatSol : yHat ∈ llSolSet f xBar := by
    rw [mem_llSolSet_iff_le_llValue (bddBelow_range_of_llSolSet_nonempty (hS xBar hxBar))]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfTendsto : Tendsto (fun t ↦ f (xSeq (ρ t), ySeq (τSub t))) atTop (𝓝 (f (xBar, yHat))) :=
      hfCont.continuousAt.tendsto.comp (hxρ.prodMk_nhds hyHat)
    have hEvReg' := eventually_regLLValue_le_add hfCont (fun t ↦ (p.μ₁_pos (ρ t)).le)
      (p.tendsto_μ₁.comp hρMono.tendsto_atTop) (p.tendsto_μ₂.comp hρMono.tendsto_atTop) hxρ
      (hS xBar hxBar) (Eventually.of_forall fun t ↦ hS (xSeq (ρ t)) (hxMem (ρ t)))
      (half_pos hε)
    have hEvF : ∀ᶠ t in atTop, f (xBar, yHat) - ε / 2 ≤ f (xSeq (ρ t), ySeq (τSub t)) :=
      (hfTendsto.eventually (lt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    rcases (hEvReg'.and hEvF).exists with ⟨t, h1, h2⟩
    have h1' : regLLValue f (p.μ (ρ t)) (xSeq (ρ t)) ≤ llValue f xBar + ε / 2 := by
      simpa only [Function.comp_apply, ← BVFIParameterSeq.μ_def] using h1
    have h3 : f (xSeq (ρ t), ySeq (τSub t)) ≤ regLLValue f (p.μ (ρ t)) (xSeq (ρ t)) :=
      hyf (τSub t)
    have h123 : f (xBar, yHat) - ε / 2 ≤ llValue f xBar + ε / 2 := (h2.trans h3).trans h1'
    linarith
  have hSubTendsto :
      Tendsto (fun t ↦ F (xSeq (ρ t), ySeq (τSub t)) - p.τ (ρ t) * Real.log C)
        atTop (𝓝 (F (xBar, yHat) - 0)) :=
    (hFCont.continuousAt.tendsto.comp (hxρ.prodMk_nhds hyHat)).sub
      (hTauLogTendsto.comp hτMono.tendsto_atTop)
  rw [sub_zero] at hSubTendsto
  have hFb : F (xBar, yHat) ≤ b :=
    le_of_tendsto hSubTendsto (Eventually.of_forall fun t ↦ hyF (τSub t))
  have hContra : bilevelValue F f xBar ≤ (b : EReal) :=
    (bilevelValue_le_of_mem_llSolSet hyHatSol).trans (EReal.coe_le_coe_iff.mpr hFb)
  exact not_lt_of_ge hContra hbHigh

/-- **Proposition 2 (sharp repaired)**: under `BVFIMStandingAssumptions X F f`,
compactness of $\mathcal{X}$, vanishing parameters $p : \mathrm{BVFIParameterSeq}$, and local
uniform lower boundedness of $f$ on $\mathcal{X} \times \mathbb{R}^n$, the penalized log-barrier
functions epiconverge: $\varphi_k + \delta_{\mathcal{X}} \xrightarrow{e}
\varphi + \delta_{\mathcal{X}}$. -/
theorem epiconverges_barrierValue_add_indicator_of_boundedBelow
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : IsCompact X)
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hAsu : BVFIMStandingAssumptions X F f)
    (hfb : IsLocallyUniformlyBoundedBelowOn f X)
    (p : BVFIParameterSeq) :
    Epiconverges
      (fun k x ↦ addIndicatorEReal X (barrierValue F f (p.μ k) (p.θ k) (p.τ k)) x)
      (addIndicatorEReal X (bilevelValue F f)) := by
  rw [epiconverges_def]
  intro xBar
  constructor
  · intro xSeq hx
    by_cases hxBar : xBar ∈ X
    · rw [addIndicatorEReal_of_mem hxBar]
      by_contra hlt
      push Not at hlt
      rcases EReal.lt_iff_exists_real_btwn.mp hlt with ⟨b, hbLow, hbHigh⟩
      have hFreq : ∃ᶠ k in atTop,
          addIndicatorEReal X (barrierValue F f (p.μ k) (p.θ k) (p.τ k)) (xSeq k) <
            (b : EReal) :=
        frequently_lt_of_liminf_lt (by isBoundedDefault) hbLow
      have hFreqIn : ∃ᶠ k in atTop,
          xSeq k ∈ X ∧
            barrierValue F f (p.μ k) (p.θ k) (p.τ k) (xSeq k) < (b : EReal) := by
        refine hFreq.mono fun k hk ↦ ?_
        by_cases hkIn : xSeq k ∈ X
        · rw [addIndicatorEReal_of_mem hkIn] at hk
          exact ⟨hkIn, hk⟩
        · rw [addIndicatorEReal_of_notMem hkIn] at hk
          exact (not_top_lt hk).elim
      rcases extraction_of_frequently_atTop hFreqIn with ⟨σ, hσMono, hσ⟩
      let pSub := p.subseq hσMono
      have hSubLe := le_liminf_barrierValue_of_locallyBoundedBelow
        hAsu.contDiff_F.continuous hAsu.contDiff_f.continuous hAsu.llSolSet_nonempty
        hxBar (hAsu.levelBounded.imp
          (fun h ↦ (isLevelBoundedLocallyUniformlyOn_def _ _).mp h xBar hxBar)
          (fun h ↦ (isLevelBoundedLocallyUniformlyOn_def _ _).mp h xBar hxBar))
        ((isLocallyUniformlyBoundedBelowOn_def _ _).mp hfb xBar hxBar)
        pSub (fun t ↦ (hσ t).1) (hx.comp hσMono.tendsto_atTop)
      have hSubBound :
          liminf (fun t ↦ barrierValue F f (pSub.μ t) (pSub.θ t) (pSub.τ t) (xSeq (σ t))) atTop ≤
            (b : EReal) :=
        (liminf_le_limsup).trans
          (limsup_le_of_le (by isBoundedDefault)
            (Eventually.of_forall fun t ↦ by rw [p.μ_subseq hσMono]; exact (hσ t).2.le))
      exact not_lt_of_ge (hSubLe.trans hSubBound) hbHigh
    · rw [addIndicatorEReal_of_notMem hxBar]
      have hNotMem : ∀ᶠ k in atTop, xSeq k ∉ X :=
        hx.eventually (hX.isClosed.isOpen_compl.mem_nhds hxBar)
      have hEqTop : ∀ᶠ k in atTop,
          addIndicatorEReal X (barrierValue F f (p.μ k) (p.θ k) (p.τ k)) (xSeq k) = ⊤ :=
        hNotMem.mono fun _ hk ↦ addIndicatorEReal_of_notMem hk
      exact le_liminf_of_le (by isBoundedDefault) (hEqTop.mono fun _ h ↦ h.ge)
  · refine ⟨fun _ ↦ xBar, tendsto_const_nhds, ?_⟩
    by_cases hxBar : xBar ∈ X
    · simp only [addIndicatorEReal_of_mem hxBar]
      exact limsup_barrierValue_le p
    · rw [addIndicatorEReal_of_notMem hxBar]
      exact le_top

/-- **Proposition 2** when the lower-level objective $f$ is locally uniformly
level-bounded in $y$ on $\mathcal{X}$ (requiring no auxiliary lower-boundedness hypothesis). -/
theorem epiconverges_barrierValue_add_indicator_of_f_levelBounded
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : IsCompact X)
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hAsu : BVFIMStandingAssumptions X F f)
    (hlbf : IsLevelBoundedLocallyUniformlyOn f X)
    (p : BVFIParameterSeq) :
    Epiconverges
      (fun k x ↦ addIndicatorEReal X (barrierValue F f (p.μ k) (p.θ k) (p.τ k)) x)
      (addIndicatorEReal X (bilevelValue F f)) :=
  epiconverges_barrierValue_add_indicator_of_boundedBelow hX hAsu
    (isLocallyUniformlyBoundedBelowOn_of_isLevelBoundedLocallyUniformlyOn
      hAsu.contDiff_f.continuous hlbf)
    p

/-- **Proposition 2 (slack-constrained repair)** under the exact hypotheses of
Assumption 1 when the barrier domain enforces $-1 \le f(x, y) - f^*_\mu(x) < 0$. -/
theorem epiconverges_constrainedBarrierValue_add_indicator
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : IsCompact X)
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hAsu : BVFIMStandingAssumptions X F f)
    (p : BVFIParameterSeq) :
    Epiconverges
      (fun k x ↦ addIndicatorEReal X (constrainedBarrierValue F f (p.μ k) (p.θ k) (p.τ k)) x)
      (addIndicatorEReal X (bilevelValue F f)) := by
  rw [epiconverges_def]
  intro xBar
  constructor
  · intro xSeq hx
    by_cases hxBar : xBar ∈ X
    · rw [addIndicatorEReal_of_mem hxBar]
      by_contra hlt
      push Not at hlt
      rcases EReal.lt_iff_exists_real_btwn.mp hlt with ⟨b, hbLow, hbHigh⟩
      have hFreq : ∃ᶠ k in atTop,
          addIndicatorEReal X (constrainedBarrierValue F f (p.μ k) (p.θ k) (p.τ k)) (xSeq k) <
            (b : EReal) :=
        frequently_lt_of_liminf_lt (by isBoundedDefault) hbLow
      have hFreqIn : ∃ᶠ k in atTop,
          xSeq k ∈ X ∧
            constrainedBarrierValue F f (p.μ k) (p.θ k) (p.τ k) (xSeq k) < (b : EReal) := by
        refine hFreq.mono fun k hk ↦ ?_
        by_cases hkIn : xSeq k ∈ X
        · rw [addIndicatorEReal_of_mem hkIn] at hk
          exact ⟨hkIn, hk⟩
        · rw [addIndicatorEReal_of_notMem hkIn] at hk
          exact (not_top_lt hk).elim
      rcases extraction_of_frequently_atTop hFreqIn with ⟨σ, hσMono, hσ⟩
      have hRelLe : ∀ t : ℕ,
          relaxedValue F f (p.μ (σ t)) (xSeq (σ t)) ≤
            constrainedBarrierValue F f (p.μ (σ t)) (p.θ (σ t)) (p.τ (σ t)) (xSeq (σ t)) := by
        intro t
        rw [constrainedBarrierValue_def]
        refine le_iInf₂ fun y hy ↦ ?_
        have hSlackPos : 0 < regLLValue f (p.μ (σ t)) (xSeq (σ t)) - f (xSeq (σ t), y) :=
          sub_pos.mpr hy.2
        have hSlackLe : regLLValue f (p.μ (σ t)) (xSeq (σ t)) - f (xSeq (σ t), y) ≤ 1 := by
          linarith [hy.1]
        have hLogNonpos :
            Real.log (regLLValue f (p.μ (σ t)) (xSeq (σ t)) - f (xSeq (σ t), y)) ≤ 0 :=
          Real.log_nonpos hSlackPos.le hSlackLe
        have hQuadNonneg : 0 ≤ (p.θ (σ t) / 2) * ‖y‖ ^ 2 := by
          have := (p.θ_pos (σ t)).le
          positivity
        have hPenaltyNonpos :
            p.τ (σ t) *
              Real.log (regLLValue f (p.μ (σ t)) (xSeq (σ t)) - f (xSeq (σ t), y)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (p.τ_pos (σ t)).le hLogNonpos
        rw [relaxedValue_def]
        refine (iInf₂_le y ⟨hy.1, sub_nonpos.mpr hy.2.le⟩).trans (EReal.coe_le_coe_iff.mpr ?_)
        rw [barrierObj_def]
        linarith
      have hLem2 := le_liminf_relaxedValue
        hAsu.contDiff_F.continuous hAsu.contDiff_f.continuous hAsu.llSolSet_nonempty
        hxBar (hAsu.levelBounded.imp
          (fun h ↦ (isLevelBoundedLocallyUniformlyOn_def _ _).mp h xBar hxBar)
          (fun h ↦ (isLevelBoundedLocallyUniformlyOn_def _ _).mp h xBar hxBar))
        (fun t ↦ (p.μ₁_pos (σ t)).le)
        (p.tendsto_μ₁.comp hσMono.tendsto_atTop) (p.tendsto_μ₂.comp hσMono.tendsto_atTop)
        (fun t ↦ (hσ t).1) (hx.comp hσMono.tendsto_atTop)
      have hSubBound :
          liminf (fun t ↦ relaxedValue F f (p.μ (σ t)) (xSeq (σ t))) atTop ≤ (b : EReal) :=
        (liminf_le_limsup).trans
          (limsup_le_of_le (by isBoundedDefault)
            (Eventually.of_forall fun t ↦ (hRelLe t).trans (hσ t).2.le))
      have hSubBound' :
          liminf (fun t ↦ relaxedValue F f (p.μ₁ (σ t), (p.μ₂ ∘ σ) t) (xSeq (σ t))) atTop ≤
            (b : EReal) := by
        simpa only [Function.comp_apply, ← BVFIParameterSeq.μ_def] using hSubBound
      exact not_lt_of_ge (hLem2.trans hSubBound') hbHigh
    · rw [addIndicatorEReal_of_notMem hxBar]
      have hNotMem : ∀ᶠ k in atTop, xSeq k ∉ X :=
        hx.eventually (hX.isClosed.isOpen_compl.mem_nhds hxBar)
      have hEqTop : ∀ᶠ k in atTop,
          addIndicatorEReal X (constrainedBarrierValue F f (p.μ k) (p.θ k) (p.τ k)) (xSeq k) =
            ⊤ :=
        hNotMem.mono fun _ hk ↦ addIndicatorEReal_of_notMem hk
      exact le_liminf_of_le (by isBoundedDefault) (hEqTop.mono fun _ h ↦ h.ge)
  · refine ⟨fun _ ↦ xBar, tendsto_const_nhds, ?_⟩
    by_cases hxBar : xBar ∈ X
    · simp only [addIndicatorEReal_of_mem hxBar]
      exact limsup_constrainedBarrierValue_le (hAsu.llSolSet_nonempty xBar hxBar) p
    · rw [addIndicatorEReal_of_notMem hxBar]
      exact le_top

end Proposition2

section Theorem1

variable {m n : ℕ}

/-- **Theorem 1(1)**: under `BVFIMStandingAssumptions X F f` and vanishing
positive parameters $p : \mathrm{BVFIParameterSeq}$,
$\limsup_{k \to \infty} (\inf_{x \in \mathcal{X}} \varphi_k(x)) \le
\inf_{x \in \mathcal{X}} \varphi(x)$. -/
theorem limsup_iInf_barrierValue_le
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (p : BVFIParameterSeq) :
    limsup (fun k ↦ ⨅ x ∈ X, barrierValue F f (p.μ k) (p.θ k) (p.τ k) x) atTop ≤
      ⨅ x ∈ X, bilevelValue F f x := by
  refine le_iInf₂ fun x hx ↦ ?_
  have hLe : ∀ k, (⨅ z ∈ X, barrierValue F f (p.μ k) (p.θ k) (p.τ k) z) ≤
      barrierValue F f (p.μ k) (p.θ k) (p.τ k) x := fun k ↦ biInf_le _ hx
  exact (limsup_le_limsup (Eventually.of_forall hLe)).trans
    (limsup_barrierValue_le p)

/-- Upper bound analogous to Theorem 1(1) for `constrainedBarrierValue`. -/
theorem limsup_iInf_constrainedBarrierValue_le
    {X : Set (EuclideanSpace ℝ (Fin m))}
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hS : ∀ x ∈ X, (llSolSet f x).Nonempty)
    (p : BVFIParameterSeq) :
    limsup (fun k ↦ ⨅ x ∈ X, constrainedBarrierValue F f (p.μ k) (p.θ k) (p.τ k) x) atTop ≤
      ⨅ x ∈ X, bilevelValue F f x := by
  refine le_iInf₂ fun x hx ↦ ?_
  have hLe : ∀ k, (⨅ z ∈ X, constrainedBarrierValue F f (p.μ k) (p.θ k) (p.τ k) z) ≤
      constrainedBarrierValue F f (p.μ k) (p.θ k) (p.τ k) x := fun k ↦ biInf_le _ hx
  exact (limsup_le_limsup (Eventually.of_forall hLe)).trans
    (limsup_constrainedBarrierValue_le (hS x hx) p)

/-- Fundamental theorem of epiconvergent minimization (Bonnans–Shapiro Proposition 4.6):
if $\varphi_k + \delta_{\mathcal{X}} \xrightarrow{e} \varphi + \delta_{\mathcal{X}}$ on a closed
set $\mathcal{X}$, and a subsequence of global minimizers $x_\ell \in \arg\min_{x \in \mathcal{X}}
\varphi_{\sigma(\ell)}(x)$ converges to $\tilde{x}$, then $\tilde{x} \in
\arg\min_{x \in \mathcal{X}} \varphi(x)$ and $\lim_{\ell \to \infty}
\inf_{x \in \mathcal{X}} \varphi_{\sigma(\ell)}(x) = \inf_{x \in \mathcal{X}} \varphi(x)$. -/
theorem tendsto_argmin_of_epiconverges
    {E : Type*} [TopologicalSpace E]
    {X : Set E} (hX : IsClosed X)
    {φSeq : ℕ → E → EReal} {φ : E → EReal}
    (hEpi : Epiconverges (fun k x ↦ addIndicatorEReal X (φSeq k) x)
      (addIndicatorEReal X φ))
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {xSub : ℕ → E} (hxMem : ∀ l, xSub l ∈ X)
    (hxMin : ∀ l, ∀ x ∈ X, φSeq (σ l) (xSub l) ≤ φSeq (σ l) x)
    {xTilde : E} (hxTendsto : Tendsto xSub atTop (𝓝 xTilde))
    (hLimsupSub : limsup (fun l ↦ ⨅ x ∈ X, φSeq (σ l) x) atTop ≤ ⨅ x ∈ X, φ x) :
    xTilde ∈ X ∧
      (∀ x ∈ X, φ xTilde ≤ φ x) ∧
      Tendsto (fun l ↦ ⨅ x ∈ X, φSeq (σ l) x) atTop (𝓝 (⨅ x ∈ X, φ x)) := by
  have hxTildeMem : xTilde ∈ X :=
    hX.mem_of_tendsto hxTendsto (Eventually.of_forall hxMem)
  classical
  let zSeq : ℕ → E := fun k ↦
    if h : ∃ l, σ l = k then xSub (Classical.choose h) else xTilde
  have hzSub : ∀ l : ℕ, zSeq (σ l) = xSub l := by
    intro l
    have hEx : ∃ l', σ l' = σ l := ⟨l, rfl⟩
    simp only [zSeq, hEx, ↓reduceDIte]
    have hEq : Classical.choose hEx = l := hσ.injective (Classical.choose_spec hEx)
    rw [hEq]
  have hzTendsto : Tendsto zSeq atTop (𝓝 xTilde) := by
    rw [tendsto_nhds] at hxTendsto ⊢
    intro U hU hxU
    rcases eventually_atTop.mp (hxTendsto U hU hxU) with ⟨L, hL⟩
    refine eventually_atTop.mpr ⟨σ L + 1, fun k hk ↦ ?_⟩
    by_cases hEx : ∃ l, σ l = k
    · simp only [zSeq, hEx, ↓reduceDIte]
      have hSpec : σ (Classical.choose hEx) = k := Classical.choose_spec hEx
      have hLt : σ L < σ (Classical.choose hEx) := by omega
      exact hL _ (hσ.lt_iff_lt.mp hLt).le
    · simp only [zSeq, hEx, ↓reduceDIte]
      exact hxU
  rw [epiconverges_def] at hEpi
  have hLiminfFull := (hEpi xTilde).1 zSeq hzTendsto
  rw [addIndicatorEReal_of_mem hxTildeMem] at hLiminfFull
  have hSubEqInf : ∀ l : ℕ,
      addIndicatorEReal X (φSeq (σ l)) (zSeq (σ l)) = ⨅ x ∈ X, φSeq (σ l) x := by
    intro l
    rw [hzSub l, addIndicatorEReal_of_mem (hxMem l)]
    exact le_antisymm (le_iInf₂ (hxMin l)) (biInf_le _ (hxMem l))
  have hLiminfLeSub :
      liminf (fun k ↦ addIndicatorEReal X (φSeq k) (zSeq k)) atTop ≤
        liminf (fun l ↦ ⨅ x ∈ X, φSeq (σ l) x) atTop := by
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hEv : ∀ᶠ k in atTop, c < addIndicatorEReal X (φSeq k) (zSeq k) :=
      eventually_lt_of_lt_liminf hc
    have hEvSub : ∀ᶠ l in atTop, c < ⨅ x ∈ X, φSeq (σ l) x := by
      refine (hσ.tendsto_atTop.eventually hEv).mono fun l hl ↦ ?_
      rwa [hSubEqInf l] at hl
    exact le_liminf_of_le (by isBoundedDefault) (hEvSub.mono fun _ h ↦ h.le)
  have hChain1 : φ xTilde ≤ liminf (fun l ↦ ⨅ x ∈ X, φSeq (σ l) x) atTop :=
    hLiminfFull.trans hLiminfLeSub
  have hChain2 : (⨅ x ∈ X, φ x) ≤ φ xTilde := biInf_le _ hxTildeMem
  have hChain3 :
      liminf (fun l ↦ ⨅ x ∈ X, φSeq (σ l) x) atTop ≤
        limsup (fun l ↦ ⨅ x ∈ X, φSeq (σ l) x) atTop :=
    liminf_le_limsup
  have hInfEq : (⨅ x ∈ X, φ x) = φ xTilde :=
    le_antisymm hChain2 (hChain1.trans (hChain3.trans hLimsupSub))
  have hLiminfEq : liminf (fun l ↦ ⨅ x ∈ X, φSeq (σ l) x) atTop = ⨅ x ∈ X, φ x :=
    le_antisymm (hChain3.trans hLimsupSub) (hInfEq ▸ hChain1)
  have hLimsupEq : limsup (fun l ↦ ⨅ x ∈ X, φSeq (σ l) x) atTop = ⨅ x ∈ X, φ x :=
    le_antisymm hLimsupSub (hLiminfEq ▸ hChain3)
  refine ⟨hxTildeMem, fun x hx ↦ ?_, tendsto_of_le_liminf_of_limsup_le hLiminfEq.ge hLimsupEq.le⟩
  rw [← hInfEq]
  exact biInf_le _ hx

/-- **Theorem 1 (sharp repaired)**: under `BVFIMStandingAssumptions X F f`,
compactness of $\mathcal{X}$, local uniform lower boundedness of $f$ on $\mathcal{X} \times
\mathbb{R}^n$, and vanishing positive parameters $p : \mathrm{BVFIParameterSeq}$:
1. $\limsup_{k \to \infty} (\inf_{x \in \mathcal{X}} \varphi_k(x)) \le \inf_{x \in \mathcal{X}}
   \varphi(x)$, and
2. if $x_\ell \in \arg\min_{x \in \mathcal{X}} \varphi_{\sigma(\ell)}(x)$ converges to
   $\tilde{x}$, then $\tilde{x} \in \arg\min_{x \in \mathcal{X}} \varphi(x)$ and
   $\lim_{\ell \to \infty} \inf_{x \in \mathcal{X}} \varphi_{\sigma(\ell)}(x) =
   \inf_{x \in \mathcal{X}} \varphi(x)$. -/
theorem bvfi_convergence_of_boundedBelow
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : IsCompact X)
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hAsu : BVFIMStandingAssumptions X F f)
    (hfb : IsLocallyUniformlyBoundedBelowOn f X)
    (p : BVFIParameterSeq) :
    (limsup (fun k ↦ ⨅ x ∈ X, barrierValue F f (p.μ k) (p.θ k) (p.τ k) x) atTop ≤
      ⨅ x ∈ X, bilevelValue F f x) ∧
    (∀ {σ : ℕ → ℕ} (_ : StrictMono σ) {xSub : ℕ → EuclideanSpace ℝ (Fin m)}
      (_ : ∀ l, xSub l ∈ X)
      (_ : ∀ l, ∀ x ∈ X,
        barrierValue F f (p.μ (σ l)) (p.θ (σ l)) (p.τ (σ l)) (xSub l) ≤
          barrierValue F f (p.μ (σ l)) (p.θ (σ l)) (p.τ (σ l)) x)
      {xTilde : EuclideanSpace ℝ (Fin m)} (_ : Tendsto xSub atTop (𝓝 xTilde)),
      xTilde ∈ X ∧
        (∀ x ∈ X, bilevelValue F f xTilde ≤ bilevelValue F f x) ∧
        Tendsto (fun l ↦ ⨅ x ∈ X, barrierValue F f (p.μ (σ l)) (p.θ (σ l)) (p.τ (σ l)) x)
          atTop (𝓝 (⨅ x ∈ X, bilevelValue F f x))) := by
  refine ⟨limsup_iInf_barrierValue_le p, ?_⟩
  intro σ hσ xSub hxMem hxMin xTilde hxTendsto
  have hSubLimsup := @limsup_iInf_barrierValue_le m n X F f (p.subseq hσ)
  simp only [p.μ_subseq hσ] at hSubLimsup
  exact tendsto_argmin_of_epiconverges hX.isClosed
    (epiconverges_barrierValue_add_indicator_of_boundedBelow hX hAsu hfb p)
    hσ hxMem hxMin hxTendsto hSubLimsup

/-- **Theorem 1** when the lower-level objective $f$ is locally uniformly
level-bounded in $y$ on $\mathcal{X}$. -/
theorem bvfi_convergence_of_f_levelBounded
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : IsCompact X)
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hAsu : BVFIMStandingAssumptions X F f)
    (hlbf : IsLevelBoundedLocallyUniformlyOn f X)
    (p : BVFIParameterSeq) :
    (limsup (fun k ↦ ⨅ x ∈ X, barrierValue F f (p.μ k) (p.θ k) (p.τ k) x) atTop ≤
      ⨅ x ∈ X, bilevelValue F f x) ∧
    (∀ {σ : ℕ → ℕ} (_ : StrictMono σ) {xSub : ℕ → EuclideanSpace ℝ (Fin m)}
      (_ : ∀ l, xSub l ∈ X)
      (_ : ∀ l, ∀ x ∈ X,
        barrierValue F f (p.μ (σ l)) (p.θ (σ l)) (p.τ (σ l)) (xSub l) ≤
          barrierValue F f (p.μ (σ l)) (p.θ (σ l)) (p.τ (σ l)) x)
      {xTilde : EuclideanSpace ℝ (Fin m)} (_ : Tendsto xSub atTop (𝓝 xTilde)),
      xTilde ∈ X ∧
        (∀ x ∈ X, bilevelValue F f xTilde ≤ bilevelValue F f x) ∧
        Tendsto (fun l ↦ ⨅ x ∈ X, barrierValue F f (p.μ (σ l)) (p.θ (σ l)) (p.τ (σ l)) x)
          atTop (𝓝 (⨅ x ∈ X, bilevelValue F f x))) :=
  bvfi_convergence_of_boundedBelow hX hAsu
    (isLocallyUniformlyBoundedBelowOn_of_isLevelBoundedLocallyUniformlyOn
      hAsu.contDiff_f.continuous hlbf)
    p

/-- **Theorem 1 (slack-constrained repair)** under the exact hypotheses of
Assumption 1 for `constrainedBarrierValue`. -/
theorem bvfi_constrained_convergence
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : IsCompact X)
    {F f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hAsu : BVFIMStandingAssumptions X F f)
    (p : BVFIParameterSeq) :
    (limsup (fun k ↦ ⨅ x ∈ X, constrainedBarrierValue F f (p.μ k) (p.θ k) (p.τ k) x) atTop ≤
      ⨅ x ∈ X, bilevelValue F f x) ∧
    (∀ {σ : ℕ → ℕ} (_ : StrictMono σ) {xSub : ℕ → EuclideanSpace ℝ (Fin m)}
      (_ : ∀ l, xSub l ∈ X)
      (_ : ∀ l, ∀ x ∈ X,
        constrainedBarrierValue F f (p.μ (σ l)) (p.θ (σ l)) (p.τ (σ l)) (xSub l) ≤
          constrainedBarrierValue F f (p.μ (σ l)) (p.θ (σ l)) (p.τ (σ l)) x)
      {xTilde : EuclideanSpace ℝ (Fin m)} (_ : Tendsto xSub atTop (𝓝 xTilde)),
      xTilde ∈ X ∧
        (∀ x ∈ X, bilevelValue F f xTilde ≤ bilevelValue F f x) ∧
        Tendsto (fun l ↦ ⨅ x ∈ X, constrainedBarrierValue F f (p.μ (σ l)) (p.θ (σ l)) (p.τ (σ l)) x)
          atTop (𝓝 (⨅ x ∈ X, bilevelValue F f x))) := by
  refine ⟨limsup_iInf_constrainedBarrierValue_le hAsu.llSolSet_nonempty p, ?_⟩
  intro σ hσ xSub hxMem hxMin xTilde hxTendsto
  have hSubLimsup :=
    @limsup_iInf_constrainedBarrierValue_le m n X F f hAsu.llSolSet_nonempty (p.subseq hσ)
  simp only [p.μ_subseq hσ] at hSubLimsup
  exact tendsto_argmin_of_epiconverges hX.isClosed
    (epiconverges_constrainedBarrierValue_add_indicator hX hAsu p)
    hσ hxMem hxMin hxTendsto hSubLimsup

end Theorem1

end Papers.arxiv_2106_07991
