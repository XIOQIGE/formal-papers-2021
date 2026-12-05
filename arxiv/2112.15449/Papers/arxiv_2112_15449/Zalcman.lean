module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "Certain
   properties of the class of univalent functions with real coefficients", arXiv:2112.15449,
   https://arxiv.org/abs/2112.15449. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15449.CoeffRelations

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import PaperLib.Analysis.Complex.SchlichtSubclasses.Rogosinski
import PaperLib.Analysis.Complex.SchlichtSubclasses.RootTransform
import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import PaperLib.Analysis.UnivalentFunctions.FeketeSzego
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Coefficient Bounds in $\mathcal{U}$ and Zalcman Conjecture for $\mathcal{U}, \mathcal{U}^+$

This module formalizes three main results from Obradović–Tuneski (`arXiv:2112.15449`):

1. The sharp coefficient bound $|a_n| \le n$ ($n \ge 1$) for the general Aksentiev class
   $\mathcal{U}$ (`main.tex:242–244`), proved directly without de Branges' theorem via Jack's
   lemma (`Complex.jacks_lemma`), the subordination $f(z)/z \prec (1 - z)^{-2}$, and Rogosinski's
   coefficient theorem (`Complex.IsConvexAnalytic.rogosinski_norm_taylorCoeffZero_le_one`).
2. **Theorem C** (`main.tex:616–624`, due to Obradović–Tuneski): for $f \in \mathcal{U}$,
   $|a_2 a_3 - a_4| \le 2$ and $|a_2 a_4 - a_5| \le 3$, with equality for the Koebe function
   and its rotations. The proof combines Rouché's theorem (`TauCeti.rouche_add_exists_eq_zero_iff`)
   with Schwarz–Pick and Carlson's coefficient inequality
   (`Complex.carlson_norm_taylorCoeffZero_two_le`).
3. **Theorem 5** (`main.tex:632–639`): the Zalcman conjecture for $n = 2, 3$ in the class
   $\mathcal{U}^+(\lambda)$ ($0 < \lambda \le 1$), namely
   $-(1 + \lambda)\lambda \le a_2 a_3 - a_4 \le \lambda / 2$ and
   $|a_2 a_4 - a_5| \le \lambda + \lambda^2 + \lambda^3$, together with sharpness witnesses.

## Main declarations

- `Papers.arxiv_2112_15449.IsAksentievClassU.exists_isSchwarzMap_invQuotFun_eq`,
  `Papers.arxiv_2112_15449.IsAksentievClassU.isSubordinate_dslope`,
  `Papers.arxiv_2112_15449.IsAksentievClassU.norm_taylorCoeffZero_le`:
  subordination representation $z/f(z) = (1 - \omega(z))^2$, $f(z)/z \prec (1-z)^{-2}$, and the
  bound $|a_n| \le n$ for $f \in \mathcal{U}$.
- `Papers.arxiv_2112_15449.IsAksentievClassU.norm_taylorCoeffZero_two_le`,
  `Papers.arxiv_2112_15449.IsAksentievClassU.two_mul_norm_taylorCoeffZero_invQuotFun_three_le`,
  `Papers.arxiv_2112_15449.IsAksentievClassU.carlson_taylorCoeffZero_invQuotFun_four_le`:
  Rouché bound on $a_2$ and Schur–Carlson bounds on $b_2, b_3, b_4$ for $f \in \mathcal{U}$.
- `Papers.arxiv_2112_15449.theorem_C_part_one`,
  `Papers.arxiv_2112_15449.theorem_C_part_two`,
  `Papers.arxiv_2112_15449.theorem_C_sharp`:
  Theorem C (`|a₂ a₃ - a₄| ≤ 2`, `|a₂ a₄ - a₅| ≤ 3`, and Koebe sharpness).
- `Papers.arxiv_2112_15449.theorem_five_part_one`,
  `Papers.arxiv_2112_15449.theorem_five_part_two`,
  `Papers.arxiv_2112_15449.theorem_five_sharp`:
  Theorem 5 (Zalcman functionals on $\mathcal{U}^+(\lambda)$ and extremal sharpness).

## Source correspondence

In `main.tex` (`arXiv:2112.15449`):
- `main.tex:242–244`: `IsAksentievClassU.exists_isSchwarzMap_invQuotFun_eq`,
  `IsAksentievClassU.isSubordinate_dslope`, `IsAksentievClassU.norm_taylorCoeffZero_le`.
- Section 4, Theorem C (`main.tex:616–624`): `theorem_C_part_one`, `theorem_C_part_two`,
  `theorem_C_sharp`.
- Section 4, Theorem 5 (`main.tex:632–639`): `theorem_five_part_one`, `theorem_five_part_two`,
  `theorem_five_sharp`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology Complex PaperLib.Complex
open scoped BigOperators

namespace Papers.arxiv_2112_15449

/-! ### Coefficient bound $|a_n| \le n$ for $\mathcal{U}$ (`main.tex:242–244`) -/

section ClassUCoeffBound

private lemma taylorCoeffZero_fun_add {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z + g z) n = taylorCoeffZero f n + taylorCoeffZero g n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ f z + g z)
    (a := fun k ↦ taylorCoeffZero f k + taylorCoeffZero g k) (fun _ hz ↦
      ((hasSum_taylorCoeffZero_mul_pow hf hz).add
        (hasSum_taylorCoeffZero_mul_pow hg hz)).congr_fun fun _ ↦ add_mul _ _ _) n

/-- Subordination representation for $\mathcal{U}$ (`main.tex:242–244`): every
`f ∈ Complex.IsAksentievClassU` admits a Schwarz map `ω : ℂ → ℂ` with
`invQuotFun f z = (1 - ω z) ^ 2` on `Metric.ball 0 1`. -/
theorem IsAksentievClassU.exists_isSchwarzMap_invQuotFun_eq {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, invQuotFun f z = (1 - ω z) ^ 2 := by
  have hfS : IsSchlicht f := hf.isSchlicht
  have hfA : IsNormalizedAnalytic f := hf.isNormalizedAnalytic
  obtain ⟨L, hL_diff, hL0, hL_exp, _⟩ := hfS.exists_holomorphic_half_log_dslope
  let u : ℂ → ℂ := fun z ↦ Complex.exp (-L z)
  let ω : ℂ → ℂ := fun z ↦ 1 - u z
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) := hL_diff.neg.cexp
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub hu_diff
  have hω0 : ω 0 = 0 := by simp [ω, u, hL0]
  have hq_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, invQuotFun f z = (1 - ω z) ^ 2 := by
    intro z hz
    rw [invQuotFun_apply, ← hL_exp z hz]
    simp only [ω, u, sub_sub_cancel]
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; ring
  have hmaps : MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z₁ hz₁
    rw [mem_ball_zero_iff]
    by_contra hge
    push Not at hge
    let R : ℝ := ‖z₁‖
    have hR1 : R < 1 := mem_ball_zero_iff.mp hz₁
    let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ (fun z ↦ ‖ω z‖) ⁻¹' Set.Ici (1 : ℝ)
    have hc_norm : ContinuousOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 R) :=
      (hω_diff.continuousOn.mono (Metric.closedBall_subset_ball hR1)).norm
    have hK_closed : IsClosed K :=
      hc_norm.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hK_closed Set.inter_subset_left
    have hK_ne : K.Nonempty := ⟨z₁, mem_closedBall_zero_iff.mpr le_rfl, hge⟩
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK_compact.exists_isMinOn hK_ne continuous_norm.continuousOn
    let r : ℝ := ‖z₀‖
    have hr1 : r < 1 := (mem_closedBall_zero_iff.mp hz₀_mem.1).trans_lt hR1
    have hr0 : 0 < r := by
      refine lt_of_le_of_ne (norm_nonneg z₀) fun h0 ↦ ?_
      have hz₀_zero : z₀ = 0 := norm_eq_zero.mp h0.symm
      have h1_le : (1 : ℝ) ≤ ‖ω 0‖ := hz₀_zero ▸ hz₀_mem.2
      rw [hω0, norm_zero] at h1_le
      norm_num at h1_le
    have hball_lt : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖ω z‖ < 1 := by
      intro z hz
      by_contra h1_le
      push Not at h1_le
      have hzR : z ∈ Metric.closedBall (0 : ℂ) R :=
        mem_closedBall_zero_iff.mpr
          ((mem_ball_zero_iff.mp hz).le.trans (mem_closedBall_zero_iff.mp hz₀_mem.1))
      have hzK : z ∈ K := ⟨hzR, h1_le⟩
      have hmin := hz₀_min hzK
      exact not_lt_of_ge hmin (mem_ball_zero_iff.mp hz)
    have hclosed_le : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖ω z‖ ≤ 1 := by
      intro z hz
      have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz
      have hcont : ContinuousAt (fun w ↦ ‖ω w‖) z :=
        (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz_ball)).continuousAt.norm
      have htend : Tendsto (fun t : ℝ ↦ ‖ω ((t : ℂ) * z)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖ω z‖) := by
        have hray : Tendsto (fun t : ℝ ↦ (t : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
          have hc : Continuous (fun t : ℝ ↦ (t : ℂ) * z) := by fun_prop
          simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        exact hcont.tendsto.comp hray
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) ht.1.le).trans_lt
          (mul_lt_of_lt_one_left hr0 ht.2)
      exact (hball_lt _ htz).le
    have hωz₀_norm : ‖ω z₀‖ = 1 :=
      le_antisymm (hclosed_le z₀ (mem_closedBall_zero_iff.mpr le_rfl)) hz₀_mem.2
    have hωz₀_ne : ω z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hωz₀_norm]; exact one_ne_zero)
    have hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r) z₀ := fun z hz ↦ by
      dsimp only; rw [hωz₀_norm]; exact hclosed_le z hz
    obtain ⟨k, hk1, hk_eq⟩ := Complex.jacks_lemma hr0 hr1 hω_diff hω0 rfl hmax hωz₀_ne
    have hmul_deriv : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ := by
      rw [← hk_eq, div_mul_cancel₀ _ hωz₀_ne]
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr1
      (mem_closedBall_zero_iff.mpr le_rfl)
    have h1ω_ne : ∀ z : ℂ, 1 - ω z ≠ 0 := fun z ↦ by
      simp only [ω, u, sub_sub_cancel]; exact Complex.exp_ne_zero _
    have hf_eq_ball : Set.EqOn f (fun w ↦ w / (1 - ω w) ^ 2) (Metric.ball 0 1) := by
      intro w hw
      rw [hfA.eq_mul_dslope w, ← hL_exp w hw]
      simp only [ω, u, sub_sub_cancel]
      rw [← Complex.exp_nat_mul, div_eq_mul_inv, ← Complex.exp_neg]
      congr 2; push_cast; ring
    have hω_at : HasDerivAt ω (deriv ω z₀) z₀ :=
      (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ball)).hasDerivAt
    have hden_at : HasDerivAt (fun w : ℂ ↦ (1 - ω w) ^ 2)
        (2 * (1 - ω z₀) * (-deriv ω z₀)) z₀ := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 - ω w) (-deriv ω z₀) z₀ := by
        simpa using hω_at.const_sub (1 : ℂ)
      exact (h1.pow 2).congr_deriv (by ring)
    have hf_at : HasDerivAt f
        (((1 - ω z₀) ^ 2 - z₀ * (2 * (1 - ω z₀) * (-deriv ω z₀))) / ((1 - ω z₀) ^ 2) ^ 2) z₀ := by
      have hd := ((hasDerivAt_id' z₀).div hden_at (pow_ne_zero 2 (h1ω_ne z₀))).congr_deriv
        (by simp only [one_mul]; rfl)
      exact hd.congr_of_eventuallyEq
        (hf_eq_ball.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀_ball))
    have hdslope_z₀ : dslope f 0 z₀ = ((1 - ω z₀) ^ 2)⁻¹ := by
      have h := hq_eq z₀ hz₀_ball
      rw [invQuotFun_apply] at h
      rw [← inv_inv (dslope f 0 z₀), h]
    have halg : deriv f z₀ / (dslope f 0 z₀) ^ 2 - 1 =
        ω z₀ * (((2 * k - 2 : ℝ) : ℂ) - ((2 * k - 1 : ℝ) : ℂ) * ω z₀) := by
      rw [hf_at.deriv, hdslope_z₀]
      have hne1 : 1 - ω z₀ ≠ 0 := h1ω_ne z₀
      have hstep1 : (((1 - ω z₀) ^ 2 - z₀ * (2 * (1 - ω z₀) * (-deriv ω z₀))) /
          ((1 - ω z₀) ^ 2) ^ 2) / (((1 - ω z₀) ^ 2)⁻¹) ^ 2 - 1 =
          (1 - ω z₀) ^ 2 + 2 * (1 - ω z₀) * (z₀ * deriv ω z₀) - 1 := by
        field_simp [hne1]; ring
      rw [hstep1, hmul_deriv]
      push_cast; ring
    have hnorm_ge : 1 ≤ ‖deriv f z₀ / (dslope f 0 z₀) ^ 2 - 1‖ := by
      rw [halg, norm_mul, hωz₀_norm, one_mul]
      have htri : ‖((2 * k - 1 : ℝ) : ℂ) * ω z₀‖ - ‖((2 * k - 2 : ℝ) : ℂ)‖ ≤
          ‖((2 * k - 2 : ℝ) : ℂ) - ((2 * k - 1 : ℝ) : ℂ) * ω z₀‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (((2 * k - 1 : ℝ) : ℂ) * ω z₀)
          ((2 * k - 2 : ℝ) : ℂ)
      have h1 : ‖((2 * k - 1 : ℝ) : ℂ) * ω z₀‖ = 2 * k - 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hωz₀_norm, mul_one]
      have h2 : ‖((2 * k - 2 : ℝ) : ℂ)‖ = 2 * k - 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [h1, h2] at htri
      linarith
    exact not_lt_of_ge hnorm_ge (hf.norm_deriv_div_dslope_sq_sub_one_lt hz₀_ball)
  exact ⟨ω, isSchwarzMap_iff.mpr ⟨hω_diff, hmaps, hω0⟩, hq_eq⟩

/-- Subordination criterion (`main.tex:243`): for every `f ∈ Complex.IsAksentievClassU`,
`f(z) / z` (`dslope f 0`) is subordinate to `1 / (1 - z) ^ 2` on `Metric.ball 0 1`. -/
theorem IsAksentievClassU.isSubordinate_dslope {f : ℂ → ℂ} (hf : IsAksentievClassU f) :
    IsSubordinate (dslope f 0) (fun z : ℂ ↦ 1 / (1 - z) ^ 2) := by
  obtain ⟨ω, hω, hq_eq⟩ := IsAksentievClassU.exists_isSchwarzMap_invQuotFun_eq hf
  rw [isSubordinate_iff]
  refine ⟨ω, hω, fun z hz ↦ ?_⟩
  have hq := hq_eq z hz
  rw [invQuotFun_apply] at hq
  rw [Function.comp_apply, one_div, ← hq, inv_inv]

/-- Coefficient bound $|a_n| \le n$ ($n \ge 1$) for the general Aksentiev class $\mathcal{U}$,
proved via subordination to $(1 - z)^{-2}$ and Rogosinski's theorem without de Branges' theorem
(`main.tex:242–244`). -/
theorem IsAksentievClassU.norm_taylorCoeffZero_le {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) (n : ℕ) (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  obtain ⟨ω, hω, hq_eq⟩ := IsAksentievClassU.exists_isSchwarzMap_invQuotFun_eq hf
  have h1ω_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ω z ≠ 0 := fun z hz h0 ↦ by
    have hlt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
    have heq : ω z = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hlt
    exact lt_irrefl _ hlt
  let g : ℂ → ℂ := fun z ↦ ω z / (1 - ω z)
  let h : ℂ → ℂ := fun z ↦ (1 - ω z)⁻¹
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hω.differentiableOn.div ((differentiableOn_const 1).sub hω.differentiableOn) h1ω_ne
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    ((differentiableOn_const 1).sub hω.differentiableOn).inv h1ω_ne
  have hsub : IsSubordinate g (fun z : ℂ ↦ z / (1 - z)) :=
    isSubordinate_iff.mpr ⟨ω, hω, fun _ _ ↦ rfl⟩
  have hg_bound : ∀ k : ℕ, 1 ≤ k → ‖taylorCoeffZero g k‖ ≤ 1 := fun k hk ↦
    PaperLib.Complex.IsConvexAnalytic.rogosinski_norm_taylorCoeffZero_le_one
      isConvexAnalytic_div_one_sub hsub hg_diff hk
  have hh_eq : h =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + g z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hne := h1ω_ne z hz
    dsimp only [h, g]
    field_simp [hne]; ring
  have hh_an : AnalyticAt ℂ h 0 := hh_diff.analyticAt (ball_mem_nhds 0 one_pos)
  have hconst_succ : ∀ k : ℕ, taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) (k + 1) = 0 := fun k ↦ by
    rw [taylorCoeffZero_def, iteratedDeriv_succ', deriv_const', iteratedDeriv_const]
    simp
  have hh_bound : ∀ k : ℕ, ‖taylorCoeffZero h k‖ ≤ 1 := by
    intro k
    rcases k with _ | k
    · rw [taylorCoeffZero_zero]; simp [h, hω.map_zero]
    · rw [taylorCoeffZero_congr_nhds hh_eq (k + 1),
        taylorCoeffZero_fun_add (differentiableOn_const 1) hg_diff (k + 1),
        hconst_succ k, zero_add]
      exact hg_bound (k + 1) (Nat.succ_pos k)
  have hdslope_eq : dslope f 0 =ᶠ[𝓝 (0 : ℂ)] fun z ↦ h z * h z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hq := hq_eq z hz
    rw [invQuotFun_apply] at hq
    rw [← inv_inv (dslope f 0 z), hq]
    dsimp only [h]
    rw [← sq, inv_pow]
  have hp_an : AnalyticAt ℂ (dslope f 0) 0 :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.analyticAt (ball_mem_nhds 0 one_pos)
  have hfeq : f = fun z ↦ z * dslope f 0 z := funext hf.isNormalizedAnalytic.eq_mul_dslope
  have hcoeff : taylorCoeffZero f (m + 1) =
      ∑ k ∈ Finset.range (m + 1), taylorCoeffZero h k * taylorCoeffZero h (m - k) := by
    calc taylorCoeffZero f (m + 1)
        = taylorCoeffZero (fun z ↦ z * dslope f 0 z) (m + 1) := by rw [← hfeq]
      _ = taylorCoeffZero (dslope f 0) m := taylorCoeffZero_id_mul hp_an m
      _ = taylorCoeffZero (fun z ↦ h z * h z) m := taylorCoeffZero_congr_nhds hdslope_eq m
      _ = ∑ k ∈ Finset.range (m + 1), taylorCoeffZero h k * taylorCoeffZero h (m - k) :=
          taylorCoeffZero_mul_of_analyticAt hh_an hh_an m
  rw [hcoeff]
  calc ‖∑ k ∈ Finset.range (m + 1), taylorCoeffZero h k * taylorCoeffZero h (m - k)‖
      ≤ ∑ k ∈ Finset.range (m + 1), ‖taylorCoeffZero h k * taylorCoeffZero h (m - k)‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (m + 1), ‖taylorCoeffZero h k‖ * ‖taylorCoeffZero h (m - k)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
    _ ≤ ∑ _k ∈ Finset.range (m + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simpa using mul_le_mul (hh_bound k) (hh_bound (m - k)) (norm_nonneg _) zero_le_one
    _ = ((m + 1 : ℕ) : ℝ) := by simp

end ClassUCoeffBound

/-! ### Rouché bound, Schur–Carlson bounds, and Theorem C (`main.tex:616–624`) -/

section TheoremC

private lemma exists_invQuot_decomp_of_isAksentievClassU {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (Metric.ball 0 1) ∧
      H 0 = 0 ∧
      (∀ z : ℂ, invQuotFun f z = 1 - taylorCoeffZero f 2 * z + z * H z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv H z‖ ≤ 1) ∧
      deriv H 0 = taylorCoeffZero (invQuotFun f) 2 ∧
      deriv (deriv H) 0 = 2 * taylorCoeffZero (invQuotFun f) 3 ∧
      taylorCoeffZero (deriv H) 2 = 3 * taylorCoeffZero (invQuotFun f) 4 := by
  have hfA := hf.isNormalizedAnalytic
  let p : ℂ → ℂ := dslope f 0
  let q : ℂ → ℂ := invQuotFun f
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) := hfA.differentiableOn_dslope
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    differentiableOn_invQuotFun hfA fun _ hz ↦ hf.dslope_ne_zero hz
  have hp_an : AnalyticAt ℂ p 0 := hp_diff.analyticAt (ball_mem_nhds 0 one_pos)
  have hq_an : AnalyticAt ℂ q 0 := hq_diff.analyticAt (ball_mem_nhds 0 one_pos)
  have hq0 : q 0 = 1 := invQuotFun_zero hfA
  have hmul : (fun z ↦ q z * p z) =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ (1 : ℂ)) :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun w hw ↦ by
      dsimp only [q, p]
      rw [invQuotFun_apply, inv_mul_cancel₀ (hf.dslope_ne_zero hw)]
  have hq1_eq : taylorCoeffZero q 1 = -taylorCoeffZero f 2 := by
    have h := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hq_an hp_an hq0 hmul 1
    have hp1 : taylorCoeffZero p 1 = taylorCoeffZero f 2 := by
      have hfeq : f = fun z ↦ z * p z := funext hfA.eq_mul_dslope
      rw [← taylorCoeffZero_id_mul hp_an 1, ← hfeq]
    have hconst : taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) 1 = 0 := by
      rw [taylorCoeffZero_def, iteratedDeriv_const]; simp
    have hico : Finset.Ico 1 (1 + 1) = {1} := by decide
    have hp0 : taylorCoeffZero p 0 = 1 := by
      rw [taylorCoeffZero_zero]; exact hfA.dslope_zero
    rw [hp1, hconst, zero_sub, hico, Finset.sum_singleton, Nat.sub_self, hp0, mul_one] at h
    rw [h, neg_neg]
  let a₂ : ℂ := taylorCoeffZero f 2
  let ψ : ℂ → ℂ := fun z ↦ q z - 1 + a₂ * z
  have h0_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (hq_diff.sub (differentiableOn_const 1)).add
      ((differentiableOn_const a₂).mul differentiableOn_id)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hq0]
  have hdψ0 : deriv ψ 0 = 0 := by
    have hq_at0 := (hq_diff.differentiableAt h0_nhds).hasDerivAt
    have hψ_at0 : HasDerivAt ψ (deriv q 0 + a₂ * 1) 0 :=
      (hq_at0.sub_const 1).add ((hasDerivAt_id' (0 : ℂ)).const_mul a₂)
    rw [hψ_at0.deriv, mul_one, ← taylorCoeffZero_one q, hq1_eq]
    simp [a₂]
  let H : ℂ → ℂ := dslope ψ 0
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope h0_nhds).mpr hψ_diff
  have hH0 : H 0 = 0 := by simp [H, hdψ0]
  have hq_decomp : ∀ z : ℂ, q z = 1 - a₂ * z + z * H z := fun z ↦ by
    have hs := sub_smul_dslope ψ 0 z
    rw [sub_zero, smul_eq_mul, hψ0, sub_zero] at hs
    change z * H z = ψ z at hs
    dsimp only [ψ] at hs
    linear_combination -hs
  have hident : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z / (p z) ^ 2 - 1 = -z ^ 2 * deriv H z := fun z hz ↦ by
    have hH_d := (hH_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hq_d : HasDerivAt q (-a₂ + H z + z * deriv H z) z := by
      refine ((((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id' z).const_mul a₂)).add
        ((hasDerivAt_id' z).fun_mul hH_d)).congr_of_eventuallyEq
        (Eventually.of_forall hq_decomp)).congr_deriv ?_
      simp; ring
    have hid0 := invQuot_deriv_identity hfA (fun _ hw ↦ hf.dslope_ne_zero hw) hz
    change deriv f z / (p z) ^ 2 = q z - z * deriv q z at hid0
    rw [hid0, hq_d.deriv, hq_decomp z]
    ring
  let Φ : ℂ → ℂ := fun z ↦ -z ^ 2 * deriv H z
  let Φ₁ : ℂ → ℂ := fun z ↦ -z * deriv H z
  have hH'_diff : DifferentiableOn ℂ (deriv H) (Metric.ball 0 1) := hH_diff.deriv isOpen_ball
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 1) :=
    (differentiableOn_id.pow 2).neg.mul hH'_diff
  have hΦ₁_diff : DifferentiableOn ℂ Φ₁ (Metric.ball 0 1) := differentiableOn_id.neg.mul hH'_diff
  have hΦ_maps : MapsTo Φ (Metric.ball 0 1) (Metric.closedBall (Φ 0) 1) := fun z hz ↦ by
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    rw [hΦ0, mem_closedBall_zero_iff]
    dsimp only [Φ]
    rw [← hident z hz]
    exact (hf.norm_deriv_div_dslope_sq_sub_one_lt hz).le
  have hdΦ_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope Φ 0 z = Φ₁ z := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same]
      have hd0 : HasDerivAt Φ 0 0 :=
        (((hasDerivAt_id' (0 : ℂ)).pow 2).neg.mul
          (hH'_diff.differentiableAt h0_nhds).hasDerivAt).congr_deriv (by simp)
      rw [hd0.deriv]; simp [Φ₁]
    · rw [dslope_of_ne _ hz0, slope_def_field]
      simp only [Φ, Φ₁, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_mul, sub_zero]
      field_simp [hz0]
  have hΦ₁_maps : MapsTo Φ₁ (Metric.ball 0 1) (Metric.closedBall (Φ₁ 0) 1) := fun z hz ↦ by
    have hΦ₁0 : Φ₁ 0 = 0 := by simp [Φ₁]
    rw [hΦ₁0, mem_closedBall_zero_iff, ← hdΦ_eq z hz]
    simpa using norm_dslope_le_div_of_mapsTo_ball hΦ_diff hΦ_maps hz
  have hdΦ₁_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope Φ₁ 0 z = -deriv H z := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same]
      exact (((hasDerivAt_id (0 : ℂ)).neg.mul
        (hH'_diff.differentiableAt h0_nhds).hasDerivAt).congr_deriv (by simp)).deriv
    · rw [dslope_of_ne _ hz0, slope_def_field]
      simp only [Φ₁, neg_zero, zero_mul, sub_zero]
      field_simp [hz0]
  have hderivH_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv H z‖ ≤ 1 := fun z hz ↦ by
    rw [← norm_neg, ← hdΦ₁_eq z hz]
    simpa using norm_dslope_le_div_of_mapsTo_ball hΦ₁_diff hΦ₁_maps hz
  have hH_an : AnalyticAt ℂ H 0 := hH_diff.analyticAt (ball_mem_nhds 0 one_pos)
  have hcoeff_H' : ∀ m : ℕ, taylorCoeffZero (deriv H) m =
      ((m + 1 : ℕ) : ℂ) * taylorCoeffZero q (m + 2) := by
    intro m
    have hlin : taylorCoeffZero (fun z : ℂ ↦ 1 - a₂ * z) (m + 2) = 0 := by
      have hd1 : deriv (fun z : ℂ ↦ 1 - a₂ * z) = fun _ ↦ -a₂ := funext fun z ↦ by
        rw [(((hasDerivAt_id' z).const_mul a₂).const_sub 1).deriv]; ring
      have hiter : iteratedDeriv (m + 2) (fun z : ℂ ↦ 1 - a₂ * z) 0 = 0 := by
        rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', deriv_const', iteratedDeriv_const]
        simp
      rw [taylorCoeffZero_def, hiter, zero_div]
    have hq_eq_m : taylorCoeffZero q (m + 2) = taylorCoeffZero H (m + 1) := by
      have hqf : q = fun z ↦ (1 - a₂ * z) + z * H z := funext hq_decomp
      have ha_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - a₂ * z) (Metric.ball 0 1) :=
        (differentiableOn_const 1).sub ((differentiableOn_const a₂).mul differentiableOn_id)
      have hzH_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z * H z) (Metric.ball 0 1) :=
        differentiableOn_id.mul hH_diff
      rw [hqf, taylorCoeffZero_fun_add ha_diff hzH_diff (m + 2), hlin, zero_add,
        taylorCoeffZero_id_mul hH_an]
    rw [hq_eq_m, taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ',
      Nat.factorial_succ, Nat.cast_mul]
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hne]
  have hc0 : deriv H 0 = taylorCoeffZero q 2 := by
    have h := hcoeff_H' 0
    simpa [taylorCoeffZero_zero] using h
  have hc1 : deriv (deriv H) 0 = 2 * taylorCoeffZero q 3 := by
    have h := hcoeff_H' 1
    simpa [taylorCoeffZero_one] using h
  have hc2 : taylorCoeffZero (deriv H) 2 = 3 * taylorCoeffZero q 4 := by
    simp [hcoeff_H' 2]
  exact ⟨H, hH_diff, hH0, hq_decomp, hderivH_le, hc0, hc1, hc2⟩

/-- Bound `‖b₂‖ ≤ 1` for `f ∈ Complex.IsAksentievClassU`. -/
theorem IsAksentievClassU.norm_taylorCoeffZero_invQuotFun_two_le_one {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) :
    ‖taylorCoeffZero (invQuotFun f) 2‖ ≤ 1 := by
  obtain ⟨H, _, _, _, hderivH_le, hc0, _, _⟩ := exists_invQuot_decomp_of_isAksentievClassU hf
  rw [← hc0]
  exact hderivH_le 0 (mem_ball_self one_pos)

/-- Schur–Pick bound `2 * ‖b₃‖ ≤ 1 - ‖b₂‖ ^ 2` for `f ∈ Complex.IsAksentievClassU`. -/
theorem IsAksentievClassU.two_mul_norm_taylorCoeffZero_invQuotFun_three_le {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) :
    2 * ‖taylorCoeffZero (invQuotFun f) 3‖ ≤ 1 - ‖taylorCoeffZero (invQuotFun f) 2‖ ^ 2 := by
  obtain ⟨H, hH_diff, _, _, hderivH_le, hc0, hc1, _⟩ :=
    exists_invQuot_decomp_of_isAksentievClassU hf
  have hsp := schwarzPick_norm_deriv_zero_le_one_sub_sq (hH_diff.deriv isOpen_ball) hderivH_le
  rw [hc0, hc1, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hsp
  exact hsp

/-- Carlson's inequality `(1 + ‖b₂‖) * (3 * ‖b₄‖) ≤ (1 - ‖b₂‖ ^ 2) * (1 + ‖b₂‖) - 4 * ‖b₃‖ ^ 2`
for `f ∈ Complex.IsAksentievClassU`. -/
theorem IsAksentievClassU.carlson_taylorCoeffZero_invQuotFun_four_le {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) :
    (1 + ‖taylorCoeffZero (invQuotFun f) 2‖) * (3 * ‖taylorCoeffZero (invQuotFun f) 4‖) ≤
      (1 - ‖taylorCoeffZero (invQuotFun f) 2‖ ^ 2) * (1 + ‖taylorCoeffZero (invQuotFun f) 2‖) -
        4 * ‖taylorCoeffZero (invQuotFun f) 3‖ ^ 2 := by
  obtain ⟨H, hH_diff, _, _, hderivH_le, hc0, hc1, hc2⟩ :=
    exists_invQuot_decomp_of_isAksentievClassU hf
  have hcarl := carlson_norm_taylorCoeffZero_two_le (hH_diff.deriv isOpen_ball) hderivH_le
  rw [hc0, hc1, hc2, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    show ‖(3 : ℂ)‖ = 3 by norm_num, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hcarl
  exact hcarl

private lemma mobius_dist_real_bound {x y r : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hquad : (1 - r ^ 2) * (1 - x * y) ^ 2 ≤ (1 - y ^ 2) * (1 - x ^ 2)) :
    y ≤ x + (1 - x ^ 2) * r := by
  have hy_le_frac : y ≤ (x + r) / (1 + x * r) := by
    by_contra hlt
    push Not at hlt
    have h1xr_pos : 0 < 1 + x * r := by positivity
    have hf1 : 0 < (1 + x * r) * y - (x + r) := by
      linarith only [(div_lt_iff₀ h1xr_pos).mp hlt]
    have hf2 : 0 < (1 - x * r) * y - (x - r) := by
      have h1m_pos : 0 < 1 - x * r := by
        have hxr_le : x * r ≤ x * 1 := mul_le_mul_of_nonneg_left hr1.le hx0
        linarith only [hxr_le, hx1]
      have hlt1 : x + r < (1 + x * r) * y := by linarith only [hf1]
      have hmul_gt : (1 - x * r) * (x + r) < (1 - x * r) * ((1 + x * r) * y) :=
        mul_lt_mul_of_pos_left hlt1 h1m_pos
      have hcomm : (1 + x * r) * ((1 - x * r) * y - (x - r)) =
          (1 - x * r) * ((1 + x * r) * y) - (1 + x * r) * (x - r) := by ring
      have hrhs : (1 - x * r) * (x + r) - (1 + x * r) * (x - r) = 2 * r * (1 - x ^ 2) := by ring
      have h1x2_nn : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr (pow_le_one₀ hx0 hx1.le)
      have hrhs_nn : 0 ≤ 2 * r * (1 - x ^ 2) := by positivity
      have hpos : 0 < (1 + x * r) * ((1 - x * r) * y - (x - r)) := by
        linarith only [hmul_gt, hcomm, hrhs, hrhs_nn]
      exact pos_of_mul_pos_right hpos h1xr_pos.le
    have hprod_pos : 0 < ((1 + x * r) * y - (x + r)) * ((1 - x * r) * y - (x - r)) :=
      mul_pos hf1 hf2
    have hfac : ((1 + x * r) * y - (x + r)) * ((1 - x * r) * y - (x - r)) =
        (1 - r ^ 2) * (1 - x * y) ^ 2 - (1 - y ^ 2) * (1 - x ^ 2) := by ring
    linarith only [hprod_pos, hfac, hquad]
  have hfrac_le : (x + r) / (1 + x * r) ≤ x + (1 - x ^ 2) * r := by
    rw [div_le_iff₀ (by positivity)]
    have h1x2_nn : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr (pow_le_one₀ hx0 hx1.le)
    have hdiff : (x + (1 - x ^ 2) * r) * (1 + x * r) - (x + r) = x * (1 - x ^ 2) * r ^ 2 := by
      ring
    have hnn : 0 ≤ x * (1 - x ^ 2) * r ^ 2 := by positivity
    linarith only [hdiff, hnn]
  exact hy_le_frac.trans hfrac_le

private lemma norm_le_add_norm_zero_mul_of_norm_le_one {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_bdd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖g z‖ ≤ ‖g 0‖ + (1 - ‖g 0‖ ^ 2) * ‖z‖ := by
  have hx0 : 0 ≤ ‖g 0‖ := norm_nonneg (g 0)
  have hx1 : ‖g 0‖ ≤ 1 := hg_bdd 0 (mem_ball_self one_pos)
  rcases hx1.eq_or_lt with hx_eq | hx_lt
  · have hismax : IsMaxOn (norm ∘ g) (Metric.ball 0 1) 0 := fun w hw ↦ by
      dsimp only [Function.comp_apply]
      rw [hx_eq]
      exact hg_bdd w hw
    have hconst := eq_const_of_exists_max hg_diff (mem_ball_self one_pos) hismax
    have hgz : g z = g 0 := hconst hz
    rw [hgz, hx_eq]
    norm_num
  · have hmaps : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (hg_bdd w hw) fun hmax ↦ ?_
      have hismax : IsMaxOn (norm ∘ g) (Metric.ball 0 1) w := fun u hu ↦ by
        simp only [Function.comp_apply, hmax]; exact hg_bdd u hu
      have hconst := eq_const_of_exists_max hg_diff hw hismax
      have h0 := hconst (mem_ball_self one_pos)
      simp only [Function.const_apply] at h0
      rw [← h0] at hmax
      linarith only [hx_lt, hmax]
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_diff hmaps hz (mem_ball_self one_pos)
    rw [TauCeti.pseudoHyperbolicExpr_zero_right,
      TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm] at hsp
    have hy0 : 0 ≤ ‖g z‖ := norm_nonneg (g z)
    have hy1 : ‖g z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
    have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hden_pos : 0 < ‖1 - starRingEnd ℂ (g 0) * g z‖ :=
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hy1.le hx_lt
    have h1 : ‖g z - g 0‖ ≤ ‖z‖ * ‖1 - starRingEnd ℂ (g 0) * g z‖ :=
      (div_le_iff₀ hden_pos).mp hsp
    have h2 : ‖g z - g 0‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖1 - starRingEnd ℂ (g 0) * g z‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg (g z - g 0)) h1 2).trans_eq (mul_pow _ _ 2)
    have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (g z) (g 0)
    have h3 : (1 - ‖z‖ ^ 2) * ‖1 - starRingEnd ℂ (g 0) * g z‖ ^ 2 ≤
        (1 - ‖g z‖ ^ 2) * (1 - ‖g 0‖ ^ 2) := by
      have hid' : ‖1 - starRingEnd ℂ (g 0) * g z‖ ^ 2 =
          (1 - ‖g z‖ ^ 2) * (1 - ‖g 0‖ ^ 2) + ‖g z - g 0‖ ^ 2 := by linarith only [hid]
      have hmul : (1 - ‖z‖ ^ 2) * ‖1 - starRingEnd ℂ (g 0) * g z‖ ^ 2 =
          ‖1 - starRingEnd ℂ (g 0) * g z‖ ^ 2 -
            ‖z‖ ^ 2 * ‖1 - starRingEnd ℂ (g 0) * g z‖ ^ 2 := by ring
      linarith only [hmul, hid', h2]
    have hlow : 1 - ‖g 0‖ * ‖g z‖ ≤ ‖1 - starRingEnd ℂ (g 0) * g z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (g 0) * g z)
      simpa only [norm_one, norm_mul, norm_conj] using htri
    have hxy_le : ‖g 0‖ * ‖g z‖ ≤ 1 :=
      (mul_le_mul hx_lt.le hy1.le hy0 zero_le_one).trans_eq (one_mul 1)
    have hlow_sq : (1 - ‖g 0‖ * ‖g z‖) ^ 2 ≤ ‖1 - starRingEnd ℂ (g 0) * g z‖ ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hxy_le) hlow 2
    have h1r2_nn : 0 ≤ 1 - ‖z‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
    have hquad : (1 - ‖z‖ ^ 2) * (1 - ‖g 0‖ * ‖g z‖) ^ 2 ≤ (1 - ‖g z‖ ^ 2) * (1 - ‖g 0‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left hlow_sq h1r2_nn).trans h3
    exact mobius_dist_real_bound hx0 hx_lt hr0 hr1 hquad

/-- Rouché upper bound on $|a_2|$ for $f \in \mathcal{U}$:
`‖taylorCoeffZero f 2‖ ≤ 1 + ‖b₂‖ + (1 - ‖b₂‖ ^ 2) / 2`. -/
theorem IsAksentievClassU.norm_taylorCoeffZero_two_le {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) :
    ‖taylorCoeffZero f 2‖ ≤
      1 + ‖taylorCoeffZero (invQuotFun f) 2‖ +
        (1 - ‖taylorCoeffZero (invQuotFun f) 2‖ ^ 2) / 2 := by
  obtain ⟨H, hH_diff, hH0, hq_decomp, hderivH_le, hc0, _, _⟩ :=
    exists_invQuot_decomp_of_isAksentievClassU hf
  set b₂ : ℂ := taylorCoeffZero (invQuotFun f) 2
  set a₂ : ℂ := taylorCoeffZero f 2
  have hH_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖H z‖ ≤ ‖z‖ * ‖b₂‖ + (1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2 / 2 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let γ : ℝ → ℂ := fun t ↦ H ((t : ℂ) * z)
    let γ' : ℝ → ℂ := fun t ↦ z * deriv H ((t : ℂ) * z)
    have h_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hH_at : HasDerivAt H (deriv H ((t : ℂ) * z)) ((t : ℂ) * z) :=
        (hH_diff.differentiableAt (isOpen_ball.mem_nhds (h_ball t ht))).hasDerivAt
      have hray : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
      exact (hH_at.scomp t hray).congr_deriv (by simp [γ', smul_eq_mul, mul_comm])
    have hcont : ContinuousOn γ' (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hH'_cont : ContinuousOn (deriv H) (Metric.ball 0 1) :=
        (hH_diff.deriv isOpen_ball).continuousOn
      have hmap : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Set.Icc 0 1) (Metric.ball 0 1) :=
        fun t ht ↦ h_ball t ht
      exact continuousOn_const.mul
        (hH'_cont.comp (continuous_ofReal.mul continuous_const).continuousOn hmap)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hγ1 : γ 1 = H z := by simp [γ]
    have hγ0 : γ 0 = 0 := by simp [γ, hH0]
    rw [hγ1, hγ0, sub_zero] at hftc
    have hnorm_int : ‖H z‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖γ' t‖ ≤ ‖z‖ * ‖b₂‖ + (1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2 * t := by
      intro t ht
      dsimp only [γ']
      rw [norm_mul]
      have hsp := norm_le_add_norm_zero_mul_of_norm_le_one (hH_diff.deriv isOpen_ball)
        hderivH_le (h_ball t ht)
      rw [hc0, norm_mul, norm_real, Real.norm_of_nonneg ht.1] at hsp
      have hmul := mul_le_mul_of_nonneg_left hsp (norm_nonneg z)
      refine hmul.trans_eq ?_
      ring
    have hrhs_cont : ContinuousOn (fun t : ℝ ↦ ‖z‖ * ‖b₂‖ + (1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2 * t)
        (Set.uIcc 0 1) := by fun_prop
    have hint_mono : (∫ t in (0 : ℝ)..1, ‖γ' t‖) ≤
        ∫ t in (0 : ℝ)..1, (‖z‖ * ‖b₂‖ + (1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2 * t) :=
      intervalIntegral.integral_mono_on zero_le_one hcont.norm.intervalIntegrable
        hrhs_cont.intervalIntegrable hpt_le
    have hint_eval : (∫ t in (0 : ℝ)..1, (‖z‖ * ‖b₂‖ + (1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2 * t)) =
        ‖z‖ * ‖b₂‖ + (1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2 / 2 := by
      have hderiv_rhs : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ ‖z‖ * ‖b₂‖ * s + (1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2 * s ^ 2 / 2)
            (‖z‖ * ‖b₂‖ + (1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2 * t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ ‖z‖ * ‖b₂‖ * s) (‖z‖ * ‖b₂‖ * 1) t :=
          (hasDerivAt_id' t).const_mul (‖z‖ * ‖b₂‖)
        have h2 : HasDerivAt (fun s : ℝ ↦ (1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2 * s ^ 2 / 2)
            ((1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2 * (2 * t) / 2) t :=
          (((hasDerivAt_pow 2 t).const_mul ((1 - ‖b₂‖ ^ 2) * ‖z‖ ^ 2)).div_const 2).congr_deriv
            (by norm_num)
        exact (h1.add h2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rhs hrhs_cont.intervalIntegrable]
      ring
    exact hnorm_int.trans (hint_mono.trans_eq hint_eval)
  by_contra hlt
  push Not at hlt
  let M : ℝ := 1 + ‖b₂‖ + (1 - ‖b₂‖ ^ 2) / 2
  have hb2_le : ‖b₂‖ ≤ 1 := IsAksentievClassU.norm_taylorCoeffZero_invQuotFun_two_le_one hf
  have h1b_0 : 0 ≤ 1 - ‖b₂‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hb2_le)
  have hM_ge : 1 ≤ M := by dsimp only [M]; linarith only [norm_nonneg b₂, h1b_0]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have ha2_pos : 0 < ‖a₂‖ := lt_trans hM_pos hlt
  let r : ℝ := (1 + M / ‖a₂‖) / 2
  have hr_gt : M / ‖a₂‖ < r := by
    have hdiv_lt : M / ‖a₂‖ < 1 := (div_lt_one ha2_pos).mpr hlt
    dsimp only [r]; linarith only [hdiv_lt]
  have hr0 : 0 < r := lt_trans (div_pos hM_pos ha2_pos) hr_gt
  have hr1 : r < 1 := by
    have hdiv_lt : M / ‖a₂‖ < 1 := (div_lt_one ha2_pos).mpr hlt
    dsimp only [r]; linarith only [hdiv_lt]
  let F : ℂ → ℂ := fun z ↦ -a₂ * z
  let G : ℂ → ℂ := fun z ↦ 1 + z * H z
  have hF_an : AnalyticOnNhd ℂ F (Metric.closedBall 0 r) :=
    (differentiable_id.const_mul (-a₂)).differentiableOn.analyticOnNhd isOpen_univ |>.mono
      (subset_univ _)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    (differentiableOn_const 1).add (differentiableOn_id.mul hH_diff)
  have hG_an : AnalyticOnNhd ℂ G (Metric.closedBall 0 r) :=
    (hG_diff.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hr1)
  have hs : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖G z‖ < ‖F z‖ := by
    intro z hz
    have hzr : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzr ▸ hr1)
    have hHz := hH_bound z hz_ball
    rw [hzr] at hHz
    have hr2_le : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hr3_le : r ^ 3 ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hG_le : ‖G z‖ ≤ M := by
      calc ‖1 + z * H z‖
          ≤ ‖(1 : ℂ)‖ + ‖z * H z‖ := norm_add_le _ _
        _ = 1 + r * ‖H z‖ := by rw [norm_one, norm_mul, hzr]
        _ ≤ 1 + r * (r * ‖b₂‖ + (1 - ‖b₂‖ ^ 2) * r ^ 2 / 2) := by
            gcongr
        _ = 1 + ‖b₂‖ * r ^ 2 + (1 - ‖b₂‖ ^ 2) * r ^ 3 / 2 := by ring
        _ ≤ 1 + ‖b₂‖ * 1 + (1 - ‖b₂‖ ^ 2) * 1 / 2 := by
            gcongr
        _ = M := by simp [M]
    have hF_gt : M < ‖F z‖ := by
      have hF_eq : ‖F z‖ = ‖a₂‖ * r := by simp [F, hzr]
      rw [hF_eq]
      exact (div_lt_iff₀' ha2_pos).mp hr_gt
    exact hG_le.trans_lt hF_gt
  have hzero_F : ∃ z ∈ Metric.ball (0 : ℂ) r, F z = 0 := ⟨0, mem_ball_self hr0, by simp [F]⟩
  obtain ⟨z, hz_ball_r, hz_zero⟩ :=
    (TauCeti.rouche_add_exists_eq_zero_iff hF_an hG_an hs).mp hzero_F
  have hz_ball1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz_ball_r
  have hinv_zero : invQuotFun f z = 0 := by
    rw [hq_decomp z]
    dsimp only [F, G] at hz_zero
    linear_combination hz_zero
  rw [invQuotFun_apply, inv_eq_zero] at hinv_zero
  exact hf.dslope_ne_zero hz_ball1 hinv_zero

/-- Identity $a_2 a_3 - a_4 = a_2 b_2 + b_3$ for $f \in \mathcal{U}$, where $b_n$ are the Taylor
coefficients of `invQuotFun f`. -/
theorem IsAksentievClassU.taylorCoeffZero_two_mul_three_sub_four {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) :
    taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4 =
      taylorCoeffZero f 2 * taylorCoeffZero (invQuotFun f) 2 +
        taylorCoeffZero (invQuotFun f) 3 := by
  have hfA := hf.isNormalizedAnalytic
  have hq_an : AnalyticAt ℂ (invQuotFun f) 0 :=
    (differentiableOn_invQuotFun hfA fun _ hz ↦ hf.dslope_ne_zero hz).analyticAt
      (ball_mem_nhds 0 one_pos)
  have hp_an : AnalyticAt ℂ (dslope f 0) 0 :=
    hfA.differentiableOn_dslope.analyticAt (ball_mem_nhds 0 one_pos)
  have hmul : (fun z ↦ invQuotFun f z * dslope f 0 z) =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ (1 : ℂ)) :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun w hw ↦ by
      dsimp only
      rw [invQuotFun_apply, inv_mul_cancel₀ (hf.dslope_ne_zero hw)]
  have hfeq : f = fun z ↦ z * dslope f 0 z := funext hfA.eq_mul_dslope
  have hp_coeff : ∀ k : ℕ, taylorCoeffZero (dslope f 0) k = taylorCoeffZero f (k + 1) := fun k ↦ by
    rw [← taylorCoeffZero_id_mul hp_an k, ← hfeq]
  have hconst_succ : ∀ k : ℕ, taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) (k + 1) = 0 := fun k ↦ by
    rw [taylorCoeffZero_def, iteratedDeriv_succ', deriv_const', iteratedDeriv_const]
    simp
  have hmul_c : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 2),
        taylorCoeffZero (invQuotFun f) k * taylorCoeffZero f (m + 1 - k + 1) = 0 := by
    intro m
    have heq := taylorCoeffZero_congr_nhds hmul (m + 1)
    rw [taylorCoeffZero_mul_of_analyticAt hq_an hp_an (m + 1), hconst_succ m] at heq
    simpa only [hp_coeff] using heq
  have h1 := hmul_c 0
  have h3 := hmul_c 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, taylorCoeffZero_zero,
    invQuotFun_zero hfA, one_mul] at h1 h3
  norm_num [taylorCoeffZero_one, hfA.deriv_zero] at h1 h3
  linear_combination -h3 + taylorCoeffZero f 3 * h1

/-- Identity $a_2 a_4 - a_5 = a_3 b_2 + a_2 b_3 + b_4$ for $f \in \mathcal{U}$, where $b_n$ are the
Taylor coefficients of `invQuotFun f`. -/
theorem IsAksentievClassU.taylorCoeffZero_two_mul_four_sub_five {f : ℂ → ℂ}
    (hf : IsAksentievClassU f) :
    taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 5 =
      taylorCoeffZero f 3 * taylorCoeffZero (invQuotFun f) 2 +
        taylorCoeffZero f 2 * taylorCoeffZero (invQuotFun f) 3 +
        taylorCoeffZero (invQuotFun f) 4 := by
  have hfA := hf.isNormalizedAnalytic
  have hq_an : AnalyticAt ℂ (invQuotFun f) 0 :=
    (differentiableOn_invQuotFun hfA fun _ hz ↦ hf.dslope_ne_zero hz).analyticAt
      (ball_mem_nhds 0 one_pos)
  have hp_an : AnalyticAt ℂ (dslope f 0) 0 :=
    hfA.differentiableOn_dslope.analyticAt (ball_mem_nhds 0 one_pos)
  have hmul : (fun z ↦ invQuotFun f z * dslope f 0 z) =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ (1 : ℂ)) :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun w hw ↦ by
      dsimp only
      rw [invQuotFun_apply, inv_mul_cancel₀ (hf.dslope_ne_zero hw)]
  have hfeq : f = fun z ↦ z * dslope f 0 z := funext hfA.eq_mul_dslope
  have hp_coeff : ∀ k : ℕ, taylorCoeffZero (dslope f 0) k = taylorCoeffZero f (k + 1) := fun k ↦ by
    rw [← taylorCoeffZero_id_mul hp_an k, ← hfeq]
  have hconst_succ : ∀ k : ℕ, taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) (k + 1) = 0 := fun k ↦ by
    rw [taylorCoeffZero_def, iteratedDeriv_succ', deriv_const', iteratedDeriv_const]
    simp
  have hmul_c : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 2),
        taylorCoeffZero (invQuotFun f) k * taylorCoeffZero f (m + 1 - k + 1) = 0 := by
    intro m
    have heq := taylorCoeffZero_congr_nhds hmul (m + 1)
    rw [taylorCoeffZero_mul_of_analyticAt hq_an hp_an (m + 1), hconst_succ m] at heq
    simpa only [hp_coeff] using heq
  have h1 := hmul_c 0
  have h4 := hmul_c 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, taylorCoeffZero_zero,
    invQuotFun_zero hfA, one_mul] at h1 h4
  norm_num [taylorCoeffZero_one, hfA.deriv_zero] at h1 h4
  linear_combination -h4 + taylorCoeffZero f 4 * h1

private lemma zalcman_two_real_bound {a₂ x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 2 * y ≤ 1 - x ^ 2) (ha₂ : a₂ ≤ 1 + x + (1 - x ^ 2) / 2) :
    a₂ * x + y ≤ 2 := by
  have hx1_sq : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  have hy' : y ≤ (1 - x ^ 2) / 2 := by linarith only [hy]
  have hmul : a₂ * x ≤ (1 + x + (1 - x ^ 2) / 2) * x :=
    mul_le_mul_of_nonneg_right ha₂ hx0
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h3x2 : 0 ≤ 3 - x ^ 2 := by linarith only [hx1_sq]
  have hpos : 0 ≤ (1 - x) * (3 - x ^ 2) / 2 := by positivity
  have hid : (1 + x + (1 - x ^ 2) / 2) * x + (1 - x ^ 2) / 2 =
      2 - (1 - x) * (3 - x ^ 2) / 2 := by ring
  linarith only [hmul, hy', hid, hpos]

private lemma zalcman_three_real_bound {a₂ a₃ x y z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy : 2 * y ≤ 1 - x ^ 2)
    (hcarl : (1 + x) * (3 * z) ≤ (1 - x ^ 2) * (1 + x) - 4 * y ^ 2)
    (ha₂ : a₂ ≤ 1 + x + (1 - x ^ 2) / 2) (ha₃ : a₃ ≤ 3) :
    a₃ * x + a₂ * y + z ≤ 3 := by
  have hlin : a₃ * x + a₂ * y + z ≤ 3 * x + (1 + x + (1 - x ^ 2) / 2) * y + z := by
    have h1 : a₃ * x ≤ 3 * x := mul_le_mul_of_nonneg_right ha₃ hx0
    have h2 : a₂ * y ≤ (1 + x + (1 - x ^ 2) / 2) * y := mul_le_mul_of_nonneg_right ha₂ hy0
    linarith only [h1, h2]
  have h1x_pos : 0 < 1 + x := by linarith only [hx0]
  suffices hmul : 6 * (1 + x) * (3 * x + (1 + x + (1 - x ^ 2) / 2) * y + z) ≤ 6 * (1 + x) * 3 by
    have h6 : 0 < 6 * (1 + x) := by linarith only [h1x_pos]
    exact hlin.trans (le_of_mul_le_mul_left hmul h6)
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, d = (1 - x ^ 2) / 2 - y := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by linarith only [hy, hd_eq]
  have hx1_sq : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  have h1x2_0 : 0 ≤ 1 - x ^ 2 := sub_nonneg.mpr hx1_sq
  have hA : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hB : 0 ≤ 1 - (1 - x) ^ 2 := sub_nonneg.mpr (pow_le_one₀ hA (by linarith only [hx0]))
  have hP1 : 0 ≤ (1 - x ^ 2) / 2 *
      (4 + 21 * (1 - x) + 3 * (1 - x) * (1 - (1 - x) ^ 2) + 2 * (1 - x) ^ 2) := by positivity
  have hP2 : 0 ≤ (1 + x) * (1 + 11 * x + 3 * x * (1 - x)) * d := by positivity
  have hP3 : 0 ≤ 8 * d ^ 2 := by positivity
  have hid : 6 * (1 + x) * 3 -
      (6 * (1 + x) * (3 * x + (1 + x + (1 - x ^ 2) / 2) * y) +
        2 * ((1 - x ^ 2) * (1 + x) - 4 * y ^ 2)) =
      (1 - x ^ 2) / 2 *
        (4 + 21 * (1 - x) + 3 * (1 - x) * (1 - (1 - x) ^ 2) + 2 * (1 - x) ^ 2) +
        (1 + x) * (1 + 11 * x + 3 * x * (1 - x)) * d + 8 * d ^ 2 := by
    rw [hd_eq]; ring
  have hcarl2 : 6 * (1 + x) * z ≤ 2 * ((1 - x ^ 2) * (1 + x) - 4 * y ^ 2) := by
    linarith only [hcarl]
  have hmul_eq : 6 * (1 + x) * (3 * x + (1 + x + (1 - x ^ 2) / 2) * y + z) =
      6 * (1 + x) * (3 * x + (1 + x + (1 - x ^ 2) / 2) * y) + 6 * (1 + x) * z := by ring
  linarith only [hmul_eq, hcarl2, hid, hP1, hP2, hP3]

/-- **Theorem C, part (i)** (`main.tex:620`, `[MONT-NSJOM]`): for every
$f \in \mathcal{U}$, $|a_2 a_3 - a_4| \le 2$. -/
theorem theorem_C_part_one {f : ℂ → ℂ} (hf : IsAksentievClassU f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤ 2 := by
  rw [IsAksentievClassU.taylorCoeffZero_two_mul_three_sub_four hf]
  have htri : ‖taylorCoeffZero f 2 * taylorCoeffZero (invQuotFun f) 2 +
      taylorCoeffZero (invQuotFun f) 3‖ ≤
      ‖taylorCoeffZero f 2‖ * ‖taylorCoeffZero (invQuotFun f) 2‖ +
        ‖taylorCoeffZero (invQuotFun f) 3‖ := by
    simpa only [norm_mul] using norm_add_le
      (taylorCoeffZero f 2 * taylorCoeffZero (invQuotFun f) 2)
      (taylorCoeffZero (invQuotFun f) 3)
  exact htri.trans (zalcman_two_real_bound
    (norm_nonneg (taylorCoeffZero (invQuotFun f) 2))
    (IsAksentievClassU.norm_taylorCoeffZero_invQuotFun_two_le_one hf)
    (IsAksentievClassU.two_mul_norm_taylorCoeffZero_invQuotFun_three_le hf)
    (IsAksentievClassU.norm_taylorCoeffZero_two_le hf))

/-- **Theorem C, part (ii)** (`main.tex:621`, `[MONT-NSJOM]`): for every
$f \in \mathcal{U}$, $|a_2 a_4 - a_5| \le 3$. -/
theorem theorem_C_part_two {f : ℂ → ℂ} (hf : IsAksentievClassU f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 5‖ ≤ 3 := by
  rw [IsAksentievClassU.taylorCoeffZero_two_mul_four_sub_five hf]
  have ha3_le : ‖taylorCoeffZero f 3‖ ≤ 3 := by
    simpa using IsAksentievClassU.norm_taylorCoeffZero_le hf 3 (by decide)
  have htri : ‖taylorCoeffZero f 3 * taylorCoeffZero (invQuotFun f) 2 +
      taylorCoeffZero f 2 * taylorCoeffZero (invQuotFun f) 3 +
      taylorCoeffZero (invQuotFun f) 4‖ ≤
      ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero (invQuotFun f) 2‖ +
        ‖taylorCoeffZero f 2‖ * ‖taylorCoeffZero (invQuotFun f) 3‖ +
        ‖taylorCoeffZero (invQuotFun f) 4‖ := by
    have h1 := norm_add_le
      (taylorCoeffZero f 3 * taylorCoeffZero (invQuotFun f) 2 +
        taylorCoeffZero f 2 * taylorCoeffZero (invQuotFun f) 3)
      (taylorCoeffZero (invQuotFun f) 4)
    have h2 : ‖taylorCoeffZero f 3 * taylorCoeffZero (invQuotFun f) 2 +
        taylorCoeffZero f 2 * taylorCoeffZero (invQuotFun f) 3‖ ≤
        ‖taylorCoeffZero f 3‖ * ‖taylorCoeffZero (invQuotFun f) 2‖ +
          ‖taylorCoeffZero f 2‖ * ‖taylorCoeffZero (invQuotFun f) 3‖ := by
      simpa only [norm_mul] using norm_add_le
        (taylorCoeffZero f 3 * taylorCoeffZero (invQuotFun f) 2)
        (taylorCoeffZero f 2 * taylorCoeffZero (invQuotFun f) 3)
    linarith only [h1, h2]
  exact htri.trans (zalcman_three_real_bound
    (norm_nonneg (taylorCoeffZero (invQuotFun f) 2))
    (IsAksentievClassU.norm_taylorCoeffZero_invQuotFun_two_le_one hf)
    (norm_nonneg (taylorCoeffZero (invQuotFun f) 3))
    (IsAksentievClassU.two_mul_norm_taylorCoeffZero_invQuotFun_three_le hf)
    (IsAksentievClassU.carlson_taylorCoeffZero_invQuotFun_four_le hf)
    (IsAksentievClassU.norm_taylorCoeffZero_two_le hf)
    ha3_le)

/-- Every rotated Koebe function $k_\theta(z) = z / (1 - e^{i\theta} z)^2$ lies in
`Complex.IsAksentievClassU`. -/
theorem isAksentievClassU_rotatedKoebeFun (θ : ℝ) :
    IsAksentievClassU (rotatedKoebeFun θ) := by
  rw [isAksentievClassU_iff_punctured]
  have hfS := isSchlicht_rotatedKoebeFun θ
  refine ⟨hfS.isNormalizedAnalytic, fun z hz hz0 ↦ ?_⟩
  have hne : 1 - Complex.exp (θ * I) * z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (by
      simpa [Complex.norm_exp_ofReal_mul_I] using mem_ball_zero_iff.mp hz)).ne_zero
  refine ⟨?_, ?_⟩
  · rw [rotatedKoebeFun_apply]
    exact div_ne_zero hz0 (pow_ne_zero 2 hne)
  · rw [(hasDerivAt_rotatedKoebeFun θ hne).deriv, rotatedKoebeFun_apply]
    have halg : (z / (z / (1 - Complex.exp (θ * I) * z) ^ 2)) ^ 2 *
        ((1 + Complex.exp (θ * I) * z) / (1 - Complex.exp (θ * I) * z) ^ 3) - 1 =
        -(Complex.exp (θ * I) * z) ^ 2 := by
      field_simp [hz0, hne]; ring
    rw [halg, norm_neg, norm_pow, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero

/-- **Sharpness of Theorem C** (`main.tex:623`): equality holds in both parts of Theorem C for
`Complex.koebeFun` and for every `Complex.rotatedKoebeFun θ`. -/
theorem theorem_C_sharp (θ : ℝ) :
    IsAksentievClassU koebeFun ∧
      ‖taylorCoeffZero koebeFun 2 * taylorCoeffZero koebeFun 3 - taylorCoeffZero koebeFun 4‖ = 2 ∧
      ‖taylorCoeffZero koebeFun 2 * taylorCoeffZero koebeFun 4 - taylorCoeffZero koebeFun 5‖ = 3 ∧
      IsAksentievClassU (rotatedKoebeFun θ) ∧
      ‖taylorCoeffZero (rotatedKoebeFun θ) 2 * taylorCoeffZero (rotatedKoebeFun θ) 3 -
          taylorCoeffZero (rotatedKoebeFun θ) 4‖ = 2 ∧
      ‖taylorCoeffZero (rotatedKoebeFun θ) 2 * taylorCoeffZero (rotatedKoebeFun θ) 4 -
          taylorCoeffZero (rotatedKoebeFun θ) 5‖ = 3 := by
  have hk_mem : IsAksentievClassU koebeFun :=
    (isAksentievClassU_rotatedKoebeFun 0).congr fun z _ ↦ rotatedKoebeFun_zero z
  have hk2 : taylorCoeffZero koebeFun 2 = 2 := by simpa using taylorCoeffZero_koebeFun_succ 1
  have hk3 : taylorCoeffZero koebeFun 3 = 3 := by simpa using taylorCoeffZero_koebeFun_succ 2
  have hk4 : taylorCoeffZero koebeFun 4 = 4 := by simpa using taylorCoeffZero_koebeFun_succ 3
  have hk5 : taylorCoeffZero koebeFun 5 = 5 := by simpa using taylorCoeffZero_koebeFun_succ 4
  have hrot_coeff : ∀ n : ℕ, taylorCoeffZero (rotatedKoebeFun θ) (n + 1) =
      ((n + 1 : ℕ) : ℂ) * Complex.exp (((n : ℕ) : ℂ) * θ * I) := by
    intro n
    let a : ℕ → ℂ := fun k ↦ match k with
      | 0 => 0
      | m + 1 => ((m + 1 : ℕ) : ℂ) * Complex.exp (((m : ℕ) : ℂ) * θ * I)
    have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : ℕ ↦ a k * z ^ k) (rotatedKoebeFun θ z) := fun z hz ↦
      (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by
        simpa [a] using hasSum_rotatedKoebeFun θ hz)
    exact taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)
  have hr2 : taylorCoeffZero (rotatedKoebeFun θ) 2 = 2 * Complex.exp (θ * I) := by
    simpa using hrot_coeff 1
  have hr3 : taylorCoeffZero (rotatedKoebeFun θ) 3 = 3 * Complex.exp ((2 * θ : ℝ) * I) := by
    convert hrot_coeff 2 using 2; push_cast; ring
  have hr4 : taylorCoeffZero (rotatedKoebeFun θ) 4 = 4 * Complex.exp ((3 * θ : ℝ) * I) := by
    convert hrot_coeff 3 using 2; push_cast; ring
  have hr5 : taylorCoeffZero (rotatedKoebeFun θ) 5 = 5 * Complex.exp ((4 * θ : ℝ) * I) := by
    convert hrot_coeff 4 using 2; push_cast; ring
  refine ⟨hk_mem, ?_, ?_, isAksentievClassU_rotatedKoebeFun θ, ?_, ?_⟩
  · rw [hk2, hk3, hk4]; norm_num
  · rw [hk2, hk4, hk5]; norm_num
  · rw [hr2, hr3, hr4]
    have hexp : Complex.exp ((θ : ℂ) * I) * Complex.exp (((2 * θ : ℝ) : ℂ) * I) =
        Complex.exp (((3 * θ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have halg : 2 * Complex.exp ((θ : ℂ) * I) * (3 * Complex.exp (((2 * θ : ℝ) : ℂ) * I)) -
        4 * Complex.exp (((3 * θ : ℝ) : ℂ) * I) =
        2 * Complex.exp (((3 * θ : ℝ) : ℂ) * I) := by
      linear_combination 6 * hexp
    rw [halg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
  · rw [hr2, hr4, hr5]
    have hexp : Complex.exp ((θ : ℂ) * I) * Complex.exp (((3 * θ : ℝ) : ℂ) * I) =
        Complex.exp (((4 * θ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have halg : 2 * Complex.exp ((θ : ℂ) * I) * (4 * Complex.exp (((3 * θ : ℝ) : ℂ) * I)) -
        5 * Complex.exp (((4 * θ : ℝ) : ℂ) * I) =
        3 * Complex.exp (((4 * θ : ℝ) : ℂ) * I) := by
      linear_combination 8 * hexp
    rw [halg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num

end TheoremC

/-! ### Theorem 5: Zalcman conjecture for $n = 2, 3$ in $\mathcal{U}^+(\lambda)$ -/

section TheoremFive

private lemma zalcman_two_eq {f : ℂ → ℂ} (hf : HasNonnegInvQuotCoeffs f) :
    taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4 =
      ((-(invQuotCoeff f 1 * invQuotCoeff f 2) + invQuotCoeff f 3 : ℝ) : ℂ) := by
  rw [hf.taylorCoeffZero_two_eq, hf.taylorCoeffZero_three_eq, hf.taylorCoeffZero_four_eq]
  push_cast; ring

private lemma zalcman_three_eq {f : ℂ → ℂ} (hf : HasNonnegInvQuotCoeffs f) :
    taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 5 =
      ((invQuotCoeff f 1 ^ 2 * invQuotCoeff f 2 - invQuotCoeff f 1 * invQuotCoeff f 3 -
        invQuotCoeff f 2 ^ 2 + invQuotCoeff f 4 : ℝ) : ℂ) := by
  rw [hf.taylorCoeffZero_two_eq, hf.taylorCoeffZero_four_eq, hf.taylorCoeffZero_five_eq]
  push_cast; ring

/-- **Theorem 5, part (i)** (`main.tex:635`): for `f ∈ IsClassUPlus lam` (`0 < lam`),
`a₂ a₃ - a₄` is real and satisfies `-(1 + lam) * lam ≤ (a₂ * a₃ - a₄).re ≤ lam / 2`. -/
theorem theorem_five_part_one {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    -(1 + lam) * lam ≤ (taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4).re ∧
      (taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4).re ≤ lam / 2 ∧
      (taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4).im = 0 := by
  have hfP := hf.hasNonnegInvQuotCoeffs
  rw [zalcman_two_eq hfP, ofReal_re, ofReal_im]
  have hb1_0 : 0 ≤ invQuotCoeff f 1 := hfP.invQuotCoeff_nonneg 1
  have hb2_0 : 0 ≤ invQuotCoeff f 2 := hfP.invQuotCoeff_nonneg 2
  have hb3_0 : 0 ≤ invQuotCoeff f 3 := hfP.invQuotCoeff_nonneg 3
  have hb1_le : invQuotCoeff f 1 ≤ 1 + lam := hf.b1_le_one_add_lam hlam
  have hb2_le : invQuotCoeff f 2 ≤ lam := hf.b2_le hlam
  have hb3_le : invQuotCoeff f 3 ≤ lam / 2 := hf.b3_le hlam
  have hprod : invQuotCoeff f 1 * invQuotCoeff f 2 ≤ (1 + lam) * lam :=
    mul_le_mul hb1_le hb2_le hb2_0 (by linarith only [hlam])
  have hprod_0 : 0 ≤ invQuotCoeff f 1 * invQuotCoeff f 2 := mul_nonneg hb1_0 hb2_0
  refine ⟨?_, ?_, rfl⟩
  · linarith only [hprod, hb3_0]
  · linarith only [hprod_0, hb3_le]

/-- **Theorem 5, part (ii)** (`main.tex:636`): for `f ∈ IsClassUPlus lam` (`0 < lam`),
`‖a₂ * a₄ - a₅‖ ≤ lam + lam ^ 2 + lam ^ 3` (with `a₂ * a₄ - a₅` real). -/
theorem theorem_five_part_two {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ} (hf : IsClassUPlus lam f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 5‖ ≤
        lam + lam ^ 2 + lam ^ 3 ∧
      -(lam + lam ^ 2 + lam ^ 3) ≤
        (taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 5).re ∧
      (taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 5).re ≤
        lam + lam ^ 2 + lam ^ 3 ∧
      (taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 5).im = 0 := by
  have hfP := hf.hasNonnegInvQuotCoeffs
  rw [zalcman_three_eq hfP, Complex.norm_real, Real.norm_eq_abs, ofReal_re, ofReal_im]
  set b₁ : ℝ := invQuotCoeff f 1
  set b₂ : ℝ := invQuotCoeff f 2
  set b₃ : ℝ := invQuotCoeff f 3
  set b₄ : ℝ := invQuotCoeff f 4
  have hb1_0 : 0 ≤ b₁ := hfP.invQuotCoeff_nonneg 1
  have hb2_0 : 0 ≤ b₂ := hfP.invQuotCoeff_nonneg 2
  have hb3_0 : 0 ≤ b₃ := hfP.invQuotCoeff_nonneg 3
  have hb4_0 : 0 ≤ b₄ := hfP.invQuotCoeff_nonneg 4
  have hb1_le : b₁ ≤ 1 + lam := hf.b1_le_one_add_lam hlam
  have hb1_half : b₁ ≤ 1 + (lam + b₂) / 2 := hf.b1_le_one_add_half_sum hlam
  have hb2_le : b₂ ≤ lam := hf.b2_le hlam
  have hb3_le : b₃ ≤ lam / 2 := hf.b3_le hlam
  have hb234 : b₂ + 2 * b₃ + 3 * b₄ ≤ lam := hf.b2_add_two_b3_add_three_b4_le hlam
  have hlower : -(lam + lam ^ 2 + lam ^ 3) ≤ b₁ ^ 2 * b₂ - b₁ * b₃ - b₂ ^ 2 + b₄ := by
    have hsq_nn : 0 ≤ b₁ ^ 2 * b₂ := by positivity
    have h1 : -b₁ * b₃ - b₂ ^ 2 ≤ b₁ ^ 2 * b₂ - b₁ * b₃ - b₂ ^ 2 + b₄ :=
      by linarith only [hsq_nn, hb4_0]
    have hb13 : b₁ * b₃ ≤ (1 + lam) * (lam / 2) :=
      mul_le_mul hb1_le hb3_le hb3_0 (by linarith only [hlam])
    have hb2_sq : b₂ ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hb2_0 hb2_le 2
    have h2 : -(1 + lam) * (lam / 2) - lam ^ 2 ≤ -b₁ * b₃ - b₂ ^ 2 := by
      linarith only [hb13, hb2_sq]
    have h3 : (lam + lam ^ 2 + lam ^ 3) - ((1 + lam) * (lam / 2) + lam ^ 2) =
        lam * ((lam - 1 / 4) ^ 2 + 7 / 16) := by ring
    have h4 : 0 ≤ lam * ((lam - 1 / 4) ^ 2 + 7 / 16) := by positivity
    linarith only [h1, h2, h3, h4]
  have hupper : b₁ ^ 2 * b₂ - b₁ * b₃ - b₂ ^ 2 + b₄ ≤ lam + lam ^ 2 + lam ^ 3 := by
    have hsq : b₁ ^ 2 * b₂ ≤ (1 + (lam + b₂) / 2) ^ 2 * b₂ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb1_0 hb1_half 2) hb2_0
    have hb4_le : b₄ ≤ (lam - b₂) / 3 := by linarith only [hb234, hb3_0]
    have hb13_nn : 0 ≤ b₁ * b₃ := mul_nonneg hb1_0 hb3_0
    have h1 : b₁ ^ 2 * b₂ - b₁ * b₃ - b₂ ^ 2 + b₄ ≤
        (1 + (lam + b₂) / 2) ^ 2 * b₂ - b₂ ^ 2 + (lam - b₂) / 3 := by
      linarith only [hsq, hb4_le, hb13_nn]
    have hdiff : (lam + lam ^ 2 + lam ^ 3) -
        ((1 + (lam + b₂) / 2) ^ 2 * b₂ - b₂ ^ 2 + (lam - b₂) / 3) =
        (lam - b₂) * (2 / 3 + lam + 3 / 4 * lam ^ 2 + 5 / 4 * lam * b₂ + (lam - b₂) ^ 2 / 4) := by
      ring
    have hdiff_nn : 0 ≤ (lam - b₂) *
        (2 / 3 + lam + 3 / 4 * lam ^ 2 + 5 / 4 * lam * b₂ + (lam - b₂) ^ 2 / 4) := by
      have hlb : 0 ≤ lam - b₂ := by linarith only [hb2_le]
      positivity
    linarith only [h1, hdiff, hdiff_nn]
  exact ⟨abs_le.mpr ⟨hlower, hupper⟩, hlower, hupper, rfl⟩

/-- **Sharpness of Theorem 5** (`main.tex:650, 660`): for `0 < lam ≤ 1`,
`extremalFun lam` attains both the lower bound `-(1 + lam) * lam` in part (i) and the upper
bound `lam + lam ^ 2 + lam ^ 3` in part (ii), while `z ↦ z / (1 + (lam / 2) * z ^ 3)` belongs to
`IsClassUPlus lam` and attains the upper bound `lam / 2` in part (i). -/
theorem theorem_five_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let g : ℂ → ℂ := fun z ↦ z / (1 + ((lam / 2 : ℝ) : ℂ) * z ^ 3)
    IsClassUPlus lam (extremalFun lam) ∧
      (taylorCoeffZero (extremalFun lam) 2 * taylorCoeffZero (extremalFun lam) 3 -
          taylorCoeffZero (extremalFun lam) 4).re = -(1 + lam) * lam ∧
      ‖taylorCoeffZero (extremalFun lam) 2 * taylorCoeffZero (extremalFun lam) 4 -
          taylorCoeffZero (extremalFun lam) 5‖ = lam + lam ^ 2 + lam ^ 3 ∧
      (taylorCoeffZero (extremalFun lam) 2 * taylorCoeffZero (extremalFun lam) 4 -
          taylorCoeffZero (extremalFun lam) 5).re = lam + lam ^ 2 + lam ^ 3 ∧
      IsClassUPlus lam g ∧
      (taylorCoeffZero g 2 * taylorCoeffZero g 3 - taylorCoeffZero g 4).re = lam / 2 := by
  dsimp only
  have hf_ext := isClassUPlus_extremalFun hlam0 hlam1
  obtain ⟨hb1, hb2, hb3, hb4⟩ := invQuotCoeff_extremalFun hlam0 hlam1
  have hne_g : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + ((0 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ) * z ^ 2 + ((lam / 2 : ℝ) : ℂ) * z ^ 3 +
        ((0 : ℝ) : ℂ) * z ^ 4 ≠ 0 := by
    intro z hz hzero
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have heq : ((lam / 2 : ℝ) : ℂ) * z ^ 3 = -1 := by
      have hsim : 1 + ((lam / 2 : ℝ) : ℂ) * z ^ 3 = 0 := by simpa using hzero
      exact eq_neg_of_add_eq_zero_right hsim
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow,
      norm_neg, norm_one] at hnorm
    have hpow : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
    have hlt : lam / 2 * ‖z‖ ^ 3 < 1 :=
      (mul_le_of_le_one_right (by positivity) hpow).trans_lt (by linarith only [hlam1])
    linarith only [hnorm, hlt]
  have hg_eq : (fun z : ℂ ↦ z / (1 + ((lam / 2 : ℝ) : ℂ) * z ^ 3)) =
      invQuotPoly4 0 0 (lam / 2) 0 := by
    ext z; rw [invQuotPoly4_apply]; push_cast; ring
  have hg_mem : IsClassUPlus lam (fun z : ℂ ↦ z / (1 + ((lam / 2 : ℝ) : ℂ) * z ^ 3)) := by
    rw [hg_eq]
    exact isClassUPlus_invQuotPoly4 hlam0 le_rfl le_rfl (by positivity) le_rfl (by linarith) hne_g
  obtain ⟨hg1, hg2, hg3, _, _⟩ := invQuotCoeff_invQuotPoly4 hne_g
  refine ⟨hf_ext, ?_, ?_, ?_, hg_mem, ?_⟩
  · rw [zalcman_two_eq hf_ext.hasNonnegInvQuotCoeffs, ofReal_re, hb1, hb2, hb3]
    ring
  · rw [zalcman_three_eq hf_ext.hasNonnegInvQuotCoeffs, Complex.norm_real, Real.norm_eq_abs,
      hb1, hb2, hb3, hb4]
    have halg : (1 + lam) ^ 2 * lam - (1 + lam) * 0 - lam ^ 2 + 0 = lam + lam ^ 2 + lam ^ 3 := by
      ring
    rw [halg, abs_of_nonneg (by positivity)]
  · rw [zalcman_three_eq hf_ext.hasNonnegInvQuotCoeffs, ofReal_re, hb1, hb2, hb3, hb4]
    ring
  · rw [zalcman_two_eq hg_mem.hasNonnegInvQuotCoeffs, ofReal_re, hg_eq, hg1, hg2, hg3]
    ring

end TheoremFive

end Papers.arxiv_2112_15449
