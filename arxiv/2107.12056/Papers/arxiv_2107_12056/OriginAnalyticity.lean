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

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2107_12056.BootstrapBounds
public import Papers.arxiv_2107_12056.CombinatorialLemmas
public import Papers.arxiv_2107_12056.Defs
public import Papers.arxiv_2107_12056.NonSonicODE

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Uniqueness and Real-Analyticity at the Scaling Origin $y = 0$

Establishes uniqueness and real-analyticity at $y = 0$ for any $C^1$ self-similar Euler-Poisson
solution $(\rho, \omega)$ on $(0, b)$ ($b > 0$, $\gamma \in (1, 4/3)$) with
$\lim_{y \to 0^+} \rho(y) = \rho_0 > 0$ and $\lim_{y \to 0^+} \omega(y) = (4 - 3\gamma)/3$.

Corresponds to `Arxiv_v1.tex`, Sections 1, 4.4, and 5.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology
open scoped NNReal

namespace Papers.arxiv_2107_12056

/-! ### 1. Uniqueness from the Scaling Origin -/

section OriginUniqueness

private lemma exists_origin_uniform_lipschitz {γ ρ₀ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hρ₀ : 0 < ρ₀) :
    ∃ L > 0, ∀ t r₁ w₁ r₂ w₂ : ℝ, |t| ≤ 1 →
      r₁ ∈ Set.Icc (ρ₀ / 2) (2 * ρ₀) → r₂ ∈ Set.Icc (ρ₀ / 2) (2 * ρ₀) →
      |w₁| ≤ 2 → |w₂| ≤ 2 →
      (γ / 2) * (ρ₀ / 2) ^ (γ - 1) ≤ epG γ t r₁ w₁ →
      (γ / 2) * (ρ₀ / 2) ^ (γ - 1) ≤ epG γ t r₂ w₂ →
      |r₁ * epH γ r₁ w₁ / epG γ t r₁ w₁ - r₂ * epH γ r₂ w₂ / epG γ t r₂ w₂| ≤
        L * (|r₁ - r₂| + |w₁ - w₂|) ∧
      |w₁ * epH γ r₁ w₁ / epG γ t r₁ w₁ - w₂ * epH γ r₂ w₂ / epG γ t r₂ w₂| ≤
        L * (|r₁ - r₂| + |w₁ - w₂|) := by
  let M : ℝ := max (2 * ρ₀) 2; let p : ℝ := 4 * π / (4 - 3 * γ)
  let g₀ : ℝ := (γ / 2) * (ρ₀ / 2) ^ (γ - 1)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hp : 0 < p := div_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)
  have hg₀ : 0 < g₀ := mul_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _)
  let KH : ℝ := 4 * M + (γ - 1) + p * M
  let MH : ℝ := 2 * M ^ 2 + (γ - 1) * M + (γ - 1) * (2 - γ) + p * M ^ 2
  let KG : ℝ := γ * ((γ - 1) * (ρ₀ / 2) ^ (γ - 2)) + 2 * M
  have hMH : 0 < MH := by
    nlinarith [sq_nonneg M, mul_pos (by linarith : 0 < γ - 1) (by linarith : 0 < 2 - γ)]
  let L : ℝ := (MH + M * KH) / g₀ + M * MH * KG / g₀ ^ 2
  refine ⟨L, by positivity, fun t r₁ w₁ r₂ w₂ ht hr₁ hr₂ hw₁ hw₂ hG₁ hG₂ ↦ ?_⟩
  have hr_abs : ∀ r ∈ Set.Icc (ρ₀ / 2) (2 * ρ₀), |r| ≤ M := fun r hr ↦
    (abs_of_pos (lt_of_lt_of_le (by positivity) hr.1)).symm ▸ hr.2.trans (le_max_left _ _)
  have hr₁_abs := hr_abs r₁ hr₁; have hr₂_abs := hr_abs r₂ hr₂
  have hw₁_abs : |w₁| ≤ M := hw₁.trans (le_max_right _ _)
  have hw₂_abs : |w₂| ≤ M := hw₂.trans (le_max_right _ _)
  have hH_lip : |epH γ r₁ w₁ - epH γ r₂ w₂| ≤ KH * (|r₁ - r₂| + |w₁ - w₂|) := by
    rw [show epH γ r₁ w₁ - epH γ r₂ w₂ =
      (2 * (w₁ + w₂) + (γ - 1) - p * r₂) * (w₁ - w₂) - (p * w₁) * (r₁ - r₂) by
        rw [epH_def, epH_def]; dsimp [p]; ring]
    have hwc : |2 * (w₁ + w₂) + (γ - 1) - p * r₂| ≤ KH := abs_le.mpr
      ⟨by nlinarith [abs_le.mp hr₂_abs, abs_le.mp hw₁_abs, abs_le.mp hw₂_abs],
       by nlinarith [abs_le.mp hr₂_abs, abs_le.mp hw₁_abs, abs_le.mp hw₂_abs]⟩
    have hrc : |p * w₁| ≤ KH :=
      abs_le.mpr ⟨by nlinarith [abs_le.mp hw₁_abs], by nlinarith [abs_le.mp hw₁_abs]⟩
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hwc (abs_nonneg (w₁ - w₂)),
      mul_le_mul_of_nonneg_right hrc (abs_nonneg (r₁ - r₂))]
  have hH_bnd : ∀ r w : ℝ, |r| ≤ M → |w| ≤ M → |epH γ r w| ≤ MH := fun r w hr hw ↦ by
    rw [epH_def, show 4 * π / (4 - 3 * γ) * r * w = p * (r * w) by dsimp [p]; ring]
    have h1 : w ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hw]
    have h2 : |r * w| ≤ M ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hr hw (abs_nonneg _) hM.le
    dsimp [MH]
    exact abs_le.mpr ⟨by nlinarith [abs_le.mp hw, abs_le.mp h2, hp.le],
      by nlinarith [abs_le.mp hw, abs_le.mp h2, hp.le]⟩
  have hG_lip : |epG γ t r₁ w₁ - epG γ t r₂ w₂| ≤ KG * (|r₁ - r₂| + |w₁ - w₂|) := by
    have hrpow : |r₁ ^ (γ - 1) - r₂ ^ (γ - 1)| ≤ ((γ - 1) * (ρ₀ / 2) ^ (γ - 2)) * |r₁ - r₂| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Icc (ρ₀ / 2) (2 * ρ₀)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun x : ℝ ↦ x ^ (γ - 1)) (f' := fun x : ℝ ↦ (γ - 1) * x ^ (γ - 2))
          (fun x (hx : x ∈ Set.Icc (ρ₀ / 2) (2 * ρ₀)) ↦
            ((Real.hasDerivAt_rpow_const (p := γ - 1)
              (Or.inl (lt_of_lt_of_le (by positivity) hx.1).ne')).congr_deriv
              (by rw [show γ - 1 - 1 = γ - 2 by ring])).hasDerivWithinAt)
          (fun x (hx : x ∈ Set.Icc (ρ₀ / 2) (2 * ρ₀)) ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith)
              (Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) hx.1) _))]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith)) (by linarith))
          hr₂ hr₁
    rw [show epG γ t r₁ w₁ - epG γ t r₂ w₂ =
      γ * (r₁ ^ (γ - 1) - r₂ ^ (γ - 1)) - t ^ 2 * (w₁ + w₂) * (w₁ - w₂) by
        rw [epG_def, epG_def]; ring]
    have htw : t ^ 2 * |w₁ + w₂| ≤ 2 * M := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
      have := (abs_add_le w₁ w₂).trans (by linarith : |w₁| + |w₂| ≤ 2 * M)
      nlinarith [sq_nonneg t, abs_nonneg (w₁ + w₂)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by linarith : 0 < γ), abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
    have : 0 ≤ γ * ((γ - 1) * (ρ₀ / 2) ^ (γ - 2)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right htw (abs_nonneg (w₁ - w₂)),
      abs_nonneg (w₁ - w₂), abs_nonneg (r₁ - r₂)]
  have hquot : ∀ u₁ u₂ : ℝ, |u₁| ≤ M → |u₂| ≤ M → |u₁ - u₂| ≤ |r₁ - r₂| + |w₁ - w₂| →
      |u₁ * epH γ r₁ w₁ / epG γ t r₁ w₁ - u₂ * epH γ r₂ w₂ / epG γ t r₂ w₂| ≤
        L * (|r₁ - r₂| + |w₁ - w₂|) := fun u₁ u₂ hu₁ hu₂ hu_diff ↦ by
    have hG₁_pos := lt_of_lt_of_le hg₀ hG₁; have hG₂_pos := lt_of_lt_of_le hg₀ hG₂
    rw [show u₁ * epH γ r₁ w₁ / epG γ t r₁ w₁ - u₂ * epH γ r₂ w₂ / epG γ t r₂ w₂ =
      ((u₁ - u₂) * epH γ r₁ w₁ + u₂ * (epH γ r₁ w₁ - epH γ r₂ w₂)) / epG γ t r₁ w₁ +
      u₂ * epH γ r₂ w₂ * (epG γ t r₂ w₂ - epG γ t r₁ w₁) /
        (epG γ t r₁ w₁ * epG γ t r₂ w₂) by field_simp [hG₁_pos.ne', hG₂_pos.ne']; ring,
      show L * (|r₁ - r₂| + |w₁ - w₂|) = (MH + M * KH) * (|r₁ - r₂| + |w₁ - w₂|) / g₀ +
        M * MH * (KG * (|r₁ - r₂| + |w₁ - w₂|)) / g₀ ^ 2 by dsimp [L]; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hG₁_pos]
      refine div_le_div₀ (by positivity) ((abs_add_le _ _).trans ?_) hg₀ hG₁
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul hu_diff (hH_bnd r₁ w₁ hr₁_abs hw₁_abs) (abs_nonneg _) (by positivity),
        mul_le_mul hu₂ hH_lip (abs_nonneg _) hM.le]
    · rw [abs_div, abs_of_pos (mul_pos hG₁_pos hG₂_pos), abs_mul, abs_mul, abs_sub_comm]
      have hnum : |u₂| * |epH γ r₂ w₂| * |epG γ t r₁ w₁ - epG γ t r₂ w₂| ≤
          M * MH * (KG * (|r₁ - r₂| + |w₁ - w₂|)) :=
        mul_le_mul (mul_le_mul hu₂ (hH_bnd r₂ w₂ hr₂_abs hw₂_abs) (abs_nonneg _) hM.le)
          hG_lip (abs_nonneg _) (mul_nonneg hM.le hMH.le)
      exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hg₀)
        (by rw [sq]; exact mul_le_mul hG₁ hG₂ hg₀.le hG₁_pos.le)
  exact ⟨hquot r₁ r₂ hr₁_abs hr₂_abs (le_add_of_nonneg_right (abs_nonneg _)),
    hquot w₁ w₂ hw₁_abs hw₂_abs (le_add_of_nonneg_left (abs_nonneg _))⟩

private lemma abs_le_mul_of_hasDerivAt_Ioo_tendsto_zero {f f' : ℝ → ℝ} {y K : ℝ}
    (hy : 0 < y) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hfc : ContinuousOn f (Set.Ioc 0 y)) (hfd : ∀ t ∈ Set.Ioo 0 y, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Set.Ioo 0 y, |f' t| ≤ K) : |f y| ≤ K * y := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then 0 else f t
  have hgc : ContinuousOn g (Set.Icc 0 y) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [ContinuousWithinAt, show g 0 = 0 by simp [g], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf0 ε hε
      refine ⟨r, hr_pos, fun x hx hxr ↦ ?_⟩
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simpa [g] using hε
      · simpa [g, hx_pos.ne'] using hr hx_pos hxr
    · have hmem : Set.Ioc 0 y ∈ 𝓝[Set.Icc 0 y] t :=
        mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, ht_pos, fun x hx ↦ ⟨hx.1, hx.2.2⟩⟩
      exact ((hfc t ⟨ht_pos, ht.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun x hx ↦ by simp [g, ne_of_gt hx.1])
        (by simp [g, ht_pos.ne'])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g f' hy hgc fun t ht ↦
    (hfd t ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun x hx ↦ by simp [g, ne_of_gt hx])
  rw [show g y = f y by simp [g, hy.ne'], show g 0 = 0 by simp [g], sub_zero, sub_zero] at hslope
  rw [show f y = f' c * y by rw [hslope, div_mul_cancel₀ _ hy.ne'], abs_mul, abs_of_pos hy]
  exact mul_le_mul_of_nonneg_right (hb c hc) hy.le

/-- **Uniqueness from the scaling origin**: any two $C^1$ non-sonic self-similar Euler-Poisson
solutions on $(0, b)$ ($b > 0$, $\gamma \in (1, 4/3)$) sharing the same positive origin
density limit $\rho_0 > 0$ and origin velocity limit $(4 - 3\gamma)/3$ coincide on $(0, b)$. -/
theorem eqOn_of_isEulerPoissonSolOn_tendsto_zero {γ b ρ₀ : ℝ} {ρ₁ ω₁ ρ₂ ω₂ : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hb : 0 < b) (hρ₀ : 0 < ρ₀)
    (hsol₁ : IsEulerPoissonSolOn γ (Set.Ioo 0 b) ρ₁ ω₁)
    (hsol₂ : IsEulerPoissonSolOn γ (Set.Ioo 0 b) ρ₂ ω₂)
    (hρ₁0 : Tendsto ρ₁ (𝓝[>] 0) (𝓝 ρ₀)) (hω₁0 : Tendsto ω₁ (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3)))
    (hρ₂0 : Tendsto ρ₂ (𝓝[>] 0) (𝓝 ρ₀)) (hω₂0 : Tendsto ω₂ (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3))) :
    Set.EqOn ρ₁ ρ₂ (Set.Ioo 0 b) ∧ Set.EqOn ω₁ ω₂ (Set.Ioo 0 b) := by
  obtain ⟨L, hL, hLip⟩ := exists_origin_uniform_lipschitz hγ1 hγ2 hρ₀
  have hG0_lt : (γ / 2) * (ρ₀ / 2) ^ (γ - 1) < γ * ρ₀ ^ (γ - 1) := by
    have := Real.rpow_le_rpow (z := γ - 1) (by positivity)
      (show ρ₀ / 2 ≤ ρ₀ by linarith) (by linarith)
    nlinarith [Real.rpow_pos_of_pos (show 0 < ρ₀ / 2 by positivity) (γ - 1)]
  have hG_tend : ∀ {ρ ω : ℝ → ℝ}, Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀) →
      Tendsto ω (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3)) →
      Tendsto (fun t ↦ epG γ t (ρ t) (ω t)) (𝓝[>] 0) (𝓝 (γ * ρ₀ ^ (γ - 1))) := fun hρ hω ↦ by
    simpa [epG_def] using (tendsto_const_nhds (x := γ).mul
      ((Real.continuousAt_rpow_const ρ₀ (γ - 1) (Or.inl hρ₀.ne')).tendsto.comp hρ)).sub
      (((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        ((continuous_pow 2).continuousAt.tendsto.comp hω))
  have hev_box : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ρ₁ t ∈ Set.Icc (ρ₀ / 2) (2 * ρ₀) ∧ ρ₂ t ∈ Set.Icc (ρ₀ / 2) (2 * ρ₀) ∧
      |ω₁ t| ≤ 2 ∧ |ω₂ t| ≤ 2 ∧ (γ / 2) * (ρ₀ / 2) ^ (γ - 1) ≤ epG γ t (ρ₁ t) (ω₁ t) ∧
      (γ / 2) * (ρ₀ / 2) ^ (γ - 1) ≤ epG γ t (ρ₂ t) (ω₂ t) := by
    have hω_lt : |(4 - 3 * γ) / 3| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hρ_mem : Set.Icc (ρ₀ / 2) (2 * ρ₀) ∈ 𝓝 ρ₀ := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hρ₁0.eventually hρ_mem, hρ₂0.eventually hρ_mem,
      (continuous_abs.continuousAt.tendsto.comp hω₁0).eventually (Iic_mem_nhds hω_lt),
      (continuous_abs.continuousAt.tendsto.comp hω₂0).eventually (Iic_mem_nhds hω_lt),
      (hG_tend hρ₁0 hω₁0).eventually (Ici_mem_nhds hG0_lt),
      (hG_tend hρ₂0 hω₂0).eventually (Ici_mem_nhds hG0_lt)] with t h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_box)
  let δ : ℝ := min (min (b / 2) (r / 2)) (min 1 (1 / Real.sqrt (4 * L)))
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith))
    (lt_min one_pos (div_pos one_pos (Real.sqrt_pos.mpr (by linarith))))
  have hδ_lt_b : δ < b := by
    linarith [min_le_left (b / 2) (r / 2),
      min_le_left (min (b / 2) (r / 2)) (min 1 (1 / Real.sqrt (4 * L)))]
  have hδ_lt_r : δ < r := by
    linarith [min_le_right (b / 2) (r / 2),
      min_le_left (min (b / 2) (r / 2)) (min 1 (1 / Real.sqrt (4 * L)))]
  have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_sq_L : 2 * δ ^ 2 * L ≤ 1 / 2 := by
    have hsq := pow_le_pow_left₀ hδ_pos.le ((min_le_right _ _).trans (min_le_right _ _)) 2
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 4 * L)] at hsq
    linarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ 2 * L by linarith),
      show 1 / (4 * L) * (2 * L) = 1 / 2 by field_simp [hL.ne']; ring]
  have hbox := fun t (ht : t ∈ Set.Ioc 0 δ) ↦
    hr (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_lt hδ_lt_r) ht.1
  let S : Set ℝ := (fun t ↦ |ρ₁ t - ρ₂ t| + |ω₁ t - ω₂ t|) '' Set.Ioc 0 δ
  have hS_bdd : BddAbove S := ⟨4 * ρ₀ + 4, by
    rintro _ ⟨t, ht, rfl⟩; rcases hbox t ht with ⟨hr₁, hr₂, hw₁, hw₂, _, _⟩
    have := abs_sub (ρ₁ t) (ρ₂ t)
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) hr₁.1),
      abs_of_pos (lt_of_lt_of_le (by positivity) hr₂.1)] at this
    linarith [hr₁.2, hr₂.2, abs_sub (ω₁ t) (ω₂ t)]⟩
  let D : ℝ := sSup S
  have hD_ge : ∀ t ∈ Set.Ioc 0 δ, |ρ₁ t - ρ₂ t| + |ω₁ t - ω₂ t| ≤ D :=
    fun t ht ↦ le_csSup hS_bdd ⟨t, ht, rfl⟩
  have hD_nonneg : 0 ≤ D :=
    (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hD_ge δ ⟨hδ_pos, le_rfl⟩)
  have hD_le : D ≤ (1 / 2) * D := by
    refine csSup_le ⟨_, δ, ⟨hδ_pos, le_rfl⟩, rfl⟩ ?_; rintro _ ⟨y, hy, rfl⟩
    have hIoc_sub : Set.Ioc 0 y ⊆ Set.Ioo 0 b :=
      fun t ht ↦ ⟨ht.1, (ht.2.trans hy.2).trans_lt hδ_lt_b⟩
    have hmem : ∀ t ∈ Set.Ioo 0 y, Set.Ioo 0 b ∈ 𝓝 t :=
      fun t ht ↦ isOpen_Ioo.mem_nhds (hIoc_sub ⟨ht.1, ht.2.le⟩)
    have hLip_t : ∀ t ∈ Set.Ioo 0 y,
        |ρ₁ t * epH γ (ρ₁ t) (ω₁ t) / epG γ t (ρ₁ t) (ω₁ t) -
          ρ₂ t * epH γ (ρ₂ t) (ω₂ t) / epG γ t (ρ₂ t) (ω₂ t)| ≤ L * D ∧
        |ω₁ t * epH γ (ρ₁ t) (ω₁ t) / epG γ t (ρ₁ t) (ω₁ t) -
          ω₂ t * epH γ (ρ₂ t) (ω₂ t) / epG γ t (ρ₂ t) (ω₂ t)| ≤ L * D := fun t ht ↦ by
      have ht_Ioc : t ∈ Set.Ioc 0 δ := ⟨ht.1, ht.2.le.trans hy.2⟩
      rcases hbox t ht_Ioc with ⟨hr₁, hr₂, hw₁, hw₂, hG₁, hG₂⟩
      have h := hLip t (ρ₁ t) (ω₁ t) (ρ₂ t) (ω₂ t)
        (by rw [abs_of_pos ht.1]; exact ht_Ioc.2.trans hδ_le_one) hr₁ hr₂ hw₁ hw₂ hG₁ hG₂
      have hLD := mul_le_mul_of_nonneg_left (hD_ge t ht_Ioc) hL.le
      exact ⟨h.1.trans hLD, h.2.trans hLD⟩
    have hρ_y : |ρ₁ y - ρ₂ y| ≤ δ ^ 2 * L * D := by
      have hbnd := abs_le_mul_of_hasDerivAt_Ioo_tendsto_zero (f := fun t ↦ ρ₁ t - ρ₂ t)
        (K := δ * L * D) hy.1 (by simpa using hρ₁0.sub hρ₂0)
        ((hsol₁.1.continuousOn.sub hsol₂.1.continuousOn).mono hIoc_sub)
        (fun t ht ↦ (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol₁ (hmem t ht)).1.sub
          (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol₂ (hmem t ht)).1)
        (fun t ht ↦ by
          rw [show epRhoRHS γ t (ρ₁ t) (ω₁ t) - epRhoRHS γ t (ρ₂ t) (ω₂ t) =
            t * (ρ₁ t * epH γ (ρ₁ t) (ω₁ t) / epG γ t (ρ₁ t) (ω₁ t) -
              ρ₂ t * epH γ (ρ₂ t) (ω₂ t) / epG γ t (ρ₂ t) (ω₂ t)) by
                rw [epRhoRHS_def, epRhoRHS_def]; ring, abs_mul, abs_of_pos ht.1]
          linarith [mul_le_mul (ht.2.le.trans hy.2) (hLip_t t ht).1 (abs_nonneg _) hδ_pos.le])
      linarith [mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ δ * L * D by positivity),
        show δ * L * D * δ = δ ^ 2 * L * D by ring]
    have hω_y : |ω₁ y - ω₂ y| ≤ δ ^ 2 * L * D := by
      have hbnd := abs_le_mul_of_hasDerivAt_Ioo_tendsto_zero (f := fun t ↦ t ^ 3 * (ω₁ t - ω₂ t))
        (f' := fun t ↦ -(t ^ 4 * (ω₁ t * epH γ (ρ₁ t) (ω₁ t) / epG γ t (ρ₁ t) (ω₁ t) -
          ω₂ t * epH γ (ρ₂ t) (ω₂ t) / epG γ t (ρ₂ t) (ω₂ t)))) (K := y ^ 4 * L * D) hy.1
        (by simpa using (((continuous_pow 3).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).mul (hω₁0.sub hω₂0))
        (((continuous_pow 3).continuousOn.mul
          (hsol₁.2.1.continuousOn.sub hsol₂.2.1.continuousOn)).mono hIoc_sub)
        (fun t ht ↦ ((hasDerivAt_pow 3 t).mul
          ((hasDerivAt_of_isEulerPoissonSolOn_nhds hsol₁ (hmem t ht)).2.sub
            (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol₂ (hmem t ht)).2)).congr_deriv (by
          simp only [Pi.sub_apply]; rw [epOmegaRHS_def, epOmegaRHS_def]
          field_simp [ht.1.ne']; ring))
        (fun t ht ↦ by
          rw [abs_neg, abs_mul, abs_of_pos (pow_pos ht.1 4)]
          linarith [mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2.le 4) (hLip_t t ht).2
            (abs_nonneg _) (pow_nonneg hy.1.le 4)])
      rw [abs_mul, abs_of_pos (pow_pos hy.1 3)] at hbnd
      have := le_of_mul_le_mul_left
        (show y ^ 3 * |ω₁ y - ω₂ y| ≤ y ^ 3 * (y ^ 2 * L * D) by linarith) (pow_pos hy.1 3)
      linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.1.le hy.2 2)
        (show 0 ≤ L * D by positivity)]
    exact (by linarith : |ρ₁ y - ρ₂ y| + |ω₁ y - ω₂ y| ≤ (2 * δ ^ 2 * L) * D).trans
      (mul_le_mul_of_nonneg_right hδ_sq_L hD_nonneg)
  have hδ_eq : |ρ₁ δ - ρ₂ δ| + |ω₁ δ - ω₂ δ| ≤ 0 :=
    (show D = 0 by linarith) ▸ hD_ge δ ⟨hδ_pos, le_rfl⟩
  exact eqOn_of_isEulerPoissonSolOn_isPreconnected isPreconnected_Ioo ⟨hδ_pos, hδ_lt_b⟩
    hsol₁ hsol₂
    (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (ω₁ δ - ω₂ δ)])))
    (sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (ρ₁ δ - ρ₂ δ)])))

end OriginUniqueness

/-! ### 2. Formal Even Power Series at the Scaling Origin -/

section OriginSeries

/-- Auxiliary quadratic coupling coefficient $[h(R, W)]_m$ of a formal power series pair
$(r, w)$ in $x = y^2$. -/
def originEpHCoeff (γ : ℝ) (r w : ℕ → ℝ) (m : ℕ) : ℝ :=
  2 * cauchyProd2 w w m + (γ - 1) * w m +
    (if m = 0 then (γ - 1) * (2 - γ) else 0) - 4 * π / (4 - 3 * γ) * cauchyProd2 r w m

theorem originEpHCoeff_def (γ : ℝ) (r w : ℕ → ℝ) (m : ℕ) :
    originEpHCoeff γ r w m = 2 * cauchyProd2 w w m + (γ - 1) * w m +
      (if m = 0 then (γ - 1) * (2 - γ) else 0) - 4 * π / (4 - 3 * γ) * cauchyProd2 r w m := rfl

/-- Auxiliary sonic-denominator coefficient $[G(x, R(x), W(x))]_j$ where
$G = \gamma R^{\gamma - 1} - x W^2$. -/
def originEpGCoeff (γ : ℝ) (r w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then γ * (r 0) ^ (γ - 1) else γ * faaDiBrunoP γ r j - cauchyProd2 w w (j - 1)

theorem originEpGCoeff_def (γ : ℝ) (r w : ℕ → ℝ) (j : ℕ) :
    originEpGCoeff γ r w j =
      if j = 0 then γ * (r 0) ^ (γ - 1) else γ * faaDiBrunoP γ r j - cauchyProd2 w w (j - 1) :=
  rfl

@[simp, grind =]
theorem originEpGCoeff_zero (γ : ℝ) (r w : ℕ → ℝ) :
    originEpGCoeff γ r w 0 = γ * (r 0) ^ (γ - 1) := by simp [originEpGCoeff_def]

/-- Congruence of `originEpHCoeff` under agreement up to index `m`. -/
theorem originEpHCoeff_congr (γ : ℝ) {r₁ r₂ w₁ w₂ : ℕ → ℝ} {m : ℕ}
    (hr : ∀ k ≤ m, r₁ k = r₂ k) (hw : ∀ k ≤ m, w₁ k = w₂ k) :
    originEpHCoeff γ r₁ w₁ m = originEpHCoeff γ r₂ w₂ m := by
  rw [originEpHCoeff_def, originEpHCoeff_def, hw m le_rfl,
    cauchyProd2_congr hw hw, cauchyProd2_congr hr hw]

/-- Congruence of `originEpGCoeff` under agreement up to index `j`. -/
theorem originEpGCoeff_congr (γ : ℝ) {r₁ r₂ w₁ w₂ : ℕ → ℝ} {j : ℕ}
    (hr : ∀ k ≤ j, r₁ k = r₂ k) (hw : ∀ k ≤ j, w₁ k = w₂ k) :
    originEpGCoeff γ r₁ w₁ j = originEpGCoeff γ r₂ w₂ j := by
  rw [originEpGCoeff_def, originEpGCoeff_def, hr 0 (Nat.zero_le j)]
  split_ifs with hj
  · rfl
  · have hP : faaDiBrunoP γ r₁ j = faaDiBrunoP γ r₂ j := by
      rw [faaDiBrunoP_def, faaDiBrunoP_def, hr 0 (Nat.zero_le j)]; simp only [hj, ↓reduceIte]
      refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ congrArg _ (Finset.sum_congr rfl ?_))
      exact fun _ _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
        rw [hr (i.1 + 1) (by omega)])
    rw [hP, cauchyProd2_congr (fun k _ ↦ hw k (by omega)) (fun k _ ↦ hw k (by omega))]

/-- Recursive pair $(r_n, w_n)$ of formal even power-series coefficients in $x = y^2$ around the
scaling origin $y = 0$, with initial values $r_0 = \rho_0$ and $w_0 = (4 - 3\gamma)/3$. -/
def originEvenCoeffPair (γ ρ₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (ρ₀, (4 - 3 * γ) / 3)
  | N + 1 =>
    let rP : ℕ → ℝ := fun k ↦ if k < N + 1 then (originEvenCoeffPair γ ρ₀ k).1 else 0
    let wP : ℕ → ℝ := fun k ↦ if k < N + 1 then (originEvenCoeffPair γ ρ₀ k).2 else 0
    let G₀ : ℝ := γ * ρ₀ ^ (γ - 1)
    ((1 / (2 * ((N + 1 : ℕ) : ℝ) * G₀)) *
        ((∑ j ∈ Finset.range (N + 1), rP j * originEpHCoeff γ rP wP (N - j)) -
          2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * rP k * originEpGCoeff γ rP wP (N + 1 - k)),
      (1 / ((2 * ((N + 1 : ℕ) : ℝ) + 3) * G₀)) *
        (-(∑ j ∈ Finset.range (N + 1), wP j * originEpHCoeff γ rP wP (N - j)) -
          ∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ) + 3) * wP k * originEpGCoeff γ rP wP (N + 1 - k)))

/-- Formal even power-series density coefficient $r_n$ in $x = y^2$ at the scaling origin. -/
def originRhoEvenCoeff (γ ρ₀ : ℝ) (n : ℕ) : ℝ := (originEvenCoeffPair γ ρ₀ n).1

/-- Formal even power-series relative-velocity coefficient $w_n$ in $x = y^2$ at the scaling
origin. -/
def originOmegaEvenCoeff (γ ρ₀ : ℝ) (n : ℕ) : ℝ := (originEvenCoeffPair γ ρ₀ n).2

theorem originRhoEvenCoeff_def (γ ρ₀ : ℝ) (n : ℕ) :
    originRhoEvenCoeff γ ρ₀ n = (originEvenCoeffPair γ ρ₀ n).1 := rfl

theorem originOmegaEvenCoeff_def (γ ρ₀ : ℝ) (n : ℕ) :
    originOmegaEvenCoeff γ ρ₀ n = (originEvenCoeffPair γ ρ₀ n).2 := rfl

@[simp, grind =]
theorem originRhoEvenCoeff_zero (γ ρ₀ : ℝ) : originRhoEvenCoeff γ ρ₀ 0 = ρ₀ := by
  simp [originRhoEvenCoeff, originEvenCoeffPair]

@[simp, grind =]
theorem originOmegaEvenCoeff_zero (γ ρ₀ : ℝ) :
    originOmegaEvenCoeff γ ρ₀ 0 = (4 - 3 * γ) / 3 := by
  simp [originOmegaEvenCoeff, originEvenCoeffPair]

private lemma originEvenCoeffPair_succ (γ ρ₀ : ℝ) (N : ℕ) :
    let r := originRhoEvenCoeff γ ρ₀; let w := originOmegaEvenCoeff γ ρ₀
    let G₀ : ℝ := γ * ρ₀ ^ (γ - 1)
    originEvenCoeffPair γ ρ₀ (N + 1) =
      ((1 / (2 * ((N + 1 : ℕ) : ℝ) * G₀)) *
          ((∑ j ∈ Finset.range (N + 1), r j * originEpHCoeff γ r w (N - j)) -
            2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * r k * originEpGCoeff γ r w (N + 1 - k)),
        (1 / ((2 * ((N + 1 : ℕ) : ℝ) + 3) * G₀)) *
          (-(∑ j ∈ Finset.range (N + 1), w j * originEpHCoeff γ r w (N - j)) -
            ∑ k ∈ Finset.Icc 1 N,
              (2 * (k : ℝ) + 3) * w k * originEpGCoeff γ r w (N + 1 - k))) := by
  intro r w G₀; rw [originEvenCoeffPair]; dsimp only
  let rP : ℕ → ℝ := fun k ↦ if k < N + 1 then (originEvenCoeffPair γ ρ₀ k).1 else 0
  let wP : ℕ → ℝ := fun k ↦ if k < N + 1 then (originEvenCoeffPair γ ρ₀ k).2 else 0
  have hr : ∀ k ≤ N, rP k = r k := fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hw : ∀ k ≤ N, wP k = w k := fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hH : ∀ m ≤ N, originEpHCoeff γ rP wP m = originEpHCoeff γ r w m := fun m _ ↦
    originEpHCoeff_congr γ (fun k _ ↦ hr k (by omega)) (fun k _ ↦ hw k (by omega))
  have hG : ∀ m ≤ N, originEpGCoeff γ rP wP m = originEpGCoeff γ r w m := fun m _ ↦
    originEpGCoeff_congr γ (fun k _ ↦ hr k (by omega)) (fun k _ ↦ hw k (by omega))
  refine Prod.ext ?_ ?_ <;> dsimp only [G₀] <;> congr 1 <;> congr 1
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj; change rP j * originEpHCoeff γ rP wP (N - j) = _
      rw [hr j (by omega), hH _ (by omega)]
  · exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; change (k : ℝ) * rP k * originEpGCoeff γ rP wP (N + 1 - k) = _
      rw [hr k (by omega), hG _ (by omega)])
  · exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj; change wP j * originEpHCoeff γ rP wP (N - j) = _
      rw [hw j (by omega), hH _ (by omega)])
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      change (2 * (k : ℝ) + 3) * wP k * originEpGCoeff γ rP wP (N + 1 - k) = _
      rw [hw k (by omega), hG _ (by omega)]

/-- Recurrence relation for `originRhoEvenCoeff γ ρ₀ (N + 1)`. -/
theorem originRhoEvenCoeff_succ (γ ρ₀ : ℝ) (N : ℕ) :
    let r := originRhoEvenCoeff γ ρ₀; let w := originOmegaEvenCoeff γ ρ₀
    r (N + 1) = (1 / (2 * ((N + 1 : ℕ) : ℝ) * (γ * ρ₀ ^ (γ - 1)))) *
      ((∑ j ∈ Finset.range (N + 1), r j * originEpHCoeff γ r w (N - j)) -
        2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * r k * originEpGCoeff γ r w (N + 1 - k)) :=
  congrArg Prod.fst (originEvenCoeffPair_succ γ ρ₀ N)

/-- Recurrence relation for `originOmegaEvenCoeff γ ρ₀ (N + 1)`. -/
theorem originOmegaEvenCoeff_succ (γ ρ₀ : ℝ) (N : ℕ) :
    let r := originRhoEvenCoeff γ ρ₀; let w := originOmegaEvenCoeff γ ρ₀
    w (N + 1) = (1 / ((2 * ((N + 1 : ℕ) : ℝ) + 3) * (γ * ρ₀ ^ (γ - 1)))) *
      (-(∑ j ∈ Finset.range (N + 1), w j * originEpHCoeff γ r w (N - j)) -
        ∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ) + 3) * w k * originEpGCoeff γ r w (N + 1 - k)) :=
  congrArg Prod.snd (originEvenCoeffPair_succ γ ρ₀ N)

private lemma sum_range_shift_eq_Icc (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, f (k + 1)) = ∑ k ∈ Finset.Icc 1 N, f k :=
  Finset.sum_nbij (· + 1)
    (fun _ hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
    (fun _ _ _ _ h ↦ by dsimp at h; omega)
    (fun m hm ↦ ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (by rw [Finset.mem_coe, Finset.mem_Icc] at hm; omega)),
      by dsimp; rw [Finset.mem_coe, Finset.mem_Icc] at hm; omega⟩)
    (fun _ _ ↦ rfl)

private lemma originEvenCoeff_identities {γ ρ₀ : ℝ} (hγ : 0 < γ) (hρ₀ : 0 < ρ₀) (N : ℕ) :
    let r := originRhoEvenCoeff γ ρ₀; let w := originOmegaEvenCoeff γ ρ₀
    cauchyProd2 (fun k ↦ 2 * ((k : ℝ) + 1) * r (k + 1)) (originEpGCoeff γ r w) N =
      cauchyProd2 r (originEpHCoeff γ r w) N ∧
    cauchyProd2 (fun k ↦ (2 * ((k : ℝ) + 1) + 3) * w (k + 1)) (originEpGCoeff γ r w) N =
      -cauchyProd2 w (originEpHCoeff γ r w) N := by
  intro r w
  have hrp : 0 < ρ₀ ^ (γ - 1) := Real.rpow_pos_of_pos hρ₀ _
  constructor
  · have hmul : 2 * ((N + 1 : ℕ) : ℝ) * (γ * ρ₀ ^ (γ - 1)) * r (N + 1) =
        (∑ j ∈ Finset.range (N + 1), r j * originEpHCoeff γ r w (N - j)) -
          2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * r k * originEpGCoeff γ r w (N + 1 - k) := by
      dsimp only [r, w]; rw [originRhoEvenCoeff_succ]; field_simp [hγ.ne', hrp.ne']
    rw [cauchyProd2_eq_sum_range, cauchyProd2_eq_sum_range, Finset.sum_range_succ,
      Nat.sub_self, originEpGCoeff_zero, show r 0 = ρ₀ from originRhoEvenCoeff_zero γ ρ₀,
      show (∑ k ∈ Finset.range N, 2 * ((k : ℝ) + 1) * r (k + 1) * originEpGCoeff γ r w (N - k)) =
        2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * r k * originEpGCoeff γ r w (N + 1 - k) by
        rw [← sum_range_shift_eq_Icc (fun k ↦ (k : ℝ) * r k * originEpGCoeff γ r w (N + 1 - k)),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show N + 1 - (k + 1) = N - k by omega]; push_cast; ring]
    push_cast at hmul ⊢; linarith
  · have hmul : (2 * ((N + 1 : ℕ) : ℝ) + 3) * (γ * ρ₀ ^ (γ - 1)) * w (N + 1) =
        -(∑ j ∈ Finset.range (N + 1), w j * originEpHCoeff γ r w (N - j)) -
          ∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ) + 3) * w k * originEpGCoeff γ r w (N + 1 - k) := by
      dsimp only [r, w]; rw [originOmegaEvenCoeff_succ]; field_simp [hγ.ne', hrp.ne']
    rw [cauchyProd2_eq_sum_range, cauchyProd2_eq_sum_range, Finset.sum_range_succ,
      Nat.sub_self, originEpGCoeff_zero, show r 0 = ρ₀ from originRhoEvenCoeff_zero γ ρ₀,
      show (∑ k ∈ Finset.range N,
          (2 * ((k : ℝ) + 1) + 3) * w (k + 1) * originEpGCoeff γ r w (N - k)) =
        ∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ) + 3) * w k * originEpGCoeff γ r w (N + 1 - k) by
        rw [← sum_range_shift_eq_Icc
          (fun k ↦ (2 * (k : ℝ) + 3) * w k * originEpGCoeff γ r w (N + 1 - k))]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show N + 1 - (k + 1) = N - k by omega]; push_cast; ring]
    push_cast at hmul ⊢; linarith

end OriginSeries

/-! ### 3. Bootstrap Convergence Estimate for Even Coefficients -/

section OriginConvergence

private lemma pred_bounds {C : ℝ} {N : ℕ} (hC : 1 < C) (hN : 3 ≤ N) :
    1 / ((N - 1 : ℕ) : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ 2 ∧
    1 / ((N - 1 : ℕ) : ℝ) ^ 3 ≤ 8 / (N : ℝ) ^ 2 ∧
    C ^ (((N - 1 : ℕ) : ℝ) - 3 / 2) ≤ C ^ ((N : ℝ) - 2) := by
  have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
  have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by linarith
  have hsq : 1 / ((N - 1 : ℕ) : ℝ) ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hN1_pos 2) (by positivity), hsub]; nlinarith
  exact ⟨hsq, (div_le_div_of_nonneg_left zero_le_one (pow_pos hN1_pos 2)
    (by nlinarith [sq_nonneg ((N - 1 : ℕ) : ℝ)])).trans
    (hsq.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))),
    Real.rpow_le_rpow_of_exponent_le hC.le (by linarith)⟩

private lemma abs_sum_k_mul_G_le {a G : ℕ → ℝ} {M D C : ℝ} {N : ℕ}
    (hM : 0 < M) (hD : 0 < D) (hC : 1 < C) (hN : 3 ≤ N) (ha1 : |a 1| ≤ M)
    (ha : ∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C ^ ((m : ℝ) - 3 / 2) / (m : ℝ) ^ 3)
    (hG1 : |G 1| ≤ D)
    (hG : ∀ l, 2 ≤ l → l ≤ N - 1 →
      |G l| ≤ D * (C ^ ((l : ℝ) - 3 / 2) / (l : ℝ) ^ 3 + C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2)) :
    |∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) * a k * G (N - k)| ≤
      (8 * M * D + 36 * D) * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hsq, _, hrp⟩ := pred_bounds hC hN
  have hGs : ∀ l, 2 ≤ l → l ≤ N - 1 →
      |G l| ≤ 2 * D * (C ^ ((l : ℝ) - 3 / 2) / (l : ℝ) ^ 2) := fun l hl2 hlN ↦ by
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ C ^ ((l : ℝ) - 3 / 2) by positivity)
      (pow_pos hl_pos 2) (by nlinarith [sq_nonneg (l : ℝ)] : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 3)
    have h2 := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hC.le (by linarith : (l : ℝ) - 2 ≤ (l : ℝ) - 3 / 2))
      (pow_nonneg hl_pos.le 2)
    linarith [hG l hl2 hlN, mul_le_mul_of_nonneg_left (add_le_add h1 h2) hD.le]
  have htri : |∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) * a k * G (N - k)| ≤
      |a 1| * |G (N - 1)| + ((N - 1 : ℕ) : ℝ) * |a (N - 1)| * |G 1| +
        ∑ k ∈ Finset.Icc 2 (N - 2), (k : ℝ) * |a k| * |G (N - k)| := by
    have hs : |∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) * a k * G (N - k)| ≤
        ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) * |a k| * |G (N - k)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)])
    have hsplit : Finset.Icc 1 (N - 1) = insert 1 (insert (N - 1) (Finset.Icc 2 (N - 2))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    refine hs.trans_eq ?_
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Nat.cast_one, one_mul, show N - (N - 1) = 1 by omega, add_assoc]
  have ht1 : |a 1| * |G (N - 1)| ≤ 8 * M * D * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by
    have hGN1 := (hGs (N - 1) (by omega) le_rfl).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hrp (by positivity)) (by positivity))
    refine (mul_le_mul ha1 hGN1 (abs_nonneg _) hM.le).trans ?_
    rw [show M * (2 * D * (C ^ ((N : ℝ) - 2) / ((N - 1 : ℕ) : ℝ) ^ 2)) =
      2 * M * D * C ^ ((N : ℝ) - 2) * (1 / ((N - 1 : ℕ) : ℝ) ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
  have ht2 : ((N - 1 : ℕ) : ℝ) * |a (N - 1)| * |G 1| ≤
      4 * D * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha (N - 1) (by omega) le_rfl) hN1_pos.le)
      hG1 (abs_nonneg _) (by positivity)).trans ?_
    rw [show ((N - 1 : ℕ) : ℝ) * (C ^ (((N - 1 : ℕ) : ℝ) - 3 / 2) / ((N - 1 : ℕ) : ℝ) ^ 3) * D =
      D * C ^ (((N - 1 : ℕ) : ℝ) - 3 / 2) * (1 / ((N - 1 : ℕ) : ℝ) ^ 2) by
        field_simp [hN1_pos.ne']]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hrp hD.le) hsq (by positivity)
      (by positivity)).trans_eq (by ring)
  have ht3 : (∑ k ∈ Finset.Icc 2 (N - 2), (k : ℝ) * |a k| * |G (N - k)|) ≤
      32 * D * (C ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by
    have hconv : (∑ k ∈ Finset.Icc 2 (N - 2), 1 / ((k : ℝ) ^ 2 * ((N - k : ℕ) : ℝ) ^ 2)) ≤
        16 / (N : ℝ) ^ 2 := by
      have hle1 : (∑ k ∈ Finset.Icc 2 (N - 2), 1 / ((k : ℝ) ^ 2 * ((N - k : ℕ) : ℝ) ^ 2)) ≤
          ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (((N - k : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ 2) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega))
          fun _ _ _ ↦ by positivity).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [← sum_antidiagonal_pos_eq_sum_Icc (fun a b ↦ 1 / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) N] at hle1
      exact hle1.trans (sum_antidiagonal_inv_sq_mul_sq_le (by omega))
    have hsum : (∑ k ∈ Finset.Icc 2 (N - 2), (k : ℝ) * |a k| * |G (N - k)|) ≤
        2 * D * C ^ ((N : ℝ) - 2) *
          ∑ k ∈ Finset.Icc 2 (N - 2), 1 / ((k : ℝ) ^ 2 * ((N - k : ℕ) : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk2, hkN2⟩
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hsumk : (k : ℝ) + ((N - k : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast (by omega : k + (N - k) = N)
      have hCexp : C ^ (((k : ℝ) - 3 / 2) + (((N - k : ℕ) : ℝ) - 3 / 2)) ≤ C ^ ((N : ℝ) - 2) :=
        Real.rpow_le_rpow_of_exponent_le hC.le (by linarith)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha k hk2 (by omega)) hk_pos.le)
        (hGs (N - k) (by omega) (by omega)) (abs_nonneg _) (by positivity)).trans
        ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCexp (by positivity)) (by positivity)))
      rw [Real.rpow_add hC_pos]; field_simp [hk_pos.ne']
    exact (hsum.trans (mul_le_mul_of_nonneg_left hconv (by positivity))).trans_eq (by ring)
  exact htri.trans (by linarith)

private lemma abs_originEpHCoeff_le {γ M Dq C : ℝ} {r w : ℕ → ℝ} {N : ℕ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hM1 : 1 ≤ M) (hC : 1 < C)
    (hw0 : |w 0| ≤ M) (hw1 : |w 1| ≤ M)
    (hw : ∀ m, 2 ≤ m → m ≤ N - 1 → |w m| ≤ C ^ ((m : ℝ) - 3 / 2) / (m : ℝ) ^ 3)
    (hww : |cauchyProd2 w w 0| ≤ Dq ∧ |cauchyProd2 w w 1| ≤ Dq ∧
      ∀ l, 2 ≤ l → l ≤ N - 1 → |cauchyProd2 w w l| ≤ Dq * (C ^ ((l : ℝ) - 3 / 2) / (l : ℝ) ^ 3))
    (hrw : |cauchyProd2 r w 0| ≤ Dq ∧ |cauchyProd2 r w 1| ≤ Dq ∧
      ∀ l, 2 ≤ l → l ≤ N - 1 → |cauchyProd2 r w l| ≤ Dq * (C ^ ((l : ℝ) - 3 / 2) / (l : ℝ) ^ 3)) :
    let DH := (2 + 4 * π / (4 - 3 * γ)) * Dq + (γ - 1) * M + (γ - 1) * (2 - γ) + 1
    |originEpHCoeff γ r w 0| ≤ DH ∧ |originEpHCoeff γ r w 1| ≤ DH ∧
      ∀ m, 2 ≤ m → m ≤ N - 1 →
        |originEpHCoeff γ r w m| ≤ DH * (C ^ ((m : ℝ) - 3 / 2) / (m : ℝ) ^ 3) := by
  intro DH
  have hpi : 0 < 4 * π / (4 - 3 * γ) := div_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)
  have hγprod : 0 < (γ - 1) * (2 - γ) := mul_pos (by linarith) (by linarith)
  have htri_nz : ∀ m ≠ 0, |originEpHCoeff γ r w m| ≤
      2 * |cauchyProd2 w w m| + (γ - 1) * |w m| + 4 * π / (4 - 3 * γ) * |cauchyProd2 r w m| := by
    intro m hm; rw [originEpHCoeff_def]; simp only [hm, ↓reduceIte, add_zero]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
      abs_of_pos (by linarith : 0 < γ - 1), abs_mul, abs_of_pos hpi]
  refine ⟨?_, ?_, fun m hm2 hmN ↦ ?_⟩
  · rw [originEpHCoeff_def]; simp only [↓reduceIte]
    refine (abs_sub _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
      abs_of_pos (by linarith : 0 < γ - 1), abs_of_pos hγprod, abs_mul, abs_of_pos hpi]
    dsimp [DH]; linarith [hww.1, mul_le_mul_of_nonneg_left hrw.1 hpi.le,
      mul_le_mul_of_nonneg_left hw0 (by linarith : 0 ≤ γ - 1)]
  · dsimp [DH]; linarith [htri_nz 1 Nat.one_ne_zero, hww.2.1,
      mul_le_mul_of_nonneg_left hrw.2.1 hpi.le,
      mul_le_mul_of_nonneg_left hw1 (by linarith : 0 ≤ γ - 1)]
  · have hcoef : 2 * Dq + (γ - 1) + 4 * π / (4 - 3 * γ) * Dq ≤ DH := by dsimp [DH]; nlinarith
    linarith [htri_nz m (by omega), hww.2.2 m hm2 hmN,
      mul_le_mul_of_nonneg_left (hrw.2.2 m hm2 hmN) hpi.le,
      mul_le_mul_of_nonneg_left (hw m hm2 hmN) (by linarith : 0 ≤ γ - 1),
      mul_le_mul_of_nonneg_right hcoef (show 0 ≤ C ^ ((m : ℝ) - 3 / 2) / (m : ℝ) ^ 3 by positivity)]

private lemma abs_originEpGCoeff_le {γ Dp Dq C : ℝ} {r w : ℕ → ℝ} {N : ℕ}
    (hγ1 : 1 < γ) (hDq : 0 < Dq) (hC : 1 < C)
    (hww : |cauchyProd2 w w 0| ≤ Dq ∧ |cauchyProd2 w w 1| ≤ Dq ∧
      ∀ l, 2 ≤ l → l ≤ N - 1 → |cauchyProd2 w w l| ≤ Dq * (C ^ ((l : ℝ) - 3 / 2) / (l : ℝ) ^ 3))
    (hP : |faaDiBrunoP γ r 1| ≤ Dp ∧ ∀ l, 2 ≤ l → l ≤ N - 1 →
      |faaDiBrunoP γ r l| ≤
        Dp * (C ^ ((l : ℝ) - 3 / 2) / (l : ℝ) ^ 3 + C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2)) :
    let DG := γ * Dp + 8 * Dq + 1
    |originEpGCoeff γ r w 1| ≤ DG ∧ ∀ l, 2 ≤ l → l ≤ N - 1 →
      |originEpGCoeff γ r w l| ≤
        DG * (C ^ ((l : ℝ) - 3 / 2) / (l : ℝ) ^ 3 + C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2) := by
  intro DG; refine ⟨?_, fun l hl2 hlN ↦ ?_⟩
  · rw [originEpGCoeff_def]; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos (by linarith : 0 < γ)]
    dsimp [DG]; linarith [mul_le_mul_of_nonneg_left hP.1 (by linarith : 0 ≤ γ), hww.1]
  · rw [originEpGCoeff_def]; simp only [show l ≠ 0 by omega, ↓reduceIte]
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos (by linarith : 0 < γ)]
    have h3 : |cauchyProd2 w w (l - 1)| ≤ 8 * Dq * (C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2) := by
      rcases eq_or_lt_of_le hl2 with rfl | hl3
      · push_cast; rw [show C ^ ((2 : ℝ) - 2) = 1 by simp]; linarith [hww.2.1]
      · obtain ⟨_, hcb, hrp⟩ := pred_bounds hC hl3
        refine (hww.2.2 (l - 1) (by omega) (by omega)).trans ?_
        rw [show Dq * (C ^ (((l - 1 : ℕ) : ℝ) - 3 / 2) / ((l - 1 : ℕ) : ℝ) ^ 3) =
          Dq * C ^ (((l - 1 : ℕ) : ℝ) - 3 / 2) * (1 / ((l - 1 : ℕ) : ℝ) ^ 3) by ring]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hrp hDq.le) hcb (by positivity)
          (by positivity)).trans_eq (by ring)
    linarith [mul_le_mul_of_nonneg_left (hP.2 l hl2 hlN) (by linarith : 0 ≤ γ),
      mul_le_mul_of_nonneg_right (show γ * Dp ≤ DG by dsimp [DG]; linarith)
        (show 0 ≤ C ^ ((l : ℝ) - 3 / 2) / (l : ℝ) ^ 3 by positivity),
      mul_le_mul_of_nonneg_right (show γ * Dp + 8 * Dq ≤ DG by dsimp [DG]; linarith)
        (show 0 ≤ C ^ ((l : ℝ) - 2) / (l : ℝ) ^ 2 by positivity)]

/-- Inductive bootstrap bound for the formal even power-series coefficients at $y = 0$:
there exists $C > 1$ such that $|r_n|, |w_n| \le C^{n - 3/2} / n^3$ for all $n \ge 2$. -/
theorem exists_originEvenCoeff_bound {γ ρ₀ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hρ₀ : 0 < ρ₀) :
    ∃ C > 1, ∀ n ≥ 2,
      |originRhoEvenCoeff γ ρ₀ n| ≤ C ^ ((n : ℝ) - 3 / 2) / (n : ℝ) ^ 3 ∧
      |originOmegaEvenCoeff γ ρ₀ n| ≤ C ^ ((n : ℝ) - 3 / 2) / (n : ℝ) ^ 3 := by
  let r := originRhoEvenCoeff γ ρ₀; let w := originOmegaEvenCoeff γ ρ₀
  let G₀ : ℝ := γ * ρ₀ ^ (γ - 1)
  have hG₀ : 0 < G₀ := mul_pos (by linarith) (Real.rpow_pos_of_pos hρ₀ _)
  let M : ℝ := max 1 (max (max ρ₀ ρ₀⁻¹) (max |r 1| (max |w 0| |w 1|)))
  have hM1 : 1 ≤ M := le_max_left _ _; have hM : 0 < M := zero_lt_one.trans_le hM1
  have hr0_eq : r 0 = ρ₀ := originRhoEvenCoeff_zero γ ρ₀
  have hr0_val : r 0 ≤ M := by rw [hr0_eq]; simp [M, le_max_iff]
  have hr0_le : |r 0| ≤ M := by rwa [hr0_eq, abs_of_pos hρ₀, ← hr0_eq]
  have hr0_inv_le : (r 0)⁻¹ ≤ M := by rw [hr0_eq]; simp [M, le_max_iff]
  have hr1_le : |r 1| ≤ M := by simp [M, le_max_iff]
  have hw0_le : |w 0| ≤ M := by simp [M, le_max_iff]
  have hw1_le : |w 1| ≤ M := by simp [M, le_max_iff]
  obtain ⟨Dq, hDq, hquad⟩ := exists_quadratic_bootstrap_bound M hM
  obtain ⟨Dp, hDp, hfaa⟩ := exists_faaDiBrunoP_bound_repaired M γ hM hγ1 hγ2
  have hpi : 0 < 4 * π / (4 - 3 * γ) := div_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)
  let DH : ℝ := (2 + 4 * π / (4 - 3 * γ)) * Dq + (γ - 1) * M + (γ - 1) * (2 - γ) + 1
  have hDH : 0 < DH := by nlinarith [mul_pos (by linarith : 0 < γ - 1) (by linarith : 0 < 2 - γ)]
  let M' : ℝ := max M DH; have hM' : 0 < M' := lt_of_lt_of_le hM (le_max_left _ _)
  obtain ⟨DqH, hDqH, hquadH⟩ := exists_quadratic_bootstrap_bound M' hM'
  let DG : ℝ := γ * Dp + 8 * Dq + 1; have hDG : 0 < DG := by nlinarith
  let K : ℝ := (8 * DH * DqH + 5 * (8 * M * DG + 36 * DG)) / (2 * G₀)
  have hK : 0 < K := by positivity
  let C₀ : ℝ := max 2 (max (combThreshold (3 / 2) * max 1 M / (halfBinomLowerConst * ρ₀))
    (max ((8 * max |r 2| |w 2|) ^ 2 + 1) (K ^ 2 + 1)))
  have hC₀_gt1 : 1 < C₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC₀_thresh : combThreshold (3 / 2) * max 1 M / (halfBinomLowerConst * r 0) ≤ C₀ := by
    rw [hr0_eq]; simp [C₀, le_max_iff]
  have hC₀_base : max |r 2| |w 2| ≤ C₀ ^ ((2 : ℝ) - 3 / 2) / (2 : ℝ) ^ 3 := by
    have hsq : (8 * max |r 2| |w 2|) ^ 2 + 1 ≤ C₀ := by simp [C₀, le_max_iff]
    have hsqrt : 8 * max |r 2| |w 2| ≤ Real.sqrt C₀ := by
      rw [← Real.sqrt_sq (show 0 ≤ 8 * max |r 2| |w 2| by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; linarith
  have hC₀_K : K ≤ C₀ ^ (1 / 2 : ℝ) := by
    have h1 : K ^ 2 + 1 ≤ C₀ := by simp [C₀, le_max_iff]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hK.le]; exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨C₀, hC₀_gt1, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    intro hN2; rcases eq_or_lt_of_le hN2 with rfl | hN3
    · push_cast; exact ⟨(le_max_left _ _).trans hC₀_base, (le_max_right _ _).trans hC₀_base⟩
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hr_ih : ∀ m, 2 ≤ m → m ≤ N - 1 → |r m| ≤ C₀ ^ ((m : ℝ) - 3 / 2) / (m : ℝ) ^ 3 :=
        fun m hm2 _ ↦ (ih m (by omega) hm2).1
      have hw_ih : ∀ m, 2 ≤ m → m ≤ N - 1 → |w m| ≤ C₀ ^ ((m : ℝ) - 3 / 2) / (m : ℝ) ^ 3 :=
        fun m hm2 _ ↦ (ih m (by omega) hm2).2
      have hww := hquad w w (3 / 2) C₀ N (by norm_num) (by norm_num) hC₀_gt1.le hN3
        hw0_le hw1_le hw0_le hw1_le hw_ih hw_ih
      have hrw := hquad r w (3 / 2) C₀ N (by norm_num) (by norm_num) hC₀_gt1.le hN3
        hr0_le hr1_le hw0_le hw1_le hr_ih hw_ih
      have hP := hfaa r (3 / 2) C₀ N (by norm_num) (by norm_num) hC₀_gt1 hN3
        (hr0_eq ▸ hρ₀) hr0_inv_le hr0_val hr1_le hC₀_thresh hr_ih
      have hH_bnd := abs_originEpHCoeff_le hγ1 hγ2 hM1 hC₀_gt1 hw0_le hw1_le hw_ih hww hrw
      have hG_bnd := abs_originEpGCoeff_le hγ1 hDq hC₀_gt1 hww hP
      obtain ⟨_, hcb, hrp⟩ := pred_bounds hC₀_gt1 hN3
      have hH_prod : ∀ a : ℕ → ℝ, |a 0| ≤ M → |a 1| ≤ M →
          (∀ m, 2 ≤ m → m ≤ N - 1 → |a m| ≤ C₀ ^ ((m : ℝ) - 3 / 2) / (m : ℝ) ^ 3) →
          |∑ j ∈ Finset.range N, a j * originEpHCoeff γ r w (N - 1 - j)| ≤
            8 * DH * DqH * (C₀ ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := fun a ha0 ha1 ha_ih ↦ by
        let Hn : ℕ → ℝ := fun k ↦ originEpHCoeff γ r w k / DH
        have hDH_le : DH ≤ M' * DH := by
          simpa using mul_le_mul_of_nonneg_right (hM1.trans (le_max_left M DH)) hDH.le
        have hqa := (hquadH a Hn (3 / 2) C₀ N (by norm_num) (by norm_num) hC₀_gt1.le hN3
          (ha0.trans (le_max_left _ _)) (ha1.trans (le_max_left _ _))
          (by rw [abs_div, abs_of_pos hDH, div_le_iff₀ hDH]; exact hH_bnd.1.trans hDH_le)
          (by rw [abs_div, abs_of_pos hDH, div_le_iff₀ hDH]; exact hH_bnd.2.1.trans hDH_le)
          ha_ih (fun m hm2 hmN ↦ by
            rw [abs_div, abs_of_pos hDH, div_le_iff₀ hDH, mul_comm]
            exact hH_bnd.2.2 m hm2 hmN)).2.2 (N - 1) (by omega) le_rfl
        rw [show (∑ j ∈ Finset.range N, a j * originEpHCoeff γ r w (N - 1 - j)) =
            DH * cauchyProd2 a Hn (N - 1) by
          rw [cauchyProd2_eq_sum_range, show N - 1 + 1 = N by omega, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp [Hn]; field_simp [hDH.ne'],
          abs_mul, abs_of_pos hDH]
        refine (mul_le_mul_of_nonneg_left hqa hDH.le).trans ?_
        rw [show DH * (DqH * (C₀ ^ (((N - 1 : ℕ) : ℝ) - 3 / 2) / ((N - 1 : ℕ) : ℝ) ^ 3)) =
          DH * DqH * C₀ ^ (((N - 1 : ℕ) : ℝ) - 3 / 2) * (1 / ((N - 1 : ℕ) : ℝ) ^ 3) by ring]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hrp (by positivity)) hcb (by positivity)
          (by positivity)).trans_eq (by ring)
      have hC_step : K * C₀ ^ ((N : ℝ) - 2) ≤ C₀ ^ ((N : ℝ) - 3 / 2) := by
        rw [show C₀ ^ ((N : ℝ) - 3 / 2) = C₀ ^ (1 / 2 : ℝ) * C₀ ^ ((N : ℝ) - 2) by
          rw [← Real.rpow_add (zero_lt_one.trans hC₀_gt1)]; congr 1; ring]
        exact mul_le_mul_of_nonneg_right hC₀_K (by positivity)
      have hclose : ∀ d x : ℝ, 2 * (N : ℝ) * G₀ ≤ d →
          |x| ≤ (8 * DH * DqH + 5 * (8 * M * DG + 36 * DG)) * (C₀ ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) →
          |1 / d * x| ≤ C₀ ^ ((N : ℝ) - 3 / 2) / (N : ℝ) ^ 3 := fun d x hd hx ↦ by
        rw [abs_mul, abs_of_pos (div_pos one_pos (lt_of_lt_of_le (by positivity) hd))]
        refine (mul_le_mul (one_div_le_one_div_of_le (by positivity) hd) hx (abs_nonneg _)
          (by positivity)).trans ?_
        rw [show 1 / (2 * (N : ℝ) * G₀) * ((8 * DH * DqH + 5 * (8 * M * DG + 36 * DG)) *
          (C₀ ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2)) = (K * C₀ ^ ((N : ℝ) - 2)) / (N : ℝ) ^ 3 by
            dsimp [K]; ring]
        exact div_le_div_of_nonneg_right hC_step (by positivity)
      constructor
      · have hrec := originRhoEvenCoeff_succ γ ρ₀ (N - 1)
        dsimp only at hrec; rw [show (N - 1) + 1 = N by omega] at hrec; rw [hrec]
        refine hclose _ _ le_rfl ((abs_sub _ _).trans ?_)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hH := hH_prod r hr0_le hr1_le hr_ih
        have hG := abs_sum_k_mul_G_le hM hDG hC₀_gt1 hN3 hr1_le hr_ih hG_bnd.1 hG_bnd.2
        have : 0 ≤ (8 * M * DG + 36 * DG) * (C₀ ^ ((N : ℝ) - 2) / (N : ℝ) ^ 2) := by positivity
        linarith
      · have hrec := originOmegaEvenCoeff_succ γ ρ₀ (N - 1)
        dsimp only at hrec; rw [show (N - 1) + 1 = N by omega] at hrec; rw [hrec]
        refine hclose _ _ (by nlinarith) ((abs_sub _ _).trans ?_); rw [abs_neg]
        have hH := hH_prod w hw0_le hw1_le hw_ih
        have h1 : |∑ k ∈ Finset.Icc 1 (N - 1),
              (2 * (k : ℝ) + 3) * w k * originEpGCoeff γ r w (N - k)| ≤
            5 * ∑ k ∈ Finset.Icc 1 (N - 1),
              (k : ℝ) * |w k| * |originEpGCoeff γ r w (N - k)| := by
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * (k : ℝ) + 3)]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith : 2 * (k : ℝ) + 3 ≤ 5 * (k : ℝ)) (abs_nonneg (w k)))
            (abs_nonneg (originEpGCoeff γ r w (N - k)))).trans_eq (by ring)
        have hpos_sum := abs_sum_k_mul_G_le (a := fun k ↦ |w k|)
          (G := fun l ↦ |originEpGCoeff γ r w l|) hM hDG hC₀_gt1 hN3
          (by simpa using hw1_le) (fun m hm2 hmN ↦ by simpa using hw_ih m hm2 hmN)
          (by simpa using hG_bnd.1) (fun l hl2 hlN ↦ by simpa using hG_bnd.2 l hl2 hlN)
        rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)] at hpos_sum
        linarith [mul_le_mul_of_nonneg_left hpos_sum (by norm_num : (0 : ℝ) ≤ 5)]

end OriginConvergence

/-! ### 4. Local Even Real-Analytic Solution and Global Origin Analyticity -/

section OriginAnalyticity

private lemma pos_radius_of_origin_bound {c : ℕ → ℝ} {C : ℝ} (hC : 1 < C)
    (hc : ∀ n ≥ 2, |c n| ≤ C ^ ((n : ℝ) - 3 / 2) / (n : ℝ) ^ 3) :
    ENNReal.ofReal (2 * C)⁻¹ ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := by
  have hC_pos : 0 < C := zero_lt_one.trans hC
  let r : ℝ≥0 := ⟨(2 * C)⁻¹, by positivity⟩
  let B : ℝ := max (max |c 0| (|c 1| * (2 * C)⁻¹)) 1
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : (0 : ℝ) ≤ (2 * C)⁻¹)]
  refine (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_bound B (r := r) fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]; change |c n| * ((2 * C)⁻¹) ^ n ≤ B
  match n with
  | 0 => simp [B]
  | 1 => simp only [pow_one]; exact (le_max_right _ _).trans (le_max_left _ _)
  | n + 2 =>
    have hden : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      nlinarith [sq_nonneg ((n + 2 : ℕ) : ℝ)]
    have hexp := Real.rpow_le_rpow_of_exponent_le hC.le
      (show (((n + 2 : ℕ) : ℝ) - 3 / 2) ≤ ((n + 2 : ℕ) : ℝ) by linarith)
    rw [Real.rpow_natCast] at hexp
    have h1 := (hc (n + 2) (by omega)).trans ((div_le_self (by positivity) hden).trans hexp)
    have h2 : C ^ (n + 2) * ((2 * C)⁻¹) ^ (n + 2) ≤ 1 := by
      rw [← mul_pow, show C * (2 * C)⁻¹ = 1 / 2 by field_simp [hC_pos.ne']]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    exact ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2).trans (le_max_right _ _)

private lemma hasFPowerSeriesAt_const_ofScalars (c : ℝ) :
    HasFPowerSeriesAt (fun _ : ℝ ↦ c)
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦ if m = 0 then c else 0) 0 := by
  have heq : constFormalMultilinearSeries ℝ ℝ c =
      FormalMultilinearSeries.ofScalars ℝ fun m ↦ if m = 0 then c else 0 := by
    ext m; cases m <;> simp [FormalMultilinearSeries.ofScalars]
  exact heq ▸ hasFPowerSeriesAt_const (𝕜 := ℝ) (E := ℝ) (c := c) (e := (0 : ℝ))

private lemma hasFPowerSeriesAt_originEpH {γ : ℝ} {R W : ℝ → ℝ} {r w : ℕ → ℝ}
    (hR : HasFPowerSeriesAt R (FormalMultilinearSeries.ofScalars ℝ r) 0)
    (hW : HasFPowerSeriesAt W (FormalMultilinearSeries.ofScalars ℝ w) 0) :
    HasFPowerSeriesAt (fun x ↦ epH γ (R x) (W x))
      (FormalMultilinearSeries.ofScalars ℝ (originEpHCoeff γ r w)) 0 := by
  have hcomb := ((((hasFPowerSeriesAt_mul_ofScalars hW hW).const_smul (c := (2 : ℝ))).add
    (hW.const_smul (c := γ - 1))).add
    (hasFPowerSeriesAt_const_ofScalars ((γ - 1) * (2 - γ)))).sub
    ((hasFPowerSeriesAt_mul_ofScalars hR hW).const_smul (c := 4 * π / (4 - 3 * γ)))
  simp only [← FormalMultilinearSeries.ofScalars_smul, ← FormalMultilinearSeries.ofScalars_add,
    ← FormalMultilinearSeries.ofScalars_sub] at hcomb
  exact (show HasFPowerSeriesAt _ (FormalMultilinearSeries.ofScalars ℝ (originEpHCoeff γ r w)) 0
    from hcomb).congr (Filter.Eventually.of_forall fun x ↦ by
      change 2 * (W x * W x) + (γ - 1) * W x + (γ - 1) * (2 - γ) -
        4 * π / (4 - 3 * γ) * (R x * W x) = epH γ (R x) (W x); rw [epH_def]; ring)

private lemma hasFPowerSeriesAt_originEpG {γ : ℝ} {R W : ℝ → ℝ} {r w : ℕ → ℝ}
    (hR : HasFPowerSeriesAt R (FormalMultilinearSeries.ofScalars ℝ r) 0)
    (hW : HasFPowerSeriesAt W (FormalMultilinearSeries.ofScalars ℝ w) 0) (hr0 : 0 < r 0) :
    HasFPowerSeriesAt (fun x ↦ γ * (R x) ^ (γ - 1) - x * (W x) ^ 2)
      (FormalMultilinearSeries.ofScalars ℝ (originEpGCoeff γ r w)) 0 := by
  have hcomb := ((hasFPowerSeriesAt_rpow_faaDiBrunoP γ hR hr0).const_smul (c := γ)).sub
    (hasFPowerSeriesAt_id_mul_ofScalars (hasFPowerSeriesAt_mul_ofScalars hW hW))
  simp only [← FormalMultilinearSeries.ofScalars_smul,
    ← FormalMultilinearSeries.ofScalars_sub] at hcomb
  have hser : (γ • faaDiBrunoP γ r - fun j ↦ 0 * cauchyProd2 w w j +
      shiftCoeff (cauchyProd2 w w) 1 j) = originEpGCoeff γ r w := by
    ext j; cases j <;> simp [originEpGCoeff_def, shiftCoeff_def]
  rw [hser] at hcomb; exact hcomb.congr (Filter.Eventually.of_forall fun x ↦ by simp [sq])

/-- **Existence of a local even real-analytic solution at the scaling origin $y = 0$**:
for $\gamma \in (1, 4/3)$ and $\rho_0 > 0$, there exists $\delta > 0$ and even real-analytic
functions $\tilde{\rho}, \tilde{\omega}$ on $(-\delta, \delta)$ with
$\tilde{\rho}(0) = \rho_0$, $\tilde{\omega}(0) = (4 - 3\gamma)/3$,
$\tilde{\rho}'(0) = \tilde{\omega}'(0) = 0$, solving `IsEulerPoissonSolOn γ (Set.Ioo 0 δ)`
and `IsClearedEulerPoissonSolOn γ (Set.Ioo (-δ) δ)`. -/
theorem exists_origin_analytic_sol {γ ρ₀ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hρ₀ : 0 < ρ₀) :
    ∃ δ > 0, ∃ ρ ω : ℝ → ℝ,
      AnalyticOnNhd ℝ ρ (Set.Ioo (-δ) δ) ∧ AnalyticOnNhd ℝ ω (Set.Ioo (-δ) δ) ∧
      (∀ y, ρ (-y) = ρ y) ∧ (∀ y, ω (-y) = ω y) ∧
      ρ 0 = ρ₀ ∧ ω 0 = (4 - 3 * γ) / 3 ∧ deriv ρ 0 = 0 ∧ deriv ω 0 = 0 ∧
      IsEulerPoissonSolOn γ (Set.Ioo 0 δ) ρ ω ∧
      IsClearedEulerPoissonSolOn γ (Set.Ioo (-δ) δ) ρ ω := by
  let r := originRhoEvenCoeff γ ρ₀; let w := originOmegaEvenCoeff γ ρ₀
  obtain ⟨C, hC1, hCbnd⟩ := exists_originEvenCoeff_bound hγ1 hγ2 hρ₀
  let pR := FormalMultilinearSeries.ofScalars ℝ r; let pW := FormalMultilinearSeries.ofScalars ℝ w
  let rRad : ℝ≥0 := ⟨(2 * C)⁻¹, by positivity⟩
  have hrRad_eq : ENNReal.ofReal (2 * C)⁻¹ = (rRad : ENNReal) :=
    ENNReal.ofReal_eq_coe_nnreal (by positivity : (0 : ℝ) ≤ (2 * C)⁻¹)
  have hrRad_pos : (0 : ENNReal) < rRad := by
    exact_mod_cast (show (0 : ℝ) < (2 * C)⁻¹ by positivity)
  have hR_rad := hrRad_eq ▸ pos_radius_of_origin_bound hC1 (fun n hn ↦ (hCbnd n hn).1)
  have hW_rad := hrRad_eq ▸ pos_radius_of_origin_bound hC1 (fun n hn ↦ (hCbnd n hn).2)
  let R : ℝ → ℝ := pR.sum; let W : ℝ → ℝ := pW.sum
  have hR_ball := (pR.hasFPowerSeriesOnBall (hrRad_pos.trans_le hR_rad)).mono hrRad_pos hR_rad
  have hW_ball := (pW.hasFPowerSeriesOnBall (hrRad_pos.trans_le hW_rad)).mono hrRad_pos hW_rad
  have hR_at := hR_ball.hasFPowerSeriesAt; have hW_at := hW_ball.hasFPowerSeriesAt
  have hR0 : R 0 = ρ₀ := by
    simpa [pR, FormalMultilinearSeries.ofScalars, r] using
      (hR_at.coeff_zero (fun _ : Fin 0 ↦ (0 : ℝ))).symm
  have hW0 : W 0 = (4 - 3 * γ) / 3 := by
    simpa [pW, FormalMultilinearSeries.ofScalars, w] using
      (hW_at.coeff_zero (fun _ : Fin 0 ↦ (0 : ℝ))).symm
  have hG_at := hasFPowerSeriesAt_originEpG (γ := γ) hR_at hW_at (by simpa [r] using hρ₀)
  have hH_at := hasFPowerSeriesAt_originEpH (γ := γ) hR_at hW_at
  have heq1_ev : ∀ᶠ x in 𝓝 (0 : ℝ),
      (2 * deriv R x) * (γ * (R x) ^ (γ - 1) - x * (W x) ^ 2) = R x * epH γ (R x) (W x) := by
    have h2dR : HasFPowerSeriesAt (fun x ↦ 2 * deriv R x)
        (FormalMultilinearSeries.ofScalars ℝ fun k ↦ 2 * ((k : ℝ) + 1) * r (k + 1)) 0 := by
      have h := (hasFPowerSeriesAt_deriv_ofScalars hR_at).const_smul (c := (2 : ℝ))
      rwa [← FormalMultilinearSeries.ofScalars_smul,
        show (2 : ℝ) • (fun k : ℕ ↦ ((k : ℝ) + 1) * r (k + 1)) =
          fun k : ℕ ↦ 2 * ((k : ℝ) + 1) * r (k + 1) by ext k; simp; ring] at h
    have hdiff := (hasFPowerSeriesAt_mul_ofScalars h2dR hG_at).sub
      (hasFPowerSeriesAt_mul_ofScalars hR_at hH_at)
    rw [← FormalMultilinearSeries.ofScalars_sub,
      show cauchyProd2 (fun k ↦ 2 * ((k : ℝ) + 1) * r (k + 1)) (originEpGCoeff γ r w) -
        cauchyProd2 r (originEpHCoeff γ r w) = 0 from funext fun N ↦
        sub_eq_zero.mpr (originEvenCoeff_identities (by linarith : 0 < γ) hρ₀ N).1,
      FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero] at hdiff
    filter_upwards [hdiff.eventually_eq_zero] with x hx; exact sub_eq_zero.mp hx
  have heq2_ev : ∀ᶠ x in 𝓝 (0 : ℝ),
      (2 * x * deriv W x + 3 * (W x - (4 - 3 * γ) / 3)) *
        (γ * (R x) ^ (γ - 1) - x * (W x) ^ 2) = -(x * (W x * epH γ (R x) (W x))) := by
    have h2xdW : HasFPowerSeriesAt (fun x ↦ 2 * x * deriv W x)
        (FormalMultilinearSeries.ofScalars ℝ
          fun k ↦ if k = 0 then 0 else 2 * (k : ℝ) * w k) 0 := by
      have h := (hasFPowerSeriesAt_id_mul_ofScalars
        (hasFPowerSeriesAt_deriv_ofScalars hW_at)).const_smul (c := (2 : ℝ))
      rw [← FormalMultilinearSeries.ofScalars_smul,
        show (2 : ℝ) • (fun k : ℕ ↦ 0 * (((k : ℝ) + 1) * w (k + 1)) +
            shiftCoeff (fun m ↦ ((m : ℝ) + 1) * w (m + 1)) 1 k) =
          fun k : ℕ ↦ if k = 0 then 0 else 2 * (k : ℝ) * w k by
        ext k; cases k <;> simp [shiftCoeff_def]; ring] at h
      exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp; ring)
    have h3W : HasFPowerSeriesAt (fun x ↦ 3 * (W x - (4 - 3 * γ) / 3))
        (FormalMultilinearSeries.ofScalars ℝ fun k ↦ if k = 0 then 0 else 3 * w k) 0 := by
      have h := (hW_at.sub (hasFPowerSeriesAt_const_ofScalars ((4 - 3 * γ) / 3))).const_smul
        (c := (3 : ℝ))
      rwa [← FormalMultilinearSeries.ofScalars_sub, ← FormalMultilinearSeries.ofScalars_smul,
        show (3 : ℝ) • (w - fun k : ℕ ↦ if k = 0 then (4 - 3 * γ) / 3 else 0) =
          fun k : ℕ ↦ if k = 0 then 0 else 3 * w k by ext k; cases k <;> simp [w]] at h
    have hsum := h2xdW.add h3W
    rw [← FormalMultilinearSeries.ofScalars_add,
      show (fun k : ℕ ↦ if k = 0 then 0 else 2 * (k : ℝ) * w k) +
        (fun k : ℕ ↦ if k = 0 then 0 else 3 * w k) =
        fun k : ℕ ↦ if k = 0 then 0 else (2 * (k : ℝ) + 3) * w k by
      ext k; cases k <;> simp; ring] at hsum
    have hR2 : HasFPowerSeriesAt (fun x ↦ -(x * (W x * epH γ (R x) (W x))))
        (FormalMultilinearSeries.ofScalars ℝ fun k ↦
          if k = 0 then 0 else -cauchyProd2 w (originEpHCoeff γ r w) (k - 1)) 0 := by
      have h :=
        (hasFPowerSeriesAt_id_mul_ofScalars (hasFPowerSeriesAt_mul_ofScalars hW_at hH_at)).neg
      rwa [← neg_one_smul ℝ (FormalMultilinearSeries.ofScalars ℝ _),
        ← FormalMultilinearSeries.ofScalars_smul,
        show (-1 : ℝ) • (fun k ↦ 0 * cauchyProd2 w (originEpHCoeff γ r w) k +
            shiftCoeff (cauchyProd2 w (originEpHCoeff γ r w)) 1 k) =
          fun k ↦ if k = 0 then 0 else -cauchyProd2 w (originEpHCoeff γ r w) (k - 1) by
        ext k; cases k <;> simp [shiftCoeff_def]] at h
    have hdiff := (hasFPowerSeriesAt_mul_ofScalars hsum hG_at).sub hR2
    rw [← FormalMultilinearSeries.ofScalars_sub] at hdiff
    have hzero : cauchyProd2 (fun k ↦ if k = 0 then 0 else (2 * (k : ℝ) + 3) * w k)
          (originEpGCoeff γ r w) -
        (fun k ↦ if k = 0 then 0 else -cauchyProd2 w (originEpHCoeff γ r w) (k - 1)) = 0 := by
      ext k; cases k with
      | zero => simp
      | succ N =>
        simp only [Pi.sub_apply, Pi.zero_apply, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, sub_neg_eq_add]
        have hshift : cauchyProd2 (fun m ↦ if m = 0 then 0 else (2 * (m : ℝ) + 3) * w m)
              (originEpGCoeff γ r w) (N + 1) =
            cauchyProd2 (fun m ↦ (2 * ((m : ℝ) + 1) + 3) * w (m + 1))
              (originEpGCoeff γ r w) N := by
          rw [cauchyProd2_eq_sum_range, Finset.sum_range_succ', cauchyProd2_eq_sum_range]
          simp only [↓reduceIte, zero_mul, add_zero, Nat.add_one_ne_zero, Nat.add_sub_add_right]
          exact Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
        rw [hshift, (originEvenCoeff_identities (by linarith : 0 < γ) hρ₀ N).2, neg_add_cancel]
    rw [hzero, FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero] at hdiff
    filter_upwards [hdiff.eventually_eq_zero] with x hx; exact sub_eq_zero.mp hx
  have hR_pos_ev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < R x :=
    hR_at.continuousAt.eventually (lt_mem_nhds (by change 0 < R 0; rwa [hR0]))
  have hG_pos_ev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < γ * (R x) ^ (γ - 1) - x * (W x) ^ 2 :=
    hG_at.continuousAt.eventually (lt_mem_nhds (by
      change 0 < γ * (R 0) ^ (γ - 1) - 0 * (W 0) ^ 2
      rw [hR0, zero_mul, sub_zero]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos hρ₀ _)))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.eventually_nhds_iff.mp ((heq1_ev.and heq2_ev).and (hR_pos_ev.and hG_pos_ev))
  let δ₀ : ℝ := min r₁ ((2 * C)⁻¹); have hδ₀_pos : 0 < δ₀ := lt_min hr₁_pos (by positivity)
  let δ : ℝ := Real.sqrt (δ₀ / 2); have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = δ₀ / 2 := Real.sq_sqrt (by positivity)
  let ρ : ℝ → ℝ := fun y ↦ R (y ^ 2); let ω : ℝ → ℝ := fun y ↦ W (y ^ 2)
  have hy_sq_lt : ∀ y ∈ Set.Ioo (-δ) δ, y ^ 2 < δ₀ / 2 := fun y hy ↦ by
    have := abs_lt.mpr hy; rw [← hδ_sq]; nlinarith [sq_abs y, abs_nonneg y]
  have hy_in_ball : ∀ y ∈ Set.Ioo (-δ) δ, y ^ 2 ∈ Metric.eball (0 : ℝ) rRad := fun y hy ↦ by
    rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, eNorm_lt_coe, ← NNReal.coe_lt_coe,
      coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
    exact (hy_sq_lt y hy).trans_le
      (by change δ₀ / 2 ≤ (2 * C)⁻¹; linarith [min_le_right r₁ (2 * C)⁻¹])
  have hy_in_r1 : ∀ y ∈ Set.Ioo (-δ) δ, dist (y ^ 2) 0 < r₁ := fun y hy ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg y)]
    exact (hy_sq_lt y hy).trans_le (by linarith [min_le_left r₁ (2 * C)⁻¹])
  have hρ_an : AnalyticOnNhd ℝ ρ (Set.Ioo (-δ) δ) := fun y hy ↦
    (hR_ball.analyticAt_of_mem (hy_in_ball y hy)).comp_of_eq (analyticAt_id.pow 2) rfl
  have hω_an : AnalyticOnNhd ℝ ω (Set.Ioo (-δ) δ) := fun y hy ↦
    (hW_ball.analyticAt_of_mem (hy_in_ball y hy)).comp_of_eq (analyticAt_id.pow 2) rfl
  have hcomp_sq : ∀ {F : ℝ → ℝ} {y : ℝ}, DifferentiableAt ℝ F (y ^ 2) →
      HasDerivAt (fun t ↦ F (t ^ 2)) (deriv F (y ^ 2) * (2 * y)) y := fun hF ↦
    hF.hasDerivAt.comp_of_eq _ (by simpa using hasDerivAt_pow 2 _) rfl
  have hρ_deriv : ∀ y ∈ Set.Ioo (-δ) δ, HasDerivAt ρ (deriv R (y ^ 2) * (2 * y)) y :=
    fun y hy ↦ hcomp_sq (hR_ball.analyticAt_of_mem (hy_in_ball y hy)).differentiableAt
  have hω_deriv : ∀ y ∈ Set.Ioo (-δ) δ, HasDerivAt ω (deriv W (y ^ 2) * (2 * y)) y :=
    fun y hy ↦ hcomp_sq (hW_ball.analyticAt_of_mem (hy_in_ball y hy)).differentiableAt
  have hcleared : IsClearedEulerPoissonSolOn γ (Set.Ioo (-δ) δ) ρ ω := by
    refine ⟨hρ_an.contDiffOn_of_completeSpace.of_le le_top,
      hω_an.contDiffOn_of_completeSpace.of_le le_top, fun y hy ↦ ?_⟩
    rcases hr₁ (hy_in_r1 y hy) with ⟨⟨heq1, heq2⟩, ⟨hRpos, _⟩⟩
    refine ⟨hRpos, deriv R (y ^ 2) * (2 * y), deriv W (y ^ 2) * (2 * y),
      (hρ_deriv y hy).hasDerivWithinAt, (hω_deriv y hy).hasDerivWithinAt, ?_, ?_⟩
    · rw [epG_def, epRhoClearedRHS_def]; dsimp only [ρ, ω]
      rw [show (γ * R (y ^ 2) ^ (γ - 1) - y ^ 2 * W (y ^ 2) ^ 2) * (deriv R (y ^ 2) * (2 * y)) =
        y * ((2 * deriv R (y ^ 2)) * (γ * R (y ^ 2) ^ (γ - 1) - y ^ 2 * W (y ^ 2) ^ 2)) by ring,
        heq1]; ring
    · rw [epG_def, epOmegaClearedRHS_def, epG_def]; dsimp only [ρ, ω]
      rw [show y * (γ * R (y ^ 2) ^ (γ - 1) - y ^ 2 * W (y ^ 2) ^ 2) * (deriv W (y ^ 2) * (2 * y)) =
        (2 * y ^ 2 * deriv W (y ^ 2)) * (γ * R (y ^ 2) ^ (γ - 1) - y ^ 2 * W (y ^ 2) ^ 2) by ring,
        show (4 - 3 * γ - 3 * W (y ^ 2)) = -3 * (W (y ^ 2) - (4 - 3 * γ) / 3) by ring]
      linarith
  have hsub_pos : Set.Ioo 0 δ ⊆ Set.Ioo (-δ) δ := fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  refine ⟨δ, hδ_pos, ρ, ω, hρ_an, hω_an,
    fun _ ↦ by simp [ρ], fun _ ↦ by simp [ω], by simp [ρ, hR0], by simp [ω, hW0],
    by simpa using (hρ_deriv 0 ⟨by linarith, hδ_pos⟩).deriv,
    by simpa using (hω_deriv 0 ⟨by linarith, hδ_pos⟩).deriv,
    (hcleared.mono hsub_pos).to_nonSonic (fun _ hy ↦ hy.1.ne') (fun y hy ↦ by
      rw [epG_def]; exact (hr₁ (hy_in_r1 y (hsub_pos hy))).2.2.ne'), hcleared⟩

private lemma analyticOnNhd_even_ext {b m : ℝ} {f f_loc : ℝ → ℝ} (hm : 0 < m)
    (hf_an : AnalyticOnNhd ℝ f (Set.Ioo 0 b)) (hloc_an : AnalyticAt ℝ f_loc 0)
    (hloc_even : ∀ y, f_loc (-y) = f_loc y) (hf0 : f 0 = f_loc 0)
    (heq : Set.EqOn f f_loc (Set.Ioo 0 m)) :
    let f_ext : ℝ → ℝ := fun y ↦ if y < 0 then f (-y) else f y
    Set.EqOn f_ext f_loc (Set.Ioo (-m) m) ∧ AnalyticOnNhd ℝ f_ext (Set.Ioo (-b) b) := by
  intro f_ext
  have heq_ext : Set.EqOn f_ext f_loc (Set.Ioo (-m) m) := fun y hy ↦ by
    dsimp only [f_ext]; rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        heq ⟨by linarith, by linarith [hy.1]⟩, hloc_even]
    · simp [hf0]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]; exact heq ⟨hgt, hy.2⟩
  refine ⟨heq_ext, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · exact ((hf_an (-y) ⟨by linarith, by linarith [hy.1]⟩).comp_of_eq analyticAt_id.neg rfl).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm)
  · exact hloc_an.congr (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) hm)
      fun t ht ↦ (heq_ext ht).symm)
  · exact (hf_an y ⟨hgt, hy.2⟩).congr (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.le)).symm)

/-- **Origin real-analyticity for the even reflection of any solution**:
if $(\rho, \omega)$ is a non-sonic Euler-Poisson solution on $(0, b)$ ($b > 0$,
$\gamma \in (1, 4/3)$) attaining $\rho(y) \to \rho_0 > 0$ and $\omega(y) \to (4 - 3\gamma)/3$ as
$y \to 0^+$, with boundary values $\rho(0) = \rho_0$ and $\omega(0) = (4 - 3\gamma)/3$, then its
even reflection $\rho_{\mathrm{even}}(y) = \rho(|y|)$, $\omega_{\mathrm{even}}(y) = \omega(|y|)$
is real-analytic on $(-b, b)$ (hence at $y = 0$ and on $[0, b)$), and $(\rho, \omega)$ itself is
$C^\infty$ (`ContDiffOn ℝ ⊤`) and satisfies `IsClearedEulerPoissonSolOn γ (Set.Ico 0 b) ρ ω`. -/
theorem analyticAt_even_ext_zero_of_isEulerPoissonSolOn {γ b ρ₀ : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hb : 0 < b) (hρ₀ : 0 < ρ₀)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo 0 b) ρ ω)
    (hρ_lim : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (hω_lim : Tendsto ω (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3)))
    (hρ_zero : ρ 0 = ρ₀) (hω_zero : ω 0 = (4 - 3 * γ) / 3) :
    let ρ_ext : ℝ → ℝ := fun y ↦ if y < 0 then ρ (-y) else ρ y
    let ω_ext : ℝ → ℝ := fun y ↦ if y < 0 then ω (-y) else ω y
    AnalyticOnNhd ℝ ρ_ext (Set.Ioo (-b) b) ∧ AnalyticOnNhd ℝ ω_ext (Set.Ioo (-b) b) ∧
    AnalyticOnNhd ℝ ρ_ext (Set.Ico 0 b) ∧ AnalyticOnNhd ℝ ω_ext (Set.Ico 0 b) ∧
    ContDiffOn ℝ ⊤ ρ (Set.Ico 0 b) ∧ ContDiffOn ℝ ⊤ ω (Set.Ico 0 b) ∧
    IsClearedEulerPoissonSolOn γ (Set.Ico 0 b) ρ ω := by
  intro ρ_ext ω_ext
  obtain ⟨δ, hδ_pos, ρ_loc, ω_loc, hρ_loc_an, hω_loc_an, hρ_even, hω_even,
    hρ_loc0, hω_loc0, _, _, hsol_loc, hcleared_loc⟩ := exists_origin_analytic_sol hγ1 hγ2 hρ₀
  let m : ℝ := min b δ; have hm_pos : 0 < m := lt_min hb hδ_pos
  have hmono : ∀ {S T : Set ℝ} {r w : ℝ → ℝ}, IsEulerPoissonSolOn γ S r w → T ⊆ S →
      IsEulerPoissonSolOn γ T r w := fun hs hTS ↦ by
    rw [isEulerPoissonSolOn_def] at hs ⊢
    exact ⟨hs.1.mono hTS, hs.2.1.mono hTS, fun y hy ↦ by
      rcases hs.2.2 y (hTS hy) with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4.mono hTS, h5.mono hTS⟩⟩
  have hρ_lim' : Tendsto ρ_loc (𝓝[>] 0) (𝓝 ρ₀) := hρ_loc0 ▸
    (hρ_loc_an 0 ⟨by linarith, hδ_pos⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hω_lim' : Tendsto ω_loc (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3)) := hω_loc0 ▸
    (hω_loc_an 0 ⟨by linarith, hδ_pos⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨heq_ρ, heq_ω⟩ := eqOn_of_isEulerPoissonSolOn_tendsto_zero hγ1 hγ2 hm_pos hρ₀
    (hmono hsol fun y hy ↦ ⟨hy.1, hy.2.trans_le (min_le_left b δ)⟩)
    (hmono hsol_loc fun y hy ↦ ⟨hy.1, hy.2.trans_le (min_le_right b δ)⟩)
    hρ_lim hω_lim hρ_lim' hω_lim'
  obtain ⟨hρ_an_pos, hω_an_pos⟩ := analyticOnNhd_of_isEulerPoissonSolOn_isOpen isOpen_Ioo hsol
  obtain ⟨heq_ext_ρ, hρ_ext_an⟩ := analyticOnNhd_even_ext hm_pos hρ_an_pos
    (hρ_loc_an 0 ⟨by linarith, hδ_pos⟩) hρ_even (hρ_zero.trans hρ_loc0.symm) heq_ρ
  obtain ⟨heq_ext_ω, hω_ext_an⟩ := analyticOnNhd_even_ext hm_pos hω_an_pos
    (hω_loc_an 0 ⟨by linarith, hδ_pos⟩) hω_even (hω_zero.trans hω_loc0.symm) heq_ω
  have hIco_sub : Set.Ico 0 b ⊆ Set.Ioo (-b) b := fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have hEq_Ico_ρ : Set.EqOn ρ ρ_ext (Set.Ico 0 b) := fun y hy ↦ by simp [ρ_ext, not_lt.mpr hy.1]
  have hEq_Ico_ω : Set.EqOn ω ω_ext (Set.Ico 0 b) := fun y hy ↦ by simp [ω_ext, not_lt.mpr hy.1]
  have hρ_cd : ContDiffOn ℝ ⊤ ρ (Set.Ico 0 b) :=
    ((hρ_ext_an.mono hIco_sub).contDiffOn_of_completeSpace).congr hEq_Ico_ρ
  have hω_cd : ContDiffOn ℝ ⊤ ω (Set.Ico 0 b) :=
    ((hω_ext_an.mono hIco_sub).contDiffOn_of_completeSpace).congr hEq_Ico_ω
  refine ⟨hρ_ext_an, hω_ext_an, hρ_ext_an.mono hIco_sub, hω_ext_an.mono hIco_sub, hρ_cd, hω_cd,
    hρ_cd.of_le le_top, hω_cd.of_le le_top, fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · rcases hcleared_loc.2.2 0 ⟨by linarith, hδ_pos⟩ with ⟨_, dρ, dω, hdρ, hdω, h1, h2⟩
    have hIco_m : Set.Ico 0 m ∈ 𝓝[Set.Ico 0 b] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Set.Iio m, isOpen_Iio, hm_pos, fun t ht ↦ ⟨ht.2.1, ht.1⟩⟩
    refine ⟨hρ_zero.symm ▸ hρ₀, dρ, dω,
      (hdρ.hasDerivAt (Ioo_mem_nhds (by linarith) hδ_pos)).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hIco_m fun t ht ↦
          (hEq_Ico_ρ ⟨ht.1, ht.2.trans_le (min_le_left b δ)⟩).trans
            (heq_ext_ρ ⟨by linarith [ht.1], ht.2⟩)) (hρ_zero.trans hρ_loc0.symm),
      (hdω.hasDerivAt (Ioo_mem_nhds (by linarith) hδ_pos)).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hIco_m fun t ht ↦
          (hEq_Ico_ω ⟨ht.1, ht.2.trans_le (min_le_left b δ)⟩).trans
            (heq_ext_ω ⟨by linarith [ht.1], ht.2⟩)) (hω_zero.trans hω_loc0.symm),
      by rwa [hρ_zero, hω_zero, ← hρ_loc0, ← hω_loc0],
      by rwa [hρ_zero, hω_zero, ← hρ_loc0, ← hω_loc0]⟩
  · rcases hsol.to_cleared.2.2 y ⟨hy_pos, hy.2⟩ with ⟨hρpos, dρ, dω, hdρ, hdω, h1, h2⟩
    have hnhds := isOpen_Ioo.mem_nhds ⟨hy_pos, hy.2⟩
    exact ⟨hρpos, dρ, dω, (hdρ.hasDerivAt hnhds).hasDerivWithinAt,
      (hdω.hasDerivAt hnhds).hasDerivWithinAt, h1, h2⟩

/-- **Direct real-analyticity at the scaling origin for even solutions**:
if $(\rho, \omega)$ is already even across $y = 0$, satisfies `IsEulerPoissonSolOn γ (Set.Ioo 0 b)`,
and attains $\rho(y) \to \rho_0 > 0$ and $\omega(y) \to (4 - 3\gamma)/3$ as $y \to 0^+$ with
$\rho(0) = \rho_0$ and $\omega(0) = (4 - 3\gamma)/3$, then $\rho$ and $\omega$ themselves are
`AnalyticOnNhd ℝ` on $(-b, b)$ (in particular `AnalyticAt ℝ · 0` and
`AnalyticOnNhd ℝ · [0, b)`). -/
theorem analyticAt_zero_of_isEulerPoissonSolOn_tendsto_zero {γ b ρ₀ : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hb : 0 < b) (hρ₀ : 0 < ρ₀)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo 0 b) ρ ω)
    (hρ_lim : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (hω_lim : Tendsto ω (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3)))
    (hρ_zero : ρ 0 = ρ₀) (hω_zero : ω 0 = (4 - 3 * γ) / 3)
    (hρ_even : ∀ y ∈ Set.Ioo (-b) 0, ρ y = ρ (-y))
    (hω_even : ∀ y ∈ Set.Ioo (-b) 0, ω y = ω (-y)) :
    AnalyticOnNhd ℝ ρ (Set.Ioo (-b) b) ∧ AnalyticOnNhd ℝ ω (Set.Ioo (-b) b) ∧
    AnalyticAt ℝ ρ 0 ∧ AnalyticAt ℝ ω 0 := by
  have hmain := analyticAt_even_ext_zero_of_isEulerPoissonSolOn hγ1 hγ2 hb hρ₀ hsol
    hρ_lim hω_lim hρ_zero hω_zero
  have heq : ∀ {f : ℝ → ℝ}, (∀ y ∈ Set.Ioo (-b) 0, f y = f (-y)) →
      Set.EqOn (fun y ↦ if y < 0 then f (-y) else f y) f (Set.Ioo (-b) b) := fun hf y hy ↦ by
    dsimp only; split_ifs with hlt <;> [exact (hf y ⟨hy.1, hlt⟩).symm; rfl]
  have hρ_an := hmain.1.congr isOpen_Ioo (heq hρ_even)
  have hω_an := hmain.2.1.congr isOpen_Ioo (heq hω_even)
  exact ⟨hρ_an, hω_an, hρ_an 0 ⟨by linarith, hb⟩, hω_an 0 ⟨by linarith, hb⟩⟩

end OriginAnalyticity

/-! ### 5. Concrete Non-Vacuity Witness on the Friedman Solution -/

section Witnesses

/-- Concrete non-vacuity witness at $\gamma = 7/6$ on the explicit Friedman solution
$(\rho_F, \omega_F(7/6))$: verifies uniqueness from the scaling origin, two-sided real-analyticity
at $y = 0$, and $C^\infty$ cleared-solution regularity on $[0, y_F(7/6))$. -/
theorem witness_origin_analyticity_friedman :
    let γ : ℝ := 7 / 6; let b : ℝ := friedmanSonicPoint γ
    let ρF : ℝ → ℝ := fun _ ↦ friedmanRho; let ωF : ℝ → ℝ := fun _ ↦ friedmanOmega γ
    (∀ ρ ω : ℝ → ℝ, IsEulerPoissonSolOn γ (Set.Ioo 0 b) ρ ω →
      Tendsto ρ (𝓝[>] 0) (𝓝 friedmanRho) → Tendsto ω (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3)) →
      Set.EqOn ρ ρF (Set.Ioo 0 b) ∧ Set.EqOn ω ωF (Set.Ioo 0 b)) ∧
    AnalyticAt ℝ ρF 0 ∧ AnalyticAt ℝ ωF 0 ∧
    ContDiffOn ℝ ⊤ ρF (Set.Ico 0 b) ∧ IsClearedEulerPoissonSolOn γ (Set.Ico 0 b) ρF ωF := by
  intro γ b ρF ωF
  have hγ1 : 1 < γ := by norm_num [γ]
  have hγ2 : γ < 4 / 3 := by norm_num [γ]
  have hb : 0 < b := friedmanSonicPoint_pos hγ1 hγ2
  have hsol_F : IsEulerPoissonSolOn γ (Set.Ioo 0 b) ρF ωF :=
    witness_friedman_subsonic_not_sonic.2.1
  have hρF_lim : Tendsto ρF (𝓝[>] 0) (𝓝 friedmanRho) := tendsto_const_nhds
  have hωF_lim : Tendsto ωF (𝓝[>] 0) (𝓝 ((4 - 3 * γ) / 3)) := by simp [ωF, friedmanOmega_def]
  have han := analyticAt_zero_of_isEulerPoissonSolOn_tendsto_zero hγ1 hγ2 hb friedmanRho_pos
    hsol_F hρF_lim hωF_lim rfl (friedmanOmega_def γ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hext := analyticAt_even_ext_zero_of_isEulerPoissonSolOn hγ1 hγ2 hb friedmanRho_pos
    hsol_F hρF_lim hωF_lim rfl (friedmanOmega_def γ)
  exact ⟨fun _ _ hsol hρ hω ↦ eqOn_of_isEulerPoissonSolOn_tendsto_zero hγ1 hγ2 hb friedmanRho_pos
      hsol hsol_F hρ hω hρF_lim hωF_lim,
    han.2.2.1, han.2.2.2, hext.2.2.2.2.1, hext.2.2.2.2.2.2⟩

end Witnesses

end Papers.arxiv_2107_12056
