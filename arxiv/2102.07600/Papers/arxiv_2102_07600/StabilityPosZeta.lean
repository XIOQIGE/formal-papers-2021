module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07600.StabilityPosZetaBootstrap
import Papers.arxiv_2102_07600.Continuation

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Orbital Asymptotic Stability and Finite-Time Blow-Up for `ζ > 0`

Repaired Theorem 4.3 (orbital asymptotic stability of the two-parameter family of
piecewise-constant stretched motions when `ζ > 0`, together with maximal existence up to
`T(ζ) = (N₁ - τ) / ζ`, in both pointwise and `sSup` forms), finite-time inextensibility
(`σ(t) → ∞`) and tension blow-up (`N(s, t) → ∞` as `t → T(ζ)⁻`), and a concrete witness with
`0 < B < ε`. Counterexamples demonstrating each repair against the printed Theorem 4.3 live in
`Papers/arxiv_2102_07600/StabilityPosZetaErrata.lean`.

## Main declarations

- `Papers.arxiv_2102_07600.posZeta_asymptotic_stability`,
  `Papers.arxiv_2102_07600.posZeta_asymptotic_stability_sSup`: repaired Theorem 4.3 establishing
  `T_+ = T(ζ)`, asymptotic shock speed `σ₁_inf`, and sharp `(T(ζ) - t)` decay/growth bounds in
  pointwise and `sSup` forms.
- `Papers.arxiv_2102_07600.posZeta_shock_front_blowup`,
  `Papers.arxiv_2102_07600.posZeta_tension_blowup`: finite-time full inextensibility and
  tension blow-up corollaries as `t → T(ζ)⁻`.
- `Papers.arxiv_2102_07600.posZeta_asymptotic_stability_nonvacuous`: concrete non-vacuity
  witness on `StringParams.examplePosZeta` with strictly positive perturbation `0 < B < ε`.

## Source correspondence

- Repaired Theorem 4.3 and bootstrap proof:
  `LongMotionSLStrings2.tex`, Section 4.2, Theorem 4.3
  (`t:asymptotic_stability_poszeta`, `eq:pertubation_g02`,
  `eq:asymptotic2`, `eq:data_pert`–`eq:chi_pert_Tzeta`).
- Finite-time full inextensibility and tension blow-up: Abstract and Section 1.

## Formalization Notes

- In Theorem 4.3 (`t:asymptotic_stability_poszeta`; see also
  `Papers/arxiv_2102_07600/StabilityPosZetaErrata.lean`):
  (a) `ε₀` and `C` must depend on `r > 0`;
  (b) the perturbation norm `B` must subtract `ζ (s - σ₀) + σ₁ (N₁ - τ)` from `χ₁(s)` and `ζ`
  from `χ₁'(s)`, and require boundedness of the weighted pointwise expression on `[σ₀, ∞)`;
  (c) the inextensible-segment reference tension must include the leading `ζ t + τ` term
  matching `eq:solutions_g0`;
  (d) the mixed derivative bound must subtract `ζ` from `χ_{st}(s, t)`, since `χ_{st}(s, t) → ζ`
  as `s → ∞` and equals `ζ > 0` even on the unperturbed piecewise-constant solution (`B = 0`).
-/

namespace Papers.arxiv_2102_07600

open Filter Set Topology

public section

private noncomputable def pzTheta (σ₁ : ℝ) : ℝ := min (1 / 2) ((σ₁ - 1) / (8 * (σ₁ + 1)))

private noncomputable def pzEps0 (p : StringParams) (σ₀ σ₁ r : ℝ) : ℝ :=
  min (min ((σ₁ - 1) * (p.N₁ - p.τ) / 2) ((1 / 2) * (r + 1) * (p.N₁ - p.τ) * σ₀ ^ (r + 1)))
    (min (min (r / (2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r))
        (pzM0 p σ₀ σ₁ / (((3 * σ₁ - 1) / 2) * p.blowupTime ^ 2 *
          (2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r))))
      (min (min (pzTheta σ₁ / (pzC2 p σ₀ σ₁ r * (p.blowupTime ^ (1 + r) + p.blowupTime ^ r)))
          ((r + 1) * pzM0 p σ₀ σ₁ ^ (1 + r) * (p.τ - p.η) / (4 * p.blowupTime ^ (1 + r))))
        (1 / (pzC2 p σ₀ σ₁ r * p.blowupTime ^ (1 + r) + 1))))

private noncomputable def pzC (p : StringParams) (σ₀ σ₁ r : ℝ) : ℝ :=
  max (1 / (p.N₁ - p.τ))
    (max (1 + (1 + p.blowupTime ^ 2 / pzM0 p σ₀ σ₁) ^ (r + 2))
      (max (4 / ((r + 1) * pzM0 p σ₀ σ₁ ^ (1 + r)))
        (max (pzC0 p σ₀ σ₁ r) (6 * pzC2 p σ₀ σ₁ r * p.blowupTime + 3 * pzC2 p σ₀ σ₁ r))))

private theorem pzTheta_pos {σ₁ : ℝ} (hσ₁ : 1 < σ₁) : 0 < pzTheta σ₁ :=
  lt_min (by norm_num) (div_pos (by linarith only [hσ₁]) (by linarith only [hσ₁]))

private theorem pzEps0_pos {p : StringParams} (hζ : 0 < p.ζ) {σ₀ σ₁ r : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) : 0 < pzEps0 p σ₀ σ₁ r := by
  have hNτ := sub_pos.mpr p.hτ_lt_N₁; have hητ := sub_pos.mpr p.hη_lt_τ
  have hTζ := p.blowupTime_pos hζ; have hm₀ := pzM0_pos hζ hσ₀ hσ₁
  have hC₂ := pzC2_pos hζ hσ₀ hσ₁ hr; have hC₀ := pzC0_pos hζ σ₁ hσ₀ hr
  have hθ := pzTheta_pos hσ₁; have hσ₁_sub : 0 < σ₁ - 1 := sub_pos.mpr hσ₁
  have h3σ : (0 : ℝ) < (3 * σ₁ - 1) / 2 := by linarith only [hσ₁]
  dsimp only [pzEps0]; exact lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (div_pos hm₀ (by positivity)))
      (lt_min (lt_min (div_pos hθ (by positivity)) (div_pos (by positivity) (by positivity)))
        (by positivity)))

private theorem pzC_pos {p : StringParams} {σ₀ σ₁ r : ℝ} : 0 < pzC p σ₀ σ₁ r :=
  lt_of_lt_of_le (div_pos one_pos (sub_pos.mpr p.hτ_lt_N₁)) (le_max_left _ _)

private theorem posZeta_maximal_time_eq {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ σ₁ σ₁_inf r : ℝ} {T_plus : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hζ : 0 < p.ζ) (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r)
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀)
    (hmax : IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ)
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (hσ₁_inf_min : (σ₁ + 1) / 2 ≤ σ₁_inf)
    (hχ₁_tail : ∀ x ∈ Set.Ici σ₀, |χ₁ x - pzVelRef p σ₀ σ₁_inf x| ≤
      (posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r / (r + 1)) * x ^ (-r - 1))
    (hB_θ : pzC2 p σ₀ σ₁ r * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r *
      (p.blowupTime ^ (1 + r) + p.blowupTime ^ r) ≤ pzTheta σ₁)
    (hB_eta : posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r ≤
      (r + 1) * pzM0 p σ₀ σ₁ ^ (1 + r) * (p.τ - p.η) / (4 * p.blowupTime ^ (1 + r)))
    (hboot_all : ∀ T' : ℝ, 0 < T' → (T' : WithTop ℝ) < T_plus → ∀ t ∈ Set.Icc 0 T',
      pzM0 p σ₀ σ₁ ≤ (p.blowupTime - t) * (σ t - t) ∧
      σ t ≤ σ₀ + (((3 * σ₁ - 1) / 2) * p.blowupTime / (p.blowupTime - t)) *
        (t + p.blowupTime * Real.exp 1)) :
    T_plus = p.finalTime := by
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB := posZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hNτ := sub_pos.mpr p.hτ_lt_N₁; have hTζ := p.blowupTime_pos hζ
  have hm₀ := pzM0_pos hζ hσ₀ hσ₁; have hm₀_pow := Real.rpow_pos_of_pos hm₀ (1 + r)
  have hC₂ := pzC2_pos hζ hσ₀ hσ₁ hr; have h3σ : (0 : ℝ) < (3 * σ₁ - 1) / 2 := by linarith
  apply le_antisymm hmax.le_finalTime; by_contra hlt; push Not at hlt
  rw [p.finalTime_of_ζ_pos hζ] at hlt
  cases T_plus with
  | top => exact not_lt_of_ge (le_top : (p.blowupTime : WithTop ℝ) ≤ ⊤) hlt
  | coe Tr =>
    have hTr_pos := WithTop.coe_pos.mp hmax.isShockSolutionOnIco.pos
    have hTr_lt := WithTop.coe_lt_coe.mp hlt; have hdt_Tr : 0 < p.blowupTime - Tr := by linarith
    have hbdd : BddAbove (σ '' Set.Ico 0 Tr) := by
      refine ⟨σ₀ + (((3 * σ₁ - 1) / 2) * p.blowupTime / (p.blowupTime - Tr)) *
          (Tr + p.blowupTime * Real.exp 1), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have hle := (hboot_all (max t (Tr / 2)) (lt_of_lt_of_le (half_pos hTr_pos) (le_max_right _ _))
        (WithTop.coe_lt_coe.mpr (max_lt ht.2 (half_lt_self hTr_pos))) t ⟨ht.1, le_max_left _ _⟩).2
      have hmul := mul_le_mul (div_le_div_of_nonneg_left (mul_nonneg h3σ.le hTζ.le) hdt_Tr
          (by linarith only [ht.2] : p.blowupTime - Tr ≤ p.blowupTime - t))
        (by linarith only [ht.2] : t + p.blowupTime * Real.exp 1 ≤ Tr + p.blowupTime * Real.exp 1)
        (add_nonneg ht.1 (mul_nonneg hTζ.le (Real.exp_pos 1).le)) (by positivity)
      linarith only [hle, hmul]
    have hlim := tendsto_σ_nhdsLT_sSup hmax.isShockSolutionOnIco hbdd
    set σ_Tr : ℝ := sSup (σ '' Set.Ico 0 Tr)
    have hm₀_Tr : pzM0 p σ₀ σ₁ ≤ (p.blowupTime - Tr) * (σ_Tr - Tr) := by
      refine ge_of_tendsto ((tendsto_const_nhds.sub continuousWithinAt_id.tendsto).mul
        (hlim.sub continuousWithinAt_id.tendsto)) ?_
      filter_upwards [Ioo_mem_nhdsLT hTr_pos] with t ht
      exact (hboot_all t ht.1 (WithTop.coe_lt_coe.mpr ht.2) t ⟨ht.1.le, le_rfl⟩).1
    have hσ_Tr_sub : σ₀ ≤ σ_Tr - Tr := by
      refine ge_of_tendsto (hlim.sub continuousWithinAt_id.tendsto) ?_
      filter_upwards [Ioo_mem_nhdsLT hTr_pos] with t ht
      exact hmax.isShockSolutionOnIco.σ_sub_t_ge ht.1.le (WithTop.coe_lt_coe.mpr ht.2)
    have herr_all := fun s (hs : s ∈ Set.Ici σ_Tr) ↦ barChi_rel_errors_at hζ hσ₀ hσ₁ hr
      hdata.hχ₀_smooth hdata.hχ₁_smooth hdata.hχ₀'_lim hBdd hσ₁_inf_min hχ₁_tail hTr_pos.le
      hTr_lt (hσ_Tr_sub.trans (sub_le_sub_right hs Tr))
      (hm₀_Tr.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hs Tr) hdt_Tr.le))
    have hdt_r := Real.rpow_le_rpow hdt_Tr.le
      (by linarith only [hTr_pos] : p.blowupTime - Tr ≤ p.blowupTime) hr.le
    have hdt_1r := Real.rpow_le_rpow hdt_Tr.le
      (by linarith only [hTr_pos] : p.blowupTime - Tr ≤ p.blowupTime)
      (by linarith only [hr] : 0 ≤ 1 + r)
    have hθ_1 : pzC2 p σ₀ σ₁ r * B * p.blowupTime ^ (1 + r) ≤ pzTheta σ₁ :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hTζ.le r))
        (mul_nonneg hC₂.le hB)).trans hB_θ
    have hθ_2 : pzC2 p σ₀ σ₁ r * B * p.blowupTime ^ r ≤ pzTheta σ₁ :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hTζ.le (1 + r)))
        (mul_nonneg hC₂.le hB)).trans hB_θ
    let b₀ := pzDenRef p Tr
    have hb₀_pos : 0 < b₀ := by
      dsimp only [b₀]; rw [pzDenRef_def, sub_ζ_mul_add_τ_eq p hζ Tr]; exact mul_pos hζ hdt_Tr
    have hb_err_all : ∀ s ∈ Set.Ici σ_Tr,
        |(p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, Tr) (1, 0)) / b₀ - 1| ≤ pzTheta σ₁ :=
      fun s hs ↦ (herr_all s hs).2.1.trans
        ((mul_le_mul_of_nonneg_left hdt_r (mul_nonneg hC₂.le hB)).trans hθ_2)
    have hbounds_T : ∀ s ∈ Set.Ici σ_Tr, p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, Tr) (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, Tr) (1, 0) < p.N₁ := fun s hs ↦ by
      have hb_pos : 0 < p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, Tr) (1, 0) := by
        have hle := (le_div_iff₀ hb₀_pos).mp (by
          linarith only [(abs_le.mp ((hb_err_all s hs).trans (min_le_left _ _))).1] :
            (1 / 2 : ℝ) ≤ (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, Tr) (1, 0)) / b₀)
        linarith only [hle, hb₀_pos]
      have h2 : (2 * B / (r + 1)) * ((pzM0 p σ₀ σ₁ ^ (1 + r))⁻¹ * p.blowupTime ^ (1 + r)) ≤
          (p.τ - p.η) / 2 := by
        have hdiv := (le_div_iff₀ (by positivity : 0 < 4 * p.blowupTime ^ (1 + r))).mp hB_eta
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
          show ((2 * B / (r + 1)) * ((pzM0 p σ₀ σ₁ ^ (1 + r))⁻¹ * p.blowupTime ^ (1 + r))) * 2 =
            (B * (4 * p.blowupTime ^ (1 + r))) / ((r + 1) * pzM0 p σ₀ σ₁ ^ (1 + r)) by
            field_simp [(by linarith only [hr] : r + 1 ≠ 0), hm₀_pow.ne']; ring,
          div_le_iff₀ (by positivity : 0 < (r + 1) * pzM0 p σ₀ σ₁ ^ (1 + r))]
        linarith only [hdiv]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdt_1r
        (inv_nonneg.mpr hm₀_pow.le)) (by positivity : 0 ≤ 2 * B / (r + 1))
      have herr := (herr_all s hs).2.2.trans (h1.trans h2)
      exact ⟨by linarith only [(abs_le.mp herr).1, p.hη_lt_τ, mul_nonneg hζ.le hTr_pos.le],
        by linarith only [hb_pos]⟩
    have hspeed_T : 1 < fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_Tr, Tr) (0, 1) /
        (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_Tr, Tr) (1, 0)) := by
      let a := fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_Tr, Tr) (0, 1); let a₀ := pzVelRef p σ₀ σ₁_inf σ_Tr
      let b := p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_Tr, Tr) (1, 0)
      have ha₀_lb : ((σ₁ + 1) / 2) * (p.N₁ - p.τ) ≤ a₀ := by
        have h1 := mul_nonneg hζ.le (sub_nonneg.mpr (by linarith : σ₀ ≤ σ_Tr))
        have h2 := mul_le_mul_of_nonneg_right hσ₁_inf_min hNτ.le
        dsimp only [a₀]; rw [pzVelRef_def]; linarith only [h1, h2]
      have ha₀_pos : 0 < a₀ := (mul_pos (by linarith only [hσ₁]) hNτ).trans_le ha₀_lb
      have ha_err : |a / a₀ - 1| ≤ pzTheta σ₁ := (herr_all σ_Tr Set.self_mem_Ici).1.trans
        ((mul_le_mul_of_nonneg_left hdt_1r (mul_nonneg hC₂.le hB)).trans hθ_1)
      have ha_lb := (le_div_iff₀ ha₀_pos).mp
        (by linarith only [(abs_le.mp ha_err).1] : 1 - pzTheta σ₁ ≤ a / a₀)
      have hb_ub := (div_le_iff₀ hb₀_pos).mp
        (by linarith only [(abs_le.mp (hb_err_all σ_Tr Set.self_mem_Ici)).2] :
          b / b₀ ≤ 1 + pzTheta σ₁)
      have hθ_ineq : 1 + pzTheta σ₁ < (1 - pzTheta σ₁) * ((σ₁ + 1) / 2) := by
        have hθ_le : pzTheta σ₁ ≤ (σ₁ - 1) / (8 * (σ₁ + 1)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hθ_le (by linarith only [hσ₁] : 0 ≤ σ₁ + 3)
        have hbound := mul_lt_mul_of_pos_left ((div_lt_one (by linarith only [hσ₁])).mpr
          (by linarith only [hσ₁]) : (σ₁ + 3) / (8 * (σ₁ + 1)) < 1) (sub_pos.mpr hσ₁)
        linarith only [hmul, hbound, show 2 * ((1 - pzTheta σ₁) * ((σ₁ + 1) / 2) -
          (1 + pzTheta σ₁)) = (σ₁ - 1) - pzTheta σ₁ * (σ₁ + 3) by ring,
          show ((σ₁ - 1) / (8 * (σ₁ + 1))) * (σ₁ + 3) =
          (σ₁ - 1) * ((σ₁ + 3) / (8 * (σ₁ + 1))) by ring]
      have hb₀_le : b₀ ≤ p.N₁ - p.τ := by
        dsimp only [b₀]; rw [pzDenRef_def]; linarith only [mul_nonneg hζ.le hTr_pos.le]
      have h1 := mul_le_mul_of_nonneg_left hb₀_le
        (by linarith only [pzTheta_pos hσ₁] : 0 ≤ 1 + pzTheta σ₁)
      have h2 := mul_lt_mul_of_pos_right hθ_ineq hNτ
      have hθ_half : pzTheta σ₁ ≤ 1 / 2 := min_le_left _ _
      have h3 := mul_le_mul_of_nonneg_left ha₀_lb (by linarith only [hθ_half] : 0 ≤ 1 - pzTheta σ₁)
      rw [one_lt_div (sub_pos.mpr (hbounds_T σ_Tr Set.self_mem_Ici).2)]; change b < a
      linarith only [hb_ub, ha_lb, h1, h2, h3, show (1 - pzTheta σ₁) *
        (((σ₁ + 1) / 2) * (p.N₁ - p.τ)) = (1 - pzTheta σ₁) * ((σ₁ + 1) / 2) * (p.N₁ - p.τ) by ring]
    obtain ⟨_, hT_bar_gt, _, _, _, hsol', _, _, _, _⟩ := continuation_criterion_of_bddAbove hdata
      (by rw [p.finalTime_of_ζ_pos hζ, WithTop.coe_lt_coe]; exact hTr_lt)
      hmax.isShockSolutionOnIco hbdd hbounds_T hspeed_T
    have hle_max := hmax.le_of_isShockSolutionOnIco hsol'.toIco
    rw [WithTop.coe_le_coe] at hle_max; linarith only [hle_max, hT_bar_gt]

private theorem posZeta_inext_tension_bound {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ σ₁ σ₁_inf r T' t s C : ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hζ : 0 < p.ζ) (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r)
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T' χ N σ)
    (hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀))
    (ht : t ∈ Set.Icc 0 T') (ht_lt : t < p.blowupTime) (hs : s ∈ Set.Ico 0 (σ t))
    (hσ₁_inf_gt : 1 < σ₁_inf)
    (hu_err : |fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1) / pzVelRef p σ₀ σ₁_inf (σ t) - 1| ≤
      pzC2 p σ₀ σ₁ r * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * (p.blowupTime - t) ^ (1 + r))
    (hv_err : |(p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0)) / pzDenRef p t - 1| ≤
      pzC2 p σ₀ σ₁ r * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * (p.blowupTime - t) ^ r)
    (hB_half : pzC2 p σ₀ σ₁ r * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * p.blowupTime ^ r ≤ 1 / 2)
    (hB_u1 : pzC2 p σ₀ σ₁ r * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * p.blowupTime ^ (1 + r) ≤ 1)
    (hK4_le : 6 * pzC2 p σ₀ σ₁ r * p.blowupTime + 3 * pzC2 p σ₀ σ₁ r ≤ C) :
    |N (s, t) * (pzNRef p σ₀ σ₁_inf (σ t) t)⁻¹ - 1| ≤
      C * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * (p.blowupTime - t) ^ r := by
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB := posZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hNτ := sub_pos.mpr p.hτ_lt_N₁; have hC₂ := pzC2_pos hζ hσ₀ hσ₁ hr
  have hdt_pos : 0 < p.blowupTime - t := by linarith only [ht_lt]
  have hq' : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 T') := mem_extensibleRegion.mpr ⟨ht, le_rfl⟩
  have hN_in := hsol.hN_inext t ht s hs
  rw [hsol.hN_eq (σ t, t) hq', hsol.partialS_eq_barChi hq', hsol.σ_deriv_eq_barChi ht] at hN_in
  let n_plus := fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (1, 0)
  let a := fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ t, t) (0, 1); let b := p.N₁ - n_plus
  let a₀ := pzVelRef p σ₀ σ₁_inf (σ t); let b₀ := pzDenRef p t
  let N_ref := pzNRef p σ₀ σ₁_inf (σ t) t
  have hb_pos : 0 < b := by
    have hlt := (hsol.hN_bounds (σ t, t) hq').2
    rw [hsol.hN_eq (σ t, t) hq', hsol.partialS_eq_barChi hq'] at hlt; exact sub_pos.mpr hlt
  have hb₀_pos : 0 < b₀ := by
    dsimp only [b₀]; rw [pzDenRef_def, sub_ζ_mul_add_τ_eq p hζ t]; exact mul_pos hζ hdt_pos
  have hb₀_le : b₀ ≤ p.N₁ - p.τ := by
    dsimp only [b₀]; rw [pzDenRef_def]; linarith only [mul_nonneg hζ.le ht.1]
  have ha₀_lb : p.N₁ - p.τ < a₀ := by
    have h1 := mul_nonneg hζ.le (sub_nonneg.mpr (hsol.hσ_ge t ht))
    have h2 := (lt_mul_iff_one_lt_left hNτ).mpr hσ₁_inf_gt
    dsimp only [a₀]; rw [pzVelRef_def]; linarith only [h1, h2]
  have ha₀_pos := hNτ.trans ha₀_lb
  have hNref_gt_sq : a₀ ^ 2 / b₀ < N_ref := by
    dsimp only [N_ref]; rw [pzNRef_def]; linarith only [mul_nonneg hζ.le ht.1, p.hη_pos, p.hη_lt_τ]
  have hb₀_lt_Nref : b₀ < N_ref := by
    have hlt := hb₀_le.trans_lt ha₀_lb
    have hsq : b₀ * b₀ < a₀ ^ 2 := by
      rw [sq]
      exact (mul_lt_mul_of_pos_left hlt hb₀_pos).trans (mul_lt_mul_of_pos_right hlt ha₀_pos)
    exact ((lt_div_iff₀ hb₀_pos).mpr hsq).trans hNref_gt_sq
  have hNref_pos := hb₀_pos.trans hb₀_lt_Nref; let u := a / a₀ - 1; let v := b / b₀ - 1
  have hdt_r := Real.rpow_le_rpow hdt_pos.le
    (by linarith only [ht.1] : p.blowupTime - t ≤ p.blowupTime) hr.le
  have hdt_1r := Real.rpow_le_rpow hdt_pos.le
    (by linarith only [ht.1] : p.blowupTime - t ≤ p.blowupTime) (by linarith only [hr] : 0 ≤ 1 + r)
  have hv_half : |v| ≤ 1 / 2 :=
    hv_err.trans ((mul_le_mul_of_nonneg_left hdt_r (mul_nonneg hC₂.le hB)).trans hB_half)
  have hu_le1 : |u| ≤ 1 :=
    hu_err.trans ((mul_le_mul_of_nonneg_left hdt_1r (mul_nonneg hC₂.le hB)).trans hB_u1)
  have h1v_lb : (1 / 2 : ℝ) ≤ 1 + v := by linarith only [(abs_le.mp hv_half).1]
  have hdiff_id : N (s, t) - N_ref =
      -b₀ * v + (a₀ ^ 2 / b₀) * ((2 * u + u ^ 2 - v) / (1 + v)) := by
    have hN_eq_ab : N (s, t) = n_plus + a ^ 2 / b := by
      rw [hN_in]; dsimp only [n_plus, a, b]; field_simp [hb_pos.ne']
    have hn : n_plus - (p.ζ * t + p.τ) = -b₀ * v := by
      rw [show n_plus - (p.ζ * t + p.τ) = -(b - b₀) by dsimp only [b, b₀]; rw [pzDenRef_def]; ring,
        show -b₀ * v = -(b₀ * (b / b₀ - 1)) by dsimp only [v]; ring]; field_simp [hb₀_pos.ne']
    have ha_sq : a ^ 2 / b - a₀ ^ 2 / b₀ = (a₀ ^ 2 / b₀) * ((2 * u + u ^ 2 - v) / (1 + v)) := by
      have ha_eq : a = a₀ * (1 + u) := by dsimp only [u]; field_simp [ha₀_pos.ne']; ring
      have hb_eq : b = b₀ * (1 + v) := by dsimp only [v]; field_simp [hb₀_pos.ne']; ring
      rw [ha_eq, hb_eq]; field_simp [ha₀_pos.ne', hb₀_pos.ne',
        (by linarith only [h1v_lb] : 1 + v ≠ 0)]; ring
    have hNref_eq : N_ref = p.ζ * t + p.τ + a₀ ^ 2 / b₀ := rfl
    linarith only [hN_eq_ab, hNref_eq, hn, ha_sq]
  have hfrac_bound : |(2 * u + u ^ 2 - v) / (1 + v)| ≤ 6 * |u| + 2 * |v| := by
    rw [abs_div, abs_of_pos (by linarith only [h1v_lb] : 0 < 1 + v)]
    have husq : u ^ 2 ≤ |u| := by
      rw [← sq_abs, sq]; exact mul_le_of_le_one_left (abs_nonneg u) hu_le1
    have t2 := abs_add_le (2 * u) (u ^ 2); rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg u)] at t2
    have hnum : |2 * u + u ^ 2 - v| ≤ 3 * |u| + |v| := by
      linarith only [t2, abs_sub (2 * u + u ^ 2) v, husq]
    linarith only [(div_le_div_of_nonneg_right hnum (by linarith only [h1v_lb] : 0 ≤ 1 + v)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) h1v_lb)]
  have hdiff_abs : |N (s, t) - N_ref| ≤ N_ref * (6 * |u| + 3 * |v|) := by
    rw [hdiff_id]
    have t1 := abs_add_le (-b₀ * v) ((a₀ ^ 2 / b₀) * ((2 * u + u ^ 2 - v) / (1 + v)))
    rw [abs_mul, abs_neg, abs_of_pos hb₀_pos, abs_mul,
      abs_of_pos (div_pos (sq_pos_of_pos ha₀_pos) hb₀_pos)] at t1
    have h1 := mul_le_mul_of_nonneg_right hb₀_lt_Nref.le (abs_nonneg v)
    have h2 := (mul_le_mul_of_nonneg_left hfrac_bound
      (div_pos (sq_pos_of_pos ha₀_pos) hb₀_pos).le).trans
      (mul_le_mul_of_nonneg_right hNref_gt_sq.le (by positivity))
    linarith only [t1, h1, h2]
  have hu_to_r : |u| ≤ pzC2 p σ₀ σ₁ r * p.blowupTime * B * (p.blowupTime - t) ^ r := by
    linarith only [hu_err, mul_le_mul_of_nonneg_left (pz_rpow_one_add (r := r) ht.1 ht_lt)
      (mul_nonneg hC₂.le hB), show pzC2 p σ₀ σ₁ r * B * (p.blowupTime * (p.blowupTime - t) ^ r) =
      pzC2 p σ₀ σ₁ r * p.blowupTime * B * (p.blowupTime - t) ^ r by ring]
  have hC_bd : 6 * |u| + 3 * |v| ≤ C * B * (p.blowupTime - t) ^ r := by
    linarith only [hu_to_r, hv_err,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK4_le hB)
        (Real.rpow_nonneg hdt_pos.le r)]
  rw [show N (s, t) * N_ref⁻¹ - 1 = (N (s, t) - N_ref) / N_ref by field_simp [hNref_pos.ne'],
    abs_div, abs_of_pos hNref_pos, div_le_iff₀ hNref_pos, mul_comm _ N_ref]
  exact hdiff_abs.trans (mul_le_mul_of_nonneg_left hC_bd hNref_pos.le)

private def pzAsympAt (p : StringParams) (χ₀ χ₁ : ℝ → ℝ) (σ₀ σ₁ σ₁_inf r C : ℝ)
    (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ) (t : ℝ) : Prop :=
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  let E := extensibleRegion σ (Set.Ico 0 p.blowupTime)
  (∀ s ∈ Set.Ici (σ t), s ^ (r + 2) *
    (|partialS E (partialS E χ) (s, t)| + |partialT E (partialS E χ) (s, t) - p.ζ|) ≤ C * B) ∧
  (∀ s ∈ Set.Ici (σ t), |partialS E χ (s, t) - (p.ζ * t + p.τ)| +
    |partialT E χ (s, t) - (p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ))| ≤
    C * B * (p.blowupTime - t) ^ (1 + r)) ∧
  |derivWithin σ (Set.Ico 0 p.blowupTime) t *
    ((p.ζ * (σ t - σ₀) + σ₁_inf * (p.N₁ - p.τ)) / (p.N₁ - (p.ζ * t + p.τ)))⁻¹ - 1| ≤
    C * B * (p.blowupTime - t) ^ r ∧
  (∀ s ∈ Set.Ico 0 (σ t), |N (s, t) * (p.ζ * t + p.τ +
    (p.ζ * (σ t - σ₀) + σ₁_inf * (p.N₁ - p.τ)) ^ 2 / (p.N₁ - (p.ζ * t + p.τ)))⁻¹ - 1| ≤
    C * B * (p.blowupTime - t) ^ r)

private theorem posZeta_stability_core (p : StringParams) (hζ : 0 < p.ζ)
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) :
    ∃ ε₀ > 0, ∃ C > 0, ∃ m₀ > 0, ∀ ε : ℝ, ε < ε₀ →
      ∀ (χ₀ χ₁ N₀ : ℝ → ℝ), IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ →
        BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) →
        posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε →
        ∀ (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
          IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ →
          T_plus = p.finalTime ∧ ∃ σ₁_inf : ℝ, 1 < σ₁_inf ∧ |σ₁_inf / σ₁ - 1| ≤ C * ε ∧
            ∀ t ∈ Set.Ico 0 p.blowupTime,
              m₀ ≤ (p.blowupTime - t) * (σ t - t) ∧
                pzAsympAt p χ₀ χ₁ σ₀ σ₁ σ₁_inf r C χ N σ t := by
  have hNτ := sub_pos.mpr p.hτ_lt_N₁; have hTζ := p.blowupTime_pos hζ
  have hm₀ := pzM0_pos hζ hσ₀ hσ₁; have hm₀_pow : 0 < pzM0 p σ₀ σ₁ ^ (1 + r) := by positivity
  have hC₂ := pzC2_pos hζ hσ₀ hσ₁ hr; have hC₀ := pzC0_pos hζ σ₁ hσ₀ hr
  refine ⟨pzEps0 p σ₀ σ₁ r, pzEps0_pos hζ hσ₀ hσ₁ hr, pzC p σ₀ σ₁ r, pzC_pos,
    pzM0 p σ₀ σ₁, hm₀, fun ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax ↦ ?_⟩
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  have hB := posZetaPerturbation_nonneg p χ₀ χ₁ hσ₀.le σ₁ r hBdd
  have hB_le : B ≤ pzEps0 p σ₀ σ₁ r := (hB_lt.trans hε).le
  simp only [pzEps0, le_min_iff] at hB_le; have hε_pos : 0 < ε := hB.trans_lt hB_lt
  obtain ⟨σ₁_inf, hσ₁_diff, hχ₁_tail⟩ := exists_chi1_asymptotic_speed hσ₀ hr hdata.hχ₁_smooth hBdd
  have hσ₁_inf_bd : |σ₁_inf - σ₁| ≤ (σ₁ - 1) / 2 :=
    hσ₁_diff.trans ((div_le_iff₀ hNτ).mpr (by linarith only [hB_le.1.1]))
  have hσ₁_inf_min : (σ₁ + 1) / 2 ≤ σ₁_inf := by linarith only [(abs_le.mp hσ₁_inf_bd).1]
  have hσ₁_inf_max : σ₁_inf ≤ (3 * σ₁ - 1) / 2 := by linarith only [(abs_le.mp hσ₁_inf_bd).2]
  have hσ₁_inf_gt : 1 < σ₁_inf := by linarith only [hσ₁, hσ₁_inf_min]
  have hB_g : (2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r) * B ≤ 1 := by
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r)).mp
      hB_le.2.1.1
    rw [div_mul_eq_mul_div, div_le_one hr]; linarith only [h2]
  have hB_m₀ : ((3 * σ₁ - 1) / 2) * p.blowupTime ^ 2 *
      ((2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r) * B) ≤ pzM0 p σ₀ σ₁ := by
    have h3σ : (0 : ℝ) < (3 * σ₁ - 1) / 2 := by linarith only [hσ₁]
    linarith only [(le_div_iff₀ (by positivity : 0 < ((3 * σ₁ - 1) / 2) * p.blowupTime ^ 2 *
      (2 * pzC0 p σ₀ σ₁ r * p.blowupTime ^ r / r))).mp hB_le.2.1.2]
  have hB_θ : pzC2 p σ₀ σ₁ r * B * (p.blowupTime ^ (1 + r) + p.blowupTime ^ r) ≤ pzTheta σ₁ := by
    linarith only [(le_div_iff₀ (by positivity :
      0 < pzC2 p σ₀ σ₁ r * (p.blowupTime ^ (1 + r) + p.blowupTime ^ r))).mp hB_le.2.2.1.1]
  have hB_half : pzC2 p σ₀ σ₁ r * B * p.blowupTime ^ r ≤ 1 / 2 :=
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hTζ.le (1 + r)))
      (mul_nonneg hC₂.le hB)).trans hB_θ).trans (min_le_left _ _)
  have hB_u1 : pzC2 p σ₀ σ₁ r * B * p.blowupTime ^ (1 + r) ≤ 1 := by
    have h2 := (le_div_iff₀ (by positivity : 0 < pzC2 p σ₀ σ₁ r * p.blowupTime ^ (1 + r) + 1)).mp
      hB_le.2.2.2
    linarith only [hB, h2]
  have hboot_all : ∀ T' : ℝ, 0 < T' → (T' : WithTop ℝ) < T_plus →
      ∀ t ∈ Set.Icc 0 T', pzBootProp p χ₀ χ₁ σ₀ σ₁ σ₁_inf r σ (Set.Icc 0 T') t :=
    fun T' hT'0 hT'_lt ↦ posZeta_bootstrap_on_Icc hζ hσ₀ hσ₁ hr hT'0
      ((p.lt_finalTime_iff_of_ζ_pos hζ T').mp (hT'_lt.trans_le hmax.le_finalTime))
      hdata (hmax.isShockSolutionOnIco.on_Icc hT'0 hT'_lt) hBdd hσ₁_inf_min hσ₁_inf_max hχ₁_tail
      hB_le.1.2 hB_g hB_m₀ hB_half
  have hT_eq : T_plus = p.finalTime :=
    posZeta_maximal_time_eq hζ hσ₀ hσ₁ hr hdata hmax hBdd hσ₁_inf_min hχ₁_tail hB_θ hB_le.2.2.1.2
      fun T' hT'0 hT'_lt t ht ↦ let hb := hboot_all T' hT'0 hT'_lt t ht; ⟨hb.1, hb.2.1⟩
  have hico : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ (p.blowupTime : WithTop ℝ) χ N σ := by
    have h := hmax.isShockSolutionOnIco; rwa [hT_eq, p.finalTime_of_ζ_pos hζ] at h
  refine ⟨hT_eq, σ₁_inf, hσ₁_inf_gt, ?_, fun t ht ↦ ?_⟩
  · have hσ₁_diff' : |σ₁_inf / σ₁ - 1| ≤ B / (σ₁ * (p.N₁ - p.τ)) := by
      rw [div_sub_one (by linarith only [hσ₁] : σ₁ ≠ 0), abs_div,
        abs_of_pos (by linarith only [hσ₁] : 0 < σ₁)]
      exact (div_le_div_of_nonneg_right hσ₁_diff (by linarith only [hσ₁])).trans_eq
        (by dsimp only [B]; rw [div_div, mul_comm (p.N₁ - p.τ) σ₁])
    have hdiv : B / (σ₁ * (p.N₁ - p.τ)) ≤ (1 / (p.N₁ - p.τ)) * ε := by
      have h1 := div_le_div_of_nonneg_left hB hNτ (le_mul_of_one_le_left hNτ.le hσ₁.le)
      have h2 := div_le_div_of_nonneg_right hB_lt.le hNτ.le
      linarith only [h1, h2, show ε / (p.N₁ - p.τ) = (1 / (p.N₁ - p.τ)) * ε by ring]
    exact hσ₁_diff'.trans (hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le))
  · set T' : ℝ := (t + p.blowupTime) / 2
    have ht_lt_T' : t < T' := by dsimp only [T']; linarith only [ht.2]
    have hT'0 : 0 < T' := ht.1.trans_lt ht_lt_T'
    have hT'_plus : (T' : WithTop ℝ) < T_plus := by
      rw [hT_eq, p.finalTime_of_ζ_pos hζ, WithTop.coe_lt_coe]; dsimp only [T']; linarith only [ht.2]
    have hboot_t := hboot_all T' hT'0 hT'_plus t ⟨ht.1, ht_lt_T'.le⟩
    have hm₀_t := hboot_t.1; have hdt_pos : 0 < p.blowupTime - t := by linarith only [ht.2]
    have hσ_sub_ge : σ₀ ≤ σ t - t := hico.σ_sub_t_ge ht.1 (WithTop.coe_lt_coe.mpr ht.2)
    have hσ_sub_pos : 0 < σ t - t := hσ₀.trans_le hσ_sub_ge
    have hpow_σ_le := inv_rpow_rel_le hσ_sub_pos hm₀ hdt_pos.le hr hm₀_t
    have hK1_le : 1 + (1 + p.blowupTime ^ 2 / pzM0 p σ₀ σ₁) ^ (r + 2) ≤ pzC p σ₀ σ₁ r :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hK2_le : 4 / ((r + 1) * pzM0 p σ₀ σ₁ ^ (1 + r)) ≤ pzC p σ₀ σ₁ r :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hC0_le : pzC0 p σ₀ σ₁ r ≤ pzC p σ₀ σ₁ r :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have hK4_le : 6 * pzC2 p σ₀ σ₁ r * p.blowupTime + 3 * pzC2 p σ₀ σ₁ r ≤ pzC p σ₀ σ₁ r :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    refine ⟨hm₀_t, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
    · have h2nd := ico_extensibleRegion_partials_eq_barChi hico ht.1 ht.2 hs
      rw [h2nd.2.2.1, h2nd.2.2.2]
      have hst_ge_σ₀ : σ₀ ≤ s - t := hσ_sub_ge.trans (sub_le_sub_right hs t)
      have hraw := barChi_second_partials_sub_le hσ₀ hr hdata.hχ₀_smooth hdata.hχ₁_smooth
        hBdd ht.1 hst_ge_σ₀
      have hst_pos : 0 < s - t := hσ₀.trans_le hst_ge_σ₀
      have hs_pos : 0 < s := by linarith only [ht.1, hst_pos]
      have hst_ge_m : pzM0 p σ₀ σ₁ / p.blowupTime ≤ s - t := by
        rw [div_le_iff₀ hTζ, mul_comm (s - t)]
        exact hm₀_t.trans ((mul_le_mul_of_nonneg_right
          (by linarith only [ht.1] : p.blowupTime - t ≤ p.blowupTime) hσ_sub_pos.le).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hs t) hTζ.le))
      have hratio_le : s / (s - t) ≤ 1 + p.blowupTime ^ 2 / pzM0 p σ₀ σ₁ := by
        have heq : s / (s - t) = 1 + t / (s - t) := by field_simp [hst_pos.ne']; ring
        have h1 := (div_le_div_of_nonneg_right ht.2.le hst_pos.le).trans
          (div_le_div_of_nonneg_left hTζ.le (div_pos hm₀ hTζ) hst_ge_m)
        have h2 : p.blowupTime / (pzM0 p σ₀ σ₁ / p.blowupTime) =
            p.blowupTime ^ 2 / pzM0 p σ₀ σ₁ := by field_simp [hm₀.ne', hTζ.ne']
        linarith only [heq, h1, h2]
      have hpow_le := Real.rpow_le_rpow (div_nonneg hs_pos.le hst_pos.le) hratio_le
        (by linarith only [hr] : 0 ≤ r + 2)
      have hmul_b : B * (1 + (s / (s - t)) ^ (r + 2)) ≤ pzC p σ₀ σ₁ r * B := by
        rw [mul_comm (pzC p σ₀ σ₁ r) B]
        exact mul_le_mul_of_nonneg_left ((add_le_add_right hpow_le 1).trans hK1_le) hB
      exact hraw.trans hmul_b
    · have hp1 := ico_extensibleRegion_partials_eq_barChi hico ht.1 ht.2 hs; rw [hp1.1, hp1.2.1]
      obtain ⟨hS, hT⟩ := barChi_first_partials_sub_le hσ₀ hr hdata.hχ₀_smooth hdata.hχ₁_smooth
        hdata.hχ₀'_lim hBdd hχ₁_tail ht.1 (hσ_sub_ge.trans (sub_le_sub_right hs t))
      have hpow_mono := Real.rpow_le_rpow_of_nonpos hσ_sub_pos
        (sub_le_sub_right hs t) (by linarith only [hr] : -r - 1 ≤ 0)
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hpow_mono.trans hpow_σ_le) (by positivity : 0 ≤ 2 * B / (r + 1)))
        (by norm_num : (0 : ℝ) ≤ 2)
      have hcalc : 2 * ((2 * B / (r + 1)) *
            ((pzM0 p σ₀ σ₁ ^ (1 + r))⁻¹ * (p.blowupTime - t) ^ (1 + r))) =
          (4 / ((r + 1) * pzM0 p σ₀ σ₁ ^ (1 + r))) * B * (p.blowupTime - t) ^ (1 + r) := by
        field_simp [(by linarith only [hr] : r + 1 ≠ 0), hm₀_pow.ne']; ring
      have hsum_le : |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) - (p.ζ * t + p.τ)| +
          |fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) -
            (p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ))| ≤
          4 / ((r + 1) * pzM0 p σ₀ σ₁ ^ (1 + r)) * (B * (p.blowupTime - t) ^ (1 + r)) := by
        linarith only [hS, hT, h1, hcalc]
      rw [mul_assoc (pzC p σ₀ σ₁ r)]
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hK2_le
        (mul_nonneg hB (Real.rpow_nonneg hdt_pos.le (1 + r))))
    · have h5 : |pzDelta p σ₀ σ₁_inf σ (Set.Ico 0 p.blowupTime) t| ≤
          pzC0 p σ₀ σ₁ r * (B * (p.blowupTime - t) ^ r) := by
        have hb5 := hboot_t.2.2.2.2
        rw [pzDelta_def, pzVelRef_def, pzDenRef_def] at hb5 ⊢
        rw [ico_derivWithin_σ_eq ht_lt_T' (by dsimp only [T']; linarith only [ht.2])]
        linarith only [hb5]
      rw [mul_assoc (pzC p σ₀ σ₁ r)]
      exact h5.trans (mul_le_mul_of_nonneg_right hC0_le
        (mul_nonneg hB (Real.rpow_nonneg hdt_pos.le r)))
    · exact posZeta_inext_tension_bound hζ hσ₀ hσ₁ hr
        (hmax.isShockSolutionOnIco.on_Icc hT'0 hT'_plus) hBdd ⟨ht.1, ht_lt_T'.le⟩ ht.2 hs
        hσ₁_inf_gt hboot_t.2.2.1 hboot_t.2.2.2.1 hB_half hB_u1 hK4_le

/-- Theorem 4.3 (`t:asymptotic_stability_poszeta`, `LongMotionSLStrings2.tex:1388-1415`),
repaired orbital asymptotic stability for `ζ > 0`: for any `(σ₀, σ₁) ∈ (0, ∞) × (1, ∞)` and
`r > 0`, there exist `ε₀ > 0` and `C > 0` (depending on `p`, `σ₀`, `σ₁`, `r`) such that for every
`ε < ε₀` and any classical shock front initial data with bounded centered weighted perturbation
norm `B < ε`, the maximal classical shock solution exists on `[0, p.finalTime)` (`T_+ = T(ζ)`)
and satisfies sharp `(T(ζ) - t)` decay/growth bounds toward a piecewise-constant stretched motion
with asymptotic speed `σ₁_inf > 1`. -/
theorem posZeta_asymptotic_stability (p : StringParams) (hζ : 0 < p.ζ)
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, ε < ε₀ →
      ∀ (χ₀ χ₁ N₀ : ℝ → ℝ),
        IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ →
        BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) →
        posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε →
        ∀ (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
          IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ →
          T_plus = p.finalTime ∧
            ∃ σ₁_inf : ℝ, 1 < σ₁_inf ∧ |σ₁_inf / σ₁ - 1| ≤ C * ε ∧
              ∀ t ∈ Set.Ico 0 p.blowupTime,
                (∀ s ∈ Set.Ici (σ t),
                  s ^ (r + 2) *
                    (|partialS (extensibleRegion σ (Set.Ico 0 p.blowupTime))
                        (partialS (extensibleRegion σ (Set.Ico 0 p.blowupTime)) χ) (s, t)| +
                     |partialT (extensibleRegion σ (Set.Ico 0 p.blowupTime))
                        (partialS (extensibleRegion σ (Set.Ico 0 p.blowupTime)) χ)
                        (s, t) - p.ζ|) ≤ C * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r) ∧
                (∀ s ∈ Set.Ici (σ t),
                  |partialS (extensibleRegion σ (Set.Ico 0 p.blowupTime)) χ (s, t) -
                      (p.ζ * t + p.τ)| +
                    |partialT (extensibleRegion σ (Set.Ico 0 p.blowupTime)) χ (s, t) -
                      (p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ))| ≤
                    C * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * (p.blowupTime - t) ^ (1 + r)) ∧
                |derivWithin σ (Set.Ico 0 p.blowupTime) t *
                    ((p.ζ * (σ t - σ₀) + σ₁_inf * (p.N₁ - p.τ)) /
                      (p.N₁ - (p.ζ * t + p.τ)))⁻¹ - 1| ≤
                  C * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * (p.blowupTime - t) ^ r ∧
                (∀ s ∈ Set.Ico 0 (σ t),
                  |N (s, t) *
                      (p.ζ * t + p.τ +
                        (p.ζ * (σ t - σ₀) + σ₁_inf * (p.N₁ - p.τ)) ^ 2 /
                          (p.N₁ - (p.ζ * t + p.τ)))⁻¹ - 1| ≤
                    C * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * (p.blowupTime - t) ^ r) := by
  obtain ⟨ε₀, hε₀, C, hC, _, _, hcore⟩ := posZeta_stability_core p hζ hσ₀ hσ₁ hr
  refine ⟨ε₀, hε₀, C, hC, fun ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax ↦ ?_⟩
  obtain ⟨hT_eq, σ₁_inf, hσ₁_inf_gt, hσ₁_est, hpts⟩ :=
    hcore ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax
  exact ⟨hT_eq, σ₁_inf, hσ₁_inf_gt, hσ₁_est, fun t ht ↦ (hpts t ht).2⟩

/-- `sSup`-form corollary of `posZeta_asymptotic_stability` (Theorem 4.3,
`t:asymptotic_stability_poszeta`, `LongMotionSLStrings2.tex:1388-1415`), expressing the
spatial and inextensible-segment estimates via `sSup` together with `BddAbove` guards. -/
theorem posZeta_asymptotic_stability_sSup (p : StringParams) (hζ : 0 < p.ζ)
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, ε < ε₀ →
      ∀ (χ₀ χ₁ N₀ : ℝ → ℝ),
        IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ →
        BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) →
        posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε →
        ∀ (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
          IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ →
          T_plus = p.finalTime ∧
            ∃ σ₁_inf : ℝ, 1 < σ₁_inf ∧ |σ₁_inf / σ₁ - 1| ≤ C * ε ∧
              let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
              let E := extensibleRegion σ (Set.Ico 0 p.blowupTime)
              ∀ t ∈ Set.Ico 0 p.blowupTime,
                (BddAbove ((fun s ↦ s ^ (r + 2) * (|partialS E (partialS E χ) (s, t)| +
                    |partialT E (partialS E χ) (s, t) - p.ζ|)) '' Set.Ici (σ t)) ∧
                  sSup ((fun s ↦ s ^ (r + 2) * (|partialS E (partialS E χ) (s, t)| +
                    |partialT E (partialS E χ) (s, t) - p.ζ|)) '' Set.Ici (σ t)) ≤ C * B) ∧
                (BddAbove ((fun s ↦ |partialS E χ (s, t) - (p.ζ * t + p.τ)| +
                    |partialT E χ (s, t) - (p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ))|) ''
                      Set.Ici (σ t)) ∧
                  sSup ((fun s ↦ |partialS E χ (s, t) - (p.ζ * t + p.τ)| +
                    |partialT E χ (s, t) - (p.ζ * (s - σ₀) + σ₁_inf * (p.N₁ - p.τ))|) ''
                      Set.Ici (σ t)) ≤ C * B * (p.blowupTime - t) ^ (1 + r)) ∧
                |derivWithin σ (Set.Ico 0 p.blowupTime) t *
                    ((p.ζ * (σ t - σ₀) + σ₁_inf * (p.N₁ - p.τ)) /
                      (p.N₁ - (p.ζ * t + p.τ)))⁻¹ - 1| ≤
                  C * B * (p.blowupTime - t) ^ r ∧
                (BddAbove ((fun s ↦ |N (s, t) * (p.ζ * t + p.τ +
                    (p.ζ * (σ t - σ₀) + σ₁_inf * (p.N₁ - p.τ)) ^ 2 /
                      (p.N₁ - (p.ζ * t + p.τ)))⁻¹ - 1|) '' Set.Ico 0 (σ t)) ∧
                  sSup ((fun s ↦ |N (s, t) * (p.ζ * t + p.τ +
                    (p.ζ * (σ t - σ₀) + σ₁_inf * (p.N₁ - p.τ)) ^ 2 /
                      (p.N₁ - (p.ζ * t + p.τ)))⁻¹ - 1|) '' Set.Ico 0 (σ t)) ≤
                    C * B * (p.blowupTime - t) ^ r) := by
  obtain ⟨ε₀, hε₀, C, hC, hmain⟩ := posZeta_asymptotic_stability p hζ hσ₀ hσ₁ hr
  refine ⟨ε₀, hε₀, C, hC, fun ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax ↦ ?_⟩
  obtain ⟨hT_eq, σ₁_inf, hσ₁_inf, hratio, hbounds⟩ :=
    hmain ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax
  refine ⟨hT_eq, σ₁_inf, hσ₁_inf, hratio, ?_⟩
  dsimp only
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := hbounds t ht
  let T' : ℝ := (t + p.blowupTime) / 2
  have hT'_pos : 0 < T' := by dsimp only [T']; linarith only [ht.1, ht.2]
  have hT'_lt : (T' : WithTop ℝ) < p.finalTime := by
    rw [p.finalTime_of_ζ_pos hζ, WithTop.coe_lt_coe]; dsimp only [T']; linarith only [ht.2]
  have hsol := (hT_eq ▸ hmax.isShockSolutionOnIco).on_Icc hT'_pos hT'_lt
  have hσ_pos : 0 < σ t :=
    lt_of_lt_of_le hσ₀ (hsol.hσ_ge t ⟨ht.1, by dsimp only [T']; linarith only [ht.2]⟩)
  have hne_Ici : (Set.Ici (σ t)).Nonempty := ⟨σ t, Set.self_mem_Ici⟩
  have hne_Ico : (Set.Ico (0 : ℝ) (σ t)).Nonempty := ⟨0, le_rfl, hσ_pos⟩
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  refine ⟨⟨⟨C * B, by rintro _ ⟨s, hs, rfl⟩; exact h1 s hs⟩,
      csSup_le (hne_Ici.image _) (by rintro _ ⟨s, hs, rfl⟩; exact h1 s hs)⟩,
    ⟨⟨C * B * (p.blowupTime - t) ^ (1 + r), by rintro _ ⟨s, hs, rfl⟩; exact h2 s hs⟩,
      csSup_le (hne_Ici.image _) (by rintro _ ⟨s, hs, rfl⟩; exact h2 s hs)⟩, h3,
    ⟨⟨C * B * (p.blowupTime - t) ^ r, by rintro _ ⟨s, hs, rfl⟩; exact h4 s hs⟩,
      csSup_le (hne_Ico.image _) (by rintro _ ⟨s, hs, rfl⟩; exact h4 s hs)⟩⟩

private theorem tendsto_blowupTime_sub_nhdsGT (p : StringParams) :
    Tendsto (fun t ↦ p.blowupTime - t) (𝓝[<] p.blowupTime) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using
    (tendsto_const_nhds.sub continuousWithinAt_id.tendsto :
      Tendsto (fun t ↦ p.blowupTime - t) (𝓝[<] p.blowupTime) (nhds (p.blowupTime - p.blowupTime))))
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht)

private theorem posZeta_shock_front_tendsto {p : StringParams} (hζ : 0 < p.ζ) {m₀ : ℝ}
    (hm₀ : 0 < m₀) {σ : ℝ → ℝ}
    (hbd : ∀ t ∈ Set.Ico 0 p.blowupTime, m₀ ≤ (p.blowupTime - t) * (σ t - t)) :
    Tendsto σ (𝓝[<] p.blowupTime) atTop := by
  have hinv_tend : Tendsto (fun t ↦ m₀ / (p.blowupTime - t)) (𝓝[<] p.blowupTime) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.comp (tendsto_blowupTime_sub_nhdsGT p)).const_mul_atTop hm₀
  refine tendsto_atTop_mono' _ ?_ hinv_tend
  filter_upwards [Ioo_mem_nhdsLT (p.blowupTime_pos hζ)] with t ht
  linarith only [ht.1, (div_le_iff₀' (sub_pos.mpr ht.2)).mpr (hbd t ⟨ht.1.le, ht.2⟩)]

/-- Finite-time full inextensibility (`σ(t) → ∞` as `t → T(ζ)⁻`) when `ζ > 0` for perturbations
satisfying the hypotheses of `posZeta_asymptotic_stability`. -/
theorem posZeta_shock_front_blowup (p : StringParams) (hζ : 0 < p.ζ)
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε : ℝ, ε < ε₀ →
      ∀ (χ₀ χ₁ N₀ : ℝ → ℝ),
        IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ →
        BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) →
        posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε →
        ∀ (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
          IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ →
          Tendsto σ (𝓝[<] p.blowupTime) atTop := by
  obtain ⟨ε₀, hε₀, _, _, m₀, hm₀, hcore⟩ := posZeta_stability_core p hζ hσ₀ hσ₁ hr
  refine ⟨ε₀, hε₀, fun ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax ↦ ?_⟩
  obtain ⟨_, _, _, _, hpts⟩ := hcore ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax
  exact posZeta_shock_front_tendsto hζ hm₀ fun t ht ↦ (hpts t ht).1

/-- Finite-time tension blow-up (`∀ s ≥ 0, lim_{t → T(ζ)⁻} N(s, t) = ∞`) when `ζ > 0` for
perturbations satisfying the hypotheses of `posZeta_asymptotic_stability`. -/
theorem posZeta_tension_blowup (p : StringParams) (hζ : 0 < p.ζ)
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε : ℝ, ε < ε₀ →
      ∀ (χ₀ χ₁ N₀ : ℝ → ℝ),
        IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ →
        BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) →
        posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε →
        ∀ (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
          IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ →
          ∀ s ∈ Set.Ici (0 : ℝ), Tendsto (fun t ↦ N (s, t)) (𝓝[<] p.blowupTime) atTop := by
  obtain ⟨ε₀, hε₀, C, _, m₀, hm₀, hcore⟩ := posZeta_stability_core p hζ hσ₀ hσ₁ hr
  refine ⟨ε₀, hε₀, fun ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax s hs ↦ ?_⟩
  obtain ⟨hT_eq, σ₁_inf, hσ₁_inf, _, hpts⟩ :=
    hcore ε hε χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax
  have hTζ := p.blowupTime_pos hζ; have hNτ := sub_pos.mpr p.hτ_lt_N₁
  have hsub_tend := tendsto_blowupTime_sub_nhdsGT p
  have hσ_tend := posZeta_shock_front_tendsto hζ hm₀ fun t ht ↦ (hpts t ht).1
  let B := posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r
  let K : ℝ := (1 / 2) * ((σ₁_inf * (p.N₁ - p.τ)) ^ 2 / p.ζ)
  have herr_tend :
      Tendsto (fun t ↦ C * B * (p.blowupTime - t) ^ r) (𝓝[<] p.blowupTime) (nhds 0) := by
    have hz := (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.comp
      (hsub_tend.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def, Real.zero_rpow hr.ne'] using hz.const_mul (C * B)
  have hK_tend : Tendsto (fun t ↦ K / (p.blowupTime - t)) (𝓝[<] p.blowupTime) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.comp hsub_tend).const_mul_atTop (by positivity : 0 < K)
  refine tendsto_atTop_mono' _ ?_ hK_tend
  filter_upwards [Ioo_mem_nhdsLT hTζ, hσ_tend.eventually (eventually_gt_atTop s),
    herr_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht hσ_gt herr_lt
  have hsol := (hT_eq ▸ hmax.isShockSolutionOnIco).on_Icc ht.1
    (by rw [p.finalTime_of_ζ_pos hζ, WithTop.coe_lt_coe]; exact ht.2)
  have h4 := (hpts t ⟨ht.1.le, ht.2⟩).2.2.2.2 s ⟨Set.mem_Ici.mp hs, hσ_gt⟩
  let N_ref := pzNRef p σ₀ σ₁_inf (σ t) t; have hdt := sub_pos.mpr ht.2
  have hb₀_eq : pzDenRef p t = p.ζ * (p.blowupTime - t) := sub_ζ_mul_add_τ_eq p hζ t
  have hb₀_pos : 0 < pzDenRef p t := by rw [hb₀_eq]; exact mul_pos hζ hdt
  have hNref_lb : (σ₁_inf * (p.N₁ - p.τ)) ^ 2 / (p.ζ * (p.blowupTime - t)) ≤ N_ref := by
    have ha_nn : 0 ≤ σ₁_inf * (p.N₁ - p.τ) := mul_nonneg (by linarith only [hσ₁_inf]) hNτ.le
    have ha_ge : σ₁_inf * (p.N₁ - p.τ) ≤ pzVelRef p σ₀ σ₁_inf (σ t) := by
      have h1 := mul_nonneg hζ.le (sub_nonneg.mpr (hsol.hσ_ge t ⟨ht.1.le, le_rfl⟩))
      rw [pzVelRef_def]; linarith only [h1]
    have hdiv := div_le_div_of_nonneg_right (mul_self_le_mul_self ha_nn ha_ge) hb₀_pos.le
    rw [← sq, ← sq] at hdiv; rw [← hb₀_eq]; dsimp only [N_ref]; rw [pzNRef_def]
    linarith only [hdiv, mul_nonneg hζ.le ht.1.le, p.hη_pos, p.hη_lt_τ]
  have hNref_pos : 0 < N_ref := lt_of_lt_of_le (by positivity) hNref_lb
  change |N (s, t) * N_ref⁻¹ - 1| ≤ _ at h4
  have h1 : N_ref / 2 ≤ N (s, t) := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp (h4.trans herr_lt.le)).1] : 1 / 2 ≤ N (s, t) * N_ref⁻¹)
      hNref_pos.le
    linarith only [hmul, show N (s, t) * N_ref⁻¹ * N_ref = N (s, t) by field_simp [hNref_pos.ne'],
      show (1 / 2 : ℝ) * N_ref = N_ref / 2 by ring]
  have hK_eq :
      K / (p.blowupTime - t) = ((σ₁_inf * (p.N₁ - p.τ)) ^ 2 / (p.ζ * (p.blowupTime - t))) / 2 :=
    by dsimp only [K]; field_simp [hζ.ne', hdt.ne']
  linarith only [h1, hK_eq, div_le_div_of_nonneg_right hNref_lb (by norm_num : (0 : ℝ) ≤ 2)]

/-! ### 4. Non-Vacuity Witness for Theorem 4.3 (`ζ > 0`) -/

private noncomputable def nvPosChi1Ext (δ s : ℝ) : ℝ := (s - 1) + 2 + δ / s ^ 2

private theorem nvPosChi1Ext_derivWithin {δ s : ℝ} (hs : s ∈ Set.Ici (1 : ℝ)) :
    derivWithin (nvPosChi1Ext δ) (Set.Ici 1) s = 1 - 2 * δ / s ^ 3 := by
  have hs0 : s ≠ 0 := by rw [Set.mem_Ici] at hs; linarith only [hs]
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) + 2) 1 s := by
    simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).add_const (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ δ / x ^ 2) (-2 * δ / s ^ 3) s :=
    (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0)).const_mul δ).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; rw [div_eq_mul_inv]) |>.congr_deriv
      (by field_simp [hs0]; ring)
  exact ((h1.fun_add h2).congr_deriv (by ring)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 1 s hs)

/-- Non-vacuity check for `posZeta_asymptotic_stability`: concrete classical shock front initial
data for `StringParams.examplePosZeta` with `(σ₀, σ₁, r) = (1, 2, 1)`, nontrivial velocity
perturbation `χ₁'(1) - ζ ≠ 0`, and strictly positive weighted perturbation `0 < B < ε`, yielding
maximal existence up to `p.finalTime` and all four asymptotic `(T(ζ) - t)` estimates. -/
theorem posZeta_asymptotic_stability_nonvacuous :
    ∃ (χ₀ χ₁ N₀ : ℝ → ℝ) (ε C σ₁_inf : ℝ) (T_plus : WithTop ℝ)
      (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
      0 < ε ∧ 0 < C ∧
      IsShockFrontInitialData StringParams.examplePosZeta χ₀ χ₁ N₀ 1 ∧
      BddAbove (posZetaWeightPoint StringParams.examplePosZeta χ₀ χ₁ 1 2 1 '' Set.Ici 1) ∧
      0 < posZetaPerturbation StringParams.examplePosZeta χ₀ χ₁ 1 2 1 ∧
      posZetaPerturbation StringParams.examplePosZeta χ₀ χ₁ 1 2 1 < ε ∧
      derivWithin χ₁ (Set.Ici 1) 1 - StringParams.examplePosZeta.ζ ≠ 0 ∧
      IsMaximalShockSolution StringParams.examplePosZeta χ₀ χ₁ N₀ 1 T_plus χ N σ ∧
      T_plus = StringParams.examplePosZeta.finalTime ∧ 1 < σ₁_inf ∧
      |σ₁_inf / 2 - 1| ≤ C * ε ∧
      let B := posZetaPerturbation StringParams.examplePosZeta χ₀ χ₁ 1 2 1
      let E := extensibleRegion σ (Set.Ico 0 StringParams.examplePosZeta.blowupTime)
      ∀ t ∈ Set.Ico 0 StringParams.examplePosZeta.blowupTime,
        (∀ s ∈ Set.Ici (σ t),
          s ^ (1 + 2 : ℝ) *
            (|partialS E (partialS E χ) (s, t)| +
             |partialT E (partialS E χ) (s, t) - StringParams.examplePosZeta.ζ|) ≤ C * B) ∧
        (∀ s ∈ Set.Ici (σ t),
          |partialS E χ (s, t) -
              (StringParams.examplePosZeta.ζ * t + StringParams.examplePosZeta.τ)| +
            |partialT E χ (s, t) -
              (StringParams.examplePosZeta.ζ * (s - 1) +
                σ₁_inf * (StringParams.examplePosZeta.N₁ - StringParams.examplePosZeta.τ))| ≤
            C * B * (StringParams.examplePosZeta.blowupTime - t) ^ (1 + 1 : ℝ)) ∧
        |derivWithin σ (Set.Ico 0 StringParams.examplePosZeta.blowupTime) t *
            ((StringParams.examplePosZeta.ζ * (σ t - 1) +
                σ₁_inf * (StringParams.examplePosZeta.N₁ - StringParams.examplePosZeta.τ)) /
              (StringParams.examplePosZeta.N₁ -
                (StringParams.examplePosZeta.ζ * t + StringParams.examplePosZeta.τ)))⁻¹ - 1| ≤
          C * B * (StringParams.examplePosZeta.blowupTime - t) ^ (1 : ℝ) ∧
        (∀ s ∈ Set.Ico 0 (σ t),
          |N (s, t) *
              (StringParams.examplePosZeta.ζ * t + StringParams.examplePosZeta.τ +
                (StringParams.examplePosZeta.ζ * (σ t - 1) +
                  σ₁_inf * (StringParams.examplePosZeta.N₁ - StringParams.examplePosZeta.τ)) ^ 2 /
                  (StringParams.examplePosZeta.N₁ -
                    (StringParams.examplePosZeta.ζ * t + StringParams.examplePosZeta.τ)))⁻¹ - 1| ≤
            C * B * (StringParams.examplePosZeta.blowupTime - t) ^ (1 : ℝ)) := by
  let p := StringParams.examplePosZeta
  obtain ⟨ε₀, hε₀, C, hC, hmain⟩ :=
    posZeta_asymptotic_stability p (by simp [p]) one_pos one_lt_two one_pos
  set ε : ℝ := min (ε₀ / 2) (1 / 2); set δ : ℝ := ε / 6
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hδ_pos : 0 < δ := by positivity
  let χ₀ := simpleInitialChi0 p 1; let χ₁_ext := nvPosChi1Ext δ
  let χ₁ := simpleInitialChi1 1 χ₁_ext; let N₀ := simpleInitialN0 p 1 χ₁_ext
  have hχ₁_ext_c1 : ContDiffOn ℝ 1 χ₁_ext (Set.Ici 1) :=
    ((contDiffOn_id.sub contDiffOn_const).add contDiffOn_const).add
      (contDiffOn_const.div (contDiffOn_id.pow 2) fun s hs ↦
        pow_ne_zero 2 (by rw [Set.mem_Ici] at hs; linarith only [hs]))
  have hχ₁_ext_lim : Tendsto (derivWithin χ₁_ext (Set.Ici 1)) atTop (nhds p.ζ) := by
    have hdiv : Tendsto (fun s : ℝ ↦ 2 * δ / s ^ 3) atTop (nhds 0) :=
      (tendsto_const_nhds (x := 2 * δ)).div_atTop
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0) : Tendsto (fun s : ℝ ↦ s ^ 3) atTop atTop)
    rw [StringParams.examplePosZeta_ζ]
    exact (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv :
      Tendsto (fun s : ℝ ↦ 1 - 2 * δ / s ^ 3) atTop (nhds 1)).congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun s hs ↦ (nvPosChi1Ext_derivWithin hs).symm)
  have hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ 1 :=
    simpleInitialData_isShockFrontInitialData p one_pos hχ₁_ext_c1 hχ₁_ext_lim (by
      simp only [p, StringParams.examplePosZeta_N₁, StringParams.examplePosZeta_τ, χ₁_ext,
        nvPosChi1Ext]; linarith only [hδ_pos])
  have hχ₀_d1 : ∀ s ∈ Set.Ici (1 : ℝ), derivWithin χ₀ (Set.Ici 1) s = 1 := fun s hs ↦ by
    rw [← hdata.hN₀_eq s hs]
    simp [N₀, simpleInitialN0_def, not_lt.mpr (Set.mem_Ici.mp hs), p]
  have hχ₀_d2 : ∀ s ∈ Set.Ici (1 : ℝ),
      derivWithin (derivWithin χ₀ (Set.Ici 1)) (Set.Ici 1) s = 0 := fun s hs ↦ by
    rw [derivWithin_congr (fun x hx ↦ hχ₀_d1 x hx) (hχ₀_d1 s hs)]
    exact (hasDerivWithinAt_const s (Set.Ici 1) (1 : ℝ)).derivWithin (uniqueDiffOn_Ici 1 s hs)
  have hχ₁_eq : Set.EqOn χ₁ χ₁_ext (Set.Ici 1) := fun s hs ↦ by
    dsimp only [χ₁]; rw [simpleInitialChi1_def]; simp [not_lt.mpr (Set.mem_Ici.mp hs)]
  have hχ₁_d1 : ∀ s ∈ Set.Ici (1 : ℝ), derivWithin χ₁ (Set.Ici 1) s = 1 - 2 * δ / s ^ 3 :=
    fun s hs ↦ by rw [derivWithin_congr hχ₁_eq (hχ₁_eq hs)]; exact nvPosChi1Ext_derivWithin hs
  have hwt_val : ∀ s ∈ Set.Ici (1 : ℝ),
      posZetaWeightPoint p χ₀ χ₁ 1 2 1 s = δ / s ^ 2 + 2 * δ := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith only [Set.mem_Ici.mp hs]
    rw [posZetaWeightPoint_def, hχ₀_d1 s hs, hχ₀_d2 s hs, hχ₁_eq hs, hχ₁_d1 s hs]
    simp only [p, StringParams.examplePosZeta_τ, StringParams.examplePosZeta_N₁,
      StringParams.examplePosZeta_ζ, χ₁_ext, nvPosChi1Ext]
    rw [show (1 + 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (s - 1 + 2 + δ / s ^ 2) - (1 * (s - 1) + 2 * (2 - 1)) = δ / s ^ 2 by ring,
      abs_of_pos (div_pos hδ_pos (sq_pos_of_pos hs_pos)),
      show (1 - 2 * δ / s ^ 3) - 1 = -(2 * δ / s ^ 3) by ring, abs_neg,
      abs_of_pos (div_pos (by positivity) (pow_pos hs_pos 3)), show |(1 : ℝ) - 1| = 0 by norm_num]
    field_simp [hs_pos.ne']; ring
  have hwt_le : ∀ s ∈ Set.Ici (1 : ℝ), posZetaWeightPoint p χ₀ χ₁ 1 2 1 s ≤ 3 * δ := fun s hs ↦ by
    rw [hwt_val s hs]
    linarith only [div_le_self hδ_pos.le (one_le_pow₀ (Set.mem_Ici.mp hs) : 1 ≤ s ^ 2)]
  have hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ 1 2 1 '' Set.Ici 1) :=
    ⟨3 * δ, by rintro _ ⟨s, hs, rfl⟩; exact hwt_le s hs⟩
  have hB_eq : posZetaPerturbation p χ₀ χ₁ 1 2 1 = 3 * δ := by
    rw [posZetaPerturbation_def]; refine le_antisymm (csSup_le
      ⟨posZetaWeightPoint p χ₀ χ₁ 1 2 1 1, 1, Set.self_mem_Ici, rfl⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact hwt_le s hs)) ?_
    exact (by rw [hwt_val 1 Set.self_mem_Ici]; norm_num; ring :
      3 * δ = posZetaWeightPoint p χ₀ χ₁ 1 2 1 1) ▸ le_csSup hBdd ⟨1, Set.self_mem_Ici, rfl⟩
  have hB_lt : posZetaPerturbation p χ₀ χ₁ 1 2 1 < ε := by
    rw [hB_eq]; dsimp only [δ]; linarith only [hε_pos]
  obtain ⟨T_plus, _, _, χ, N, σ, hmax⟩ := maximal_shock_solution_exists hdata
  obtain ⟨hT_eq, σ₁_inf, hσ₁_inf, hratio, hbounds⟩ :=
    hmain ε hε_lt χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax
  exact ⟨χ₀, χ₁, N₀, ε, C, σ₁_inf, T_plus, χ, N, σ, hε_pos, hC, hdata, hBdd,
    (by rw [hB_eq]; linarith only [hδ_pos]), hB_lt,
    (by rw [hχ₁_d1 1 Set.self_mem_Ici, StringParams.examplePosZeta_ζ]; norm_num; exact hδ_pos.ne'),
    hmax, hT_eq, hσ₁_inf, hratio, hbounds⟩

end

end Papers.arxiv_2102_07600
