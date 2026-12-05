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

public import Papers.arxiv_2102_07600.StabilityPosZeta
public import Papers.arxiv_2102_07600.PiecewiseConstant

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Counterexamples for the Printed Positive-`ζ` Stability Statement

Rigorous counterexamples demonstrating the necessity of each of the four repairs (a)–(d) to
the printed stability statement for `ζ > 0` (`\label{t:asymptotic_stability_poszeta}`,
`LongMotionSLStrings2.tex`, Section 4.2), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2102.07600».posZeta_printed_perturbation_unbounded`: for every classical shock
  front initial data when `ζ > 0`, the uncentered printed pointwise weighted expression is
  unbounded above on `[σ₀, ∞)`.
- `Papers.«arxiv-2102.07600».posZeta_printed_tension_ref_counterexample`: refutes the printed
  inextensible-segment tension bound omitting the leading `ζ t + τ` term using the unperturbed
  piecewise-constant stretched solution (`B = 0`).
- `Papers.«arxiv-2102.07600».posZeta_printed_mixed_deriv_counterexample`: refutes the printed
  mixed-derivative bound writing `|χ_{st}|` instead of `|χ_{st} - ζ|` using the unperturbed
  piecewise-constant stretched solution (`B = 0`).
- `Papers.«arxiv-2102.07600».posZeta_quantifier_order_counterexample`: refutes placing
  `∃ ε₀ > 0, ∃ C > 0` before `∀ r > 0` even after applying the perturbation-norm, reference-tension,
  and mixed-derivative repairs.

## Source correspondence

- Counterexamples for repairs (a)–(d) to printed Theorem 4.3
  (`\label{t:asymptotic_stability_poszeta}`, `\label{eq:pertubation_g02}`,
  `\label{eq:asymptotic2}`): `LongMotionSLStrings2.tex`,
  Section 4.2.
-/

namespace Papers.arxiv_2102_07600

open Filter Set Topology

public section

/-! ### 1. Unboundedness of the Printed Perturbation Expression -/

/-- When `ζ > 0`, the uncentered pointwise weighted expression `printedPosZetaWeightPoint` is
unbounded above on `[σ₀, ∞)` for every classical shock front initial data `(χ₀, χ₁, N₀)`, since
`χ₁'(s) → ζ > 0` while `s ^ (r + 2) → ∞`. -/
theorem posZeta_printed_perturbation_unbounded (p : StringParams) (hζ : 0 < p.ζ)
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 < r)
    {χ₀ χ₁ N₀ : ℝ → ℝ} (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀) :
    ¬ BddAbove (printedPosZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) := by
  rintro ⟨M, hM⟩
  have hχ₁_ev : ∀ᶠ s in atTop, p.ζ / 2 < derivWithin χ₁ (Set.Ici σ₀) s :=
    hdata.hχ₁'_lim.eventually (Ioi_mem_nhds (half_lt_self hζ))
  have hpow_lim : Tendsto (fun s : ℝ ↦ (p.ζ / 2) * s ^ (r + 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith only [hr] : 0 < r + 2)).const_mul_atTop (half_pos hζ)
  have hgt_ev : ∀ᶠ s in atTop, M < (p.ζ / 2) * s ^ (r + 2) :=
    hpow_lim.eventually (eventually_gt_atTop M)
  obtain ⟨s, hs_ge, hχ₁_gt, hM_lt⟩ :=
    ((eventually_ge_atTop σ₀).and (hχ₁_ev.and hgt_ev)).exists
  have hs_pos : 0 < s := hσ₀.trans_le hs_ge
  have hpow_nn : 0 ≤ s ^ (r + 2) := Real.rpow_nonneg hs_pos.le (r + 2)
  have habs_ge : p.ζ / 2 ≤ |derivWithin χ₁ (Set.Ici σ₀) s| :=
    le_trans hχ₁_gt.le (le_abs_self _)
  have hterm_ge : (p.ζ / 2) * s ^ (r + 2) ≤
      s ^ (r + 2) * |derivWithin χ₁ (Set.Ici σ₀) s| := by
    rw [mul_comm (p.ζ / 2)]
    exact mul_le_mul_of_nonneg_left habs_ge hpow_nn
  have hpt_ge : s ^ (r + 2) * |derivWithin χ₁ (Set.Ici σ₀) s| ≤
      printedPosZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r s := by
    rw [printedPosZetaWeightPoint_def]
    have h1 : 0 ≤ |derivWithin χ₀ (Set.Ici σ₀) s - p.τ| := abs_nonneg _
    have h2 : 0 ≤ s ^ (r + 2) *
        |derivWithin (derivWithin χ₀ (Set.Ici σ₀)) (Set.Ici σ₀) s| :=
      mul_nonneg hpow_nn (abs_nonneg _)
    have h3 : 0 ≤ |χ₁ s - σ₁ * (p.N₁ - p.τ)| := abs_nonneg _
    linarith only [h1, h2, h3]
  have hle_M : printedPosZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r s ≤ M :=
    hM (Set.mem_image_of_mem _ hs_ge)
  linarith only [hM_lt, hterm_ge, hpt_ge, hle_M]

/-! ### 2. Zero Perturbation Norm of the Unperturbed Piecewise-Constant Solution -/

private theorem piecewiseConst_initial_derivs (p : StringParams) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) :
    (∀ s ∈ Set.Ici σ₀, derivWithin (piecewiseConstChi0 p σ₀) (Set.Ici σ₀) s = p.τ) ∧
    (∀ s ∈ Set.Ici σ₀,
      derivWithin (derivWithin (piecewiseConstChi0 p σ₀) (Set.Ici σ₀)) (Set.Ici σ₀) s = 0) ∧
    (∀ s ∈ Set.Ici σ₀,
      piecewiseConstChi1 p σ₀ σ₁ s = p.ζ * (s - σ₀) + σ₁ * (p.N₁ - p.τ)) ∧
    (∀ s ∈ Set.Ici σ₀, derivWithin (piecewiseConstChi1 p σ₀ σ₁) (Set.Ici σ₀) s = p.ζ) := by
  have hdata := piecewiseConst_isShockFrontInitialData p hσ₀ hσ₁
  have hχ₀_d1 : ∀ s ∈ Set.Ici σ₀, derivWithin (piecewiseConstChi0 p σ₀) (Set.Ici σ₀) s = p.τ :=
    fun s hs ↦ by
      rw [← hdata.hN₀_eq s hs, piecewiseConstN0_def, simpleInitialN0_def]
      simp [not_lt.mpr (Set.mem_Ici.mp hs)]
  have hχ₀_d2 : ∀ s ∈ Set.Ici σ₀,
      derivWithin (derivWithin (piecewiseConstChi0 p σ₀) (Set.Ici σ₀)) (Set.Ici σ₀) s = 0 :=
    fun s hs ↦ by
      rw [derivWithin_congr (fun x hx ↦ hχ₀_d1 x hx) (hχ₀_d1 s hs)]
      exact (hasDerivWithinAt_const s (Set.Ici σ₀) p.τ).derivWithin (uniqueDiffOn_Ici σ₀ s hs)
  have hχ₁_eq : Set.EqOn (piecewiseConstChi1 p σ₀ σ₁)
      (fun x ↦ p.ζ * (x - σ₀) + σ₁ * (p.N₁ - p.τ)) (Set.Ici σ₀) := fun s hs ↦ by
    rw [piecewiseConstChi1_def, simpleInitialChi1_def]
    simp [not_lt.mpr (Set.mem_Ici.mp hs)]
  have hχ₁_d1 : ∀ s ∈ Set.Ici σ₀, derivWithin (piecewiseConstChi1 p σ₀ σ₁) (Set.Ici σ₀) s = p.ζ :=
    fun s hs ↦ by
      rw [derivWithin_congr hχ₁_eq (hχ₁_eq hs)]
      have hd : HasDerivWithinAt (fun x ↦ p.ζ * (x - σ₀) + σ₁ * (p.N₁ - p.τ))
          p.ζ (Set.Ici σ₀) s := by
        simpa using
          (((hasDerivWithinAt_id s (Set.Ici σ₀)).sub_const σ₀).const_mul p.ζ).add_const
            (σ₁ * (p.N₁ - p.τ))
      exact hd.derivWithin (uniqueDiffOn_Ici σ₀ s hs)
  exact ⟨hχ₀_d1, hχ₀_d2, hχ₁_eq, hχ₁_d1⟩

private theorem piecewiseConst_posZetaPerturbation_zero (p : StringParams) {σ₀ σ₁ r : ℝ}
    (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) :
    BddAbove (posZetaWeightPoint p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
        σ₀ σ₁ r '' Set.Ici σ₀) ∧
      posZetaPerturbation p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁) σ₀ σ₁ r =
        0 := by
  obtain ⟨hχ₀_d1, hχ₀_d2, hχ₁_eq, hχ₁_d1⟩ := piecewiseConst_initial_derivs p hσ₀ hσ₁
  have hpt : ∀ s ∈ Set.Ici σ₀,
      posZetaWeightPoint p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁) σ₀ σ₁ r s =
        0 := fun s hs ↦ by
    rw [posZetaWeightPoint_def, hχ₀_d1 s hs, hχ₀_d2 s hs, hχ₁_eq s hs, hχ₁_d1 s hs]
    simp
  have hBdd : BddAbove (posZetaWeightPoint p (piecewiseConstChi0 p σ₀)
      (piecewiseConstChi1 p σ₀ σ₁) σ₀ σ₁ r '' Set.Ici σ₀) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (hpt s hs).le⟩
  refine ⟨hBdd, ?_⟩
  rw [posZetaPerturbation_def]
  refine le_antisymm
    (csSup_le ⟨posZetaWeightPoint p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
      σ₀ σ₁ r σ₀, σ₀, Set.self_mem_Ici, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact (hpt s hs).le)) ?_
  have h0 := le_csSup hBdd (Set.mem_image_of_mem _ (Set.self_mem_Ici : σ₀ ∈ Set.Ici σ₀))
  rwa [hpt σ₀ Set.self_mem_Ici] at h0

/-! ### 3. Counterexamples for the Omitted Tension Term and Uncentered Mixed Derivative -/

/-- Counterexample refuting the printed inextensible-segment reference tension (which omits the
leading `ζ t + τ` term) even with the repaired perturbation norm `posZetaPerturbation` and
`r`-dependent constants: on the unperturbed piecewise-constant stretched solution (`B = 0`), the
inextensible tension at `(0, 0)` is `τ + σ₁² (N₁ - τ)`, strictly exceeding `σ₁_inf² (N₁ - τ)` for
sufficiently small `ε > 0`. -/
theorem posZeta_printed_tension_ref_counterexample (p : StringParams) (hζ : 0 < p.ζ)
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) :
    ¬ (∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, ε < ε₀ →
      ∀ (χ₀ χ₁ N₀ : ℝ → ℝ),
        IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ →
        BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) →
        posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε →
        ∀ (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
          IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ →
          T_plus = p.finalTime ∧
            ∃ σ₁_inf : ℝ, 1 < σ₁_inf ∧ |σ₁_inf / σ₁ - 1| ≤ C * ε ∧
              ∀ t ∈ Set.Ico 0 p.blowupTime, ∀ s ∈ Set.Ico 0 (σ t),
                |N (s, t) * ((p.ζ * (σ t - σ₀) + σ₁_inf * (p.N₁ - p.τ)) ^ 2 /
                  (p.N₁ - (p.ζ * t + p.τ)))⁻¹ - 1| ≤
                  C * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r * (p.blowupTime - t) ^ r) := by
  rintro ⟨ε₀, hε₀, C, hC, hclaim⟩
  have hNτ : 0 < p.N₁ - p.τ := sub_pos.mpr p.hτ_lt_N₁
  have hτ_pos : 0 < p.τ := p.hη_pos.trans p.hη_lt_τ
  have hσ₁_pos : 0 < σ₁ := zero_lt_one.trans hσ₁
  let A : ℝ := σ₁ ^ 2 * (p.N₁ - p.τ)
  have hA_pos : 0 < A := mul_pos (sq_pos_of_pos hσ₁_pos) hNτ
  let δ : ℝ := min 1 (p.τ / (4 * A))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hτ_pos (by positivity))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_tau : δ ≤ p.τ / (4 * A) := min_le_right _ _
  let ε : ℝ := min (ε₀ / 2) (δ / C)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (div_pos hδ_pos hC)
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hCε_le : C * ε ≤ δ := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (ε₀ / 2) (δ / C)) hC.le
    simpa [mul_div_cancel₀ _ hC.ne'] using hmul
  have hdata := piecewiseConst_isShockFrontInitialData p hσ₀ hσ₁
  obtain ⟨hBdd, hB_zero⟩ := piecewiseConst_posZetaPerturbation_zero p hσ₀ hσ₁ (r := r)
  have hB_lt : posZetaPerturbation p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
      σ₀ σ₁ r < ε := by
    rw [hB_zero]; exact hε_pos
  have hmax := piecewiseConst_isMaximalShockSolution p (σ₀ := σ₀) hσ₁
  obtain ⟨_, σ₁_inf, hσ₁_inf, hratio, hN⟩ :=
    hclaim ε hε_lt (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
      (piecewiseConstN0 p σ₀ σ₁) hdata hBdd hB_lt p.finalTime
      (piecewiseConstChi p σ₀ σ₁) (piecewiseConstN p σ₀ σ₁) (piecewiseConstσ p σ₀ σ₁) hmax
  have hN0 := hN 0 ⟨le_rfl, p.blowupTime_pos hζ⟩ 0 ⟨le_rfl, by simpa using hσ₀⟩
  have hN_val : piecewiseConstN p σ₀ σ₁ (0, 0) = p.τ + A := by
    rw [piecewiseConstN_of_lt (by simpa using hσ₀)]
    dsimp only [A]
    simp only [mul_zero, zero_add, piecewiseConstσ_zero, sub_self]
    field_simp [hNτ.ne']
  have href_eq :
      (p.ζ * (piecewiseConstσ p σ₀ σ₁ 0 - σ₀) + σ₁_inf * (p.N₁ - p.τ)) ^ 2 /
        (p.N₁ - (p.ζ * 0 + p.τ)) = σ₁_inf ^ 2 * (p.N₁ - p.τ) := by
    simp only [piecewiseConstσ_zero, sub_self, mul_zero, zero_add]
    field_simp [hNτ.ne']
  rw [hN_val, href_eq, hB_zero, mul_zero, zero_mul] at hN0
  have href_pos : 0 < σ₁_inf ^ 2 * (p.N₁ - p.τ) :=
    mul_pos (sq_pos_of_pos (zero_lt_one.trans hσ₁_inf)) hNτ
  have heq_one : (p.τ + A) * (σ₁_inf ^ 2 * (p.N₁ - p.τ))⁻¹ = 1 :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hN0)
  have hEq : p.τ + A = σ₁_inf ^ 2 * (p.N₁ - p.τ) := by
    have hmul := congrArg (· * (σ₁_inf ^ 2 * (p.N₁ - p.τ))) heq_one
    rw [mul_assoc, inv_mul_cancel₀ href_pos.ne', mul_one, one_mul] at hmul
    exact hmul
  have hσ₁_inf_le : σ₁_inf ≤ (1 + δ) * σ₁ := by
    have h1 : σ₁_inf / σ₁ - 1 ≤ δ := (abs_le.mp hratio).2.trans hCε_le
    have h2 : σ₁_inf / σ₁ ≤ 1 + δ := by linarith only [h1]
    exact (div_le_iff₀ hσ₁_pos).mp h2
  have hsq_le : σ₁_inf ^ 2 ≤ (1 + δ) ^ 2 * σ₁ ^ 2 := by
    have hnn : 0 ≤ σ₁_inf := by linarith only [hσ₁_inf]
    have hmul := mul_self_le_mul_self hnn hσ₁_inf_le
    linarith only [hmul, show ((1 + δ) * σ₁) * ((1 + δ) * σ₁) = (1 + δ) ^ 2 * σ₁ ^ 2 by ring,
      show σ₁_inf * σ₁_inf = σ₁_inf ^ 2 by ring]
  have href_le : σ₁_inf ^ 2 * (p.N₁ - p.τ) ≤ (1 + δ) ^ 2 * A := by
    dsimp only [A]
    have hmul := mul_le_mul_of_nonneg_right hsq_le hNτ.le
    linarith only [hmul,
      show (1 + δ) ^ 2 * σ₁ ^ 2 * (p.N₁ - p.τ) = (1 + δ) ^ 2 * (σ₁ ^ 2 * (p.N₁ - p.τ)) by ring]
  have hsq_bound : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by
    nlinarith only [hδ_pos, hδ_le_one]
  have hδA_le : δ * A ≤ p.τ / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hδ_le_tau hA_pos.le
    have hsimp : p.τ / (4 * A) * A = p.τ / 4 := by field_simp [hA_pos.ne']
    linarith only [hmul, hsimp]
  have hlt : (1 + δ) ^ 2 * A < p.τ + A := by
    have h1 : (1 + δ) ^ 2 * A ≤ (1 + 3 * δ) * A := mul_le_mul_of_nonneg_right hsq_bound hA_pos.le
    linarith only [h1, hδA_le, hτ_pos]
  linarith only [hEq, href_le, hlt]

/-- Counterexample refuting the printed uncentered mixed-derivative bound (writing `|χ_{st}|`
instead of `|χ_{st} - ζ|`) even with the repaired perturbation norm `posZetaPerturbation` and
`r`-dependent constants: on the unperturbed piecewise-constant stretched solution (`B = 0`),
`∂_t ∂_s χ(σ₀, 0) = ζ > 0`, yielding a strictly positive left-hand side against `C * 0 = 0`. -/
theorem posZeta_printed_mixed_deriv_counterexample (p : StringParams) (hζ : 0 < p.ζ)
    {σ₀ σ₁ r : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) :
    ¬ (∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, ε < ε₀ →
      ∀ (χ₀ χ₁ N₀ : ℝ → ℝ),
        IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ →
        BddAbove (posZetaWeightPoint p χ₀ χ₁ σ₀ σ₁ r '' Set.Ici σ₀) →
        posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r < ε →
        ∀ (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
          IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ →
          T_plus = p.finalTime ∧
            ∀ t ∈ Set.Ico 0 p.blowupTime, ∀ s ∈ Set.Ici (σ t),
              s ^ (r + 2) *
                (|partialS (extensibleRegion σ (Set.Ico 0 p.blowupTime))
                    (partialS (extensibleRegion σ (Set.Ico 0 p.blowupTime)) χ) (s, t)| +
                 |partialT (extensibleRegion σ (Set.Ico 0 p.blowupTime))
                    (partialS (extensibleRegion σ (Set.Ico 0 p.blowupTime)) χ) (s, t)|) ≤
                C * posZetaPerturbation p χ₀ χ₁ σ₀ σ₁ r) := by
  rintro ⟨ε₀, hε₀, C, _, hclaim⟩
  have hdata := piecewiseConst_isShockFrontInitialData p hσ₀ hσ₁
  obtain ⟨hBdd, hB_zero⟩ := piecewiseConst_posZetaPerturbation_zero p hσ₀ hσ₁ (r := r)
  have hB_lt : posZetaPerturbation p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
      σ₀ σ₁ r < ε₀ / 2 := by
    rw [hB_zero]; exact half_pos hε₀
  have hmax := piecewiseConst_isMaximalShockSolution p (σ₀ := σ₀) hσ₁
  obtain ⟨_, hbd⟩ :=
    hclaim (ε₀ / 2) (half_lt_self hε₀) (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
      (piecewiseConstN0 p σ₀ σ₁) hdata hBdd hB_lt p.finalTime
      (piecewiseConstChi p σ₀ σ₁) (piecewiseConstN p σ₀ σ₁) (piecewiseConstσ p σ₀ σ₁) hmax
  have hpt := hbd 0 ⟨le_rfl, p.blowupTime_pos hζ⟩ σ₀ (by simp)
  rw [hB_zero, mul_zero] at hpt
  have hsol_ico : IsShockSolutionOnIco p (piecewiseConstChi0 p σ₀) (piecewiseConstChi1 p σ₀ σ₁)
      (piecewiseConstN0 p σ₀ σ₁) σ₀ (p.blowupTime : WithTop ℝ)
      (piecewiseConstChi p σ₀ σ₁) (piecewiseConstN p σ₀ σ₁) (piecewiseConstσ p σ₀ σ₁) := by
    simpa [p.finalTime_of_ζ_pos hζ] using piecewiseConst_isShockSolutionOnIco p (σ₀ := σ₀) hσ₁
  have hpart := ico_extensibleRegion_partials_eq_barChi hsol_ico (s := σ₀) le_rfl
    (p.blowupTime_pos hζ) (by simp)
  obtain ⟨_, hχ₀_d2, _, hχ₁_d1⟩ := piecewiseConst_initial_derivs p hσ₀ hσ₁
  have hmixed :
      partialT (extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Ico 0 p.blowupTime))
        (partialS (extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Ico 0 p.blowupTime))
          (piecewiseConstChi p σ₀ σ₁)) (σ₀, 0) = p.ζ := by
    rw [hpart.2.2.2, fderiv_fderiv_barChi_one_zero_zero_one hdata.hχ₀_smooth hdata.hχ₁_smooth
      le_rfl (by simp)]
    simp only [add_zero, sub_zero, hχ₀_d2 σ₀ Set.self_mem_Ici, hχ₁_d1 σ₀ Set.self_mem_Ici]
    ring
  rw [hmixed, abs_of_pos hζ] at hpt
  have hpow_pos : 0 < σ₀ ^ (r + 2) := Real.rpow_pos_of_pos hσ₀ (r + 2)
  have hsum_pos : 0 < |partialS (extensibleRegion (piecewiseConstσ p σ₀ σ₁)
      (Set.Ico 0 p.blowupTime))
      (partialS (extensibleRegion (piecewiseConstσ p σ₀ σ₁) (Set.Ico 0 p.blowupTime))
        (piecewiseConstChi p σ₀ σ₁)) (σ₀, 0)| + p.ζ :=
    add_pos_of_nonneg_of_pos (abs_nonneg _) hζ
  linarith only [hpt, mul_pos hpow_pos hsum_pos]

/-! ### 4. Counterexample for `r`-Independent Constants `(ε₀, C)` -/

/-- Counterexample showing that in the positive-`ζ` stability theorem, the constants `ε₀ > 0` and
`C > 0` cannot be chosen independently of the decay exponent `r > 0`, even with the repaired
perturbation norm, reference tension, and centered mixed-derivative bound. For any candidate
`ε₀ > 0` and `C > 0`, choosing a sufficiently large exponent `r ≥ 1` and a small power-law velocity
perturbation `δ s ^ (-r - 1)` on `StringParams.examplePosZeta` violates the weighted second-order
estimate at `t = 1/4, s = σ(1/4)`. -/
theorem posZeta_quantifier_order_counterexample :
    ¬ (∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, ε < ε₀ →
      ∀ (r : ℝ), 0 < r →
        ∀ (χ₀ χ₁ N₀ : ℝ → ℝ),
          IsShockFrontInitialData StringParams.examplePosZeta χ₀ χ₁ N₀ 1 →
          BddAbove (posZetaWeightPoint StringParams.examplePosZeta χ₀ χ₁ 1 2 r ''
            Set.Ici 1) →
          posZetaPerturbation StringParams.examplePosZeta χ₀ χ₁ 1 2 r < ε →
          ∀ (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
            IsMaximalShockSolution StringParams.examplePosZeta χ₀ χ₁ N₀ 1 T_plus χ N σ →
            T_plus = StringParams.examplePosZeta.finalTime ∧
              ∃ σ₁_inf : ℝ, 1 < σ₁_inf ∧ |σ₁_inf / 2 - 1| ≤ C * ε ∧
                let B := posZetaPerturbation StringParams.examplePosZeta χ₀ χ₁ 1 2 r
                let E := extensibleRegion σ (Set.Ico 0 StringParams.examplePosZeta.blowupTime)
                ∀ t ∈ Set.Ico 0 StringParams.examplePosZeta.blowupTime,
                  (∀ s ∈ Set.Ici (σ t),
                    s ^ (r + 2) * (|partialS E (partialS E χ) (s, t)| +
                      |partialT E (partialS E χ) (s, t) -
                        StringParams.examplePosZeta.ζ|) ≤ C * B) ∧
                  (∀ s ∈ Set.Ici (σ t),
                    |partialS E χ (s, t) -
                        (StringParams.examplePosZeta.ζ * t + StringParams.examplePosZeta.τ)| +
                      |partialT E χ (s, t) -
                        (StringParams.examplePosZeta.ζ * (s - 1) +
                          σ₁_inf * (StringParams.examplePosZeta.N₁ -
                            StringParams.examplePosZeta.τ))| ≤
                      C * B * (StringParams.examplePosZeta.blowupTime - t) ^ (1 + r)) ∧
                  |derivWithin σ (Set.Ico 0 StringParams.examplePosZeta.blowupTime) t *
                      ((StringParams.examplePosZeta.ζ * (σ t - 1) +
                          σ₁_inf * (StringParams.examplePosZeta.N₁ -
                            StringParams.examplePosZeta.τ)) /
                        (StringParams.examplePosZeta.N₁ -
                          (StringParams.examplePosZeta.ζ * t +
                            StringParams.examplePosZeta.τ)))⁻¹ - 1| ≤
                    C * B * (StringParams.examplePosZeta.blowupTime - t) ^ r ∧
                  (∀ s ∈ Set.Ico 0 (σ t),
                    |N (s, t) * (StringParams.examplePosZeta.ζ * t +
                        StringParams.examplePosZeta.τ +
                        (StringParams.examplePosZeta.ζ * (σ t - 1) +
                          σ₁_inf * (StringParams.examplePosZeta.N₁ -
                            StringParams.examplePosZeta.τ)) ^ 2 /
                          (StringParams.examplePosZeta.N₁ -
                            (StringParams.examplePosZeta.ζ * t +
                              StringParams.examplePosZeta.τ)))⁻¹ - 1| ≤
                      C * B * (StringParams.examplePosZeta.blowupTime - t) ^ r)) := by
  rintro ⟨ε₀, hε₀, C, _, hclaim⟩
  let p := StringParams.examplePosZeta
  have hp_blowup : p.blowupTime = 1 := by
    rw [StringParams.blowupTime_def]
    simp only [p, StringParams.examplePosZeta_N₁, StringParams.examplePosZeta_τ,
      StringParams.examplePosZeta_ζ]
    norm_num
  have hpow_lim : Tendsto (fun n : ℕ ↦ (10 / 9 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N_nat, hN_ge, hN_gt⟩ :=
    ((eventually_ge_atTop 1).and (hpow_lim.eventually (eventually_gt_atTop (4 * C)))).exists
  set r : ℝ := (N_nat : ℝ)
  have hr_ge : 1 ≤ r := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num]
    exact Nat.cast_le.mpr hN_ge
  have hr : 0 < r := by linarith only [hr_ge]
  have hgrowth : C < (1 / 4 : ℝ) * (10 / 9 : ℝ) ^ (r + 2) := by
    rw [show r + 2 = ((N_nat + 2 : ℕ) : ℝ) by push_cast [r]; ring, Real.rpow_natCast]
    have hstep : (10 / 9 : ℝ) ^ N_nat ≤ (10 / 9 : ℝ) ^ (N_nat + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [hN_gt, hstep]
  set ε : ℝ := min (ε₀ / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) one_pos
  have hε_lt₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_le : ε ≤ 1 := min_le_right _ _
  set δ : ℝ := ε / (2 * (r + 2))
  have hδ_pos : 0 < δ := div_pos hε_pos (by linarith only [hr])
  have hδ_le_one : δ ≤ 1 := by
    rw [show δ = ε / (2 * (r + 2)) from rfl, div_le_one (by linarith only [hr])]
    linarith only [hε_le, hr_ge]
  let χ₀ : ℝ → ℝ := simpleInitialChi0 p 1
  let χ₁_ext : ℝ → ℝ := fun s ↦ (s - 1) + 2 + δ * s ^ (-r - 1)
  let χ₁ : ℝ → ℝ := simpleInitialChi1 1 χ₁_ext
  let N₀ : ℝ → ℝ := simpleInitialN0 p 1 χ₁_ext
  have hχ₁_ext_c1 : ContDiffOn ℝ 1 χ₁_ext (Set.Ici 1) :=
    ((contDiffOn_id.sub contDiffOn_const).add contDiffOn_const).add
      (contDiffOn_const.mul fun s hs ↦
        (Real.contDiffAt_rpow_const
          (Or.inl (lt_of_lt_of_le one_pos (Set.mem_Ici.mp hs)).ne')).contDiffWithinAt)
  have hχ₁_ext_deriv : ∀ s ∈ Set.Ici (1 : ℝ),
      derivWithin χ₁_ext (Set.Ici 1) s = 1 - δ * (r + 1) * s ^ (-r - 2) := fun s hs ↦ by
    have hs0 : s ≠ 0 := by rw [Set.mem_Ici] at hs; linarith only [hs]
    have hlin : HasDerivAt (fun x : ℝ ↦ (x - 1) + 2) 1 s := by
      simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).add_const (2 : ℝ)
    have hpow : HasDerivAt (fun x : ℝ ↦ δ * x ^ (-r - 1))
        (-(δ * (r + 1) * s ^ (-r - 2))) s := by
      refine ((Real.hasDerivAt_rpow_const (p := -r - 1) (Or.inl hs0)).const_mul δ).congr_deriv ?_
      rw [show (-r - 1) - 1 = -r - 2 by ring]; ring
    exact ((hlin.fun_add hpow).congr_deriv (by ring)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 1 s hs)
  have hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ 1 := by
    apply simpleInitialData_isShockFrontInitialData p one_pos hχ₁_ext_c1
    · have hpow : Tendsto (fun s : ℝ ↦ s ^ (-r - 2)) atTop (nhds 0) := by
        simpa [show -(r + 2) = -r - 2 by ring] using
          tendsto_rpow_neg_atTop (by linarith only [hr] : 0 < r + 2)
      have hlim : Tendsto (fun s : ℝ ↦ 1 - δ * (r + 1) * s ^ (-r - 2)) atTop (nhds 1) := by
        simpa [mul_assoc] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := δ * (r + 1))).mul hpow)
      rw [StringParams.examplePosZeta_ζ]
      exact hlim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun s hs ↦
        (hχ₁_ext_deriv s hs).symm)
    · dsimp only [χ₁_ext, p]
      simp only [StringParams.examplePosZeta_N₁, StringParams.examplePosZeta_τ, Real.one_rpow,
        mul_one]
      linarith only [hδ_pos]
  have hχ₀_d1 : ∀ s ∈ Set.Ici (1 : ℝ), derivWithin χ₀ (Set.Ici 1) s = 1 := fun s hs ↦ by
    rw [← hdata.hN₀_eq s hs]
    simp [N₀, simpleInitialN0_def, not_lt.mpr (Set.mem_Ici.mp hs), p]
  have hχ₀_d2 : ∀ s ∈ Set.Ici (1 : ℝ),
      derivWithin (derivWithin χ₀ (Set.Ici 1)) (Set.Ici 1) s = 0 := fun s hs ↦ by
    rw [derivWithin_congr (fun x hx ↦ hχ₀_d1 x hx) (hχ₀_d1 s hs)]
    exact (hasDerivWithinAt_const s (Set.Ici 1) (1 : ℝ)).derivWithin (uniqueDiffOn_Ici 1 s hs)
  have hχ₁_eq : Set.EqOn χ₁ χ₁_ext (Set.Ici 1) := fun s hs ↦ by
    dsimp only [χ₁]; rw [simpleInitialChi1_def]; simp [not_lt.mpr (Set.mem_Ici.mp hs)]
  have hχ₁_d1 : ∀ s ∈ Set.Ici (1 : ℝ),
      derivWithin χ₁ (Set.Ici 1) s = 1 - δ * (r + 1) * s ^ (-r - 2) := fun s hs ↦ by
    rw [derivWithin_congr hχ₁_eq (hχ₁_eq hs)]; exact hχ₁_ext_deriv s hs
  have hwt_val : ∀ s ∈ Set.Ici (1 : ℝ),
      posZetaWeightPoint p χ₀ χ₁ 1 2 r s = δ * s ^ (-r - 1) + δ * (r + 1) := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith only [Set.mem_Ici.mp hs]
    rw [posZetaWeightPoint_def, hχ₀_d1 s hs, hχ₀_d2 s hs, hχ₁_eq hs, hχ₁_d1 s hs]
    dsimp only [χ₁_ext, p]
    simp only [StringParams.examplePosZeta_τ, StringParams.examplePosZeta_N₁,
      StringParams.examplePosZeta_ζ]
    have hcancel : s ^ (r + 2) * s ^ (-r - 2) = 1 := by
      rw [← Real.rpow_add hs_pos]; ring_nf; exact Real.rpow_zero s
    rw [sub_self, abs_zero, mul_zero, add_zero, zero_add,
      show s - 1 + 2 + δ * s ^ (-r - 1) - (1 * (s - 1) + 2 * (2 - 1)) =
        δ * s ^ (-r - 1) by ring,
      abs_of_pos (mul_pos hδ_pos (Real.rpow_pos_of_pos hs_pos (-r - 1))),
      show 1 - δ * (r + 1) * s ^ (-r - 2) - 1 = -(δ * (r + 1) * s ^ (-r - 2)) by ring,
      abs_neg, abs_of_pos (mul_pos (mul_pos hδ_pos (by linarith only [hr]))
        (Real.rpow_pos_of_pos hs_pos (-r - 2)))]
    calc δ * s ^ (-r - 1) + s ^ (r + 2) * (δ * (r + 1) * s ^ (-r - 2))
        = δ * s ^ (-r - 1) + δ * (r + 1) * (s ^ (r + 2) * s ^ (-r - 2)) := by ring
      _ = δ * s ^ (-r - 1) + δ * (r + 1) := by rw [hcancel, mul_one]
  have hwt_le : ∀ s ∈ Set.Ici (1 : ℝ),
      posZetaWeightPoint p χ₀ χ₁ 1 2 r s ≤ δ * (r + 2) := fun s hs ↦ by
    rw [hwt_val s hs]
    have hpow : s ^ (-r - 1) ≤ 1 := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos one_pos (Set.mem_Ici.mp hs) (by linarith only [hr])
    linarith only [mul_le_mul_of_nonneg_left hpow hδ_pos.le]
  have hBdd : BddAbove (posZetaWeightPoint p χ₀ χ₁ 1 2 r '' Set.Ici 1) :=
    ⟨δ * (r + 2), by rintro _ ⟨s, hs, rfl⟩; exact hwt_le s hs⟩
  set B := posZetaPerturbation p χ₀ χ₁ 1 2 r
  have hB_eq_δ : B = δ * (r + 2) := by
    rw [show B = posZetaPerturbation p χ₀ χ₁ 1 2 r from rfl, posZetaPerturbation_def]
    refine le_antisymm
      (csSup_le ⟨posZetaWeightPoint p χ₀ χ₁ 1 2 r 1, 1, Set.self_mem_Ici, rfl⟩
        (by rintro _ ⟨s, hs, rfl⟩; exact hwt_le s hs)) ?_
    have h1 := le_csSup hBdd (Set.mem_image_of_mem _ (Set.self_mem_Ici : (1 : ℝ) ∈ Set.Ici 1))
    rw [hwt_val 1 Set.self_mem_Ici, Real.one_rpow] at h1
    linarith only [h1]
  have hB_eq : B = ε / 2 := by
    rw [hB_eq_δ]; dsimp only [δ]; field_simp [(by linarith only [hr] : r + 2 ≠ 0)]
  have hB_lt : B < ε := by rw [hB_eq]; linarith only [hε_pos]
  obtain ⟨T_plus, _, _, χ, N, σ, hmax⟩ := maximal_shock_solution_exists hdata
  obtain ⟨hT_eq, _, _, _, hbounds⟩ :=
    hclaim ε hε_lt₀ r hr χ₀ χ₁ N₀ hdata hBdd hB_lt T_plus χ N σ hmax
  have hico : IsShockSolutionOnIco p χ₀ χ₁ N₀ 1 ((1 : ℝ) : WithTop ℝ) χ N σ := by
    have hfin : p.finalTime = ((1 : ℝ) : WithTop ℝ) := by
      rw [p.finalTime_of_ζ_pos (by simp [p]), hp_blowup]
    have htmp := hmax.isShockSolutionOnIco
    rw [hT_eq, hfin] at htmp
    exact htmp
  have hsol_quarter := hico.on_Icc (by norm_num : (0 : ℝ) < 1 / 4)
    (WithTop.coe_lt_coe.mpr (by norm_num : (1 / 4 : ℝ) < 1))
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (-(4 / 3 : ℝ) * τ) * (σ τ + 2)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (1 / 4)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hsol_quarter.hσ_smooth.continuousOn.add continuousOn_const)
  have hφ_deriv : ∀ τ ∈ Set.Ioo (0 : ℝ) (1 / 4),
      HasDerivAt φ (Real.exp (-(4 / 3 : ℝ) * τ) * (deriv σ τ - (4 / 3 : ℝ) * (σ τ + 2))) τ := by
    intro τ hτ
    have hτ_lt : (τ : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ) :=
      WithTop.coe_lt_coe.mpr (by linarith only [hτ.2])
    have hσ_hd := hico.hasDerivAt_σ hτ.1 hτ_lt
    have hexp_hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-(4 / 3 : ℝ) * x))
        (Real.exp (-(4 / 3 : ℝ) * τ) * (-(4 / 3 : ℝ))) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-(4 / 3 : ℝ))).exp
    have hsum_hd : HasDerivAt (fun x : ℝ ↦ σ x + 2) (deriv σ τ) τ :=
      (hσ_hd.deriv.symm ▸ hσ_hd).add_const (2 : ℝ)
    exact (hexp_hd.mul hsum_hd).congr_deriv (by ring)
  have hφ_nonpos : ∀ τ ∈ interior (Set.Icc (0 : ℝ) (1 / 4)), deriv φ τ ≤ 0 := by
    rw [interior_Icc]
    intro τ hτ
    rw [(hφ_deriv τ hτ).deriv]
    have hτ_lt : (τ : WithTop ℝ) < ((1 : ℝ) : WithTop ℝ) :=
      WithTop.coe_lt_coe.mpr (by linarith only [hτ.2])
    have hst : 1 ≤ σ τ - τ := hico.σ_sub_t_ge hτ.1.le hτ_lt
    have hplus : 1 ≤ σ τ + τ := by linarith only [hst, hτ.1]
    have hS : fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (1, 0) =
        1 + τ + (δ / 2) * ((σ τ + τ) ^ (-r - 1) - (σ τ - τ) ^ (-r - 1)) := by
      rw [fderiv_barChi_one_zero hdata.hχ₀_smooth hdata.hχ₁_smooth hτ.1.le hst,
        hχ₀_d1 (σ τ + τ) hplus, hχ₀_d1 (σ τ - τ) hst, hχ₁_eq hplus, hχ₁_eq hst]
      dsimp only [χ₁_ext]; ring
    have hT : fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (0, 1) =
        σ τ + 1 + (δ / 2) * ((σ τ + τ) ^ (-r - 1) + (σ τ - τ) ^ (-r - 1)) := by
      rw [fderiv_barChi_zero_one hdata.hχ₀_smooth hdata.hχ₁_smooth hτ.1.le hst,
        hχ₀_d1 (σ τ + τ) hplus, hχ₀_d1 (σ τ - τ) hst, hχ₁_eq hplus, hχ₁_eq hst]
      dsimp only [χ₁_ext]; ring
    have hpow_le : (σ τ + τ) ^ (-r - 1) ≤ (σ τ - τ) ^ (-r - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hst]) (by linarith only [hτ.1])
        (by linarith only [hr])
    have hpow_le_one : (σ τ - τ) ^ (-r - 1) ≤ 1 := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos one_pos hst (by linarith only [hr])
    have hS_le : fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (1, 0) ≤ 5 / 4 := by
      rw [hS]
      linarith only [hτ.2,
        mul_nonpos_of_nonneg_of_nonpos (half_pos hδ_pos).le (sub_nonpos.mpr hpow_le)]
    have hT_le : fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (0, 1) ≤ σ τ + 2 := by
      rw [hT]
      have hsum_le : (σ τ + τ) ^ (-r - 1) + (σ τ - τ) ^ (-r - 1) ≤ 2 := by
        linarith only [hpow_le, hpow_le_one]
      have hmul : (δ / 2) * ((σ τ + τ) ^ (-r - 1) + (σ τ - τ) ^ (-r - 1)) ≤ δ := by
        linarith only [mul_le_mul_of_nonneg_left hsum_le (half_pos hδ_pos).le]
      linarith only [hmul, hδ_le_one]
    have hden_ge : (3 / 4 : ℝ) ≤ p.N₁ - fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (1, 0) := by
      simp only [p, StringParams.examplePosZeta_N₁]; linarith only [hS_le]
    have hT_nn : 0 ≤ fderiv ℝ (barChi χ₀ χ₁ 1) (σ τ, τ) (0, 1) := by
      rw [hT]
      have hadd_nn : 0 ≤ (σ τ + τ) ^ (-r - 1) + (σ τ - τ) ^ (-r - 1) :=
        add_nonneg (Real.rpow_nonneg (by linarith only [hplus]) _)
          (Real.rpow_nonneg (by linarith only [hst]) _)
      linarith only [hst, hτ.1, mul_nonneg (half_pos hδ_pos).le hadd_nn]
    have hderiv_le : deriv σ τ ≤ (4 / 3 : ℝ) * (σ τ + 2) := by
      rw [hico.deriv_σ_eq_barChi hτ.1 hτ_lt]
      have h1 := (div_le_div_of_nonneg_left hT_nn (by norm_num : (0 : ℝ) < 3 / 4) hden_ge).trans
        (div_le_div_of_nonneg_right hT_le (by norm_num : (0 : ℝ) ≤ 3 / 4))
      linarith only [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [hderiv_le])
  have hφ_anti : AntitoneOn φ (Set.Icc 0 (1 / 4)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 4)) hφ_cont
      (fun τ hτ ↦
        (hφ_deriv τ (by rwa [interior_Icc] at hτ)).differentiableAt.differentiableWithinAt)
      hφ_nonpos
  have hφ_le := hφ_anti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  set s := σ (1 / 4)
  have hst_q : 1 ≤ s - 1 / 4 :=
    hico.σ_sub_t_ge (by norm_num) (WithTop.coe_lt_coe.mpr (by norm_num))
  have hs_le : s ≤ 5 / 2 := by
    have hφ0 : φ 0 = 3 := by
      dsimp only [φ]
      rw [hsol_quarter.hσ_zero, mul_zero, Real.exp_zero, one_mul]
      norm_num
    have hφq : φ (1 / 4) = Real.exp (-(1 / 3 : ℝ)) * (s + 2) := by
      dsimp only [φ, s]; ring_nf
    have hexp_lb : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith only [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have hs2_nn : 0 ≤ s + 2 := by linarith only [hst_q]
    have hmul := mul_le_mul_of_nonneg_right hexp_lb hs2_nn
    rw [hφ0, hφq] at hφ_le
    linarith only [hmul, hφ_le]
  set E := extensibleRegion σ (Set.Ico 0 p.blowupTime)
  have hE_q := (hbounds (1 / 4) ⟨by norm_num, by rw [hp_blowup]; norm_num⟩).1 s Set.self_mem_Ici
  have hpart := ico_extensibleRegion_partials_eq_barChi hico (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) (le_refl s)
  have hplus_q : 1 ≤ s + 1 / 4 := by linarith only [hst_q]
  have hmixed_eq : partialT E (partialS E χ) (s, 1 / 4) - p.ζ =
      -(δ * (r + 1) / 2) * ((s + 1 / 4) ^ (-r - 2) + (s - 1 / 4) ^ (-r - 2)) := by
    have hE_eq : E = extensibleRegion σ (Set.Ico 0 1) := by dsimp only [E]; rw [hp_blowup]
    rw [hE_eq, hpart.2.2.2, fderiv_fderiv_barChi_one_zero_zero_one hdata.hχ₀_smooth hdata.hχ₁_smooth
      (by norm_num : (0 : ℝ) ≤ 1 / 4) hst_q, hχ₀_d2 (s + 1 / 4) hplus_q,
      hχ₀_d2 (s - 1 / 4) hst_q, hχ₁_d1 (s + 1 / 4) hplus_q, hχ₁_d1 (s - 1 / 4) hst_q]
    simp only [p, StringParams.examplePosZeta_ζ]; ring
  have hmixed_lb : (δ * (r + 1) / 2) * (s - 1 / 4) ^ (-r - 2) ≤
      |partialT E (partialS E χ) (s, 1 / 4) - p.ζ| := by
    rw [hmixed_eq, neg_mul, abs_neg]
    have h1 : 0 ≤ (s + 1 / 4) ^ (-r - 2) := Real.rpow_nonneg (by linarith only [hplus_q]) _
    have h2 : 0 ≤ (s - 1 / 4) ^ (-r - 2) := Real.rpow_nonneg (by linarith only [hst_q]) _
    rw [abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg h1 h2))]
    have hterm1 : 0 ≤ (δ * (r + 1) / 2) * (s + 1 / 4) ^ (-r - 2) := mul_nonneg (by positivity) h1
    linarith only [hterm1]
  have hs_pos : 0 < s := by linarith only [hst_q]
  have hsq_pos : 0 < s - 1 / 4 := by linarith only [hst_q]
  have hpow_ratio : (10 / 9 : ℝ) ^ (r + 2) ≤ s ^ (r + 2) * (s - 1 / 4) ^ (-r - 2) := by
    have hratio_ge : 10 / 9 ≤ s / (s - 1 / 4) := by
      rw [div_le_div_iff₀ (by norm_num) hsq_pos]; linarith only [hs_le]
    have hinv : (s - 1 / 4) ^ (-r - 2) = ((s - 1 / 4) ^ (r + 2))⁻¹ := by
      rw [show -r - 2 = -(r + 2) by ring, Real.rpow_neg hsq_pos.le]
    have hle : (10 / 9 : ℝ) ^ (r + 2) ≤ (s / (s - 1 / 4)) ^ (r + 2) :=
      Real.rpow_le_rpow (by norm_num) hratio_ge (by linarith only [hr])
    rwa [Real.div_rpow hs_pos.le hsq_pos.le (r + 2), div_eq_mul_inv (s ^ (r + 2)), ← hinv] at hle
  have hB_pos : 0 < B := by rw [hB_eq]; exact half_pos hε_pos
  have hqtr_B : B / 4 ≤ δ * (r + 1) / 2 := by
    rw [hB_eq_δ]; nlinarith only [hδ_pos, hr_ge]
  have hstrict : C * B < (B / 4) * (10 / 9 : ℝ) ^ (r + 2) := by
    have hmul := mul_lt_mul_of_pos_right hgrowth hB_pos
    linarith only [hmul,
      show ((1 / 4 : ℝ) * (10 / 9 : ℝ) ^ (r + 2)) * B = (B / 4) * (10 / 9 : ℝ) ^ (r + 2) by ring]
  have hmul1 : (B / 4) * (10 / 9 : ℝ) ^ (r + 2) ≤
      (δ * (r + 1) / 2) * (s ^ (r + 2) * (s - 1 / 4) ^ (-r - 2)) :=
    mul_le_mul hqtr_B hpow_ratio (by positivity) (by positivity)
  have hss_nn : 0 ≤ |partialS E (partialS E χ) (s, 1 / 4)| := abs_nonneg _
  have hmul2 : s ^ (r + 2) * ((δ * (r + 1) / 2) * (s - 1 / 4) ^ (-r - 2)) ≤
      s ^ (r + 2) * (|partialS E (partialS E χ) (s, 1 / 4)| +
        |partialT E (partialS E χ) (s, 1 / 4) - p.ζ|) :=
    mul_le_mul_of_nonneg_left (by linarith only [hmixed_lb, hss_nn])
      (Real.rpow_nonneg hs_pos.le (r + 2))
  have heq : (δ * (r + 1) / 2) * (s ^ (r + 2) * (s - 1 / 4) ^ (-r - 2)) =
      s ^ (r + 2) * ((δ * (r + 1) / 2) * (s - 1 / 4) ^ (-r - 2)) := by ring
  change s ^ (r + 2) * (|partialS E (partialS E χ) (s, 1 / 4)| +
    |partialT E (partialS E χ) (s, 1 / 4) - p.ζ|) ≤ C * B at hE_q
  linarith only [hE_q, hstrict, hmul1, hmul2, heq]

end

end Papers.arxiv_2102_07600
