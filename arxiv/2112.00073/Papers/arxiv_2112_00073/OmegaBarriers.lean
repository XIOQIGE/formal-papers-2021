module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.OmegaNullclines

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Barrier Arguments and Winding-Number Bounds for the `Ω`-Cylinder System

This module formalizes Section 3.5 (Propositions 3.19–3.21) of Kiessling, Ling, and
Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

1. **Admissible `λ` parameter regimes**: `IsNegLamOmegaRegime` and `IsPosLamOmegaRegime`.
2. **Uniqueness of saddles connectors in `E`**: Proposition 3.19
   (`unique_omega_saddle_connector`), showing that for any `N : ℤ` at most one energy
   `E ∈ (0, 1)` admits a saddles connector of winding number `N`.
3. **Horizontal barriers and winding-number lower bounds**: Proposition 3.20
   (`omega_horiz_barrier_neg`, `omega_horiz_barrier_pos`, `omega_windingNumber_ge_zero`,
   `omega_windingNumber_ge_one`), showing `g_E(ξ, ±π/2) < 0` and hence `w_E ≥ 0` (`λ < 0`) or
   `w_E ≥ 1` (`λ > 0`).
4. **Small-energy linear barriers**: Proposition 3.21 (`omega_winding_small_E_neg`,
   `omega_winding_small_E_pos`), showing `w_E = 0` (`λ < 0`) and `w_E = 1` (`λ > 0`) for all
   sufficiently small `E > 0`.

## Main declarations

* `IsNegLamOmegaRegime`, `IsPosLamOmegaRegime`.
* `unique_omega_saddle_connector`.
* `omega_horiz_barrier_neg`, `omega_horiz_barrier_pos`, `omega_windingNumber_ge_zero`,
  `omega_windingNumber_ge_one`.
* `omega_winding_small_E_neg`, `omega_winding_small_E_pos`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.5:
  Propositions `\label{unique omega prop}` (Prop. 3.19), `\label{horiz barr prop}`
  (Prop. 3.20), and `\label{Omega winding leq 0 prop}` (Prop. 3.21).
-/

@[expose] public section

open Filter Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

private lemma omegaFieldRHS_eq (a γ κ lam E ξ Ω : ℝ) :
    omegaFieldRHS a γ κ lam E ξ Ω =
      2 * a * Real.sin ξ * Real.cos Ω + 2 * lam * Real.cos ξ * Real.sin Ω +
        2 * γ * Real.sin ξ * Real.cos ξ + 2 * κ * Real.cos ξ ^ 2 - 2 * a * E := rfl

/-! ### 1. Admissible `λ` Parameter Regimes -/

/-- Admissible negative-`λ` parameter regime: `λ ≤ -1/2 - κ + a` for `κ > 0` and
`λ ≤ -1/2 + κ` for `κ < 0`. -/
def IsNegLamOmegaRegime (a κ lam : ℝ) : Prop :=
  (0 < κ → lam ≤ -(1 / 2) - κ + a) ∧ (κ < 0 → lam ≤ -(1 / 2) + κ)

/-- Admissible positive-`λ` parameter regime: `λ ≥ 1/2 + κ - a` for `κ > 0` and
`λ ≥ 1/2 - κ - a` for `κ < 0`. -/
def IsPosLamOmegaRegime (a κ lam : ℝ) : Prop :=
  (0 < κ → 1 / 2 + κ - a ≤ lam) ∧ (κ < 0 → 1 / 2 - κ - a ≤ lam)

lemma isNegLamOmegaRegime_def (a κ lam : ℝ) :
    IsNegLamOmegaRegime a κ lam ↔
      (0 < κ → lam ≤ -(1 / 2) - κ + a) ∧ (κ < 0 → lam ≤ -(1 / 2) + κ) := Iff.rfl

lemma isPosLamOmegaRegime_def (a κ lam : ℝ) :
    IsPosLamOmegaRegime a κ lam ↔
      (0 < κ → 1 / 2 + κ - a ≤ lam) ∧ (κ < 0 → 1 / 2 - κ - a ≤ lam) := Iff.rfl

lemma IsNegLamOmegaRegime.le_neg_half_sub_abs_add {a κ lam : ℝ}
    (ha : 0 ≤ a) (hκ : IsHalfInt κ) (h : IsNegLamOmegaRegime a κ lam) :
    lam ≤ -(1 / 2) - |κ| + a := by
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg]
    linarith [h.2 hneg]
  · exact absurd rfl hκ.ne_zero
  · rw [abs_of_pos hpos]
    exact h.1 hpos

lemma IsNegLamOmegaRegime.neg {a κ lam : ℝ}
    (ha : a < 1 / 2) (hκ : IsHalfInt κ) (h : IsNegLamOmegaRegime a κ lam) :
    lam < 0 := by
  have habs := hκ.abs_ge_half
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg] at habs
    linarith [h.2 hneg]
  · exact absurd rfl hκ.ne_zero
  · rw [abs_of_pos hpos] at habs
    linarith [h.1 hpos]

lemma IsPosLamOmegaRegime.ge_half_add_abs_sub {a κ lam : ℝ}
    (hκ : IsHalfInt κ) (h : IsPosLamOmegaRegime a κ lam) :
    1 / 2 + |κ| - a ≤ lam := by
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg]
    exact h.2 hneg
  · exact absurd rfl hκ.ne_zero
  · rw [abs_of_pos hpos]
    exact h.1 hpos

lemma IsPosLamOmegaRegime.pos {a κ lam : ℝ}
    (ha : a < 1 / 2) (hκ : IsHalfInt κ) (h : IsPosLamOmegaRegime a κ lam) :
    0 < lam := by
  have h1 := h.ge_half_add_abs_sub hκ
  have h2 := hκ.abs_ge_half
  linarith

/-! ### 2. Proposition 3.19: Uniqueness of Saddles Connectors in `E` -/

private lemma unique_omega_saddle_connector_of_lt {a : ℝ} (ha : 0 < a) (γ κ lam : ℝ) (N : ℤ)
    {E E' : ℝ} (hE : E ∈ Set.Ioo 0 1) (hE' : E' ∈ Set.Ioo 0 1) (hlt : E < E')
    (hconn : IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N)
    (hconn' : IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E' N) :
    False := by
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have harc : Real.arccos E' < Real.arccos E :=
    Real.arccos_lt_arccos (by linarith [hE.1]) hlt (by linarith [hE'.2])
  have hsMinus_lt : sMinusOm E' < sMinusOm E := by
    rw [sMinusOm_def, sMinusOm_def]; linarith
  have hsPlus_lt : sPlusOm E < sPlusOm E' := by
    rw [sPlusOm_def, sPlusOm_def]; linarith
  set yE := unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E
  set yE' := unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E'
  have hyE_bot := unstableSaddleOrbit_tendsto hreg hxFlow heq hE
  have hyE'_bot := unstableSaddleOrbit_tendsto hreg hxFlow heq hE'
  have hdiff_bot : Tendsto (fun τ ↦ yE τ - yE' τ) atBot (𝓝 (sMinusOm E - sMinusOm E')) :=
    hyE_bot.sub hyE'_bot
  obtain ⟨τ₀, hτ₀⟩ := ((tendsto_order.1 hdiff_bot).1 0 (sub_pos.mpr hsMinus_lt)).exists
  have hyE_d : ∀ τ : ℝ, HasDerivAt yE (omegaFieldRHS a γ κ lam E (xiOfTau τ) (yE τ)) τ :=
    unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hE
  have hyE'_d : ∀ τ : ℝ, HasDerivAt yE' (omegaFieldRHS a γ κ lam E' (xiOfTau τ) (yE' τ)) τ :=
    unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hE'
  have hyE_cont : Continuous yE :=
    continuous_iff_continuousAt.mpr fun t ↦ (hyE_d t).continuousAt
  have hyE'_cont : Continuous yE' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hyE'_d t).continuousAt
  have hlt_all : ∀ τ ≥ τ₀, yE' τ < yE τ := by
    intro τ hτ
    refine barrier_gt_of_deriv_lt hτ hyE'_cont.continuousOn hyE_cont.continuousOn
      (fun t _ ↦ hyE'_d t) (fun t _ ↦ hyE_d t) (fun t _ hcross ↦ ?_) (by linarith)
    rw [hcross, omegaFieldRHS_eq, omegaFieldRHS_eq]
    nlinarith
  have hyE_top : Tendsto yE atTop (𝓝 (sPlusOm E - 2 * Real.pi * N)) :=
    (isSaddlesConnector_iff_tendsto_top hreg hxFlow heq hE N).mp hconn
  have hyE'_top : Tendsto yE' atTop (𝓝 (sPlusOm E' - 2 * Real.pi * N)) :=
    (isSaddlesConnector_iff_tendsto_top hreg hxFlow heq hE' N).mp hconn'
  have hlim_le : sPlusOm E' - 2 * Real.pi * N ≤ sPlusOm E - 2 * Real.pi * N :=
    le_of_tendsto_of_tendsto hyE'_top hyE_top
      (eventually_atTop.mpr ⟨τ₀, fun τ hτ ↦ (hlt_all τ hτ).le⟩)
  linarith

/-- For any integer `N : ℤ`, there is at most one energy `E ∈ (0, 1)` for which the unstable
saddle orbit is a saddles connector of `omegaFlow a γ κ lam` with winding number `N`. -/
theorem unique_omega_saddle_connector {a : ℝ} (ha : 0 < a) (γ κ lam : ℝ) (N : ℤ)
    {E E' : ℝ} (hE : E ∈ Set.Ioo 0 1) (hE' : E' ∈ Set.Ioo 0 1)
    (hconn : IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E N)
    (hconn' : IsSaddlesConnector (omegaFlow a γ κ lam) xiOfTau sMinusOm sPlusOm E' N) :
    E = E' := by
  rcases lt_trichotomy E E' with hlt | rfl | hgt
  · exact False.elim (unique_omega_saddle_connector_of_lt ha γ κ lam N hE hE' hlt hconn hconn')
  · rfl
  · exact False.elim (unique_omega_saddle_connector_of_lt ha γ κ lam N hE' hE hgt hconn' hconn)

/-! ### 3. Proposition 3.20: Horizontal Barriers and Winding-Number Lower Bounds -/

private lemma horiz_barrier_alg_bound {a γ κ lam' E ξ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hE : 0 < E) (hlam : lam' ≤ -(1 / 2) - |κ| + a)
    (hξ : ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    2 * lam' * Real.cos ξ + 2 * γ * Real.sin ξ * Real.cos ξ +
      2 * κ * Real.cos ξ ^ 2 - 2 * a * E < 0 := by
  have hcos_nonneg : 0 ≤ Real.cos ξ := Real.cos_nonneg_of_mem_Icc hξ
  rcases eq_or_lt_of_le hcos_nonneg with hcos0 | hcos_pos
  · rw [← hcos0]
    nlinarith
  · have hcos_le : Real.cos ξ ≤ 1 := Real.cos_le_one ξ
    have hlam_mul : 2 * lam' * Real.cos ξ ≤ (-1 - 2 * |κ| + 2 * a) * Real.cos ξ := by
      have h1 : 2 * lam' ≤ -1 - 2 * |κ| + 2 * a := by linarith
      nlinarith
    have hκ_term : -2 * |κ| * Real.cos ξ + 2 * κ * Real.cos ξ ^ 2 ≤
        -Real.cos ξ + Real.cos ξ ^ 2 := by
      have hκ_abs := hκ.abs_ge_half
      rcases le_or_gt 0 κ with hκ0 | hκ0
      · rw [abs_of_nonneg hκ0] at hκ_abs ⊢
        have h1 : 0 ≤ Real.cos ξ * (1 - Real.cos ξ) := mul_nonneg hcos_pos.le (by linarith)
        nlinarith
      · rw [abs_of_neg hκ0] at hκ_abs ⊢
        have h1 : 0 ≤ Real.cos ξ * (1 + Real.cos ξ) := mul_nonneg hcos_pos.le (by linarith)
        have h2 : 0 ≤ Real.cos ξ ^ 2 := sq_nonneg _
        nlinarith
    have hγ_term : 2 * γ * Real.sin ξ + Real.cos ξ ≤ Real.sqrt 2 := by
      rcases le_or_gt 0 (Real.sin ξ) with hsin0 | hsin_neg
      · have h1 : 2 * γ * Real.sin ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsin0
        have h2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        linarith
      · rw [gammaMin_def] at hγ_min
        have h1 : 2 * γ * Real.sin ξ ≤ -Real.sin ξ := by nlinarith
        have hsq : (Real.cos ξ - Real.sin ξ) ^ 2 ≤ 2 := by
          have hcs : Real.sin ξ ^ 2 + Real.cos ξ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ
          nlinarith [sq_nonneg (Real.cos ξ + Real.sin ξ)]
        have h2 : Real.cos ξ - Real.sin ξ ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ Real.cos ξ - Real.sin ξ)]
          exact Real.sqrt_le_sqrt hsq
        linarith
    have ha_bd : 2 * a < 2 - Real.sqrt 2 := by
      rw [aMax_def] at ha_max
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      have hdiv : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
        field_simp [hsq2]
        rw [Real.sq_sqrt (by norm_num)]
      linarith
    have hlin : -2 + 2 * a + (2 * γ * Real.sin ξ + Real.cos ξ) < 0 := by linarith
    have hmul : Real.cos ξ * (-2 + 2 * a + (2 * γ * Real.sin ξ + Real.cos ξ)) < 0 :=
      mul_neg_of_pos_of_neg hcos_pos hlin
    nlinarith

/-- Along the horizontal line `Ω = π/2`, `omegaFieldRHS a γ κ lam E ξ (π/2) < 0` for all
`ξ ∈ [-π/2, π/2]` when `λ ≤ -1/2 - |κ| + a`. -/
theorem omega_horiz_barrier_neg {a γ κ lam E ξ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hE : 0 < E) (hlam : lam ≤ -(1 / 2) - |κ| + a)
    (hξ : ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    omegaFieldRHS a γ κ lam E ξ (Real.pi / 2) < 0 := by
  rw [omegaFieldRHS_eq]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have h := horiz_barrier_alg_bound ha ha_max hγ_min hγ hκ hE hlam hξ
  linarith

/-- Along the horizontal line `Ω = -π/2`, `omegaFieldRHS a γ κ lam E ξ (-π/2) < 0` for all
`ξ ∈ [-π/2, π/2]` when `λ ≥ 1/2 + |κ| - a`. -/
theorem omega_horiz_barrier_pos {a γ κ lam E ξ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hE : 0 < E) (hlam : 1 / 2 + |κ| - a ≤ lam)
    (hξ : ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    omegaFieldRHS a γ κ lam E ξ (-(Real.pi / 2)) < 0 := by
  rw [omegaFieldRHS_eq]
  simp only [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  have h := horiz_barrier_alg_bound ha ha_max hγ_min hγ hκ hE (lam' := -lam) (by linarith) hξ
  linarith

/-- When `λ ≤ -1/2 - |κ| + a` and `E ∈ (0, 1)`, the unstable saddle orbit remains strictly below
`π/2` and has winding number `w_E ≥ 0`. -/
theorem omega_windingNumber_ge_zero {a γ κ lam E : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : lam ≤ -(1 / 2) - |κ| + a) (hE : E ∈ Set.Ioo 0 1) :
    0 ≤ windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E := by
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  have hlam_ne : lam ≠ 0 := by linarith [hκ.abs_ge_half]
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hhet := omegaFlow_isHeteroclinic ha ha_lt hγ hκ hlam_ne
  set y := unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E
  have hy_d : ∀ τ : ℝ, HasDerivAt y (omegaFieldRHS a γ κ lam E (xiOfTau τ) (y τ)) τ :=
    unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hE
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_d t).continuousAt
  have hy_bot := unstableSaddleOrbit_tendsto hreg hxFlow heq hE
  have hsM_lt : sMinusOm E < Real.pi / 2 := by
    obtain ⟨h1, h2⟩ := arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2
    rw [sMinusOm_def]; linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp (hy_bot.eventually (Iio_mem_nhds hsM_lt))
  have hy_lt_all : ∀ τ ≥ T₀, y τ < Real.pi / 2 := by
    intro τ hτ
    refine barrier_gt_const_of_neg hτ hy_cont.continuousOn (fun t _ ↦ hy_d t)
      (fun t _ hcross ↦ ?_) (hT₀ T₀ le_rfl)
    rw [hcross]
    exact omega_horiz_barrier_neg ha ha_max hγ_min hγ hκ hE.1 hlam
      (Ioo_subset_Icc_self (xiOfTau_mem_Ioo t))
  obtain ⟨hlim_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hE
  have hlim_le : Filter.limUnder atTop y ≤ Real.pi / 2 :=
    le_of_tendsto hlim_top (eventually_atTop.mpr ⟨T₀, fun τ hτ ↦ (hy_lt_all τ hτ).le⟩)
  have hlt_s : Filter.limUnder atTop y < sPlusOm E - 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
    obtain ⟨_, harc⟩ := arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2
    rw [sPlusOm_def]
    push_cast
    linarith [Real.pi_pos]
  have hw := (lt_windingNumber_iff hreg hxFlow heq hhet hE (-1)).mpr hlt_s
  omega

/-- When `λ ≥ 1/2 + |κ| - a` and `E ∈ (0, 1)`, the unstable saddle orbit remains strictly below
`-π/2` and has winding number `w_E ≥ 1`. -/
theorem omega_windingNumber_ge_one {a γ κ lam E : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : 1 / 2 + |κ| - a ≤ lam) (hE : E ∈ Set.Ioo 0 1) :
    1 ≤ windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E := by
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  have hlam_ne : lam ≠ 0 := by linarith [hκ.abs_ge_half]
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hhet := omegaFlow_isHeteroclinic ha ha_lt hγ hκ hlam_ne
  set y := unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E
  have hy_d : ∀ τ : ℝ, HasDerivAt y (omegaFieldRHS a γ κ lam E (xiOfTau τ) (y τ)) τ :=
    unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hE
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_d t).continuousAt
  have hy_bot := unstableSaddleOrbit_tendsto hreg hxFlow heq hE
  have hsM_lt : sMinusOm E < -(Real.pi / 2) := by
    obtain ⟨h1, h2⟩ := arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2
    rw [sMinusOm_def]; linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp (hy_bot.eventually (Iio_mem_nhds hsM_lt))
  have hy_lt_all : ∀ τ ≥ T₀, y τ < -(Real.pi / 2) := by
    intro τ hτ
    refine barrier_gt_const_of_neg hτ hy_cont.continuousOn (fun t _ ↦ hy_d t)
      (fun t _ hcross ↦ ?_) (hT₀ T₀ le_rfl)
    rw [hcross]
    exact omega_horiz_barrier_pos ha ha_max hγ_min hγ hκ hE.1 hlam
      (Ioo_subset_Icc_self (xiOfTau_mem_Ioo t))
  obtain ⟨hlim_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hE
  have hlim_le : Filter.limUnder atTop y ≤ -(Real.pi / 2) :=
    le_of_tendsto hlim_top (eventually_atTop.mpr ⟨T₀, fun τ hτ ↦ (hy_lt_all τ hτ).le⟩)
  have hlt_s : Filter.limUnder atTop y < sPlusOm E - 2 * Real.pi * ((0 : ℤ) : ℝ) := by
    obtain ⟨_, harc⟩ := arccos_mem_Ioo_of_mem_Ioo hE.1 hE.2
    rw [sPlusOm_def]
    push_cast
    linarith
  have hw := (lt_windingNumber_iff hreg hxFlow heq hhet hE 0).mpr hlt_s
  omega

/-! ### 4. Proposition 3.21: Small-Energy Linear Barriers -/

private lemma o_trig_pos_of_mem_Ioo {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 2 * Real.cos ξ * Real.cos (ξ / 2) - |Real.sin ξ| * Real.cos ξ -
      (3 / 2) * Real.cos ξ ^ 2 := by
  have hcos_pos : 0 < Real.cos ξ := Real.cos_pos_of_mem_Ioo hξ
  set u := |ξ|
  have hu_nonneg : 0 ≤ u := abs_nonneg ξ
  have hu_lt : u < Real.pi / 2 := abs_lt.mpr hξ
  have hcos_u : Real.cos u = Real.cos ξ := Real.cos_abs ξ
  have hcos_u2 : Real.cos (u / 2) = Real.cos (ξ / 2) := by
    rw [show u / 2 = |ξ / 2| by dsimp [u]; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)],
      Real.cos_abs]
  have hsin_u : Real.sin u = |Real.sin ξ| := by
    rcases le_or_gt 0 ξ with h0 | hneg
    · have hu_eq : u = ξ := abs_of_nonneg h0
      rw [hu_eq,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))]
    · have hu_eq : u = -ξ := abs_of_neg hneg
      have hsin_neg : Real.sin ξ < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [Real.pi_pos])
      rw [hu_eq, Real.sin_neg, abs_of_neg hsin_neg]
  rw [← hcos_u, ← hcos_u2, ← hsin_u]
  have hq_mem : u / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_q : Real.cos (u / 4) ≠ 0 := (Real.cos_pos_of_mem_Ioo hq_mem).ne'
  set t := Real.tan (u / 4)
  have ht_nonneg : 0 ≤ t :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos])
  have ht_lt_one : t < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  have hcs : Real.sin (u / 4) ^ 2 + Real.cos (u / 4) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (u / 4)
  have h1cs : Real.cos (u / 4) ^ 2 + Real.sin (u / 4) ^ 2 ≠ 0 := by linarith
  have hsin_u2 : Real.sin (u / 2) = 2 * t / (1 + t ^ 2) := by
    have h2 := Real.sin_two_mul (u / 4)
    rw [show 2 * (u / 4) = u / 2 by ring] at h2
    rw [h2]; dsimp [t]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_q, h1cs]
    linear_combination Real.sin (u / 4) * hcs
  have hcos_u2' : Real.cos (u / 2) = (1 - t ^ 2) / (1 + t ^ 2) := by
    have h2 := Real.cos_two_mul (u / 4)
    rw [show 2 * (u / 4) = u / 2 by ring] at h2
    rw [h2]; dsimp [t]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_q, h1cs]
    linear_combination 2 * Real.cos (u / 4) ^ 2 * hcs
  have hsin_u' : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
    have := Real.sin_two_mul (u / 2); rwa [show 2 * (u / 2) = u by ring] at this
  have hcos_u' : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (u / 2); rwa [show 2 * (u / 2) = u by ring] at this
  have hcos_u_pos : 0 < Real.cos u := by rwa [hcos_u]
  suffices hdiv : 0 < 2 * Real.cos (u / 2) - Real.sin u - (3 / 2) * Real.cos u by
    nlinarith
  rw [hsin_u', hcos_u', hsin_u2, hcos_u2']
  have hnum : 0 < 18 * (t - 2 / 9) ^ 2 + 1 / 9 + t ^ 3 * (8 - 7 * t) := by
    have h1 : 0 ≤ 18 * (t - 2 / 9) ^ 2 := by positivity
    have h2 : 0 ≤ t ^ 3 * (8 - 7 * t) := mul_nonneg (pow_nonneg ht_nonneg 3) (by linarith)
    linarith
  have hid : 2 * ((1 - t ^ 2) / (1 + t ^ 2)) -
      2 * (2 * t / (1 + t ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2)) -
      (3 / 2) * (2 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 1) =
      (18 * (t - 2 / 9) ^ 2 + 1 / 9 + t ^ 3 * (8 - 7 * t)) / (2 * (1 + t ^ 2) ^ 2) := by
    field_simp [h1t]
    ring
  rw [hid]
  exact div_pos hnum (by positivity)

private lemma gamma_sin_cos_lower_bound {γ ξ : ℝ}
    (hγ_min : gammaMin < γ) (hγ : γ < 0) (hcos_pos : 0 < Real.cos ξ) :
    -(|Real.sin ξ| * Real.cos ξ) ≤ 2 * γ * Real.sin ξ * Real.cos ξ := by
  rw [gammaMin_def] at hγ_min
  have hsin_bd : -|Real.sin ξ| ≤ 2 * γ * Real.sin ξ := by
    rcases le_or_gt 0 (Real.sin ξ) with h0 | hneg
    · rw [abs_of_nonneg h0]; nlinarith
    · rw [abs_of_neg hneg]; nlinarith
  have hm := mul_le_mul_of_nonneg_right hsin_bd hcos_pos.le
  linarith

private lemma linear_barrier_common_lower_bound {a γ ξ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hξ : ξ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 2 * a * (Real.sin ξ * Real.sin (ξ / 2) - Real.cos ξ * Real.cos (ξ / 2)) +
      2 * Real.cos ξ * Real.cos (ξ / 2) + 2 * γ * Real.sin ξ * Real.cos ξ -
      (1 / 2) * Real.cos ξ ^ 2 := by
  have hcos_pos : 0 < Real.cos ξ := Real.cos_pos_of_mem_Ioo hξ
  have hhalf_pos : 0 < Real.cos (ξ / 2) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hξ.1, Real.pi_pos], by linarith [hξ.2, Real.pi_pos]⟩
  have hγ_bd := gamma_sin_cos_lower_bound hγ_min hγ hcos_pos
  have ha_lt : 2 * a < 1 := by linarith [ha_max.trans aMax_lt_half]
  have hsin2 : Real.sin ξ = 2 * Real.sin (ξ / 2) * Real.cos (ξ / 2) := by
    have := Real.sin_two_mul (ξ / 2); rwa [show 2 * (ξ / 2) = ξ by ring] at this
  have hcos2 : Real.cos ξ = 2 * Real.cos (ξ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (ξ / 2); rwa [show 2 * (ξ / 2) = ξ by ring] at this
  have hcs_half : Real.sin (ξ / 2) ^ 2 + Real.cos (ξ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (ξ / 2)
  have htrig_id : Real.sin ξ * Real.sin (ξ / 2) - Real.cos ξ * Real.cos (ξ / 2) =
      Real.cos (ξ / 2) * (1 - 2 * Real.cos ξ) := by
    calc
      Real.sin ξ * Real.sin (ξ / 2) - Real.cos ξ * Real.cos (ξ / 2) =
          Real.cos (ξ / 2) * (2 * Real.sin (ξ / 2) ^ 2 - Real.cos ξ) := by
        rw [hsin2]; ring
      _ = Real.cos (ξ / 2) * (2 * (1 - Real.cos (ξ / 2) ^ 2) - Real.cos ξ) := by
        have hs : Real.sin (ξ / 2) ^ 2 = 1 - Real.cos (ξ / 2) ^ 2 := by linarith
        rw [hs]
      _ = Real.cos (ξ / 2) * (1 - 2 * Real.cos ξ) := by
        have hc : 2 * (1 - Real.cos (ξ / 2) ^ 2) = 1 - Real.cos ξ := by linarith [hcos2]
        rw [hc]; ring
  rcases le_or_gt (Real.cos ξ) (1 / 2) with hcos_le | hcos_gt
  · have ho := o_trig_pos_of_mem_Ioo hξ
    have ha_nonneg : 0 ≤ 2 * a * (Real.cos (ξ / 2) * (1 - 2 * Real.cos ξ)) :=
      mul_nonneg (by positivity) (mul_nonneg hhalf_pos.le (by linarith))
    rw [htrig_id]
    nlinarith [sq_pos_of_pos hcos_pos]
  · have ha_gt : Real.cos (ξ / 2) * (1 - 2 * Real.cos ξ) <
        2 * a * (Real.cos (ξ / 2) * (1 - 2 * Real.cos ξ)) := by
      have hneg : Real.cos (ξ / 2) * (1 - 2 * Real.cos ξ) < 0 :=
        mul_neg_of_pos_of_neg hhalf_pos (by linarith)
      nlinarith
    set s := |Real.sin (ξ / 2)|
    have hs_nonneg : 0 ≤ s := abs_nonneg _
    have hs_sq : s ^ 2 = Real.sin (ξ / 2) ^ 2 := sq_abs _
    have hcos_s : Real.cos ξ = 1 - 2 * s ^ 2 := by linarith
    have hs_lt_half : s < 1 / 2 := by
      have hsq_lt : s ^ 2 < (1 / 2) ^ 2 := by linarith
      nlinarith
    have habs_sin : |Real.sin ξ| = 2 * s * Real.cos (ξ / 2) := by
      rw [hsin2, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
        abs_of_pos hhalf_pos]
    have hc_le1 : Real.cos (ξ / 2) ≤ 1 := Real.cos_le_one _
    have hc_ge_sq : 1 - s ^ 2 ≤ Real.cos (ξ / 2) := by nlinarith
    have hsin_prod_le : |Real.sin ξ| * Real.cos ξ ≤ 2 * s * (1 - 2 * s ^ 2) := by
      rw [habs_sin, ← hcos_s]
      have h1 : 0 ≤ 2 * s * Real.cos ξ := mul_nonneg (by positivity) hcos_pos.le
      have h2 := mul_le_mul_of_nonneg_left hc_le1 h1
      linarith
    have hpoly_pos : 0 < (1 - s ^ 2) - 2 * s * (1 - 2 * s ^ 2) -
        (1 / 2) * (1 - 2 * s ^ 2) ^ 2 := by
      have hid : 2 * ((1 - s ^ 2) - 2 * s * (1 - 2 * s ^ 2) -
          (1 / 2) * (1 - 2 * s ^ 2) ^ 2) =
          (1 - 2 * s - s ^ 2) ^ 2 + s ^ 3 * (4 - 5 * s) := by ring
      rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
      · rw [← hs0]; norm_num
      · have h1 : 0 ≤ (1 - 2 * s - s ^ 2) ^ 2 := sq_nonneg _
        have h2 : 0 < s ^ 3 * (4 - 5 * s) :=
          mul_pos (pow_pos hs_pos 3) (by linarith)
        linarith
    have hsum_cos : Real.cos (ξ / 2) * (1 - 2 * Real.cos ξ) +
        2 * Real.cos ξ * Real.cos (ξ / 2) = Real.cos (ξ / 2) := by ring
    rw [htrig_id]
    rw [hcos_s] at ha_gt hγ_bd hsin_prod_le hsum_cos ⊢
    linarith

private lemma linear_barrier_zero_neg_pos {a γ κ lam ξ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam)
    (hξ : ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 2 * a * Real.sin ξ * Real.sin (ξ / 2) - 2 * lam * Real.cos ξ * Real.cos (ξ / 2) +
      2 * γ * Real.sin ξ * Real.cos ξ + (2 * κ - 1 / 2) * Real.cos ξ ^ 2 := by
  rcases eq_or_lt_of_le hξ.1 with rfl | hgt_left
  · have hval : 2 * a * Real.sin (-(Real.pi / 2)) * Real.sin (-(Real.pi / 2) / 2) -
        2 * lam * Real.cos (-(Real.pi / 2)) * Real.cos (-(Real.pi / 2) / 2) +
        2 * γ * Real.sin (-(Real.pi / 2)) * Real.cos (-(Real.pi / 2)) +
        (2 * κ - 1 / 2) * Real.cos (-(Real.pi / 2)) ^ 2 =
        2 * a * Real.sin (Real.pi / 4) := by
      simp only [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two,
        show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring]
      ring
    rw [hval, Real.sin_pi_div_four]
    positivity
  · rcases eq_or_lt_of_le hξ.2 with rfl | hlt_right
    · have hval : 2 * a * Real.sin (Real.pi / 2) * Real.sin (Real.pi / 2 / 2) -
          2 * lam * Real.cos (Real.pi / 2) * Real.cos (Real.pi / 2 / 2) +
          2 * γ * Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2) +
          (2 * κ - 1 / 2) * Real.cos (Real.pi / 2) ^ 2 =
          2 * a * Real.sin (Real.pi / 4) := by
        simp only [Real.sin_pi_div_two, Real.cos_pi_div_two,
          show Real.pi / 2 / 2 = Real.pi / 4 by ring]
        ring
      rw [hval, Real.sin_pi_div_four]
      positivity
    · have hξ_ioo : ξ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hgt_left, hlt_right⟩
      have hcos_pos : 0 < Real.cos ξ := Real.cos_pos_of_mem_Ioo hξ_ioo
      have hhalf_pos : 0 < Real.cos (ξ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hgt_left, Real.pi_pos],
          by linarith [hlt_right, Real.pi_pos]⟩
      have hcos_diff : 0 ≤ Real.cos (ξ / 2) - Real.cos ξ := by
        have h2 : Real.cos ξ = 2 * Real.cos (ξ / 2) ^ 2 - 1 := by
          have := Real.cos_two_mul (ξ / 2); rwa [show 2 * (ξ / 2) = ξ by ring] at this
        have hle1 : Real.cos (ξ / 2) ≤ 1 := Real.cos_le_one _
        nlinarith
      have hκ_abs := hκ.abs_ge_half
      rcases lt_trichotomy κ 0 with hκ_neg | rfl | hκ_pos
      · rw [abs_of_neg hκ_neg] at hκ_abs
        have hlam_bd := hlam.2 hκ_neg
        have h1 : (1 - 2 * κ) * Real.cos ξ * Real.cos (ξ / 2) ≤
            -2 * lam * Real.cos ξ * Real.cos (ξ / 2) := by
          nlinarith [mul_pos hcos_pos hhalf_pos]
        have h2 : Real.cos ξ * Real.cos (ξ / 2) - (3 / 2) * Real.cos ξ ^ 2 ≤
            -2 * κ * Real.cos ξ * Real.cos (ξ / 2) + (2 * κ - 1 / 2) * Real.cos ξ ^ 2 := by
          nlinarith [mul_nonneg hcos_pos.le hcos_diff]
        have ho := o_trig_pos_of_mem_Ioo hξ_ioo
        have hγ_bd := gamma_sin_cos_lower_bound hγ_min hγ hcos_pos
        have ha_sin_nonneg : 0 ≤ 2 * a * Real.sin ξ * Real.sin (ξ / 2) := by
          have hsin2 : Real.sin ξ = 2 * Real.sin (ξ / 2) * Real.cos (ξ / 2) := by
            have := Real.sin_two_mul (ξ / 2); rwa [show 2 * (ξ / 2) = ξ by ring] at this
          rw [hsin2]
          have hsq : 0 ≤ Real.sin (ξ / 2) ^ 2 := sq_nonneg _
          have hm : 0 ≤ 4 * a * Real.cos (ξ / 2) * Real.sin (ξ / 2) ^ 2 := by positivity
          linarith
        linarith
      · exact absurd rfl hκ.ne_zero
      · rw [abs_of_pos hκ_pos] at hκ_abs
        have hlam_bd := hlam.1 hκ_pos
        have h1 : (1 + 2 * κ - 2 * a) * Real.cos ξ * Real.cos (ξ / 2) ≤
            -2 * lam * Real.cos ξ * Real.cos (ξ / 2) := by
          nlinarith [mul_pos hcos_pos hhalf_pos]
        have h2 : Real.cos ξ * Real.cos (ξ / 2) - (1 / 2) * Real.cos ξ ^ 2 ≤
            2 * κ * Real.cos ξ * Real.cos (ξ / 2) + (2 * κ - 1 / 2) * Real.cos ξ ^ 2 := by
          nlinarith [mul_pos hcos_pos hhalf_pos, sq_pos_of_pos hcos_pos]
        have hcomm := linear_barrier_common_lower_bound ha ha_max hγ_min hγ hξ_ioo
        linarith

private lemma linear_barrier_zero_pos_pos {a γ κ lam ξ : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsPosLamOmegaRegime a κ lam)
    (hξ : ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 2 * a * Real.sin ξ * Real.sin (ξ / 2) + 2 * lam * Real.cos ξ * Real.cos (ξ / 2) +
      2 * γ * Real.sin ξ * Real.cos ξ + (2 * κ + 1 / 2) * Real.cos ξ ^ 2 := by
  rcases eq_or_lt_of_le hξ.1 with rfl | hgt_left
  · have hval : 2 * a * Real.sin (-(Real.pi / 2)) * Real.sin (-(Real.pi / 2) / 2) +
        2 * lam * Real.cos (-(Real.pi / 2)) * Real.cos (-(Real.pi / 2) / 2) +
        2 * γ * Real.sin (-(Real.pi / 2)) * Real.cos (-(Real.pi / 2)) +
        (2 * κ + 1 / 2) * Real.cos (-(Real.pi / 2)) ^ 2 =
        2 * a * Real.sin (Real.pi / 4) := by
      simp only [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two,
        show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring]
      ring
    rw [hval, Real.sin_pi_div_four]
    positivity
  · rcases eq_or_lt_of_le hξ.2 with rfl | hlt_right
    · have hval : 2 * a * Real.sin (Real.pi / 2) * Real.sin (Real.pi / 2 / 2) +
          2 * lam * Real.cos (Real.pi / 2) * Real.cos (Real.pi / 2 / 2) +
          2 * γ * Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2) +
          (2 * κ + 1 / 2) * Real.cos (Real.pi / 2) ^ 2 =
          2 * a * Real.sin (Real.pi / 4) := by
        simp only [Real.sin_pi_div_two, Real.cos_pi_div_two,
          show Real.pi / 2 / 2 = Real.pi / 4 by ring]
        ring
      rw [hval, Real.sin_pi_div_four]
      positivity
    · have hξ_ioo : ξ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hgt_left, hlt_right⟩
      have hcos_pos : 0 < Real.cos ξ := Real.cos_pos_of_mem_Ioo hξ_ioo
      have hhalf_pos : 0 < Real.cos (ξ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hgt_left, Real.pi_pos],
          by linarith [hlt_right, Real.pi_pos]⟩
      have hcos_diff : 0 ≤ Real.cos (ξ / 2) - Real.cos ξ := by
        have h2 : Real.cos ξ = 2 * Real.cos (ξ / 2) ^ 2 - 1 := by
          have := Real.cos_two_mul (ξ / 2); rwa [show 2 * (ξ / 2) = ξ by ring] at this
        have hle1 : Real.cos (ξ / 2) ≤ 1 := Real.cos_le_one _
        nlinarith
      have hcomm := linear_barrier_common_lower_bound ha ha_max hγ_min hγ hξ_ioo
      have hκ_abs := hκ.abs_ge_half
      rcases lt_trichotomy κ 0 with hκ_neg | rfl | hκ_pos
      · rw [abs_of_neg hκ_neg] at hκ_abs
        have hlam_bd := hlam.2 hκ_neg
        have h1 : (1 - 2 * κ - 2 * a) * Real.cos ξ * Real.cos (ξ / 2) ≤
            2 * lam * Real.cos ξ * Real.cos (ξ / 2) := by
          nlinarith [mul_pos hcos_pos hhalf_pos]
        have h2 : Real.cos ξ * Real.cos (ξ / 2) - Real.cos ξ ^ 2 ≤
            -2 * κ * Real.cos ξ * (Real.cos (ξ / 2) - Real.cos ξ) := by
          nlinarith [mul_nonneg hcos_pos.le hcos_diff]
        linarith
      · exact absurd rfl hκ.ne_zero
      · rw [abs_of_pos hκ_pos] at hκ_abs
        have hlam_bd := hlam.1 hκ_pos
        have h1 : (1 + 2 * κ - 2 * a) * Real.cos ξ * Real.cos (ξ / 2) ≤
            2 * lam * Real.cos ξ * Real.cos (ξ / 2) := by
          nlinarith [mul_pos hcos_pos hhalf_pos]
        have h2 : Real.cos ξ * Real.cos (ξ / 2) - (1 / 2) * Real.cos ξ ^ 2 ≤
            2 * κ * Real.cos ξ * Real.cos (ξ / 2) + (2 * κ + 1 / 2) * Real.cos ξ ^ 2 := by
          nlinarith [mul_pos hcos_pos hhalf_pos, sq_pos_of_pos hcos_pos]
        linarith

private lemma half_lt_arccos {E : ℝ} (hE0 : 0 < E) (hE_half : E < 1 / 2) :
    Real.pi / 4 < Real.arccos E := by
  rw [← Real.arccos_cos (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 4)
    (by linarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi)]
  refine Real.arccos_lt_arccos (by linarith) ?_ (Real.cos_le_one _)
  rw [Real.cos_pi_div_four]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- In the admissible negative-`λ` regime, there exists `E' ∈ (0, 1)` such that the winding
number `w_E` equals `0` for all `E ∈ (0, E')`. -/
theorem omega_winding_small_E_neg {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsNegLamOmegaRegime a κ lam) :
    ∃ E' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ E ∈ Set.Ioo 0 E',
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = 0 := by
  let j₀ : ℝ → ℝ := fun ξ ↦
    2 * a * Real.sin ξ * Real.sin (ξ / 2) - 2 * lam * Real.cos ξ * Real.cos (ξ / 2) +
      2 * γ * Real.sin ξ * Real.cos ξ + (2 * κ - 1 / 2) * Real.cos ξ ^ 2
  have hj₀_cont : Continuous j₀ := by dsimp [j₀]; fun_prop
  obtain ⟨ξm, hξm_mem, hξm_min⟩ := isCompact_Icc.exists_isMinOn
    (s := Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    ⟨(0 : ℝ), by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hj₀_cont.continuousOn
  have hm_pos : 0 < j₀ ξm := linear_barrier_zero_neg_pos ha ha_max hγ_min hγ hκ hlam hξm_mem
  set E' : ℝ := min (1 / 2) (j₀ ξm / (4 * a))
  have hE'_pos : 0 < E' := lt_min (by norm_num) (div_pos hm_pos (by positivity))
  have hE'_lt_one : E' < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨E', ⟨hE'_pos, hE'_lt_one⟩, fun E hE ↦ ?_⟩
  have hE_Ioo : E ∈ Set.Ioo (0 : ℝ) 1 := ⟨hE.1, hE.2.trans hE'_lt_one⟩
  have hE_half : E < 1 / 2 := hE.2.trans_le (min_le_left _ _)
  have hE_j₀ : 2 * a * E < j₀ ξm := by
    have h1 : E < j₀ ξm / (4 * a) := hE.2.trans_le (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by positivity : 0 < 4 * a)).mp h1
    linarith
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hhet := omegaFlow_isHeteroclinic ha ha_lt hγ hκ (hlam.neg ha_lt hκ).ne
  set y := unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E
  let φ : ℝ → ℝ := fun τ ↦ xiOfTau τ / 2 - Real.pi / 2
  let φ' : ℝ → ℝ := fun τ ↦ (1 / 2) * Real.cos (xiOfTau τ) ^ 2
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ := fun τ ↦ by
    have hd := ((hasDerivAt_xiOfTau τ).div_const 2).sub_const (Real.pi / 2)
    refine hd.congr_deriv ?_
    dsimp [φ']; ring
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  have hy_d : ∀ τ : ℝ, HasDerivAt y (omegaFieldRHS a γ κ lam E (xiOfTau τ) (y τ)) τ :=
    unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hE_Ioo
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_d t).continuousAt
  have hφ_bot : Tendsto φ atBot (𝓝 (-(3 * Real.pi / 4))) := by
    rw [show -(3 * Real.pi / 4) = -(Real.pi / 2) / 2 - Real.pi / 2 by ring]
    exact (tendsto_xiOfTau_atBot.div_const 2).sub_const (Real.pi / 2)
  have harc_gt := half_lt_arccos hE.1 hE_half
  have hy_bot : Tendsto y atBot (𝓝 (sMinusOm E)) :=
    unstableSaddleOrbit_tendsto hreg hxFlow heq hE_Ioo
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
    ((hy_bot.sub hφ_bot).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < sMinusOm E - -(3 * Real.pi / 4) by
        rw [sMinusOm_def]; linarith [Real.pi_pos])))
  have hbar_all : ∀ τ ≥ T₀, φ τ < y τ := by
    intro τ hτ
    have hT₀_lt : φ T₀ < y T₀ := by
      have hsub : 0 < y T₀ - φ T₀ := hT₀ T₀ le_rfl
      linarith
    refine barrier_lt_of_deriv_gt hτ hy_cont.continuousOn hφ_cont.continuousOn
      (fun t _ ↦ hy_d t) (fun t _ ↦ hφ_deriv t) (fun t _ hcross ↦ ?_) hT₀_lt
    rw [hcross]
    set ξ := xiOfTau t
    have hξ_icc : ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      Ioo_subset_Icc_self (xiOfTau_mem_Ioo t)
    have hcos_φ : Real.cos (φ t) = Real.sin (ξ / 2) := by
      dsimp [φ, ξ]
      rw [show xiOfTau t / 2 - Real.pi / 2 = -(Real.pi / 2 - xiOfTau t / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two_sub]
    have hsin_φ : Real.sin (φ t) = -Real.cos (ξ / 2) := by
      dsimp [φ, ξ]
      rw [show xiOfTau t / 2 - Real.pi / 2 = -(Real.pi / 2 - xiOfTau t / 2) by ring,
        Real.sin_neg, Real.sin_pi_div_two_sub]
    have hdiff_eq : omegaFieldRHS a γ κ lam E ξ (φ t) - φ' t = j₀ ξ - 2 * a * E := by
      rw [omegaFieldRHS_eq]
      dsimp [φ', j₀]
      rw [hcos_φ, hsin_φ]
      ring
    have hj_ge : j₀ ξm ≤ j₀ ξ := hξm_min hξ_icc
    linarith
  have hφ_top : Tendsto φ atTop (𝓝 (-(Real.pi / 4))) := by
    rw [show -(Real.pi / 4) = (Real.pi / 2) / 2 - Real.pi / 2 by ring]
    exact (tendsto_xiOfTau_atTop.div_const 2).sub_const (Real.pi / 2)
  obtain ⟨hlim_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hE_Ioo
  have hlim_ge : -(Real.pi / 4) ≤ Filter.limUnder atTop y :=
    le_of_tendsto_of_tendsto hφ_top hlim_top
      (eventually_atTop.mpr ⟨T₀, fun τ hτ ↦ (hbar_all τ hτ).le⟩)
  have hw_le :
      windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E ≤ 0 := by
    refine (windingNumber_le_iff hreg hxFlow heq hhet hE_Ioo 0).mpr ?_
    rw [sPlusOm_def]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    linarith
  have hw_ge := omega_windingNumber_ge_zero ha ha_max hγ_min hγ hκ
    (hlam.le_neg_half_sub_abs_add ha.le hκ) hE_Ioo
  exact le_antisymm hw_le hw_ge

/-- In the admissible positive-`λ` regime, there exists `E' ∈ (0, 1)` such that the winding
number `w_E` equals `1` for all `E ∈ (0, E')`. -/
theorem omega_winding_small_E_pos {a γ κ lam : ℝ}
    (ha : 0 < a) (ha_max : a < aMax) (hγ_min : gammaMin < γ) (hγ : γ < 0)
    (hκ : IsHalfInt κ) (hlam : IsPosLamOmegaRegime a κ lam) :
    ∃ E' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ E ∈ Set.Ioo 0 E',
        windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E = 1 := by
  let j₀ : ℝ → ℝ := fun ξ ↦
    2 * a * Real.sin ξ * Real.sin (ξ / 2) + 2 * lam * Real.cos ξ * Real.cos (ξ / 2) +
      2 * γ * Real.sin ξ * Real.cos ξ + (2 * κ + 1 / 2) * Real.cos ξ ^ 2
  have hj₀_cont : Continuous j₀ := by dsimp [j₀]; fun_prop
  obtain ⟨ξm, hξm_mem, hξm_min⟩ := isCompact_Icc.exists_isMinOn
    (s := Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    ⟨(0 : ℝ), by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hj₀_cont.continuousOn
  have hm_pos : 0 < j₀ ξm := linear_barrier_zero_pos_pos ha ha_max hγ_min hγ hκ hlam hξm_mem
  set E' : ℝ := min (1 / 2) (j₀ ξm / (4 * a))
  have hE'_pos : 0 < E' := lt_min (by norm_num) (div_pos hm_pos (by positivity))
  have hE'_lt_one : E' < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨E', ⟨hE'_pos, hE'_lt_one⟩, fun E hE ↦ ?_⟩
  have hE_Ioo : E ∈ Set.Ioo (0 : ℝ) 1 := ⟨hE.1, hE.2.trans hE'_lt_one⟩
  have hE_half : E < 1 / 2 := hE.2.trans_le (min_le_left _ _)
  have hE_j₀ : 2 * a * E < j₀ ξm := by
    have h1 : E < j₀ ξm / (4 * a) := hE.2.trans_le (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by positivity : 0 < 4 * a)).mp h1
    linarith
  have ha_lt : a < 1 / 2 := ha_max.trans aMax_lt_half
  have hreg := omegaFlow_isCylinderReg a γ κ lam
  have hxFlow := xiOfTau_isBaseFlow a γ κ lam
  have heq := omegaFlow_hasCylinderEquilibria ha γ κ lam
  have hhet := omegaFlow_isHeteroclinic ha ha_lt hγ hκ (hlam.pos ha_lt hκ).ne'
  set y := unstableSaddleOrbit (omegaFlow a γ κ lam) xiOfTau sMinusOm E
  let φ : ℝ → ℝ := fun τ ↦ -(xiOfTau τ / 2) - 3 * Real.pi / 2
  let φ' : ℝ → ℝ := fun τ ↦ -(1 / 2) * Real.cos (xiOfTau τ) ^ 2
  have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (φ' τ) τ := fun τ ↦ by
    have hd := ((hasDerivAt_xiOfTau τ).div_const 2).neg.sub_const (3 * Real.pi / 2)
    refine hd.congr_deriv ?_
    dsimp [φ']; ring
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  have hy_d : ∀ τ : ℝ, HasDerivAt y (omegaFieldRHS a γ κ lam E (xiOfTau τ) (y τ)) τ :=
    unstableSaddleOrbit_hasDerivAt hreg hxFlow heq hE_Ioo
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_d t).continuousAt
  have hφ_bot : Tendsto φ atBot (𝓝 (-(5 * Real.pi / 4))) := by
    rw [show -(5 * Real.pi / 4) = -(-(Real.pi / 2) / 2) - 3 * Real.pi / 2 by ring]
    exact ((tendsto_xiOfTau_atBot.div_const 2).neg).sub_const (3 * Real.pi / 2)
  have harc_gt := half_lt_arccos hE.1 hE_half
  have hy_bot : Tendsto y atBot (𝓝 (sMinusOm E)) :=
    unstableSaddleOrbit_tendsto hreg hxFlow heq hE_Ioo
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
    ((hy_bot.sub hφ_bot).eventually
      (Ioi_mem_nhds (show (0 : ℝ) < sMinusOm E - -(5 * Real.pi / 4) by
        rw [sMinusOm_def]; linarith [Real.pi_pos])))
  have hbar_all : ∀ τ ≥ T₀, φ τ < y τ := by
    intro τ hτ
    have hT₀_lt : φ T₀ < y T₀ := by
      have hsub : 0 < y T₀ - φ T₀ := hT₀ T₀ le_rfl
      linarith
    refine barrier_lt_of_deriv_gt hτ hy_cont.continuousOn hφ_cont.continuousOn
      (fun t _ ↦ hy_d t) (fun t _ ↦ hφ_deriv t) (fun t _ hcross ↦ ?_) hT₀_lt
    rw [hcross]
    set ξ := xiOfTau t
    have hξ_icc : ξ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      Ioo_subset_Icc_self (xiOfTau_mem_Ioo t)
    have hcos_φ : Real.cos (φ t) = Real.sin (ξ / 2) := by
      dsimp [φ, ξ]
      rw [show -(xiOfTau t / 2) - 3 * Real.pi / 2 =
          (Real.pi / 2 - xiOfTau t / 2) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, Real.cos_pi_div_two_sub]
    have hsin_φ : Real.sin (φ t) = Real.cos (ξ / 2) := by
      dsimp [φ, ξ]
      rw [show -(xiOfTau t / 2) - 3 * Real.pi / 2 =
          (Real.pi / 2 - xiOfTau t / 2) - 2 * Real.pi by ring,
        Real.sin_sub_two_pi, Real.sin_pi_div_two_sub]
    have hdiff_eq : omegaFieldRHS a γ κ lam E ξ (φ t) - φ' t = j₀ ξ - 2 * a * E := by
      rw [omegaFieldRHS_eq]
      dsimp [φ', j₀]
      rw [hcos_φ, hsin_φ]
      ring
    have hj_ge : j₀ ξm ≤ j₀ ξ := hξm_min hξ_icc
    linarith
  have hφ_top : Tendsto φ atTop (𝓝 (-(7 * Real.pi / 4))) := by
    rw [show -(7 * Real.pi / 4) = -((Real.pi / 2) / 2) - 3 * Real.pi / 2 by ring]
    exact ((tendsto_xiOfTau_atTop.div_const 2).neg).sub_const (3 * Real.pi / 2)
  obtain ⟨hlim_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hxFlow heq hhet hE_Ioo
  have hlim_ge : -(7 * Real.pi / 4) ≤ Filter.limUnder atTop y :=
    le_of_tendsto_of_tendsto hφ_top hlim_top
      (eventually_atTop.mpr ⟨T₀, fun τ hτ ↦ (hbar_all τ hτ).le⟩)
  have hw_le :
      windingNumber (omegaFlow a γ κ lam) xiOfTau sMinusOm (-(3 * Real.pi / 2)) E ≤ 1 := by
    refine (windingNumber_le_iff hreg hxFlow heq hhet hE_Ioo 1).mpr ?_
    rw [sPlusOm_def]
    push_cast
    linarith [Real.pi_pos]
  have hw_ge := omega_windingNumber_ge_one ha ha_max hγ_min hγ hκ
    (hlam.ge_half_add_abs_sub hκ) hE_Ioo
  exact le_antisymm hw_le hw_ge

end

end Papers.arxiv_2112_00073
