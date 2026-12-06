module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2112_12806.DiscreteExistence
public import Papers.arxiv_2112_12806.FlockingEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Critical Propagation Speed and Asymptotic Flocking

Explicit solvability of the nonlinear algebraic flocking system for constant initial velocities,
the critical propagation speed theorem for asymptotic flocking, the power-law tail criterion for
the initial-diameter condition, and unconditional flocking threshold $\beta < 1/2$ for the
canonical Cucker–Smale communication weight.

## Main declarations

* `flockingSigma`, `flockingEps`, `flockingKappa`, `criticalFlockingSpeed`,
  `criticalFlockingSpeedRearr`: closed-form bootstrap parameters $\sigma$, $\varepsilon$, $\kappa$,
  and explicit critical propagation speed $\mathfrak{c}_* > \mathfrak{s}$ (for antitone influence
  functions and for nonincreasing rearrangements).
* `criticalSpeed_algebraic_conditions`, `exists_criticalSpeed_algebraic_conditions`,
  `criticalSpeedRearr_algebraic_conditions`: verification of the algebraic bootstrap inequalities
  for all $\mathfrak{c} \ge \mathfrak{c}_*$.
* `inVelSpace_zero_of_const`, `velDelayDefect_zero_eq_zero_of_const`,
  `flocking_of_constant_ic`, `existsUnique_globalSol_and_flocking`,
  `flocking_of_constant_ic_rearrangement`, `existsUnique_globalSol_and_flocking_rearrangement`:
  exponential velocity-diameter decay, uniform spatial-diameter bound, and unique global asymptotic
  flocking above the critical propagation speed.
* `pos_ereal_liminf_div_rpow_iff`, `exists_eta_of_liminf_pos_rearrangement`,
  `exists_eta_of_liminf_pos`: `EReal`-guarded power-law lower-limit condition and existence of the
  decay rate $\eta > 0$ for arbitrary initial diameters when $\alpha > -1$.
* `csInfluence`, `antitoneOn_csInfluence`, `isInfluenceFn_csInfluence`,
  `csInfluence_liminf_pos_iff`, `csInfluence_forall_exists_eta_iff`,
  `csInfluence_unconditional_flocking`: canonical weight $\psi(r) = (1 + r^2)^{-\beta}$, sharp
  equivalence with $\beta < 1/2$, and unconditional flocking for constant initial velocities.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 2.2 (`\label{sec:overview}`, L392–440): `\label{thm:flocking}`, `\eqref{ass:bb}`,
  `\eqref{corr:CS:cond}`, and `\eqref{CS:psi}`.
* Section 4 (`\label{sec:flocking}`, L1206–1316): `\label{lem:notsocrazy}`, and
  the proof of `\label{corr:CS}`.

## Formalization Notes

* Without monotonicity of $\psi$ on $[0, \infty)$ (or replacement of $\psi$ by its nonincreasing
  rearrangement $\Psi$), literal `\label{thm:flocking}` and `\label{corr:CS}` admit counterexamples
  (formalized in `SectionErrata.lean`); both the antitone formulation and the nonincreasing
  rearrangement formulation are proved here.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2112_12806

/-! ### 1. Explicit Critical Speed and Algebraic Solvability -/

section AlgebraicSolvability

/-- Closed-form velocity-diameter upper-bound parameter
`σ = dv0 + η * (ψ(dx0 + dv0 / η) - η) / (4 * max Lψ 1)`. -/
noncomputable def flockingSigma (ψ : ℝ → ℝ) (Lψ η dx0 dv0 : ℝ) : ℝ :=
  dv0 + η * (ψ (dx0 + dv0 / η) - η) / (4 * max Lψ 1)

/-- Definitional unfolding of `flockingSigma`. -/
lemma flockingSigma_def (ψ : ℝ → ℝ) (Lψ η dx0 dv0 : ℝ) :
    flockingSigma ψ Lψ η dx0 dv0 =
      dv0 + η * (ψ (dx0 + dv0 / η) - η) / (4 * max Lψ 1) := by rfl

/-- Closed-form slack parameter `ε > 0` preserving `ψ((1 + ε)(dx0 + σ / η)) > η`
(`\eqref{crazy:4}`). -/
noncomputable def flockingEps (ψ : ℝ → ℝ) (Lψ η dx0 dv0 : ℝ) : ℝ :=
  (ψ (dx0 + dv0 / η) - η) /
    (4 * max Lψ 1 * (dx0 + flockingSigma ψ Lψ η dx0 dv0 / η + 1))

/-- Definitional unfolding of `flockingEps`. -/
lemma flockingEps_def (ψ : ℝ → ℝ) (Lψ η dx0 dv0 : ℝ) :
    flockingEps ψ Lψ η dx0 dv0 =
      (ψ (dx0 + dv0 / η) - η) /
        (4 * max Lψ 1 * (dx0 + flockingSigma ψ Lψ η dx0 dv0 / η + 1)) := by rfl

/-- Closed-form velocity-delay defect bootstrap constant `κ` (`\eqref{crazy:5}`). -/
noncomputable def flockingKappa (ψ : ℝ → ℝ) (Lψ η dx0 dv0 : ℝ) : ℝ :=
  ((flockingSigma ψ Lψ η dx0 dv0 - dv0) / 2) *
    (ψ ((1 + flockingEps ψ Lψ η dx0 dv0) *
      (dx0 + flockingSigma ψ Lψ η dx0 dv0 / η)) - η)

/-- Definitional unfolding of `flockingKappa`. -/
lemma flockingKappa_def (ψ : ℝ → ℝ) (Lψ η dx0 dv0 : ℝ) :
    flockingKappa ψ Lψ η dx0 dv0 =
      ((flockingSigma ψ Lψ η dx0 dv0 - dv0) / 2) *
        (ψ ((1 + flockingEps ψ Lψ η dx0 dv0) *
          (dx0 + flockingSigma ψ Lψ η dx0 dv0 / η)) - η) := by rfl

/-- Explicit critical propagation speed `c_* > s` solving the algebraic bootstrap system
(`\eqref{cst}`). -/
noncomputable def criticalFlockingSpeed (ψ : ℝ → ℝ) (Lψ s η dx0 dv0 : ℝ) : ℝ :=
  let σ := flockingSigma ψ Lψ η dx0 dv0
  let ε := flockingEps ψ Lψ η dx0 dv0
  let κ := flockingKappa ψ Lψ η dx0 dv0
  max (s + (dx0 + σ / η) / ((1 / η) * Real.log (η * κ / (κ + σ) + 1)))
    (((1 + ε) / ε) * s)

/-- Definitional unfolding of `criticalFlockingSpeed`. -/
lemma criticalFlockingSpeed_def (ψ : ℝ → ℝ) (Lψ s η dx0 dv0 : ℝ) :
    criticalFlockingSpeed ψ Lψ s η dx0 dv0 =
      let σ := flockingSigma ψ Lψ η dx0 dv0
      let ε := flockingEps ψ Lψ η dx0 dv0
      let κ := flockingKappa ψ Lψ η dx0 dv0
      max (s + (dx0 + σ / η) / ((1 / η) * Real.log (η * κ / (κ + σ) + 1)))
        (((1 + ε) / ε) * s) := by rfl

/-- Explicit critical propagation speed computed from the nonincreasing rearrangement of `ψ`. -/
noncomputable def criticalFlockingSpeedRearr (ψ : ℝ → ℝ) (Lψ s η dx0 dv0 : ℝ) : ℝ :=
  criticalFlockingSpeed (nonincreasingRearrangement ψ) Lψ s η dx0 dv0

/-- Definitional unfolding of `criticalFlockingSpeedRearr`. -/
lemma criticalFlockingSpeedRearr_def (ψ : ℝ → ℝ) (Lψ s η dx0 dv0 : ℝ) :
    criticalFlockingSpeedRearr ψ Lψ s η dx0 dv0 =
      criticalFlockingSpeed (nonincreasingRearrangement ψ) Lψ s η dx0 dv0 := by rfl

/-- Explicit algebraic solvability for constant initial velocity (`\label{lem:notsocrazy}` and
`\label{rem:v0}`, antitone version): `criticalFlockingSpeed`, `flockingSigma`, and `flockingKappa`
satisfy `s < c_*`, `dv0 < σ`, `0 < κ`, and both bootstrap conditions `\eqref{crazy:1}`–
`\eqref{crazy:2}` (with `Lv0 = 0`) for every propagation speed `c ≥ c_*`. -/
theorem criticalSpeed_algebraic_conditions {ψ : ℝ → ℝ} {Lψ s η dx0 dv0 : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) (hanti : AntitoneOn ψ (Ici 0))
    (hs : 0 < s) (hη : 0 < η) (hdx0 : 0 ≤ dx0) (hdv0 : 0 ≤ dv0)
    (h_ass : η < ψ (dx0 + dv0 / η)) :
    (s < criticalFlockingSpeed ψ Lψ s η dx0 dv0 ∧
      dv0 < flockingSigma ψ Lψ η dx0 dv0 ∧
      0 < flockingKappa ψ Lψ η dx0 dv0) ∧
    ∀ c ≥ criticalFlockingSpeed ψ Lψ s η dx0 dv0,
      let σ := flockingSigma ψ Lψ η dx0 dv0
      let κ := flockingKappa ψ Lψ η dx0 dv0
      (κ + σ) * ((Real.exp (η * ((dx0 + σ / η) / (c - s))) - 1) / η) ≤ κ ∧
        η < ψ (c * ((dx0 + σ / η) / (c - s))) ∧
        2 * κ / (ψ (c * ((dx0 + σ / η) / (c - s))) - η) ≤ σ - dv0 := by
  set δ₀ := ψ (dx0 + dv0 / η) - η
  set M := max Lψ 1
  set σ := flockingSigma ψ Lψ η dx0 dv0
  set ε := flockingEps ψ Lψ η dx0 dv0
  set κ := flockingKappa ψ Lψ η dx0 dv0
  have hδ₀_pos : 0 < δ₀ := sub_pos.mpr h_ass
  have hM_ge_one : (1 : ℝ) ≤ M := le_max_right Lψ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  have hL_le_M : Lψ ≤ M := le_max_left Lψ 1
  have h4M_pos : 0 < 4 * M := by positivity
  have hσ_sub : σ - dv0 = η * δ₀ / (4 * M) := by
    rw [show σ = flockingSigma ψ Lψ η dx0 dv0 from rfl, flockingSigma_def]
    ring
  have hdv0_lt_σ : dv0 < σ := by
    have hpos : 0 < η * δ₀ / (4 * M) := div_pos (mul_pos hη hδ₀_pos) h4M_pos
    linarith [hσ_sub]
  have hσ_pos : 0 < σ := hdv0.trans_lt hdv0_lt_σ
  set A := dx0 + σ / η
  set A₀ := dx0 + dv0 / η
  have hA₀_nn : 0 ≤ A₀ := add_nonneg hdx0 (div_nonneg hdv0 hη.le)
  have hA_pos : 0 < A := add_pos_of_nonneg_of_pos hdx0 (div_pos hσ_pos hη)
  have hA1_pos : 0 < A + 1 := by positivity
  have hε_eq : ε = δ₀ / (4 * M * (A + 1)) := by
    rw [show ε = flockingEps ψ Lψ η dx0 dv0 from rfl, flockingEps_def]
  have hε_pos : 0 < ε := by
    rw [hε_eq]
    exact div_pos hδ₀_pos (mul_pos h4M_pos hA1_pos)
  set u₁ := (1 + ε) * A
  have hu₁_pos : 0 < u₁ := mul_pos (by positivity) hA_pos
  have hσ_div_η : (σ - dv0) / η = δ₀ / (4 * M) := by
    rw [hσ_sub]
    field_simp [hη.ne', h4M_pos.ne']
  have hεA_le : ε * A ≤ δ₀ / (4 * M) := by
    rw [hε_eq]
    have hfrac : A / (A + 1) ≤ 1 := (div_le_one hA1_pos).mpr (by linarith)
    have heq : δ₀ / (4 * M * (A + 1)) * A = (δ₀ / (4 * M)) * (A / (A + 1)) := by
      field_simp [h4M_pos.ne', hA1_pos.ne']
    rw [heq]
    exact mul_le_of_le_one_right (div_pos hδ₀_pos h4M_pos).le hfrac
  have hu₁_sub_A₀ : u₁ - A₀ = (σ - dv0) / η + ε * A := by
    dsimp only [u₁, A, A₀]
    field_simp [hη.ne']
    ring
  have hu₁_ge_A₀ : A₀ ≤ u₁ := by
    have hnn : 0 ≤ (σ - dv0) / η + ε * A :=
      add_nonneg (div_nonneg (sub_pos.mpr hdv0_lt_σ).le hη.le) (mul_pos hε_pos hA_pos).le
    linarith [hu₁_sub_A₀]
  have hu₁_diff_le : u₁ - A₀ ≤ δ₀ / (2 * M) := by
    have hsum : δ₀ / (4 * M) + δ₀ / (4 * M) = δ₀ / (2 * M) := by
      field_simp [hM_pos.ne']
      ring
    linarith [hu₁_sub_A₀, hσ_div_η, hεA_le, hsum]
  have hψ_u₁_sub : δ₀ / 2 ≤ ψ u₁ - η := by
    have habs := hψ.abs_sub_le hA₀_nn hu₁_pos.le
    have habs_arg : |A₀ - u₁| = u₁ - A₀ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu₁_ge_A₀)]
    rw [habs_arg] at habs
    have hM_cancel : M * (δ₀ / (2 * M)) = δ₀ / 2 := by field_simp [hM_pos.ne']
    have hdrop' : ψ A₀ - ψ u₁ ≤ δ₀ / 2 := by
      calc
        ψ A₀ - ψ u₁ ≤ Lψ * (u₁ - A₀) := (le_abs_self _).trans habs
        _ ≤ M * (u₁ - A₀) := mul_le_mul_of_nonneg_right hL_le_M (sub_nonneg.mpr hu₁_ge_A₀)
        _ ≤ M * (δ₀ / (2 * M)) := mul_le_mul_of_nonneg_left hu₁_diff_le hM_pos.le
        _ = δ₀ / 2 := hM_cancel
    have hδ_def : ψ A₀ - η = δ₀ := rfl
    linarith
  have hψ_u₁_pos : 0 < ψ u₁ - η := (half_pos hδ₀_pos).trans_le hψ_u₁_sub
  have hκ_eq : κ = ((σ - dv0) / 2) * (ψ u₁ - η) := by
    rw [show κ = flockingKappa ψ Lψ η dx0 dv0 from rfl, flockingKappa_def]
  have hκ_pos : 0 < κ := by
    rw [hκ_eq]
    exact mul_pos (half_pos (sub_pos.mpr hdv0_lt_σ)) hψ_u₁_pos
  have hκσ_pos : 0 < κ + σ := add_pos hκ_pos hσ_pos
  set L := Real.log (η * κ / (κ + σ) + 1)
  have harg_gt_one : 1 < η * κ / (κ + σ) + 1 := by
    linarith [div_pos (mul_pos hη hκ_pos) hκσ_pos]
  have hL_pos : 0 < L := Real.log_pos harg_gt_one
  set D₁ := (1 / η) * L
  have hD₁_pos : 0 < D₁ := mul_pos (one_div_pos.mpr hη) hL_pos
  set c₁ := s + A / D₁
  set c₂ := ((1 + ε) / ε) * s
  have hc_star_eq : criticalFlockingSpeed ψ Lψ s η dx0 dv0 = max c₁ c₂ := by
    rw [criticalFlockingSpeed_def]
  have hs_lt_cstar : s < criticalFlockingSpeed ψ Lψ s η dx0 dv0 := by
    rw [hc_star_eq]
    exact (lt_add_of_pos_right s (div_pos hA_pos hD₁_pos)).trans_le (le_max_left c₁ c₂)
  refine ⟨⟨hs_lt_cstar, hdv0_lt_σ, hκ_pos⟩, fun c hc ↦ ?_⟩
  have hsc : s < c := hs_lt_cstar.trans_le hc
  have hcs_pos : 0 < c - s := sub_pos.mpr hsc
  have hc_pos : 0 < c := hs.trans hsc
  rw [hc_star_eq] at hc
  have hc₁ : c₁ ≤ c := (le_max_left c₁ c₂).trans hc
  have hc₂ : c₂ ≤ c := (le_max_right c₁ c₂).trans hc
  set τ := A / (c - s)
  have hτ_pos : 0 < τ := div_pos hA_pos hcs_pos
  have hτ_le_D₁ : τ ≤ D₁ := by
    have hdiv : A / D₁ ≤ c - s := by linarith [hc₁]
    have hmul : A ≤ (c - s) * D₁ := (div_le_iff₀ hD₁_pos).mp hdiv
    exact (div_le_iff₀ hcs_pos).mpr (by linarith)
  have h_alg1 : (κ + σ) * ((Real.exp (η * τ) - 1) / η) ≤ κ := by
    have hητ_le : η * τ ≤ L := by
      have hm := mul_le_mul_of_nonneg_left hτ_le_D₁ hη.le
      have hcan : η * D₁ = L := by
        dsimp only [D₁]
        field_simp [hη.ne']
      rwa [hcan] at hm
    have hexp_le : Real.exp (η * τ) ≤ η * κ / (κ + σ) + 1 := by
      calc
        Real.exp (η * τ) ≤ Real.exp L := Real.exp_le_exp.mpr hητ_le
        _ = η * κ / (κ + σ) + 1 := Real.exp_log (zero_lt_one.trans harg_gt_one)
    have hdiv_le : (Real.exp (η * τ) - 1) / η ≤ κ / (κ + σ) := by
      rw [div_le_iff₀ hη]
      have heq : κ / (κ + σ) * η = η * κ / (κ + σ) := by ring
      linarith
    calc
      (κ + σ) * ((Real.exp (η * τ) - 1) / η) ≤ (κ + σ) * (κ / (κ + σ)) :=
        mul_le_mul_of_nonneg_left hdiv_le hκσ_pos.le
      _ = κ := mul_div_cancel₀ κ hκσ_pos.ne'
  have hc_ratio : c / (c - s) ≤ 1 + ε := by
    rw [div_le_iff₀ hcs_pos]
    have hεc : (1 + ε) * s ≤ ε * c := by
      have hm := mul_le_mul_of_nonneg_left hc₂ hε_pos.le
      have hcan : ε * (((1 + ε) / ε) * s) = (1 + ε) * s := by
        field_simp [hε_pos.ne']
      dsimp only [c₂] at hm
      rwa [hcan] at hm
    linarith
  have hcτ_le_u₁ : c * τ ≤ u₁ := by
    have heq : c * τ = (c / (c - s)) * A := by
      dsimp only [τ]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hc_ratio hA_pos.le
  have hψ_ge : ψ u₁ ≤ ψ (c * τ) :=
    hanti (mul_pos hc_pos hτ_pos).le hu₁_pos.le hcτ_le_u₁
  have h_alg2 : η < ψ (c * τ) := by linarith [hψ_u₁_pos, hψ_ge]
  have h_alg3 : 2 * κ / (ψ (c * τ) - η) ≤ σ - dv0 := by
    have h2κ : 2 * κ = (σ - dv0) * (ψ u₁ - η) := by
      rw [hκ_eq]
      ring
    calc
      2 * κ / (ψ (c * τ) - η) ≤ 2 * κ / (ψ u₁ - η) :=
        div_le_div_of_nonneg_left (by positivity) hψ_u₁_pos (sub_le_sub_right hψ_ge η)
      _ = ((σ - dv0) * (ψ u₁ - η)) / (ψ u₁ - η) := by rw [h2κ]
      _ = σ - dv0 := mul_div_cancel_right₀ (σ - dv0) hψ_u₁_pos.ne'
  exact ⟨h_alg1, h_alg2, h_alg3⟩

/-- Existential formulation of algebraic solvability for constant initial velocity. -/
theorem exists_criticalSpeed_algebraic_conditions {ψ : ℝ → ℝ} {Lψ s η dx0 dv0 : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) (hanti : AntitoneOn ψ (Ici 0))
    (hs : 0 < s) (hη : 0 < η) (hdx0 : 0 ≤ dx0) (hdv0 : 0 ≤ dv0)
    (h_ass : η < ψ (dx0 + dv0 / η)) :
    ∃ c_star > s, ∃ σ > dv0, ∃ κ > (0 : ℝ), ∀ c ≥ c_star,
      (κ + σ) * ((Real.exp (η * ((dx0 + σ / η) / (c - s))) - 1) / η) ≤ κ ∧
        η < ψ (c * ((dx0 + σ / η) / (c - s))) ∧
        2 * κ / (ψ (c * ((dx0 + σ / η) / (c - s))) - η) ≤ σ - dv0 := by
  obtain ⟨⟨hc_star, hσ, hκ⟩, hall⟩ :=
    criticalSpeed_algebraic_conditions hψ hanti hs hη hdx0 hdv0 h_ass
  exact ⟨criticalFlockingSpeed ψ Lψ s η dx0 dv0, hc_star,
    flockingSigma ψ Lψ η dx0 dv0, hσ,
    flockingKappa ψ Lψ η dx0 dv0, hκ, hall⟩

/-- Algebraic solvability for general Lipschitz influence functions via the nonincreasing
rearrangement. -/
theorem criticalSpeedRearr_algebraic_conditions {ψ : ℝ → ℝ} {Lψ s η dx0 dv0 : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) (hs : 0 < s) (hη : 0 < η) (hdx0 : 0 ≤ dx0) (hdv0 : 0 ≤ dv0)
    (h_ass : η < nonincreasingRearrangement ψ (dx0 + dv0 / η)) :
    (s < criticalFlockingSpeedRearr ψ Lψ s η dx0 dv0 ∧
      dv0 < flockingSigma (nonincreasingRearrangement ψ) Lψ η dx0 dv0 ∧
      0 < flockingKappa (nonincreasingRearrangement ψ) Lψ η dx0 dv0) ∧
    ∀ c ≥ criticalFlockingSpeedRearr ψ Lψ s η dx0 dv0,
      let σ := flockingSigma (nonincreasingRearrangement ψ) Lψ η dx0 dv0
      let κ := flockingKappa (nonincreasingRearrangement ψ) Lψ η dx0 dv0
      (κ + σ) * ((Real.exp (η * ((dx0 + σ / η) / (c - s))) - 1) / η) ≤ κ ∧
        η < nonincreasingRearrangement ψ (c * ((dx0 + σ / η) / (c - s))) ∧
        2 * κ / (nonincreasingRearrangement ψ (c * ((dx0 + σ / η) / (c - s))) - η) ≤
          σ - dv0 := by
  rw [criticalFlockingSpeedRearr_def]
  exact criticalSpeed_algebraic_conditions hψ.rearrangement
    (nonincreasingRearrangement_antitoneOn hψ.continuousOn) hs hη hdx0 hdv0 h_ass

end AlgebraicSolvability

/-! ### 2. Main Flocking Theorem -/

section MainFlockingTheorem

/-- Constant initial velocity trajectories bounded in norm by `s` belong to `InVelSpace s 0`. -/
lemma inVelSpace_zero_of_const {N d : ℕ} {s : ℝ}
    {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv₀_const : ∀ i : Fin N, ∀ t ≤ (0 : ℝ), v₀ i t = v₀ i 0)
    (hv₀_le : ∀ i : Fin N, ‖v₀ i 0‖ ≤ s) :
    InVelSpace s 0 v₀ := by
  rw [inVelSpace_iff]
  refine ⟨fun i ↦ continuousOn_const.congr fun t ht ↦ hv₀_const i t ht, fun i t ht ↦ ?_⟩
  rw [hv₀_const i t ht]
  exact hv₀_le i

/-- Constant initial velocity trajectories have `0`-Lipschitz seminorm on `(-∞, 0]`. -/
private lemma norm_vel_sub_le_zero_of_const {N d : ℕ}
    {v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv₀_const : ∀ i : Fin N, ∀ t ≤ (0 : ℝ), v₀ i t = v₀ i 0) :
    ∀ i : Fin N, ∀ t₁ ≤ (0 : ℝ), ∀ t₂ ≤ (0 : ℝ),
      ‖v₀ i t₁ - v₀ i t₂‖ ≤ 0 * |t₁ - t₂| := fun i t₁ ht₁ t₂ ht₂ ↦ by
  rw [hv₀_const i t₁ ht₁, hv₀_const i t₂ ht₂, sub_self, norm_zero, zero_mul]

/-- Along any global discrete solution with initial velocities constant on `(-∞, 0]`, the initial
velocity-delay defect `D(0)` vanishes (`velDelayDefect ψ c x v 0 = 0`). -/
lemma velDelayDefect_zero_eq_zero_of_const {N d : ℕ} {ψ : ℝ → ℝ} {c : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv₀_const : ∀ i : Fin N, ∀ t ≤ (0 : ℝ), v₀ i t = v₀ i 0)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) :
    velDelayDefect ψ c x v 0 = 0 := by
  rw [velDelayDefect_def]
  split_ifs with hN
  · have hterm_zero : ∀ i : Fin N,
        ((1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
          ψ ‖x j (0 - delayTime c (x j) (x i 0) 0) - x i 0‖ *
            ‖v j (0 - delayTime c (x j) (x i 0) 0) - v j 0‖).toNNReal = 0 := fun i ↦ by
      have hsum : (∑ j ∈ Finset.univ.erase i,
          ψ ‖x j (0 - delayTime c (x j) (x i 0) 0) - x i 0‖ *
            ‖v j (0 - delayTime c (x j) (x i 0) 0) - v j 0‖) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hret : 0 - delayTime c (x j) (x i 0) 0 ≤ 0 := by
            linarith [delayTime_nonneg c (x j) (x i 0) 0]
          rw [hsol.vel_eq_ic j hret, hsol.vel_eq_ic j le_rfl, hv₀_const j _ hret,
            sub_self, norm_zero, mul_zero]
      rw [hsum, mul_zero, Real.toNNReal_zero]
    have hsup : (Finset.univ.sup fun i : Fin N ↦
        ((1 / ((N : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i,
          ψ ‖x j (0 - delayTime c (x j) (x i 0) 0) - x i 0‖ *
            ‖v j (0 - delayTime c (x j) (x i 0) 0) - v j 0‖).toNNReal) = 0 :=
      le_antisymm (Finset.sup_le fun i _ ↦ (hterm_zero i).le) bot_le
    rw [hsup, NNReal.coe_zero]
  · rfl

/-- Exponential decay of `velDiam` and a uniform upper bound on `posDiam` imply
`IsAsymptoticFlocking`. -/
private lemma isAsymptoticFlocking_of_exp_decay {N d : ℕ} {σ η M : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hη : 0 < η)
    (hvel : ∀ t > (0 : ℝ), velDiam v t < σ * Real.exp (-η * t))
    (hpos : ∀ t ≥ (0 : ℝ), posDiam x t ≤ M) :
    IsAsymptoticFlocking x v := by
  rw [isAsymptoticFlocking_iff_exists_bound]
  refine ⟨⟨M, fun t ht ↦ hpos t ht⟩, ?_⟩
  have htend_exp : Tendsto (fun t : ℝ ↦ σ * Real.exp (-η * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -η * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη)
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  exact squeeze_zero' (Eventually.of_forall fun t ↦ velDiam_nonneg v t)
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hvel t ht).le) htend_exp

/-- Critical propagation speed flocking theorem (`\label{thm:flocking}`, antitone influence
function version): for constant initial velocities in `V_s^0` satisfying `\eqref{ass:bb}`, every
global solution with `c ≥ criticalFlockingSpeed` enjoys exponential velocity alignment, uniformly
bounded spatial diameter, and asymptotic flocking. -/
theorem flocking_of_constant_ic {N d : ℕ} {ψ : ℝ → ℝ} {Lψ s η c : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hanti : AntitoneOn ψ (Ici 0))
    (hs : 0 < s) (hη : 0 < η) (hic : IsCompatibleIC x₀ v₀)
    (hv₀_const : ∀ i : Fin N, ∀ t ≤ (0 : ℝ), v₀ i t = v₀ i 0)
    (hv₀_le : ∀ i : Fin N, ‖v₀ i 0‖ ≤ s)
    (h_ass : η < ψ (posDiam x₀ 0 + velDiam v₀ 0 / η))
    (hc : criticalFlockingSpeed ψ Lψ s η (posDiam x₀ 0) (velDiam v₀ 0) ≤ c)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) :
    (∀ t > (0 : ℝ),
      velDiam v t <
        flockingSigma ψ Lψ η (posDiam x₀ 0) (velDiam v₀ 0) * Real.exp (-η * t)) ∧
      (∀ t ≥ (0 : ℝ),
        posDiam x t ≤
          posDiam x₀ 0 + flockingSigma ψ Lψ η (posDiam x₀ 0) (velDiam v₀ 0) / η) ∧
      IsAsymptoticFlocking x v := by
  obtain ⟨⟨hs_lt_cstar, hσ_gt, hκ_pos⟩, hall⟩ :=
    criticalSpeed_algebraic_conditions hψ hanti hs hη
      (posDiam_nonneg x₀ 0) (velDiam_nonneg v₀ 0) h_ass
  obtain ⟨halg1, halg2, halg3⟩ := hall c hc
  have hsc : s < c := hs_lt_cstar.trans_le hc
  have hv₀ : InVelSpace s 0 v₀ := inVelSpace_zero_of_const hv₀_const hv₀_le
  have hv : ∀ T ≥ (0 : ℝ), InVelSpace s T v :=
    fun T _ ↦ inVelSpace_of_isDiscreteGlobalSol hψ hs.le hv₀ hsol T
  have hκ0 : velDelayDefect ψ c x v 0 <
      flockingKappa ψ Lψ η (posDiam x₀ 0) (velDiam v₀ 0) := by
    rw [velDelayDefect_zero_eq_zero_of_const hv₀_const hsol]
    exact hκ_pos
  have h1 : (0 : ℝ) *
      ((posDiam x₀ 0 + flockingSigma ψ Lψ η (posDiam x₀ 0) (velDiam v₀ 0) / η) / (c - s)) +
      (flockingKappa ψ Lψ η (posDiam x₀ 0) (velDiam v₀ 0) +
        flockingSigma ψ Lψ η (posDiam x₀ 0) (velDiam v₀ 0)) *
      ((Real.exp (η * ((posDiam x₀ 0 +
        flockingSigma ψ Lψ η (posDiam x₀ 0) (velDiam v₀ 0) / η) / (c - s))) - 1) / η) ≤
      flockingKappa ψ Lψ η (posDiam x₀ 0) (velDiam v₀ 0) := by
    rw [zero_mul, zero_add]
    exact halg1
  obtain ⟨hdecay, hpos⟩ := exp_decay_of_algebraic_conditions hψ hanti hs hsc hη le_rfl hic hv₀
    (norm_vel_sub_le_zero_of_const hv₀_const) hsol hv hκ0 hσ_gt h1 halg2 halg3
  have hvel : ∀ t > (0 : ℝ),
      velDiam v t <
        flockingSigma ψ Lψ η (posDiam x₀ 0) (velDiam v₀ 0) * Real.exp (-η * t) :=
    fun t ht ↦ (hdecay t ht).1
  exact ⟨hvel, hpos, isAsymptoticFlocking_of_exp_decay hη hvel hpos⟩

/-- Global unique solvability and asymptotic flocking above the critical propagation speed
(`\label{thm:flocking}`, antitone influence function version). -/
theorem existsUnique_globalSol_and_flocking {N d : ℕ} {ψ : ℝ → ℝ} {Lψ s η : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hanti : AntitoneOn ψ (Ici 0))
    (hs : 0 < s) (hη : 0 < η) (hic : IsCompatibleIC x₀ v₀)
    (hv₀_const : ∀ i : Fin N, ∀ t ≤ (0 : ℝ), v₀ i t = v₀ i 0)
    (hv₀_le : ∀ i : Fin N, ‖v₀ i 0‖ ≤ s)
    (h_ass : η < ψ (posDiam x₀ 0 + velDiam v₀ 0 / η)) :
    ∃ c_star > s, ∀ c ≥ c_star,
      (∃! p : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) ×
          (Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
        IsDiscreteGlobalSol ψ c x₀ v₀ p.1 p.2) ∧
      ∀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
        IsDiscreteGlobalSol ψ c x₀ v₀ x v → IsAsymptoticFlocking x v := by
  have hc_star_gt : s < criticalFlockingSpeed ψ Lψ s η (posDiam x₀ 0) (velDiam v₀ 0) :=
    (criticalSpeed_algebraic_conditions hψ hanti hs hη
      (posDiam_nonneg x₀ 0) (velDiam_nonneg v₀ 0) h_ass).1.1
  refine ⟨criticalFlockingSpeed ψ Lψ s η (posDiam x₀ 0) (velDiam v₀ 0), hc_star_gt,
    fun c hc ↦ ⟨existsUnique_globalDiscreteSol hψ hs.le (hc_star_gt.trans_le hc) hic
      (inVelSpace_zero_of_const hv₀_const hv₀_le),
      fun x v hsol ↦
        (flocking_of_constant_ic hψ hanti hs hη hic hv₀_const hv₀_le h_ass hc hsol).2.2⟩⟩

/-- Critical propagation speed flocking theorem for general Lipschitz influence functions via the
nonincreasing rearrangement. -/
theorem flocking_of_constant_ic_rearrangement {N d : ℕ} {ψ : ℝ → ℝ} {Lψ s η c : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs : 0 < s) (hη : 0 < η) (hic : IsCompatibleIC x₀ v₀)
    (hv₀_const : ∀ i : Fin N, ∀ t ≤ (0 : ℝ), v₀ i t = v₀ i 0)
    (hv₀_le : ∀ i : Fin N, ‖v₀ i 0‖ ≤ s)
    (h_ass : η < nonincreasingRearrangement ψ (posDiam x₀ 0 + velDiam v₀ 0 / η))
    (hc : criticalFlockingSpeedRearr ψ Lψ s η (posDiam x₀ 0) (velDiam v₀ 0) ≤ c)
    (hsol : IsDiscreteGlobalSol ψ c x₀ v₀ x v) :
    (∀ t > (0 : ℝ),
      velDiam v t <
        flockingSigma (nonincreasingRearrangement ψ) Lψ η (posDiam x₀ 0) (velDiam v₀ 0) *
          Real.exp (-η * t)) ∧
      (∀ t ≥ (0 : ℝ),
        posDiam x t ≤
          posDiam x₀ 0 +
            flockingSigma (nonincreasingRearrangement ψ) Lψ η (posDiam x₀ 0) (velDiam v₀ 0) /
              η) ∧
      IsAsymptoticFlocking x v := by
  obtain ⟨⟨hs_lt_cstar, hσ_gt, hκ_pos⟩, hall⟩ :=
    criticalSpeedRearr_algebraic_conditions hψ hs hη
      (posDiam_nonneg x₀ 0) (velDiam_nonneg v₀ 0) h_ass
  obtain ⟨halg1, halg2, halg3⟩ := hall c hc
  have hsc : s < c := hs_lt_cstar.trans_le hc
  have hv₀ : InVelSpace s 0 v₀ := inVelSpace_zero_of_const hv₀_const hv₀_le
  have hv : ∀ T ≥ (0 : ℝ), InVelSpace s T v :=
    fun T _ ↦ inVelSpace_of_isDiscreteGlobalSol hψ hs.le hv₀ hsol T
  have hκ0 : velDelayDefect ψ c x v 0 <
      flockingKappa (nonincreasingRearrangement ψ) Lψ η (posDiam x₀ 0) (velDiam v₀ 0) := by
    rw [velDelayDefect_zero_eq_zero_of_const hv₀_const hsol]
    exact hκ_pos
  have h1 : (0 : ℝ) * ((posDiam x₀ 0 +
      flockingSigma (nonincreasingRearrangement ψ) Lψ η (posDiam x₀ 0) (velDiam v₀ 0) / η) /
        (c - s)) +
      (flockingKappa (nonincreasingRearrangement ψ) Lψ η (posDiam x₀ 0) (velDiam v₀ 0) +
        flockingSigma (nonincreasingRearrangement ψ) Lψ η (posDiam x₀ 0) (velDiam v₀ 0)) *
      ((Real.exp (η * ((posDiam x₀ 0 +
        flockingSigma (nonincreasingRearrangement ψ) Lψ η (posDiam x₀ 0) (velDiam v₀ 0) / η) /
          (c - s))) - 1) / η) ≤
      flockingKappa (nonincreasingRearrangement ψ) Lψ η (posDiam x₀ 0) (velDiam v₀ 0) := by
    rw [zero_mul, zero_add]
    exact halg1
  obtain ⟨hdecay, hpos⟩ := exp_decay_of_algebraic_conditions_rearrangement hψ hs hsc hη le_rfl hic
    hv₀ (norm_vel_sub_le_zero_of_const hv₀_const) hsol hv hκ0 hσ_gt h1 halg2 halg3
  have hvel : ∀ t > (0 : ℝ),
      velDiam v t <
        flockingSigma (nonincreasingRearrangement ψ) Lψ η (posDiam x₀ 0) (velDiam v₀ 0) *
          Real.exp (-η * t) :=
    fun t ht ↦ (hdecay t ht).1
  exact ⟨hvel, hpos, isAsymptoticFlocking_of_exp_decay hη hvel hpos⟩

/-- Global unique solvability and asymptotic flocking above the critical propagation speed for
general Lipschitz influence functions via the nonincreasing rearrangement. -/
theorem existsUnique_globalSol_and_flocking_rearrangement {N d : ℕ} {ψ : ℝ → ℝ} {Lψ s η : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs : 0 < s) (hη : 0 < η) (hic : IsCompatibleIC x₀ v₀)
    (hv₀_const : ∀ i : Fin N, ∀ t ≤ (0 : ℝ), v₀ i t = v₀ i 0)
    (hv₀_le : ∀ i : Fin N, ‖v₀ i 0‖ ≤ s)
    (h_ass : η < nonincreasingRearrangement ψ (posDiam x₀ 0 + velDiam v₀ 0 / η)) :
    ∃ c_star > s, ∀ c ≥ c_star,
      (∃! p : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) ×
          (Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
        IsDiscreteGlobalSol ψ c x₀ v₀ p.1 p.2) ∧
      ∀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
        IsDiscreteGlobalSol ψ c x₀ v₀ x v → IsAsymptoticFlocking x v := by
  have hc_star_gt : s < criticalFlockingSpeedRearr ψ Lψ s η (posDiam x₀ 0) (velDiam v₀ 0) :=
    (criticalSpeedRearr_algebraic_conditions hψ hs hη
      (posDiam_nonneg x₀ 0) (velDiam_nonneg v₀ 0) h_ass).1.1
  refine ⟨criticalFlockingSpeedRearr ψ Lψ s η (posDiam x₀ 0) (velDiam v₀ 0), hc_star_gt,
    fun c hc ↦ ⟨existsUnique_globalDiscreteSol hψ hs.le (hc_star_gt.trans_le hc) hic
      (inVelSpace_zero_of_const hv₀_const hv₀_le),
      fun x v hsol ↦
        (flocking_of_constant_ic_rearrangement hψ hs hη hic hv₀_const hv₀_le h_ass hc hsol).2.2⟩⟩

end MainFlockingTheorem

/-! ### 3. Power-Law Tail Condition -/

section PowerLawTail

/-- Characterization of the `EReal`-valued lower-limit tail condition
`\liminf_{r \to \infty} \psi(r) / r^\alpha > 0` (`\eqref{corr:CS:cond}`) as an eventual power-law
lower bound `c₀ * r ^ α ≤ ψ r`. -/
theorem pos_ereal_liminf_div_rpow_iff {ψ : ℝ → ℝ} {α : ℝ} :
    (0 : EReal) < Filter.liminf (fun r : ℝ ↦ ((ψ r / r ^ α : ℝ) : EReal)) atTop ↔
      ∃ c₀ > (0 : ℝ), ∀ᶠ r in atTop, c₀ * r ^ α ≤ ψ r := by
  set L := Filter.liminf (fun r : ℝ ↦ ((ψ r / r ^ α : ℝ) : EReal)) atTop
  constructor
  · intro hL
    have hex_c₀ : ∃ c₀ : ℝ, 0 < c₀ ∧ (c₀ : EReal) < L := by
      revert hL
      refine EReal.rec ?_ ?_ ?_ L
      · intro hbot; exact absurd hbot (not_lt_of_ge bot_le)
      · intro x hx
        have hx_pos : 0 < x := EReal.coe_pos.mp hx
        exact ⟨x / 2, half_pos hx_pos, EReal.coe_lt_coe_iff.mpr (half_lt_self hx_pos)⟩
      · intro _; exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
    obtain ⟨c₀, hc₀_pos, hc₀_lt⟩ := hex_c₀
    refine ⟨c₀, hc₀_pos, ?_⟩
    filter_upwards [Filter.eventually_lt_of_lt_liminf hc₀_lt,
      eventually_gt_atTop (0 : ℝ)] with r hr_lt hr_pos
    have hr_div : c₀ < ψ r / r ^ α := EReal.coe_lt_coe_iff.mp hr_lt
    exact ((lt_div_iff₀ (Real.rpow_pos_of_pos hr_pos α)).mp hr_div).le
  · rintro ⟨c₀, hc₀_pos, hev⟩
    have hle : (c₀ : EReal) ≤ L := by
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with r hr_le hr_pos
      exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (Real.rpow_pos_of_pos hr_pos α)).mpr hr_le)
    exact (EReal.coe_pos.mpr hc₀_pos).trans_le hle

private lemma exists_eta_of_antitone_liminf_pos {Φ : ℝ → ℝ} {α dx0 dv0 : ℝ}
    (hanti : AntitoneOn Φ (Ici 0)) (hα : -1 < α)
    (hlim : (0 : EReal) < Filter.liminf (fun r : ℝ ↦ ((Φ r / r ^ α : ℝ) : EReal)) atTop)
    (hdx0 : 0 ≤ dx0) (hdv0 : 0 ≤ dv0) :
    ∃ η > (0 : ℝ), η < Φ (dx0 + dv0 / η) := by
  obtain ⟨c₀, hc₀_pos, hev⟩ := pos_ereal_liminf_div_rpow_iff.mp hlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  set R := max R₀ 1
  have hR_ge_one : (1 : ℝ) ≤ R := le_max_right R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  have htail : ∀ r ≥ R, c₀ * r ^ α ≤ Φ r := fun r hr ↦ hR₀ r ((le_max_left R₀ 1).trans hr)
  rcases eq_or_lt_of_le hdv0 with rfl | hdv0_pos
  · set M := max dx0 R
    have hM_pos : 0 < M := hR_pos.trans_le (le_max_right dx0 R)
    have hcM_pos : 0 < c₀ * M ^ α := mul_pos hc₀_pos (Real.rpow_pos_of_pos hM_pos α)
    have hΦM_le : Φ M ≤ Φ dx0 := hanti hdx0 hM_pos.le (le_max_left dx0 R)
    have hlow : c₀ * M ^ α ≤ Φ dx0 := (htail M (le_max_right dx0 R)).trans hΦM_le
    refine ⟨(c₀ * M ^ α) / 2, half_pos hcM_pos, ?_⟩
    rw [zero_div, add_zero]
    exact (half_lt_self hcM_pos).trans_le hlow
  · rcases lt_or_ge α 0 with hα_neg | hα_nonneg
    · have h1α_pos : 0 < 1 + α := by linarith
      set B := max dx0 R
      have hB_pos : 0 < B := hR_pos.trans_le (le_max_right dx0 R)
      set K := c₀ * (2 * dv0) ^ α
      have hK_pos : 0 < K := mul_pos hc₀_pos (Real.rpow_pos_of_pos (by positivity) α)
      set η := min (dv0 / B) ((K / 2) ^ (1 / (1 + α)))
      have hη_pos : 0 < η := lt_min (div_pos hdv0_pos hB_pos)
        (Real.rpow_pos_of_pos (half_pos hK_pos) _)
      have hB_le_div : B ≤ dv0 / η := by
        rw [le_div_iff₀ hη_pos]
        have hη_le1 : η ≤ dv0 / B := min_le_left _ _
        have hm := mul_le_mul_of_nonneg_left hη_le1 hB_pos.le
        rwa [mul_div_cancel₀ dv0 hB_pos.ne'] at hm
      have hR_le_arg : R ≤ dx0 + dv0 / η := by
        linarith [(le_max_right dx0 R).trans hB_le_div]
      have harg_pos : 0 < dx0 + dv0 / η := hR_pos.trans_le hR_le_arg
      have harg_le : dx0 + dv0 / η ≤ (2 * dv0) / η := by
        have hdx_le : dx0 ≤ dv0 / η := (le_max_left dx0 R).trans hB_le_div
        have heq : dv0 / η + dv0 / η = (2 * dv0) / η := by ring
        linarith
      have hrpow_ge : ((2 * dv0) / η) ^ α ≤ (dx0 + dv0 / η) ^ α :=
        Real.rpow_le_rpow_of_nonpos harg_pos harg_le hα_neg.le
      have hdiv_rpow : c₀ * ((2 * dv0) / η) ^ α = K / η ^ α := by
        rw [Real.div_rpow (by positivity) hη_pos.le α]
        dsimp only [K]
        ring
      have hη_pow_lt : η * η ^ α < K := by
        have hpow_eq : η * η ^ α = η ^ (1 + α) := by
          rw [Real.rpow_add hη_pos 1 α, Real.rpow_one]
        have hpow_le : η ^ (1 + α) ≤ K / 2 := by
          calc
            η ^ (1 + α) ≤ ((K / 2) ^ (1 / (1 + α))) ^ (1 + α) :=
              Real.rpow_le_rpow hη_pos.le (min_le_right _ _) h1α_pos.le
            _ = (K / 2) ^ ((1 / (1 + α)) * (1 + α)) :=
              (Real.rpow_mul (half_pos hK_pos).le _ _).symm
            _ = K / 2 := by
              rw [one_div_mul_cancel h1α_pos.ne', Real.rpow_one]
        linarith [half_lt_self hK_pos]
      have hη_lt_Kdiv : η < K / η ^ α :=
        (lt_div_iff₀ (Real.rpow_pos_of_pos hη_pos α)).mpr hη_pow_lt
      refine ⟨η, hη_pos, ?_⟩
      calc
        η < K / η ^ α := hη_lt_Kdiv
        _ = c₀ * ((2 * dv0) / η) ^ α := hdiv_rpow.symm
        _ ≤ c₀ * (dx0 + dv0 / η) ^ α := mul_le_mul_of_nonneg_left hrpow_ge hc₀_pos.le
        _ ≤ Φ (dx0 + dv0 / η) := htail (dx0 + dv0 / η) hR_le_arg
    · set η := min (c₀ / 2) (dv0 / R)
      have hη_pos : 0 < η := lt_min (half_pos hc₀_pos) (div_pos hdv0_pos hR_pos)
      have hR_le_div : R ≤ dv0 / η := by
        rw [le_div_iff₀ hη_pos]
        have hm := mul_le_mul_of_nonneg_left (min_le_right (c₀ / 2) (dv0 / R)) hR_pos.le
        rwa [mul_div_cancel₀ dv0 hR_pos.ne'] at hm
      have hR_le_arg : R ≤ dx0 + dv0 / η := by linarith
      have hone_le_rpow : 1 ≤ (dx0 + dv0 / η) ^ α :=
        Real.one_le_rpow (hR_ge_one.trans hR_le_arg) hα_nonneg
      refine ⟨η, hη_pos, ?_⟩
      calc
        η ≤ c₀ / 2 := min_le_left _ _
        _ < c₀ := half_lt_self hc₀_pos
        _ = c₀ * 1 := (mul_one c₀).symm
        _ ≤ c₀ * (dx0 + dv0 / η) ^ α := mul_le_mul_of_nonneg_left hone_le_rpow hc₀_pos.le
        _ ≤ Φ (dx0 + dv0 / η) := htail (dx0 + dv0 / η) hR_le_arg

/-- Power-law tail sufficiency for the nonincreasing rearrangement: if
`nonincreasingRearrangement ψ` decays slower than `r ^ α` for some `α > -1`, then for all
initial diameters `dx0, dv0 ≥ 0` there exists `η > 0` satisfying `\eqref{ass:bb}` for
`nonincreasingRearrangement ψ`. -/
theorem exists_eta_of_liminf_pos_rearrangement {ψ : ℝ → ℝ} {Lψ α dx0 dv0 : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) (hα : -1 < α)
    (hlim : (0 : EReal) <
      Filter.liminf (fun r : ℝ ↦ ((nonincreasingRearrangement ψ r / r ^ α : ℝ) : EReal)) atTop)
    (hdx0 : 0 ≤ dx0) (hdv0 : 0 ≤ dv0) :
    ∃ η > (0 : ℝ), η < nonincreasingRearrangement ψ (dx0 + dv0 / η) :=
  exists_eta_of_antitone_liminf_pos (nonincreasingRearrangement_antitoneOn hψ.continuousOn)
    hα hlim hdx0 hdv0

/-- Power-law tail sufficiency (`\label{corr:CS}`, antitone influence function version): if an
antitone influence function `ψ` satisfies `\eqref{corr:CS:cond}` with `α > -1`, then for all
`dx0, dv0 ≥ 0` there exists `η > 0` such that `η < ψ (dx0 + dv0 / η)`. -/
theorem exists_eta_of_liminf_pos {ψ : ℝ → ℝ} {Lψ α dx0 dv0 : ℝ}
    (hψ : IsInfluenceFn ψ Lψ) (hanti : AntitoneOn ψ (Ici 0)) (hα : -1 < α)
    (hlim : (0 : EReal) < Filter.liminf (fun r : ℝ ↦ ((ψ r / r ^ α : ℝ) : EReal)) atTop)
    (hdx0 : 0 ≤ dx0) (hdv0 : 0 ≤ dv0) :
    ∃ η > (0 : ℝ), η < ψ (dx0 + dv0 / η) := by
  have hrearr_eq : ∀ {r : ℝ}, 0 ≤ r → nonincreasingRearrangement ψ r = ψ r := fun {r} hr ↦
    le_antisymm (nonincreasingRearrangement_le hψ hr)
      (le_nonincreasingRearrangement hr fun u hu ↦ hanti hu.1 hr hu.2)
  have hlim_rearr : (0 : EReal) <
      Filter.liminf (fun r : ℝ ↦ ((nonincreasingRearrangement ψ r / r ^ α : ℝ) : EReal)) atTop := by
    have hcongr : (fun r : ℝ ↦ ((ψ r / r ^ α : ℝ) : EReal)) =ᶠ[atTop]
        fun r : ℝ ↦ ((nonincreasingRearrangement ψ r / r ^ α : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [hrearr_eq hr]
    rwa [Filter.liminf_congr hcongr] at hlim
  obtain ⟨η, hη_pos, hη_lt⟩ :=
    exists_eta_of_liminf_pos_rearrangement hψ hα hlim_rearr hdx0 hdv0
  rw [hrearr_eq (add_nonneg hdx0 (div_nonneg hdv0 hη_pos.le))] at hη_lt
  exact ⟨η, hη_pos, hη_lt⟩

end PowerLawTail

/-! ### 4. Canonical Cucker–Smale Weight -/

section CanonicalCSWeight

/-- Canonical Cucker–Smale communication weight `ψ(r) = (1 + r^2)^(-β)` (`\eqref{CS:psi}`). -/
noncomputable def csInfluence (β r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-β)

/-- Definitional unfolding of `csInfluence`. -/
lemma csInfluence_def (β r : ℝ) :
    csInfluence β r = (1 + r ^ 2) ^ (-β) := by rfl

/-- For `β ≥ 0`, `csInfluence β` is antitone on `[0, ∞)`. -/
theorem antitoneOn_csInfluence {β : ℝ} (hβ : 0 ≤ β) :
    AntitoneOn (csInfluence β) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [csInfluence_def, csInfluence_def, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity)]
  have hsq : 1 + r₁ ^ 2 ≤ 1 + r₂ ^ 2 := by nlinarith [mem_Ici.mp hr₁, mem_Ici.mp hr₂]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) β)
    (Real.rpow_le_rpow (by positivity) hsq hβ)

/-- For `β ≥ 0`, `csInfluence β` satisfies `IsInfluenceFn (csInfluence β) β`. -/
theorem isInfluenceFn_csInfluence {β : ℝ} (hβ : 0 ≤ β) :
    IsInfluenceFn (csInfluence β) β := by
  rw [isInfluenceFn_iff]
  have hle_one : ∀ r : ℝ, csInfluence β r ≤ 1 := fun r ↦ by
    rw [csInfluence_def, Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [sq_nonneg r]) hβ)
  have hnn : ∀ r : ℝ, 0 ≤ csInfluence β r := fun r ↦ by
    rw [csInfluence_def]
    exact Real.rpow_nonneg (by positivity) (-β)
  refine ⟨fun r _ ↦ ⟨hnn r, hle_one r⟩, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt (csInfluence β) (2 * r * (-β) * (1 + r ^ 2) ^ (-β - 1)) (Ici 0) r := by
    intro r _
    have hd_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      have hd_rp := Real.hasDerivAt_rpow_const (x := r) (p := 2) (Or.inr (by norm_num))
      have hfun_sq : (fun x : ℝ ↦ x ^ (2 : ℝ)) = fun x : ℝ ↦ x ^ 2 := funext Real.rpow_two
      have hval_sq : 2 * r ^ ((2 : ℝ) - 1) = 2 * r := by
        rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
      rwa [hfun_sq, hval_sq] at hd_rp
    have hd_quad : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
      simpa using hd_sq.const_add 1
    have hd_rpow := hd_quad.rpow_const (p := -β) (Or.inl (by positivity))
    have hfun : (fun x : ℝ ↦ (1 + x ^ 2) ^ (-β)) = csInfluence β :=
      funext fun x ↦ (csInfluence_def β x).symm
    rw [hfun] at hd_rpow
    exact hd_rpow.hasDerivWithinAt
  have hbound : ∀ r ∈ Ici (0 : ℝ), ‖2 * r * (-β) * (1 + r ^ 2) ^ (-β - 1)‖ ≤ β := by
    intro r hr
    have hr0 : 0 ≤ r := mem_Ici.mp hr
    have hbase : 0 < 1 + r ^ 2 := by positivity
    have hrpow_split : (1 + r ^ 2) ^ (-β - 1) = csInfluence β r / (1 + r ^ 2) := by
      rw [Real.rpow_sub hbase, Real.rpow_one, csInfluence_def]
    rw [Real.norm_eq_abs, hrpow_split]
    have hexpr : 2 * r * (-β) * (csInfluence β r / (1 + r ^ 2)) =
        -(β * (2 * r / (1 + r ^ 2)) * csInfluence β r) := by ring
    rw [hexpr, abs_neg]
    have hfrac_nn : 0 ≤ 2 * r / (1 + r ^ 2) := div_nonneg (by positivity) hbase.le
    have hfrac_le : 2 * r / (1 + r ^ 2) ≤ 1 :=
      (div_le_one hbase).mpr (by nlinarith [sq_nonneg (r - 1)])
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hβ hfrac_nn) (hnn r))]
    calc
      β * (2 * r / (1 + r ^ 2)) * csInfluence β r ≤ β * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfrac_le hβ) (hle_one r) (hnn r) (by positivity)
      _ = β := by ring
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hr₂ hr₁
  simpa only [Real.norm_eq_abs] using hmvt

/-- For `β ≥ 0`, the power-law lower-limit condition `\eqref{corr:CS:cond}` holds for some
`α > -1` on `csInfluence β` if and only if `β < 1 / 2`. -/
theorem csInfluence_liminf_pos_iff {β : ℝ} (hβ : 0 ≤ β) :
    (∃ α > (-1 : ℝ),
      (0 : EReal) <
        Filter.liminf (fun r : ℝ ↦ ((csInfluence β r / r ^ α : ℝ) : EReal)) atTop) ↔
      β < 1 / 2 := by
  constructor
  · rintro ⟨α, hα, hlim⟩
    by_contra hnot
    have hβ_ge : 1 / 2 ≤ β := not_lt.mp hnot
    obtain ⟨c₀, hc₀_pos, hev⟩ := pos_ereal_liminf_div_rpow_iff.mp hlim
    obtain ⟨R, hR⟩ := eventually_atTop.mp hev
    set γ := α + 2 * β
    have hγ_pos : 0 < γ := by linarith
    set r := max (max R 1) ((c₀⁻¹ + 1) ^ (1 / γ))
    have hr_ge_one : (1 : ℝ) ≤ r := (le_max_right R 1).trans (le_max_left _ _)
    have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge_one
    have hr_R : R ≤ r := (le_max_left R 1).trans (le_max_left _ _)
    have hlow : c₀ * r ^ α ≤ csInfluence β r := hR r hr_R
    have hup : csInfluence β r ≤ r ^ (-2 * β) := by
      rw [csInfluence_def]
      calc
        (1 + r ^ 2) ^ (-β) ≤ (r ^ 2) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = (r ^ (2 : ℝ)) ^ (-β) := by rw [Real.rpow_two]
        _ = r ^ (-2 * β) := by rw [← Real.rpow_mul hr_pos.le]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right (hlow.trans hup)
      (Real.rpow_pos_of_pos hr_pos (2 * β)).le
    have hlhs : c₀ * r ^ α * r ^ (2 * β) = c₀ * r ^ γ := by
      rw [mul_assoc, ← Real.rpow_add hr_pos α (2 * β)]
    have hrhs : r ^ (-2 * β) * r ^ (2 * β) = 1 := by
      rw [← Real.rpow_add hr_pos, show -2 * β + 2 * β = 0 by ring, Real.rpow_zero]
    rw [hlhs, hrhs] at hmul
    have hr_pow_le : r ^ γ ≤ c₀⁻¹ := by
      have hm := (le_div_iff₀' hc₀_pos).mpr hmul
      rwa [one_div] at hm
    have hr_pow_ge : c₀⁻¹ + 1 ≤ r ^ γ := by
      have hbase_nn : 0 ≤ c₀⁻¹ + 1 := by positivity
      calc
        c₀⁻¹ + 1 = ((c₀⁻¹ + 1) ^ (1 / γ)) ^ γ := by
          rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
        _ ≤ r ^ γ := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) (le_max_right _ _) hγ_pos.le
    linarith
  · intro hβ_lt
    refine ⟨-2 * β, by linarith, pos_ereal_liminf_div_rpow_iff.mpr ?_⟩
    refine ⟨(2 : ℝ) ^ (-β), Real.rpow_pos_of_pos zero_lt_two (-β), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    rw [csInfluence_def]
    calc
      (2 : ℝ) ^ (-β) * r ^ (-2 * β) = (2 : ℝ) ^ (-β) * (r ^ (2 : ℝ)) ^ (-β) := by
        rw [← Real.rpow_mul hr_pos.le]
        congr 2
        ring
      _ = (2 * r ^ 2) ^ (-β) := by
        rw [Real.rpow_two, ← Real.mul_rpow zero_le_two (sq_nonneg r)]
      _ ≤ (1 + r ^ 2) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)

/-- For `β ≥ 0`, the initial-diameter assumption `\eqref{ass:bb}` holds for all `dx0, dv0 ≥ 0` on
`csInfluence β` if and only if `β < 1 / 2`. -/
theorem csInfluence_forall_exists_eta_iff {β : ℝ} (hβ : 0 ≤ β) :
    (∀ dx0 ≥ (0 : ℝ), ∀ dv0 ≥ (0 : ℝ), ∃ η > (0 : ℝ), η < csInfluence β (dx0 + dv0 / η)) ↔
      β < 1 / 2 := by
  constructor
  · intro hall
    by_contra hnot
    have hβ_ge : 1 / 2 ≤ β := not_lt.mp hnot
    obtain ⟨η, hη_pos, hη_lt⟩ := hall 0 le_rfl 1 zero_le_one
    rw [zero_add] at hη_lt
    rcases le_or_gt 1 η with hη_ge | hη_lt_one
    · have hle1 : csInfluence β (1 / η) ≤ 1 :=
        (isInfluenceFn_csInfluence hβ).le_one (by positivity)
      linarith
    · have hup : csInfluence β (1 / η) ≤ η := by
        rw [csInfluence_def]
        calc
          (1 + (1 / η) ^ 2) ^ (-β) ≤ ((1 / η) ^ 2) ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
          _ = ((η ^ 2)⁻¹) ^ (-β) := by
            congr 1
            field_simp [hη_pos.ne']
          _ = (η ^ 2) ^ β := by
            rw [Real.inv_rpow (sq_nonneg η), ← Real.rpow_neg (sq_nonneg η), neg_neg]
          _ = η ^ (2 * β) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hη_pos.le]
          _ ≤ η ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hη_pos hη_lt_one.le (by linarith)
          _ = η := Real.rpow_one η
      linarith
  · intro hβ_lt dx0 hdx0 dv0 hdv0
    obtain ⟨α, hα, hlim⟩ := (csInfluence_liminf_pos_iff hβ).mpr hβ_lt
    exact exists_eta_of_liminf_pos (isInfluenceFn_csInfluence hβ) (antitoneOn_csInfluence hβ)
      hα hlim hdx0 hdv0

/-- Unconditional flocking above a critical propagation speed for the canonical Cucker–Smale
weight `csInfluence β` when `0 ≤ β < 1 / 2` and initial velocities are constant on `(-∞, 0]`. -/
theorem csInfluence_unconditional_flocking {N d : ℕ} {β s : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ0 : 0 ≤ β) (hβ : β < 1 / 2) (hs : 0 < s) (hic : IsCompatibleIC x₀ v₀)
    (hv₀_const : ∀ i : Fin N, ∀ t ≤ (0 : ℝ), v₀ i t = v₀ i 0)
    (hv₀_le : ∀ i : Fin N, ‖v₀ i 0‖ ≤ s) :
    ∃ c_star > s, ∀ c ≥ c_star,
      (∃! p : (Fin N → ℝ → EuclideanSpace ℝ (Fin d)) ×
          (Fin N → ℝ → EuclideanSpace ℝ (Fin d)),
        IsDiscreteGlobalSol (csInfluence β) c x₀ v₀ p.1 p.2) ∧
      ∀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
        IsDiscreteGlobalSol (csInfluence β) c x₀ v₀ x v → IsAsymptoticFlocking x v := by
  obtain ⟨η, hη_pos, h_ass⟩ := (csInfluence_forall_exists_eta_iff hβ0).mpr hβ
    (posDiam x₀ 0) (posDiam_nonneg x₀ 0) (velDiam v₀ 0) (velDiam_nonneg v₀ 0)
  exact existsUnique_globalSol_and_flocking (isInfluenceFn_csInfluence hβ0)
    (antitoneOn_csInfluence hβ0) hs hη_pos hic hv₀_const hv₀_le h_ass

end CanonicalCSWeight

end Papers.arxiv_2112_12806
