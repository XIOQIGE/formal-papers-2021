module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.Characteristics

import PaperLib.Analysis.ODE.Sturm

/-!
# Guaranteed Multi-Revolution Lifetime Bounds and Collision-Damping Monotonicity

This module formalizes the Sturm–Picone half-turn lifetime lower bound, monotonicity of the
damped half-turn lifetime and damping factor in the collision rate $\nu$, variational Chaplygin
quadrant-energy estimates across revolutions, and multi-revolution classical $C^2$ smoothness
theorems for Olga S. Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the
relativistic model of cold collisional plasma* (`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.dampedHalfTurnTime`,
  `Papers.arxiv_2103_11685.strictMonoOn_dampedHalfTurnTime`,
  `Papers.arxiv_2103_11685.strictAnti_exp_damping_of_pos`,
  `Papers.arxiv_2103_11685.dampedHalfTurnTime_le_sub_of_charPTilde_eq_zero`: damped half-turn
  lower bound $\pi / \sqrt{1 - \nu^2 / 4}$ and strict monotonicity in the collision rate $\nu$.
* `Papers.arxiv_2103_11685.charETilde_abs_le_div_sqrt_pow_of_charPTilde_eq_zero`,
  `Papers.arxiv_2103_11685.charETilde_lower_six_half_turn_zero_momentum`: multi-half-turn and
  six-half-turn variational Chaplygin bounds along characteristics.
* `Papers.arxiv_2103_11685.exists_classicalPlasmaSolution_of_multi_revolution`,
  `Papers.arxiv_2103_11685.exists_classicalPlasmaSolution_zero_momentum_multi_revolution`:
  guaranteed multi-revolution classical $C^2$ smoothness theorems for general $C^2$ initial data
  and for zero initial momentum $P_0 = 0$.

## Source correspondence

* Section 3.2 (guaranteed number of revolutions and $\nu$-monotonicity):
  - `Papers.arxiv_2103_11685.dampedHalfTurnTime`
  - `Papers.arxiv_2103_11685.strictMonoOn_dampedHalfTurnTime`
  - `Papers.arxiv_2103_11685.strictAnti_exp_damping_of_pos`
  - `Papers.arxiv_2103_11685.dampedHalfTurnTime_le_sub_of_charPTilde_eq_zero`
  - `Papers.arxiv_2103_11685.exists_classicalPlasmaSolution_of_multi_revolution`
  - `Papers.arxiv_2103_11685.exists_classicalPlasmaSolution_zero_momentum_multi_revolution`

## Formalization Notes

See `Papers.arxiv_2103_11685.PhaseLimiters` and `Papers.arxiv_2103_11685.GaussianBenchmark` for
the Section 3.2 subscript, collisionless curve, and $6\pi$ critical-zone errata.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_11685

/-! ### Damped half-turn lifetime, monotonicity in collision rate, and multi-revolution bounds -/

/-- Damped half-revolution time lower bound $\pi / \sqrt{1 - \nu^2 / 4}$ for $0 \le \nu < 2$. -/
def dampedHalfTurnTime (ν : ℝ) : ℝ := Real.pi / √(1 - ν ^ 2 / 4)

theorem dampedHalfTurnTime_def :
    dampedHalfTurnTime = fun ν ↦ Real.pi / √(1 - ν ^ 2 / 4) := by rfl

@[simp, grind =]
theorem dampedHalfTurnTime_apply (ν : ℝ) :
    dampedHalfTurnTime ν = Real.pi / √(1 - ν ^ 2 / 4) := by rfl

/-- At zero collision rate $\nu = 0$, the half-turn time equals $\pi$. -/
@[grind =]
theorem dampedHalfTurnTime_zero : dampedHalfTurnTime 0 = Real.pi := by
  simp

/-- For $0 \le \nu < 2$, the damped half-turn time satisfies
$\pi \le \pi / \sqrt{1 - \nu^2 / 4}$. -/
theorem pi_le_dampedHalfTurnTime {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2) :
    Real.pi ≤ dampedHalfTurnTime ν := by
  have h1 : 0 < 1 - ν ^ 2 / 4 := by nlinarith
  rw [dampedHalfTurnTime_apply, le_div_iff₀ (Real.sqrt_pos.2 h1)]
  exact mul_le_of_le_one_right Real.pi_pos.le (Real.sqrt_le_one.2 (by nlinarith))

/-- Strict positivity of the damped half-turn time for $0 \le \nu < 2$. -/
theorem dampedHalfTurnTime_pos {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2) : 0 < dampedHalfTurnTime ν :=
  Real.pi_pos.trans_le (pi_le_dampedHalfTurnTime hν0 hν2)

/-- Collision-damping period monotonicity: on $[0, 2)$, the damped half-revolution time
$\pi / \sqrt{1 - \nu^2 / 4}$ is strictly increasing in the collision rate $\nu$. -/
theorem strictMonoOn_dampedHalfTurnTime : StrictMonoOn dampedHalfTurnTime (Ico 0 2) :=
  fun _ h₁ _ h₂ h ↦
    div_lt_div_of_pos_left Real.pi_pos (Real.sqrt_pos.2 (by nlinarith [h₂.1, h₂.2]))
      (Real.sqrt_lt_sqrt (by nlinarith [h₂.1, h₂.2]) (by nlinarith [h₁.1, h]))

/-- Strict exponential damping decay: for every $\theta > 0$, $\nu \mapsto \exp(-\nu \theta / 2)$
is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_exp_damping_of_pos {θ : ℝ} (hθ : 0 < θ) :
    StrictAnti fun ν ↦ Real.exp (-ν * θ / 2) := fun _ _ hlt ↦ Real.exp_lt_exp.2 (by nlinarith)

private lemma isSturmLiouvilleSolOn_variational_scaled (ν : ℝ) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ : ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ (1 : ℝ))
      (fun θ ↦ relCurvature (charP ν P₀ E₀ ρ₀ θ) - ν ^ 2 / 4)
      (fun θ ↦ Real.exp (ν * θ / 2) * charPTilde ν P₀ E₀ ρ₀ θ)
      (fun θ ↦ -Real.exp (ν * θ / 2) *
        (charETilde ν P₀ E₀ ρ₀ θ + (ν / 2) * charPTilde ν P₀ E₀ ρ₀ θ)) univ := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro θ _
  obtain ⟨hPt, hEt⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ θ
  have hexp : HasDerivAt (fun t ↦ Real.exp (ν * t / 2)) ((ν / 2) * Real.exp (ν * θ / 2)) θ := by
    have hlin : HasDerivAt (fun t ↦ ν * t / 2) (ν / 2) θ := by
      refine (((hasDerivAt_id θ).const_mul (ν / 2)).congr_of_eventuallyEq
        (.of_forall fun t ↦ by dsimp [id]; ring)).congr_deriv (by simp)
    convert hlin.exp using 1; ring
  refine ⟨zero_lt_one, by rw [div_one]; exact (hexp.mul hPt).hasDerivWithinAt.congr_deriv (by ring),
    ?_⟩
  have hsum : HasDerivAt (fun t ↦ charETilde ν P₀ E₀ ρ₀ t + (ν / 2) * charPTilde ν P₀ E₀ ρ₀ t)
      (relCurvature (charP ν P₀ E₀ ρ₀ θ) * charPTilde ν P₀ E₀ ρ₀ θ +
        (ν / 2) * (-charETilde ν P₀ E₀ ρ₀ θ - ν * charPTilde ν P₀ E₀ ρ₀ θ)) θ :=
    hEt.add (hPt.const_mul (ν / 2))
  have hneg : HasDerivAt (fun t ↦ -Real.exp (ν * t / 2))
      (-((ν / 2) * Real.exp (ν * θ / 2))) θ := hexp.neg
  exact (hneg.mul hsum).hasDerivWithinAt.congr_deriv (by ring)

/-- Sturm–Picone half-turn time lower bound: for $0 \le \nu < 2$ and $P_0, E_0 \in C^2(\mathbb{R})$,
if $\widetilde{P}(\rho_0, a) = 0$ and $\widetilde{P}(\rho_0, b) = 0$ with $a < b$ and
$\widetilde{P}(\rho_0, \theta)$ not identically zero on $[a, b]$, then
$b - a \ge \pi / \sqrt{1 - \nu^2 / 4} \ge \pi$. -/
theorem dampedHalfTurnTime_le_sub_of_charPTilde_eq_zero {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ a b : ℝ}
    (hab : a < b) (ha : charPTilde ν P₀ E₀ ρ₀ a = 0) (hb : charPTilde ν P₀ E₀ ρ₀ b = 0)
    (hne : ∃ θ ∈ Icc a b, charPTilde ν P₀ E₀ ρ₀ θ ≠ 0) :
    dampedHalfTurnTime ν ≤ b - a := by
  by_contra hlt
  have hlt' : b - a < dampedHalfTurnTime ν := lt_of_not_ge hlt
  let omega0 : ℝ := Real.sqrt (1 - ν ^ 2 / 4)
  have hω_pos : 0 < omega0 := Real.sqrt_pos.2 (by nlinarith)
  have hω_sq : omega0 ^ 2 = 1 - ν ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hba_lt : omega0 * (b - a) < Real.pi := by
    rw [dampedHalfTurnTime_apply] at hlt'; exact (lt_div_iff₀' hω_pos).1 hlt'
  let y₁ : ℝ → ℝ := fun t ↦ Real.exp (ν * t / 2) * charPTilde ν P₀ E₀ ρ₀ t
  let y₂ : ℝ → ℝ := fun t ↦
    -Real.exp (ν * t / 2) * (charETilde ν P₀ E₀ ρ₀ t + (ν / 2) * charPTilde ν P₀ E₀ ρ₀ t)
  let q₁ : ℝ → ℝ := fun t ↦ relCurvature (charP ν P₀ E₀ ρ₀ t) - ν ^ 2 / 4
  have hy_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) q₁ y₁ y₂ (Icc a b) :=
    (isSturmLiouvilleSolOn_variational_scaled ν hP₀ hE₀ ρ₀).mono (subset_univ _)
  let v : ℝ → ℝ := fun t ↦ Real.sin (omega0 * (t - a))
  let v₁ : ℝ → ℝ := fun t ↦ omega0 * Real.cos (omega0 * (t - a))
  have hv_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ omega0 ^ 2) v v₁ (Icc a b) := by
    rw [ODE.isSturmLiouvilleSolOn_iff]; intro t _
    have hlin : HasDerivAt (fun s ↦ omega0 * (s - a)) omega0 t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul omega0
    refine ⟨zero_lt_one, ?_, ?_⟩
    · rw [div_one]
      have h1 := ((Real.hasDerivAt_sin (omega0 * (t - a))).comp t hlin).hasDerivWithinAt
        (s := Icc a b)
      exact h1.congr_deriv (by dsimp [v₁]; ring)
    · have h1 := (((Real.hasDerivAt_cos (omega0 * (t - a))).comp t hlin).const_mul
        omega0).hasDerivWithinAt (s := Icc a b)
      refine h1.congr_deriv ?_
      change omega0 * (-Real.sin (omega0 * (t - a)) * omega0) =
        -(omega0 ^ 2 * Real.sin (omega0 * (t - a))); ring
  have hq₁_cont : ContinuousOn q₁ (Icc a b) :=
    ((contDiff_relCurvature.continuous.comp ((contDiff_charP (n := (2 : ℕ∞)) one_le_two ν
      hP₀ hE₀).continuous.comp (continuous_const.prodMk continuous_id))).sub
      continuous_const).continuousOn
  obtain ⟨t₀, ht₀, hne0⟩ := hne
  obtain ⟨t, ht, hvt⟩ := ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint hab continuousOn_const
    hq₁_cont continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl)
    (fun s _ ↦ by dsimp [q₁]; linarith [relCurvature_char_le_one ν P₀ E₀ ρ₀ s, hω_sq])
    hy_sl hv_sl (by simp [y₁, ha]) (by simp [y₁, hb])
    ⟨t₀, ht₀, mul_ne_zero (Real.exp_pos _).ne' hne0⟩
    (Or.inr (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω_pos (sub_pos.2 hab)) hba_lt).ne')
  exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω_pos (sub_pos.2 ht.1))
    ((mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 a) hω_pos).trans hba_lt)).ne' hvt

private lemma quadrant_energy_step {ν Km : ℝ} (hν : 0 ≤ ν) (hKm_pos : 0 < Km)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ a b : ℝ}
    (hab : a ≤ b) (hKm_le : ∀ θ ∈ Icc a b, Km ≤ relCurvature (charP ν P₀ E₀ ρ₀ θ)) :
    ((∀ θ ∈ Icc a b, charPTilde ν P₀ E₀ ρ₀ θ * charETilde ν P₀ E₀ ρ₀ θ ≤ 0) →
      Km * charPTilde ν P₀ E₀ ρ₀ b ^ 2 + charETilde ν P₀ E₀ ρ₀ b ^ 2 ≤
        Km * charPTilde ν P₀ E₀ ρ₀ a ^ 2 + charETilde ν P₀ E₀ ρ₀ a ^ 2) ∧
    ((∀ θ ∈ Icc a b, 0 ≤ charPTilde ν P₀ E₀ ρ₀ θ * charETilde ν P₀ E₀ ρ₀ θ) →
      charPTilde ν P₀ E₀ ρ₀ b ^ 2 + charETilde ν P₀ E₀ ρ₀ b ^ 2 ≤
        charPTilde ν P₀ E₀ ρ₀ a ^ 2 + charETilde ν P₀ E₀ ρ₀ a ^ 2) := by
  have hd_odd (t : ℝ) : HasDerivAt
      (fun s ↦ Km * charPTilde ν P₀ E₀ ρ₀ s ^ 2 + charETilde ν P₀ E₀ ρ₀ s ^ 2)
      (-2 * ν * Km * charPTilde ν P₀ E₀ ρ₀ t ^ 2 +
        2 * (relCurvature (charP ν P₀ E₀ ρ₀ t) - Km) *
          (charPTilde ν P₀ E₀ ρ₀ t * charETilde ν P₀ E₀ ρ₀ t)) t := by
    obtain ⟨hPt, hEt⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t
    exact (((hPt.pow 2).const_mul Km).add (hEt.pow 2)).congr_deriv (by ring)
  have hd_even (t : ℝ) : HasDerivAt
      (fun s ↦ charPTilde ν P₀ E₀ ρ₀ s ^ 2 + charETilde ν P₀ E₀ ρ₀ s ^ 2)
      (-2 * ν * charPTilde ν P₀ E₀ ρ₀ t ^ 2 -
        2 * (1 - relCurvature (charP ν P₀ E₀ ρ₀ t)) *
          (charPTilde ν P₀ E₀ ρ₀ t * charETilde ν P₀ E₀ ρ₀ t)) t := by
    obtain ⟨hPt, hEt⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t
    exact ((hPt.pow 2).add (hEt.pow 2)).congr_deriv (by ring)
  constructor
  · intro hsign
    refine (antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t _ ↦ (hd_odd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd_odd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_)
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    rw [interior_Icc] at ht; rw [(hd_odd t).deriv]
    have h1 := mul_nonneg (mul_nonneg hν hKm_pos.le) (sq_nonneg (charPTilde ν P₀ E₀ ρ₀ t))
    have h2 := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.2 (hKm_le t (Ioo_subset_Icc_self ht))) (hsign t (Ioo_subset_Icc_self ht))
    linarith
  · intro hsign
    refine (antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t _ ↦ (hd_even t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd_even t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_)
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    rw [interior_Icc] at ht; rw [(hd_even t).deriv]
    have h1 := mul_nonneg hν (sq_nonneg (charPTilde ν P₀ E₀ ρ₀ t))
    have h2 := mul_nonneg (sub_relCurvature_nonneg (charP ν P₀ E₀ ρ₀ t))
      (hsign t (Ioo_subset_Icc_self ht))
    linarith

private lemma charPTilde_charETilde_zero_of_both_zero {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ a b : ℝ}
    (haP : charPTilde ν P₀ E₀ ρ₀ a = 0) (haE : charETilde ν P₀ E₀ ρ₀ a = 0) (hab : a ≤ b) :
    ∀ t ∈ Icc a b, charPTilde ν P₀ E₀ ρ₀ t = 0 ∧ charETilde ν P₀ E₀ ρ₀ t = 0 := by
  have hsl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ (1 : ℝ))
      (fun θ ↦ relCurvature (charP ν P₀ E₀ ρ₀ θ) - ν ^ 2 / 4)
      (fun θ ↦ Real.exp (ν * θ / 2) * charPTilde ν P₀ E₀ ρ₀ θ)
      (fun θ ↦ -Real.exp (ν * θ / 2) *
        (charETilde ν P₀ E₀ ρ₀ θ + (ν / 2) * charPTilde ν P₀ E₀ ρ₀ θ)) (Icc a b) :=
    (isSturmLiouvilleSolOn_variational_scaled ν hP₀ hE₀ ρ₀).mono (subset_univ _)
  have hq_cont : ContinuousOn (fun θ ↦ relCurvature (charP ν P₀ E₀ ρ₀ θ) - ν ^ 2 / 4) (Icc a b) :=
    ((contDiff_relCurvature.continuous.comp ((contDiff_charP (n := (2 : ℕ∞)) one_le_two ν
      hP₀ hE₀).continuous.comp (continuous_const.prodMk continuous_id))).sub
      continuous_const).continuousOn
  have huniq := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const hq_cont hsl
    (left_mem_Icc.2 hab) (by simp [haP]) (by simp [haP, haE])
  intro t ht; obtain ⟨h1, h2⟩ := huniq t ht
  have hexp : Real.exp (ν * t / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hP : charPTilde ν P₀ E₀ ρ₀ t = 0 := (mul_eq_zero.1 h1).resolve_left hexp
  have hE : charETilde ν P₀ E₀ ρ₀ t = 0 := by
    have h2' := (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 hexp); rw [hP] at h2'; linarith
  exact ⟨hP, hE⟩

private lemma tendsto_slope_charPTilde_zero {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ a : ℝ}
    (haP : charPTilde ν P₀ E₀ ρ₀ a = 0) :
    Tendsto (fun t ↦ (t - a)⁻¹ * charPTilde ν P₀ E₀ ρ₀ t)
      (𝓝[≠] a) (𝓝 (-charETilde ν P₀ E₀ ρ₀ a)) := by
  have hf_da : HasDerivAt (charPTilde ν P₀ E₀ ρ₀) (-charETilde ν P₀ E₀ ρ₀ a) a := by
    simpa [haP] using (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ a).1
  exact (hasDerivAt_iff_tendsto_slope.1 hf_da).congr fun t ↦ by
    rw [slope_def_field, haP, sub_zero]; ring

private lemma exists_first_zero_charPTilde_after {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ a b : ℝ}
    (hab : a < b) (haP : charPTilde ν P₀ E₀ ρ₀ a = 0) (haE : charETilde ν P₀ E₀ ρ₀ a ≠ 0) :
    (∀ t ∈ Ioo a b, charPTilde ν P₀ E₀ ρ₀ t ≠ 0) ∨
      ∃ c ∈ Ioo a b, charPTilde ν P₀ E₀ ρ₀ c = 0 ∧
        (∀ t ∈ Ioo a c, charPTilde ν P₀ E₀ ρ₀ t ≠ 0) ∧ dampedHalfTurnTime ν ≤ c - a := by
  classical
  let f := charPTilde ν P₀ E₀ ρ₀
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).1.continuousAt
  have hne_nhds : ∃ δ > 0, ∀ t ∈ Ioo a (a + δ), f t ≠ 0 := by
    have hsub : Ioi a ⊆ {a}ᶜ := fun _ (ht : a < _) ↦ ne_of_gt ht
    have hlim := (tendsto_slope_charPTilde_zero hP₀ hE₀ haP).mono_left (nhdsWithin_mono a hsub)
    have hopen := hlim.eventually_ne (neg_ne_zero.2 haE)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
    obtain ⟨δ, hδ, hδ_prop⟩ := hopen
    refine ⟨δ, hδ, fun t ht hft ↦ hδ_prop (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]; linarith [ht.2]) ht.1 ?_⟩
    simp [f, hft]
  by_cases hnone : ∀ t ∈ Ioo a b, f t ≠ 0
  · exact Or.inl hnone
  · push Not at hnone
    let S : Set ℝ := {t ∈ Ioo a b | f t = 0}; let c := sInf S
    have hS_bdd : BddBelow S := ⟨a, fun _ (ht : _ ∈ S) ↦ ht.1.1.le⟩
    obtain ⟨δ, hδ_pos, hδ_ne⟩ := hne_nhds
    have hc_ge : min b (a + δ) ≤ c := le_csInf hnone fun t (ht : t ∈ Ioo a b ∧ f t = 0) ↦ by
      by_contra hlt
      exact hδ_ne t ⟨ht.1.1, lt_of_lt_of_le (not_le.1 hlt) (min_le_right _ _)⟩ ht.2
    have hc_gt : a < c := lt_of_lt_of_le (lt_min hab (by linarith)) hc_ge
    have hc_le : c ≤ b := by
      obtain ⟨t, ht, hft⟩ := hnone; exact (csInf_le hS_bdd ⟨ht, hft⟩).trans ht.2.le
    have hfc : f c = 0 := (isClosed_singleton.preimage hf_cont).closure_subset
      (closure_mono (fun _ (ht : _ ∈ S) ↦ ht.2) (csInf_mem_closure hnone hS_bdd))
    have hno : ∀ t ∈ Ioo a c, f t ≠ 0 := fun t ht hft ↦
      absurd (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans_le hc_le⟩, hft⟩) (not_le.2 ht.2)
    have hhalf : dampedHalfTurnTime ν ≤ c - a := by
      have hc2 : (a + c) / 2 ∈ Ioo a c := ⟨by linarith, by linarith⟩
      exact dampedHalfTurnTime_le_sub_of_charPTilde_eq_zero hν0 hν2 hP₀ hE₀ hc_gt haP hfc
        ⟨(a + c) / 2, Ioo_subset_Icc_self hc2, hno _ hc2⟩
    rcases eq_or_lt_of_le hc_le with hceq | hcb
    · exact Or.inl (fun t ht ↦ hno t ⟨ht.1, ht.2.trans_eq hceq.symm⟩)
    · exact Or.inr ⟨c, ⟨hc_gt, hcb⟩, hfc, hno, hhalf⟩

private lemma sign_const_of_ne_zero_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hno : ∀ t ∈ Ioo a b, f t ≠ 0) :
    (∀ t ∈ Icc a b, 0 ≤ f t) ∨ (∀ t ∈ Icc a b, f t ≤ 0) := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h_ioo : (∀ t ∈ Ioo a b, 0 ≤ f t) ∨ (∀ t ∈ Ioo a b, f t ≤ 0) := by
    rcases lt_or_gt_of_ne (hno _ hmid) with hneg | hpos
    · right; intro t ht; by_contra hgt; push Not at hgt
      rcases lt_trichotomy t ((a + b) / 2) with h1 | rfl | h2
      · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' h1.le hf.continuousOn ⟨hneg.le, hgt.le⟩
        exact hno z ⟨ht.1.trans_le hz.1, hz.2.trans_lt hmid.2⟩ hfz
      · linarith
      · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc h2.le hf.continuousOn ⟨hneg.le, hgt.le⟩
        exact hno z ⟨hmid.1.trans_le hz.1, hz.2.trans_lt ht.2⟩ hfz
    · left; intro t ht; by_contra hlt; push Not at hlt
      rcases lt_trichotomy t ((a + b) / 2) with h1 | rfl | h2
      · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc h1.le hf.continuousOn ⟨hlt.le, hpos.le⟩
        exact hno z ⟨ht.1.trans_le hz.1, hz.2.trans_lt hmid.2⟩ hfz
      · linarith
      · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' h2.le hf.continuousOn ⟨hlt.le, hpos.le⟩
        exact hno z ⟨hmid.1.trans_le hz.1, hz.2.trans_lt ht.2⟩ hfz
  have hcl : Icc a b ⊆ closure (Ioo a b) := (closure_Ioo hab.ne).ge
  rcases h_ioo with hpos | hneg
  · exact Or.inl fun t ht ↦ (isClosed_Ici.preimage hf).closure_subset
      (closure_mono (fun x hx ↦ hpos x hx) (hcl ht))
  · exact Or.inr fun t ht ↦ (isClosed_Iic.preimage hf).closure_subset
      (closure_mono (fun x hx ↦ hneg x hx) (hcl ht))

private lemma charPTilde_endpoint_signs {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ a b : ℝ} (hlt : a < b)
    (hno : ∀ t ∈ Ioo a b, charPTilde ν P₀ E₀ ρ₀ t ≠ 0) :
    (charPTilde ν P₀ E₀ ρ₀ a = 0 →
      (0 < charETilde ν P₀ E₀ ρ₀ a → ∀ t ∈ Icc a b, charPTilde ν P₀ E₀ ρ₀ t ≤ 0) ∧
      (charETilde ν P₀ E₀ ρ₀ a < 0 → ∀ t ∈ Icc a b, 0 ≤ charPTilde ν P₀ E₀ ρ₀ t)) ∧
    (charPTilde ν P₀ E₀ ρ₀ b = 0 →
      ((∀ t ∈ Icc a b, charPTilde ν P₀ E₀ ρ₀ t ≤ 0) → charETilde ν P₀ E₀ ρ₀ b ≤ 0) ∧
      ((∀ t ∈ Icc a b, 0 ≤ charPTilde ν P₀ E₀ ρ₀ t) → 0 ≤ charETilde ν P₀ E₀ ρ₀ b)) := by
  have hPt_cont : Continuous (charPTilde ν P₀ E₀ ρ₀) := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).1.continuousAt
  have hsign := sign_const_of_ne_zero_Ioo hPt_cont hlt hno
  refine ⟨fun haP ↦ ?_, fun hbP ↦ ?_⟩
  · have hsub : Ioi a ⊆ {a}ᶜ := fun _ (ht : a < _) ↦ ne_of_gt ht
    have hlim := (tendsto_slope_charPTilde_zero hP₀ hE₀ haP).mono_left (nhdsWithin_mono a hsub)
    refine ⟨fun ha_pos ↦ hsign.elim (fun hpos ↦ False.elim ?_) id,
      fun ha_neg ↦ hsign.elim id (fun hneg ↦ False.elim ?_)⟩
    · obtain ⟨t, ht1, ht2⟩ :=
        ((hlim.eventually (Iio_mem_nhds (neg_neg_of_pos ha_pos))).and (Ioo_mem_nhdsGT hlt)).exists
      have := mul_nonneg (inv_pos.2 (sub_pos.2 ht2.1)).le (hpos t (Ioo_subset_Icc_self ht2))
      linarith
    · obtain ⟨t, ht1, ht2⟩ :=
        ((hlim.eventually (Ioi_mem_nhds (neg_pos_of_neg ha_neg))).and (Ioo_mem_nhdsGT hlt)).exists
      have := mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 (sub_pos.2 ht2.1)).le
        (hneg t (Ioo_subset_Icc_self ht2))
      linarith
  · have hsub : Iio b ⊆ {b}ᶜ := fun _ (ht : _ < b) ↦ ne_of_lt ht
    have hlim := (tendsto_slope_charPTilde_zero hP₀ hE₀ hbP).mono_left (nhdsWithin_mono b hsub)
    refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
    · by_contra hgt; push Not at hgt
      obtain ⟨t, ht1, ht2⟩ :=
        ((hlim.eventually (Iio_mem_nhds (neg_neg_of_pos hgt))).and (Ioo_mem_nhdsLT hlt)).exists
      have := mul_nonneg_of_nonpos_of_nonpos (inv_neg''.2 (sub_neg.2 ht2.2)).le
        (hneg t (Ioo_subset_Icc_self ht2))
      linarith
    · by_contra hltE; push Not at hltE
      obtain ⟨t, ht1, ht2⟩ :=
        ((hlim.eventually (Ioi_mem_nhds (neg_pos_of_neg hltE))).and (Ioo_mem_nhdsLT hlt)).exists
      have := mul_nonpos_of_nonpos_of_nonneg (inv_neg''.2 (sub_neg.2 ht2.2)).le
        (hpos t (Ioo_subset_Icc_self ht2))
      linarith

private lemma interval_energy_bound_of_no_zero {ν Km : ℝ} (hν0 : 0 ≤ ν)
    (hKm_pos : 0 < Km) (hKm_le1 : Km ≤ 1)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    {ρ₀ a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (hKm_curv : ∀ θ ∈ Icc a b, Km ≤ relCurvature (charP ν P₀ E₀ ρ₀ θ))
    (ha_odd : Km * charPTilde ν P₀ E₀ ρ₀ a ^ 2 + charETilde ν P₀ E₀ ρ₀ a ^ 2 ≤ Km * R ^ 2)
    (ha_even : charPTilde ν P₀ E₀ ρ₀ a ^ 2 + charETilde ν P₀ E₀ ρ₀ a ^ 2 ≤ R ^ 2)
    (hno : ∀ θ ∈ Ioo a b, charPTilde ν P₀ E₀ ρ₀ θ ≠ 0) :
    (∀ θ ∈ Icc a b, |charETilde ν P₀ E₀ ρ₀ θ| ≤ R) ∧
    (charPTilde ν P₀ E₀ ρ₀ a = 0 → charETilde ν P₀ E₀ ρ₀ a ≤ 0 →
      ∀ θ ∈ Icc a b, -(√Km * R) ≤ charETilde ν P₀ E₀ ρ₀ θ) := by
  let Pt := charPTilde ν P₀ E₀ ρ₀; let Et := charETilde ν P₀ E₀ ρ₀
  have hPt_cont : Continuous Pt := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).1.continuousAt
  have hEt_cont : Continuous Et := continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).2.continuousAt
  have hsqrt_pos : 0 < √Km := Real.sqrt_pos.2 hKm_pos
  have habs_sq : ∀ {t B : ℝ}, 0 ≤ B → Et t ^ 2 ≤ B ^ 2 → |Et t| ≤ B := fun hB hsq ↦ by
    rw [← sq_abs (Et _)] at hsq; exact le_of_sq_le_sq hsq hB
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨fun θ hθ ↦ ?_, fun _ _ θ hθ ↦ ?_⟩
    · have hθa : θ = a := le_antisymm hθ.2 hθ.1
      rw [hθa]; exact habs_sq hR (by nlinarith [sq_nonneg (Pt a)])
    · have hθa : θ = a := le_antisymm hθ.2 hθ.1
      rw [hθa]
      have hsq : Et a ^ 2 ≤ (√Km * R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hKm_pos.le]; nlinarith [sq_nonneg (Pt a)]
      exact (abs_le.1 (habs_sq (mul_nonneg hsqrt_pos.le hR) hsq)).1
  · have hPt_sign := sign_const_of_ne_zero_Ioo hPt_cont hlt hno
    have hodd_step : ∀ {c : ℝ}, a ≤ c → c ≤ b → (∀ t ∈ Icc a c, Pt t * Et t ≤ 0) →
        ∀ t ∈ Icc a c, Km * Pt t ^ 2 + Et t ^ 2 ≤ Km * R ^ 2 := fun _ hcb hsign t ht ↦
      ((quadrant_energy_step hν0 hKm_pos hP₀ hE₀ ht.1
        (fun s hs ↦ hKm_curv s ⟨hs.1, hs.2.trans (ht.2.trans hcb)⟩)).1
        (fun s hs ↦ hsign s ⟨hs.1, hs.2.trans ht.2⟩)).trans ha_odd
    have hlow_of_odd : ∀ {t : ℝ}, Km * Pt t ^ 2 + Et t ^ 2 ≤ Km * R ^ 2 →
        |Et t| ≤ √Km * R ∧ |Et t| ≤ R := by
      intro t h
      have hsq1 : Et t ^ 2 ≤ (√Km * R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hKm_pos.le]; nlinarith [sq_nonneg (Pt t)]
      have h1 := habs_sq (mul_nonneg hsqrt_pos.le hR) hsq1
      exact ⟨h1, h1.trans (mul_le_of_le_one_left hR (Real.sqrt_le_one.2 hKm_le1))⟩
    by_cases hEt_same : (∀ t ∈ Icc a b, 0 ≤ Et t) ∨ (∀ t ∈ Icc a b, Et t ≤ 0)
    · have hprod_sign : (∀ t ∈ Icc a b, Pt t * Et t ≤ 0) ∨ (∀ t ∈ Icc a b, 0 ≤ Pt t * Et t) := by
        rcases hPt_sign with hPp | hPn <;> rcases hEt_same with hEp | hEn
        · exact Or.inr fun t ht ↦ mul_nonneg (hPp t ht) (hEp t ht)
        · exact Or.inl fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (hPp t ht) (hEn t ht)
        · exact Or.inl fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg (hPn t ht) (hEp t ht)
        · exact Or.inr fun t ht ↦ mul_nonneg_of_nonpos_of_nonpos (hPn t ht) (hEn t ht)
      refine ⟨fun θ hθ ↦ ?_, fun haP haE θ hθ ↦ ?_⟩
      · rcases hprod_sign with hodd | heven
        · exact (hlow_of_odd (hodd_step hab le_rfl hodd θ hθ)).2
        · have hstep := ((quadrant_energy_step hν0 hKm_pos hP₀ hE₀ hθ.1
            (fun s hs ↦ hKm_curv s ⟨hs.1, hs.2.trans hθ.2⟩)).2
            (fun s hs ↦ heven s ⟨hs.1, hs.2.trans hθ.2⟩)).trans ha_even
          exact habs_sq hR (by nlinarith [sq_nonneg (Pt θ)])
      · by_cases haE0 : Et a = 0
        · rw [(charPTilde_charETilde_zero_of_both_zero hP₀ hE₀ haP haE0 hab θ hθ).2]
          exact neg_nonpos.2 (mul_nonneg hsqrt_pos.le hR)
        · have haE_lt : Et a < 0 := lt_of_le_of_ne haE haE0
          have hP_pos := ((charPTilde_endpoint_signs hP₀ hE₀ hlt hno).1 haP).2 haE_lt
          have hE_neg : ∀ t ∈ Icc a b, Et t ≤ 0 := hEt_same.elim
            (fun hEp ↦ False.elim (by linarith [hEp a (left_mem_Icc.2 hab)])) id
          exact (abs_le.1 (hlow_of_odd (hodd_step hab le_rfl
            (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (hP_pos t ht) (hE_neg t ht)) θ hθ)).1).1
    · push Not at hEt_same; obtain ⟨⟨θ₁, hθ₁, hE₁⟩, ⟨θ₂, hθ₂, hE₂⟩⟩ := hEt_same
      have hzero_c : ∃ c ∈ Icc a b, Et c = 0 := by
        rcases le_total θ₁ θ₂ with h12 | h21
        · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc h12 hEt_cont.continuousOn ⟨hE₁.le, hE₂.le⟩
          exact ⟨c, ⟨hθ₁.1.trans hc.1, hc.2.trans hθ₂.2⟩, hfc⟩
        · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' h21 hEt_cont.continuousOn ⟨hE₁.le, hE₂.le⟩
          exact ⟨c, ⟨hθ₂.1.trans hc.1, hc.2.trans hθ₁.2⟩, hfc⟩
      obtain ⟨c, hc, hEc⟩ := hzero_c
      have hsplit : (∀ t ∈ Icc a c, Pt t * Et t ≤ 0) ∧ (∀ t ∈ Icc c b, 0 ≤ Pt t * Et t) ∧
          ((∀ t ∈ Icc a b, 0 ≤ Pt t) → ∀ t ∈ Icc c b, 0 ≤ Et t) := by
        have hEt_d : DifferentiableOn ℝ Et (interior (Icc a b)) := fun t _ ↦
          (hasDerivAt_charPTilde_charETilde
            (ν := ν) hP₀ hE₀ ρ₀ t).2.differentiableAt.differentiableWithinAt
        rcases hPt_sign with hPp | hPn
        · have hEm : MonotoneOn Et (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
            hEt_cont.continuousOn hEt_d fun t ht ↦ by
              rw [interior_Icc] at ht
              rw [(hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).2.deriv]
              exact mul_nonneg (relCurvature_pos _).le (hPp t (Ioo_subset_Icc_self ht))
          exact ⟨fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (hPp t ⟨ht.1, ht.2.trans hc.2⟩)
              ((hEm ⟨ht.1, ht.2.trans hc.2⟩ hc ht.2).trans hEc.le),
            fun t ht ↦ mul_nonneg (hPp t ⟨hc.1.trans ht.1, ht.2⟩)
              (hEc.symm.le.trans (hEm hc ⟨hc.1.trans ht.1, ht.2⟩ ht.1)),
            fun _ t ht ↦ hEc.symm.le.trans (hEm hc ⟨hc.1.trans ht.1, ht.2⟩ ht.1)⟩
        · have hEa : AntitoneOn Et (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
            hEt_cont.continuousOn hEt_d fun t ht ↦ by
              rw [interior_Icc] at ht
              rw [(hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).2.deriv]
              exact mul_nonpos_of_nonneg_of_nonpos (relCurvature_pos _).le
                (hPn t (Ioo_subset_Icc_self ht))
          have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
          exact ⟨fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg (hPn t ⟨ht.1, ht.2.trans hc.2⟩)
              (hEc.symm.le.trans (hEa ⟨ht.1, ht.2.trans hc.2⟩ hc ht.2)),
            fun t ht ↦ mul_nonneg_of_nonpos_of_nonpos (hPn t ⟨hc.1.trans ht.1, ht.2⟩)
              ((hEa hc ⟨hc.1.trans ht.1, ht.2⟩ ht.1).trans hEc.le),
            fun hPp ↦ False.elim (hno _ hmid (le_antisymm (hPn _ (Ioo_subset_Icc_self hmid))
              (hPp _ (Ioo_subset_Icc_self hmid))))⟩
      have hc_odd := hodd_step hc.1 hc.2 hsplit.1 c (right_mem_Icc.2 hc.1)
      have hc_even : Pt c ^ 2 + Et c ^ 2 ≤ R ^ 2 := by
        have hEc0 : Et c ^ 2 = 0 := by rw [hEc]; norm_num
        have hPc : Pt c ^ 2 ≤ R ^ 2 := le_of_mul_le_mul_left (by linarith) hKm_pos; linarith
      refine ⟨fun θ hθ ↦ ?_, fun haP haE θ hθ ↦ ?_⟩
      · rcases le_total θ c with hθc | hcθ
        · exact (hlow_of_odd (hodd_step hc.1 hc.2 hsplit.1 θ ⟨hθ.1, hθc⟩)).2
        · have hstep := ((quadrant_energy_step hν0 hKm_pos hP₀ hE₀ hcθ
            (fun s hs ↦ hKm_curv s ⟨hc.1.trans hs.1, hs.2.trans hθ.2⟩)).2
            (fun s hs ↦ hsplit.2.1 s ⟨hs.1, hs.2.trans hθ.2⟩)).trans hc_even
          exact habs_sq hR (by nlinarith [sq_nonneg (Pt θ)])
      · rcases le_total θ c with hθc | hcθ
        · exact (abs_le.1 (hlow_of_odd (hodd_step hc.1 hc.2 hsplit.1 θ ⟨hθ.1, hθc⟩)).1).1
        · by_cases haE0 : Et a = 0
          · rw [(charPTilde_charETilde_zero_of_both_zero hP₀ hE₀ haP haE0 hab θ hθ).2]
            exact neg_nonpos.2 (mul_nonneg hsqrt_pos.le hR)
          · exact (neg_nonpos.2 (mul_nonneg hsqrt_pos.le hR)).trans (hsplit.2.2
              (((charPTilde_endpoint_signs hP₀ hE₀ hlt hno).1 haP).2 (lt_of_le_of_ne haE haE0))
              θ ⟨hcθ, hθ.2⟩)

private lemma energy_at_zero_charPTilde {Km P E R : ℝ} (hKm_pos : 0 < Km) (hKm_le1 : Km ≤ 1)
    (hR : 0 ≤ R) (hP : P = 0) (hE : |E| ≤ R) :
    Km * P ^ 2 + E ^ 2 ≤ Km * (R / √Km) ^ 2 ∧ P ^ 2 + E ^ 2 ≤ (R / √Km) ^ 2 := by
  have hsqrt_pos : 0 < √Km := Real.sqrt_pos.2 hKm_pos
  have hR_le : R ≤ R / √Km := by
    rw [le_div_iff₀ hsqrt_pos]; exact mul_le_of_le_one_right hR (Real.sqrt_le_one.2 hKm_le1)
  refine ⟨?_, ?_⟩
  · rw [hP, div_pow, Real.sq_sqrt hKm_pos.le, mul_div_cancel₀ _ hKm_pos.ne']
    nlinarith [sq_abs E, abs_le.1 hE]
  · rw [hP]; nlinarith [sq_abs E, abs_le.1 hE]

/-- Multi-half-turn Chaplygin variational energy bound: starting from a zero
$\widetilde{P}(\rho_0, a) = 0$ with $|\widetilde{E}(\rho_0, a)| \le R$, if
$K(P_c) \ge K_- \in (0, 1]$ globally on $[0, \infty)$, then
$|\widetilde{E}(\rho_0, \theta)| \le R / (\sqrt{K_-})^k$ for all $\theta \in [a, T]$ with
$\theta - a < k \, \pi / \sqrt{1 - \nu^2 / 4}$. -/
theorem charETilde_abs_le_div_sqrt_pow_of_charPTilde_eq_zero {ν Km : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2)
    (hKm_pos : 0 < Km) (hKm_le1 : Km ≤ 1)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ : ℝ}
    (hKm_curv : ∀ t, 0 ≤ t → Km ≤ relCurvature (charP ν P₀ E₀ ρ₀ t))
    (k : ℕ) {a T R : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T) (hR : 0 ≤ R)
    (haP : charPTilde ν P₀ E₀ ρ₀ a = 0) (haE : |charETilde ν P₀ E₀ ρ₀ a| ≤ R)
    (θ : ℝ) (hθ : θ ∈ Icc a T) (hlt : θ - a < k * dampedHalfTurnTime ν) :
    |charETilde ν P₀ E₀ ρ₀ θ| ≤ R / (√Km) ^ k := by
  have hsqrt_pos : 0 < √Km := Real.sqrt_pos.2 hKm_pos
  have hsqrt_le1 : √Km ≤ 1 := Real.sqrt_le_one.2 hKm_le1
  revert a T R θ
  induction k with
  | zero =>
    intro a T R _ _ _ _ _ θ hθ hlt
    simp only [Nat.cast_zero, zero_mul] at hlt; linarith [hθ.1]
  | succ k ih =>
    intro a T R ha0 haT hR haP haE θ hθ hlt
    have hmono_div : R / √Km ≤ R / (√Km) ^ (k + 1) := by
      rw [div_le_div_iff₀ hsqrt_pos (pow_pos hsqrt_pos _), pow_succ']
      have := pow_le_one₀ hsqrt_pos.le hsqrt_le1 (n := k)
      nlinarith [mul_nonneg hR hsqrt_pos.le]
    obtain ⟨ha_odd, ha_even⟩ := energy_at_zero_charPTilde hKm_pos hKm_le1 hR haP haE
    by_cases haE0 : charETilde ν P₀ E₀ ρ₀ a = 0
    · rw [(charPTilde_charETilde_zero_of_both_zero hP₀ hE₀ haP haE0 haT θ hθ).2, abs_zero]
      exact div_nonneg hR (pow_nonneg hsqrt_pos.le _)
    · rcases eq_or_lt_of_le haT with rfl | haT_lt
      · have hθa : θ = a := le_antisymm hθ.2 hθ.1; subst hθa
        exact haE.trans ((by rw [le_div_iff₀ hsqrt_pos]; exact mul_le_of_le_one_right hR hsqrt_le1 :
          R ≤ R / √Km).trans hmono_div)
      · rcases exists_first_zero_charPTilde_after hν0 hν2 hP₀ hE₀ haT_lt haP haE0 with
          hno | ⟨c, hc, hcP, hno, hhalf⟩
        · exact ((interval_energy_bound_of_no_zero hν0 hKm_pos hKm_le1 hP₀ hE₀ haT
            (div_nonneg hR hsqrt_pos.le) (fun t ht ↦ hKm_curv t (ha0.trans ht.1))
            ha_odd ha_even hno).1 θ hθ).trans hmono_div
        · have hbc := interval_energy_bound_of_no_zero hν0 hKm_pos hKm_le1 hP₀ hE₀ hc.1.le
            (div_nonneg hR hsqrt_pos.le) (fun t ht ↦ hKm_curv t (ha0.trans ht.1)) ha_odd ha_even hno
          rcases le_total θ c with hθc | hcθ
          · exact (hbc.1 θ ⟨hθ.1, hθc⟩).trans hmono_div
          · have hlt' : θ - c < k * dampedHalfTurnTime ν := by
              have hk : ((k + 1 : ℕ) : ℝ) * dampedHalfTurnTime ν =
                  k * dampedHalfTurnTime ν + dampedHalfTurnTime ν := by push_cast; ring
              linarith
            exact (ih (ha0.trans hc.1.le) hc.2.le (div_nonneg hR hsqrt_pos.le) hcP
              (hbc.1 c (right_mem_Icc.2 hc.1.le)) θ ⟨hcθ, hθ.2⟩ hlt').trans_eq
              (by rw [div_div, pow_succ'])

/-- Six-half-turn ($6\pi / \sqrt{1 - \nu^2 / 4}$) lower bound on $\widetilde{E}(\rho_0, \theta)$
for zero initial momentum $P_0 = 0$ when $E_0'(\rho_0) \ge 0$:
$\widetilde{E}(\rho_0, \theta) \ge -E_0'(\rho_0) / K_-(0, E_0(\rho_0))^{5/2}$. -/
theorem charETilde_lower_six_half_turn_zero_momentum {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2)
    {E₀ : ℝ → ℝ} (hE₀ : ContDiff ℝ 2 E₀) {ρ₀ : ℝ} (hD0 : 0 ≤ deriv E₀ ρ₀)
    (θ : ℝ) (hθ : θ ∈ Ico 0 (6 * dampedHalfTurnTime ν)) :
    -(deriv E₀ ρ₀ / curvatureLower 0 (E₀ ρ₀) ^ (5 / 2 : ℝ)) ≤ charETilde ν 0 E₀ ρ₀ θ := by
  let Km := curvatureLower 0 (E₀ ρ₀)
  have hKm_pos : 0 < Km := curvatureLower_pos 0 (E₀ ρ₀)
  have hKm_le1 : Km ≤ 1 := curvatureLower_le_one 0 (E₀ ρ₀)
  have hsqrt_pos : 0 < √Km := Real.sqrt_pos.2 hKm_pos
  have hsqrt_le1 : √Km ≤ 1 := Real.sqrt_le_one.2 hKm_le1
  have hP₀ : ContDiff ℝ 2 (0 : ℝ → ℝ) := contDiff_const (c := (0 : ℝ))
  have hKm_curv : ∀ t, 0 ≤ t → Km ≤ relCurvature (charP ν 0 E₀ ρ₀ t) := fun t ht ↦
    curvatureLower_le_relCurvature_char hν0 0 E₀ ρ₀ ht
  rw [show Km ^ (5 / 2 : ℝ) = (√Km) ^ 5 by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hKm_pos.le]; norm_num]
  have hrec : ∀ (d : ℕ) {a R : ℝ}, 0 ≤ a → a ≤ θ → 0 ≤ R → charPTilde ν 0 E₀ ρ₀ a = 0 →
      (d % 2 = 1 → 0 ≤ charETilde ν 0 E₀ ρ₀ a) → (d % 2 = 0 → charETilde ν 0 E₀ ρ₀ a ≤ 0) →
      |charETilde ν 0 E₀ ρ₀ a| ≤ R → θ - a < (d + 1 : ℕ) * dampedHalfTurnTime ν →
      -(R / (√Km) ^ d) ≤ charETilde ν 0 E₀ ρ₀ θ := by
    intro d; induction d with
    | zero =>
      intro a R ha0 haθ hR haP _ hneg haE hlt
      obtain ⟨ha_odd, ha_even⟩ := energy_at_zero_charPTilde hKm_pos hKm_le1 hR haP haE
      by_cases haE0 : charETilde ν 0 E₀ ρ₀ a = 0
      · rw [(charPTilde_charETilde_zero_of_both_zero hP₀ hE₀ haP haE0 haθ θ ⟨haθ, le_rfl⟩).2]
        simp [hR]
      rcases eq_or_lt_of_le haθ with rfl | haθ_lt
      · simp only [pow_zero, div_one]; exact (abs_le.1 haE).1
      rcases exists_first_zero_charPTilde_after hν0 hν2 hP₀ hE₀ haθ_lt haP haE0 with
        hno | ⟨c, hc, _, _, hhalf⟩
      · have h2 := (interval_energy_bound_of_no_zero hν0 hKm_pos hKm_le1 hP₀ hE₀ haθ
          (div_nonneg hR hsqrt_pos.le) (fun t ht ↦ hKm_curv t (ha0.trans ht.1))
          ha_odd ha_even hno).2 haP (hneg rfl) θ ⟨haθ, le_rfl⟩
        simpa [mul_div_cancel₀ R hsqrt_pos.ne'] using h2
      · exfalso
        have hlt1 : θ - a < dampedHalfTurnTime ν := by simpa using hlt
        linarith [hc.2]
    | succ d ih =>
      intro a R ha0 haθ hR haP hpos hneg haE hlt
      have hle_pow : R / √Km ≤ R / (√Km) ^ (d + 1) := by
        rw [div_le_div_iff₀ hsqrt_pos (pow_pos hsqrt_pos _), pow_succ']
        have := pow_le_one₀ hsqrt_pos.le hsqrt_le1 (n := d); nlinarith [mul_nonneg hR hsqrt_pos.le]
      obtain ⟨ha_odd, ha_even⟩ := energy_at_zero_charPTilde hKm_pos hKm_le1 hR haP haE
      by_cases haE0 : charETilde ν 0 E₀ ρ₀ a = 0
      · rw [(charPTilde_charETilde_zero_of_both_zero hP₀ hE₀ haP haE0 haθ θ ⟨haθ, le_rfl⟩).2]
        exact neg_nonpos.2 (div_nonneg hR (pow_nonneg hsqrt_pos.le _))
      rcases eq_or_lt_of_le haθ with rfl | haθ_lt
      · have h1 : R ≤ R / (√Km) ^ (d + 1) := by
          rw [le_div_iff₀ (pow_pos hsqrt_pos _)]
          exact mul_le_of_le_one_right hR (pow_le_one₀ hsqrt_pos.le hsqrt_le1)
        linarith [(abs_le.1 haE).1]
      rcases exists_first_zero_charPTilde_after hν0 hν2 hP₀ hE₀ haθ_lt haP haE0 with
        hno | ⟨c, hc, hcP, hno, hhalf⟩
      · have h1 := (interval_energy_bound_of_no_zero hν0 hKm_pos hKm_le1 hP₀ hE₀ haθ
          (div_nonneg hR hsqrt_pos.le) (fun t ht ↦ hKm_curv t (ha0.trans ht.1))
          ha_odd ha_even hno).1 θ ⟨haθ, le_rfl⟩
        linarith [(abs_le.1 h1).1]
      · have hbc := interval_energy_bound_of_no_zero hν0 hKm_pos hKm_le1 hP₀ hE₀ hc.1.le
          (div_nonneg hR hsqrt_pos.le) (fun t ht ↦ hKm_curv t (ha0.trans ht.1)) ha_odd ha_even hno
        have hEnd := charPTilde_endpoint_signs hP₀ hE₀ hc.1 hno
        have hlt' : θ - c < (d + 1 : ℕ) * dampedHalfTurnTime ν := by
          have hk : ((d + 1 + 1 : ℕ) : ℝ) * dampedHalfTurnTime ν =
              ((d + 1 : ℕ) : ℝ) * dampedHalfTurnTime ν + dampedHalfTurnTime ν := by
            push_cast; ring
          linarith
        have hih := ih (ha0.trans hc.1.le) hc.2.le (div_nonneg hR hsqrt_pos.le) hcP
          (fun h ↦ (hEnd.2 hcP).2 ((hEnd.1 haP).2 (lt_of_le_of_ne (hneg (by omega)) haE0)))
          (fun h ↦ (hEnd.2 hcP).1
            ((hEnd.1 haP).1 (lt_of_le_of_ne (hpos (by omega)) (Ne.symm haE0))))
          (hbc.1 c (right_mem_Icc.2 hc.1.le)) hlt'
        have hrew : R / √Km / (√Km) ^ d = R / (√Km) ^ (d + 1) := by rw [div_div, ← pow_succ']
        linarith
  exact hrec 5 le_rfl hθ.1 hD0 (by simp [charPTilde_zero])
    (fun _ ↦ by rw [charETilde_zero]; exact hD0) (fun h ↦ by omega)
    (by rw [charETilde_zero, abs_of_nonneg hD0]) (by simpa using hθ.2)

private lemma exists_classicalPlasmaSolution_of_damped_pos {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (n : ℕ) (hn : 1 ≤ n)
    (hJ : ∀ ρ₀, ∀ θ ∈ Ico 0 (2 * Real.pi * n / √(1 - ν ^ 2 / 4)),
      0 < charJacobian ν P₀ E₀ ρ₀ θ) :
    (∀ ρ₀, ∀ θ ∈ Ico 0 (2 * Real.pi * n / √(1 - ν ^ 2 / 4)),
      0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν P₀ E₀ (Ico 0 (2 * Real.pi * n / √(1 - ν ^ 2 / 4))) P E) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν P₀ E₀ (Ico 0 (2 * Real.pi * n)) P E) := by
  have hT_pos : 0 < 2 * Real.pi * n / √(1 - ν ^ 2 / 4) := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have : 0 < √(1 - ν ^ 2 / 4) := Real.sqrt_pos.2 (by nlinarith); positivity
  have h2pi_le : 2 * Real.pi * n ≤ 2 * Real.pi * n / √(1 - ν ^ 2 / 4) := by
    have hhalf := pi_le_dampedHalfTurnTime hν0 hν2; rw [dampedHalfTurnTime_apply] at hhalf
    have hmul := mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 * n by positivity)
    linarith [show 2 * (n : ℝ) * (Real.pi / √(1 - ν ^ 2 / 4)) =
        2 * Real.pi * n / √(1 - ν ^ 2 / 4) by ring,
      show 2 * (n : ℝ) * Real.pi = 2 * Real.pi * n by ring]
  obtain ⟨P, E, hsol, -⟩ :=
    exists_classicalPlasmaSolution_Ico_of_charJacobian_pos hP₀ hE₀ hT_pos hJ
  exact ⟨hJ, ⟨P, E, hsol⟩, P, E, hsol.mono (left_mem_Ico.2 (by positivity))
    (Ico_subset_Ico_right h2pi_le)⟩

/-- Guaranteed multi-revolution classical $C^2$ smoothness theorem for general initial data
$P_0, E_0 \in C^2(\mathbb{R})$: for $0 \le \nu < 2$ and $n \ge 1$, if $1 - E_0'(\rho_0) > 0$ and
$\sqrt{P_0'(\rho_0)^2 + E_0'(\rho_0)^2 / K_-(P_0(\rho_0), E_0(\rho_0))} /
K_-(P_0(\rho_0), E_0(\rho_0))^n < 1 - E_0'(\rho_0)$ for all $\rho_0 \in \mathbb{R}$, then
`charJacobian > 0` holds on $\mathbb{R} \times [0, 2\pi n / \sqrt{1 - \nu^2 / 4})$, and a
classical $C^2$ solution exists on both $\mathbb{R} \times [0, 2\pi n / \sqrt{1 - \nu^2 / 4})$ and
$\mathbb{R} \times [0, 2\pi n)$. -/
theorem exists_classicalPlasmaSolution_of_multi_revolution {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2)
    {P₀ E₀ : ℝ → ℝ} (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (n : ℕ) (hn : 1 ≤ n)
    (h1D : ∀ ρ₀, 0 < 1 - deriv E₀ ρ₀)
    (hbnd : ∀ ρ₀, √(deriv P₀ ρ₀ ^ 2 + deriv E₀ ρ₀ ^ 2 / curvatureLower (P₀ ρ₀) (E₀ ρ₀)) /
        curvatureLower (P₀ ρ₀) (E₀ ρ₀) ^ n < 1 - deriv E₀ ρ₀) :
    (∀ ρ₀, ∀ θ ∈ Ico 0 (2 * Real.pi * n / √(1 - ν ^ 2 / 4)),
      0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν P₀ E₀ (Ico 0 (2 * Real.pi * n / √(1 - ν ^ 2 / 4))) P E) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν P₀ E₀ (Ico 0 (2 * Real.pi * n)) P E) := by
  refine exists_classicalPlasmaSolution_of_damped_pos hν0 hν2 hP₀ hE₀ n hn fun ρ₀ θ hθ ↦ ?_
  let Km := curvatureLower (P₀ ρ₀) (E₀ ρ₀)
  have hKm_pos : 0 < Km := curvatureLower_pos (P₀ ρ₀) (E₀ ρ₀)
  have hKm_le1 : Km ≤ 1 := curvatureLower_le_one (P₀ ρ₀) (E₀ ρ₀)
  have hsqrt_pos : 0 < √Km := Real.sqrt_pos.2 hKm_pos
  have hsqrt_le1 : √Km ≤ 1 := Real.sqrt_le_one.2 hKm_le1
  let R₀ := √(deriv P₀ ρ₀ ^ 2 + deriv E₀ ρ₀ ^ 2 / Km)
  have hR₀ : 0 ≤ R₀ := Real.sqrt_nonneg _
  have hR₀_sq : R₀ ^ 2 = deriv P₀ ρ₀ ^ 2 + deriv E₀ ρ₀ ^ 2 / Km :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hKm_pos.le))
  have hKm_curv : ∀ t, 0 ≤ t → Km ≤ relCurvature (charP ν P₀ E₀ ρ₀ t) := fun t ht ↦
    curvatureLower_le_relCurvature_char hν0 P₀ E₀ ρ₀ ht
  have h0_odd : Km * charPTilde ν P₀ E₀ ρ₀ 0 ^ 2 + charETilde ν P₀ E₀ ρ₀ 0 ^ 2 ≤ Km * R₀ ^ 2 := by
    rw [charPTilde_zero, charETilde_zero, hR₀_sq]; field_simp [hKm_pos.ne']; linarith
  have h0_even : charPTilde ν P₀ E₀ ρ₀ 0 ^ 2 + charETilde ν P₀ E₀ ρ₀ 0 ^ 2 ≤ R₀ ^ 2 := by
    rw [charPTilde_zero, charETilde_zero, hR₀_sq]
    have h1 : deriv E₀ ρ₀ ^ 2 ≤ deriv E₀ ρ₀ ^ 2 / Km := by
      rw [le_div_iff₀ hKm_pos]; exact mul_le_of_le_one_right (sq_nonneg _) hKm_le1
    linarith
  have hθ_lt : θ < (2 * n : ℕ) * dampedHalfTurnTime ν := by
    have heq : ((2 * n : ℕ) : ℝ) * dampedHalfTurnTime ν = 2 * Real.pi * n / √(1 - ν ^ 2 / 4) := by
      rw [dampedHalfTurnTime_apply]; push_cast; ring
    linarith [hθ.2]
  have hEt_abs : |charETilde ν P₀ E₀ ρ₀ θ| ≤ R₀ / Km ^ n := by
    rw [← show (√Km) ^ (2 * n) = Km ^ n by rw [pow_mul, Real.sq_sqrt hKm_pos.le]]
    by_cases hnone : ∀ s ∈ Icc 0 θ, charPTilde ν P₀ E₀ ρ₀ s ≠ 0
    · exact ((interval_energy_bound_of_no_zero hν0 hKm_pos hKm_le1 hP₀ hE₀ hθ.1 hR₀
        (fun s hs ↦ hKm_curv s hs.1) h0_odd h0_even
        (fun s hs ↦ hnone s (Ioo_subset_Icc_self hs))).1 θ ⟨hθ.1, le_rfl⟩).trans (by
        rw [le_div_iff₀ (pow_pos hsqrt_pos _)]
        exact mul_le_of_le_one_right hR₀ (pow_le_one₀ hsqrt_pos.le hsqrt_le1))
    · push Not at hnone
      let S : Set ℝ := {s ∈ Icc 0 θ | charPTilde ν P₀ E₀ ρ₀ s = 0}; let c₀ := sInf S
      have hS_bdd : BddBelow S := ⟨0, fun _ (hs : _ ∈ S) ↦ hs.1.1⟩
      have hc₀_ge : 0 ≤ c₀ := le_csInf hnone fun _ (hs : _ ∈ S) ↦ hs.1.1
      have hc₀_le : c₀ ≤ θ := by
        obtain ⟨s, hs, hfs⟩ := hnone; exact (csInf_le hS_bdd ⟨hs, hfs⟩).trans hs.2
      have hfc₀ : charPTilde ν P₀ E₀ ρ₀ c₀ = 0 :=
        (isClosed_singleton.preimage (continuous_iff_continuousAt.2 fun t ↦
          (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t).1.continuousAt)).closure_subset
          (closure_mono (fun _ (hs : _ ∈ S) ↦ hs.2) (csInf_mem_closure hnone hS_bdd))
      have hno : ∀ s ∈ Ioo 0 c₀, charPTilde ν P₀ E₀ ρ₀ s ≠ 0 := fun s hs hfs ↦
        absurd (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans hc₀_le⟩, hfs⟩) (not_le.2 hs.2)
      have hc₀_E := (interval_energy_bound_of_no_zero hν0 hKm_pos hKm_le1 hP₀ hE₀ hc₀_ge hR₀
        (fun s hs ↦ hKm_curv s hs.1) h0_odd h0_even hno).1 c₀ (right_mem_Icc.2 hc₀_ge)
      exact charETilde_abs_le_div_sqrt_pow_of_charPTilde_eq_zero hν0 hν2 hKm_pos hKm_le1 hP₀ hE₀
        hKm_curv (2 * n) hc₀_ge hc₀_le hR₀ hfc₀ hc₀_E θ ⟨hc₀_le, le_rfl⟩ (by linarith)
  have hJ_eq := charJacobian_eq_one_sub_deriv_add_charETilde (ν := ν)
    (hP₀.of_le one_le_two) (hE₀.of_le one_le_two) ρ₀ θ
  have h1 := hbnd ρ₀; have h2 := h1D ρ₀; linarith [(abs_le.1 hEt_abs).1]

/-- Guaranteed multi-revolution classical $C^2$ smoothness theorem for zero initial momentum
$P_0 = 0$: for $0 \le \nu < 2$, $E_0 \in C^2(\mathbb{R})$, and $n \ge 1$, if
$1 - E_0'(\rho_0) > 0$ and $|E_0'(\rho_0)| / K_-(0, E_0(\rho_0))^n < 1 - E_0'(\rho_0)$ for all
$\rho_0 \in \mathbb{R}$, then `charJacobian > 0` holds on
$\mathbb{R} \times [0, 2\pi n / \sqrt{1 - \nu^2 / 4})$, and a classical $C^2$ solution exists on
both $\mathbb{R} \times [0, 2\pi n / \sqrt{1 - \nu^2 / 4})$ and $\mathbb{R} \times [0, 2\pi n)$. -/
theorem exists_classicalPlasmaSolution_zero_momentum_multi_revolution {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν2 : ν < 2) {E₀ : ℝ → ℝ} (hE₀ : ContDiff ℝ 2 E₀) (n : ℕ) (hn : 1 ≤ n)
    (h1D : ∀ ρ₀, 0 < 1 - deriv E₀ ρ₀)
    (hbnd : ∀ ρ₀, |deriv E₀ ρ₀| / curvatureLower 0 (E₀ ρ₀) ^ n < 1 - deriv E₀ ρ₀) :
    (∀ ρ₀, ∀ θ ∈ Ico 0 (2 * Real.pi * n / √(1 - ν ^ 2 / 4)),
      0 < charJacobian ν 0 E₀ ρ₀ θ) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν 0 E₀ (Ico 0 (2 * Real.pi * n / √(1 - ν ^ 2 / 4))) P E) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν 0 E₀ (Ico 0 (2 * Real.pi * n)) P E) := by
  have hP₀ : ContDiff ℝ 2 (0 : ℝ → ℝ) := contDiff_const (c := (0 : ℝ))
  refine exists_classicalPlasmaSolution_of_damped_pos hν0 hν2 hP₀ hE₀ n hn fun ρ₀ θ hθ ↦ ?_
  have hKm_pos := curvatureLower_pos 0 (E₀ ρ₀); have hKm_le1 := curvatureLower_le_one 0 (E₀ ρ₀)
  have hθ_lt : θ < (2 * n : ℕ) * dampedHalfTurnTime ν := by
    have heq : ((2 * n : ℕ) : ℝ) * dampedHalfTurnTime ν = 2 * Real.pi * n / √(1 - ν ^ 2 / 4) := by
      rw [dampedHalfTurnTime_apply]; push_cast; ring
    linarith [hθ.2]
  have hEt := charETilde_abs_le_div_sqrt_pow_of_charPTilde_eq_zero hν0 hν2 hKm_pos hKm_le1 hP₀ hE₀
    (fun t ht ↦ curvatureLower_le_relCurvature_char hν0 0 E₀ ρ₀ ht)
    (2 * n) le_rfl hθ.1 (abs_nonneg (deriv E₀ ρ₀))
    (by simp [charPTilde_zero]) (by simp [charETilde_zero]) θ ⟨hθ.1, le_rfl⟩ (by simpa using hθ_lt)
  rw [pow_mul, Real.sq_sqrt hKm_pos.le] at hEt
  have hJ_eq := charJacobian_eq_one_sub_deriv_add_charETilde (ν := ν)
    (hP₀.of_le one_le_two) (hE₀.of_le one_le_two) ρ₀ θ
  have h1 := hbnd ρ₀; have h2 := h1D ρ₀; linarith [(abs_le.1 hEt).1]

end Papers.arxiv_2103_11685

end

end
