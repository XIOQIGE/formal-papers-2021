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

public import Papers.arxiv_2107_12056.SupersonicAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Improved Density Bounds, Supersonic No-Blowup, and Far-Field Asymptotics

Refined supersonic density-derivative bounds across $\gamma \in (1, \frac{4}{3})$, scaled
supersonic-gap evolution and positive lower bounds preventing finite-time sonic degeneration, and
$y \to \infty$ power-law asymptotics for Larson-Penston-Hunter trajectories to the right of
$y_* \in (y_f(\gamma), y_F(\gamma)]$ in `arXiv:2107.12056v1` (Section 3, lines 1580–1715).

## Main declarations

- `exists_rho_deriv_improved_Ioo`, `rho_deriv_improved_of_lt_Ioo`, `rho_deriv_le_lphR1_of_ge_Ioo`,
  `exists_rho_deriv_strict_decay_Ioo`, `deriv_farFieldRho_ratio_eq` (`\label{lemma:rho'improved}`).
- `scaledSupersonicS`, `supersonicAuxF`, `scaledSupersonicS_eq_neg_rpow_mul_epG`,
  `hasDerivAt_scaledSupersonicS`, `supersonicAuxF_sonic_pos`, `scaledSupersonicS_lower_bound_on_Ioo`
  (`\label{lemma:supersonic}`).
- `supersonic_asymptotics_atTop`, `tendsto_farFieldRho_scaled_atTop` (`\label{lemma:asymptotics}`).
- `witness_supersonicBlowup_and_asymptotics`: non-vacuity witness.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology

namespace Papers.arxiv_2107_12056

/-! ### 1. Improved $\rho'$ Upper Bounds Across $\gamma \in (1, \frac{4}{3})$ -/

private lemma exists_qpm_neg_threshold {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ∃ δ > 0, ∀ m : ℝ, 1 < m →
      max (lphR1 γ y_star) (-2 * γ / ((2 - γ) * (γ + 1)) - δ) < -m / (2 - γ) →
      lphR1 γ y_star < -m / (2 - γ) ∧ ∀ ω ∈ Set.Ioc (sonicOmega0 γ y_star) (2 - γ),
        rightAuxQPlus γ m ω < 0 ∧ rightAuxQMinus γ m ω < 0 := by
  have ⟨h2g, hgp1⟩ : 0 < 2 - γ ∧ 0 < γ + 1 := ⟨by linarith, by linarith⟩
  set ω₀ := sonicOmega0 γ y_star; set R₁ := lphR1 γ y_star; set m₀ := 2 * γ / (γ + 1)
  have ⟨hm₀_gt1, hm₀_le2⟩ : 1 < m₀ ∧ m₀ ≤ 2 :=
    ⟨(one_lt_div hgp1).mpr (by linarith), (div_le_iff₀ hgp1).mpr (by linarith)⟩
  have hm₀_div : -m₀ / (2 - γ) = -2 * γ / ((2 - γ) * (γ + 1)) := by
    dsimp [m₀]; field_simp [h2g.ne', hgp1.ne']
  have hω₀_mem : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ) := by
    have hm := sonicOmega0_mem_Icc hγ1 hγ2 hy; rwa [friedmanOmega_def, farFieldOmega_def] at hm
  obtain ⟨δ₀, hδ₀, hQp_all⟩ := rightAuxQPlus_neg hγ1 hγ2
  by_cases hcase : -2 * γ / ((2 - γ) * (γ + 1)) ≤ R₁
  · refine ⟨1, zero_lt_one, fun m hm1 hmax ↦ ?_⟩
    have hR1_lt : R₁ < -m / (2 - γ) := lt_of_le_of_lt (le_max_left _ _) hmax
    have hm_le : m ≤ m₀ := by
      have : -m₀ / (2 - γ) < -m / (2 - γ) := by rw [hm₀_div]; linarith
      rw [div_lt_div_iff_of_pos_right h2g] at this; linarith
    exact ⟨hR1_lt, fun ω hω ↦ ⟨hQp_all ω ⟨hω₀_mem.1.trans hω.1.le, hω.2⟩ m ⟨hm1.le, by linarith⟩,
      rightAuxQMinus_neg_of_le_at_left hγ1 hγ2 hm1.le hm_le hω₀_mem.1
        (rightAuxQMinus_sonicOmega0_neg hγ1 hγ2 hy hR1_lt hm1).le hω.1 hω.2⟩⟩
  · push Not at hcase
    have hQm0_ω0 : rightAuxQMinus γ m₀ ω₀ < 0 :=
      rightAuxQMinus_sonicOmega0_neg hγ1 hγ2 hy (hm₀_div ▸ hcase) hm₀_gt1
    set δ₁ := min (min 1 δ₀) (-rightAuxQMinus γ m₀ ω₀ / 24)
    have hδ₁_pos : 0 < δ₁ := lt_min (lt_min zero_lt_one hδ₀) (by linarith)
    refine ⟨δ₁ / (2 - γ), div_pos hδ₁_pos h2g, fun m hm1 hmax ↦ ?_⟩
    have hR1_lt : R₁ < -m / (2 - γ) := lt_of_le_of_lt (le_max_left _ _) hmax
    have hthr_lt : -(m₀ + δ₁) / (2 - γ) < -m / (2 - γ) :=
      (show -2 * γ / ((2 - γ) * (γ + 1)) - δ₁ / (2 - γ) = -(m₀ + δ₁) / (2 - γ) by
        rw [← hm₀_div]; ring) ▸ lt_of_le_of_lt (le_max_right _ _) hmax
    have hm_lt_top : m < m₀ + δ₁ := by rw [div_lt_div_iff_of_pos_right h2g] at hthr_lt; linarith
    have hδ₁_le0 : δ₁ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨hR1_lt, fun ω hω ↦ ⟨hQp_all ω ⟨hω₀_mem.1.trans hω.1.le, hω.2⟩ m ⟨hm1.le, by linarith⟩,
      ?_⟩⟩
    by_cases hm_le : m ≤ m₀
    · exact rightAuxQMinus_neg_of_le_at_left hγ1 hγ2 hm1.le hm_le hω₀_mem.1
        (rightAuxQMinus_sonicOmega0_neg hγ1 hγ2 hy hR1_lt hm1).le hω.1 hω.2
    · push Not at hm_le
      have hω_Icc : ω ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ) := ⟨hω₀_mem.1.trans hω.1.le, hω.2⟩
      have hδ₁_le1 : δ₁ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      linarith [min_le_right (min 1 δ₀) (-rightAuxQMinus γ m₀ ω₀ / 24),
        rightAuxQMinus_strictAntiOn hγ1 hγ2 hm₀_gt1.le le_rfl hω₀_mem hω_Icc hω.1,
        rightAuxQMinus_sub_le_twelve hγ1 hγ2 hm₀_le2 hω_Icc hm_le.le (by linarith)]

/-- Improved supersonic $\rho'$ upper bound (`\label{lemma:rho'improved}`). -/
theorem exists_rho_deriv_improved_Ioo {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ∃ δ > 0, ∀ {b : ℝ} {ρ ω : ℝ → ℝ}, y_star < b →
      IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω → IsSupersonicOn γ (Set.Ioo y_star b) ρ ω →
      ContDiffOn ℝ 1 ρ (Set.Ico y_star b) → ContDiffOn ℝ 1 ω (Set.Ico y_star b) →
      ρ y_star = sonicRho0 γ y_star → ω y_star = sonicOmega0 γ y_star →
      HasDerivWithinAt ρ (lphRho1 γ y_star) (Set.Ici y_star) y_star →
      HasDerivWithinAt ω (lphOmega1 γ y_star) (Set.Ici y_star) y_star →
      ∀ {R : ℝ}, max (lphR1 γ y_star) (-2 * γ / ((2 - γ) * (γ + 1)) - δ) < R →
      ∀ y ∈ Set.Ioo y_star b, deriv ρ y * y / ρ y < R := by
  have ⟨hy_pos, h2g⟩ : 0 < y_star ∧ 0 < 2 - γ :=
    ⟨lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hy.1, by linarith⟩
  obtain ⟨δ, hδ, hthresh⟩ := exists_qpm_neg_threshold hγ1 hγ2 ⟨hy.1.le, hy.2⟩
  refine ⟨δ, hδ, fun {b ρ ω} hb hsol hsup hCρ hCω hρ0 hω0 hdρ0 hdω0 {R} hR y hyU ↦ ?_⟩
  have htraj := trajectory_invariants_and_omega_gt hγ1 hγ2 hy hb
    hsol hsup hCρ hCω hρ0 hω0 hdρ0 hdω0
  by_cases hR_one : -1 / (2 - γ) ≤ R
  · exact ((deriv_ratio_bounds_iff (lt_trans hy_pos hyU.1)
      ((isEulerPoissonSolOn_def.mp hsol).2.2 y hyU).2.1).mp (htraj y hyU).1.2.2).2.trans_le hR_one
  · push Not at hR_one
    set M_thr := max (lphR1 γ y_star) (-2 * γ / ((2 - γ) * (γ + 1)) - δ)
    set R_mid := (M_thr + R) / 2; set m := -(2 - γ) * R_mid
    have ⟨hmid_lo, hmid_hi⟩ : M_thr < R_mid ∧ R_mid < R :=
      ⟨by dsimp [R_mid]; linarith, by dsimp [R_mid]; linarith⟩
    have hm_div : -m / (2 - γ) = R_mid := by dsimp [m]; field_simp [h2g.ne']
    have hm_gt1 : 1 < m := by
      have : -m / (2 - γ) < -1 / (2 - γ) := hm_div ▸ hmid_hi.trans hR_one
      rw [div_lt_div_iff_of_pos_right h2g] at this; linarith
    obtain ⟨hR1_lt, hqpm⟩ := hthresh m hm_gt1 (hm_div ▸ hmid_lo)
    exact (rho_ratio_lt_of_qpm_neg_on_Ioo (m := m) hγ1 hγ2 hy hb hsol hsup hCρ hρ0 hdρ0 hR1_lt
      (fun z hzU ↦ (hqpm (ω z) ⟨(htraj z hzU).2.2, (htraj z hzU).1.1.2.le⟩).1)
      (fun z hzU ↦ (hqpm (ω z) ⟨(htraj z hzU).2.2, (htraj z hzU).1.1.2.le⟩).2)
      (fun z hzU ↦ lt_trans (by linarith) (htraj z hzU).1.1.1) y hyU).trans (hm_div ▸ hmid_hi)

/-- Strict gap below $-\frac{2\gamma}{(2 - \gamma)(\gamma + 1)}$ below threshold. -/
theorem rho_deriv_improved_of_lt_Ioo {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hR1 : lphR1 γ y_star < -2 * γ / ((2 - γ) * (γ + 1))) :
    ∃ δ' > 0, ∀ {b : ℝ} {ρ ω : ℝ → ℝ}, y_star < b →
      IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω → IsSupersonicOn γ (Set.Ioo y_star b) ρ ω →
      ContDiffOn ℝ 1 ρ (Set.Ico y_star b) → ContDiffOn ℝ 1 ω (Set.Ico y_star b) →
      ρ y_star = sonicRho0 γ y_star → ω y_star = sonicOmega0 γ y_star →
      HasDerivWithinAt ρ (lphRho1 γ y_star) (Set.Ici y_star) y_star →
      HasDerivWithinAt ω (lphOmega1 γ y_star) (Set.Ici y_star) y_star →
      ∀ y ∈ Set.Ioo y_star b, deriv ρ y * y / ρ y ≤ -2 * γ / ((2 - γ) * (γ + 1)) - δ' := by
  obtain ⟨δ, hδ, himp⟩ := exists_rho_deriv_improved_Ioo hγ1 hγ2 hy
  set δ' := min (δ / 2) ((-2 * γ / ((2 - γ) * (γ + 1)) - lphR1 γ y_star) / 2)
  exact ⟨δ', lt_min (half_pos hδ) (by linarith), fun hb hsol hsup hCρ hCω hρ0 hω0 hdρ0 hdω0 y hyU ↦
    (himp hb hsol hsup hCρ hCω hρ0 hω0 hdρ0 hdω0 (max_lt
      (by linarith [min_le_right (δ / 2) ((-2 * γ / ((2 - γ) * (γ + 1)) - lphR1 γ y_star) / 2)])
      (by linarith [min_le_left (δ / 2) ((-2 * γ / ((2 - γ) * (γ + 1)) - lphR1 γ y_star) / 2)]))
      y hyU).le⟩

/-- Closed bound $\frac{\rho'(y) y}{\rho(y)} \le \mathrm{lphR1}(\gamma, y_*)$ above threshold. -/
theorem rho_deriv_le_lphR1_of_ge_Ioo {γ y_star b : ℝ} {ρ ω : ℝ → ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hR1 : -2 * γ / ((2 - γ) * (γ + 1)) ≤ lphR1 γ y_star) (hb : y_star < b)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω)
    (hsup : IsSupersonicOn γ (Set.Ioo y_star b) ρ ω)
    (hCρ : ContDiffOn ℝ 1 ρ (Set.Ico y_star b)) (hCω : ContDiffOn ℝ 1 ω (Set.Ico y_star b))
    (hρ0 : ρ y_star = sonicRho0 γ y_star) (hω0 : ω y_star = sonicOmega0 γ y_star)
    (hdρ0 : HasDerivWithinAt ρ (lphRho1 γ y_star) (Set.Ici y_star) y_star)
    (hdω0 : HasDerivWithinAt ω (lphOmega1 γ y_star) (Set.Ici y_star) y_star) :
    ∀ y ∈ Set.Ioo y_star b, deriv ρ y * y / ρ y ≤ lphR1 γ y_star := by
  obtain ⟨δ, hδ, himp⟩ := exists_rho_deriv_improved_Ioo hγ1 hγ2 hy
  exact fun y hyU ↦ le_of_forall_pos_lt_add fun ε hε ↦
    himp hb hsol hsup hCρ hCω hρ0 hω0 hdρ0 hdω0 (max_lt (by linarith) (by linarith)) y hyU

/-- Uniform strict gap below $-\frac{1}{2 - \gamma}$ for $y_* \in (y_f(\gamma), y_F(\gamma)]$. -/
theorem exists_rho_deriv_strict_decay_Ioo {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ∃ ε > 0, ∀ {b : ℝ} {ρ ω : ℝ → ℝ}, y_star < b →
      IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω → IsSupersonicOn γ (Set.Ioo y_star b) ρ ω →
      ContDiffOn ℝ 1 ρ (Set.Ico y_star b) → ContDiffOn ℝ 1 ω (Set.Ico y_star b) →
      ρ y_star = sonicRho0 γ y_star → ω y_star = sonicOmega0 γ y_star →
      HasDerivWithinAt ρ (lphRho1 γ y_star) (Set.Ici y_star) y_star →
      HasDerivWithinAt ω (lphOmega1 γ y_star) (Set.Ici y_star) y_star →
      ∀ y ∈ Set.Ioo y_star b, deriv ρ y * y / ρ y ≤ -1 / (2 - γ) - ε := by
  have ⟨h2g, hgp1⟩ : 0 < 2 - γ ∧ 0 < γ + 1 := ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, himp⟩ := exists_rho_deriv_improved_Ioo hγ1 hγ2 hy
  have hcmp : -2 * γ / ((2 - γ) * (γ + 1)) < -1 / (2 - γ) := by
    rw [div_lt_div_iff₀ (mul_pos h2g hgp1) h2g]; nlinarith
  set M₀ := max (lphR1 γ y_star) (-2 * γ / ((2 - γ) * (γ + 1)) - δ)
  have hM₀_lt : M₀ < -1 / (2 - γ) :=
    max_lt (lphR1_lt_neg_one_div hγ1 hγ2 ⟨hy.1.le, hy.2⟩) (by linarith)
  exact ⟨(-1 / (2 - γ) - M₀) / 2, by linarith, fun hb hsol hsup hCρ hCω hρ0 hω0 hdρ0 hdω0 y hyU ↦
    (himp hb hsol hsup hCρ hCω hρ0 hω0 hdρ0 hdω0 (by linarith) y hyU).le⟩

/-- Exact normalized density derivative along the explicit far-field profile at $y_f(\gamma)$. -/
theorem deriv_farFieldRho_ratio_eq {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy : 0 < y) :
    deriv (farFieldRho γ) y * y / farFieldRho γ y = -2 / (2 - γ) ∧
      deriv (farFieldRho γ) y * y / farFieldRho γ y = lphR1 γ (farFieldSonicPoint γ) := by
  have hd : HasDerivAt (farFieldRho γ) ((-2 / (2 - γ)) * farFieldRho γ y / y) y :=
    (((Real.hasDerivAt_rpow_const (p := -2 / (2 - γ)) (Or.inl hy.ne')).const_mul
      (farFieldKappa γ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (farFieldRho_def γ z).symm)).congr_deriv
      (by rw [farFieldRho_def, Real.rpow_sub_one hy.ne']; ring)
  have heq : deriv (farFieldRho γ) y * y / farFieldRho γ y = -2 / (2 - γ) := by
    rw [hd.deriv]; field_simp [hy.ne', (farFieldRho_pos hγ1 hγ2 hy).ne']
  exact ⟨heq, heq.trans (lphR1_farField hγ1 hγ2).symm⟩

/-! ### 2. Scaled Supersonic Gap $S(y)$ and No Finite-Time Sonic Degeneration -/

/-- Scaled supersonic gap $S(y)$ (`\label{lemma:supersonic}`). -/
def scaledSupersonicS (γ y ρ ω : ℝ) : ℝ :=
  y ^ (2 / (2 - γ)) * ω ^ 2 - γ * (y ^ (2 / (2 - γ)) * ρ) ^ (γ - 1)
theorem scaledSupersonicS_def (γ y ρ ω : ℝ) : scaledSupersonicS γ y ρ ω =
    y ^ (2 / (2 - γ)) * ω ^ 2 - γ * (y ^ (2 / (2 - γ)) * ρ) ^ (γ - 1) := rfl
@[simp, grind =] theorem scaledSupersonicS_one_y (γ ρ ω : ℝ) :
    scaledSupersonicS γ 1 ρ ω = ω ^ 2 - γ * ρ ^ (γ - 1) := by simp [scaledSupersonicS_def]

/-- Auxiliary linear-in-$(\omega, R)$ function $F(\omega, R)$ in `\label{eq:S'(y)}`. -/
def supersonicAuxF (γ ω R : ℝ) : ℝ :=
  2 * (4 - 3 * γ) * (1 - ω / (2 - γ)) - ω * (γ + 1) * (R + 2 * γ / ((2 - γ) * (γ + 1)))
theorem supersonicAuxF_def (γ ω R : ℝ) : supersonicAuxF γ ω R =
    2 * (4 - 3 * γ) * (1 - ω / (2 - γ)) - ω * (γ + 1) * (R + 2 * γ / ((2 - γ) * (γ + 1))) := rfl
@[simp, grind =] theorem supersonicAuxF_zero_omega (γ R : ℝ) :
    supersonicAuxF γ 0 R = 2 * (4 - 3 * γ) := by simp [supersonicAuxF_def]

/-- Exact rescaling relation $S(y) = -y^{2(\gamma - 1)/(2 - \gamma)} G(y, \rho, \omega)$. -/
theorem scaledSupersonicS_eq_neg_rpow_mul_epG {γ y ρ ω : ℝ}
    (hγ2 : γ < 2) (hy : 0 < y) (hρ : 0 ≤ ρ) :
    scaledSupersonicS γ y ρ ω = -y ^ (2 * (γ - 1) / (2 - γ)) * epG γ y ρ ω := by
  have hmul1 : y ^ (2 * (γ - 1) / (2 - γ)) * y ^ 2 = y ^ (2 / (2 - γ)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hy]; congr 1; field_simp [sub_ne_zero.mpr hγ2.ne']; ring
  have hmul2 : (y ^ (2 / (2 - γ)) * ρ) ^ (γ - 1) = y ^ (2 * (γ - 1) / (2 - γ)) * ρ ^ (γ - 1) := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hy _).le hρ, ← Real.rpow_mul hy.le]; congr 2; ring
  rw [scaledSupersonicS_def, hmul2, epG_def]; linear_combination ω ^ 2 * hmul1.symm

/-- Equivalence $0 < S(y) \iff G(y, \rho, \omega) < 0$ for $\gamma < 2$, $y > 0$, $\rho \ge 0$. -/
theorem scaledSupersonicS_pos_iff_epG_neg {γ y ρ ω : ℝ} (hγ2 : γ < 2) (hy : 0 < y) (hρ : 0 ≤ ρ) :
    0 < scaledSupersonicS γ y ρ ω ↔ epG γ y ρ ω < 0 := by
  rw [scaledSupersonicS_eq_neg_rpow_mul_epG hγ2 hy hρ]
  have hp : 0 < y ^ (2 * (γ - 1) / (2 - γ)) := Real.rpow_pos_of_pos hy _
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Evolution identity for $S(y)$ along any non-sonic trajectory (`\label{eq:S'(y)}`). -/
theorem hasDerivAt_scaledSupersonicS {γ y : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ2 : γ ≠ 2) (hgp1 : γ + 1 ≠ 0) (hsol : IsEulerPoissonSolOn γ U ρ ω)
    (hU : U ∈ 𝓝 y) (hy : 0 < y) :
    HasDerivAt (fun z ↦ scaledSupersonicS γ z (ρ z) (ω z))
      (y ^ (2 / (2 - γ) - 1) * ω y * supersonicAuxF γ (ω y) (deriv ρ y * y / ρ y) +
        scaledSupersonicS γ y (ρ y) (ω y) * (γ - 1) *
          (deriv ρ y / ρ y + 2 / (2 - γ) * (1 / y))) y := by
  have hρ_pos : 0 < ρ y := ((isEulerPoissonSolOn_def.mp hsol).2.2 y (mem_of_mem_nhds hU)).2.1
  set u : ℝ → ℝ := fun z ↦ z ^ (2 / (2 - γ)) * ρ z
  have hu_pos : 0 < u y := mul_pos (Real.rpow_pos_of_pos hy _) hρ_pos
  have hd_pow := ((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hu_pos.ne')).comp y
    (hasDerivAt_weighted_rho hsol hU hy)).const_mul γ
  refine (((hasDerivAt_weighted_omega_sq hγ2 hsol hU hy).fun_sub hd_pow).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (scaledSupersonicS_def γ z (ρ z) (ω z)).symm)).congr_deriv ?_
  rw [Real.rpow_sub_one hu_pos.ne', Real.rpow_sub_one hy.ne', scaledSupersonicS_def,
    supersonicAuxF_def]; dsimp [u]
  field_simp [hy.ne', hρ_pos.ne', sub_ne_zero.mpr hγ2.symm, hgp1,
    (Real.rpow_pos_of_pos hy (2 / (2 - γ))).ne']; ring

/-- Identity relating $\omega_0 F(\gamma, \omega_0, R_1)$ to $-\mathrm{sonicDetCN}$. -/
theorem supersonicAuxF_sonic_eq_neg_sonicDetCN {γ ω₀ R₁ : ℝ} (hγ2 : γ ≠ 2) (hgp1 : γ + 1 ≠ 0) :
    ω₀ * supersonicAuxF γ ω₀ R₁ = -sonicDetCN γ ω₀ R₁ (4 - 3 * γ - 3 * ω₀ - ω₀ * R₁) := by
  rw [supersonicAuxF_def, sonicDetCN_def]; field_simp [sub_ne_zero.mpr hγ2.symm, hgp1]; ring

/-- Sonic positivity $0 < F(\gamma, \omega_0, \mathrm{lphR1})$ (`\label{ineq:F(y_*)}`). -/
theorem supersonicAuxF_sonic_pos {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    0 < supersonicAuxF γ (sonicOmega0 γ y_star) (lphR1 γ y_star) := by
  set ω₀ := sonicOmega0 γ y_star
  have hω₀_mem : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ) := by
    have hm := sonicOmega0_mem_Icc hγ1 hγ2 hy; rwa [friedmanOmega_def, farFieldOmega_def] at hm
  have hid := supersonicAuxF_sonic_eq_neg_sonicDetCN (ω₀ := ω₀) (R₁ := sonicBranchR1 γ ω₀)
    (by linarith) (by linarith)
  rw [← sonicBranchW1_def] at hid
  exact (mul_pos_iff_of_pos_left (by linarith [hω₀_mem.1] : 0 < ω₀)).mp
    (by rw [lphR1_def, hid]; nlinarith [sonicDetCN_branch1_lt hγ1 hγ2 hω₀_mem])

private lemma rho_bounds_on_Ico_of_supersonic {γ y_star b y₀ : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy_pos : 0 < y_star)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω)
    (hinv : ∀ z ∈ Set.Ioo y_star b, RightInvariantAt γ z (ρ z) (ω z) (deriv ρ z))
    (hCρ : ContDiffOn ℝ 1 ρ (Set.Ico y_star b)) (hρ0 : ρ y_star = sonicRho0 γ y_star)
    (hy₀ : y₀ ∈ Set.Ioo y_star b) :
    ρ y₀ < sonicRho0 γ y_star ∧ (∀ y ∈ Set.Ico y₀ b, ρ y ≤ ρ y₀) ∧ (∀ y ∈ Set.Ico y₀ b,
      y₀ ^ (4 / ((4 - 3 * γ) * (2 - γ))) * ρ y₀ / b ^ (4 / ((4 - 3 * γ) * (2 - γ))) ≤ ρ y) := by
  have ⟨h2g, h43⟩ : 0 < 2 - γ ∧ 0 < 4 - 3 * γ := ⟨by linarith, by linarith⟩
  have hρ_pos := fun z hzU ↦ ((isEulerPoissonSolOn_def.mp hsol).2.2 z hzU).2.1
  have hrat := fun z hzU ↦
    (deriv_ratio_bounds_iff (lt_trans hy_pos hzU.1) (hρ_pos z hzU)).mp (hinv z hzU).2.2
  have hdρ_neg : ∀ z ∈ Set.Ioo y_star b, deriv ρ z < 0 := fun z hzU ↦ by
    have hmul : deriv ρ z * z < 0 := (div_lt_iff₀ (hρ_pos z hzU)).mp
      ((hrat z hzU).2.trans (div_neg_of_neg_of_pos (by norm_num) h2g)) |>.trans_eq (zero_mul _)
    nlinarith [lt_trans hy_pos hzU.1]
  have hρ_lt : ρ y₀ < sonicRho0 γ y_star := by
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope ρ hy₀.1
      (hCρ.continuousOn.mono fun z hz ↦ ⟨hz.1, hz.2.trans_lt hy₀.2⟩)
      (fun z hz ↦ (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol
        (isOpen_Ioo.mem_nhds ⟨hz.1, hz.2.trans hy₀.2⟩)).1.differentiableAt.differentiableWithinAt)
    have hc_neg : deriv ρ c < 0 := hdρ_neg c ⟨hc.1, hc.2.trans hy₀.2⟩
    rw [hsl, div_neg_iff] at hc_neg
    rcases hc_neg with ⟨_, hbad⟩ | ⟨hnum, _⟩ <;> linarith [hy₀.1, hρ0]
  have hρ_anti : ∀ y ∈ Set.Ico y₀ b, ρ y ≤ ρ y₀ := fun y hy_mem ↦ by
    rcases eq_or_lt_of_le hy_mem.1 with rfl | hgt
    · exact le_rfl
    · linarith [le_of_hasDerivAt_nonneg_Icc (g := fun z ↦ -ρ z) (g' := fun z ↦ -deriv ρ z) hgt
        (fun z hz ↦ (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (isOpen_Ioo.mem_nhds
          ⟨lt_of_lt_of_le hy₀.1 hz.1, hz.2.trans_lt hy_mem.2⟩)).1.differentiableAt.hasDerivAt.neg)
        (fun z hz ↦ by linarith [hdρ_neg z ⟨lt_of_lt_of_le hy₀.1 hz.1, hz.2.trans_lt hy_mem.2⟩])]
  set α := 4 / ((4 - 3 * γ) * (2 - γ))
  have hα_pos : 0 < α := div_pos (by norm_num) (mul_pos h43 h2g)
  refine ⟨hρ_lt, hρ_anti, fun y hy_mem ↦ ?_⟩
  have hprod_le : y₀ ^ α * ρ y₀ ≤ y ^ α * ρ y := by
    rcases eq_or_lt_of_le hy_mem.1 with rfl | hgt
    · exact le_rfl
    · exact le_of_hasDerivAt_nonneg_Icc (g := fun z ↦ z ^ α * ρ z)
        (g' := fun z ↦ z ^ (α - 1) * ρ z * (α + deriv ρ z * z / ρ z)) hgt
        (fun z hz ↦ hasDerivAt_rpow_mul_rho hsol (isOpen_Ioo.mem_nhds
          ⟨lt_of_lt_of_le hy₀.1 hz.1, hz.2.trans_lt hy_mem.2⟩) (by linarith [hy₀.1, hz.1]))
        (fun z hz ↦ by
          have hzU : z ∈ Set.Ioo y_star b := ⟨lt_of_lt_of_le hy₀.1 hz.1, hz.2.trans_lt hy_mem.2⟩
          have hgt_r := (hrat z hzU).1
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hy₀.1, hz.1]) _)
            (hρ_pos z hzU).le) (by dsimp [α]; rw [neg_div] at hgt_r; linarith))
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (lt_trans (lt_trans hy_pos hy₀.1) hy₀.2) _), mul_comm (ρ y)]
  exact hprod_le.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by linarith [hy₀.1, hy_mem.1]) hy_mem.2.le hα_pos.le)
    (hρ_pos y ⟨lt_of_lt_of_le hy₀.1 hy_mem.1, hy_mem.2⟩).le)

private lemma scaledSupersonicS_barrier_on_Ico {γ y_star b y₀ ε : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy_pos : 0 < y_star)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω)
    (hinv : ∀ z ∈ Set.Ioo y_star b, RightInvariantAt γ z (ρ z) (ω z) (deriv ρ z))
    (hy₀ : y₀ ∈ Set.Ioo y_star b) (hε : 0 < ε) (hε_y₀ : ε < scaledSupersonicS γ y₀ (ρ y₀) (ω y₀))
    (hstep : ∀ y₁ ∈ Set.Ioo y₀ b, scaledSupersonicS γ y₁ (ρ y₁) (ω y₁) = ε →
      ∃ Δ > 0, Δ ≤ supersonicAuxF γ (ω y₁) (deriv ρ y₁ * y₁ / ρ y₁) ∧
        ε * ((γ - 1) * (4 / ((4 - 3 * γ) * (2 - γ)) + 2 / (2 - γ)) / y_star) <
          y_star ^ (2 / (2 - γ) - 1) * ((4 - 3 * γ) / 3) * Δ) :
    ∀ y ∈ Set.Ico y₀ b, ε ≤ scaledSupersonicS γ y (ρ y) (ω y) := by
  have ⟨h2g, hgm1⟩ : 0 < 2 - γ ∧ 0 < γ - 1 := ⟨by linarith, by linarith⟩
  set S_fn : ℝ → ℝ := fun z ↦ scaledSupersonicS γ z (ρ z) (ω z)
  have hS_cont : ContinuousOn S_fn (Set.Ioo y_star b) := fun z hzU ↦
    (hasDerivAt_scaledSupersonicS (by linarith) (by linarith) hsol
      (isOpen_Ioo.mem_nhds hzU) (lt_trans hy_pos hzU.1)).continuousAt.continuousWithinAt
  intro y hy_mem
  rcases eq_or_lt_of_le hy_mem.1 with rfl | hgt_y₀
  · exact hε_y₀.le
  · by_contra hlt_ε; push Not at hlt_ε
    obtain ⟨δ_i, hδ_i, hball⟩ := Metric.mem_nhds_iff.mp
      ((tendsto_order.mp (hS_cont.continuousAt (isOpen_Ioo.mem_nhds hy₀)).tendsto).1 ε hε_y₀)
    set ν_S := min ((y - y₀) / 2) δ_i
    have hν_S : ν_S ∈ Set.Ioo 0 (b - y₀) :=
      ⟨lt_min (by linarith) hδ_i, by linarith [min_le_left ((y - y₀) / 2) δ_i, hy_mem.2]⟩
    have hinit_S : ∀ z ∈ Set.Ioo y₀ (y₀ + ν_S), ε < S_fn z := fun z hz ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      linarith [hz.2, min_le_right ((y - y₀) / 2) δ_i]
    obtain ⟨y₁, hy₁_mem, _, hleft_S, hy₁_not⟩ := exists_first_violation_Ioo hν_S
      ((hS_cont.mono fun z (hz : z ∈ Set.Ioo y₀ b) ↦ ⟨lt_trans hy₀.1 hz.1, hz.2⟩)
        |>.isOpen_inter_preimage isOpen_Ioo (isOpen_Ioi (a := ε)))
      hinit_S (fun hall ↦ (hall y ⟨hgt_y₀, hy_mem.2⟩).not_gt hlt_ε)
    have hy₁_U : y₁ ∈ Set.Ioo y_star b := ⟨lt_trans hy₀.1 hy₁_mem.1, hy₁_mem.2⟩
    have hy₁_pos : 0 < y₁ := lt_trans hy_pos hy₁_U.1
    have hS_eq : S_fn y₁ = ε := le_antisymm (not_lt.mp hy₁_not) <|
      ge_of_tendsto ((hS_cont.continuousAt (isOpen_Ioo.mem_nhds hy₁_U)).tendsto.mono_left
        nhdsWithin_le_nhds)
        (Eventually.mono (Ioo_mem_nhdsLT hy₁_mem.1) fun z hz ↦ (hleft_S z hz).le)
    have hd_le := nonpos_of_hasDerivAt_of_nonneg_left hy₁_mem.1
      ((hasDerivAt_scaledSupersonicS (by linarith) (by linarith) hsol
        (isOpen_Ioo.mem_nhds hy₁_U) hy₁_pos).sub_const ε)
      (fun z hz ↦ sub_nonneg.mpr (hleft_S z hz).le) (by dsimp [S_fn] at hS_eq ⊢; linarith)
    obtain ⟨Δ, hΔ_pos, hF_ge, hgap⟩ := hstep y₁ hy₁_mem hS_eq
    have hexp_pos : 0 < 2 / (2 - γ) - 1 := by
      linarith [(one_lt_div h2g).mpr (by linarith : 2 - γ < 2)]
    have hterm1 : y_star ^ (2 / (2 - γ) - 1) * ((4 - 3 * γ) / 3) * Δ ≤
        y₁ ^ (2 / (2 - γ) - 1) * ω y₁ * supersonicAuxF γ (ω y₁) (deriv ρ y₁ * y₁ / ρ y₁) :=
      mul_le_mul (mul_le_mul (Real.rpow_le_rpow hy_pos.le hy₁_U.1.le hexp_pos.le)
        (hinv y₁ hy₁_U).1.1.le (by linarith) (Real.rpow_nonneg hy₁_pos.le _)) hF_ge hΔ_pos.le
        (mul_nonneg (Real.rpow_nonneg hy₁_pos.le _) (by linarith [(hinv y₁ hy₁_U).1.1]))
    have hrem_abs : |S_fn y₁ * (γ - 1) * (deriv ρ y₁ / ρ y₁ + 2 / (2 - γ) * (1 / y₁))| ≤
        ε * ((γ - 1) * (4 / ((4 - 3 * γ) * (2 - γ)) + 2 / (2 - γ)) / y_star) := by
      rw [hS_eq, abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hgm1, mul_assoc, mul_div_assoc (γ - 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (abs_deriv_rho_bounds hγ1 hγ2 hy_pos hy₁_U.1
          ((isEulerPoissonSolOn_def.mp hsol).2.2 y₁ hy₁_U).2.1 (hinv y₁ hy₁_U)).2 hgm1.le) hε.le
    linarith [neg_abs_le (S_fn y₁ * (γ - 1) * (deriv ρ y₁ / ρ y₁ + 2 / (2 - γ) * (1 / y₁)))]

/-- Uniform positive supersonic-gap and state bounds (`\label{lemma:supersonic}`). -/
theorem scaledSupersonicS_lower_bound_on_Ioo {γ y_star b ν₀ : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hb : y_star < b)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω)
    (hsup : IsSupersonicOn γ (Set.Ioo y_star b) ρ ω)
    (hCρ : ContDiffOn ℝ 1 ρ (Set.Ico y_star b)) (hCω : ContDiffOn ℝ 1 ω (Set.Ico y_star b))
    (hρ0 : ρ y_star = sonicRho0 γ y_star) (hω0 : ω y_star = sonicOmega0 γ y_star)
    (hdρ0 : HasDerivWithinAt ρ (lphRho1 γ y_star) (Set.Ici y_star) y_star)
    (hdω0 : HasDerivWithinAt ω (lphOmega1 γ y_star) (Set.Ici y_star) y_star)
    (hν₀ : ν₀ ∈ Set.Ioo 0 (b - y_star)) :
    ∃ c_S > 0, ∃ M_bd > 0, ∀ y ∈ Set.Ico (y_star + ν₀) b,
      c_S ≤ scaledSupersonicS γ y (ρ y) (ω y) ∧ c_S ≤ -epG γ y (ρ y) (ω y) ∧
      1 / M_bd ≤ ρ y ∧ ρ y ≤ M_bd ∧ |ω y| ≤ M_bd := by
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) := ⟨hy.1.le, hy.2⟩
  have ⟨hy_pos, h2g, h43, hgp1⟩ : 0 < y_star ∧ 0 < 2 - γ ∧ 0 < 4 - 3 * γ ∧ 0 < γ + 1 :=
    ⟨lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hy.1, by linarith, by linarith, by linarith⟩
  have htraj := trajectory_invariants_and_omega_gt hγ1 hγ2 hy hb
    hsol hsup hCρ hCω hρ0 hω0 hdρ0 hdω0
  have hinv := fun z hzU ↦ (htraj z hzU).1
  have hρ_pos := fun z hzU ↦ ((isEulerPoissonSolOn_def.mp hsol).2.2 z hzU).2.1
  set y₀ := y_star + ν₀; set α := 4 / ((4 - 3 * γ) * (2 - γ)); set ω_lo := (4 - 3 * γ) / 3
  have hy₀ : y₀ ∈ Set.Ioo y_star b := ⟨by linarith [hν₀.1], by linarith [hν₀.2]⟩
  have hy₀_pos : 0 < y₀ := lt_trans hy_pos hy₀.1
  obtain ⟨hρ_lt_sonic, hρ_anti, hρ_low_y₀⟩ :=
    rho_bounds_on_Ico_of_supersonic hγ1 hγ2 hy_pos hsol hinv hCρ hρ0 hy₀
  have ⟨hα_pos, hω_lo_pos⟩ : 0 < α ∧ 0 < ω_lo :=
    ⟨div_pos (by norm_num) (mul_pos h43 h2g), div_pos h43 (by norm_num)⟩
  set c_pre := y_star ^ (2 / (2 - γ) - 1) * ω_lo
  set C_rem := (γ - 1) * (α + 2 / (2 - γ)) / y_star + 1
  have ⟨hc_pre, hC_rem⟩ : 0 < c_pre ∧ 0 < C_rem :=
    ⟨mul_pos (Real.rpow_pos_of_pos hy_pos _) hω_lo_pos, by dsimp [C_rem, α]; positivity⟩
  set S_fn : ℝ → ℝ := fun z ↦ scaledSupersonicS γ z (ρ z) (ω z)
  have hS_y₀ : 0 < S_fn y₀ := (scaledSupersonicS_pos_iff_epG_neg (by linarith) hy₀_pos
    (hρ_pos y₀ hy₀).le).mpr (hsup y₀ hy₀)
  have hex_ε : ∃ ε > 0, ∀ y ∈ Set.Ico y₀ b, ε ≤ S_fn y := by
    by_cases hcase : lphR1 γ y_star < -2 * γ / ((2 - γ) * (γ + 1))
    · obtain ⟨δ', hδ', himp⟩ := rho_deriv_improved_of_lt_Ioo hγ1 hγ2 hy hcase
      set Δ := δ' * (γ + 1) * ω_lo; set ε := min (S_fn y₀ / 2) (c_pre * Δ / (2 * C_rem))
      have hΔ : 0 < Δ := mul_pos (mul_pos hδ' hgp1) hω_lo_pos
      have hε : 0 < ε := lt_min (half_pos hS_y₀) (div_pos (mul_pos hc_pre hΔ) (by positivity))
      refine ⟨ε, hε, scaledSupersonicS_barrier_on_Ico hγ1 hγ2 hy_pos hsol hinv hy₀ hε
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hS_y₀)) fun y₁ hy₁_mem _ ↦ ⟨Δ, hΔ, ?_, ?_⟩⟩
      · have hy₁_U : y₁ ∈ Set.Ioo y_star b := ⟨lt_trans hy₀.1 hy₁_mem.1, hy₁_mem.2⟩
        have hω₁ := (hinv y₁ hy₁_U).1
        rw [supersonicAuxF_def]
        have ht1 : 0 < 2 * (4 - 3 * γ) * (1 - ω y₁ / (2 - γ)) :=
          mul_pos (by linarith) (sub_pos.mpr ((div_lt_one h2g).mpr hω₁.2))
        have ht2 : Δ ≤ -(ω y₁ * (γ + 1) *
            (deriv ρ y₁ * y₁ / ρ y₁ + 2 * γ / ((2 - γ) * (γ + 1)))) := by
          have hr : δ' ≤ -(deriv ρ y₁ * y₁ / ρ y₁ + 2 * γ / ((2 - γ) * (γ + 1))) := by
            have hr_le := himp hb hsol hsup hCρ hCω hρ0 hω0 hdρ0 hdω0 y₁ hy₁_U
            rw [neg_mul, neg_div] at hr_le; linarith
          exact (show Δ = ω_lo * (γ + 1) * δ' by dsimp [Δ]; ring).le.trans
            ((mul_le_mul (mul_le_mul_of_nonneg_right hω₁.1.le hgp1.le) hr hδ'.le
              (mul_pos (lt_trans hω_lo_pos hω₁.1) hgp1).le).trans_eq (by ring))
        linarith
      · have h1 : ε * C_rem ≤ c_pre * Δ / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_rem.le).trans_eq
            (by field_simp [hC_rem.ne'])
        dsimp [C_rem, c_pre, ω_lo, α] at h1 ⊢; nlinarith [hε]
    · push Not at hcase
      have hγ_le_109 : γ ≤ 10 / 9 := by
        by_contra hgt; push Not at hgt
        linarith [(lphR1_lt_of_ten_ninths_le_iff hgt.le hγ2 hy_Icc).mpr (Or.inl hgt)]
      set δ_ρ := sonicRho0 γ y_star - ρ y₀; set ε_bar := 4 * π / 3 * δ_ρ
      set c_G := y_star ^ 2 * ε_bar / α
      have ⟨hδ_ρ, hc_G⟩ : 0 < δ_ρ ∧ 0 < c_G :=
        ⟨sub_pos.mpr hρ_lt_sonic, div_pos (mul_pos (sq_pos_of_pos hy_pos) (by positivity)) hα_pos⟩
      refine ⟨y_star ^ (2 * (γ - 1) / (2 - γ)) * c_G,
        mul_pos (Real.rpow_pos_of_pos hy_pos _) hc_G, fun y₁ hy₁_mem ↦ ?_⟩
      have hy₁_U : y₁ ∈ Set.Ioo y_star b := ⟨lt_of_lt_of_le hy₀.1 hy₁_mem.1, hy₁_mem.2⟩
      have ⟨hy₁_pos, hρ₁⟩ : 0 < y₁ ∧ 0 < ρ y₁ := ⟨lt_trans hy_pos hy₁_U.1, hρ_pos y₁ hy₁_U⟩
      have hω₁_b := (hinv y₁ hy₁_U).1
      have hω₁_pos : 0 < ω y₁ := lt_trans hω_lo_pos hω₁_b.1
      have hf1_ge : sonicRho0 γ y_star ≤ sonicDensityOfOmega γ (ω y₁) := by
        rw [sonicRho0_def]
        exact le_of_hasDerivAt_nonneg_Icc (g := sonicDensityOfOmega γ)
          (g' := deriv (sonicDensityOfOmega γ)) (htraj y₁ hy₁_U).2.2
          (fun z hz ↦ (hasDerivAt_sonicDensityOfOmega
            (lt_of_lt_of_le (sonicOmega0_pos hγ1 hγ2 hy_Icc) hz.1).ne').differentiableAt.hasDerivAt)
          (fun z hz ↦ ((sonicDensityOfOmega_deriv_signs hγ1 hγ2).2.1 hγ_le_109 z
            ⟨le_trans (sonicOmega0_mem_Icc hγ1 hγ2 hy_Icc).1 hz.1,
              le_trans hz.2 (farFieldOmega_def γ ▸ hω₁_b.2.le)⟩).1)
      have hH_ge : ε_bar < epH γ (ρ y₁) (ω y₁) := by
        rw [epH_eq_mul_sub_sonicDensityOfOmega hγ2 hω₁_pos.ne']
        have hpre : 4 * π / 3 < 4 * π * ω y₁ / (4 - 3 * γ) := by
          rw [show 4 * π / 3 = 4 * π * ω_lo / (4 - 3 * γ) by dsimp [ω_lo]; field_simp [h43.ne']]
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hω₁_b.1 (by positivity)) h43
        exact (mul_lt_mul_of_pos_right hpre hδ_ρ).trans_le
          (mul_le_mul_of_nonneg_left (by dsimp [δ_ρ]; linarith [hρ_anti y₁ hy₁_mem])
            (by positivity))
      obtain ⟨hdρ_1, _⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (isOpen_Ioo.mem_nhds hy₁_U)
      have hG_neg : epG γ y₁ (ρ y₁) (ω y₁) < 0 := hsup y₁ hy₁_U
      have hGH : (-epG γ y₁ (ρ y₁) (ω y₁)) * (-deriv ρ y₁ * y₁ / ρ y₁) =
          y₁ ^ 2 * epH γ (ρ y₁) (ω y₁) := by
        rw [hdρ_1.deriv.trans (epRhoRHS_def _ _ _ _)]
        field_simp [hy₁_pos.ne', hρ₁.ne', hG_neg.ne]
      have hrat_le_α : -deriv ρ y₁ * y₁ / ρ y₁ ≤ α := by
        have hr_lo := ((deriv_ratio_bounds_iff hy₁_pos hρ₁).mp (hinv y₁ hy₁_U).2.2).1
        rw [neg_div] at hr_lo; rw [neg_mul, neg_div]; dsimp [α]; linarith
      have hc_G_le : c_G ≤ -epG γ y₁ (ρ y₁) (ω y₁) := (div_le_iff₀ hα_pos).mpr <|
        (mul_le_mul (by nlinarith [hy₁_U.1]) hH_ge.le (by positivity) (sq_nonneg _)).trans
          (hGH.symm.le.trans (mul_le_mul_of_nonneg_left hrat_le_α (neg_pos.mpr hG_neg).le))
      dsimp [S_fn]
      rw [scaledSupersonicS_eq_neg_rpow_mul_epG (γ := γ) (ω := ω y₁) (by linarith) hy₁_pos hρ₁.le,
        neg_mul, neg_mul_eq_mul_neg]
      exact mul_le_mul (Real.rpow_le_rpow hy_pos.le hy₁_U.1.le (div_nonneg (by linarith) h2g.le))
        hc_G_le hc_G.le (Real.rpow_nonneg hy₁_pos.le _)
  obtain ⟨ε, hε, hS_ge⟩ := hex_ε
  have hb_pos : 0 < b := lt_trans hy₀_pos hy₀.2
  set c_S := min ε (ε / b ^ (2 * (γ - 1) / (2 - γ))); set ρ_min := y₀ ^ α * ρ y₀ / b ^ α
  have hρ_min_pos : 0 < ρ_min := div_pos (mul_pos (Real.rpow_pos_of_pos hy₀_pos _)
    (hρ_pos y₀ hy₀)) (Real.rpow_pos_of_pos hb_pos _)
  set M_bd := max (max (ρ y₀) (2 - γ)) (1 / ρ_min) + 1
  have hM_bd_pos : 0 < M_bd := by dsimp [M_bd]; positivity
  refine ⟨c_S, lt_min hε (div_pos hε (Real.rpow_pos_of_pos hb_pos _)),
    M_bd, hM_bd_pos, fun y hy_mem ↦ ?_⟩
  have hy_U : y ∈ Set.Ioo y_star b := ⟨lt_of_lt_of_le hy₀.1 hy_mem.1, hy_mem.2⟩
  have ⟨hy_pos', hSy⟩ : 0 < y ∧ ε ≤ S_fn y := ⟨lt_trans hy_pos hy_U.1, hS_ge y hy_mem⟩
  have hGy : ε / b ^ (2 * (γ - 1) / (2 - γ)) ≤ -epG γ y (ρ y) (ω y) := by
    have hSG := scaledSupersonicS_eq_neg_rpow_mul_epG (γ := γ) (ω := ω y) (by linarith) hy_pos'
      (hρ_pos y hy_U).le
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hb_pos _), mul_comm (-epG γ y (ρ y) (ω y))]
    exact (hSy.trans_eq (by dsimp [S_fn]; rw [hSG]; ring)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy_pos'.le hy_mem.2.le
        (div_nonneg (by linarith) h2g.le)) (by linarith [hsup y hy_U]))
  have hρ_lo : 1 / M_bd ≤ ρ y := by
    have h1 : 1 / ρ_min ≤ M_bd := (le_max_right _ _).trans (by dsimp [M_bd]; linarith)
    exact ((div_le_iff₀ hM_bd_pos).mpr <| by
      linarith [(div_le_iff₀ hρ_min_pos).mp h1, mul_comm M_bd ρ_min]).trans (hρ_low_y₀ y hy_mem)
  have hρ_hi : ρ y ≤ M_bd := (hρ_anti y hy_mem).trans
    (((le_max_left _ _).trans (le_max_left _ _)).trans (by dsimp [M_bd]; linarith))
  have hω_abs : |ω y| ≤ M_bd := (abs_of_pos (lt_trans hω_lo_pos (hinv y hy_U).1.1)).le.trans
    ((hinv y hy_U).1.2.le.trans (((le_max_right _ _).trans (le_max_left _ _)).trans
      (by dsimp [M_bd]; linarith)))
  exact ⟨(min_le_left _ _).trans hSy, (min_le_right _ _).trans hGy, hρ_lo, hρ_hi, hω_abs⟩

/-! ### 3. Far-Field Power-Law Asymptotics as $y \to \infty$ -/

private lemma rpow_div_self {y p : ℝ} (hy : 0 < y) : y ^ p / y = y ^ (p - 1) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one y, ← Real.rpow_add hy]; ring_nf

private lemma exists_tendsto_atTop_of_hasDerivAt_rpow_bound {f f' : ℝ → ℝ} {Y₀ C ε : ℝ}
    (hY₀ : 0 < Y₀) (hε : 0 < ε) (hC : 0 ≤ C)
    (hd : ∀ y ≥ Y₀, HasDerivAt f (f' y) y) (hbd : ∀ y ≥ Y₀, |f' y| ≤ C * y ^ (-1 - ε)) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  let Φ : ℝ → ℝ := fun y ↦ C / ε * y ^ (-ε)
  have hdΦ : ∀ y ≥ Y₀, HasDerivAt Φ (-C * y ^ (-1 - ε)) y := fun y hy ↦
    ((Real.hasDerivAt_rpow_const (p := -ε) (Or.inl (lt_of_lt_of_le hY₀ hy).ne')).const_mul
      (C / ε)).congr_deriv (by rw [show -ε - 1 = -1 - ε by ring]; field_simp [hε.ne'])
  let g_plus : ℝ → ℝ := fun y ↦ f y + Φ y; let g_minus : ℝ → ℝ := fun y ↦ f y - Φ y
  have hg_anti : ∀ ⦃a b : ℝ⦄, Y₀ ≤ a → a ≤ b → g_plus b ≤ g_plus a := fun a b ha hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · linarith [le_of_hasDerivAt_nonneg_Icc (g := fun z ↦ -g_plus z)
        (g' := fun z ↦ -(f' z - C * z ^ (-1 - ε))) hlt
        (fun z hz ↦ ((hd z (ha.trans hz.1)).add (hdΦ z (ha.trans hz.1)) |>.congr_deriv
          (by ring)).neg)
        (fun z hz ↦ by linarith [(le_abs_self (f' z)).trans (hbd z (ha.trans hz.1))])]
  have hg_mono : ∀ ⦃a b : ℝ⦄, Y₀ ≤ a → a ≤ b → g_minus a ≤ g_minus b := fun a b ha hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_of_hasDerivAt_nonneg_Icc (g := g_minus) (g' := fun z ↦ f' z + C * z ^ (-1 - ε)) hlt
        (fun z hz ↦ (hd z (ha.trans hz.1)).sub (hdΦ z (ha.trans hz.1)) |>.congr_deriv (by ring))
        (fun z hz ↦ by linarith [(neg_le_abs (f' z)).trans (hbd z (ha.trans hz.1))])
  let g_ext : ℝ → ℝ := fun y ↦ g_plus (max y Y₀)
  have hext_bdd : BddBelow (Set.range g_ext) := ⟨g_minus Y₀, by
    rintro _ ⟨y, rfl⟩; have hz : Y₀ ≤ max y Y₀ := le_max_right y Y₀
    have hm := hg_mono le_rfl hz; dsimp [g_ext, g_plus, g_minus] at hm ⊢
    linarith [mul_nonneg (div_nonneg hC hε.le) (Real.rpow_nonneg (lt_of_lt_of_le hY₀ hz).le (-ε))]⟩
  have ht_gp : Tendsto g_plus atTop (𝓝 (⨅ y, g_ext y)) :=
    (tendsto_atTop_ciInf (fun a b hab ↦ hg_anti (le_max_right a Y₀) (max_le_max hab le_rfl))
      hext_bdd).congr'
      (Eventually.mono (eventually_ge_atTop Y₀) fun y hy ↦ congrArg g_plus (max_eq_left hy))
  exact ⟨⨅ y, g_ext y, by
    simpa [g_plus, Φ, mul_zero, sub_zero] using
      ht_gp.sub ((tendsto_rpow_neg_atTop hε).const_mul (C / ε))⟩

private lemma exists_pos_tendsto_atTop_of_log_deriv_bound {u u' : ℝ → ℝ} {Y₀ C ε : ℝ}
    (hY₀ : 0 < Y₀) (hε : 0 < ε) (hC : 0 ≤ C) (hu : ∀ y ≥ Y₀, 0 < u y)
    (hdu : ∀ y ≥ Y₀, HasDerivAt u (u' y) y) (hbd : ∀ y ≥ Y₀, |u' y / u y| ≤ C * y ^ (-1 - ε)) :
    ∃ k > 0, Tendsto u atTop (𝓝 k) := by
  obtain ⟨L, hL⟩ := exists_tendsto_atTop_of_hasDerivAt_rpow_bound
    (f := fun y ↦ Real.log (u y)) (f' := fun y ↦ u' y / u y) hY₀ hε hC
    (fun y hy ↦ (hdu y hy).log (hu y hy).ne') hbd
  exact ⟨Real.exp L, Real.exp_pos L, (Real.continuous_exp.tendsto L |>.comp hL).congr'
    (Eventually.mono (eventually_ge_atTop Y₀) fun y hy ↦ Real.exp_log (hu y hy))⟩

private def omegaGapBracket (γ y ρ ω : ℝ) : ℝ :=
  let D := y ^ 2 * ω ^ 2 - γ * ρ ^ (γ - 1)
  ((γ - 1) * y * ω * (2 - γ - ω)) / ((2 - γ) * D) +
    (3 * (γ - 1) * γ * ρ ^ (γ - 1)) / ((2 - γ) * y * D)
private def omegaGapForcing (γ y ρ ω : ℝ) : ℝ :=
  let D := y ^ 2 * ω ^ 2 - γ * ρ ^ (γ - 1)
  y ^ (1 / (2 - γ)) * (ω / y) *
    ((4 * π * y ^ 2 * ρ * ω / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ ^ (γ - 1)) / D)

private lemma hasDerivAt_scaled_omega_gap {γ y : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ2 : γ ≠ 2) (hsol : IsEulerPoissonSolOn γ U ρ ω) (hU : U ∈ 𝓝 y) (hy : 0 < y) :
    HasDerivAt (fun z ↦ z ^ (1 / (2 - γ)) * (2 - γ - ω z))
      (-(y ^ (1 / (2 - γ)) * (2 - γ - ω y)) * omegaGapBracket γ y (ρ y) (ω y) +
        omegaGapForcing γ y (ρ y) (ω y)) y := by
  set D := y ^ 2 * (ω y) ^ 2 - γ * (ρ y) ^ (γ - 1)
  have hD_eq : epG γ y (ρ y) (ω y) = -D := by dsimp [D]; rw [epG_def]; ring
  have hD_ne : y ^ 2 * (ω y) ^ 2 - γ * (ρ y) ^ (γ - 1) ≠ 0 := fun h0 ↦
    ((isEulerPoissonSolOn_def.mp hsol).2.2 y (mem_of_mem_nhds hU)).2.2.1
      (by rw [hD_eq, show D = 0 from h0, neg_zero])
  have hd_w : HasDerivAt (fun z : ℝ ↦ z ^ (1 / (2 - γ))) (1 / (2 - γ) * y ^ (1 / (2 - γ)) / y) y :=
    (Real.hasDerivAt_rpow_const (p := 1 / (2 - γ)) (Or.inl hy.ne')).congr_deriv
      (by rw [Real.rpow_sub_one hy.ne']; ring)
  refine (hd_w.mul (hasDerivAt_two_sub_gamma_sub_omega hγ2 hsol hU)).congr_deriv ?_
  dsimp [omegaGapBracket, omegaGapForcing, D] at hD_eq ⊢; rw [hD_eq]
  have hR : γ * (ρ y) ^ (γ - 1) = y ^ 2 * (ω y) ^ 2 - D := by dsimp [D]; ring
  field_simp [hy.ne', sub_ne_zero.mpr hγ2.symm, hD_ne]
  linear_combination (-(3 : ℝ)) * (γ - 1) * y ^ (1 / (2 - γ)) * (2 - γ - ω y) * hR

private lemma farField_pointwise_bounds {γ y ρ ω dρ C_ρ ε₁ K_0 : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hε₁ : 0 < ε₁) (hy1 : 1 ≤ y) (hρ : 0 < ρ)
    (hC_ρ : 0 ≤ C_ρ) (hK_0 : 0 ≤ K_0) (hinv : RightInvariantAt γ y ρ ω dρ)
    (hρ_dec : ρ ≤ C_ρ * y ^ (-(1 / (2 - γ) + ε₁))) (hK : γ * ρ ^ (γ - 1) ≤ K_0)
    (hD1 : (1 / 2) * y ^ 2 * ω ^ 2 ≤ y ^ 2 * ω ^ 2 - γ * ρ ^ (γ - 1)) :
    (0 < omegaGapBracket γ y ρ ω ∧ 0 < omegaGapForcing γ y ρ ω ∧
      omegaGapForcing γ y ρ ω ≤ (8 * π * C_ρ / (4 - 3 * γ)) * y ^ (-1 - ε₁)) ∧
    ∀ {M₁ : ℝ}, 0 ≤ M₁ → 2 - γ - ω ≤ M₁ * y ^ (-1 / (2 - γ)) →
      omegaGapBracket γ y ρ ω ≤
        (2 * (γ - 1) * M₁ / ((2 - γ) * ((4 - 3 * γ) / 3)) +
          6 * (γ - 1) * K_0 / ((2 - γ) * ((4 - 3 * γ) / 3) ^ 2)) / y ^ 2 ∧
      (dρ = y * ρ * epH γ ρ ω / epG γ y ρ ω →
        |(dρ * y / ρ + 2 / (2 - γ)) / y| ≤
          (6 * (γ - 1) * M₁ / ((4 - 3 * γ) / 3) ^ 2 +
            8 * π * C_ρ / ((4 - 3 * γ) * ((4 - 3 * γ) / 3))) * y ^ (-1 - (1 : ℝ))) := by
  have ⟨h2g, h43, hy_p⟩ : 0 < 2 - γ ∧ 0 < 4 - 3 * γ ∧ 0 < y :=
    ⟨by linarith, by linarith, by linarith⟩
  set ω_lo := (4 - 3 * γ) / 3; set D := y ^ 2 * ω ^ 2 - γ * ρ ^ (γ - 1)
  have hω_lo : 0 < ω_lo := div_pos h43 (by norm_num)
  have hω_p : 0 < ω := lt_trans hω_lo hinv.1.1
  have hD2 : (1 / 2) * ω_lo ^ 2 * y ^ 2 ≤ D := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hω_lo.le hinv.1.1.le 2)
      (show 0 ≤ (1 / 2 : ℝ) * y ^ 2 by positivity)]
  have hD_p : 0 < D := lt_of_lt_of_le (by positivity) hD2
  have hB_pos : 0 < omegaGapBracket γ y ρ ω := add_pos
    (div_pos (mul_pos (mul_pos (mul_pos (by linarith) hy_p) hω_p) (sub_pos.mpr hinv.1.2))
      (mul_pos h2g hD_p))
    (div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hρ _))
      (mul_pos (mul_pos h2g hy_p) hD_p))
  set F_c := 4 * π * y ^ 2 * ρ * ω / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ ^ (γ - 1)
  have hF_lt : F_c ≤ 4 * π * y ^ 2 * ρ * ω / (4 - 3 * γ) := by
    dsimp [F_c]; linarith [mul_nonneg (mul_nonneg (div_nonneg zero_le_two h2g.le)
      (by linarith : 0 ≤ γ)) (Real.rpow_nonneg hρ.le (γ - 1))]
  have hFD : F_c / D ≤ 8 * π / ((4 - 3 * γ) * ω) * ρ := by
    have h1 := div_le_div₀ (by positivity) hF_lt (by positivity) hD1
    rwa [show (4 * π * y ^ 2 * ρ * ω / (4 - 3 * γ)) / ((1 / 2) * y ^ 2 * ω ^ 2) =
      8 * π / ((4 - 3 * γ) * ω) * ρ by field_simp [hy_p.ne', hω_p.ne', h43.ne']; ring] at h1
  have hr_y : ρ / y ≤ C_ρ * y ^ (-(1 / (2 - γ) + ε₁) - 1) :=
    (div_le_div_of_nonneg_right hρ_dec hy_p.le).trans_eq (by rw [mul_div_assoc, rpow_div_self hy_p])
  have hF_bd : omegaGapForcing γ y ρ ω ≤ (8 * π * C_ρ / (4 - 3 * γ)) * y ^ (-1 - ε₁) := by
    dsimp [omegaGapForcing]; rw [mul_assoc]
    have hq : (ω / y) * (F_c / D) ≤ 8 * π / (4 - 3 * γ) * (ρ / y) := by
      have h1 := mul_le_mul_of_nonneg_left hFD (div_nonneg hω_p.le hy_p.le)
      rwa [show (ω / y) * (8 * π / ((4 - 3 * γ) * ω) * ρ) =
        8 * π / (4 - 3 * γ) * (ρ / y) by field_simp [hy_p.ne', hω_p.ne', h43.ne']] at h1
    have hpow_id : y ^ (1 / (2 - γ)) * (8 * π / (4 - 3 * γ) * (C_ρ * y ^ (-(1 / (2 - γ) + ε₁) - 1)))
        = (8 * π * C_ρ / (4 - 3 * γ)) * y ^ (-1 - ε₁) := by
      rw [show y ^ (1 / (2 - γ)) * (8 * π / (4 - 3 * γ) * (C_ρ * y ^ (-(1 / (2 - γ) + ε₁) - 1))) =
        (8 * π * C_ρ / (4 - 3 * γ)) * (y ^ (1 / (2 - γ)) * y ^ (-(1 / (2 - γ) + ε₁) - 1)) by ring,
        ← Real.rpow_add hy_p, show 1 / (2 - γ) + (-(1 / (2 - γ) + ε₁) - 1) = -1 - ε₁ by ring]
    exact (mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hy_p.le _)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_y (by positivity))
        (Real.rpow_nonneg hy_p.le _)).trans_eq hpow_id)
  refine ⟨⟨hB_pos, mul_pos (mul_pos (Real.rpow_pos_of_pos hy_p _) (div_pos hω_p hy_p))
    (div_pos hinv.2.1 hD_p), hF_bd⟩, fun {M₁} hM₁ hgap ↦ ?_⟩
  have h1_lt : 1 < 1 / (2 - γ) := (one_lt_div h2g).mpr (by linarith)
  have hrpow_y2 : y ^ (-1 / (2 - γ)) / y ≤ 1 / y ^ 2 := by
    rw [rpow_div_self hy_p, show (1 : ℝ) / y ^ 2 = y ^ (-2 : ℝ) by
      rw [one_div, ← Real.rpow_natCast y 2, ← Real.rpow_neg hy_p.le]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by rw [neg_div]; linarith)
  refine ⟨?_, fun hdρ ↦ ?_⟩
  · have ht1 : ((γ - 1) * y * ω * (2 - γ - ω)) / ((2 - γ) * D) ≤
        2 * (γ - 1) * M₁ / ((2 - γ) * ω_lo) * (1 / y ^ 2) := by
      have h1 := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hgap (show 0 ≤ (γ - 1) * y * ω by positivity))
        (by positivity) (mul_le_mul_of_nonneg_left hD1 h2g.le)
      rw [show ((γ - 1) * y * ω * (M₁ * y ^ (-1 / (2 - γ)))) /
        ((2 - γ) * ((1 / 2) * y ^ 2 * ω ^ 2)) =
        2 * (γ - 1) * M₁ / ((2 - γ) * ω) * (y ^ (-1 / (2 - γ)) / y) by
        field_simp [hy_p.ne', hω_p.ne', h2g.ne']] at h1
      exact h1.trans (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (mul_pos h2g hω_lo)
        (mul_le_mul_of_nonneg_left hinv.1.1.le h2g.le)) hrpow_y2
        (div_nonneg (Real.rpow_nonneg hy_p.le _) hy_p.le) (by positivity))
    have ht2 : (3 * (γ - 1) * γ * ρ ^ (γ - 1)) / ((2 - γ) * y * D) ≤
        6 * (γ - 1) * K_0 / ((2 - γ) * ω_lo ^ 2) * (1 / y ^ 2) := by
      have hnum_le : 3 * (γ - 1) * γ * ρ ^ (γ - 1) ≤ 3 * (γ - 1) * K_0 := by
        rw [mul_assoc (3 * (γ - 1))]; exact mul_le_mul_of_nonneg_left hK (by linarith)
      have h1 := div_le_div₀ (by positivity) hnum_le
        (by positivity) (mul_le_mul_of_nonneg_left hD2 (mul_pos h2g hy_p).le)
      rw [show (3 * (γ - 1) * K_0) / ((2 - γ) * y * ((1 / 2) * ω_lo ^ 2 * y ^ 2)) =
        6 * (γ - 1) * K_0 / ((2 - γ) * ω_lo ^ 2) * (1 / y ^ 3) by
        field_simp [hy_p.ne', h2g.ne', hω_lo.ne']; ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hy_p) (by nlinarith [sq_nonneg y]))
        (by positivity))
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  · have hnum : -y ^ 2 * epH γ ρ ω + 2 / (2 - γ) * D =
        -(γ - 1) * y ^ 2 * (2 * ω / (2 - γ) + 1) * (2 - γ - ω) + F_c := by
      dsimp [F_c, D]; rw [epH_def]; field_simp [h2g.ne']; ring
    rw [show (dρ * y / ρ + 2 / (2 - γ)) / y =
      (-(γ - 1) * y ^ 2 * (2 * ω / (2 - γ) + 1) * (2 - γ - ω) + F_c) / (D * y) by
      rw [← hnum, hdρ, show epG γ y ρ ω = -D by dsimp [D]; rw [epG_def]; ring]
      field_simp [hy_p.ne', hρ.ne', hD_p.ne', h2g.ne'],
      abs_div, abs_of_pos (mul_pos hD_p hy_p)]
    have h2ω1 : 2 * ω / (2 - γ) + 1 ≤ 3 := by
      linarith [(div_lt_iff₀ h2g).mpr (by linarith [hinv.1.2] : 2 * ω < 2 * (2 - γ))]
    have hp1 : |-(γ - 1) * y ^ 2 * (2 * ω / (2 - γ) + 1) * (2 - γ - ω)| / (D * y) ≤
        6 * (γ - 1) * M₁ / ω_lo ^ 2 * y ^ (-1 - (1 : ℝ)) := by
      rw [show -(γ - 1) * y ^ 2 * (2 * ω / (2 - γ) + 1) * (2 - γ - ω) =
        -((γ - 1) * y ^ 2 * (2 * ω / (2 - γ) + 1) * (2 - γ - ω)) by ring, abs_neg,
        abs_of_pos (mul_pos (mul_pos (mul_pos (by linarith) (sq_pos_of_pos hy_p))
          (by positivity)) (sub_pos.mpr hinv.1.2))]
      have h1 := div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left h2ω1 (show 0 ≤ (γ - 1) * y ^ 2 by positivity))
          hgap (sub_nonneg.mpr hinv.1.2.le) (by positivity))
        (by positivity) (mul_le_mul_of_nonneg_right hD2 hy_p.le)
      rw [show ((γ - 1) * y ^ 2 * 3 * (M₁ * y ^ (-1 / (2 - γ)))) /
          (((1 / 2) * ω_lo ^ 2 * y ^ 2) * y) =
        6 * (γ - 1) * M₁ / ω_lo ^ 2 * (y ^ (-1 / (2 - γ)) / y) by
        field_simp [hy_p.ne', hω_lo.ne']; ring] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hrpow_y2 (by positivity)).trans_eq
        (by rw [one_div, ← Real.rpow_natCast y 2, ← Real.rpow_neg hy_p.le]; norm_num))
    have hp2 : |F_c| / (D * y) ≤ 8 * π * C_ρ / ((4 - 3 * γ) * ω_lo) * y ^ (-1 - (1 : ℝ)) := by
      rw [abs_of_pos hinv.2.1, ← div_div]
      have h1 : F_c / D / y ≤ 8 * π / ((4 - 3 * γ) * ω) * (ρ / y) :=
        (div_le_div_of_nonneg_right hFD hy_p.le).trans_eq (mul_div_assoc _ _ _)
      exact (h1.trans (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (mul_pos h43 hω_lo)
        (mul_le_mul_of_nonneg_left hinv.1.1.le h43.le)) hr_y (div_nonneg hρ.le hy_p.le)
        (by positivity))).trans ((by ring : 8 * π / ((4 - 3 * γ) * ω_lo) *
          (C_ρ * y ^ (-(1 / (2 - γ) + ε₁) - 1)) =
          8 * π * C_ρ / ((4 - 3 * γ) * ω_lo) * y ^ (-(1 / (2 - γ) + ε₁) - 1)).le.trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)) (by positivity)))
    exact ((div_le_div_of_nonneg_right (abs_add_le _ _) (mul_pos hD_p hy_p).le).trans_eq
      (add_div _ _ _)).trans ((add_le_add hp1 hp2).trans_eq (by ring))

/-- Far-field power-law asymptotics as $y \to \infty$ (`\label{lemma:asymptotics}`). -/
theorem supersonic_asymptotics_atTop {γ y_star : ℝ} {ρ ω : ℝ → ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hsol : IsEulerPoissonSolOn γ (Set.Ioi y_star) ρ ω)
    (hsup : IsSupersonicOn γ (Set.Ioi y_star) ρ ω)
    (hCρ : ContDiffOn ℝ 1 ρ (Set.Ici y_star)) (hCω : ContDiffOn ℝ 1 ω (Set.Ici y_star))
    (hρ0 : ρ y_star = sonicRho0 γ y_star) (hω0 : ω y_star = sonicOmega0 γ y_star)
    (hdρ0 : HasDerivWithinAt ρ (lphRho1 γ y_star) (Set.Ici y_star) y_star)
    (hdω0 : HasDerivWithinAt ω (lphOmega1 γ y_star) (Set.Ici y_star) y_star) :
    ∃ k₁ > 0, ∃ k₂ > 0,
      Tendsto (fun y ↦ y ^ (1 / (2 - γ)) * (2 - γ - ω y)) atTop (𝓝 k₁) ∧
      Tendsto (fun y ↦ y ^ (2 / (2 - γ)) * ρ y) atTop (𝓝 k₂) := by
  have ⟨hy_pos, h2g, h43⟩ : 0 < y_star ∧ 0 < 2 - γ ∧ 0 < 4 - 3 * γ :=
    ⟨lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hy.1, by linarith, by linarith⟩
  obtain ⟨ε₁, hε₁, hdecay_Ioo⟩ := exists_rho_deriv_strict_decay_Ioo hγ1 hγ2 hy
  have hinv_Ioi : ∀ y > y_star, RightInvariantAt γ y (ρ y) (ω y) (deriv ρ y) ∧
      deriv ρ y * y / ρ y ≤ -1 / (2 - γ) - ε₁ := fun y hy_gt ↦ by
    have hsol_b : IsEulerPoissonSolOn γ (Set.Ioo y_star (y + 1)) ρ ω := by
      rw [isEulerPoissonSolOn_def] at hsol ⊢
      refine ⟨hsol.1.mono fun z hz ↦ hz.1, hsol.2.1.mono fun z hz ↦ hz.1, fun z hz ↦ ?_⟩
      rcases hsol.2.2 z hz.1 with ⟨hz0, hρz, hGz, hdρz, hdωz⟩
      exact ⟨hz0, hρz, hGz, hdρz.mono fun t ht ↦ ht.1, hdωz.mono fun t ht ↦ ht.1⟩
    exact ⟨(trajectory_invariants_and_omega_gt hγ1 hγ2 hy (by linarith) hsol_b
        (fun z hz ↦ hsup z hz.1) (hCρ.mono fun z hz ↦ hz.1) (hCω.mono fun z hz ↦ hz.1)
        hρ0 hω0 hdρ0 hdω0 y ⟨hy_gt, by linarith⟩).1,
      hdecay_Ioo (by linarith) hsol_b (fun z hz ↦ hsup z hz.1) (hCρ.mono fun z hz ↦ hz.1)
        (hCω.mono fun z hz ↦ hz.1) hρ0 hω0 hdρ0 hdω0 y ⟨hy_gt, by linarith⟩⟩
  have hρ_pos := fun y (hy_gt : y > y_star) ↦ ((isEulerPoissonSolOn_def.mp hsol).2.2 y hy_gt).2.1
  set Y₁ := max (y_star + 1) 1; set β := 1 / (2 - γ) + ε₁
  have hY₁_gt : y_star < Y₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ⟨hY₁_pos, hβ_pos⟩ : 0 < Y₁ ∧ 0 < β := ⟨lt_trans hy_pos hY₁_gt, add_pos (by positivity) hε₁⟩
  set C_ρ := Y₁ ^ β * ρ Y₁
  have hC_ρ_pos : 0 < C_ρ := mul_pos (Real.rpow_pos_of_pos hY₁_pos _) (hρ_pos Y₁ hY₁_gt)
  have hρ_decay : ∀ y ≥ Y₁, ρ y ≤ C_ρ * y ^ (-β) ∧ ρ y ≤ ρ Y₁ := fun y hy_ge ↦ by
    have hy_gt : y_star < y := lt_of_lt_of_le hY₁_gt hy_ge
    have hy_p : 0 < y := lt_trans hy_pos hy_gt
    have hprod_le : y ^ β * ρ y ≤ C_ρ := by
      rcases eq_or_lt_of_le hy_ge with rfl | hgt
      · exact le_rfl
      · linarith [le_of_hasDerivAt_nonneg_Icc (g := fun z ↦ -(z ^ β * ρ z))
          (g' := fun z ↦ -(z ^ (β - 1) * ρ z * (β + deriv ρ z * z / ρ z))) hgt
          (fun z hz ↦ (hasDerivAt_rpow_mul_rho hsol (isOpen_Ioi.mem_nhds
            (lt_of_lt_of_le hY₁_gt hz.1)) (lt_trans hy_pos (lt_of_lt_of_le hY₁_gt hz.1))).neg)
          (fun z hz ↦ by
            have hz_gt : y_star < z := lt_of_lt_of_le hY₁_gt hz.1
            have hrz := (hinv_Ioi z hz_gt).2; rw [neg_div] at hrz
            exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (Real.rpow_nonneg (lt_trans hy_pos hz_gt).le (β - 1)) (hρ_pos z hz_gt).le)
              (by dsimp [β]; linarith)))]
    refine ⟨?_, le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hY₁_pos.le hy_ge hβ_pos.le) (hρ_pos y hy_gt).le).trans hprod_le)
      (Real.rpow_pos_of_pos hY₁_pos _)⟩
    rw [Real.rpow_neg hy_p.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy_p _)]
    linarith [mul_comm (ρ y) (y ^ β)]
  set ω_lo := (4 - 3 * γ) / 3; set K_0 := γ * (ρ Y₁) ^ (γ - 1)
  have ⟨hω_lo, hK_0_pos⟩ : 0 < ω_lo ∧ 0 < K_0 :=
    ⟨div_pos h43 (by norm_num), mul_pos (by linarith) (Real.rpow_pos_of_pos (hρ_pos Y₁ hY₁_gt) _)⟩
  set Y₀ := max Y₁ (Real.sqrt (2 * K_0 / ω_lo ^ 2) + 1)
  have hY₀_Y₁ : Y₁ ≤ Y₀ := le_max_left _ _
  have ⟨hY₀_ge1, hY₀_gt⟩ : 1 ≤ Y₀ ∧ y_star < Y₀ :=
    ⟨(le_max_right (y_star + 1) 1).trans hY₀_Y₁, lt_of_lt_of_le hY₁_gt hY₀_Y₁⟩
  have hY₀_pos : 0 < Y₀ := by linarith
  have hD_quad : ∀ y ≥ Y₀, γ * (ρ y) ^ (γ - 1) ≤ K_0 ∧
      (1 / 2) * y ^ 2 * (ω y) ^ 2 ≤ y ^ 2 * (ω y) ^ 2 - γ * (ρ y) ^ (γ - 1) := fun y hy_ge ↦ by
    have hy_gt : y_star < y := lt_of_lt_of_le hY₀_gt hy_ge
    have hK_le : γ * (ρ y) ^ (γ - 1) ≤ K_0 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hρ_pos y hy_gt).le (hρ_decay y (hY₀_Y₁.trans hy_ge)).2 (by linarith))
      (by linarith)
    have hy_sq : 2 * K_0 / ω_lo ^ 2 < y ^ 2 := by
      rw [← Real.sq_sqrt (show 0 ≤ 2 * K_0 / ω_lo ^ 2 by positivity)]
      nlinarith [Real.sqrt_nonneg (2 * K_0 / ω_lo ^ 2),
        (le_max_right Y₁ (Real.sqrt (2 * K_0 / ω_lo ^ 2) + 1)).trans hy_ge]
    have hω_sq := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hω_lo.le (hinv_Ioi y hy_gt).1.1.1.le 2) (sq_nonneg y)
    exact ⟨hK_le, by linarith [(div_lt_iff₀ (sq_pos_of_pos hω_lo)).mp hy_sq]⟩
  have hpt := fun y (hy_ge : y ≥ Y₀) ↦ farField_pointwise_bounds hγ1 hγ2 hε₁ (hY₀_ge1.trans hy_ge)
    (hρ_pos y (lt_of_lt_of_le hY₀_gt hy_ge)) hC_ρ_pos.le hK_0_pos.le
    (hinv_Ioi y (lt_of_lt_of_le hY₀_gt hy_ge)).1
    (hρ_decay y (hY₀_Y₁.trans hy_ge)).1 (hD_quad y hy_ge).1 (hD_quad y hy_ge).2
  set u₁ : ℝ → ℝ := fun z ↦ z ^ (1 / (2 - γ)) * (2 - γ - ω z)
  have hu₁_pos : ∀ y ≥ Y₀, 0 < u₁ y := fun y hy_ge ↦
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hY₀_pos hy_ge) _)
      (sub_pos.mpr (hinv_Ioi y (lt_of_lt_of_le hY₀_gt hy_ge)).1.1.2)
  set C₃ := 8 * π * C_ρ / (4 - 3 * γ); set M₁ := u₁ Y₀ + C₃ / ε₁ * Y₀ ^ (-ε₁)
  have ⟨hC₃_pos, hM₁_pos⟩ : 0 < C₃ ∧ 0 < M₁ :=
    ⟨div_pos (by positivity) h43, add_pos (hu₁_pos Y₀ le_rfl) (by positivity)⟩
  have hu₁_upper : ∀ y ≥ Y₀, u₁ y ≤ M₁ ∧ 2 - γ - ω y ≤ M₁ * y ^ (-1 / (2 - γ)) := fun y hy_ge ↦ by
    have hy_p : 0 < y := lt_of_lt_of_le hY₀_pos hy_ge
    have hsum_le : u₁ y + C₃ / ε₁ * y ^ (-ε₁) ≤ M₁ := by
      rcases eq_or_lt_of_le hy_ge with rfl | hgt
      · exact le_rfl
      · linarith [le_of_hasDerivAt_nonneg_Icc (g := fun z ↦ -(u₁ z + C₃ / ε₁ * z ^ (-ε₁)))
          (g' := fun z ↦ -(-u₁ z * omegaGapBracket γ z (ρ z) (ω z) +
            omegaGapForcing γ z (ρ z) (ω z) - C₃ * z ^ (-1 - ε₁))) hgt
          (fun z hz ↦ by
            have hz_p : 0 < z := lt_of_lt_of_le hY₀_pos hz.1
            have hd2 : HasDerivAt (fun t : ℝ ↦ C₃ / ε₁ * t ^ (-ε₁)) (-C₃ * z ^ (-1 - ε₁)) z :=
              ((Real.hasDerivAt_rpow_const (p := -ε₁) (Or.inl hz_p.ne')).const_mul
                (C₃ / ε₁)).congr_deriv
                (by rw [show -ε₁ - 1 = -1 - ε₁ by ring]; field_simp [hε₁.ne'])
            exact (((hasDerivAt_scaled_omega_gap (by linarith) hsol
              (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hY₀_gt hz.1)) hz_p).add hd2).congr_deriv
              (by ring)).neg)
          (fun z hz ↦ by
            linarith [mul_neg_of_neg_of_pos (neg_neg_of_pos (hu₁_pos z hz.1)) (hpt z hz.1).1.1,
              (hpt z hz.1).1.2.2])]
    have hu_le : u₁ y ≤ M₁ := by linarith [show 0 ≤ C₃ / ε₁ * y ^ (-ε₁) by positivity]
    refine ⟨hu_le, ?_⟩
    rw [show -1 / (2 - γ) = -(1 / (2 - γ)) by ring, Real.rpow_neg hy_p.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hy_p _)]
    dsimp [u₁] at hu_le; linarith [mul_comm (2 - γ - ω y) (y ^ (1 / (2 - γ)))]
  set C₄ := 2 * (γ - 1) * M₁ / ((2 - γ) * ω_lo) + 6 * (γ - 1) * K_0 / ((2 - γ) * ω_lo ^ 2)
  set c₁ := u₁ Y₀ * Real.exp (-C₄ * Y₀⁻¹)
  have ⟨hC₄_pos, hc₁_pos⟩ : 0 < C₄ ∧ 0 < c₁ :=
    ⟨by dsimp [C₄]; positivity, mul_pos (hu₁_pos Y₀ le_rfl) (Real.exp_pos _)⟩
  have hu₁_lower : ∀ y ≥ Y₀, c₁ ≤ u₁ y := fun y hy_ge ↦ by
    have hy_p : 0 < y := lt_of_lt_of_le hY₀_pos hy_ge
    have hg_ge : c₁ ≤ u₁ y * Real.exp (-C₄ * y⁻¹) := by
      rcases eq_or_lt_of_le hy_ge with rfl | hgt
      · exact le_rfl
      · exact le_of_hasDerivAt_nonneg_Icc (g := fun z ↦ u₁ z * Real.exp (-C₄ * z⁻¹))
          (g' := fun z ↦ (u₁ z * (C₄ / z ^ 2 - omegaGapBracket γ z (ρ z) (ω z)) +
            omegaGapForcing γ z (ρ z) (ω z)) * Real.exp (-C₄ * z⁻¹)) hgt
          (fun z hz ↦ by
            have hz_p : 0 < z := lt_of_lt_of_le hY₀_pos hz.1
            have hd1 : HasDerivAt u₁ (-u₁ z * omegaGapBracket γ z (ρ z) (ω z) +
                omegaGapForcing γ z (ρ z) (ω z)) z :=
              hasDerivAt_scaled_omega_gap (by linarith) hsol
                (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hY₀_gt hz.1)) hz_p
            have hd_e : HasDerivAt (fun t : ℝ ↦ Real.exp (-C₄ * t⁻¹))
                (Real.exp (-C₄ * z⁻¹) * (C₄ / z ^ 2)) z :=
              (((hasDerivAt_inv hz_p.ne').const_mul (-C₄)).exp).congr_deriv (by ring)
            exact (hd1.mul hd_e).congr_deriv (by ring))
          (fun z hz ↦ by
            have hB := ((hpt z hz.1).2 hM₁_pos.le (hu₁_upper z hz.1).2).1
            exact mul_nonneg (add_nonneg (mul_nonneg (hu₁_pos z hz.1).le (by linarith))
              (hpt z hz.1).1.2.1.le) (Real.exp_pos _).le)
    exact hg_ge.trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith [inv_nonneg.mpr hy_p.le]))
      (hu₁_pos y hy_ge).le).trans_eq (mul_one _))
  set ε₂ := min 1 ε₁
  obtain ⟨k₁, hk₁_tend⟩ := exists_tendsto_atTop_of_hasDerivAt_rpow_bound
    (f := u₁) (Y₀ := Y₀) (C := M₁ * C₄ + C₃) (ε := ε₂) hY₀_pos (lt_min zero_lt_one hε₁)
    (by positivity)
    (fun y hy_ge ↦ hasDerivAt_scaled_omega_gap (by linarith) hsol
      (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hY₀_gt hy_ge)) (lt_of_lt_of_le hY₀_pos hy_ge))
    (fun y hy_ge ↦ by
      have ⟨hy_ge1, hy_p⟩ : 1 ≤ y ∧ 0 < y := ⟨hY₀_ge1.trans hy_ge, lt_of_lt_of_le hY₀_pos hy_ge⟩
      have hy2_le : 1 / y ^ 2 ≤ y ^ (-1 - ε₂) := by
        rw [one_div, ← Real.rpow_natCast y 2, ← Real.rpow_neg hy_p.le]
        exact Real.rpow_le_rpow_of_exponent_le hy_ge1 (by norm_num; linarith [min_le_left 1 ε₁])
      have hB := ((hpt y hy_ge).2 hM₁_pos.le (hu₁_upper y hy_ge).2).1
      have h1 : |-u₁ y * omegaGapBracket γ y (ρ y) (ω y)| ≤ M₁ * C₄ * y ^ (-1 - ε₂) := by
        rw [abs_mul, abs_neg, abs_of_pos (hu₁_pos y hy_ge), abs_of_pos (hpt y hy_ge).1.1]
        exact ((mul_le_mul (hu₁_upper y hy_ge).1 hB (hpt y hy_ge).1.1.le hM₁_pos.le).trans_eq
          (by ring : M₁ * (C₄ / y ^ 2) = M₁ * C₄ * (1 / y ^ 2))).trans
          (mul_le_mul_of_nonneg_left hy2_le (by positivity))
      have h2 : |omegaGapForcing γ y (ρ y) (ω y)| ≤ C₃ * y ^ (-1 - ε₂) := by
        rw [abs_of_pos (hpt y hy_ge).1.2.1]
        exact (hpt y hy_ge).1.2.2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hy_ge1 (by linarith [min_le_right 1 ε₁])) hC₃_pos.le)
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring)))
  have hk₁_pos : 0 < k₁ := lt_of_lt_of_le hc₁_pos
    (ge_of_tendsto hk₁_tend (Eventually.mono (eventually_ge_atTop Y₀) hu₁_lower))
  obtain ⟨k₂, hk₂_pos, hk₂_tend⟩ := exists_pos_tendsto_atTop_of_log_deriv_bound
    (u := fun z ↦ z ^ (2 / (2 - γ)) * ρ z)
    (u' := fun y ↦ y ^ (2 / (2 - γ)) * (deriv ρ y + 2 / ((2 - γ) * y) * ρ y)) (Y₀ := Y₀)
    (C := 6 * (γ - 1) * M₁ / ω_lo ^ 2 + 8 * π * C_ρ / ((4 - 3 * γ) * ω_lo)) (ε := 1)
    hY₀_pos zero_lt_one (by positivity)
    (fun y hy_ge ↦ mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hY₀_pos hy_ge) _)
      (hρ_pos y (lt_of_lt_of_le hY₀_gt hy_ge)))
    (fun y hy_ge ↦ hasDerivAt_weighted_rho hsol
      (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hY₀_gt hy_ge)) (lt_of_lt_of_le hY₀_pos hy_ge))
    (fun y hy_ge ↦ by
      have ⟨hy_gt, hy_p⟩ : y_star < y ∧ 0 < y := ⟨lt_of_lt_of_le hY₀_gt hy_ge, by linarith⟩
      obtain ⟨hdρ_y, _⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (isOpen_Ioi.mem_nhds hy_gt)
      rw [show y ^ (2 / (2 - γ)) * (deriv ρ y + 2 / ((2 - γ) * y) * ρ y) /
        (y ^ (2 / (2 - γ)) * ρ y) = (deriv ρ y * y / ρ y + 2 / (2 - γ)) / y by
        field_simp [hy_p.ne', (hρ_pos y hy_gt).ne', (Real.rpow_pos_of_pos hy_p (2 / (2 - γ))).ne']]
      exact ((hpt y hy_ge).2 hM₁_pos.le (hu₁_upper y hy_ge).2).2
        (hdρ_y.deriv.trans (epRhoRHS_def _ _ _ _)))
  exact ⟨k₁, hk₁_pos, k₂, hk₂_pos, hk₁_tend, hk₂_tend⟩

/-- Rescaled far-field limit $y^{2/(2 - \gamma)} \rho_f(y) \to \mathrm{farFieldKappa}(\gamma)$. -/
theorem tendsto_farFieldRho_scaled_atTop {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    0 < farFieldKappa γ ∧
      Tendsto (fun y ↦ y ^ (2 / (2 - γ)) * farFieldRho γ y) atTop (𝓝 (farFieldKappa γ)) :=
  ⟨farFieldKappa_pos hγ1 hγ2, tendsto_const_nhds.congr'
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun y hy ↦ by
      dsimp only; rw [farFieldRho_def, show -2 / (2 - γ) = -(2 / (2 - γ)) by ring,
        mul_left_comm, ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero, mul_one])⟩

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness across $\gamma = \frac{7}{6}$ and $\gamma = \frac{21}{20}$. -/
theorem witness_supersonicBlowup_and_asymptotics :
    0 < supersonicAuxF (7 / 6) (sonicOmega0 (7 / 6) (friedmanSonicPoint (7 / 6)))
      (lphR1 (7 / 6) (friedmanSonicPoint (7 / 6))) ∧
    0 < supersonicAuxF (21 / 20) (sonicOmega0 (21 / 20) (friedmanSonicPoint (21 / 20)))
      (lphR1 (21 / 20) (friedmanSonicPoint (21 / 20))) ∧
    deriv (farFieldRho (7 / 6)) 1 * 1 / farFieldRho (7 / 6) 1 =
      lphR1 (7 / 6) (farFieldSonicPoint (7 / 6)) ∧
    0 < scaledSupersonicS (7 / 6) (friedmanSonicPoint (7 / 6) + 1)
      friedmanRho (friedmanOmega (7 / 6)) ∧
    Tendsto (fun y ↦ y ^ (2 / (2 - (7 / 6 : ℝ))) * farFieldRho (7 / 6) y)
      atTop (𝓝 (farFieldKappa (7 / 6))) :=
  ⟨supersonicAuxF_sonic_pos (by norm_num) (by norm_num)
      ⟨(farFieldSonicPoint_lt_friedmanSonicPoint (by norm_num) (by norm_num)).le, le_rfl⟩,
    supersonicAuxF_sonic_pos (by norm_num) (by norm_num)
      ⟨(farFieldSonicPoint_lt_friedmanSonicPoint (by norm_num) (by norm_num)).le, le_rfl⟩,
    (deriv_farFieldRho_ratio_eq (by norm_num) (by norm_num) zero_lt_one).2,
    (scaledSupersonicS_pos_iff_epG_neg (by norm_num)
      (by linarith [friedmanSonicPoint_pos (γ := 7 / 6) (by norm_num) (by norm_num)])
      friedmanRho_pos.le).mpr
      (witness_friedman_supersonic_not_subsonic.1 (friedmanSonicPoint (7 / 6) + 1)
        (show friedmanSonicPoint (7 / 6) < friedmanSonicPoint (7 / 6) + 1 by linarith)),
    (tendsto_farFieldRho_scaled_atTop (by norm_num) (by norm_num)).2⟩

end Papers.arxiv_2107_12056
