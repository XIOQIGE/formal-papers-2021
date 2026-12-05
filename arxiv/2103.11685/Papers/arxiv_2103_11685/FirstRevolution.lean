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

public import Papers.arxiv_2103_11685.EllipticComparison
public import Papers.arxiv_2103_11685.FirstRevolutionPrufer
public import Papers.arxiv_2103_11685.Revolutions

import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Repaired Proposition 2.1: First-Revolution Smoothness in Quadrant III and General Initial Data

This module formalizes the repaired relativistic ellipse condition `ellipticRepairedCond0` and the
repaired Proposition 2.1 establishing classical $C^2$ smoothness through at least
one full revolution of every characteristic trajectory in the oscillatory regime $0 \le \nu < 2$ for
Olga S. Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the relativistic model of
cold collisional plasma* (`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.ellipticRepairedCond0`: sharp Quadrant III relativistic condition
  $\beta^2 + 2\alpha - 1 + (K_-^{-1} - 1)\alpha^2 < 0$, reducing to `\eqref{cond0}` at $K_- = 1$.
* `Papers.arxiv_2103_11685.repaired_prop2_1`: for $0 \le \nu < 2$ and Quadrant III $C^2$ initial
  data satisfying `ellipticRepairedCond0`, proves `charJacobian > 0` on $[0, 2\pi / \sqrt{1 -
  \nu^2 / 4})$, existence of classical $C^2$ solutions on $[0, 2\pi / \sqrt{1 - \nu^2 / 4})$ and
  $[0, 2\pi)$, and existence of a full-revolution return time $\theta_{\mathrm{rev}} \ge 2\pi /
  \sqrt{1 - \nu^2 / 4} \ge 2\pi$ along each characteristic.
* `Papers.arxiv_2103_11685.repaired_prop2_1_general`: general initial-sign variant (allowing
  Quadrant IV starts) under the stronger hypothesis $\sqrt{\beta^2 + \alpha^2 / K_-} / K_- < 1 -
  \alpha$.

## Source correspondence

* Section 3.1 (repaired Proposition 2.1):
  - `Papers.arxiv_2103_11685.ellipticRepairedCond0`
  - `Papers.arxiv_2103_11685.repaired_prop2_1`
  - `Papers.arxiv_2103_11685.repaired_prop2_1_general`

## Formalization Notes

See `Papers.arxiv_2103_11685.FirstRevolutionCounterexamples` for counterexamples showing why
`\eqref{cond0}` must be strengthened to `ellipticRepairedCond0` when $K_- < 1$ ($\nu = 0$ and
$\nu > 0$ non-simple-wave perturbations) and why literal `F_+ \ne 0` / `\psi_+ \ne 0` is broken,
and see `Papers.arxiv_2103_11685.BlowupCriterionCounterexamples` for counterexamples to literal
Proposition 2.2 (`\label{utv2.2}`, `\eqref{cond_bl}`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2103_11685

/-! ### Repaired Quadrant III relativistic ellipse condition -/

/-- Repaired relativistic condition replacing `\eqref{cond0}` for Quadrant III initial data:
$\beta^2 + 2\alpha - 1 + (K_-^{-1} - 1)\alpha^2 < 0$, equivalent to $\beta^2 + \alpha^2/K_- <
(1 - \alpha)^2$ when $1 - \alpha > 0$ and reducing identically to `\eqref{cond0}` when $K_- = 1$. -/
def ellipticRepairedCond0 (Km α β : ℝ) : Prop :=
  β ^ 2 + 2 * α - 1 + (Km⁻¹ - 1) * α ^ 2 < 0

theorem ellipticRepairedCond0_def :
    ellipticRepairedCond0 = fun Km α β ↦ β ^ 2 + 2 * α - 1 + (Km⁻¹ - 1) * α ^ 2 < 0 := by rfl

@[simp, grind =]
theorem ellipticRepairedCond0_iff (Km α β : ℝ) :
    ellipticRepairedCond0 Km α β ↔ β ^ 2 + 2 * α - 1 + (Km⁻¹ - 1) * α ^ 2 < 0 := by rfl

theorem ellipticRepairedCond0_one (α β : ℝ) :
    ellipticRepairedCond0 1 α β ↔ ellipseCond α β := by
  simp [ellipticRepairedCond0_iff, ellipseCond_iff]

theorem ellipticRepairedCond0_iff_lt_one_sub_sq {Km : ℝ} (_hKm : 0 < Km) (α β : ℝ) :
    ellipticRepairedCond0 Km α β ↔ β ^ 2 + α ^ 2 / Km < (1 - α) ^ 2 := by
  rw [ellipticRepairedCond0_iff, div_eq_mul_inv]
  constructor <;> intro h <;> linarith

/-! ### Repaired Proposition 2.1 -/

/-- **Repaired Proposition 2.1 (Quadrant III sharp relativistic condition):** for $0 \le \nu < 2$
and $C^2$ initial data starting in Quadrant III ($E_0'(\rho_0) \ge 0$, $1 - E_0'(\rho_0) > 0$, and
either $P_0'(\rho_0) < 0$ or $P_0'(\rho_0) = 0 \land E_0'(\rho_0) > 0$) satisfying
`ellipticRepairedCond0 (curvatureLower (P₀ ρ₀) (E₀ ρ₀)) (deriv E₀ ρ₀) (deriv P₀ ρ₀)` for all
$\rho_0 \in \mathbb{R}$:
1. $J(\rho_0, \theta) > 0$ on $[0, 2\pi / \sqrt{1 - \nu^2 / 4})$ for every $\rho_0 \in \mathbb{R}$;
2. classical $C^2$ Eulerian plasma solutions exist on both $\mathbb{R} \times [0, 2\pi /
   \sqrt{1 - \nu^2 / 4})$ and $\mathbb{R} \times [0, 2\pi)$; and
3. along every characteristic $\rho_0$, there is a genuine full-revolution return time
   $\theta_{\mathrm{rev}} \ge 2\pi / \sqrt{1 - \nu^2 / 4} \ge 2\pi$ at which $(\widetilde{P},
   \widetilde{E})$ returns to its initial ray with positive scaling while $J(\rho_0, \theta) > 0$
   throughout $[0, \theta_{\mathrm{rev}}]$. -/
theorem repaired_prop2_1 {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (hα_nn : ∀ ρ₀, 0 ≤ deriv E₀ ρ₀)
    (h1α : ∀ ρ₀, 0 < 1 - deriv E₀ ρ₀)
    (hQ3 : ∀ ρ₀, deriv P₀ ρ₀ < 0 ∨ (deriv P₀ ρ₀ = 0 ∧ 0 < deriv E₀ ρ₀))
    (hcond : ∀ ρ₀, ellipticRepairedCond0 (curvatureLower (P₀ ρ₀) (E₀ ρ₀))
      (deriv E₀ ρ₀) (deriv P₀ ρ₀)) :
    (∀ ρ₀, ∀ θ ∈ Ico 0 (2 * Real.pi / √(1 - ν ^ 2 / 4)), 0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν P₀ E₀ (Ico 0 (2 * Real.pi / √(1 - ν ^ 2 / 4))) P E) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν P₀ E₀ (Ico 0 (2 * Real.pi)) P E) ∧
    (∀ ρ₀, ∃ θrev ≥ 2 * Real.pi / √(1 - ν ^ 2 / 4),
      2 * Real.pi ≤ θrev ∧
      (∀ θ ∈ Icc 0 θrev, 0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
      ∃ c > 0, charPTilde ν P₀ E₀ ρ₀ θrev = c * deriv P₀ ρ₀ ∧
        charETilde ν P₀ E₀ ρ₀ θrev = c * deriv E₀ ρ₀) := by
  let ω := √(1 - ν ^ 2 / 4)
  have hω_pos : 0 < ω := Real.sqrt_pos.2 (by nlinarith)
  have hω_sq : ω ^ 2 = 1 - ν ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hT_pos : 0 < 2 * Real.pi / ω := div_pos (by positivity) hω_pos
  have hpi_le : 2 * Real.pi ≤ 2 * Real.pi / ω := by
    have hhalf := pi_le_dampedHalfTurnTime hν0 hν2
    rw [dampedHalfTurnTime_apply] at hhalf
    linarith [show 2 * Real.pi / ω = 2 * (Real.pi / ω) by ring]
  have hchar : ∀ ρ₀, (∀ θ ∈ Ico 0 (2 * Real.pi / ω), 0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
      ∃ θrev ≥ 2 * Real.pi / ω, 2 * Real.pi ≤ θrev ∧
      (∀ θ ∈ Icc 0 θrev, 0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
      ∃ c > 0, charPTilde ν P₀ E₀ ρ₀ θrev = c * deriv P₀ ρ₀ ∧
        charETilde ν P₀ E₀ ρ₀ θrev = c * deriv E₀ ρ₀ := by
    intro ρ₀
    let α := deriv E₀ ρ₀
    let β := deriv P₀ ρ₀
    let Km := curvatureLower (P₀ ρ₀) (E₀ ρ₀)
    have hKm_pos : 0 < Km := curvatureLower_pos _ _
    have hKm_le1 : Km ≤ 1 := curvatureLower_le_one _ _
    have h1α_pos : 0 < 1 - α := h1α ρ₀
    have hα_n : 0 ≤ α := hα_nn ρ₀
    have hR_lt : √(β ^ 2 + α ^ 2 / Km) < 1 - α :=
      (Real.sqrt_lt' h1α_pos).2 ((ellipticRepairedCond0_iff_lt_one_sub_sq hKm_pos α β).1 (hcond ρ₀))
    let Pt := charPTilde ν P₀ E₀ ρ₀
    let Et := charETilde ν P₀ E₀ ρ₀
    let J := charJacobian ν P₀ E₀ ρ₀
    have hJ_eq : ∀ t, J t = 1 - α + Et t := fun t ↦
      charJacobian_eq_one_sub_deriv_add_charETilde (hP₀.of_le one_le_two)
        (hE₀.of_le one_le_two) ρ₀ t
    let y₁ : ℝ → ℝ := fun t ↦ Real.exp (ν * t / 2) * Pt t
    let y₂ : ℝ → ℝ := fun t ↦ -Real.exp (ν * t / 2) * (Et t + (ν / 2) * Pt t)
    have hy1_0 : y₁ 0 = β := by
      dsimp [y₁, Pt]; rw [mul_zero, zero_div, Real.exp_zero, one_mul, charPTilde_zero]
    have hy2_0 : y₂ 0 = -(α + (ν / 2) * β) := by
      dsimp [y₂, Et, Pt]; rw [mul_zero, zero_div, Real.exp_zero, charETilde_zero, charPTilde_zero]
      ring
    let q : ℝ → ℝ := fun t ↦ relCurvature (charP ν P₀ E₀ ρ₀ t) - ν ^ 2 / 4
    have hq_cont : Continuous q :=
      (contDiff_relCurvature.continuous.comp (continuous_iff_continuousAt.2 fun t ↦
        (hasDerivAt_charP ν P₀ E₀ ρ₀ t).continuousAt)).sub continuous_const
    have hy_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ (1 : ℝ)) q y₁ y₂ univ := by
      rw [ODE.isSturmLiouvilleSolOn_iff]
      intro t _
      obtain ⟨hPt, hEt⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ t
      have hlin : (fun s ↦ ν * s / 2) = fun s ↦ (ν / 2) * s := funext fun s ↦ by ring
      have hexp : HasDerivAt (fun s ↦ Real.exp (ν * s / 2))
          ((ν / 2) * Real.exp (ν * t / 2)) t := by
        have hl : HasDerivAt (fun s ↦ ν * s / 2) (ν / 2) t := by
          rw [hlin]; simpa using (hasDerivAt_id t).const_mul (ν / 2)
        exact hl.exp.congr_deriv (by ring)
      refine ⟨zero_lt_one, ?_, ?_⟩
      · rw [div_one]; exact (hexp.mul hPt).hasDerivWithinAt.congr_deriv (by dsimp [y₂]; ring)
      · have hsum : HasDerivAt (fun s ↦ Et s + (ν / 2) * Pt s)
            (relCurvature (charP ν P₀ E₀ ρ₀ t) * Pt t + (ν / 2) * (-Et t - ν * Pt t)) t :=
          hEt.add (hPt.const_mul (ν / 2))
        exact (hexp.neg.mul hsum).hasDerivWithinAt.congr_deriv (by
          simp only [Pi.neg_apply]; dsimp [q, y₁]; ring)
    have h0_nz : y₁ 0 ^ 2 + y₂ 0 ^ 2 ≠ 0 := by
      intro hz
      have hy1_z : β = 0 := by rw [hy1_0] at hz; nlinarith [sq_nonneg (y₂ 0)]
      have hy2_z : y₂ 0 = 0 := by nlinarith [sq_nonneg (y₁ 0)]
      rw [hy2_0, hy1_z] at hy2_z
      rcases hQ3 ρ₀ with hβ | ⟨_, hαp⟩ <;> linarith
    let R₀ := √(y₁ 0 ^ 2 + y₂ 0 ^ 2)
    have hR₀_pos : 0 < R₀ := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) h0_nz.symm)
    obtain ⟨φ₀', hφ₀'_icc, hsin0', hcos0'⟩ := exists_angle_unit (show (y₁ 0 / R₀) ^ 2 +
        (y₂ 0 / R₀) ^ 2 = 1 by
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_pos hR₀_pos 2).ne']
      exact (Real.sq_sqrt (by positivity)).symm)
    let φ₀ := if φ₀' = Real.pi then -Real.pi else φ₀'
    have hφ₀_icc : φ₀ ∈ Icc (-Real.pi) Real.pi := by
      dsimp [φ₀]
      split_ifs
      · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
      · exact hφ₀'_icc
    have hsin0 : Real.sin φ₀ = y₁ 0 / R₀ := by
      dsimp [φ₀]
      split_ifs with hpi
      · simpa [hpi] using hsin0'
      · exact hsin0'
    have hcos0 : Real.cos φ₀ = y₂ 0 / R₀ := by
      dsimp [φ₀]
      split_ifs with hpi
      · simpa [hpi] using hcos0'
      · exact hcos0'
    have hφ₀_ico : φ₀ ∈ Ico (-Real.pi) 0 := by
      have hsin_le : Real.sin φ₀ ≤ 0 := by
        rw [hsin0]; refine div_nonpos_of_nonpos_of_nonneg ?_ hR₀_pos.le
        rw [hy1_0]
        rcases hQ3 ρ₀ with hβ | ⟨hβ0, _⟩ <;> linarith
      rcases eq_or_lt_of_le hsin_le with hs0 | hs_neg
      · have hβ0 : β = 0 := by
          have : y₁ 0 = 0 := by
            have := congrArg (R₀ * ·) hs0; rw [hsin0, mul_div_cancel₀ _ hR₀_pos.ne'] at this
            simpa using this
          linarith [this, hy1_0]
        have hαp : 0 < α := by rcases hQ3 ρ₀ with hβ | ⟨_, hαp⟩ <;> [linarith; exact hαp]
        have hcos_neg : Real.cos φ₀ < 0 := by
          rw [hcos0]; refine div_neg_of_neg_of_pos ?_ hR₀_pos
          rw [hy2_0, hβ0]; linarith
        have hφ_neg_pi : φ₀ = -Real.pi := by
          rcases Real.sin_eq_zero_iff.1 hs0 with ⟨m, hm⟩
          have hm_bounds : m = -1 ∨ m = 0 ∨ m = 1 := by
            have h1 : (-1 : ℝ) ≤ m :=
              le_of_mul_le_mul_right (by nlinarith [Real.pi_pos, hφ₀_icc.1, hm]) Real.pi_pos
            have h2 : (m : ℝ) ≤ 1 :=
              le_of_mul_le_mul_right (by nlinarith [Real.pi_pos, hφ₀_icc.2, hm]) Real.pi_pos
            have : -1 ≤ m ∧ m ≤ 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            omega
          rcases hm_bounds with rfl | rfl | rfl
          · simp at hm; linarith
          · have hφ0 : φ₀ = 0 := by simpa using hm.symm
            rw [hφ0, Real.cos_zero] at hcos_neg; linarith
          · have hφ1 : φ₀ = Real.pi := by simpa using hm.symm
            dsimp [φ₀] at hφ1
            split_ifs at hφ1 with hpi
            · linarith [Real.pi_pos]
            · exact absurd hφ1 hpi
        rw [hφ_neg_pi]; exact ⟨le_rfl, neg_lt_zero.2 Real.pi_pos⟩
      · have hφ_lt0 : φ₀ < 0 := by
          by_contra h0le; push Not at h0le
          exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi h0le hφ₀_icc.2) (not_le.2 hs_neg)
        exact ⟨hφ₀_icc.1, hφ_lt0⟩
    have hinit_cond : Real.cos φ₀ + (ν / 2) * Real.sin φ₀ ≤ 0 := by
      rw [hcos0, hsin0]
      have hy : y₂ 0 + (ν / 2) * y₁ 0 = -α := by rw [hy2_0, hy1_0]; ring
      rw [← mul_div_assoc, ← add_div, hy]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hR₀_pos.le
    have hsqrt_0 : √(y₁ 0 ^ 2 + y₂ 0 ^ 2) = R₀ := rfl
    have hex_pruf : ∃ r Φ : ℝ → ℝ, ODE.IsPruferSolOn (fun _ ↦ (1 : ℝ)) q r Φ univ ∧
        Φ 0 = φ₀ ∧ (∀ t, y₁ t = r t * Real.sin (Φ t) ∧ y₂ t = r t * Real.cos (Φ t)) :=
      ⟨_, _, prufer_lift_of_sl hq_cont hy_sl h0_nz φ₀ (hsqrt_0 ▸ hsin0) (hsqrt_0 ▸ hcos0)⟩
    obtain ⟨r, Φ, hpruf, hΦ0, hrep⟩ := hex_pruf
    have hΦ_cont : Continuous Φ := continuousOn_univ.1 hpruf.continuousOn_phase
    have hΦ_der : ∀ t, HasDerivAt Φ (Real.cos (Φ t) ^ 2 + q t * Real.sin (Φ t) ^ 2) t := fun t ↦ by
      simpa [div_one] using (hpruf.hasDerivWithinAt_phase (mem_univ t)).hasDerivAt univ_mem
    have hr_pos : ∀ t, 0 < r t := fun t ↦ hpruf.pos_radius (mem_univ t)
    have hex_prufPlus : ∃ rPlus PhiPlus : ℝ → ℝ,
        ODE.IsPruferSolOn (fun _ ↦ (1 : ℝ)) (fun _ ↦ ω ^ 2) rPlus PhiPlus univ ∧
        PhiPlus 0 = φ₀ ∧
        (∀ t ∈ Ico 0 (2 * Real.pi / ω), PhiPlus t < φ₀ + 2 * Real.pi) :=
      ⟨_, _, constant_prufer_period hω_pos h0_nz φ₀ (hsqrt_0 ▸ hsin0) (hsqrt_0 ▸ hcos0)⟩
    obtain ⟨rPlus, PhiPlus, hprufPlus, hPhiPlus0, hPhiPlus_lt⟩ := hex_prufPlus
    have hPhi_le_PhiPlus : ∀ t ≥ 0, Φ t ≤ PhiPlus t := fun t ht ↦ by
      refine ODE.IsPruferSolOn.phase_le continuousOn_const continuousOn_const
        (fun _ _ ↦ le_rfl) (fun s _ ↦ ?_) (hpruf.mono (subset_univ _))
        (hprufPlus.mono (subset_univ _)) (by rw [hΦ0, hPhiPlus0]) t ⟨ht, le_rfl⟩
      dsimp [q]; rw [hω_sq]; linarith [relCurvature_char_le_one ν P₀ E₀ ρ₀ s]
    have hΦ_phase_deriv_pi : ∀ t, Real.sin (Φ t) = 0 → 0 < deriv Φ t := fun t hs ↦ by
      have hd := hΦ_der t
      have hsc := Real.sin_sq_add_cos_sq (Φ t)
      rw [hs] at hsc
      have hc : Real.cos (Φ t) ^ 2 = 1 := by linarith
      rw [hd.deriv, hs, hc]; norm_num
    have hΦ_ge_mπ : ∀ {t : ℝ} (m : ℤ) {s : ℝ},
        t ≤ s → (m : ℝ) * Real.pi ≤ Φ t → (m : ℝ) * Real.pi ≤ Φ s := by
      intro t m s hts htm
      by_contra hlt; push Not at hlt
      let S := {x ∈ Icc t s | (m : ℝ) * Real.pi ≤ Φ x}
      have hS_ne : S.Nonempty := ⟨t, left_mem_Icc.2 hts, htm⟩
      have hS_bdd : BddAbove S := ⟨s, fun _ h ↦ h.1.2⟩
      let x₀ := sSup S
      have hx₀_mem : x₀ ∈ S := (IsClosed.csSup_mem (by
        have heq : S = Icc t s ∩ Φ ⁻¹' Ici ((m : ℝ) * Real.pi) := by ext y; simp [S]
        rw [heq]; exact hΦ_cont.continuousOn.preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici) hS_ne hS_bdd)
      have hx₀_lt : x₀ < s := lt_of_le_of_ne hx₀_mem.1.2 fun h ↦ by linarith [h ▸ hx₀_mem.2]
      have hx₀_eq : Φ x₀ = (m : ℝ) * Real.pi := by
        by_contra hne
        have hgt : (m : ℝ) * Real.pi < Φ x₀ := lt_of_le_of_ne hx₀_mem.2 (Ne.symm hne)
        obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1
          (hΦ_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hgt))
        let x₁ := min s (x₀ + δ / 2)
        have hx₁_gt : x₀ < x₁ := lt_min hx₀_lt (by linarith)
        have hΦ₁ : (m : ℝ) * Real.pi < Φ x₁ := hδp (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx₁_gt.le)]
          linarith [min_le_right s (x₀ + δ / 2)])
        exact (le_csSup hS_bdd ⟨⟨hx₀_mem.1.1.trans hx₁_gt.le, min_le_left _ _⟩, hΦ₁.le⟩).not_gt
          hx₁_gt
      have hder_pos : 0 < deriv Φ x₀ := hΦ_phase_deriv_pi x₀ (by rw [hx₀_eq, Real.sin_int_mul_pi])
      have hdΦ : HasDerivAt Φ (deriv Φ x₀) x₀ := by
        have h' := hΦ_der x₀; rwa [← h'.deriv] at h'
      have hsub : Ioi x₀ ⊆ {x₀}ᶜ := fun _ h ↦ h.ne'
      have hslope : Tendsto (fun x ↦ (Φ x - Φ x₀) / (x - x₀)) (𝓝[>] x₀) (𝓝 (deriv Φ x₀)) :=
        ((hasDerivAt_iff_tendsto_slope.1 hdΦ).mono_left (nhdsWithin_mono x₀ hsub)).congr fun x ↦ by
          simp [slope_def_field]
      obtain ⟨x₁, hx₁_sl, hx₁_mem⟩ :=
        ((hslope.eventually (isOpen_Ioi.mem_nhds hder_pos)).and (Ioo_mem_nhdsGT hx₀_lt)).exists
      have hx₁_Φ : (m : ℝ) * Real.pi < Φ x₁ := by
        have := mul_pos hx₁_sl (sub_pos.2 hx₁_mem.1)
        rw [div_mul_cancel₀ _ (sub_pos.2 hx₁_mem.1).ne', hx₀_eq] at this
        linarith
      exact (le_csSup hS_bdd ⟨⟨hx₀_mem.1.1.trans hx₁_mem.1.le, hx₁_mem.2.le⟩, hx₁_Φ.le⟩).not_gt
        hx₁_mem.1
    have hΦ_ge_negpi : ∀ t ≥ 0, -Real.pi ≤ Φ t := fun t ht ↦ by
      have := hΦ_ge_mπ (-1) ht (by
        rw [hΦ0]; simp only [Int.cast_neg, Int.cast_one, neg_one_mul]; exact hφ₀_ico.1)
      simpa using this
    have hΦ_bound_J : ∀ t ≥ 0, Φ t ≤ φ₀ + 2 * Real.pi → 0 < J t := by
      intro t ht hΦ_top
      have hPt_eq : ∀ s, Pt s = Real.exp (-(ν * s / 2)) * r s * Real.sin (Φ s) := fun s ↦ by
        have h1 := (hrep s).1
        dsimp [y₁] at h1
        have := congrArg (Real.exp (-(ν * s / 2)) * ·) h1
        rw [← mul_assoc, ← Real.exp_add] at this
        simpa [mul_assoc] using this
      have hEt_eq : ∀ s, Et s = -Real.exp (-(ν * s / 2)) * r s *
          (Real.cos (Φ s) + (ν / 2) * Real.sin (Φ s)) := fun s ↦ by
        have h1 := (hrep s).1; have h2 := (hrep s).2
        have heq : Et s = -Real.exp (-(ν * s / 2)) * (y₂ s + (ν / 2) * y₁ s) := by
          dsimp [y₁, y₂]
          calc Et s = Real.exp (-(ν * s / 2)) * (Real.exp (ν * s / 2) * Et s) := by
                rw [← mul_assoc, ← Real.exp_add]; simp
            _ = _ := by ring
        rw [heq, h1, h2]; ring
      rcases le_or_gt Real.pi (Φ t) with hgeπ | hltπ
      · have hle0 := cos_add_nu_half_sin_nonpos_of_mem_Icc hν0 hφ₀_ico hinit_cond ⟨hgeπ, hΦ_top⟩
        have hEt_nn : 0 ≤ Et t := by
          rw [hEt_eq t]
          have hr_nn : 0 ≤ Real.exp (-(ν * t / 2)) * r t :=
            mul_nonneg (Real.exp_pos _).le (hr_pos t).le
          have : -Real.exp (-(ν * t / 2)) * r t *
              (Real.cos (Φ t) + ν / 2 * Real.sin (Φ t)) =
              (Real.exp (-(ν * t / 2)) * r t) * (-(Real.cos (Φ t) + ν / 2 * Real.sin (Φ t))) := by
            ring
          rw [this]
          exact mul_nonneg hr_nn (neg_nonneg.2 hle0)
        rw [hJ_eq]; linarith
      · let S0 := {s ∈ Icc 0 t | Φ s ≤ 0}
        have hS0_ne : S0.Nonempty := ⟨0, left_mem_Icc.2 ht, by rw [hΦ0]; exact hφ₀_ico.2.le⟩
        have hS0_bdd : BddAbove S0 := ⟨t, fun _ h ↦ h.1.2⟩
        let t₁ := sSup S0
        have ht₁_mem : t₁ ∈ S0 := IsClosed.csSup_mem (by
          have heq : S0 = Icc 0 t ∩ Φ ⁻¹' Iic 0 := by ext y; simp [S0]
          rw [heq]; exact hΦ_cont.continuousOn.preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Iic) hS0_ne hS0_bdd
        have hKm_curv : ∀ s ∈ Icc 0 t, Km ≤ relCurvature (charP ν P₀ E₀ ρ₀ s) := fun s hs ↦
          curvatureLower_le_relCurvature_char hν0 P₀ E₀ ρ₀ hs.1
        have hstep1 : ∀ s ∈ Icc 0 t₁, -(√(β ^ 2 + α ^ 2 / Km)) ≤ Et s := by
          have hPt_le : ∀ s ∈ Icc 0 t₁, Pt s ≤ 0 := fun s hs ↦ by
            have hΦs_neg : Φ s ≤ 0 := by
              by_contra hpos; push Not at hpos
              have hge := hΦ_ge_mπ 0 hs.2 (by simpa using hpos.le)
              simp only [Int.cast_zero, zero_mul] at hge
              have h0_le : Φ t₁ = 0 := le_antisymm ht₁_mem.2 hge
              have hd_pos : 0 < deriv Φ t₁ := hΦ_phase_deriv_pi t₁ (by rw [h0_le, Real.sin_zero])
              have hdΦ : HasDerivAt Φ (deriv Φ t₁) t₁ := by
                have h' := hΦ_der t₁; rwa [← h'.deriv] at h'
              have hsub : Iio t₁ ⊆ {t₁}ᶜ := fun _ h ↦ h.ne
              have hslope : Tendsto (fun x ↦ (Φ x - Φ t₁) / (x - t₁)) (𝓝[<] t₁)
                  (𝓝 (deriv Φ t₁)) :=
                ((hasDerivAt_iff_tendsto_slope.1 hdΦ).mono_left
                  (nhdsWithin_mono t₁ hsub)).congr fun x ↦ by simp [slope_def_field]
              have hst : s < t₁ := lt_of_le_of_ne hs.2 fun h ↦ by linarith [h ▸ ht₁_mem.2]
              obtain ⟨x, hx_sl, hx_mem⟩ :=
                ((hslope.eventually (isOpen_Ioi.mem_nhds hd_pos)).and (Ioo_mem_nhdsLT hst)).exists
              have hx_neg : Φ x < 0 := by
                have := mul_neg_of_pos_of_neg hx_sl (sub_neg.2 hx_mem.2)
                rwa [div_mul_cancel₀ _ (sub_neg.2 hx_mem.2).ne, h0_le, sub_zero] at this
              have hge0 := hΦ_ge_mπ 0 hx_mem.1.le (by simpa using hpos.le)
              simp only [Int.cast_zero, zero_mul] at hge0
              linarith
            rw [hPt_eq s]
            have hr_nn : 0 ≤ Real.exp (-(ν * s / 2)) * r s :=
              mul_nonneg (Real.exp_pos _).le (hr_pos s).le
            have hsn : 0 ≤ Real.sin (-Φ s) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 hΦs_neg)
                (by linarith [hΦ_ge_negpi s hs.1])
            rw [Real.sin_neg, neg_nonneg] at hsn
            exact mul_nonpos_of_nonneg_of_nonpos hr_nn hsn
          intro s hs
          by_cases hEt_nn : 0 ≤ Et s
          · exact (neg_nonpos.2 (Real.sqrt_nonneg _)).trans hEt_nn
          · push Not at hEt_nn
            let SE := {x ∈ Icc 0 s | 0 ≤ Et x}
            have hSE_ne : SE.Nonempty := ⟨0, left_mem_Icc.2 hs.1, by simpa [Et] using hα_n⟩
            have hSE_bdd : BddAbove SE := ⟨s, fun _ h ↦ h.1.2⟩
            let s₀ := sSup SE
            have hs₀_mem : s₀ ∈ SE := IsClosed.csSup_mem (by
              have heq : SE = Icc 0 s ∩ Et ⁻¹' Ici 0 := by ext y; simp [SE]
              rw [heq]; exact ((continuous_iff_continuousAt.2 fun x ↦
                (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ x).2.continuousAt
                ).continuousOn).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) hSE_ne
                hSE_bdd
            have hs₀_lt : s₀ < s := lt_of_le_of_ne hs₀_mem.1.2 fun h ↦ by linarith [h ▸ hs₀_mem.2]
            have hEt_s0 : Et s₀ = 0 := by
              by_contra hne
              have hpos : 0 < Et s₀ := lt_of_le_of_ne hs₀_mem.2 (Ne.symm hne)
              have hcont := (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ s₀).2.continuousAt
              obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1
                (hcont.eventually (isOpen_Ioi.mem_nhds hpos))
              let x₁ := min s (s₀ + δ / 2)
              have hx₁_gt : s₀ < x₁ := lt_min hs₀_lt (by linarith)
              have hx₁_E : 0 < Et x₁ := hδp (by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx₁_gt.le)]
                linarith [min_le_right s (s₀ + δ / 2)])
              exact (le_csSup hSE_bdd
                ⟨⟨hs₀_mem.1.1.trans hx₁_gt.le, min_le_left _ _⟩, hx₁_E.le⟩).not_gt hx₁_gt
            have hE_neg_on : ∀ x ∈ Icc s₀ s, Et x ≤ 0 := fun x hx ↦ by
              rcases eq_or_lt_of_le hx.1 with rfl | hgt
              · exact hEt_s0.le
              · by_contra hpos; push Not at hpos
                exact (le_csSup hSE_bdd ⟨⟨hs₀_mem.1.1.trans hx.1, hx.2⟩, hpos.le⟩).not_gt hgt
            have hE_nn_on : ∀ x ∈ Icc 0 s₀, 0 ≤ Et x := fun x hx ↦ by
              by_contra hneg; push Not at hneg
              have hanti_E : AntitoneOn Et (Icc 0 s) := antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
                (fun y _ ↦ (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ y
                  ).2.continuousAt.continuousWithinAt)
                (fun y _ ↦ (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ y
                  ).2.differentiableAt.differentiableWithinAt)
                fun y hy ↦ by
                  have hy_icc := interior_subset hy
                  rw [(hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ y).2.deriv]
                  exact mul_nonpos_of_nonneg_of_nonpos (relCurvature_pos _).le
                    (hPt_le y ⟨hy_icc.1, hy_icc.2.trans hs.2⟩)
              linarith [hanti_E ⟨hx.1, hx.2.trans hs₀_lt.le⟩ ⟨hs₀_mem.1.1, hs₀_lt.le⟩ hx.2]
            have hq3_step := (quadrant_energy_step_firstRev hν0 hKm_pos hP₀ hE₀ hs₀_mem.1.1
              (fun x hx ↦ hKm_curv x
                ⟨hx.1, hx.2.trans (hs₀_mem.1.2.trans (hs.2.trans ht₁_mem.1.2))⟩)).1
              (fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg
                (hPt_le x ⟨hx.1, hx.2.trans (hs₀_mem.1.2.trans hs.2)⟩) (hE_nn_on x hx))
            have hq4_step := (quadrant_energy_step_firstRev hν0 hKm_pos hP₀ hE₀ hs₀_lt.le
              (fun x hx ↦ hKm_curv x
                ⟨hs₀_mem.1.1.trans hx.1, hx.2.trans (hs.2.trans ht₁_mem.1.2)⟩)).2
              (fun x hx ↦ mul_nonneg_of_nonpos_of_nonpos
                (hPt_le x ⟨hs₀_mem.1.1.trans hx.1, hx.2.trans hs.2⟩) (hE_neg_on x hx))
            have hPs0_sq : Pt s₀ ^ 2 ≤ β ^ 2 + α ^ 2 / Km := by
              change Km * Pt s₀ ^ 2 + Et s₀ ^ 2 ≤ Km * Pt 0 ^ 2 + Et 0 ^ 2 at hq3_step
              rw [hEt_s0] at hq3_step
              simp only [Pt, Et, charPTilde_zero, charETilde_zero] at hq3_step
              have h1 : Km * Pt s₀ ^ 2 ≤ Km * (β ^ 2 + α ^ 2 / Km) := by
                calc Km * Pt s₀ ^ 2 = Km * Pt s₀ ^ 2 + 0 ^ 2 := by ring
                  _ ≤ Km * β ^ 2 + α ^ 2 := hq3_step
                  _ = Km * (β ^ 2 + α ^ 2 / Km) := by field_simp [hKm_pos.ne']
              exact le_of_mul_le_mul_left h1 hKm_pos
            have hEt_sq : Et s ^ 2 ≤ (√(β ^ 2 + α ^ 2 / Km)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]
              change Pt s ^ 2 + Et s ^ 2 ≤ Pt s₀ ^ 2 + Et s₀ ^ 2 at hq4_step
              rw [hEt_s0] at hq4_step
              linarith only [hq4_step, hPs0_sq, sq_nonneg (Pt s)]
            exact (abs_le.1 (le_of_sq_le_sq
              (by simpa [sq_abs] using hEt_sq) (Real.sqrt_nonneg _))).1
        rcases eq_or_lt_of_le ht₁_mem.1.2 with ht₁_eq | ht₁_lt
        · rw [hJ_eq]; linarith only [hstep1 t ⟨ht, ht₁_eq.ge⟩, hR_lt]
        · have hΦ_pos_after : ∀ s ∈ Ioc t₁ t, 0 < Φ s := fun s hs ↦ by
            by_contra hle; push Not at hle
            exact (le_csSup hS0_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩).not_gt hs.1
          have hPt_nn_after : ∀ s ∈ Icc t₁ t, 0 ≤ Pt s := fun s hs ↦ by
            have hΦs_mem : Φ s ∈ Icc 0 Real.pi := by
              constructor
              · rcases eq_or_lt_of_le hs.1 with rfl | hgt
                · by_contra hneg; push Not at hneg
                  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1
                    (hΦ_cont.continuousAt.eventually (isOpen_Iio.mem_nhds hneg))
                  let x₁ := min t (t₁ + δ / 2)
                  have hx₁_gt : t₁ < x₁ := lt_min ht₁_lt (by linarith only [hδ])
                  have hΦ₁ : Φ x₁ < 0 := hδp (by
                    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx₁_gt.le)]
                    linarith only [hδ, min_le_right t (t₁ + δ / 2)])
                  exact (le_csSup hS0_bdd
                    ⟨⟨ht₁_mem.1.1.trans hx₁_gt.le, min_le_left _ _⟩, hΦ₁.le⟩).not_gt hx₁_gt
                · exact (hΦ_pos_after s ⟨hgt, hs.2⟩).le
              · by_contra hgt; push Not at hgt
                have hge := hΦ_ge_mπ 1 hs.2 (by simpa using hgt.le)
                simp only [Int.cast_one, one_mul] at hge
                linarith only [hge, hltπ]
            rw [hPt_eq s]
            exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hr_pos s).le)
              (Real.sin_nonneg_of_nonneg_of_le_pi hΦs_mem.1 hΦs_mem.2)
          have hmono_E : MonotoneOn Et (Icc t₁ t) := monotoneOn_of_deriv_nonneg (convex_Icc t₁ t)
            (fun y _ ↦ (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ y
              ).2.continuousAt.continuousWithinAt)
            (fun y _ ↦ (hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ y
              ).2.differentiableAt.differentiableWithinAt)
            fun y hy ↦ by
              rw [(hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ y).2.deriv]
              exact mul_nonneg (relCurvature_pos _).le (hPt_nn_after y (interior_subset hy))
          have hEt_t1 := hstep1 t₁ (right_mem_Icc.2 ht₁_mem.1.1)
          have hEt_t :=
            hEt_t1.trans (hmono_E (left_mem_Icc.2 ht₁_lt.le) (right_mem_Icc.2 ht₁_lt.le) ht₁_lt.le)
          rw [hJ_eq]; linarith only [hR_lt, hEt_t]
    have h1_res : ∀ θ ∈ Ico 0 (2 * Real.pi / ω), 0 < J θ := fun θ hθ ↦
      hΦ_bound_J θ hθ.1 ((hPhi_le_PhiPlus θ hθ.1).trans (hPhiPlus_lt θ hθ).le)
    have hΦ_tendsto : Tendsto Φ atTop atTop := by
      rcases eq_or_lt_of_le hν0 with rfl | hν_pos
      · have hder_ge : ∀ t ≥ 0, Km ≤ deriv Φ t := fun t ht ↦ by
          have hd := hΦ_der t
          rw [hd.deriv]
          have hq_ge : Km ≤ q t := by
            dsimp [q]
            have hcurv := curvatureLower_le_relCurvature_char le_rfl P₀ E₀ ρ₀ ht
            linarith only [hcurv]
          nlinarith only [Real.sin_sq_add_cos_sq (Φ t), sq_nonneg (Real.cos (Φ t)),
            sq_nonneg (Real.sin (Φ t)), hKm_le1, hq_ge]
        have hlin : ∀ t ≥ 0, Φ 0 + Km * t ≤ Φ t := fun t ht ↦ by
          have hm := (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv
            hΦ_cont.continuousOn
            (fun s _ ↦ (hΦ_der s).differentiableAt.differentiableWithinAt)
            (fun s hs ↦ hder_ge s (interior_subset hs).1)
            0 (left_mem_Icc.2 ht) t (right_mem_Icc.2 ht) ht
          linarith only [hm]
        exact tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono hlin)
          (Filter.Tendsto.add_atTop tendsto_const_nhds (tendsto_id.const_mul_atTop hKm_pos))
      · let Γ := charEnergy (P₀ ρ₀) (E₀ ρ₀) / 2
        have hΓ : 1 ≤ Γ := by dsimp [Γ]; linarith only [two_le_charEnergy (P₀ ρ₀) (E₀ ρ₀)]
        have hEn : charEnergy (P₀ ρ₀) (E₀ ρ₀) ≤ 2 * Γ := by dsimp [Γ]; linarith
        let c := min (ν / (4 * Γ)) (1 / (4 * ν * Γ))
        have hc_pos : 0 < c :=
          lt_min (div_pos hν_pos (by positivity)) (div_pos zero_lt_one (by positivity))
        have hdecay : ∀ t ≥ 0, charP ν P₀ E₀ ρ₀ t ^ 2 ≤
            4 * Γ * (P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2) * Real.exp (-(c / 2 * t)) := fun t ht ↦ by
          have hbd := charPE_exp_decay_of_pos hν_pos hΓ P₀ E₀ ρ₀ hEn t ht
          linarith only [hbd, sq_nonneg (charE ν P₀ E₀ ρ₀ t)]
        have hexp0 : Tendsto (fun t ↦ 4 * Γ * (P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2) *
            Real.exp (-(c / 2 * t))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t ↦ Real.exp (-(c / 2 * t))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (by
              simpa [neg_mul] using
                tendsto_id.const_mul_atTop_of_neg (by linarith only [hc_pos] : -(c / 2) < 0))
          simpa using h1.const_mul (4 * Γ * (P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2))
        have hP_tend : Tendsto (charP ν P₀ E₀ ρ₀) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
            (g := fun t ↦ √(4 * Γ * (P₀ ρ₀ ^ 2 + E₀ ρ₀ ^ 2) * Real.exp (-(c / 2 * t))))
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((eventually_ge_atTop 0).mono fun t ht ↦ by
              rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (hdecay t ht))
            (by
              have hrt := (Real.continuous_sqrt.tendsto 0).comp hexp0
              rw [Real.sqrt_zero] at hrt
              exact hrt))
        have hq_lim : Tendsto q atTop (𝓝 (1 - ν ^ 2 / 4)) := by
          have := (contDiff_relCurvature.continuous.continuousAt.tendsto.comp hP_tend).sub_const
            (ν ^ 2 / 4)
          simpa [q] using this
        obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hq_lim.eventually (isOpen_Ioi.mem_nhds
          (by nlinarith only [hν0, hν2] : (1 - ν ^ 2 / 4) / 2 < 1 - ν ^ 2 / 4)))
        let κ := min 1 ((1 - ν ^ 2 / 4) / 2)
        have hκ_pos : 0 < κ := lt_min zero_lt_one (by nlinarith only [hν0, hν2])
        let T1 := max T₀ 0
        have hder_ge : ∀ t ≥ T1, κ ≤ deriv Φ t := fun t ht ↦ by
          have hd := hΦ_der t
          rw [hd.deriv]
          have hq_ge : κ ≤ q t := (min_le_right _ _).trans (hT₀ t ((le_max_left T₀ 0).trans ht)).le
          nlinarith only [Real.sin_sq_add_cos_sq (Φ t), sq_nonneg (Real.cos (Φ t)),
            sq_nonneg (Real.sin (Φ t)), min_le_left (1 : ℝ) ((1 - ν ^ 2 / 4) / 2), hq_ge]
        have hlin : ∀ t ≥ T1, Φ T1 + κ * (t - T1) ≤ Φ t := fun t ht ↦ by
          have hm := (convex_Icc T1 t).mul_sub_le_image_sub_of_le_deriv
            hΦ_cont.continuousOn
            (fun s _ ↦ (hΦ_der s).differentiableAt.differentiableWithinAt)
            (fun s hs ↦ hder_ge s (interior_subset hs).1)
            T1 (left_mem_Icc.2 ht) t (right_mem_Icc.2 ht) ht
          linarith only [hm]
        exact tendsto_atTop_mono' atTop ((eventually_ge_atTop T1).mono hlin)
          (Filter.Tendsto.add_atTop tendsto_const_nhds
            (by
              simpa only [sub_eq_add_neg] using
                (Filter.tendsto_atTop_add_const_right atTop (-T1)
                  (fun _ (h : _ ∈ _) ↦ h)).const_mul_atTop hκ_pos))
    obtain ⟨T_hi, hT_hi⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
      (hΦ_tendsto.eventually (eventually_ge_atTop (φ₀ + 2 * Real.pi))))
    obtain ⟨hT_hi0, hT_hi_Φ⟩ := hT_hi T_hi le_rfl
    have hex_rev : ∃ θrev ≥ 2 * Real.pi / ω, 2 * Real.pi ≤ θrev ∧
        (∀ θ ∈ Icc 0 θrev, 0 < J θ) ∧
        ∃ c > 0, Pt θrev = c * β ∧ Et θrev = c * α := by
      let Srev := {t ∈ Icc 0 T_hi | φ₀ + 2 * Real.pi ≤ Φ t}
      have hSrev_ne : Srev.Nonempty := ⟨T_hi, right_mem_Icc.2 hT_hi0, hT_hi_Φ⟩
      have hSrev_bdd : BddBelow Srev := ⟨0, fun _ h ↦ h.1.1⟩
      let θrev := sInf Srev
      have hθrev_mem : θrev ∈ Srev := IsClosed.csInf_mem (by
        have heq : Srev = Icc 0 T_hi ∩ Φ ⁻¹' Ici (φ₀ + 2 * Real.pi) := by ext y; simp [Srev]
        rw [heq]; exact hΦ_cont.continuousOn.preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici) hSrev_ne hSrev_bdd
      have hθrev_eq : Φ θrev = φ₀ + 2 * Real.pi := by
        refine le_antisymm ?_ hθrev_mem.2
        by_contra hlt; push Not at hlt
        have hθ_gt0 : 0 < θrev := lt_of_le_of_ne hθrev_mem.1.1 fun h ↦ by
          linarith only [h ▸ hθrev_mem.2, hΦ0, Real.pi_pos]
        obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1
          (hΦ_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hlt))
        let x₁ := max 0 (θrev - δ / 2)
        have hx₁_lt : x₁ < θrev := max_lt hθ_gt0 (by linarith only [hδ])
        have hΦ₁ : φ₀ + 2 * Real.pi < Φ x₁ := hδp (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx₁_lt.le)]
          linarith only [hδ, le_max_right 0 (θrev - δ / 2)])
        exact (csInf_le hSrev_bdd ⟨⟨le_max_left _ _, hx₁_lt.le.trans hθrev_mem.1.2⟩,
          hΦ₁.le⟩).not_gt hx₁_lt
      have hθrev_ge : 2 * Real.pi / ω ≤ θrev := by
        by_contra hlt; push Not at hlt
        have h1 := (hPhi_le_PhiPlus θrev hθrev_mem.1.1).trans_lt
          (hPhiPlus_lt θrev ⟨hθrev_mem.1.1, hlt⟩)
        linarith only [h1, hθrev_eq]
      have hJ_icc : ∀ θ ∈ Icc 0 θrev, 0 < J θ := fun θ hθ ↦ by
        rcases eq_or_lt_of_le hθ.2 with rfl | hlt
        · exact hΦ_bound_J θrev hθrev_mem.1.1 hθrev_eq.le
        · have hle : Φ θ ≤ φ₀ + 2 * Real.pi := by
            by_contra hgt; push Not at hgt
            exact (csInf_le hSrev_bdd ⟨⟨hθ.1, hθ.2.trans hθrev_mem.1.2⟩, hgt.le⟩).not_gt hlt
          exact hΦ_bound_J θ hθ.1 hle
      let c := Real.exp (-(ν * θrev / 2)) * r θrev / R₀
      have hc_pos : 0 < c := div_pos (mul_pos (Real.exp_pos _) (hr_pos θrev)) hR₀_pos
      have hPt_eq : Pt θrev = c * β := by
        have h1 := (hrep θrev).1
        rw [hθrev_eq, Real.sin_add_two_pi, hsin0, hy1_0] at h1
        have h1' : Real.exp (ν * θrev / 2) * Pt θrev = r θrev * (β / R₀) := h1
        have hmul := congrArg (Real.exp (-(ν * θrev / 2)) * ·) h1'
        rw [← mul_assoc, ← Real.exp_add] at hmul
        have hex : Real.exp (-(ν * θrev / 2) + ν * θrev / 2) = 1 := by
          rw [neg_add_cancel, Real.exp_zero]
        rw [hex, one_mul] at hmul
        rw [hmul]; dsimp only [c]; ring
      have hEt_eq : Et θrev = c * α := by
        have h1 := (hrep θrev).1; have h2 := (hrep θrev).2
        rw [hθrev_eq, Real.sin_add_two_pi, hsin0, hy1_0] at h1
        rw [hθrev_eq, Real.cos_add_two_pi, hcos0, hy2_0] at h2
        have h1' : Real.exp (ν * θrev / 2) * Pt θrev = r θrev * (β / R₀) := h1
        have h2' : -Real.exp (ν * θrev / 2) * (Et θrev + ν / 2 * Pt θrev) =
            r θrev * (-(α + ν / 2 * β) / R₀) := h2
        have h2'' : Real.exp (ν * θrev / 2) * Et θrev = r θrev * (α / R₀) := by
          linear_combination -h2' - (ν / 2) * h1'
        have hmul := congrArg (Real.exp (-(ν * θrev / 2)) * ·) h2''
        rw [← mul_assoc, ← Real.exp_add] at hmul
        have hex : Real.exp (-(ν * θrev / 2) + ν * θrev / 2) = 1 := by
          rw [neg_add_cancel, Real.exp_zero]
        rw [hex, one_mul] at hmul
        rw [hmul]; dsimp only [c]; ring
      exact ⟨θrev, hθrev_ge, hpi_le.trans hθrev_ge, hJ_icc, c, hc_pos, hPt_eq, hEt_eq⟩
    exact ⟨h1_res, hex_rev⟩
  have hJ_all : ∀ ρ₀, ∀ θ ∈ Ico 0 (2 * Real.pi / ω), 0 < charJacobian ν P₀ E₀ ρ₀ θ :=
    fun ρ₀ ↦ (hchar ρ₀).1
  obtain ⟨P₁, E₁, hsol₁, -⟩ :=
    exists_classicalPlasmaSolution_Ico_of_charJacobian_pos hP₀ hE₀ hT_pos hJ_all
  exact ⟨hJ_all, ⟨P₁, E₁, hsol₁⟩,
    ⟨P₁, E₁, hsol₁.mono (left_mem_Ico.2 (by positivity)) (Ico_subset_Ico_right hpi_le)⟩,
    fun ρ₀ ↦ (hchar ρ₀).2⟩

/-- **Repaired Proposition 2.1 (general initial-sign variant):** for arbitrary $\alpha \in
\mathbb{R}$ (allowing Quadrant IV starts $\alpha < 0, \beta < 0$), replacing `\eqref{cond0}` by
$\sqrt{\beta^2 + \alpha^2 / K_-} / K_- < 1 - \alpha$ guarantees classical $C^2$ smoothness on
$\mathbb{R} \times [0, 2\pi / \sqrt{1 - \nu^2 / 4})$ and $\mathbb{R} \times [0, 2\pi)$. -/
theorem repaired_prop2_1_general {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (h1α : ∀ ρ₀, 0 < 1 - deriv E₀ ρ₀)
    (hbnd : ∀ ρ₀, √(deriv P₀ ρ₀ ^ 2 + deriv E₀ ρ₀ ^ 2 / curvatureLower (P₀ ρ₀) (E₀ ρ₀)) /
      curvatureLower (P₀ ρ₀) (E₀ ρ₀) < 1 - deriv E₀ ρ₀) :
    (∀ ρ₀, ∀ θ ∈ Ico 0 (2 * Real.pi / √(1 - ν ^ 2 / 4)), 0 < charJacobian ν P₀ E₀ ρ₀ θ) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν P₀ E₀ (Ico 0 (2 * Real.pi / √(1 - ν ^ 2 / 4))) P E) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν P₀ E₀ (Ico 0 (2 * Real.pi)) P E) := by
  have hbnd' : ∀ ρ₀, √(deriv P₀ ρ₀ ^ 2 + deriv E₀ ρ₀ ^ 2 / curvatureLower (P₀ ρ₀) (E₀ ρ₀)) /
      curvatureLower (P₀ ρ₀) (E₀ ρ₀) ^ 1 < 1 - deriv E₀ ρ₀ := by
    simpa only [pow_one] using hbnd
  simpa only [Nat.cast_one, mul_one] using
    exists_classicalPlasmaSolution_of_multi_revolution hν0 hν2 hP₀ hE₀ 1 le_rfl h1α hbnd'

end Papers.arxiv_2103_11685

end

end
