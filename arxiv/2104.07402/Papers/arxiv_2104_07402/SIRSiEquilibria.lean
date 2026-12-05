module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cristiane M. Batistela, Diego P. F. Correa,
Átila M Bueno, and José R. C. Piqueira, "SIRSi-Vaccine dynamical model for Covid-19 pandemic",
arXiv:2104.07402 (v1), https://arxiv.org/abs/2104.07402. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07402.Models
public import Papers.arxiv_2104_07402.StabilityBridges
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# SIRSi Equilibria, Linearization, and Local Stability (`arXiv:2104.07402v1`, Section 3.1)

This module formalizes Section 3.1 of Cristiane M. Batistela, Diego P. F. Correa, Átila M Bueno,
and José R. C. Piqueira, *SIRSi-Vaccine dynamical model for Covid-19 pandemic*
(`arXiv:2104.07402v1`), establishing the complete equilibrium classification, exact Fréchet
Jacobian, disease-free stability ($R_0 < 1$), instability ($R_0 > 1$), and critical-threshold
simplex Lyapunov stability ($R_0 = 1$), together with the cubic Routh–Hurwitz criterion and
nonlinear local asymptotic and exponential stability of the endemic equilibrium ($R_0 > 1$) for
`Papers.arxiv_2104_07402.sirsiReducedField` (`ω = 0`).

## Main declarations

- **Equilibria & threshold characterizations**:
  `Papers.arxiv_2104_07402.sirsiDiseaseFree`, `Papers.arxiv_2104_07402.sirsiVarphi`,
  `Papers.arxiv_2104_07402.sirsiEndemic`,
  `Papers.arxiv_2104_07402.sirsiReducedField_sirsiDiseaseFree`,
  `Papers.arxiv_2104_07402.sirsiDiseaseFree_mem_sirsiReducedSimplex`,
  `Papers.arxiv_2104_07402.sirsiRecoveredCoord_sirsiDiseaseFree`,
  `Papers.arxiv_2104_07402.sirsiReducedField_sirsiEndemic`,
  `Papers.arxiv_2104_07402.sirsiReducedField_eq_zero_iff`,
  `Papers.arxiv_2104_07402.sirsiRecoveredCoord_sirsiEndemic`,
  `Papers.arxiv_2104_07402.sirsiVarphi_pos_iff`,
  `Papers.arxiv_2104_07402.sirsiVarphi_nonneg_iff`,
  `Papers.arxiv_2104_07402.sirsiEndemic_mem_sirsiReducedSimplex_iff`,
  `Papers.arxiv_2104_07402.sirsiEndemic_mem_sirsiReducedSimplex_and_pos_iff`,
  `Papers.arxiv_2104_07402.sirsiEndemic_eq_sirsiDiseaseFree_iff`.
- **Jacobian & Fréchet derivative**:
  `Papers.arxiv_2104_07402.sirsiJacobian`,
  `Papers.arxiv_2104_07402.hasFDerivAt_sirsiReducedField`,
  `Papers.arxiv_2104_07402.fderiv_sirsiReducedField`.
- **Disease-free stability, instability & critical boundary**:
  `Papers.arxiv_2104_07402.sirsiDiseaseFreeEig1`,
  `Papers.arxiv_2104_07402.sirsiDiseaseFreeEig2`,
  `Papers.arxiv_2104_07402.sirsiDiseaseFreeEig3`,
  `Papers.arxiv_2104_07402.charpoly_sirsiJacobian_sirsiDiseaseFree`,
  `Papers.arxiv_2104_07402.isHurwitzStable_sirsiJacobian_sirsiDiseaseFree_iff`,
  `Papers.arxiv_2104_07402.isHurwitzStable_sirsiJacobian_sirsiDiseaseFree_iff_R0_lt_one`,
  `Papers.arxiv_2104_07402.isLocallyAsymptoticallyStable_sirsiDiseaseFree`,
  `Papers.arxiv_2104_07402.not_isLyapunovStable_sirsiDiseaseFree_of_one_lt_R0`,
  `Papers.arxiv_2104_07402.isLyapunovStableOn_sirsiDiseaseFree_of_R0_eq_one`.
- **Endemic Routh–Hurwitz analysis & local asymptotic stability**:
  `Papers.arxiv_2104_07402.sirsiEndemicCharA1`,
  `Papers.arxiv_2104_07402.sirsiEndemicCharA2`,
  `Papers.arxiv_2104_07402.sirsiEndemicCharA3`,
  `Papers.arxiv_2104_07402.charpoly_sirsiJacobian_sirsiEndemic`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthB1`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthC1`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthC2`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthC3`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthC4`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthB1_eq`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthC1_pos`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthC2_pos`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthC3_pos`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthC4_pos`,
  `Papers.arxiv_2104_07402.sirsiEndemicCharA1_pos`,
  `Papers.arxiv_2104_07402.sirsiEndemicCharA2_pos`,
  `Papers.arxiv_2104_07402.sirsiEndemicCharA3_pos`,
  `Papers.arxiv_2104_07402.sirsiEndemicRouthB1_pos`,
  `Papers.arxiv_2104_07402.isHurwitzStable_sirsiJacobian_sirsiEndemic_of_varphi_pos`,
  `Papers.arxiv_2104_07402.isHurwitzStable_sirsiJacobian_sirsiEndemic`,
  `Papers.arxiv_2104_07402.isHurwitzStable_sirsiJacobian_sirsiEndemic_iff`,
  `Papers.arxiv_2104_07402.isLocallyAsymptoticallyStable_sirsiEndemic_of_varphi_pos`,
  `Papers.arxiv_2104_07402.isLocallyAsymptoticallyStable_sirsiEndemic`,
  `Papers.arxiv_2104_07402.sirsiEquilibria_three_regimes_witness`.

## Source correspondence

- Section 3.1 (``, `arXiv:2104.07402v1` lines 480–644):
  - ``: `Papers.arxiv_2104_07402.sirsiDiseaseFree`,
    `Papers.arxiv_2104_07402.sirsiReducedField_sirsiDiseaseFree`,
    `Papers.arxiv_2104_07402.sirsiDiseaseFree_mem_sirsiReducedSimplex`.
  - ``, ``: `Papers.arxiv_2104_07402.sirsiVarphi`,
    `Papers.arxiv_2104_07402.sirsiEndemic`,
    `Papers.arxiv_2104_07402.sirsiReducedField_sirsiEndemic`,
    `Papers.arxiv_2104_07402.sirsiReducedField_eq_zero_iff`,
    `Papers.arxiv_2104_07402.sirsiRecoveredCoord_sirsiEndemic`,
    `Papers.arxiv_2104_07402.sirsiVarphi_pos_iff`,
    `Papers.arxiv_2104_07402.sirsiEndemic_mem_sirsiReducedSimplex_iff`,
    `Papers.arxiv_2104_07402.sirsiEndemic_mem_sirsiReducedSimplex_and_pos_iff`,
    `Papers.arxiv_2104_07402.sirsiEndemic_eq_sirsiDiseaseFree_iff`.
  - ``: `Papers.arxiv_2104_07402.sirsiJacobian`,
    `Papers.arxiv_2104_07402.hasFDerivAt_sirsiReducedField`,
    `Papers.arxiv_2104_07402.fderiv_sirsiReducedField`.
  - ``, ``:
    `Papers.arxiv_2104_07402.sirsiDiseaseFreeEig1`,
    `Papers.arxiv_2104_07402.sirsiDiseaseFreeEig2`,
    `Papers.arxiv_2104_07402.sirsiDiseaseFreeEig3`,
    `Papers.arxiv_2104_07402.charpoly_sirsiJacobian_sirsiDiseaseFree`,
    `Papers.arxiv_2104_07402.isHurwitzStable_sirsiJacobian_sirsiDiseaseFree_iff`,
    `Papers.arxiv_2104_07402.isHurwitzStable_sirsiJacobian_sirsiDiseaseFree_iff_R0_lt_one`,
    `Papers.arxiv_2104_07402.isLocallyAsymptoticallyStable_sirsiDiseaseFree`,
    `Papers.arxiv_2104_07402.not_isLyapunovStable_sirsiDiseaseFree_of_one_lt_R0`,
    `Papers.arxiv_2104_07402.isLyapunovStableOn_sirsiDiseaseFree_of_R0_eq_one`.
  - ``, ``:
    `Papers.arxiv_2104_07402.sirsiEndemicCharA1`,
    `Papers.arxiv_2104_07402.sirsiEndemicCharA2`,
    `Papers.arxiv_2104_07402.sirsiEndemicCharA3`,
    `Papers.arxiv_2104_07402.charpoly_sirsiJacobian_sirsiEndemic`,
    `Papers.arxiv_2104_07402.sirsiEndemicCharA1_pos`,
    `Papers.arxiv_2104_07402.sirsiEndemicCharA2_pos`,
    `Papers.arxiv_2104_07402.sirsiEndemicCharA3_pos`.
  - ``, ``:
    `Papers.arxiv_2104_07402.sirsiEndemicRouthB1`,
    `Papers.arxiv_2104_07402.sirsiEndemicRouthC1`,
    `Papers.arxiv_2104_07402.sirsiEndemicRouthC2`,
    `Papers.arxiv_2104_07402.sirsiEndemicRouthC3`,
    `Papers.arxiv_2104_07402.sirsiEndemicRouthC4`,
    `Papers.arxiv_2104_07402.sirsiEndemicRouthB1_eq`,
    `Papers.arxiv_2104_07402.sirsiEndemicRouthB1_pos`,
    `Papers.arxiv_2104_07402.isHurwitzStable_sirsiJacobian_sirsiEndemic_of_varphi_pos`,
    `Papers.arxiv_2104_07402.isHurwitzStable_sirsiJacobian_sirsiEndemic`,
    `Papers.arxiv_2104_07402.isHurwitzStable_sirsiJacobian_sirsiEndemic_iff`,
    `Papers.arxiv_2104_07402.isLocallyAsymptoticallyStable_sirsiEndemic_of_varphi_pos`,
    `Papers.arxiv_2104_07402.isLocallyAsymptoticallyStable_sirsiEndemic`.

## Formalization notes

None in Section 3.1 (on line 642 of `arXiv:2104.07402v1`, the endemic equilibrium $P_{e1}$ is
typographically written as `$P_{3}$`; all formulas in Eqs. ``–``
hold verbatim).
-/

public section

namespace Papers.arxiv_2104_07402

open ODE Filter Matrix Metric Polynomial Set Topology

private lemma sirsi_abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ :=
  Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i

private lemma sirsi_hasDerivWithinAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (i : Fin n) :
    HasDerivWithinAt (fun τ ↦ x τ i) (v i) s t := by
  change HasDerivWithinAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ x)
    (EuclideanSpace.proj (𝕜 := ℝ) i v) s t
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hx

/-! ## 1. Disease-Free and Endemic Equilibria -/

section Equilibria

/-- Disease-free equilibrium `P_{df1} = (1, 0, 0)` of the reduced SIRSi model (`ω = 0`). -/
def sirsiDiseaseFree : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
theorem sirsiDiseaseFree_def : sirsiDiseaseFree = WithLp.toLp 2 ![1, 0, 0] := by rfl
@[simp, grind =] theorem sirsiDiseaseFree_apply_zero : sirsiDiseaseFree 0 = 1 := by rfl
@[simp, grind =] theorem sirsiDiseaseFree_apply_one : sirsiDiseaseFree 1 = 0 := by rfl
@[simp, grind =] theorem sirsiDiseaseFree_apply_two : sirsiDiseaseFree 2 = 0 := by rfl

/-- Auxiliary endemic equilibrium factor
`φ = (γ + μ) * (α * (1 - θ) - (β₁ + β₂ + μ)) /
  (α * (1 - θ) * ((β₁ + β₂ + μ) * (β₃ + μ) + (β₂ + β₃ + μ) * γ))`
of the reduced SIRSi model. -/
noncomputable def sirsiVarphi (μ γ α θ β₁ β₂ β₃ : ℝ) : ℝ :=
  (γ + μ) * (α * (1 - θ) - (β₁ + β₂ + μ)) /
    (α * (1 - θ) * ((β₁ + β₂ + μ) * (β₃ + μ) + (β₂ + β₃ + μ) * γ))
theorem sirsiVarphi_def (μ γ α θ β₁ β₂ β₃ : ℝ) :
    sirsiVarphi μ γ α θ β₁ β₂ β₃ = (γ + μ) * (α * (1 - θ) - (β₁ + β₂ + μ)) /
      (α * (1 - θ) * ((β₁ + β₂ + μ) * (β₃ + μ) + (β₂ + β₃ + μ) * γ)) := by rfl

/-- Endemic equilibrium
`P_{e1} = ((β₁ + β₂ + μ) / (α * (1 - θ)), (β₃ + μ) * φ, β₂ * φ)` of the reduced SIRSi model,
where `φ = Papers.arxiv_2104_07402.sirsiVarphi μ γ α θ β₁ β₂ β₃`. -/
noncomputable def sirsiEndemic (μ γ α θ β₁ β₂ β₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(β₁ + β₂ + μ) / (α * (1 - θ)), (β₃ + μ) * sirsiVarphi μ γ α θ β₁ β₂ β₃,
    β₂ * sirsiVarphi μ γ α θ β₁ β₂ β₃]
theorem sirsiEndemic_def (μ γ α θ β₁ β₂ β₃ : ℝ) :
    sirsiEndemic μ γ α θ β₁ β₂ β₃ = WithLp.toLp 2 ![(β₁ + β₂ + μ) / (α * (1 - θ)),
      (β₃ + μ) * sirsiVarphi μ γ α θ β₁ β₂ β₃, β₂ * sirsiVarphi μ γ α θ β₁ β₂ β₃] := by rfl
@[simp, grind =] theorem sirsiEndemic_apply_zero (μ γ α θ β₁ β₂ β₃ : ℝ) :
    sirsiEndemic μ γ α θ β₁ β₂ β₃ 0 = (β₁ + β₂ + μ) / (α * (1 - θ)) := by rfl
@[simp, grind =] theorem sirsiEndemic_apply_one (μ γ α θ β₁ β₂ β₃ : ℝ) :
    sirsiEndemic μ γ α θ β₁ β₂ β₃ 1 = (β₃ + μ) * sirsiVarphi μ γ α θ β₁ β₂ β₃ := by rfl
@[simp, grind =] theorem sirsiEndemic_apply_two (μ γ α θ β₁ β₂ β₃ : ℝ) :
    sirsiEndemic μ γ α θ β₁ β₂ β₃ 2 = β₂ * sirsiVarphi μ γ α θ β₁ β₂ β₃ := by rfl

/-- `Papers.arxiv_2104_07402.sirsiDiseaseFree` is an equilibrium of
`Papers.arxiv_2104_07402.sirsiReducedField` for all parameters. -/
@[simp, grind =] theorem sirsiReducedField_sirsiDiseaseFree (μ γ α θ β₁ β₂ β₃ : ℝ) :
    sirsiReducedField μ γ α θ β₁ β₂ β₃ sirsiDiseaseFree = 0 := by ext j; fin_cases j <;> simp
/-- `Papers.arxiv_2104_07402.sirsiDiseaseFree` lies in
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem sirsiDiseaseFree_mem_sirsiReducedSimplex : sirsiDiseaseFree ∈ sirsiReducedSimplex := by simp
/-- The recovered fraction `Papers.arxiv_2104_07402.sirsiRecoveredCoord` vanishes at
`Papers.arxiv_2104_07402.sirsiDiseaseFree`. -/
@[grind =] theorem sirsiRecoveredCoord_sirsiDiseaseFree :
    sirsiRecoveredCoord sirsiDiseaseFree = 0 := by simp

/-- `Papers.arxiv_2104_07402.sirsiEndemic` is an equilibrium of
`Papers.arxiv_2104_07402.sirsiReducedField` whenever `α * (1 - θ) ≠ 0` and
`(β₁ + β₂ + μ) * (β₃ + μ) + (β₂ + β₃ + μ) * γ ≠ 0`. -/
theorem sirsiReducedField_sirsiEndemic {μ γ α θ β₁ β₂ β₃ : ℝ} (hαθ : α * (1 - θ) ≠ 0)
    (hden : (β₁ + β₂ + μ) * (β₃ + μ) + (β₂ + β₃ + μ) * γ ≠ 0) :
    sirsiReducedField μ γ α θ β₁ β₂ β₃ (sirsiEndemic μ γ α θ β₁ β₂ β₃) = 0 := by
  ext j; fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, sirsiReducedField_apply_zero, sirsiEndemic_apply_zero,
      sirsiEndemic_apply_one, sirsiEndemic_apply_two, PiLp.zero_apply, sirsiVarphi_def]
    set A := α * (1 - θ); set D := (β₁ + β₂ + μ) * (β₃ + μ) + (β₂ + β₃ + μ) * γ
    field_simp [hαθ, hden]; dsimp only [A, D]; ring
  · simp only [Fin.mk_one, Fin.isValue, sirsiReducedField_apply_one, sirsiEndemic_apply_zero,
      sirsiEndemic_apply_one, PiLp.zero_apply]
    set A := α * (1 - θ); field_simp [hαθ]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, sirsiReducedField_apply_two, sirsiEndemic_apply_one,
      sirsiEndemic_apply_two, PiLp.zero_apply]; ring

private lemma sirsi_endemic_denom_pos {μ γ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) :
    0 < (β₁ + β₂ + μ) * (β₃ + μ) + (β₂ + β₃ + μ) * γ :=
  add_pos (mul_pos (add_pos (add_pos hβ₁ hβ₂) hμ) (add_pos hβ₃ hμ))
    (mul_pos (add_pos (add_pos hβ₂ hβ₃) hμ) hγ)

/-- **Complete equilibrium classification for `Papers.arxiv_2104_07402.sirsiReducedField`**: for
positive parameters `0 < μ`, `0 < γ`, `0 < α`, `θ < 1`, `0 < β₁`, `0 < β₂`, `0 < β₃`, a state
`x : EuclideanSpace ℝ (Fin 3)` is an equilibrium of
`Papers.arxiv_2104_07402.sirsiReducedField` if and only if
`x = Papers.arxiv_2104_07402.sirsiDiseaseFree` or
`x = Papers.arxiv_2104_07402.sirsiEndemic μ γ α θ β₁ β₂ β₃`. -/
theorem sirsiReducedField_eq_zero_iff {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiReducedField μ γ α θ β₁ β₂ β₃ x = 0 ↔
      x = sirsiDiseaseFree ∨ x = sirsiEndemic μ γ α θ β₁ β₂ β₃ := by
  have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
  have hμγ : 0 < μ + γ := add_pos hμ hγ
  have hβ₃μ : 0 < β₃ + μ := add_pos hβ₃ hμ
  have hden : 0 < (β₁ + β₂ + μ) * (β₃ + μ) + (β₂ + β₃ + μ) * γ :=
    sirsi_endemic_denom_pos hμ hγ hβ₁ hβ₂ hβ₃
  constructor
  · intro hx
    have hx0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hx
    have hx1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hx
    have hx2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hx
    simp only [sirsiReducedField_apply_zero, sirsiReducedField_apply_one,
      sirsiReducedField_apply_two, PiLp.zero_apply] at hx0 hx1 hx2
    have hfac1 : (α * (1 - θ) * x 0 - (β₁ + β₂ + μ)) * x 1 = 0 := by linear_combination hx1
    rcases mul_eq_zero.mp hfac1 with hs0 | hi0
    · right
      have hx0_eq : x 0 = (β₁ + β₂ + μ) / (α * (1 - θ)) := by
        rw [eq_div_iff hαθ.ne']
        linarith
      have hx2_mul : (β₃ + μ) * x 2 = β₂ * x 1 := by linarith
      have hlin1 :
          x 1 * (((β₁ + β₂ + μ) * (β₃ + μ) + (β₂ + β₃ + μ) * γ)) =
            (β₃ + μ) * ((γ + μ) * (α * (1 - θ) - (β₁ + β₂ + μ)) / (α * (1 - θ))) := by
        have hstep :
            x 1 * (((β₁ + β₂ + μ) * (β₃ + μ) + (β₂ + β₃ + μ) * γ)) =
              (β₃ + μ) * (μ + γ - (μ + γ) * x 0) := by
          linear_combination -(β₃ + μ) * hx0 - γ * hx2_mul - x 1 * hs0 * (β₃ + μ)
        rw [hstep, hx0_eq]
        field_simp [hαθ.ne']
        ring
      have hx1_eq : x 1 = (β₃ + μ) * sirsiVarphi μ γ α θ β₁ β₂ β₃ := by
        rw [sirsiVarphi_def]
        apply mul_right_cancel₀ hden.ne'
        rw [hlin1]
        field_simp [hαθ.ne', hden.ne']
      have hx2_eq : x 2 = β₂ * sirsiVarphi μ γ α θ β₁ β₂ β₃ := by
        apply mul_left_cancel₀ hβ₃μ.ne'
        rw [hx2_mul, hx1_eq]
        ring
      ext j
      fin_cases j
      · simpa only [Fin.zero_eta, Fin.isValue, sirsiEndemic_apply_zero] using hx0_eq
      · simpa only [Fin.mk_one, Fin.isValue, sirsiEndemic_apply_one] using hx1_eq
      · simpa only [Fin.reduceFinMk, Fin.isValue, sirsiEndemic_apply_two] using hx2_eq
    · left
      have hx2_eq : x 2 = 0 := by
        rw [hi0, mul_zero, zero_sub, neg_eq_zero] at hx2
        exact (mul_eq_zero.mp hx2).resolve_left hβ₃μ.ne'
      have hx0_eq : x 0 = 1 := by
        rw [hi0, hx2_eq] at hx0
        have h1 : (μ + γ) * (1 - x 0) = 0 := by linear_combination hx0
        linarith [(mul_eq_zero.mp h1).resolve_left hμγ.ne']
      ext j
      fin_cases j
      · simpa only [Fin.zero_eta, Fin.isValue, sirsiDiseaseFree_apply_zero] using hx0_eq
      · simpa only [Fin.mk_one, Fin.isValue, sirsiDiseaseFree_apply_one] using hi0
      · simpa only [Fin.reduceFinMk, Fin.isValue, sirsiDiseaseFree_apply_two] using hx2_eq
  · rintro (rfl | rfl)
    · exact sirsiReducedField_sirsiDiseaseFree μ γ α θ β₁ β₂ β₃
    · exact sirsiReducedField_sirsiEndemic hαθ.ne' hden.ne'

/-- Explicit formula for the recovered fraction `Papers.arxiv_2104_07402.sirsiRecoveredCoord`
at `Papers.arxiv_2104_07402.sirsiEndemic` under positive parameters:
`1 - s* - i* - s_ick* = (β₁ * (β₃ + μ) + β₂ * β₃) * φ / (γ + μ)`. -/
theorem sirsiRecoveredCoord_sirsiEndemic {μ γ α θ β₁ β₂ β₃ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ)
    (hα : 0 < α) (hθ : θ < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) :
    sirsiRecoveredCoord (sirsiEndemic μ γ α θ β₁ β₂ β₃) =
      (β₁ * (β₃ + μ) + β₂ * β₃) * sirsiVarphi μ γ α θ β₁ β₂ β₃ / (γ + μ) := by
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
  have hden := sirsi_endemic_denom_pos hμ hγ hβ₁ hβ₂ hβ₃
  rw [sirsiRecoveredCoord_apply, sirsiEndemic_apply_zero, sirsiEndemic_apply_one,
    sirsiEndemic_apply_two, sirsiVarphi_def]
  field_simp [hγμ.ne', hαθ.ne', hden.ne']; ring

/-- Under positive parameters, `0 < Papers.arxiv_2104_07402.sirsiVarphi μ γ α θ β₁ β₂ β₃` if
and only if `1 < Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂`. -/
theorem sirsiVarphi_pos_iff {μ γ α θ β₁ β₂ β₃ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α)
    (hθ : θ < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) :
    0 < sirsiVarphi μ γ α θ β₁ β₂ β₃ ↔ 1 < sirsiBasicReproductionNumber μ α θ β₁ β₂ := by
  have hden := mul_pos (mul_pos hα (sub_pos.mpr hθ)) (sirsi_endemic_denom_pos hμ hγ hβ₁ hβ₂ hβ₃)
  rw [sirsiVarphi_def, sirsiBasicReproductionNumber_def, div_pos_iff_of_pos_right hden,
    mul_pos_iff_of_pos_left (add_pos hγ hμ), sub_pos, one_lt_div (add_pos (add_pos hβ₁ hβ₂) hμ)]

/-- Under positive parameters, `0 ≤ Papers.arxiv_2104_07402.sirsiVarphi μ γ α θ β₁ β₂ β₃` if
and only if `1 ≤ Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂`. -/
theorem sirsiVarphi_nonneg_iff {μ γ α θ β₁ β₂ β₃ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α)
    (hθ : θ < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) :
    0 ≤ sirsiVarphi μ γ α θ β₁ β₂ β₃ ↔ 1 ≤ sirsiBasicReproductionNumber μ α θ β₁ β₂ := by
  have hden := mul_pos (mul_pos hα (sub_pos.mpr hθ)) (sirsi_endemic_denom_pos hμ hγ hβ₁ hβ₂ hβ₃)
  rw [sirsiVarphi_def, sirsiBasicReproductionNumber_def, le_div_iff₀ hden, zero_mul,
    mul_nonneg_iff_of_pos_left (add_pos hγ hμ), sub_nonneg,
    one_le_div (add_pos (add_pos hβ₁ hβ₂) hμ)]

/-- Under positive parameters, `Papers.arxiv_2104_07402.sirsiEndemic` lies in
`Papers.arxiv_2104_07402.sirsiReducedSimplex` if and only if
`1 ≤ Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂`. -/
theorem sirsiEndemic_mem_sirsiReducedSimplex_iff {μ γ α θ β₁ β₂ β₃ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ)
    (hα : 0 < α) (hθ : θ < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) :
    sirsiEndemic μ γ α θ β₁ β₂ β₃ ∈ sirsiReducedSimplex ↔
      1 ≤ sirsiBasicReproductionNumber μ α θ β₁ β₂ := by
  have hβ₃μ : 0 < β₃ + μ := add_pos hβ₃ hμ
  have hrec := sirsiRecoveredCoord_sirsiEndemic hμ hγ hα hθ hβ₁ hβ₂ hβ₃
  rw [← sirsiVarphi_nonneg_iff hμ hγ hα hθ hβ₁ hβ₂ hβ₃]
  refine ⟨fun hmem ↦ ?_, fun hφ ↦ mem_sirsiReducedSimplex_iff.mpr
    ⟨(div_pos (add_pos (add_pos hβ₁ hβ₂) hμ) (mul_pos hα (sub_pos.mpr hθ))).le,
      mul_nonneg hβ₃μ.le hφ, mul_nonneg hβ₂.le hφ, ?_⟩⟩
  · have h1 : 0 ≤ (β₃ + μ) * sirsiVarphi μ γ α θ β₁ β₂ β₃ :=
      sirsiEndemic_apply_one .. ▸ (mem_sirsiReducedSimplex_iff.mp hmem).2.1
    exact nonneg_of_mul_nonneg_right h1 hβ₃μ
  · have hr_nn : 0 ≤ sirsiRecoveredCoord (sirsiEndemic μ γ α θ β₁ β₂ β₃) := hrec ▸
      div_nonneg (mul_nonneg (add_pos (mul_pos hβ₁ hβ₃μ) (mul_pos hβ₂ hβ₃)).le hφ)
        (add_pos hγ hμ).le
    rw [sirsiRecoveredCoord_apply] at hr_nn; linarith

/-- Under positive parameters, `Papers.arxiv_2104_07402.sirsiEndemic` lies in
`Papers.arxiv_2104_07402.sirsiReducedSimplex` with strictly positive infected fraction
`0 < P_{e1} 1` if and only if
`1 < Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂`. -/
theorem sirsiEndemic_mem_sirsiReducedSimplex_and_pos_iff {μ γ α θ β₁ β₂ β₃ : ℝ} (hμ : 0 < μ)
    (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) :
    sirsiEndemic μ γ α θ β₁ β₂ β₃ ∈ sirsiReducedSimplex ∧ 0 < sirsiEndemic μ γ α θ β₁ β₂ β₃ 1 ↔
      1 < sirsiBasicReproductionNumber μ α θ β₁ β₂ := by
  rw [sirsiEndemic_mem_sirsiReducedSimplex_iff hμ hγ hα hθ hβ₁ hβ₂ hβ₃, sirsiEndemic_apply_one,
    mul_pos_iff_of_pos_left (add_pos hβ₃ hμ), sirsiVarphi_pos_iff hμ hγ hα hθ hβ₁ hβ₂ hβ₃]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.le, h⟩⟩

/-- `Papers.arxiv_2104_07402.sirsiEndemic` coincides with
`Papers.arxiv_2104_07402.sirsiDiseaseFree` if and only if
`Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂ = 1`. -/
@[grind =] theorem sirsiEndemic_eq_sirsiDiseaseFree_iff (μ γ α θ β₁ β₂ β₃ : ℝ) :
    sirsiEndemic μ γ α θ β₁ β₂ β₃ = sirsiDiseaseFree ↔
      sirsiBasicReproductionNumber μ α θ β₁ β₂ = 1 := by
  constructor
  · intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    simp only [sirsiEndemic_apply_zero, sirsiDiseaseFree_apply_zero] at h0
    have hαθ : α * (1 - θ) ≠ 0 := fun hzero ↦ by simp [hzero] at h0
    have heq : β₁ + β₂ + μ = α * (1 - θ) := (div_eq_one_iff_eq hαθ).mp h0
    rw [sirsiBasicReproductionNumber_def, div_eq_one_iff_eq (heq ▸ hαθ), heq]
  · intro hR₀
    rw [sirsiBasicReproductionNumber_def] at hR₀
    have hβ12μ : β₁ + β₂ + μ ≠ 0 := fun hzero ↦ by simp [hzero] at hR₀
    have heq : α * (1 - θ) = β₁ + β₂ + μ := (div_eq_one_iff_eq hβ12μ).mp hR₀
    have hφ : sirsiVarphi μ γ α θ β₁ β₂ β₃ = 0 := by
      rw [sirsiVarphi_def, heq, sub_self, mul_zero, zero_div]
    ext j; fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, sirsiEndemic_apply_zero, sirsiDiseaseFree_apply_zero,
        ← heq, div_self (heq ▸ hβ12μ)]
    · simp only [Fin.mk_one, Fin.isValue, sirsiEndemic_apply_one, sirsiDiseaseFree_apply_one, hφ,
        mul_zero]
    · simp only [Fin.reduceFinMk, sirsiEndemic_apply_two, sirsiDiseaseFree_apply_two, hφ, mul_zero]

end Equilibria

/-! ## 2. Jacobian Matrix as Genuine Fréchet Derivative -/

section Jacobian

/-- Exact `3 × 3` Jacobian matrix `J(x)` of `Papers.arxiv_2104_07402.sirsiReducedField` at
`x = (s, i, s_ick) : EuclideanSpace ℝ (Fin 3)`. -/
def sirsiJacobian (μ γ α θ β₁ β₂ β₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-α * (1 - θ) * x 1 - (μ + γ), -α * (1 - θ) * x 0 - γ, -γ],
    ![α * (1 - θ) * x 1, α * (1 - θ) * x 0 - (β₁ + β₂ + μ), 0], ![0, β₂, -(β₃ + μ)]]
theorem sirsiJacobian_def (μ γ α θ β₁ β₂ β₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiJacobian μ γ α θ β₁ β₂ β₃ x =
      Matrix.of ![![-α * (1 - θ) * x 1 - (μ + γ), -α * (1 - θ) * x 0 - γ, -γ],
        ![α * (1 - θ) * x 1, α * (1 - θ) * x 0 - (β₁ + β₂ + μ), 0], ![0, β₂, -(β₃ + μ)]] := by
  rfl

section Entries
variable (μ γ α θ β₁ β₂ β₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
@[simp, grind =] theorem sirsiJacobian_apply_zero_zero :
    sirsiJacobian μ γ α θ β₁ β₂ β₃ x 0 0 = -α * (1 - θ) * x 1 - (μ + γ) := by rfl
@[simp, grind =] theorem sirsiJacobian_apply_zero_one :
    sirsiJacobian μ γ α θ β₁ β₂ β₃ x 0 1 = -α * (1 - θ) * x 0 - γ := by rfl
@[simp, grind =] theorem sirsiJacobian_apply_zero_two :
    sirsiJacobian μ γ α θ β₁ β₂ β₃ x 0 2 = -γ := by rfl
@[simp, grind =] theorem sirsiJacobian_apply_one_zero :
    sirsiJacobian μ γ α θ β₁ β₂ β₃ x 1 0 = α * (1 - θ) * x 1 := by rfl
@[simp, grind =] theorem sirsiJacobian_apply_one_one :
    sirsiJacobian μ γ α θ β₁ β₂ β₃ x 1 1 = α * (1 - θ) * x 0 - (β₁ + β₂ + μ) := by rfl
@[simp, grind =] theorem sirsiJacobian_apply_one_two :
    sirsiJacobian μ γ α θ β₁ β₂ β₃ x 1 2 = 0 := by rfl
@[simp, grind =] theorem sirsiJacobian_apply_two_zero :
    sirsiJacobian μ γ α θ β₁ β₂ β₃ x 2 0 = 0 := by rfl
@[simp, grind =] theorem sirsiJacobian_apply_two_one :
    sirsiJacobian μ γ α θ β₁ β₂ β₃ x 2 1 = β₂ := by rfl
@[simp, grind =] theorem sirsiJacobian_apply_two_two :
    sirsiJacobian μ γ α θ β₁ β₂ β₃ x 2 2 = -(β₃ + μ) := by rfl
end Entries

/-- **Exact Fréchet derivative of `Papers.arxiv_2104_07402.sirsiReducedField`**: at every state
`x : EuclideanSpace ℝ (Fin 3)`, `Papers.arxiv_2104_07402.sirsiReducedField` has Fréchet derivative
`Matrix.toEuclideanCLM (Papers.arxiv_2104_07402.sirsiJacobian μ γ α θ β₁ β₂ β₃ x)`. -/
theorem hasFDerivAt_sirsiReducedField (μ γ α θ β₁ β₂ β₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (sirsiReducedField μ γ α θ β₁ β₂ β₃)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsiJacobian μ γ α θ β₁ β₂ β₃ x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := 2 * |α * (1 - θ)| + 1
  have hC : 0 < C := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) (div_pos hε hC)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  set r := sirsiReducedField μ γ α θ β₁ β₂ β₃ (x + h) - sirsiReducedField μ γ α θ β₁ β₂ β₃ x -
    Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsiJacobian μ γ α θ β₁ β₂ β₃ x) h
  have hr0 : r 0 = -(α * (1 - θ) * h 0 * h 1) := by
    simp only [r, PiLp.sub_apply, PiLp.add_apply, sirsiReducedField_apply_zero,
      Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three, sirsiJacobian_apply_zero_zero,
      sirsiJacobian_apply_zero_one, sirsiJacobian_apply_zero_two]; ring
  have hr1 : r 1 = α * (1 - θ) * h 0 * h 1 := by
    simp only [r, PiLp.sub_apply, PiLp.add_apply, sirsiReducedField_apply_one,
      Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three, sirsiJacobian_apply_one_zero,
      sirsiJacobian_apply_one_one, sirsiJacobian_apply_one_two]; ring
  have hr2 : r 2 = 0 := by
    simp only [r, PiLp.sub_apply, PiLp.add_apply, sirsiReducedField_apply_two,
      Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three, sirsiJacobian_apply_two_zero,
      sirsiJacobian_apply_two_one, sirsiJacobian_apply_two_two]; ring
  have hprod : |α * (1 - θ) * h 0 * h 1| ≤ |α * (1 - θ)| * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |α * (1 - θ)| * |h 0| * |h 1|
        ≤ |α * (1 - θ)| * ‖h‖ * ‖h‖ := by
          gcongr; exacts [sirsi_abs_coord_le_norm h 0, sirsi_abs_coord_le_norm h 1]
      _ = |α * (1 - θ)| * ‖h‖ ^ 2 := by ring
  have hnorm_r : ‖r‖ ≤ C * ‖h‖ ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg r) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, hr0, hr1, hr2]
    have hsq : (α * (1 - θ) * h 0 * h 1) ^ 2 ≤ (|α * (1 - θ)| * ‖h‖ ^ 2) ^ 2 :=
      sq_abs (α * (1 - θ) * h 0 * h 1) ▸ pow_le_pow_left₀ (abs_nonneg _) hprod 2
    dsimp only [C]; nlinarith [abs_nonneg (α * (1 - θ)), sq_nonneg (‖h‖ ^ 2)]
  exact hnorm_r.trans (by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((lt_div_iff₀' hC).mp hh).le (norm_nonneg h))

/-- The Fréchet derivative `fderiv ℝ` of `Papers.arxiv_2104_07402.sirsiReducedField` at `x` equals
`Matrix.toEuclideanCLM (Papers.arxiv_2104_07402.sirsiJacobian μ γ α θ β₁ β₂ β₃ x)`. -/
theorem fderiv_sirsiReducedField (μ γ α θ β₁ β₂ β₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (sirsiReducedField μ γ α θ β₁ β₂ β₃) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsiJacobian μ γ α θ β₁ β₂ β₃ x) :=
  (hasFDerivAt_sirsiReducedField μ γ α θ β₁ β₂ β₃ x).fderiv

end Jacobian

/-! ## 3. Disease-Free Eigenvalues, Stability, Instability, and Critical Boundary -/

section DiseaseFreeStability

/-- First eigenvalue `λ₁ = -(μ + γ)` of `Papers.arxiv_2104_07402.sirsiJacobian` at
`Papers.arxiv_2104_07402.sirsiDiseaseFree`. -/
def sirsiDiseaseFreeEig1 (μ γ : ℝ) : ℝ := -(μ + γ)
theorem sirsiDiseaseFreeEig1_def (μ γ : ℝ) : sirsiDiseaseFreeEig1 μ γ = -(μ + γ) := by rfl

/-- Second (bifurcation) eigenvalue `λ₂ = α * (1 - θ) - (β₁ + β₂ + μ)` of
`Papers.arxiv_2104_07402.sirsiJacobian` at `Papers.arxiv_2104_07402.sirsiDiseaseFree`. -/
def sirsiDiseaseFreeEig2 (μ α θ β₁ β₂ : ℝ) : ℝ := α * (1 - θ) - (β₁ + β₂ + μ)
theorem sirsiDiseaseFreeEig2_def (μ α θ β₁ β₂ : ℝ) :
    sirsiDiseaseFreeEig2 μ α θ β₁ β₂ = α * (1 - θ) - (β₁ + β₂ + μ) := by rfl

/-- Third eigenvalue `λ₃ = -(β₃ + μ)` of `Papers.arxiv_2104_07402.sirsiJacobian` at
`Papers.arxiv_2104_07402.sirsiDiseaseFree`. -/
def sirsiDiseaseFreeEig3 (μ β₃ : ℝ) : ℝ := -(β₃ + μ)
theorem sirsiDiseaseFreeEig3_def (μ β₃ : ℝ) : sirsiDiseaseFreeEig3 μ β₃ = -(β₃ + μ) := by rfl

/-- **Factored characteristic polynomial at `Papers.arxiv_2104_07402.sirsiDiseaseFree`**: the
characteristic polynomial of `Papers.arxiv_2104_07402.sirsiJacobian` at $P_{df1}$ splits into
linear factors over `ℝ` with roots `λ₁ = -(μ + γ)`, `λ₂ = α * (1 - θ) - (β₁ + β₂ + μ)`, and
`λ₃ = -(β₃ + μ)`. -/
theorem charpoly_sirsiJacobian_sirsiDiseaseFree (μ γ α θ β₁ β₂ β₃ : ℝ) :
    (sirsiJacobian μ γ α θ β₁ β₂ β₃ sirsiDiseaseFree).charpoly =
      (Polynomial.X - Polynomial.C (sirsiDiseaseFreeEig1 μ γ)) *
        (Polynomial.X - Polynomial.C (sirsiDiseaseFreeEig2 μ α θ β₁ β₂)) *
        (Polynomial.X - Polynomial.C (sirsiDiseaseFreeEig3 μ β₃)) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [sirsiJacobian_apply_zero_zero, sirsiJacobian_apply_zero_one,
    sirsiJacobian_apply_zero_two, sirsiJacobian_apply_one_zero, sirsiJacobian_apply_one_one,
    sirsiJacobian_apply_one_two, sirsiJacobian_apply_two_zero, sirsiJacobian_apply_two_one,
    sirsiJacobian_apply_two_two, sirsiDiseaseFree_apply_zero, sirsiDiseaseFree_apply_one,
    sirsiDiseaseFreeEig1_def, sirsiDiseaseFreeEig2_def, sirsiDiseaseFreeEig3_def,
    map_add, map_sub, map_neg, map_mul, map_one, map_zero]
  ring

/-- **Hurwitz stability equivalence at `Papers.arxiv_2104_07402.sirsiDiseaseFree`** (parameter
form): when `0 < μ + γ` and `0 < β₃ + μ`, the Jacobian at $P_{df1}$ is Hurwitz stable if and only
if `α * (1 - θ) < β₁ + β₂ + μ`. -/
theorem isHurwitzStable_sirsiJacobian_sirsiDiseaseFree_iff {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμγ : 0 < μ + γ) (hβ₃μ : 0 < β₃ + μ) :
    (sirsiJacobian μ γ α θ β₁ β₂ β₃ sirsiDiseaseFree).IsHurwitzStable ↔
      α * (1 - θ) < β₁ + β₂ + μ := by
  rw [Matrix.isHurwitzStable_iff, charpoly_sirsiJacobian_sirsiDiseaseFree]
  constructor
  · intro hall
    let z₂ : ℂ := algebraMap ℝ ℂ (sirsiDiseaseFreeEig2 μ α θ β₁ β₂)
    have hz₂ : aeval z₂
        ((Polynomial.X - Polynomial.C (sirsiDiseaseFreeEig1 μ γ)) *
          (Polynomial.X - Polynomial.C (sirsiDiseaseFreeEig2 μ α θ β₁ β₂)) *
          (Polynomial.X - Polynomial.C (sirsiDiseaseFreeEig3 μ β₃))) = 0 := by
      simp [z₂]
    have hre := hall z₂ hz₂
    simp only [z₂, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, Complex.ofReal_re,
      sirsiDiseaseFreeEig2_def] at hre
    linarith
  · intro hlt z hz
    simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Complex.real_smul, mul_one, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with (rfl | rfl) | rfl
    · simp only [Complex.ofReal_re, sirsiDiseaseFreeEig1_def]; linarith
    · simp only [Complex.ofReal_re, sirsiDiseaseFreeEig2_def]; linarith
    · simp only [Complex.ofReal_re, sirsiDiseaseFreeEig3_def]; linarith

/-- **Hurwitz stability equivalence at `Papers.arxiv_2104_07402.sirsiDiseaseFree`** (`R₀`
threshold form): when `0 < μ + γ`, `0 < β₃ + μ`, and `0 < β₁ + β₂ + μ`, the Jacobian at $P_{df1}$ is
Hurwitz stable if and only if
`Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1`. -/
theorem isHurwitzStable_sirsiJacobian_sirsiDiseaseFree_iff_R0_lt_one {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμγ : 0 < μ + γ) (hβ₃μ : 0 < β₃ + μ) (hβ12μ : 0 < β₁ + β₂ + μ) :
    (sirsiJacobian μ γ α θ β₁ β₂ β₃ sirsiDiseaseFree).IsHurwitzStable ↔
      sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1 := by
  rw [isHurwitzStable_sirsiJacobian_sirsiDiseaseFree_iff hμγ hβ₃μ,
    sirsiBasicReproductionNumber_def, div_lt_one hβ12μ]

/-- **Nonlinear local asymptotic and exponential stability of $P_{df1}$ when $R_0 < 1$**: when
`0 < μ + γ`, `0 < β₃ + μ`, `0 < β₁ + β₂ + μ`, and
`Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1`,
`Papers.arxiv_2104_07402.sirsiDiseaseFree` is locally asymptotically stable on
`EuclideanSpace ℝ (Fin 3)` and both exponentially and asymptotically stable on
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem isLocallyAsymptoticallyStable_sirsiDiseaseFree {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμγ : 0 < μ + γ) (hβ₃μ : 0 < β₃ + μ) (hβ12μ : 0 < β₁ + β₂ + μ)
    (hR₀ : sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1) :
    IsLocallyAsymptoticallyStable (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiDiseaseFree ∧
      IsExpStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex sirsiDiseaseFree ∧
      IsAsympStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃)
        sirsiReducedSimplex sirsiDiseaseFree := by
  have hJ : (sirsiJacobian μ γ α θ β₁ β₂ β₃ sirsiDiseaseFree).IsHurwitzStable :=
    (isHurwitzStable_sirsiJacobian_sirsiDiseaseFree_iff_R0_lt_one hμγ hβ₃μ hβ12μ).mpr hR₀
  have h := isLocallyAsymptoticallyStable_of_hasFDerivAt_toEuclideanCLM_isHurwitzStable
    (sirsiReducedField_sirsiDiseaseFree μ γ α θ β₁ β₂ β₃)
    (hasFDerivAt_sirsiReducedField μ γ α θ β₁ β₂ β₃ sirsiDiseaseFree) hJ
  exact ⟨h.1, h.2 sirsiReducedSimplex⟩

/-- **Nonlinear Lyapunov instability of $P_{df1}$ when $R_0 > 1$**: under nonnegative parameters
with `0 < β₁ + β₂ + μ` and
`1 < Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂`,
`Papers.arxiv_2104_07402.sirsiDiseaseFree` is neither Lyapunov stable relative to
`Papers.arxiv_2104_07402.sirsiReducedSimplex` nor Lyapunov stable on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isLyapunovStable_sirsiDiseaseFree_of_one_lt_R0 {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hβ12μ : 0 < β₁ + β₂ + μ) (hR₀ : 1 < sirsiBasicReproductionNumber μ α θ β₁ β₂) :
    ¬ IsLyapunovStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃)
        sirsiReducedSimplex sirsiDiseaseFree ∧
      ¬ IsLyapunovStable (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiDiseaseFree := by
  rw [sirsiBasicReproductionNumber_def, one_lt_div hβ12μ] at hR₀
  have hαθ : 0 < α * (1 - θ) := hβ12μ.trans hR₀
  simpa only [sirsiVaccineReducedField_zero] using
    not_isLyapunovStableOn_sirsiVaccineDiseaseFree_of_rate_pos (ω := 0)
      hμ hγ hαθ hβ₁ hβ₂ hβ₃ le_rfl sirsiDiseaseFree_def zero_lt_one le_rfl (by linarith)

private lemma sirsi_coord_one_le_of_R0_eq_one {μ γ α θ β₁ β₂ β₃ : ℝ}
    (ha_pos : 0 < α * (1 - θ)) (ha_eq : α * (1 - θ) = β₁ + β₂ + μ)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : IsGlobalForwardODESol (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 1 ≤ x₀ 1 := by
  have hcont : ContinuousOn (fun s ↦ x s 1) (Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hx.continuousOn
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ x τ 1) (sirsiReducedField μ γ α θ β₁ β₂ β₃ (x s) 1) (Ici s) s :=
    fun s hs ↦ sirsi_hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici hs) 1
  have hineq : ∀ s ∈ Ici (0 : ℝ),
      sirsiReducedField μ γ α θ β₁ β₂ β₃ (x s) 1 ≤ -(0 : ℝ) * x s 1 := fun s hs ↦ by
    obtain ⟨_, hx1, hx2, hsum⟩ := mem_sirsiReducedSimplex_iff.mp (hx.mem_domain hs)
    have hx0_le : x s 0 ≤ 1 := by linarith
    rw [sirsiReducedField_apply_one, ← ha_eq]
    nlinarith [mul_nonneg ha_pos.le hx1]
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul hcont hderiv hineq ht
  simpa only [hx.apply_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] using hle

/-- **Lyapunov stability of $P_{df1}$ on `Papers.arxiv_2104_07402.sirsiReducedSimplex` at the
critical boundary $R_0 = 1$**: although the linearization at $P_{df1}$ has zero eigenvalue
$\lambda_2 = 0$ when `Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂ = 1`, for
`0 < μ` and nonnegative `γ, β₁, β₂, β₃` every trajectory in
`Papers.arxiv_2104_07402.sirsiReducedSimplex` starting close to
`Papers.arxiv_2104_07402.sirsiDiseaseFree` remains uniformly close for all `t ≥ 0`. -/
theorem isLyapunovStableOn_sirsiDiseaseFree_of_R0_eq_one {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hR₀ : sirsiBasicReproductionNumber μ α θ β₁ β₂ = 1) :
    IsLyapunovStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃)
      sirsiReducedSimplex sirsiDiseaseFree := by
  have hβ12μ : 0 < β₁ + β₂ + μ := add_pos_of_nonneg_of_pos (add_nonneg hβ₁ hβ₂) hμ
  have hβ₃μ : 0 < β₃ + μ := add_pos_of_nonneg_of_pos hβ₃ hμ
  have hμγ : 0 < μ + γ := add_pos_of_pos_of_nonneg hμ hγ
  rw [sirsiBasicReproductionNumber_def, div_eq_one_iff_eq hβ12μ.ne'] at hR₀
  set a : ℝ := α * (1 - θ)
  have ha_pos : 0 < a := hR₀ ▸ hβ12μ
  let K₂ : ℝ := 1 + β₂ / (β₃ + μ)
  have hK₂_ge : 1 ≤ K₂ := le_add_of_nonneg_right (div_nonneg hβ₂ hβ₃μ.le)
  let K₀ : ℝ := 1 + (a + γ + γ * K₂) / (μ + γ)
  have hK₀_ge : 1 ≤ K₀ := le_add_of_nonneg_right (div_nonneg (by positivity) hμγ.le)
  let K : ℝ := K₀ + 1 + K₂
  have hK_pos : 0 < K := by linarith
  rw [isLyapunovStableOn_iff]
  intro ε hε
  refine ⟨ε / K, div_pos hε hK_pos, fun x₀ hx₀ hdist x hx t ht ↦ ?_⟩
  set r : ℝ := dist x₀ sirsiDiseaseFree
  have hr_nn : 0 ≤ r := dist_nonneg
  have hr_coord (i : Fin 3) : |x₀ i - sirsiDiseaseFree i| ≤ r := by
    dsimp only [r]; rw [dist_eq_norm]; exact sirsi_abs_coord_le_norm (x₀ - sirsiDiseaseFree) i
  have hu0_le : 1 - x₀ 0 ≤ r := by
    have h0 := (abs_le.mp (hr_coord 0)).1
    rw [sirsiDiseaseFree_apply_zero] at h0; linarith
  have hx0_1_le : x₀ 1 ≤ r := by
    have h1 := (abs_le.mp (hr_coord 1)).2
    rw [sirsiDiseaseFree_apply_one, sub_zero] at h1; exact h1
  have hx0_2_le : x₀ 2 ≤ r := by
    have h2 := (abs_le.mp (hr_coord 2)).2
    rw [sirsiDiseaseFree_apply_two, sub_zero] at h2; exact h2
  have h1_bound : ∀ s ≥ 0, x s 1 ≤ r := fun s hs ↦
    (sirsi_coord_one_le_of_R0_eq_one ha_pos hR₀ hx hs).trans hx0_1_le
  have h2_bound : ∀ s ∈ Ici (0 : ℝ), x s 2 ≤ K₂ * r :=
    le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hx.continuousOn)
      (fun s hs ↦ sirsi_hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici hs) 2)
      (by rw [hx.apply_zero]; nlinarith)
      (fun s hs hgt ↦ by
        have hle_K₂ : β₂ * r / (β₃ + μ) ≤ K₂ * r := by
          rw [← div_mul_eq_mul_div]
          exact mul_le_mul_of_nonneg_right (by dsimp [K₂]; linarith) hr_nn
        have hmul : β₂ * r < (β₃ + μ) * x s 2 := (div_lt_iff₀' hβ₃μ).mp (hle_K₂.trans_lt hgt)
        have h1s : β₂ * x s 1 ≤ β₂ * r := mul_le_mul_of_nonneg_left (h1_bound s hs) hβ₂
        rw [sirsiReducedField_apply_two]; linarith)
  have h0_bound : ∀ s ∈ Ici (0 : ℝ), 1 - x s 0 ≤ K₀ * r :=
    le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (continuousOn_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hx.continuousOn))
      (fun s hs ↦ (sirsi_hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici hs) 0).const_sub 1)
      (by rw [hx.apply_zero]; nlinarith)
      (fun s hs hgt ↦ by
        obtain ⟨hx0_nn, hx1_nn, hx2_nn, hsum⟩ := mem_sirsiReducedSimplex_iff.mp (hx.mem_domain hs)
        have h2s := h2_bound s hs
        have h1s := h1_bound s hs
        have hx0_le1 : x s 0 ≤ 1 := by linarith
        have ha_term : a * x s 0 * x s 1 ≤ a * r := by
          calc a * x s 0 * x s 1 ≤ a * 1 * x s 1 := by gcongr
            _ = a * x s 1 := by ring
            _ ≤ a * r := mul_le_mul_of_nonneg_left h1s ha_pos.le
        have hγ1 : γ * x s 1 ≤ γ * r := mul_le_mul_of_nonneg_left h1s hγ
        have hγ2 : γ * x s 2 ≤ γ * (K₂ * r) := mul_le_mul_of_nonneg_left h2s hγ
        have hle_K₀ : (a + γ + γ * K₂) * r / (μ + γ) ≤ K₀ * r := by
          rw [← div_mul_eq_mul_div]
          exact mul_le_mul_of_nonneg_right (by dsimp [K₀]; linarith) hr_nn
        have hmul : (a + γ + γ * K₂) * r < (μ + γ) * (1 - x s 0) :=
          (div_lt_iff₀' hμγ).mp (hle_K₀.trans_lt hgt)
        rw [sirsiReducedField_apply_zero]
        change -((μ + γ) - a * x s 0 * x s 1 - (μ + γ) * x s 0 - γ * x s 1 - γ * x s 2) ≤ 0
        linarith)
  obtain ⟨_, hxt1_nn, hxt2_nn, hxt_sum⟩ := mem_sirsiReducedSimplex_iff.mp (hx.mem_domain ht)
  have hu_nn : 0 ≤ 1 - x t 0 := by linarith
  have hu_t := h0_bound t ht
  have h1_t := h1_bound t ht
  have h2_t := h2_bound t ht
  have hKr_lt : K * r < ε := (lt_div_iff₀' hK_pos).mp hdist
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, sirsiDiseaseFree_apply_zero, sirsiDiseaseFree_apply_one,
    sirsiDiseaseFree_apply_two, sub_zero]
  have hsq_sum : (x t 0 - 1) ^ 2 + x t 1 ^ 2 + x t 2 ^ 2 ≤ (K * r) ^ 2 := by
    have h0_sq : (x t 0 - 1) ^ 2 ≤ (K₀ * r) ^ 2 := by
      rw [show (x t 0 - 1) ^ 2 = (1 - x t 0) ^ 2 by ring]
      exact pow_le_pow_left₀ hu_nn hu_t 2
    have h1_sq : x t 1 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hxt1_nn h1_t 2
    have h2_sq : x t 2 ^ 2 ≤ (K₂ * r) ^ 2 := pow_le_pow_left₀ hxt2_nn h2_t 2
    have hcross : (K₀ * r) ^ 2 + r ^ 2 + (K₂ * r) ^ 2 ≤ (K * r) ^ 2 := by
      dsimp only [K]
      nlinarith [mul_nonneg (by positivity : 0 ≤ K₀) hr_nn,
        mul_nonneg (by positivity : 0 ≤ K₂) hr_nn]
    linarith
  exact hsq_sum.trans_lt (pow_lt_pow_left₀ hKr_lt (by positivity) two_ne_zero)

end DiseaseFreeStability

/-! ## 4. Endemic Characteristic Polynomial, Routh–Hurwitz Criterion, and Local Stability -/

section EndemicStability

/-- Quadratic coefficient `a₁ = φ * α * (1 - θ) * (β₃ + μ) + β₃ + γ + 2 * μ` of the endemic
characteristic polynomial `\mathcal{P}_{e1}(λ)`. -/
def sirsiEndemicCharA1 (μ γ α θ β₃ φ : ℝ) : ℝ := φ * α * (1 - θ) * (β₃ + μ) + β₃ + γ + 2 * μ
theorem sirsiEndemicCharA1_def (μ γ α θ β₃ φ : ℝ) :
    sirsiEndemicCharA1 μ γ α θ β₃ φ = φ * α * (1 - θ) * (β₃ + μ) + β₃ + γ + 2 * μ := by rfl

/-- Linear coefficient `a₂ = (β₃ + μ) * (γ + μ + φ * α * (1 - θ) * (β₁ + β₂ + β₃ + γ + 2 * μ))`
of the endemic characteristic polynomial `\mathcal{P}_{e1}(λ)`. -/
def sirsiEndemicCharA2 (μ γ α θ β₁ β₂ β₃ φ : ℝ) : ℝ :=
  (β₃ + μ) * (γ + μ + φ * α * (1 - θ) * (β₁ + β₂ + β₃ + γ + 2 * μ))
theorem sirsiEndemicCharA2_def (μ γ α θ β₁ β₂ β₃ φ : ℝ) :
    sirsiEndemicCharA2 μ γ α θ β₁ β₂ β₃ φ =
      (β₃ + μ) * (γ + μ + φ * α * (1 - θ) * (β₁ + β₂ + β₃ + γ + 2 * μ)) := by rfl

/-- Constant coefficient
`a₃ = φ * α * (1 - θ) * (β₃ + μ) *
  (β₁ * β₃ + β₁ * μ + β₂ * β₃ + β₂ * γ + β₂ * μ + β₃ * γ + β₃ * μ + γ * μ + μ ^ 2)`
of the endemic characteristic polynomial `\mathcal{P}_{e1}(λ)`. -/
def sirsiEndemicCharA3 (μ γ α θ β₁ β₂ β₃ φ : ℝ) : ℝ :=
  φ * α * (1 - θ) * (β₃ + μ) *
    (β₁ * β₃ + β₁ * μ + β₂ * β₃ + β₂ * γ + β₂ * μ + β₃ * γ + β₃ * μ + γ * μ + μ ^ 2)
theorem sirsiEndemicCharA3_def (μ γ α θ β₁ β₂ β₃ φ : ℝ) :
    sirsiEndemicCharA3 μ γ α θ β₁ β₂ β₃ φ = φ * α * (1 - θ) * (β₃ + μ) *
      (β₁ * β₃ + β₁ * μ + β₂ * β₃ + β₂ * γ + β₂ * μ + β₃ * γ + β₃ * μ + γ * μ + μ ^ 2) := by rfl

/-- **Characteristic polynomial of `Papers.arxiv_2104_07402.sirsiJacobian` at
`Papers.arxiv_2104_07402.sirsiEndemic`**: when `α * (1 - θ) ≠ 0` and
`φ = Papers.arxiv_2104_07402.sirsiVarphi μ γ α θ β₁ β₂ β₃`,
`(sirsiJacobian ... (sirsiEndemic ...)).charpoly = X³ + C a₁ * X² + C a₂ * X + C a₃`. -/
theorem charpoly_sirsiJacobian_sirsiEndemic {μ γ α θ β₁ β₂ β₃ : ℝ} (hαθ : α * (1 - θ) ≠ 0) :
    let φ := sirsiVarphi μ γ α θ β₁ β₂ β₃
    (sirsiJacobian μ γ α θ β₁ β₂ β₃ (sirsiEndemic μ γ α θ β₁ β₂ β₃)).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (sirsiEndemicCharA1 μ γ α θ β₃ φ) * Polynomial.X ^ 2 +
        Polynomial.C (sirsiEndemicCharA2 μ γ α θ β₁ β₂ β₃ φ) * Polynomial.X +
        Polynomial.C (sirsiEndemicCharA3 μ γ α θ β₁ β₂ β₃ φ) := by
  intro φ
  set J := sirsiJacobian μ γ α θ β₁ β₂ β₃ (sirsiEndemic μ γ α θ β₁ β₂ β₃)
  have hJ01 : J 0 1 = -(β₁ + β₂ + μ) - γ := by
    simp only [J, sirsiJacobian_apply_zero_one, sirsiEndemic_apply_zero]
    rw [neg_mul, neg_mul, mul_div_cancel₀ _ hαθ]
  have hJ11 : J 1 1 = 0 := by
    simp only [J, sirsiJacobian_apply_one_one, sirsiEndemic_apply_zero]
    rw [mul_div_cancel₀ _ hαθ, sub_self]
  have htr : J.trace = -sirsiEndemicCharA1 μ γ α θ β₃ φ := by
    rw [Matrix.trace_fin_three, hJ11]
    simp only [J, φ, sirsiJacobian_apply_zero_zero, sirsiJacobian_apply_two_two,
      sirsiEndemic_apply_one, sirsiEndemicCharA1_def]; ring
  have hm2 : (J 0 0 * J 1 1 - J 0 1 * J 1 0) + (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
      (J 1 1 * J 2 2 - J 1 2 * J 2 1) = sirsiEndemicCharA2 μ γ α θ β₁ β₂ β₃ φ := by
    rw [hJ01, hJ11]
    simp only [J, φ, sirsiJacobian_apply_zero_zero, sirsiJacobian_apply_zero_two,
      sirsiJacobian_apply_one_zero, sirsiJacobian_apply_one_two, sirsiJacobian_apply_two_zero,
      sirsiJacobian_apply_two_one, sirsiJacobian_apply_two_two, sirsiEndemic_apply_one,
      sirsiEndemicCharA2_def]; ring
  have hdet : J.det = -sirsiEndemicCharA3 μ γ α θ β₁ β₂ β₃ φ := by
    rw [Matrix.det_fin_three, hJ01, hJ11]
    simp only [J, φ, sirsiJacobian_apply_zero_zero, sirsiJacobian_apply_zero_two,
      sirsiJacobian_apply_one_zero, sirsiJacobian_apply_one_two, sirsiJacobian_apply_two_zero,
      sirsiJacobian_apply_two_one, sirsiJacobian_apply_two_two, sirsiEndemic_apply_one,
      sirsiEndemicCharA3_def]; ring
  rw [Matrix.charpoly_fin_three_eq, htr, hm2, hdet, map_neg, map_neg]; ring

/-- Routh–Hurwitz test quantity `b₁ = a₂ - a₃ / a₁` for the endemic characteristic polynomial. -/
noncomputable def sirsiEndemicRouthB1 (μ γ α θ β₁ β₂ β₃ φ : ℝ) : ℝ :=
  sirsiEndemicCharA2 μ γ α θ β₁ β₂ β₃ φ -
    sirsiEndemicCharA3 μ γ α θ β₁ β₂ β₃ φ / sirsiEndemicCharA1 μ γ α θ β₃ φ
theorem sirsiEndemicRouthB1_def (μ γ α θ β₁ β₂ β₃ φ : ℝ) :
    sirsiEndemicRouthB1 μ γ α θ β₁ β₂ β₃ φ = sirsiEndemicCharA2 μ γ α θ β₁ β₂ β₃ φ -
      sirsiEndemicCharA3 μ γ α θ β₁ β₂ β₃ φ / sirsiEndemicCharA1 μ γ α θ β₃ φ := by rfl

/-- Auxiliary Routh–Hurwitz coefficient `c₁ = α * (1 - θ)`. -/
def sirsiEndemicRouthC1 (α θ : ℝ) : ℝ := α * (1 - θ)
theorem sirsiEndemicRouthC1_def (α θ : ℝ) : sirsiEndemicRouthC1 α θ = α * (1 - θ) := by rfl

/-- Auxiliary Routh–Hurwitz coefficient
`c₂ = (β₁ + β₂) * (β₃ + μ) + β₃ ^ 2 + β₃ * γ + 3 * β₃ * μ + γ * μ + 2 * μ ^ 2`. -/
def sirsiEndemicRouthC2 (μ γ β₁ β₂ β₃ : ℝ) : ℝ :=
  (β₁ + β₂) * (β₃ + μ) + β₃ ^ 2 + β₃ * γ + 3 * β₃ * μ + γ * μ + 2 * μ ^ 2
theorem sirsiEndemicRouthC2_def (μ γ β₁ β₂ β₃ : ℝ) :
    sirsiEndemicRouthC2 μ γ β₁ β₂ β₃ =
      (β₁ + β₂) * (β₃ + μ) + β₃ ^ 2 + β₃ * γ + 3 * β₃ * μ + γ * μ + 2 * μ ^ 2 := by rfl

/-- Auxiliary Routh–Hurwitz coefficient
`c₃ = β₁ * γ + β₁ * μ + β₂ * μ + β₃ ^ 2 + 2 * β₃ * γ + 4 * β₃ * μ + γ ^ 2 + 4 * γ * μ +
  4 * μ ^ 2`. -/
def sirsiEndemicRouthC3 (μ γ β₁ β₂ β₃ : ℝ) : ℝ :=
  β₁ * γ + β₁ * μ + β₂ * μ + β₃ ^ 2 + 2 * β₃ * γ + 4 * β₃ * μ + γ ^ 2 + 4 * γ * μ + 4 * μ ^ 2
theorem sirsiEndemicRouthC3_def (μ γ β₁ β₂ β₃ : ℝ) :
    sirsiEndemicRouthC3 μ γ β₁ β₂ β₃ = β₁ * γ + β₁ * μ + β₂ * μ + β₃ ^ 2 + 2 * β₃ * γ +
      4 * β₃ * μ + γ ^ 2 + 4 * γ * μ + 4 * μ ^ 2 := by rfl

/-- Auxiliary Routh–Hurwitz coefficient
`c₄ = β₃ * γ + β₃ * μ + γ ^ 2 + 3 * γ * μ + 2 * μ ^ 2`. -/
def sirsiEndemicRouthC4 (μ γ β₃ : ℝ) : ℝ :=
  β₃ * γ + β₃ * μ + γ ^ 2 + 3 * γ * μ + 2 * μ ^ 2
theorem sirsiEndemicRouthC4_def (μ γ β₃ : ℝ) :
    sirsiEndemicRouthC4 μ γ β₃ = β₃ * γ + β₃ * μ + γ ^ 2 + 3 * γ * μ + 2 * μ ^ 2 := by rfl

/-- **Exact quadratic-in-`φ` factorization of the Routh–Hurwitz quantity `b₁`**: whenever
`a₁ = Papers.arxiv_2104_07402.sirsiEndemicCharA1 μ γ α θ β₃ φ ≠ 0`,
`b₁ = (1 / a₁) * (β₃ + μ) * (φ ^ 2 * c₁ ^ 2 * c₂ + φ * c₁ * c₃ + c₄)`. -/
theorem sirsiEndemicRouthB1_eq {μ γ α θ β₁ β₂ β₃ φ : ℝ}
    (ha₁ : sirsiEndemicCharA1 μ γ α θ β₃ φ ≠ 0) :
    sirsiEndemicRouthB1 μ γ α θ β₁ β₂ β₃ φ = 1 / sirsiEndemicCharA1 μ γ α θ β₃ φ * (β₃ + μ) *
      (φ ^ 2 * sirsiEndemicRouthC1 α θ ^ 2 * sirsiEndemicRouthC2 μ γ β₁ β₂ β₃ +
        φ * sirsiEndemicRouthC1 α θ * sirsiEndemicRouthC3 μ γ β₁ β₂ β₃ +
        sirsiEndemicRouthC4 μ γ β₃) := by
  rw [sirsiEndemicRouthB1_def]; field_simp [ha₁]
  simp only [sirsiEndemicCharA1_def, sirsiEndemicCharA2_def, sirsiEndemicCharA3_def,
    sirsiEndemicRouthC1_def, sirsiEndemicRouthC2_def, sirsiEndemicRouthC3_def,
    sirsiEndemicRouthC4_def]; ring

/-- Strict positivity of `Papers.arxiv_2104_07402.sirsiEndemicRouthC1` when `0 < α` and
`θ < 1`. -/
theorem sirsiEndemicRouthC1_pos {α θ : ℝ} (hα : 0 < α) (hθ : θ < 1) :
    0 < sirsiEndemicRouthC1 α θ := mul_pos hα (sub_pos.mpr hθ)

/-- Strict positivity of `Papers.arxiv_2104_07402.sirsiEndemicRouthC2` under positive
parameters. -/
theorem sirsiEndemicRouthC2_pos {μ γ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) :
    0 < sirsiEndemicRouthC2 μ γ β₁ β₂ β₃ := by
  rw [sirsiEndemicRouthC2_def]
  exact add_pos (add_pos (add_pos (add_pos (add_pos (mul_pos (add_pos hβ₁ hβ₂) (add_pos hβ₃ hμ))
    (sq_pos_of_pos hβ₃)) (mul_pos hβ₃ hγ)) (mul_pos (mul_pos (by norm_num) hβ₃) hμ))
    (mul_pos hγ hμ)) (mul_pos two_pos (sq_pos_of_pos hμ))

/-- Strict positivity of `Papers.arxiv_2104_07402.sirsiEndemicRouthC3` under positive
parameters. -/
theorem sirsiEndemicRouthC3_pos {μ γ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) :
    0 < sirsiEndemicRouthC3 μ γ β₁ β₂ β₃ := by
  rw [sirsiEndemicRouthC3_def]
  exact add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos
    (mul_pos hβ₁ hγ) (mul_pos hβ₁ hμ)) (mul_pos hβ₂ hμ)) (sq_pos_of_pos hβ₃))
    (mul_pos (mul_pos two_pos hβ₃) hγ)) (mul_pos (mul_pos (by norm_num) hβ₃) hμ))
    (sq_pos_of_pos hγ)) (mul_pos (mul_pos (by norm_num) hγ) hμ))
    (mul_pos (by norm_num) (sq_pos_of_pos hμ))

/-- Strict positivity of `Papers.arxiv_2104_07402.sirsiEndemicRouthC4` under positive
parameters. -/
theorem sirsiEndemicRouthC4_pos {μ γ β₃ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (hβ₃ : 0 < β₃) :
    0 < sirsiEndemicRouthC4 μ γ β₃ := by
  rw [sirsiEndemicRouthC4_def]
  exact add_pos (add_pos (add_pos (add_pos (mul_pos hβ₃ hγ) (mul_pos hβ₃ hμ)) (sq_pos_of_pos hγ))
    (mul_pos (mul_pos (by norm_num) hγ) hμ)) (mul_pos two_pos (sq_pos_of_pos hμ))

/-- Strict positivity of `a₁ = Papers.arxiv_2104_07402.sirsiEndemicCharA1` when `0 < φ` and
parameters are positive. -/
theorem sirsiEndemicCharA1_pos {μ γ α θ β₃ φ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1) (hβ₃ : 0 < β₃) (hφ : 0 < φ) :
    0 < sirsiEndemicCharA1 μ γ α θ β₃ φ := by
  rw [sirsiEndemicCharA1_def]
  exact add_pos (add_pos (add_pos (mul_pos (mul_pos (mul_pos hφ hα) (sub_pos.mpr hθ))
    (add_pos hβ₃ hμ)) hβ₃) hγ) (mul_pos two_pos hμ)

/-- Strict positivity of `a₂ = Papers.arxiv_2104_07402.sirsiEndemicCharA2` when `0 < φ` and
parameters are positive. -/
theorem sirsiEndemicCharA2_pos {μ γ α θ β₁ β₂ β₃ φ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α)
    (hθ : θ < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hφ : 0 < φ) :
    0 < sirsiEndemicCharA2 μ γ α θ β₁ β₂ β₃ φ := by
  rw [sirsiEndemicCharA2_def]
  exact mul_pos (add_pos hβ₃ hμ) (add_pos (add_pos hγ hμ) (mul_pos (mul_pos (mul_pos hφ hα)
    (sub_pos.mpr hθ)) (add_pos (add_pos (add_pos (add_pos hβ₁ hβ₂) hβ₃) hγ) (mul_pos two_pos hμ))))

private lemma sirsi_endemic_a3_inner_pos {μ γ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) :
    0 < β₁ * β₃ + β₁ * μ + β₂ * β₃ + β₂ * γ + β₂ * μ + β₃ * γ + β₃ * μ + γ * μ + μ ^ 2 :=
  add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos (add_pos
    (mul_pos hβ₁ hβ₃) (mul_pos hβ₁ hμ)) (mul_pos hβ₂ hβ₃)) (mul_pos hβ₂ hγ))
    (mul_pos hβ₂ hμ)) (mul_pos hβ₃ hγ)) (mul_pos hβ₃ hμ)) (mul_pos hγ hμ)) (sq_pos_of_pos hμ)

/-- Strict positivity of `a₃ = Papers.arxiv_2104_07402.sirsiEndemicCharA3` when `0 < φ` and
parameters are positive. -/
theorem sirsiEndemicCharA3_pos {μ γ α θ β₁ β₂ β₃ φ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α)
    (hθ : θ < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hφ : 0 < φ) :
    0 < sirsiEndemicCharA3 μ γ α θ β₁ β₂ β₃ φ := by
  rw [sirsiEndemicCharA3_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos hφ hα) (sub_pos.mpr hθ)) (add_pos hβ₃ hμ))
    (sirsi_endemic_a3_inner_pos hμ hγ hβ₁ hβ₂ hβ₃)

/-- Strict positivity of the Routh–Hurwitz test quantity
`b₁ = Papers.arxiv_2104_07402.sirsiEndemicRouthB1` when `0 < φ` and parameters are positive. -/
theorem sirsiEndemicRouthB1_pos {μ γ α θ β₁ β₂ β₃ φ : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α)
    (hθ : θ < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hφ : 0 < φ) :
    0 < sirsiEndemicRouthB1 μ γ α θ β₁ β₂ β₃ φ := by
  have ha₁ := sirsiEndemicCharA1_pos hμ hγ hα hθ hβ₃ hφ
  have hc₁ := sirsiEndemicRouthC1_pos hα hθ
  have hc₂ := sirsiEndemicRouthC2_pos hμ hγ hβ₁ hβ₂ hβ₃
  have hc₃ := sirsiEndemicRouthC3_pos hμ hγ hβ₁ hβ₂ hβ₃
  have hc₄ := sirsiEndemicRouthC4_pos hμ hγ hβ₃
  rw [sirsiEndemicRouthB1_eq ha₁.ne']
  exact mul_pos (mul_pos (one_div_pos.mpr ha₁) (add_pos hβ₃ hμ))
    (add_pos (add_pos (mul_pos (mul_pos (sq_pos_of_pos hφ) (sq_pos_of_pos hc₁)) hc₂)
      (mul_pos (mul_pos hφ hc₁) hc₃)) hc₄)

/-- **Hurwitz stability of `Papers.arxiv_2104_07402.sirsiJacobian` at
`Papers.arxiv_2104_07402.sirsiEndemic` when `0 < φ`**: for positive parameters and
`0 < Papers.arxiv_2104_07402.sirsiVarphi μ γ α θ β₁ β₂ β₃`, the endemic Jacobian is Hurwitz
stable by the cubic Routh–Hurwitz criterion. -/
theorem isHurwitzStable_sirsiJacobian_sirsiEndemic_of_varphi_pos {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (hφ : 0 < sirsiVarphi μ γ α θ β₁ β₂ β₃) :
    (sirsiJacobian μ γ α θ β₁ β₂ β₃ (sirsiEndemic μ γ α θ β₁ β₂ β₃)).IsHurwitzStable := by
  have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
  have ha₁ := sirsiEndemicCharA1_pos hμ hγ hα hθ hβ₃ hφ
  have ha₂ := sirsiEndemicCharA2_pos hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hφ
  have ha₃ := sirsiEndemicCharA3_pos hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hφ
  have hb₁ := sirsiEndemicRouthB1_pos hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hφ
  rw [sirsiEndemicRouthB1_def, sub_pos, div_lt_iff₀' ha₁] at hb₁
  exact Matrix.isHurwitzStable_fin_three_of_routhHurwitz
    (charpoly_sirsiJacobian_sirsiEndemic hαθ.ne') ha₁ ha₂ ha₃ hb₁

/-- **Hurwitz stability of `Papers.arxiv_2104_07402.sirsiJacobian` at
`Papers.arxiv_2104_07402.sirsiEndemic` when $R_0 > 1$**: for positive parameters with
`1 < Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂`, the endemic Jacobian is
Hurwitz stable. -/
theorem isHurwitzStable_sirsiJacobian_sirsiEndemic {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (hR₀ : 1 < sirsiBasicReproductionNumber μ α θ β₁ β₂) :
    (sirsiJacobian μ γ α θ β₁ β₂ β₃ (sirsiEndemic μ γ α θ β₁ β₂ β₃)).IsHurwitzStable :=
  isHurwitzStable_sirsiJacobian_sirsiEndemic_of_varphi_pos hμ hγ hα hθ hβ₁ hβ₂ hβ₃
    ((sirsiVarphi_pos_iff hμ hγ hα hθ hβ₁ hβ₂ hβ₃).mpr hR₀)

/-- **Necessary and sufficient Hurwitz stability condition at
`Papers.arxiv_2104_07402.sirsiEndemic`**: under positive parameters,
`Papers.arxiv_2104_07402.sirsiJacobian` at $P_{e1}$ is Hurwitz stable if and only if
`1 < Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂`. -/
theorem isHurwitzStable_sirsiJacobian_sirsiEndemic_iff {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) :
    (sirsiJacobian μ γ α θ β₁ β₂ β₃ (sirsiEndemic μ γ α θ β₁ β₂ β₃)).IsHurwitzStable ↔
      1 < sirsiBasicReproductionNumber μ α θ β₁ β₂ := by
  refine ⟨fun hJ ↦ ?_, isHurwitzStable_sirsiJacobian_sirsiEndemic hμ hγ hα hθ hβ₁ hβ₂ hβ₃⟩
  have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
  obtain ⟨-, -, ha₃, -⟩ :=
    (Matrix.isHurwitzStable_fin_three_iff_of_charpoly
      (charpoly_sirsiJacobian_sirsiEndemic hαθ.ne')).mp hJ
  rw [sirsiEndemicCharA3_def] at ha₃
  have hfac_pos := mul_pos (mul_pos hαθ (add_pos hβ₃ hμ))
    (sirsi_endemic_a3_inner_pos hμ hγ hβ₁ hβ₂ hβ₃)
  have hφ_pos : 0 < sirsiVarphi μ γ α θ β₁ β₂ β₃ :=
    pos_of_mul_pos_left (by simpa only [mul_assoc] using ha₃) hfac_pos.le
  exact (sirsiVarphi_pos_iff hμ hγ hα hθ hβ₁ hβ₂ hβ₃).mp hφ_pos

/-- **Nonlinear local asymptotic and exponential stability of $P_{e1}$ when `0 < φ`**: under
positive parameters with `0 < Papers.arxiv_2104_07402.sirsiVarphi μ γ α θ β₁ β₂ β₃`, the endemic
equilibrium `Papers.arxiv_2104_07402.sirsiEndemic` is locally asymptotically stable on
`EuclideanSpace ℝ (Fin 3)` and both exponentially and asymptotically stable on
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem isLocallyAsymptoticallyStable_sirsiEndemic_of_varphi_pos {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ₃ : 0 < β₃) (hφ : 0 < sirsiVarphi μ γ α θ β₁ β₂ β₃) :
    let pe := sirsiEndemic μ γ α θ β₁ β₂ β₃
    IsLocallyAsymptoticallyStable (sirsiReducedField μ γ α θ β₁ β₂ β₃) pe ∧
      IsExpStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex pe ∧
      IsAsympStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex pe := by
  intro pe
  have h := isLocallyAsymptoticallyStable_of_hasFDerivAt_toEuclideanCLM_isHurwitzStable
    (sirsiReducedField_sirsiEndemic (mul_pos hα (sub_pos.mpr hθ)).ne'
      (sirsi_endemic_denom_pos hμ hγ hβ₁ hβ₂ hβ₃).ne')
    (hasFDerivAt_sirsiReducedField μ γ α θ β₁ β₂ β₃ pe)
    (isHurwitzStable_sirsiJacobian_sirsiEndemic_of_varphi_pos hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hφ)
  exact ⟨h.1, h.2 sirsiReducedSimplex⟩

/-- **Nonlinear local asymptotic and exponential stability of $P_{e1}$ when $R_0 > 1$**: under
positive parameters with `1 < Papers.arxiv_2104_07402.sirsiBasicReproductionNumber μ α θ β₁ β₂`,
the endemic equilibrium `Papers.arxiv_2104_07402.sirsiEndemic` is locally asymptotically stable on
`EuclideanSpace ℝ (Fin 3)` and both exponentially and asymptotically stable on
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem isLocallyAsymptoticallyStable_sirsiEndemic {μ γ α θ β₁ β₂ β₃ : ℝ} (hμ : 0 < μ)
    (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (hR₀ : 1 < sirsiBasicReproductionNumber μ α θ β₁ β₂) :
    let pe := sirsiEndemic μ γ α θ β₁ β₂ β₃
    IsLocallyAsymptoticallyStable (sirsiReducedField μ γ α θ β₁ β₂ β₃) pe ∧
      IsExpStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex pe ∧
      IsAsympStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex pe :=
  isLocallyAsymptoticallyStable_sirsiEndemic_of_varphi_pos hμ hγ hα hθ hβ₁ hβ₂ hβ₃
    ((sirsiVarphi_pos_iff hμ hγ hα hθ hβ₁ hβ₂ hβ₃).mpr hR₀)

/-- **Concrete three-regime epidemiological witness**: at positive rates
`μ = 1 / 100`, `γ = 1 / 10`, `α = 1 / 2`, `β₁ = 1 / 10`, `β₂ = 1 / 20`, `β₃ = 1 / 10`, varying
the social-distancing index `θ ∈ (0, 1)` across `4 / 5`, `17 / 25`, and `1 / 5` realizes:
1. the subcritical regime (`R₀ = 5 / 8 < 1`) where $P_{df1}$ is locally asymptotically and
   simplex-exponentially stable;
2. the critical bifurcation threshold (`R₀ = 1`) where $P_{e1} = P_{df1}$ and $P_{df1}$ is
   Lyapunov stable relative to `Papers.arxiv_2104_07402.sirsiReducedSimplex`; and
3. the supercritical endemic regime (`R₀ = 5 / 2 > 1`) where $P_{df1}$ is Lyapunov unstable on
   `Papers.arxiv_2104_07402.sirsiReducedSimplex`, $P_{e1}$ lies strictly inside the infected
   region of `Papers.arxiv_2104_07402.sirsiReducedSimplex`, and $P_{e1}$ is locally asymptotically
   and simplex-exponentially stable. -/
theorem sirsiEquilibria_three_regimes_witness :
    let μ : ℝ := 1 / 100; let γ : ℝ := 1 / 10; let α : ℝ := 1 / 2
    let β₁ : ℝ := 1 / 10; let β₂ : ℝ := 1 / 20; let β₃ : ℝ := 1 / 10
    (sirsiBasicReproductionNumber μ α (4 / 5) β₁ β₂ = 5 / 8 ∧
      IsLocallyAsymptoticallyStable (sirsiReducedField μ γ α (4 / 5) β₁ β₂ β₃) sirsiDiseaseFree ∧
      IsExpStableOn (sirsiReducedField μ γ α (4 / 5) β₁ β₂ β₃)
        sirsiReducedSimplex sirsiDiseaseFree) ∧
    (sirsiBasicReproductionNumber μ α (17 / 25) β₁ β₂ = 1 ∧
      sirsiEndemic μ γ α (17 / 25) β₁ β₂ β₃ = sirsiDiseaseFree ∧
      IsLyapunovStableOn (sirsiReducedField μ γ α (17 / 25) β₁ β₂ β₃)
        sirsiReducedSimplex sirsiDiseaseFree) ∧
    (sirsiBasicReproductionNumber μ α (1 / 5) β₁ β₂ = 5 / 2 ∧
      ¬ IsLyapunovStableOn (sirsiReducedField μ γ α (1 / 5) β₁ β₂ β₃)
        sirsiReducedSimplex sirsiDiseaseFree ∧
      sirsiEndemic μ γ α (1 / 5) β₁ β₂ β₃ ∈ sirsiReducedSimplex ∧
      0 < sirsiEndemic μ γ α (1 / 5) β₁ β₂ β₃ 1 ∧
      IsLocallyAsymptoticallyStable (sirsiReducedField μ γ α (1 / 5) β₁ β₂ β₃)
        (sirsiEndemic μ γ α (1 / 5) β₁ β₂ β₃) ∧
      IsExpStableOn (sirsiReducedField μ γ α (1 / 5) β₁ β₂ β₃) sirsiReducedSimplex
        (sirsiEndemic μ γ α (1 / 5) β₁ β₂ β₃)) := by
  intro μ γ α β₁ β₂ β₃
  obtain ⟨hμ, hγ, hα, hβ₁, hβ₂, hβ₃⟩ :
      0 < μ ∧ 0 < γ ∧ 0 < α ∧ 0 < β₁ ∧ 0 < β₂ ∧ 0 < β₃ := by norm_num [μ, γ, α, β₁, β₂, β₃]
  have hR_sub : sirsiBasicReproductionNumber μ α (4 / 5) β₁ β₂ = 5 / 8 := by
    rw [sirsiBasicReproductionNumber_def]; norm_num [μ, α, β₁, β₂]
  have hR_crit : sirsiBasicReproductionNumber μ α (17 / 25) β₁ β₂ = 1 := by
    rw [sirsiBasicReproductionNumber_def]; norm_num [μ, α, β₁, β₂]
  have hR_sup : sirsiBasicReproductionNumber μ α (1 / 5) β₁ β₂ = 5 / 2 := by
    rw [sirsiBasicReproductionNumber_def]; norm_num [μ, α, β₁, β₂]
  have hsub := isLocallyAsymptoticallyStable_sirsiDiseaseFree
    (add_pos hμ hγ) (add_pos hβ₃ hμ) (add_pos (add_pos hβ₁ hβ₂) hμ) (by rw [hR_sub]; norm_num)
  have hcrit_lyap := isLyapunovStableOn_sirsiDiseaseFree_of_R0_eq_one (γ := γ) (β₃ := β₃)
    hμ hγ.le hβ₁.le hβ₂.le hβ₃.le hR_crit
  have hsup_inst := not_isLyapunovStable_sirsiDiseaseFree_of_one_lt_R0 (γ := γ) (β₃ := β₃)
    hμ.le hγ.le hβ₁.le hβ₂.le hβ₃.le (add_pos (add_pos hβ₁ hβ₂) hμ) (by rw [hR_sup]; norm_num)
  have h15 : (1 / 5 : ℝ) < 1 := by norm_num
  have hsup_mem := (sirsiEndemic_mem_sirsiReducedSimplex_and_pos_iff hμ hγ hα h15 hβ₁ hβ₂ hβ₃).mpr
    (by rw [hR_sup]; norm_num)
  have hsup_stab := isLocallyAsymptoticallyStable_sirsiEndemic hμ hγ hα h15 hβ₁ hβ₂ hβ₃
    (by rw [hR_sup]; norm_num)
  exact ⟨⟨hR_sub, hsub.1, hsub.2.1⟩,
    ⟨hR_crit, (sirsiEndemic_eq_sirsiDiseaseFree_iff ..).mpr hR_crit, hcrit_lyap⟩,
    ⟨hR_sup, hsup_inst.1, hsup_mem.1, hsup_mem.2, hsup_stab.1, hsup_stab.2.1⟩⟩

end EndemicStability

end Papers.arxiv_2104_07402

end
