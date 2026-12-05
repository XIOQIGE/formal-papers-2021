module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani,
"Broadening the convergence domain of Seventh-order method satisfying Lipschitz and Hölder
conditions", arXiv:2112.04080v1, https://arxiv.org/abs/2112.04080v1. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_04080.HolderConvergence

/-!
# Local Convergence under Lipschitz Conditions (Section 2)

This module defines the Lipschitz scalar majorant functions `lipEta1`, `lipEta2`, `lipEta3`,
`lipEta4`, `lipP`, `lipH1`--`lipH4` and radii `lipRho1`, `lipRho2`, `lipRho3`, `lipRho4`,
`lipRho` of Section 2 (`\label{eqn:31}`--`\label{eqn:39}` in
`main.tex`), proves exact equality with the `q = 1` specialization
and establishes Theorem `\label{thm:31}` (`lip_local_convergence`) directly from
`holder_local_convergence` at `q = 1`.

## Main declarations

- **Lipschitz scalar majorants and radii**:
  - `lipEta1`, `lipP`, `lipEta2`, `lipEta3`, `lipEta4`, `lipH1`--`lipH4`.
  - `lipRho1`, `lipRho2`, `lipRho3`, `lipRho4`, `lipRho`.
  - `lipEta1_eq_holderMu1`, `lipEta2_eq_holderMu2`, `lipEta3_eq_holderMu3`,
    `lipEta4_eq_holderMu4`, `lipRho1_eq_holderRho1`, `lipRho2_eq_holderRho2`,
    `lipRho3_eq_holderRho3`, `lipRho4_eq_holderRho4`, `lipRho_eq_holderRho`.
  - `lipRho_chain`, `lipEta_all_lt_one`.
- **Main theorem**:
  - `lip_local_convergence`: local convergence, well-definedness, substep and iterate error
    bounds, and uniqueness in `D ∩ closedBall x* ϱ` for `ϱ ∈ [ρ, 1 / ψ₀)`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2112.04080v1`):
- Lipschitz scalar majorants and convergence radii: `lipEta1`--`lipEta4`, `lipP`,
  `lipH1`--`lipH4`, `lipRho1`--`lipRho4`, `lipRho`, `lipRho_chain`.
- Theorem 2.1: `lip_local_convergence`.
-/

@[expose] public section

open Set Metric Filter Topology Real

namespace Papers.arxiv_2112_04080.SeventhOrderConvergence

/-! ### 1. Lipschitz Scalar Majorants and Identification with `q = 1` -/

/-- First Lipschitz scalar majorant `η₁(a)`. -/
noncomputable def lipEta1 (ψ₀ ψ a : ℝ) : ℝ :=
  (1 / (1 - ψ₀ * a)) * (ψ * a / 2 + (1 + (ψ₀ / 2) * a) / 2)

/-- Auxiliary Lipschitz function `p(a) = ψ₀ * η₁(a) * a`. -/
noncomputable def lipP (ψ₀ ψ a : ℝ) : ℝ :=
  ψ₀ * lipEta1 ψ₀ ψ a * a

/-- Second Lipschitz scalar majorant `η₂(a)`. -/
noncomputable def lipEta2 (ψ₀ ψ a : ℝ) : ℝ :=
  (1 / (1 - ψ₀ * a)) *
    (ψ * a / 2 + ψ * (1 + lipEta1 ψ₀ ψ a) * ((ψ₀ / 2) * a + 1) * a / (1 - lipP ψ₀ ψ a))

/-- Third Lipschitz scalar majorant `η₃(a)`. -/
noncomputable def lipEta3 (ψ₀ ψ a : ℝ) : ℝ :=
  (ψ * lipEta2 ψ₀ ψ a * a / (2 * (1 - ψ₀ * lipEta2 ψ₀ ψ a * a)) +
    (1 / (1 - ψ₀ * lipEta2 ψ₀ ψ a * a)) * ψ * (lipEta1 ψ₀ ψ a + lipEta2 ψ₀ ψ a) *
      ((1 / (1 - lipP ψ₀ ψ a)) * (1 + (ψ₀ / 2) * lipEta2 ψ₀ ψ a * a) * a) +
    (1 / (1 - ψ₀ * a)) * (ψ * (a + lipEta1 ψ₀ ψ a * a) / (1 - lipP ψ₀ ψ a)) *
      (1 + (ψ₀ / 2) * lipEta2 ψ₀ ψ a * a)) * lipEta2 ψ₀ ψ a

/-- Fourth Lipschitz scalar majorant `η₄(a)`. -/
noncomputable def lipEta4 (ψ₀ ψ a : ℝ) : ℝ :=
  (ψ * lipEta3 ψ₀ ψ a * a / (2 * (1 - ψ₀ * lipEta3 ψ₀ ψ a * a)) +
    (1 / (1 - ψ₀ * lipEta3 ψ₀ ψ a * a)) * ψ * (lipEta1 ψ₀ ψ a + lipEta3 ψ₀ ψ a) *
      ((1 / (1 - lipP ψ₀ ψ a)) * (1 + (ψ₀ / 2) * lipEta3 ψ₀ ψ a * a) * a) +
    (1 / (1 - ψ₀ * a)) * (ψ * (a + lipEta1 ψ₀ ψ a * a) / (1 - lipP ψ₀ ψ a)) *
      (1 + (ψ₀ / 2) * lipEta3 ψ₀ ψ a * a)) * lipEta3 ψ₀ ψ a

/-- Shifted Lipschitz scalar function `H₁(a) = η₁(a) - 1`. -/
noncomputable def lipH1 (ψ₀ ψ a : ℝ) : ℝ := lipEta1 ψ₀ ψ a - 1
/-- Shifted Lipschitz scalar function `H₂(a) = η₂(a) - 1`. -/
noncomputable def lipH2 (ψ₀ ψ a : ℝ) : ℝ := lipEta2 ψ₀ ψ a - 1
/-- Shifted Lipschitz scalar function `H₃(a) = η₃(a) - 1`. -/
noncomputable def lipH3 (ψ₀ ψ a : ℝ) : ℝ := lipEta3 ψ₀ ψ a - 1
/-- Shifted Lipschitz scalar function `H₄(a) = η₄(a) - 1`. -/
noncomputable def lipH4 (ψ₀ ψ a : ℝ) : ℝ := lipEta4 ψ₀ ψ a - 1

/-- First Lipschitz convergence radius `ρ₁ = 2 / (2ψ + 5ψ₀)`. -/
noncomputable def lipRho1 (ψ₀ ψ : ℝ) : ℝ :=
  2 / (2 * ψ + 5 * ψ₀)

/-- Second Lipschitz convergence radius `ρ₂`: smallest positive root of `H₂(a) = 0` on `[0, ρ₁]`. -/
noncomputable def lipRho2 (ψ₀ ψ : ℝ) : ℝ :=
  sInf {a ∈ Icc (0 : ℝ) (lipRho1 ψ₀ ψ) | lipH2 ψ₀ ψ a = 0}

/-- Third Lipschitz convergence radius `ρ₃`: smallest positive root of `H₃(a) = 0` on `[0, ρ₂]`. -/
noncomputable def lipRho3 (ψ₀ ψ : ℝ) : ℝ :=
  sInf {a ∈ Icc (0 : ℝ) (lipRho2 ψ₀ ψ) | lipH3 ψ₀ ψ a = 0}

/-- Fourth Lipschitz convergence radius `ρ₄`: smallest positive root of `H₄(a) = 0` on `[0, ρ₃]`. -/
noncomputable def lipRho4 (ψ₀ ψ : ℝ) : ℝ :=
  sInf {a ∈ Icc (0 : ℝ) (lipRho3 ψ₀ ψ) | lipH4 ψ₀ ψ a = 0}

/-- Overall Lipschitz convergence radius `ρ = min {ρ₁, ρ₂, ρ₃, ρ₄}`. -/
noncomputable def lipRho (ψ₀ ψ : ℝ) : ℝ :=
  min (min (lipRho1 ψ₀ ψ) (lipRho2 ψ₀ ψ))
    (min (lipRho3 ψ₀ ψ) (lipRho4 ψ₀ ψ))

theorem lipEta1_def (ψ₀ ψ a : ℝ) :
    lipEta1 ψ₀ ψ a = (1 / (1 - ψ₀ * a)) * (ψ * a / 2 + (1 + (ψ₀ / 2) * a) / 2) := rfl

theorem lipP_def (ψ₀ ψ a : ℝ) : lipP ψ₀ ψ a = ψ₀ * lipEta1 ψ₀ ψ a * a := rfl

theorem lipEta2_def (ψ₀ ψ a : ℝ) :
    lipEta2 ψ₀ ψ a =
      (1 / (1 - ψ₀ * a)) *
        (ψ * a / 2 + ψ * (1 + lipEta1 ψ₀ ψ a) * ((ψ₀ / 2) * a + 1) * a / (1 - lipP ψ₀ ψ a)) :=
  rfl

theorem lipEta3_def (ψ₀ ψ a : ℝ) :
    lipEta3 ψ₀ ψ a =
      (ψ * lipEta2 ψ₀ ψ a * a / (2 * (1 - ψ₀ * lipEta2 ψ₀ ψ a * a)) +
        (1 / (1 - ψ₀ * lipEta2 ψ₀ ψ a * a)) * ψ * (lipEta1 ψ₀ ψ a + lipEta2 ψ₀ ψ a) *
          ((1 / (1 - lipP ψ₀ ψ a)) * (1 + (ψ₀ / 2) * lipEta2 ψ₀ ψ a * a) * a) +
        (1 / (1 - ψ₀ * a)) * (ψ * (a + lipEta1 ψ₀ ψ a * a) / (1 - lipP ψ₀ ψ a)) *
          (1 + (ψ₀ / 2) * lipEta2 ψ₀ ψ a * a)) * lipEta2 ψ₀ ψ a :=
  rfl

theorem lipEta4_def (ψ₀ ψ a : ℝ) :
    lipEta4 ψ₀ ψ a =
      (ψ * lipEta3 ψ₀ ψ a * a / (2 * (1 - ψ₀ * lipEta3 ψ₀ ψ a * a)) +
        (1 / (1 - ψ₀ * lipEta3 ψ₀ ψ a * a)) * ψ * (lipEta1 ψ₀ ψ a + lipEta3 ψ₀ ψ a) *
          ((1 / (1 - lipP ψ₀ ψ a)) * (1 + (ψ₀ / 2) * lipEta3 ψ₀ ψ a * a) * a) +
        (1 / (1 - ψ₀ * a)) * (ψ * (a + lipEta1 ψ₀ ψ a * a) / (1 - lipP ψ₀ ψ a)) *
          (1 + (ψ₀ / 2) * lipEta3 ψ₀ ψ a * a)) * lipEta3 ψ₀ ψ a :=
  rfl

@[simp, grind =] theorem lipH1_def (ψ₀ ψ a : ℝ) : lipH1 ψ₀ ψ a = lipEta1 ψ₀ ψ a - 1 := rfl
@[simp, grind =] theorem lipH2_def (ψ₀ ψ a : ℝ) : lipH2 ψ₀ ψ a = lipEta2 ψ₀ ψ a - 1 := rfl
@[simp, grind =] theorem lipH3_def (ψ₀ ψ a : ℝ) : lipH3 ψ₀ ψ a = lipEta3 ψ₀ ψ a - 1 := rfl
@[simp, grind =] theorem lipH4_def (ψ₀ ψ a : ℝ) : lipH4 ψ₀ ψ a = lipEta4 ψ₀ ψ a - 1 := rfl

theorem lipRho1_def (ψ₀ ψ : ℝ) : lipRho1 ψ₀ ψ = 2 / (2 * ψ + 5 * ψ₀) := rfl

theorem lipRho2_def (ψ₀ ψ : ℝ) :
    lipRho2 ψ₀ ψ = sInf {a ∈ Icc (0 : ℝ) (lipRho1 ψ₀ ψ) | lipH2 ψ₀ ψ a = 0} := rfl

theorem lipRho3_def (ψ₀ ψ : ℝ) :
    lipRho3 ψ₀ ψ = sInf {a ∈ Icc (0 : ℝ) (lipRho2 ψ₀ ψ) | lipH3 ψ₀ ψ a = 0} := rfl

theorem lipRho4_def (ψ₀ ψ : ℝ) :
    lipRho4 ψ₀ ψ = sInf {a ∈ Icc (0 : ℝ) (lipRho3 ψ₀ ψ) | lipH4 ψ₀ ψ a = 0} := rfl

theorem lipRho_def (ψ₀ ψ : ℝ) :
    lipRho ψ₀ ψ =
      min (min (lipRho1 ψ₀ ψ) (lipRho2 ψ₀ ψ))
        (min (lipRho3 ψ₀ ψ) (lipRho4 ψ₀ ψ)) := rfl

@[simp, grind =]
theorem lipEta1_eq_holderMu1 (ψ₀ ψ a : ℝ) :
    lipEta1 ψ₀ ψ a = holderMu1 ψ₀ ψ 1 a := by
  simp only [lipEta1, holderMu1_def, Real.rpow_one]
  ring

@[simp, grind =]
theorem lipP_eq_holderP (ψ₀ ψ a : ℝ) :
    lipP ψ₀ ψ a = holderP ψ₀ ψ 1 a := by
  simp only [lipP, holderP_def, lipEta1_eq_holderMu1, Real.rpow_one]

@[simp, grind =]
theorem lipEta2_eq_holderMu2 (ψ₀ ψ a : ℝ) :
    lipEta2 ψ₀ ψ a = holderMu2 ψ₀ ψ 1 a := by
  simp only [lipEta2, holderMu2_def, lipEta1_eq_holderMu1, lipP_eq_holderP, Real.rpow_one]
  ring

@[simp, grind =]
theorem lipEta3_eq_holderMu3 (ψ₀ ψ a : ℝ) :
    lipEta3 ψ₀ ψ a = holderMu3 ψ₀ ψ 1 a := by
  simp only [lipEta3, holderMu3_def, holderStepAmp_def, lipEta1_eq_holderMu1,
    lipEta2_eq_holderMu2, lipP_eq_holderP, Real.rpow_one]
  ring

@[simp, grind =]
theorem lipEta4_eq_holderMu4 (ψ₀ ψ a : ℝ) :
    lipEta4 ψ₀ ψ a = holderMu4 ψ₀ ψ 1 a := by
  simp only [lipEta4, holderMu4_def, holderStepAmp_def, lipEta1_eq_holderMu1,
    lipEta3_eq_holderMu3, lipP_eq_holderP, Real.rpow_one]
  ring

@[simp, grind =]
theorem lipRho1_eq_holderRho1 (ψ₀ ψ : ℝ) :
    lipRho1 ψ₀ ψ = holderRho1 ψ₀ ψ 1 := by
  simp only [lipRho1, holderRho1_def, div_one, Real.rpow_one]
  ring

@[simp, grind =]
theorem lipRho2_eq_holderRho2 (ψ₀ ψ : ℝ) :
    lipRho2 ψ₀ ψ = holderRho2 ψ₀ ψ 1 := by
  simp only [lipRho2, holderRho2_def, lipH2, holderM2_def, lipEta2_eq_holderMu2,
    lipRho1_eq_holderRho1]

@[simp, grind =]
theorem lipRho3_eq_holderRho3 (ψ₀ ψ : ℝ) :
    lipRho3 ψ₀ ψ = holderRho3 ψ₀ ψ 1 := by
  simp only [lipRho3, holderRho3_def, lipH3, holderM3_def, lipEta3_eq_holderMu3,
    lipRho2_eq_holderRho2]

@[simp, grind =]
theorem lipRho4_eq_holderRho4 (ψ₀ ψ : ℝ) :
    lipRho4 ψ₀ ψ = holderRho4 ψ₀ ψ 1 := by
  simp only [lipRho4, holderRho4_def, lipH4, holderM4_def, lipEta4_eq_holderMu4,
    lipRho3_eq_holderRho3]

@[simp, grind =]
theorem lipRho_eq_holderRho (ψ₀ ψ : ℝ) :
    lipRho ψ₀ ψ = holderRho ψ₀ ψ 1 := by
  simp only [lipRho, holderRho_def, lipRho1_eq_holderRho1, lipRho2_eq_holderRho2,
    lipRho3_eq_holderRho3, lipRho4_eq_holderRho4]

/-- Strict ordering chain `0 < ρ = ρ₄ < ρ₃ < ρ₂ < ρ₁ < 1 / ψ₀`. -/
theorem lipRho_chain {ψ₀ ψ : ℝ} (hψ₀ : 0 < ψ₀) (hψ₀ψ : ψ₀ ≤ ψ) :
    0 < lipRho ψ₀ ψ ∧
      lipRho ψ₀ ψ < lipRho3 ψ₀ ψ ∧
      lipRho3 ψ₀ ψ < lipRho2 ψ₀ ψ ∧
      lipRho2 ψ₀ ψ < lipRho1 ψ₀ ψ ∧
      lipRho1 ψ₀ ψ < 1 / ψ₀ := by
  simpa only [lipRho_eq_holderRho, lipRho3_eq_holderRho3, lipRho2_eq_holderRho2,
    lipRho1_eq_holderRho1, div_one, Real.rpow_one] using
    holderRho_chain hψ₀ hψ₀ψ zero_lt_one

/-- On `[0, ρ)`, all four Lipschitz scalar majorants satisfy `0 ≤ ηᵢ(a) < 1`. -/
theorem lipEta_all_lt_one {ψ₀ ψ a : ℝ} (hψ₀ : 0 < ψ₀) (hψ₀ψ : ψ₀ ≤ ψ)
    (ha0 : 0 ≤ a) (ha : a < lipRho ψ₀ ψ) :
    (0 ≤ lipEta1 ψ₀ ψ a ∧ lipEta1 ψ₀ ψ a < 1) ∧
      (0 ≤ lipEta2 ψ₀ ψ a ∧ lipEta2 ψ₀ ψ a < 1) ∧
      (0 ≤ lipEta3 ψ₀ ψ a ∧ lipEta3 ψ₀ ψ a < 1) ∧
      (0 ≤ lipEta4 ψ₀ ψ a ∧ lipEta4 ψ₀ ψ a < 1) := by
  rw [lipRho_eq_holderRho] at ha
  simpa only [lipEta1_eq_holderMu1, lipEta2_eq_holderMu2, lipEta3_eq_holderMu3,
    lipEta4_eq_holderMu4] using
    holderMu_all_lt_one hψ₀ hψ₀ψ zero_lt_one ha0 ha

/-- The minimum Lipschitz radius `lipRho` coincides with `lipRho4`. -/
theorem lipRho_eq_rho4 {ψ₀ ψ : ℝ} (hψ₀ : 0 < ψ₀) (hψ₀ψ : ψ₀ ≤ ψ) :
    lipRho ψ₀ ψ = lipRho4 ψ₀ ψ := by
  simpa only [lipRho_eq_holderRho, lipRho4_eq_holderRho4] using
    holderRho_eq_rho4 hψ₀ hψ₀ψ zero_lt_one

/-- Lower-bound bracketing for `lipRho2`: `η₂(a) < 1` on `[0, ρ₁]` implies `a < ρ₂`. -/
theorem lipRho2_gt_of_lt_one {ψ₀ ψ a : ℝ} (hψ₀ : 0 < ψ₀) (hψ₀ψ : ψ₀ ≤ ψ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ lipRho1 ψ₀ ψ) (hlt : lipEta2 ψ₀ ψ a < 1) :
    a < lipRho2 ψ₀ ψ := by
  rw [lipRho2_eq_holderRho2]
  rw [lipRho1_eq_holderRho1] at ha1
  rw [lipEta2_eq_holderMu2] at hlt
  exact holderRho2_gt_of_lt_one hψ₀ hψ₀ψ zero_lt_one ha0 ha1 hlt

/-- Upper-bound bracketing for `lipRho2`: `1 < η₂(b)` on `[0, ρ₁]` implies `ρ₂ < b`. -/
theorem lipRho2_lt_of_one_lt {ψ₀ ψ b : ℝ} (hψ₀ : 0 < ψ₀) (hψ₀ψ : ψ₀ ≤ ψ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ lipRho1 ψ₀ ψ) (hgt : 1 < lipEta2 ψ₀ ψ b) :
    lipRho2 ψ₀ ψ < b := by
  rw [lipRho2_eq_holderRho2]
  rw [lipRho1_eq_holderRho1] at hb1
  rw [lipEta2_eq_holderMu2] at hgt
  exact holderRho2_lt_of_one_lt hψ₀ hψ₀ψ zero_lt_one hb0 hb1 hgt

/-- Lower-bound bracketing for `lipRho3`: `η₃(a) < 1` on `[0, ρ₂]` implies `a < ρ₃`. -/
theorem lipRho3_gt_of_lt_one {ψ₀ ψ a : ℝ} (hψ₀ : 0 < ψ₀) (hψ₀ψ : ψ₀ ≤ ψ)
    (ha0 : 0 ≤ a) (ha2 : a ≤ lipRho2 ψ₀ ψ) (hlt : lipEta3 ψ₀ ψ a < 1) :
    a < lipRho3 ψ₀ ψ := by
  rw [lipRho3_eq_holderRho3]
  rw [lipRho2_eq_holderRho2] at ha2
  rw [lipEta3_eq_holderMu3] at hlt
  exact holderRho3_gt_of_lt_one hψ₀ hψ₀ψ zero_lt_one ha0 ha2 hlt

/-- Upper-bound bracketing for `lipRho3`: `1 < η₃(b)` on `[0, ρ₂]` implies `ρ₃ < b`. -/
theorem lipRho3_lt_of_one_lt {ψ₀ ψ b : ℝ} (hψ₀ : 0 < ψ₀) (hψ₀ψ : ψ₀ ≤ ψ)
    (hb0 : 0 ≤ b) (hb2 : b ≤ lipRho2 ψ₀ ψ) (hgt : 1 < lipEta3 ψ₀ ψ b) :
    lipRho3 ψ₀ ψ < b := by
  rw [lipRho3_eq_holderRho3]
  rw [lipRho2_eq_holderRho2] at hb2
  rw [lipEta3_eq_holderMu3] at hgt
  exact holderRho3_lt_of_one_lt hψ₀ hψ₀ψ zero_lt_one hb0 hb2 hgt

/-- Lower-bound bracketing for `lipRho4`: `η₄(a) < 1` on `[0, ρ₃]` implies `a < ρ₄`. -/
theorem lipRho4_gt_of_lt_one {ψ₀ ψ a : ℝ} (hψ₀ : 0 < ψ₀) (hψ₀ψ : ψ₀ ≤ ψ)
    (ha0 : 0 ≤ a) (ha3 : a ≤ lipRho3 ψ₀ ψ) (hlt : lipEta4 ψ₀ ψ a < 1) :
    a < lipRho4 ψ₀ ψ := by
  rw [lipRho4_eq_holderRho4]
  rw [lipRho3_eq_holderRho3] at ha3
  rw [lipEta4_eq_holderMu4] at hlt
  exact holderRho4_gt_of_lt_one hψ₀ hψ₀ψ zero_lt_one ha0 ha3 hlt

/-- Upper-bound bracketing for `lipRho4`: `1 < η₄(b)` on `[0, ρ₃]` implies `ρ₄ < b`. -/
theorem lipRho4_lt_of_one_lt {ψ₀ ψ b : ℝ} (hψ₀ : 0 < ψ₀) (hψ₀ψ : ψ₀ ≤ ψ)
    (hb0 : 0 ≤ b) (hb3 : b ≤ lipRho3 ψ₀ ψ) (hgt : 1 < lipEta4 ψ₀ ψ b) :
    lipRho4 ψ₀ ψ < b := by
  rw [lipRho4_eq_holderRho4]
  rw [lipRho3_eq_holderRho3] at hb3
  rw [lipEta4_eq_holderMu4] at hgt
  exact holderRho4_lt_of_one_lt hψ₀ hψ₀ψ zero_lt_one hb0 hb3 hgt

/-! ### 2. Main Theorem under Lipschitz Conditions (Section 2) -/

section LipschitzTheorem

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Local convergence of the Xiao--Yin four-step seventh-order method under Lipschitz continuity
conditions (`0 < ψ₀ ≤ ψ`): for any `x₀ ∈ B(x*, ρ) \ {x*}`, every substep is well defined and
remains in `B(x*, ρ)`, every iterate obeys the quantitative majorant bounds, `x_n → x*`, and
`x*` is the unique root of `T` in `D ∩ closedBall x* ϱ` for every `ϱ ∈ [ρ, 1 / ψ₀)` with
`closedBall x* ϱ ⊆ D`. -/
theorem lip_local_convergence {T : X → Y} {D : Set X}
    (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hDiff : DifferentiableOn ℝ T D)
    {x_star : X} (hx_star : x_star ∈ D) (hTx_star : T x_star = 0)
    {A : X ≃L[ℝ] Y} (hA : fderiv ℝ T x_star = (A : X →L[ℝ] Y))
    {ψ₀ ψ : ℝ} (hψ₀ : 0 < ψ₀) (hψ₀ψ : ψ₀ ≤ ψ)
    (hLip0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤ ψ₀ * ‖x - x_star‖)
    (hLip : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤ ψ * ‖x - y‖)
    (hBall : ball x_star (lipRho ψ₀ ψ) ⊆ D)
    {x₀ : X} (hx₀ : x₀ ∈ ball x_star (lipRho ψ₀ ψ) \ {x_star}) :
    let x := seventhOrderSeq T x₀
    (∀ n : ℕ, IsSeventhOrderStepWellDefined T (x n) ∧
      x n ∈ ball x_star (lipRho ψ₀ ψ) ∧
      seventhOrderY T (x n) ∈ ball x_star (lipRho ψ₀ ψ) ∧
      seventhOrderZ1 T (x n) ∈ ball x_star (lipRho ψ₀ ψ) ∧
      seventhOrderZ2 T (x n) ∈ ball x_star (lipRho ψ₀ ψ) ∧
      ‖seventhOrderY T (x n) - x_star‖ ≤
        lipEta1 ψ₀ ψ ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      lipEta1 ψ₀ ψ ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖ ∧
      ‖seventhOrderZ1 T (x n) - x_star‖ ≤
        lipEta2 ψ₀ ψ ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      lipEta2 ψ₀ ψ ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖ ∧
      ‖seventhOrderZ2 T (x n) - x_star‖ ≤
        lipEta3 ψ₀ ψ ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      lipEta3 ψ₀ ψ ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖ ∧
      ‖x (n + 1) - x_star‖ ≤
        lipEta4 ψ₀ ψ ‖x n - x_star‖ * ‖x n - x_star‖ ∧
      lipEta4 ψ₀ ψ ‖x n - x_star‖ * ‖x n - x_star‖ ≤ ‖x n - x_star‖) ∧
      Tendsto x atTop (𝓝 x_star) ∧
      (∀ ϱ : ℝ, lipRho ψ₀ ψ ≤ ϱ → ϱ < 1 / ψ₀ →
        closedBall x_star ϱ ⊆ D →
        ∀ y_star ∈ D ∩ closedBall x_star ϱ, T y_star = 0 → y_star = x_star) := by
  have hHolder0 : ∀ x ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T x_star)‖ ≤
        ψ₀ * ‖x - x_star‖ ^ (1 : ℝ) := by
    simpa [Real.rpow_one] using hLip0
  have hHolder : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : Y →L[ℝ] X).comp (fderiv ℝ T x - fderiv ℝ T y)‖ ≤
        ψ * ‖x - y‖ ^ (1 : ℝ) := by
    simpa [Real.rpow_one] using hLip
  rw [lipRho_eq_holderRho] at hBall hx₀ ⊢
  have hmain := holder_local_convergence hD_open hD_conv hDiff hx_star hTx_star hA
    hψ₀ hψ₀ψ zero_lt_one le_rfl hHolder0 hHolder hBall hx₀
  refine ⟨?_, hmain.2.1, ?_⟩
  · intro n
    have hn := hmain.1 n
    simpa only [lipEta1_eq_holderMu1, lipEta2_eq_holderMu2, lipEta3_eq_holderMu3,
      lipEta4_eq_holderMu4] using hn
  · intro ϱ hρϱ hϱ_lt hC y_star hy_mem hTy
    have hϱ_lt' : ϱ < ((1 + 1) / ψ₀) ^ (1 / (1 : ℝ)) := by
      have : ((1 + 1 : ℝ) / ψ₀) ^ (1 / (1 : ℝ)) = 2 / ψ₀ := by norm_num
      rw [this]
      linarith [show 1 / ψ₀ < 2 / ψ₀ by exact div_lt_div_of_pos_right (by norm_num) hψ₀]
    exact hmain.2.2 ϱ hρϱ hϱ_lt' hC y_star hy_mem hTy

end LipschitzTheorem

end Papers.arxiv_2112_04080.SeventhOrderConvergence
