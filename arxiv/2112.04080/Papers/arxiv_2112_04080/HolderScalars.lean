module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani,
"Broadening the convergence domain of Seventh-order method satisfying Lipschitz and Hölder
conditions", arXiv:2112.04080v1, https://arxiv.org/abs/2112.04080v1. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hölder Scalar Majorant Functions and Convergence Radii

This module defines the Hölder scalar majorant functions `holderMu1`, `holderP`, `holderMu2`,
`holderStepAmp`, `holderMu3`, `holderMu4`, and shifted functions `holderM1`--`holderM4` of
Section 3 (`\label{eqn:42}`--`\label{eqn:47}` of `main.tex`), proves
their continuity, nonnegativity, strict monotonicity, and boundary signs on the valid domain, and
constructs their unique positive roots `holderRho1`, `holderRho2`, `holderRho3`, `holderRho4`
satisfying `0 < holderRho4 < holderRho3 < holderRho2 < holderRho1 < (1 / κ₀) ^ (1 / q)`.

## Main declarations

- **Scalar majorants**:
  - `holderMu1`, `holderP`, `holderMu2`, `holderStepAmp`, `holderMu3`, `holderMu4`.
  - `holderM1`, `holderM2`, `holderM3`, `holderM4`.
- **Radii of convergence**:
  - `holderRho1`, `holderRho2`, `holderRho3`, `holderRho4`, `holderRho`.
- **Monotonicity, uniqueness, and strict ordering**:
  - `holderRho1_pos`, `holderRho1_lt_inv_rpow`, `holderMu1_rho1`,
    `holderMu1_strictMonoOn`, `holderMu1_nonneg`, `holderMu1_lt_one`, `holderP_lt_one`.
  - `holderMu2_rho1_gt_one`, `holderRho2_pos`, `holderRho2_lt_rho1`, `holderMu2_rho2`,
    `holderMu2_strictMonoOn`, `holderMu2_nonneg`, `holderMu2_lt_one`,
    `holderRho2_gt_of_lt_one`, `holderRho2_lt_of_one_lt`.
  - `holderMu3_rho2_gt_one`, `holderRho3_pos`, `holderRho3_lt_rho2`, `holderMu3_rho3`,
    `holderMu3_strictMonoOn`, `holderMu3_nonneg`, `holderMu3_lt_one`,
    `holderRho3_gt_of_lt_one`, `holderRho3_lt_of_one_lt`.
  - `holderMu4_rho3_gt_one`, `holderRho4_pos`, `holderRho4_lt_rho3`, `holderMu4_rho4`,
    `holderMu4_strictMonoOn`, `holderMu4_nonneg`, `holderMu4_lt_one`,
    `holderRho4_gt_of_lt_one`, `holderRho4_lt_of_one_lt`.
  - `holderRho_eq_rho4`, `holderRho_chain`, `holderRho_lt_uniqueness_bound`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2112.04080v1`):
- Hölder scalar majorants, shifted functions, and convergence radii: `holderMu1`--`holderMu4`,
  `holderP`, `holderM1`--`holderM4`, `holderRho1`--`holderRho4`, `holderRho`, `holderRho_chain`,
  `holderMu4_lt_one`.
-/

@[expose] public section

open Set Real

namespace Papers.arxiv_2112_04080.SeventhOrderConvergence

/-! ### 1. Definitions of Hölder Scalar Majorants and Radii -/

/-- First Hölder scalar majorant `μ₁(a)`. -/
noncomputable def holderMu1 (κ₀ κ q a : ℝ) : ℝ :=
  (1 / (1 - κ₀ * a ^ q)) * (κ * a ^ q / (q + 1) + (1 + κ₀ / (q + 1) * a ^ q) / 2)

/-- Auxiliary Hölder function `p(a) = κ₀ μ₁(a)^q a^q`. -/
noncomputable def holderP (κ₀ κ q a : ℝ) : ℝ :=
  κ₀ * (holderMu1 κ₀ κ q a) ^ q * a ^ q

/-- Second Hölder scalar majorant `μ₂(a)`. -/
noncomputable def holderMu2 (κ₀ κ q a : ℝ) : ℝ :=
  (1 / (1 - κ₀ * a ^ q)) *
    (κ * a ^ q / (q + 1) +
      κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * (κ₀ / (q + 1) * a ^ q + 1) * a ^ q /
        (1 - holderP κ₀ κ q a))

/-- Shared amplification operator `F(a, m)` mapping `μ₂(a) ↦ μ₃(a)` and `μ₃(a) ↦ μ₄(a)`. -/
noncomputable def holderStepAmp (κ₀ κ q a m : ℝ) : ℝ :=
  (κ * m ^ q * a ^ q / ((q + 1) * (1 - κ₀ * m ^ q * a ^ q)) +
    (1 / (1 - κ₀ * m ^ q * a ^ q)) * κ * ((holderMu1 κ₀ κ q a) ^ q + m ^ q) * a ^ q *
      ((1 / (1 - holderP κ₀ κ q a)) * (1 + κ₀ / (q + 1) * m ^ q * a ^ q)) +
    (1 / (1 - κ₀ * a ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * a ^ q /
      (1 - holderP κ₀ κ q a)) * (1 + κ₀ / (q + 1) * m ^ q * a ^ q)) * m

/-- Third Hölder scalar majorant `μ₃(a)`. -/
noncomputable def holderMu3 (κ₀ κ q a : ℝ) : ℝ :=
  holderStepAmp κ₀ κ q a (holderMu2 κ₀ κ q a)

/-- Fourth Hölder scalar majorant `μ₄(a)`. -/
noncomputable def holderMu4 (κ₀ κ q a : ℝ) : ℝ :=
  holderStepAmp κ₀ κ q a (holderMu3 κ₀ κ q a)

/-- Shifted majorant `M₁(a) = μ₁(a) - 1`. -/
noncomputable def holderM1 (κ₀ κ q a : ℝ) : ℝ := holderMu1 κ₀ κ q a - 1

/-- Shifted majorant `M₂(a) = μ₂(a) - 1`. -/
noncomputable def holderM2 (κ₀ κ q a : ℝ) : ℝ := holderMu2 κ₀ κ q a - 1

/-- Shifted majorant `M₃(a) = μ₃(a) - 1`. -/
noncomputable def holderM3 (κ₀ κ q a : ℝ) : ℝ := holderMu3 κ₀ κ q a - 1

/-- Shifted majorant `M₄(a) = μ₄(a) - 1`. -/
noncomputable def holderM4 (κ₀ κ q a : ℝ) : ℝ := holderMu4 κ₀ κ q a - 1

/-- First convergence radius `ρ₁ = ((q + 1) / (2κ + κ₀(3 + 2q))) ^ (1 / q)`. -/
noncomputable def holderRho1 (κ₀ κ q : ℝ) : ℝ :=
  ((q + 1) / (2 * κ + κ₀ * (3 + 2 * q))) ^ (1 / q)

/-- Second convergence radius `ρ₂`: the smallest positive root of `M₂(a) = 0` on `[0, ρ₁]`. -/
noncomputable def holderRho2 (κ₀ κ q : ℝ) : ℝ :=
  sInf {a ∈ Icc (0 : ℝ) (holderRho1 κ₀ κ q) | holderM2 κ₀ κ q a = 0}

/-- Third convergence radius `ρ₃`: the smallest positive root of `M₃(a) = 0` on `[0, ρ₂]`. -/
noncomputable def holderRho3 (κ₀ κ q : ℝ) : ℝ :=
  sInf {a ∈ Icc (0 : ℝ) (holderRho2 κ₀ κ q) | holderM3 κ₀ κ q a = 0}

/-- Fourth convergence radius `ρ₄`: the smallest positive root of `M₄(a) = 0` on `[0, ρ₃]`. -/
noncomputable def holderRho4 (κ₀ κ q : ℝ) : ℝ :=
  sInf {a ∈ Icc (0 : ℝ) (holderRho3 κ₀ κ q) | holderM4 κ₀ κ q a = 0}

/-- Overall convergence radius `ρ = min {ρ₁, ρ₂, ρ₃, ρ₄}`. -/
noncomputable def holderRho (κ₀ κ q : ℝ) : ℝ :=
  min (min (holderRho1 κ₀ κ q) (holderRho2 κ₀ κ q))
    (min (holderRho3 κ₀ κ q) (holderRho4 κ₀ κ q))

theorem holderMu1_def (κ₀ κ q a : ℝ) :
    holderMu1 κ₀ κ q a =
      (1 / (1 - κ₀ * a ^ q)) * (κ * a ^ q / (q + 1) + (1 + κ₀ / (q + 1) * a ^ q) / 2) := rfl

theorem holderP_def (κ₀ κ q a : ℝ) :
    holderP κ₀ κ q a = κ₀ * (holderMu1 κ₀ κ q a) ^ q * a ^ q := rfl

theorem holderMu2_def (κ₀ κ q a : ℝ) :
    holderMu2 κ₀ κ q a =
      (1 / (1 - κ₀ * a ^ q)) *
        (κ * a ^ q / (q + 1) +
          κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * (κ₀ / (q + 1) * a ^ q + 1) * a ^ q /
            (1 - holderP κ₀ κ q a)) := rfl

theorem holderStepAmp_def (κ₀ κ q a m : ℝ) :
    holderStepAmp κ₀ κ q a m =
      (κ * m ^ q * a ^ q / ((q + 1) * (1 - κ₀ * m ^ q * a ^ q)) +
        (1 / (1 - κ₀ * m ^ q * a ^ q)) * κ * ((holderMu1 κ₀ κ q a) ^ q + m ^ q) * a ^ q *
          ((1 / (1 - holderP κ₀ κ q a)) * (1 + κ₀ / (q + 1) * m ^ q * a ^ q)) +
        (1 / (1 - κ₀ * a ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * a ^ q /
          (1 - holderP κ₀ κ q a)) * (1 + κ₀ / (q + 1) * m ^ q * a ^ q)) * m := rfl

theorem holderMu3_def (κ₀ κ q a : ℝ) :
    holderMu3 κ₀ κ q a = holderStepAmp κ₀ κ q a (holderMu2 κ₀ κ q a) := rfl

theorem holderMu4_def (κ₀ κ q a : ℝ) :
    holderMu4 κ₀ κ q a = holderStepAmp κ₀ κ q a (holderMu3 κ₀ κ q a) := rfl

@[simp, grind =] theorem holderM1_def (κ₀ κ q a : ℝ) :
    holderM1 κ₀ κ q a = holderMu1 κ₀ κ q a - 1 := rfl
@[simp, grind =] theorem holderM2_def (κ₀ κ q a : ℝ) :
    holderM2 κ₀ κ q a = holderMu2 κ₀ κ q a - 1 := rfl
@[simp, grind =] theorem holderM3_def (κ₀ κ q a : ℝ) :
    holderM3 κ₀ κ q a = holderMu3 κ₀ κ q a - 1 := rfl
@[simp, grind =] theorem holderM4_def (κ₀ κ q a : ℝ) :
    holderM4 κ₀ κ q a = holderMu4 κ₀ κ q a - 1 := rfl

theorem holderRho1_def (κ₀ κ q : ℝ) :
    holderRho1 κ₀ κ q = ((q + 1) / (2 * κ + κ₀ * (3 + 2 * q))) ^ (1 / q) := rfl

theorem holderRho2_def (κ₀ κ q : ℝ) :
    holderRho2 κ₀ κ q = sInf {a ∈ Icc (0 : ℝ) (holderRho1 κ₀ κ q) | holderM2 κ₀ κ q a = 0} := rfl

theorem holderRho3_def (κ₀ κ q : ℝ) :
    holderRho3 κ₀ κ q = sInf {a ∈ Icc (0 : ℝ) (holderRho2 κ₀ κ q) | holderM3 κ₀ κ q a = 0} := rfl

theorem holderRho4_def (κ₀ κ q : ℝ) :
    holderRho4 κ₀ κ q = sInf {a ∈ Icc (0 : ℝ) (holderRho3 κ₀ κ q) | holderM4 κ₀ κ q a = 0} := rfl

theorem holderRho_def (κ₀ κ q : ℝ) :
    holderRho κ₀ κ q =
      min (min (holderRho1 κ₀ κ q) (holderRho2 κ₀ κ q))
        (min (holderRho3 κ₀ κ q) (holderRho4 κ₀ κ q)) := rfl

/-! ### 2. Analysis of `holderMu1`, `holderP`, and `holderRho1` -/

section ScalarAnalysis

variable {κ₀ κ q : ℝ}

/-- Helper: unique root existence on `[0, b]` for a continuous strictly increasing function
with `f 0 < 1 < f b`. -/
private lemma exists_unique_root_Icc {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hcont : ContinuousOn f (Icc 0 b))
    (hmono : StrictMonoOn f (Icc 0 b))
    (hf0 : f 0 < 1) (hfb : 1 < f b) :
    let r := sInf {a ∈ Icc (0 : ℝ) b | f a - 1 = 0}
    0 < r ∧ r < b ∧ f r = 1 ∧ (∀ a ∈ Ico 0 r, f a < 1) ∧
      ∀ r' ∈ Icc 0 b, f r' = 1 → r' = r := by
  have h1mem : (1 : ℝ) ∈ Icc (f 0) (f b) := ⟨hf0.le, hfb.le⟩
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc hb.le hcont h1mem
  have hS_eq : {a ∈ Icc (0 : ℝ) b | f a - 1 = 0} = {r₀} := by
    ext a
    simp only [mem_ofPred_eq, mem_singleton_iff, sub_eq_zero]
    constructor
    · rintro ⟨ha, hfa⟩
      exact hmono.injOn ha hr₀_mem (hfa.trans hr₀_eq.symm)
    · rintro rfl
      exact ⟨hr₀_mem, hr₀_eq⟩
  have hr_eq : sInf {a ∈ Icc (0 : ℝ) b | f a - 1 = 0} = r₀ := by
    rw [hS_eq, csInf_singleton]
  have hr₀_pos : 0 < r₀ := by
    rcases hr₀_mem.1.eq_or_lt with h | h
    · exfalso; rw [← h] at hr₀_eq; linarith
    · exact h
  have hr₀_lt : r₀ < b := by
    rcases hr₀_mem.2.eq_or_lt with h | h
    · exfalso; rw [h] at hr₀_eq; linarith
    · exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [hr_eq]
  · rwa [hr_eq]
  · rwa [hr_eq]
  · intro a ha
    rw [hr_eq] at ha
    calc f a < f r₀ := hmono ⟨ha.1, ha.2.le.trans hr₀_mem.2⟩ hr₀_mem ha.2
      _ = 1 := hr₀_eq
  · intro r' hr' hfr'
    rw [hr_eq]
    exact hmono.injOn hr' hr₀_mem (hfr'.trans hr₀_eq.symm)

/-- Exact `q`-th power identity `ρ₁ ^ q = (q + 1) / (2κ + κ₀(3 + 2q))`. -/
theorem holderRho1_rpow (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    (holderRho1 κ₀ κ q) ^ q = (q + 1) / (2 * κ + κ₀ * (3 + 2 * q)) := by
  rw [holderRho1, ← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Positivity `0 < ρ₁` for `0 < κ₀`, `0 < κ`, `0 < q`. -/
theorem holderRho1_pos (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    0 < holderRho1 κ₀ κ q :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Strict bound `κ₀ * ρ₁ ^ q < 1`. -/
theorem κ₀_mul_holderRho1_rpow_lt_one (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    κ₀ * (holderRho1 κ₀ κ q) ^ q < 1 := by
  rw [holderRho1_rpow hκ₀ hκ hq]
  have hden : 0 < 2 * κ + κ₀ * (3 + 2 * q) := by positivity
  rw [mul_div_assoc', div_lt_one hden]
  nlinarith

/-- Strict upper bound `ρ₁ < (1 / κ₀) ^ (1 / q)`. -/
theorem holderRho1_lt_inv_rpow (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    holderRho1 κ₀ κ q < (1 / κ₀) ^ (1 / q) := by
  rw [holderRho1]
  refine Real.rpow_lt_rpow (by positivity) ?_ (by positivity)
  have hden : 0 < 2 * κ + κ₀ * (3 + 2 * q) := by positivity
  rw [div_lt_div_iff₀ hden hκ₀]
  nlinarith

/-- Initial value `μ₁(0) = 1 / 2` for `0 < q`. -/
theorem holderMu1_zero (hq : 0 < q) : holderMu1 κ₀ κ q 0 = 1 / 2 := by
  rw [holderMu1, Real.zero_rpow hq.ne']
  ring

/-- Root identity `μ₁(ρ₁) = 1`. -/
theorem holderMu1_rho1 (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    holderMu1 κ₀ κ q (holderRho1 κ₀ κ q) = 1 := by
  rw [holderMu1, holderRho1_rpow hκ₀ hκ hq]
  have hden : 2 * κ + κ₀ * (3 + 2 * q) ≠ 0 := by positivity
  have hq1 : q + 1 ≠ 0 := by linarith
  have hsub : 1 - κ₀ * ((q + 1) / (2 * κ + κ₀ * (3 + 2 * q))) =
      (2 * κ + κ₀ * (2 + q)) / (2 * κ + κ₀ * (3 + 2 * q)) := by
    field_simp; ring
  have hnum : κ * ((q + 1) / (2 * κ + κ₀ * (3 + 2 * q))) / (q + 1) +
      (1 + κ₀ / (q + 1) * ((q + 1) / (2 * κ + κ₀ * (3 + 2 * q)))) / 2 =
      (2 * κ + κ₀ * (2 + q)) / (2 * κ + κ₀ * (3 + 2 * q)) := by
    field_simp; ring
  have hsub_ne : (2 * κ + κ₀ * (2 + q)) / (2 * κ + κ₀ * (3 + 2 * q)) ≠ 0 := by positivity
  rw [hsub, hnum, one_div, inv_mul_cancel₀ hsub_ne]

/-- Denominator positivity `0 < 1 - κ₀ * a ^ q` on `[0, ρ₁]`. -/
theorem one_sub_κ₀_rpow_pos {a : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ holderRho1 κ₀ κ q) :
    0 < 1 - κ₀ * a ^ q := by
  have hle : a ^ q ≤ (holderRho1 κ₀ κ q) ^ q := Real.rpow_le_rpow ha0 ha1 hq.le
  have hlt := κ₀_mul_holderRho1_rpow_lt_one hκ₀ hκ hq
  nlinarith

/-- Strict positivity `0 < μ₁(a)` on `[0, ρ₁]`. -/
theorem holderMu1_pos {a : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ holderRho1 κ₀ κ q) :
    0 < holderMu1 κ₀ κ q a := by
  rw [holderMu1]
  have h1 := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha0 ha1
  have hpow : 0 ≤ a ^ q := Real.rpow_nonneg ha0 q
  have h2 : 0 < κ * a ^ q / (q + 1) + (1 + κ₀ / (q + 1) * a ^ q) / 2 := by positivity
  positivity

/-- Nonnegativity `0 ≤ μ₁(a)` on `[0, ρ₁]`. -/
theorem holderMu1_nonneg {a : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ holderRho1 κ₀ κ q) :
    0 ≤ holderMu1 κ₀ κ q a :=
  (holderMu1_pos hκ₀ hκ hq ha0 ha1).le

/-- Strict monotonicity of `μ₁` on `[0, ρ₁]`. -/
theorem holderMu1_strictMonoOn (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    StrictMonoOn (holderMu1 κ₀ κ q) (Icc 0 (holderRho1 κ₀ κ q)) := by
  intro a ha b hb hab
  have hpow : a ^ q < b ^ q := Real.rpow_lt_rpow ha.1 hab hq
  have hda : 0 < 1 - κ₀ * a ^ q := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha.1 ha.2
  have hdb : 0 < 1 - κ₀ * b ^ q := one_sub_κ₀_rpow_pos hκ₀ hκ hq hb.1 hb.2
  have hinv : 1 / (1 - κ₀ * a ^ q) < 1 / (1 - κ₀ * b ^ q) :=
    one_div_lt_one_div_of_lt hdb (by nlinarith)
  have hna : 0 < κ * a ^ q / (q + 1) + (1 + κ₀ / (q + 1) * a ^ q) / 2 := by
    have : 0 ≤ a ^ q := Real.rpow_nonneg ha.1 q; positivity
  have hnum : κ * a ^ q / (q + 1) + (1 + κ₀ / (q + 1) * a ^ q) / 2 <
      κ * b ^ q / (q + 1) + (1 + κ₀ / (q + 1) * b ^ q) / 2 := by
    have hq1 : 0 < q + 1 := by linarith
    have h1 : κ * a ^ q / (q + 1) < κ * b ^ q / (q + 1) := by gcongr
    have h2 : κ₀ / (q + 1) * a ^ q < κ₀ / (q + 1) * b ^ q := by gcongr
    linarith
  rw [holderMu1, holderMu1]
  exact mul_lt_mul'' hinv hnum (by positivity) hna.le

/-- Continuity of `μ₁` on `[0, ρ₁]`. -/
theorem holderMu1_continuousOn (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    ContinuousOn (holderMu1 κ₀ κ q) (Icc 0 (holderRho1 κ₀ κ q)) := by
  have hpow : ContinuousOn (fun a : ℝ ↦ a ^ q) (Icc 0 (holderRho1 κ₀ κ q)) :=
    fun a _ ↦ (Real.continuousAt_rpow_const a q (Or.inr hq.le)).continuousWithinAt
  have hden : ContinuousOn (fun a : ℝ ↦ 1 - κ₀ * a ^ q) (Icc 0 (holderRho1 κ₀ κ q)) :=
    continuousOn_const.sub (continuousOn_const.mul hpow)
  have hden_ne : ∀ a ∈ Icc 0 (holderRho1 κ₀ κ q), 1 - κ₀ * a ^ q ≠ 0 :=
    fun a ha ↦ (one_sub_κ₀_rpow_pos hκ₀ hκ hq ha.1 ha.2).ne'
  unfold holderMu1
  refine (continuousOn_const.div hden hden_ne).mul ?_
  exact ((continuousOn_const.mul hpow).div_const _).add
    ((continuousOn_const.add (continuousOn_const.mul hpow)).div_const _)

/-- Upper bound `μ₁(a) ≤ 1` on `[0, ρ₁]`. -/
theorem holderMu1_le_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ holderRho1 κ₀ κ q) :
    holderMu1 κ₀ κ q a ≤ 1 := by
  rw [← holderMu1_rho1 hκ₀ hκ hq]
  exact (holderMu1_strictMonoOn hκ₀ hκ hq).monotoneOn ⟨ha0, ha1⟩
    ⟨(holderRho1_pos hκ₀ hκ hq).le, le_rfl⟩ ha1

/-- Strict bound `μ₁(a) < 1` on `[0, ρ₁)`. -/
theorem holderMu1_lt_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha1 : a < holderRho1 κ₀ κ q) :
    holderMu1 κ₀ κ q a < 1 := by
  rw [← holderMu1_rho1 hκ₀ hκ hq]
  exact holderMu1_strictMonoOn hκ₀ hκ hq ⟨ha0, ha1.le⟩
    ⟨(holderRho1_pos hκ₀ hκ hq).le, le_rfl⟩ ha1

/-- Nonnegativity `0 ≤ holderP κ₀ κ q a` on `[0, ρ₁]`. -/
theorem holderP_nonneg {a : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ holderRho1 κ₀ κ q) :
    0 ≤ holderP κ₀ κ q a := by
  rw [holderP]
  have := Real.rpow_nonneg (holderMu1_nonneg hκ₀ hκ hq ha0 ha1) q
  have := Real.rpow_nonneg ha0 q
  positivity

/-- Strict bound `holderP κ₀ κ q a < 1` on `[0, ρ₁]`. -/
theorem holderP_lt_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ holderRho1 κ₀ κ q) :
    holderP κ₀ κ q a < 1 := by
  rw [holderP]
  have hm1 : (holderMu1 κ₀ κ q a) ^ q ≤ 1 := by
    calc (holderMu1 κ₀ κ q a) ^ q ≤ 1 ^ q :=
          Real.rpow_le_rpow (holderMu1_nonneg hκ₀ hκ hq ha0 ha1)
            (holderMu1_le_one hκ₀ hκ hq ha0 ha1) hq.le
      _ = 1 := Real.one_rpow q
  have haq : a ^ q ≤ (holderRho1 κ₀ κ q) ^ q := Real.rpow_le_rpow ha0 ha1 hq.le
  have h1 := κ₀_mul_holderRho1_rpow_lt_one hκ₀ hκ hq
  have haq_nn : 0 ≤ a ^ q := Real.rpow_nonneg ha0 q
  have hle : κ₀ * (holderMu1 κ₀ κ q a) ^ q * a ^ q ≤ κ₀ * 1 * a ^ q := by gcongr
  nlinarith

/-- Strict monotonicity of `holderP` on `[0, ρ₁]`. -/
theorem holderP_strictMonoOn (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    StrictMonoOn (holderP κ₀ κ q) (Icc 0 (holderRho1 κ₀ κ q)) := by
  intro a ha b hb hab
  rw [holderP, holderP]
  have hm_lt : holderMu1 κ₀ κ q a < holderMu1 κ₀ κ q b :=
    holderMu1_strictMonoOn hκ₀ hκ hq ha hb hab
  have hm_pow : (holderMu1 κ₀ κ q a) ^ q < (holderMu1 κ₀ κ q b) ^ q :=
    Real.rpow_lt_rpow (holderMu1_nonneg hκ₀ hκ hq ha.1 ha.2) hm_lt hq
  have ha_pow : a ^ q < b ^ q := Real.rpow_lt_rpow ha.1 hab hq
  have hm_nn : 0 ≤ (holderMu1 κ₀ κ q a) ^ q :=
    Real.rpow_nonneg (holderMu1_nonneg hκ₀ hκ hq ha.1 ha.2) q
  have ha_nn : 0 ≤ a ^ q := Real.rpow_nonneg ha.1 q
  exact mul_lt_mul'' (mul_lt_mul_of_pos_left hm_pow hκ₀) ha_pow (by positivity) ha_nn

/-- Continuity of `holderP` on `[0, ρ₁]`. -/
theorem holderP_continuousOn (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    ContinuousOn (holderP κ₀ κ q) (Icc 0 (holderRho1 κ₀ κ q)) := by
  have hpow : ContinuousOn (fun a : ℝ ↦ a ^ q) (Icc 0 (holderRho1 κ₀ κ q)) :=
    fun a _ ↦ (Real.continuousAt_rpow_const a q (Or.inr hq.le)).continuousWithinAt
  have hm1_pow : ContinuousOn (fun a : ℝ ↦ (holderMu1 κ₀ κ q a) ^ q)
      (Icc 0 (holderRho1 κ₀ κ q)) := by
    intro a ha
    exact ((Real.continuousAt_rpow_const (holderMu1 κ₀ κ q a) q
      (Or.inr hq.le)).comp_continuousWithinAt
      (holderMu1_continuousOn hκ₀ hκ hq a ha))
  unfold holderP
  exact (continuousOn_const.mul hm1_pow).mul hpow

/-! ### 3. Analysis of `holderMu2` and `holderRho2` -/

/-- Initial value `μ₂(0) = 0` for `0 < q`. -/
theorem holderMu2_zero (hq : 0 < q) : holderMu2 κ₀ κ q 0 = 0 := by
  rw [holderMu2, Real.zero_rpow hq.ne']
  ring

/-- Key boundary estimate: `μ₂(ρ₁) > 1` for all `0 < κ₀ ≤ κ` and `0 < q`. -/
theorem holderMu2_rho1_gt_one (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    1 < holderMu2 κ₀ κ q (holderRho1 κ₀ κ q) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  set u := κ₀ * (holderRho1 κ₀ κ q) ^ q
  set r := κ / κ₀
  have hr : 1 ≤ r := (one_le_div hκ₀).mpr hκ₀κ
  have hu_eq : u = (q + 1) / (2 * r + 3 + 2 * q) := by
    dsimp only [u, r]
    rw [holderRho1_rpow hκ₀ hκ hq]
    have hden1 : 2 * κ + κ₀ * (3 + 2 * q) ≠ 0 := by positivity
    have hden2 : 2 * (κ / κ₀) + 3 + 2 * q ≠ 0 := by positivity
    field_simp
    ring
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have hu_lt : u < 1 := κ₀_mul_holderRho1_rpow_lt_one hκ₀ hκ hq
  have hm1 : holderMu1 κ₀ κ q (holderRho1 κ₀ κ q) = 1 := holderMu1_rho1 hκ₀ hκ hq
  have hp : holderP κ₀ κ q (holderRho1 κ₀ κ q) = u := by
    rw [holderP, hm1, Real.one_rpow, mul_one]
  have hκa : κ * (holderRho1 κ₀ κ q) ^ q = r * u := by
    dsimp only [u, r]; field_simp
  have hmu2_eq : holderMu2 κ₀ κ q (holderRho1 κ₀ κ q) =
      (1 / (1 - u)) * (r * u / (q + 1) + 2 * r * (u / (q + 1) + 1) * u / (1 - u)) := by
    rw [holderMu2, hm1, Real.one_rpow, hp]
    have heq1 : κ₀ * (holderRho1 κ₀ κ q) ^ q = u := rfl
    have heq2 : κ₀ / (q + 1) * (holderRho1 κ₀ κ q) ^ q = u / (q + 1) := by
      dsimp only [u]; ring
    rw [heq1, heq2]
    have hnum : κ * (1 + 1) * (u / (q + 1) + 1) * (holderRho1 κ₀ κ q) ^ q =
        2 * r * (u / (q + 1) + 1) * u := by
      calc κ * (1 + 1) * (u / (q + 1) + 1) * (holderRho1 κ₀ κ q) ^ q
          = 2 * (u / (q + 1) + 1) * (κ * (holderRho1 κ₀ κ q) ^ q) := by ring
        _ = 2 * (u / (q + 1) + 1) * (r * u) := by rw [hκa]
        _ = 2 * r * (u / (q + 1) + 1) * u := by ring
    rw [hκa, hnum]
  rw [hmu2_eq]
  -- Algebraic positivity check: multiplying by `(q + 1) * (1 - u)^2 > 0` after substituting `u`.
  have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
  have hq1 : 0 < q + 1 := by linarith
  have hden_pos : 0 < 2 * r + 3 + 2 * q := by positivity
  have h1u_eq : 1 - u = (2 * r + 2 + q) / (2 * r + 3 + 2 * q) := by
    rw [hu_eq]
    field_simp
    ring
  have hgoal :
      (1 / (1 - u)) * (r * u / (q + 1) + 2 * r * (u / (q + 1) + 1) * u / (1 - u)) - 1 =
        (r * (2 * r + 2 + q) + 2 * r * (2 * r + 4 + 2 * q) * (q + 1) -
          (2 * r + 2 + q) ^ 2) / ((2 * r + 2 + q) ^ 2) := by
    rw [h1u_eq, hu_eq]
    have hA : 2 * r + 2 + q ≠ 0 := by positivity
    have hB : 2 * r + 3 + 2 * q ≠ 0 := by positivity
    have hQ : q + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hnum_pos :
      0 < r * (2 * r + 2 + q) + 2 * r * (2 * r + 4 + 2 * q) * (q + 1) -
        (2 * r + 2 + q) ^ 2 := by
    -- Expand in `(r - 1) ≥ 0` and `q > 0`:
    -- = 2 r^2 (2q + 1) + r (4 q^2 + 9 q + 2) - q^2 - 4 q - 4
    -- At r = 1: 4q + 2 + 4q^2 + 9q + 2 - q^2 - 4q - 4 = 3q^2 + 9q > 0!
    nlinarith [sq_nonneg (r - 1), sq_nonneg q]
  have hpos :
      0 < (1 / (1 - u)) * (r * u / (q + 1) + 2 * r * (u / (q + 1) + 1) * u / (1 - u)) - 1 := by
    rw [hgoal]
    have hA : 0 < (2 * r + 2 + q) ^ 2 := by positivity
    exact div_pos hnum_pos hA
  linarith

/-- Nonnegativity `0 ≤ μ₂(a)` on `[0, ρ₁]`. -/
theorem holderMu2_nonneg {a : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ holderRho1 κ₀ κ q) :
    0 ≤ holderMu2 κ₀ κ q a := by
  rw [holderMu2]
  have h1 := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha0 ha1
  have h2 := sub_pos.mpr (holderP_lt_one hκ₀ hκ hq ha0 ha1)
  have h3 := Real.rpow_nonneg (holderMu1_nonneg hκ₀ hκ hq ha0 ha1) q
  have h4 := Real.rpow_nonneg ha0 q
  positivity

/-- Strict monotonicity of `μ₂` on `[0, ρ₁]`. -/
theorem holderMu2_strictMonoOn (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    StrictMonoOn (holderMu2 κ₀ κ q) (Icc 0 (holderRho1 κ₀ κ q)) := by
  intro a ha b hb hab
  have hpow : a ^ q < b ^ q := Real.rpow_lt_rpow ha.1 hab hq
  have ha_nn : 0 ≤ a ^ q := Real.rpow_nonneg ha.1 q
  have hda : 0 < 1 - κ₀ * a ^ q := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha.1 ha.2
  have hdb : 0 < 1 - κ₀ * b ^ q := one_sub_κ₀_rpow_pos hκ₀ hκ hq hb.1 hb.2
  have hpa : 0 < 1 - holderP κ₀ κ q a := sub_pos.mpr (holderP_lt_one hκ₀ hκ hq ha.1 ha.2)
  have hpb : 0 < 1 - holderP κ₀ κ q b := sub_pos.mpr (holderP_lt_one hκ₀ hκ hq hb.1 hb.2)
  have hp_lt : holderP κ₀ κ q a < holderP κ₀ κ q b := holderP_strictMonoOn hκ₀ hκ hq ha hb hab
  have hm1_lt : (holderMu1 κ₀ κ q a) ^ q < (holderMu1 κ₀ κ q b) ^ q :=
    Real.rpow_lt_rpow (holderMu1_nonneg hκ₀ hκ hq ha.1 ha.2)
      (holderMu1_strictMonoOn hκ₀ hκ hq ha hb hab) hq
  have hm1_nn : 0 ≤ (holderMu1 κ₀ κ q a) ^ q :=
    Real.rpow_nonneg (holderMu1_nonneg hκ₀ hκ hq ha.1 ha.2) q
  have hq1 : 0 < q + 1 := by linarith
  have hterm1 : κ * a ^ q / (q + 1) < κ * b ^ q / (q + 1) := by gcongr
  have hm1b_nn : 0 ≤ (holderMu1 κ₀ κ q b) ^ q :=
    Real.rpow_nonneg (holderMu1_nonneg hκ₀ hκ hq hb.1 hb.2) q
  have hb_nn : 0 ≤ b ^ q := Real.rpow_nonneg hb.1 q
  have hnum2_le :
      κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * (κ₀ / (q + 1) * a ^ q + 1) * a ^ q ≤
        κ * (1 + (holderMu1 κ₀ κ q b) ^ q) * (κ₀ / (q + 1) * b ^ q + 1) * b ^ q := by
    have h1 : κ * (1 + (holderMu1 κ₀ κ q a) ^ q) ≤ κ * (1 + (holderMu1 κ₀ κ q b) ^ q) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hm1_lt.le 1) hκ.le
    have h2 : κ₀ / (q + 1) * a ^ q + 1 ≤ κ₀ / (q + 1) * b ^ q + 1 := by gcongr
    have h3 : κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * (κ₀ / (q + 1) * a ^ q + 1) ≤
        κ * (1 + (holderMu1 κ₀ κ q b) ^ q) * (κ₀ / (q + 1) * b ^ q + 1) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    exact mul_le_mul h3 hpow.le ha_nn (by positivity)
  have hnum2_nn : 0 ≤ κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * (κ₀ / (q + 1) * a ^ q + 1) * a ^ q := by
    positivity
  have hnum2b_nn :
      0 ≤ κ * (1 + (holderMu1 κ₀ κ q b) ^ q) * (κ₀ / (q + 1) * b ^ q + 1) * b ^ q := by
    positivity
  have hterm2_le :
      κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * (κ₀ / (q + 1) * a ^ q + 1) * a ^ q /
          (1 - holderP κ₀ κ q a) ≤
        κ * (1 + (holderMu1 κ₀ κ q b) ^ q) * (κ₀ / (q + 1) * b ^ q + 1) * b ^ q /
          (1 - holderP κ₀ κ q b) :=
    div_le_div₀ hnum2b_nn hnum2_le hpb (by linarith)
  have hsum_lt :
      κ * a ^ q / (q + 1) +
        κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * (κ₀ / (q + 1) * a ^ q + 1) * a ^ q /
          (1 - holderP κ₀ κ q a) <
      κ * b ^ q / (q + 1) +
        κ * (1 + (holderMu1 κ₀ κ q b) ^ q) * (κ₀ / (q + 1) * b ^ q + 1) * b ^ q /
          (1 - holderP κ₀ κ q b) :=
    add_lt_add_of_lt_of_le hterm1 hterm2_le
  have hinv_le : 1 / (1 - κ₀ * a ^ q) ≤ 1 / (1 - κ₀ * b ^ q) :=
    one_div_le_one_div_of_le hdb (by nlinarith)
  have hsum_nn :
      0 ≤ κ * a ^ q / (q + 1) +
        κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * (κ₀ / (q + 1) * a ^ q + 1) * a ^ q /
          (1 - holderP κ₀ κ q a) := by positivity
  rw [holderMu2, holderMu2]
  calc (1 / (1 - κ₀ * a ^ q)) *
        (κ * a ^ q / (q + 1) +
          κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * (κ₀ / (q + 1) * a ^ q + 1) * a ^ q /
            (1 - holderP κ₀ κ q a))
      ≤ (1 / (1 - κ₀ * b ^ q)) *
          (κ * a ^ q / (q + 1) +
            κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * (κ₀ / (q + 1) * a ^ q + 1) * a ^ q /
              (1 - holderP κ₀ κ q a)) := mul_le_mul_of_nonneg_right hinv_le hsum_nn
    _ < (1 / (1 - κ₀ * b ^ q)) *
          (κ * b ^ q / (q + 1) +
            κ * (1 + (holderMu1 κ₀ κ q b) ^ q) * (κ₀ / (q + 1) * b ^ q + 1) * b ^ q /
              (1 - holderP κ₀ κ q b)) := mul_lt_mul_of_pos_left hsum_lt (by positivity)

/-- Continuity of `μ₂` on `[0, ρ₁]`. -/
theorem holderMu2_continuousOn (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) :
    ContinuousOn (holderMu2 κ₀ κ q) (Icc 0 (holderRho1 κ₀ κ q)) := by
  have hpow : ContinuousOn (fun a : ℝ ↦ a ^ q) (Icc 0 (holderRho1 κ₀ κ q)) :=
    fun a _ ↦ (Real.continuousAt_rpow_const a q (Or.inr hq.le)).continuousWithinAt
  have hm1_pow : ContinuousOn (fun a : ℝ ↦ (holderMu1 κ₀ κ q a) ^ q)
      (Icc 0 (holderRho1 κ₀ κ q)) :=
    fun a ha ↦
      ((Real.continuousAt_rpow_const (holderMu1 κ₀ κ q a) q
        (Or.inr hq.le)).comp_continuousWithinAt
        (holderMu1_continuousOn hκ₀ hκ hq a ha))
  have hden1 : ContinuousOn (fun a : ℝ ↦ 1 - κ₀ * a ^ q) (Icc 0 (holderRho1 κ₀ κ q)) :=
    continuousOn_const.sub (continuousOn_const.mul hpow)
  have hden1_ne : ∀ a ∈ Icc 0 (holderRho1 κ₀ κ q), 1 - κ₀ * a ^ q ≠ 0 :=
    fun a ha ↦ (one_sub_κ₀_rpow_pos hκ₀ hκ hq ha.1 ha.2).ne'
  have hden2 : ContinuousOn (fun a : ℝ ↦ 1 - holderP κ₀ κ q a) (Icc 0 (holderRho1 κ₀ κ q)) :=
    continuousOn_const.sub (holderP_continuousOn hκ₀ hκ hq)
  have hden2_ne : ∀ a ∈ Icc 0 (holderRho1 κ₀ κ q), 1 - holderP κ₀ κ q a ≠ 0 :=
    fun a ha ↦ (sub_pos.mpr (holderP_lt_one hκ₀ hκ hq ha.1 ha.2)).ne'
  unfold holderMu2
  refine (continuousOn_const.div hden1 hden1_ne).mul ?_
  refine ((continuousOn_const.mul hpow).div_const _).add ?_
  exact (((continuousOn_const.mul (continuousOn_const.add hm1_pow)).mul
    ((continuousOn_const.mul hpow).add continuousOn_const)).mul hpow).div hden2 hden2_ne

/-- Unique root specification for `ρ₂` on `[0, ρ₁]`: `0 < ρ₂ < ρ₁`, `μ₂(ρ₂) = 1`, and
`μ₂(a) < 1` on `[0, ρ₂)`. -/
theorem holderRho2_spec (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    0 < holderRho2 κ₀ κ q ∧ holderRho2 κ₀ κ q < holderRho1 κ₀ κ q ∧
      holderMu2 κ₀ κ q (holderRho2 κ₀ κ q) = 1 ∧
      (∀ a ∈ Ico 0 (holderRho2 κ₀ κ q), holderMu2 κ₀ κ q a < 1) ∧
      ∀ r' ∈ Icc 0 (holderRho1 κ₀ κ q), holderMu2 κ₀ κ q r' = 1 → r' = holderRho2 κ₀ κ q := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  exact exists_unique_root_Icc (holderRho1_pos hκ₀ hκ hq)
    (holderMu2_continuousOn hκ₀ hκ hq) (holderMu2_strictMonoOn hκ₀ hκ hq)
    (by rw [holderMu2_zero hq]; norm_num) (holderMu2_rho1_gt_one hκ₀ hκ₀κ hq)

/-- Positivity `0 < ρ₂` for `0 < κ₀ ≤ κ` and `0 < q`. -/
theorem holderRho2_pos (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    0 < holderRho2 κ₀ κ q := (holderRho2_spec hκ₀ hκ₀κ hq).1

/-- Strict inequality `ρ₂ < ρ₁`. -/
theorem holderRho2_lt_rho1 (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    holderRho2 κ₀ κ q < holderRho1 κ₀ κ q := (holderRho2_spec hκ₀ hκ₀κ hq).2.1

/-- Root identity `μ₂(ρ₂) = 1`. -/
theorem holderMu2_rho2 (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    holderMu2 κ₀ κ q (holderRho2 κ₀ κ q) = 1 := (holderRho2_spec hκ₀ hκ₀κ hq).2.2.1

/-- Strict bound `μ₂(a) < 1` on `[0, ρ₂)`. -/
theorem holderMu2_lt_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha2 : a < holderRho2 κ₀ κ q) :
    holderMu2 κ₀ κ q a < 1 :=
  (holderRho2_spec hκ₀ hκ₀κ hq).2.2.2.1 a ⟨ha0, ha2⟩

/-- Upper bound `μ₂(a) ≤ 1` on `[0, ρ₂]`. -/
theorem holderMu2_le_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha2 : a ≤ holderRho2 κ₀ κ q) :
    holderMu2 κ₀ κ q a ≤ 1 := by
  rcases ha2.eq_or_lt with rfl | hlt
  · exact (holderMu2_rho2 hκ₀ hκ₀κ hq).le
  · exact (holderMu2_lt_one hκ₀ hκ₀κ hq ha0 hlt).le

/-! ### 4. Properties of `holderStepAmp`, `holderMu3`, `holderMu4`, `holderRho3`, `holderRho4` -/

/-- Vanishing of `holderStepAmp κ₀ κ q a 0 = 0`. -/
theorem holderStepAmp_zero_right (κ₀ κ q a : ℝ) : holderStepAmp κ₀ κ q a 0 = 0 := by
  simp [holderStepAmp]

/-- Nonnegativity of `holderStepAmp κ₀ κ q a m` for `a ∈ [0, ρ₁]` and `m ∈ [0, 1]`. -/
theorem holderStepAmp_nonneg {a m : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ holderRho1 κ₀ κ q) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ holderStepAmp κ₀ κ q a m := by
  have h1 := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha0 ha1
  have hmq : m ^ q ≤ 1 := by
    calc m ^ q ≤ 1 ^ q := Real.rpow_le_rpow hm0 hm1 hq.le
      _ = 1 := Real.one_rpow q
  have haq_nn : 0 ≤ a ^ q := Real.rpow_nonneg ha0 q
  have hdm : 0 < 1 - κ₀ * m ^ q * a ^ q := by
    have : κ₀ * m ^ q * a ^ q ≤ κ₀ * 1 * a ^ q := by gcongr
    linarith
  have hdp : 0 < 1 - holderP κ₀ κ q a := sub_pos.mpr (holderP_lt_one hκ₀ hκ hq ha0 ha1)
  have hm1q_nn : 0 ≤ (holderMu1 κ₀ κ q a) ^ q :=
    Real.rpow_nonneg (holderMu1_nonneg hκ₀ hκ hq ha0 ha1) q
  have hmq_nn : 0 ≤ m ^ q := Real.rpow_nonneg hm0 q
  rw [holderStepAmp]
  positivity

/-- Monotonicity of `holderStepAmp` in `(a, m)` when `a` increases and `m` strictly increases. -/
theorem holderStepAmp_lt_of_le_of_lt {a₁ a₂ m₁ m₂ : ℝ} (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q)
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂1 : a₂ ≤ holderRho1 κ₀ κ q) (ha₂_pos : 0 < a₂)
    (hm₁0 : 0 ≤ m₁) (hm₁₂ : m₁ < m₂) (hm₂1 : m₂ ≤ 1) :
    holderStepAmp κ₀ κ q a₁ m₁ < holderStepAmp κ₀ κ q a₂ m₂ := by
  have hm₂_pos : 0 < m₂ := hm₁0.trans_lt hm₁₂
  have hm₁1 : m₁ ≤ 1 := hm₁₂.le.trans hm₂1
  have ha₁1 : a₁ ≤ holderRho1 κ₀ κ q := ha₁₂.trans ha₂1
  have ha1q_nn : 0 ≤ a₁ ^ q := Real.rpow_nonneg ha₁0 q
  have ha2q_pos : 0 < a₂ ^ q := Real.rpow_pos_of_pos ha₂_pos q
  have haq_le : a₁ ^ q ≤ a₂ ^ q := Real.rpow_le_rpow ha₁0 ha₁₂ hq.le
  have hm1q_nn : 0 ≤ m₁ ^ q := Real.rpow_nonneg hm₁0 q
  have hm2q_pos : 0 < m₂ ^ q := Real.rpow_pos_of_pos hm₂_pos q
  have hmq_lt : m₁ ^ q < m₂ ^ q := Real.rpow_lt_rpow hm₁0 hm₁₂ hq
  have hda1 : 0 < 1 - κ₀ * a₁ ^ q := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha₁0 ha₁1
  have hda2 : 0 < 1 - κ₀ * a₂ ^ q := one_sub_κ₀_rpow_pos hκ₀ hκ hq (ha₁0.trans ha₁₂) ha₂1
  have hmq1_le : m₁ ^ q ≤ 1 := (Real.rpow_le_rpow hm₁0 hm₁1 hq.le).trans_eq (Real.one_rpow q)
  have hmq2_le : m₂ ^ q ≤ 1 := (Real.rpow_le_rpow hm₂_pos.le hm₂1 hq.le).trans_eq (Real.one_rpow q)
  have hdm1 : 0 < 1 - κ₀ * m₁ ^ q * a₁ ^ q := by
    have : κ₀ * m₁ ^ q * a₁ ^ q ≤ κ₀ * 1 * a₁ ^ q := by gcongr
    linarith
  have hdm2 : 0 < 1 - κ₀ * m₂ ^ q * a₂ ^ q := by
    have : κ₀ * m₂ ^ q * a₂ ^ q ≤ κ₀ * 1 * a₂ ^ q := by gcongr
    linarith
  have hdp1 : 0 < 1 - holderP κ₀ κ q a₁ := sub_pos.mpr (holderP_lt_one hκ₀ hκ hq ha₁0 ha₁1)
  have hdp2 : 0 < 1 - holderP κ₀ κ q a₂ :=
    sub_pos.mpr (holderP_lt_one hκ₀ hκ hq (ha₁0.trans ha₁₂) ha₂1)
  have hp_le : holderP κ₀ κ q a₁ ≤ holderP κ₀ κ q a₂ :=
    (holderP_strictMonoOn hκ₀ hκ hq).monotoneOn ⟨ha₁0, ha₁1⟩ ⟨ha₁0.trans ha₁₂, ha₂1⟩ ha₁₂
  have hu1_le : (holderMu1 κ₀ κ q a₁) ^ q ≤ (holderMu1 κ₀ κ q a₂) ^ q :=
    Real.rpow_le_rpow (holderMu1_nonneg hκ₀ hκ hq ha₁0 ha₁1)
      ((holderMu1_strictMonoOn hκ₀ hκ hq).monotoneOn ⟨ha₁0, ha₁1⟩ ⟨ha₁0.trans ha₁₂, ha₂1⟩ ha₁₂)
      hq.le
  have hu1_nn : 0 ≤ (holderMu1 κ₀ κ q a₁) ^ q :=
    Real.rpow_nonneg (holderMu1_nonneg hκ₀ hκ hq ha₁0 ha₁1) q
  have hq1 : 0 < q + 1 := by linarith
  have hu2_nn : 0 ≤ (holderMu1 κ₀ κ q a₂) ^ q :=
    Real.rpow_nonneg (holderMu1_nonneg hκ₀ hκ hq (ha₁0.trans ha₁₂) ha₂1) q
  have hma_le : m₁ ^ q * a₁ ^ q ≤ m₂ ^ q * a₂ ^ q := mul_le_mul hmq_lt.le haq_le ha1q_nn hm2q_pos.le
  -- Bracket term 1, 2, 3 are each nondecreasing, and bracket at `(a₂, m₂)` is strictly positive!
  have ht1 :
      κ * m₁ ^ q * a₁ ^ q / ((q + 1) * (1 - κ₀ * m₁ ^ q * a₁ ^ q)) ≤
        κ * m₂ ^ q * a₂ ^ q / ((q + 1) * (1 - κ₀ * m₂ ^ q * a₂ ^ q)) := by
    have hnum : κ * m₁ ^ q * a₁ ^ q ≤ κ * m₂ ^ q * a₂ ^ q := by
      calc κ * m₁ ^ q * a₁ ^ q = κ * (m₁ ^ q * a₁ ^ q) := by ring
        _ ≤ κ * (m₂ ^ q * a₂ ^ q) := mul_le_mul_of_nonneg_left hma_le hκ.le
        _ = κ * m₂ ^ q * a₂ ^ q := by ring
    have hden : (q + 1) * (1 - κ₀ * m₂ ^ q * a₂ ^ q) ≤ (q + 1) * (1 - κ₀ * m₁ ^ q * a₁ ^ q) := by
      have h1 : κ₀ * (m₁ ^ q * a₁ ^ q) ≤ κ₀ * (m₂ ^ q * a₂ ^ q) :=
        mul_le_mul_of_nonneg_left hma_le hκ₀.le
      nlinarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have ht2 :
      (1 / (1 - κ₀ * m₁ ^ q * a₁ ^ q)) * κ * ((holderMu1 κ₀ κ q a₁) ^ q + m₁ ^ q) * a₁ ^ q *
          ((1 / (1 - holderP κ₀ κ q a₁)) * (1 + κ₀ / (q + 1) * m₁ ^ q * a₁ ^ q)) ≤
        (1 / (1 - κ₀ * m₂ ^ q * a₂ ^ q)) * κ * ((holderMu1 κ₀ κ q a₂) ^ q + m₂ ^ q) * a₂ ^ q *
          ((1 / (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q)) := by
    have hinv1 : 1 / (1 - κ₀ * m₁ ^ q * a₁ ^ q) ≤ 1 / (1 - κ₀ * m₂ ^ q * a₂ ^ q) :=
      one_div_le_one_div_of_le hdm2 (by
        have h1 : κ₀ * (m₁ ^ q * a₁ ^ q) ≤ κ₀ * (m₂ ^ q * a₂ ^ q) :=
          mul_le_mul_of_nonneg_left hma_le hκ₀.le
        linarith)
    have hinvp : 1 / (1 - holderP κ₀ κ q a₁) ≤ 1 / (1 - holderP κ₀ κ q a₂) :=
      one_div_le_one_div_of_le hdp2 (by linarith)
    have hf1 : 1 + κ₀ / (q + 1) * m₁ ^ q * a₁ ^ q ≤ 1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q := by
      have : κ₀ / (q + 1) * (m₁ ^ q * a₁ ^ q) ≤ κ₀ / (q + 1) * (m₂ ^ q * a₂ ^ q) :=
        mul_le_mul_of_nonneg_left hma_le (by positivity)
      linarith
    have hsum : (holderMu1 κ₀ κ q a₁) ^ q + m₁ ^ q ≤ (holderMu1 κ₀ κ q a₂) ^ q + m₂ ^ q :=
      add_le_add hu1_le hmq_lt.le
    have hA : (1 / (1 - κ₀ * m₁ ^ q * a₁ ^ q)) * κ * ((holderMu1 κ₀ κ q a₁) ^ q + m₁ ^ q) ≤
        (1 / (1 - κ₀ * m₂ ^ q * a₂ ^ q)) * κ * ((holderMu1 κ₀ κ q a₂) ^ q + m₂ ^ q) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hinv1 hκ.le) hsum (by positivity) (by positivity)
    have hB : (1 / (1 - κ₀ * m₁ ^ q * a₁ ^ q)) * κ * ((holderMu1 κ₀ κ q a₁) ^ q + m₁ ^ q) *
          a₁ ^ q ≤
        (1 / (1 - κ₀ * m₂ ^ q * a₂ ^ q)) * κ * ((holderMu1 κ₀ κ q a₂) ^ q + m₂ ^ q) *
          a₂ ^ q :=
      mul_le_mul hA haq_le ha1q_nn (by positivity)
    have hC : (1 / (1 - holderP κ₀ κ q a₁)) * (1 + κ₀ / (q + 1) * m₁ ^ q * a₁ ^ q) ≤
        (1 / (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q) :=
      mul_le_mul hinvp hf1 (by positivity) (by positivity)
    exact mul_le_mul hB hC (by positivity) (by positivity)
  have ht3 :
      (1 / (1 - κ₀ * a₁ ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a₁) ^ q) * a₁ ^ q /
          (1 - holderP κ₀ κ q a₁)) * (1 + κ₀ / (q + 1) * m₁ ^ q * a₁ ^ q) ≤
        (1 / (1 - κ₀ * a₂ ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a₂) ^ q) * a₂ ^ q /
          (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q) := by
    have hinv_a : 1 / (1 - κ₀ * a₁ ^ q) ≤ 1 / (1 - κ₀ * a₂ ^ q) :=
      one_div_le_one_div_of_le hda2 (by nlinarith)
    have hf1 : 1 + κ₀ / (q + 1) * m₁ ^ q * a₁ ^ q ≤ 1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q := by
      have : κ₀ / (q + 1) * (m₁ ^ q * a₁ ^ q) ≤ κ₀ / (q + 1) * (m₂ ^ q * a₂ ^ q) :=
        mul_le_mul_of_nonneg_left hma_le (by positivity)
      linarith
    have hnum_mid : κ * (1 + (holderMu1 κ₀ κ q a₁) ^ q) * a₁ ^ q ≤
        κ * (1 + (holderMu1 κ₀ κ q a₂) ^ q) * a₂ ^ q :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hu1_le 1) hκ.le)
        haq_le ha1q_nn (by positivity)
    have hmid :
        κ * (1 + (holderMu1 κ₀ κ q a₁) ^ q) * a₁ ^ q / (1 - holderP κ₀ κ q a₁) ≤
          κ * (1 + (holderMu1 κ₀ κ q a₂) ^ q) * a₂ ^ q / (1 - holderP κ₀ κ q a₂) :=
      div_le_div₀ (by positivity) hnum_mid hdp2 (by linarith)
    have hleft :
        (1 / (1 - κ₀ * a₁ ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a₁) ^ q) * a₁ ^ q /
            (1 - holderP κ₀ κ q a₁)) ≤
          (1 / (1 - κ₀ * a₂ ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a₂) ^ q) * a₂ ^ q /
            (1 - holderP κ₀ κ q a₂)) :=
      mul_le_mul hinv_a hmid (by positivity) (by positivity)
    exact mul_le_mul hleft hf1 (by positivity) (by positivity)
  have hbrack_le :
      (κ * m₁ ^ q * a₁ ^ q / ((q + 1) * (1 - κ₀ * m₁ ^ q * a₁ ^ q)) +
        (1 / (1 - κ₀ * m₁ ^ q * a₁ ^ q)) * κ * ((holderMu1 κ₀ κ q a₁) ^ q + m₁ ^ q) * a₁ ^ q *
          ((1 / (1 - holderP κ₀ κ q a₁)) * (1 + κ₀ / (q + 1) * m₁ ^ q * a₁ ^ q)) +
        (1 / (1 - κ₀ * a₁ ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a₁) ^ q) * a₁ ^ q /
          (1 - holderP κ₀ κ q a₁)) * (1 + κ₀ / (q + 1) * m₁ ^ q * a₁ ^ q)) ≤
      (κ * m₂ ^ q * a₂ ^ q / ((q + 1) * (1 - κ₀ * m₂ ^ q * a₂ ^ q)) +
        (1 / (1 - κ₀ * m₂ ^ q * a₂ ^ q)) * κ * ((holderMu1 κ₀ κ q a₂) ^ q + m₂ ^ q) * a₂ ^ q *
          ((1 / (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q)) +
        (1 / (1 - κ₀ * a₂ ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a₂) ^ q) * a₂ ^ q /
          (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q)) :=
    add_le_add (add_le_add ht1 ht2) ht3
  have hbrack2_pos :
      0 < κ * m₂ ^ q * a₂ ^ q / ((q + 1) * (1 - κ₀ * m₂ ^ q * a₂ ^ q)) +
        (1 / (1 - κ₀ * m₂ ^ q * a₂ ^ q)) * κ * ((holderMu1 κ₀ κ q a₂) ^ q + m₂ ^ q) * a₂ ^ q *
          ((1 / (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q)) +
        (1 / (1 - κ₀ * a₂ ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a₂) ^ q) * a₂ ^ q /
          (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q) := by
    have h1 : 0 < κ * m₂ ^ q * a₂ ^ q / ((q + 1) * (1 - κ₀ * m₂ ^ q * a₂ ^ q)) := by positivity
    have h2 : 0 ≤ (1 / (1 - κ₀ * m₂ ^ q * a₂ ^ q)) * κ * ((holderMu1 κ₀ κ q a₂) ^ q + m₂ ^ q) *
        a₂ ^ q * ((1 / (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q)) := by
      positivity
    have h3 : 0 ≤ (1 / (1 - κ₀ * a₂ ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a₂) ^ q) * a₂ ^ q /
        (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q) := by positivity
    linarith
  rw [holderStepAmp, holderStepAmp]
  calc _ ≤ (κ * m₂ ^ q * a₂ ^ q / ((q + 1) * (1 - κ₀ * m₂ ^ q * a₂ ^ q)) +
        (1 / (1 - κ₀ * m₂ ^ q * a₂ ^ q)) * κ * ((holderMu1 κ₀ κ q a₂) ^ q + m₂ ^ q) * a₂ ^ q *
          ((1 / (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q)) +
        (1 / (1 - κ₀ * a₂ ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a₂) ^ q) * a₂ ^ q /
          (1 - holderP κ₀ κ q a₂)) * (1 + κ₀ / (q + 1) * m₂ ^ q * a₂ ^ q)) * m₁ :=
        mul_le_mul_of_nonneg_right hbrack_le hm₁0
      _ < _ := mul_lt_mul_of_pos_left hm₁₂ hbrack2_pos

/-- Continuity of `a ↦ holderStepAmp κ₀ κ q a (g a)` on `[0, b]` whenever `g` is continuous and
takes values in `[0, 1]`. -/
private lemma continuousOn_holderStepAmp_comp {g : ℝ → ℝ} {b : ℝ}
    (hκ₀ : 0 < κ₀) (hκ : 0 < κ) (hq : 0 < q) (hb : b ≤ holderRho1 κ₀ κ q)
    (hg_cont : ContinuousOn g (Icc 0 b))
    (hg_mem : ∀ a ∈ Icc 0 b, g a ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun a ↦ holderStepAmp κ₀ κ q a (g a)) (Icc 0 b) := by
  have hsub : Icc 0 b ⊆ Icc 0 (holderRho1 κ₀ κ q) := Icc_subset_Icc_right hb
  have hpow : ContinuousOn (fun a : ℝ ↦ a ^ q) (Icc 0 b) :=
    fun a _ ↦ (Real.continuousAt_rpow_const a q (Or.inr hq.le)).continuousWithinAt
  have hgpow : ContinuousOn (fun a : ℝ ↦ (g a) ^ q) (Icc 0 b) :=
    fun a ha ↦ (Real.continuousAt_rpow_const (g a) q (Or.inr hq.le)).comp_continuousWithinAt
      (hg_cont a ha)
  have hm1pow : ContinuousOn (fun a : ℝ ↦ (holderMu1 κ₀ κ q a) ^ q) (Icc 0 b) :=
    fun a ha ↦
      ((Real.continuousAt_rpow_const (holderMu1 κ₀ κ q a) q
        (Or.inr hq.le)).comp_continuousWithinAt
        ((holderMu1_continuousOn hκ₀ hκ hq).mono hsub a ha))
  have hP : ContinuousOn (holderP κ₀ κ q) (Icc 0 b) := (holderP_continuousOn hκ₀ hκ hq).mono hsub
  have hda : ContinuousOn (fun a : ℝ ↦ 1 - κ₀ * a ^ q) (Icc 0 b) :=
    continuousOn_const.sub (continuousOn_const.mul hpow)
  have hda_ne : ∀ a ∈ Icc 0 b, 1 - κ₀ * a ^ q ≠ 0 :=
    fun a ha ↦ (one_sub_κ₀_rpow_pos hκ₀ hκ hq ha.1 (ha.2.trans hb)).ne'
  have hdm : ContinuousOn (fun a : ℝ ↦ 1 - κ₀ * (g a) ^ q * a ^ q) (Icc 0 b) :=
    continuousOn_const.sub ((continuousOn_const.mul hgpow).mul hpow)
  have hdm_ne : ∀ a ∈ Icc 0 b, 1 - κ₀ * (g a) ^ q * a ^ q ≠ 0 := by
    intro a ha
    have h1 := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha.1 (ha.2.trans hb)
    have hgq : (g a) ^ q ≤ 1 :=
      (Real.rpow_le_rpow (hg_mem a ha).1 (hg_mem a ha).2 hq.le).trans_eq (Real.one_rpow q)
    have haq_nn : 0 ≤ a ^ q := Real.rpow_nonneg ha.1 q
    have : κ₀ * (g a) ^ q * a ^ q ≤ κ₀ * 1 * a ^ q := by gcongr
    linarith
  have hdp : ContinuousOn (fun a : ℝ ↦ 1 - holderP κ₀ κ q a) (Icc 0 b) :=
    continuousOn_const.sub hP
  have hdp_ne : ∀ a ∈ Icc 0 b, 1 - holderP κ₀ κ q a ≠ 0 :=
    fun a ha ↦ (sub_pos.mpr (holderP_lt_one hκ₀ hκ hq ha.1 (ha.2.trans hb))).ne'
  have hq1_ne : ∀ a ∈ Icc 0 b, (q + 1) * (1 - κ₀ * (g a) ^ q * a ^ q) ≠ 0 :=
    fun a ha ↦ mul_ne_zero (by linarith) (hdm_ne a ha)
  unfold holderStepAmp
  refine (((((continuousOn_const.mul hgpow).mul hpow).div
    (continuousOn_const.mul hdm) hq1_ne).add ?_).add ?_).mul hg_cont
  · refine (((((continuousOn_const.div hdm hdm_ne).mul continuousOn_const).mul
      (hm1pow.add hgpow)).mul hpow).mul ?_)
    exact (continuousOn_const.div hdp hdp_ne).mul
      (continuousOn_const.add ((continuousOn_const.mul hgpow).mul hpow))
  · refine ((continuousOn_const.div hda hda_ne).mul ?_).mul
      (continuousOn_const.add ((continuousOn_const.mul hgpow).mul hpow))
    exact ((continuousOn_const.mul (continuousOn_const.add hm1pow)).mul hpow).div hdp hdp_ne

/-- Initial value `μ₃(0) = 0` for `0 < q`. -/
theorem holderMu3_zero (hq : 0 < q) : holderMu3 κ₀ κ q 0 = 0 := by
  rw [holderMu3, holderMu2_zero hq, holderStepAmp_zero_right]

/-- Nonnegativity `0 ≤ μ₃(a)` on `[0, ρ₂]`. -/
theorem holderMu3_nonneg {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha2 : a ≤ holderRho2 κ₀ κ q) :
    0 ≤ holderMu3 κ₀ κ q a := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  have ha1 : a ≤ holderRho1 κ₀ κ q := ha2.trans (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  exact holderStepAmp_nonneg hκ₀ hκ hq ha0 ha1 (holderMu2_nonneg hκ₀ hκ hq ha0 ha1)
    (holderMu2_le_one hκ₀ hκ₀κ hq ha0 ha2)

/-- At `a = ρ₂`, `μ₃(ρ₂) = μ₂(ρ₂) + Term₃(ρ₂) > 1`. -/
theorem holderMu3_rho2_gt_one (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    1 < holderMu3 κ₀ κ q (holderRho2 κ₀ κ q) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  set a := holderRho2 κ₀ κ q
  have ha_pos : 0 < a := holderRho2_pos hκ₀ hκ₀κ hq
  have ha1 : a ≤ holderRho1 κ₀ κ q := (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  have hm2 : holderMu2 κ₀ κ q a = 1 := holderMu2_rho2 hκ₀ hκ₀κ hq
  have hda : 0 < 1 - κ₀ * a ^ q := one_sub_κ₀_rpow_pos hκ₀ hκ hq ha_pos.le ha1
  have hdp : 0 < 1 - holderP κ₀ κ q a := sub_pos.mpr (holderP_lt_one hκ₀ hκ hq ha_pos.le ha1)
  have haq_pos : 0 < a ^ q := Real.rpow_pos_of_pos ha_pos q
  have hu1_nn : 0 ≤ (holderMu1 κ₀ κ q a) ^ q :=
    Real.rpow_nonneg (holderMu1_nonneg hκ₀ hκ hq ha_pos.le ha1) q
  have hterm3_pos :
      0 < (1 / (1 - κ₀ * a ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * a ^ q /
        (1 - holderP κ₀ κ q a)) * (1 + κ₀ / (q + 1) * 1 ^ q * a ^ q) := by
    rw [Real.one_rpow]; positivity
  set aq := a ^ q
  set m1q := (holderMu1 κ₀ κ q a) ^ q
  set pa := holderP κ₀ κ q a
  have hq1 : q + 1 ≠ 0 := by linarith
  have hda_ne : 1 - κ₀ * aq ≠ 0 := hda.ne'
  have hdp_ne : 1 - pa ≠ 0 := hdp.ne'
  have halg :
      (κ * 1 * aq / ((q + 1) * (1 - κ₀ * 1 * aq)) +
        (1 / (1 - κ₀ * 1 * aq)) * κ * (m1q + 1) * aq *
          ((1 / (1 - pa)) * (1 + κ₀ / (q + 1) * 1 * aq)) +
        (1 / (1 - κ₀ * aq)) * (κ * (1 + m1q) * aq / (1 - pa)) *
          (1 + κ₀ / (q + 1) * 1 * aq)) * 1 =
      (1 / (1 - κ₀ * aq)) *
        (κ * aq / (q + 1) + κ * (1 + m1q) * (κ₀ / (q + 1) * aq + 1) * aq / (1 - pa)) +
        (1 / (1 - κ₀ * aq)) * (κ * (1 + m1q) * aq / (1 - pa)) *
          (1 + κ₀ / (q + 1) * 1 * aq) := by
    field_simp
    ring
  have h1 : holderMu2 κ₀ κ q a =
      (1 / (1 - κ₀ * aq)) *
        (κ * aq / (q + 1) +
          κ * (1 + m1q) * (κ₀ / (q + 1) * aq + 1) * aq / (1 - pa)) :=
    holderMu2_def _ _ _ _
  have hsplit : holderMu3 κ₀ κ q a =
      1 +
        (1 / (1 - κ₀ * a ^ q)) * (κ * (1 + (holderMu1 κ₀ κ q a) ^ q) * a ^ q /
          (1 - holderP κ₀ κ q a)) * (1 + κ₀ / (q + 1) * 1 ^ q * a ^ q) := by
    rw [holderMu3, holderStepAmp, hm2, Real.one_rpow]
    calc (κ * 1 * aq / ((q + 1) * (1 - κ₀ * 1 * aq)) +
          (1 / (1 - κ₀ * 1 * aq)) * κ * (m1q + 1) * aq *
            ((1 / (1 - pa)) * (1 + κ₀ / (q + 1) * 1 * aq)) +
          (1 / (1 - κ₀ * aq)) * (κ * (1 + m1q) * aq / (1 - pa)) *
            (1 + κ₀ / (q + 1) * 1 * aq)) * 1
        = (1 / (1 - κ₀ * aq)) *
            (κ * aq / (q + 1) + κ * (1 + m1q) * (κ₀ / (q + 1) * aq + 1) * aq / (1 - pa)) +
            (1 / (1 - κ₀ * aq)) * (κ * (1 + m1q) * aq / (1 - pa)) *
              (1 + κ₀ / (q + 1) * 1 * aq) := halg
      _ = holderMu2 κ₀ κ q a +
            (1 / (1 - κ₀ * aq)) * (κ * (1 + m1q) * aq / (1 - pa)) *
              (1 + κ₀ / (q + 1) * 1 * aq) := by rw [← h1]
      _ = 1 +
            (1 / (1 - κ₀ * aq)) * (κ * (1 + m1q) * aq / (1 - pa)) *
              (1 + κ₀ / (q + 1) * 1 * aq) := by rw [hm2]
  rw [hsplit]
  linarith

/-- Strict monotonicity of `μ₃` on `[0, ρ₂]`. -/
theorem holderMu3_strictMonoOn (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    StrictMonoOn (holderMu3 κ₀ κ q) (Icc 0 (holderRho2 κ₀ κ q)) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  have hr21 : holderRho2 κ₀ κ q ≤ holderRho1 κ₀ κ q := (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  intro a ha b hb hab
  have hm_lt : holderMu2 κ₀ κ q a < holderMu2 κ₀ κ q b :=
    holderMu2_strictMonoOn hκ₀ hκ hq ⟨ha.1, ha.2.trans hr21⟩ ⟨hb.1, hb.2.trans hr21⟩ hab
  exact holderStepAmp_lt_of_le_of_lt hκ₀ hκ hq ha.1 hab.le (hb.2.trans hr21)
    (ha.1.trans_lt hab) (holderMu2_nonneg hκ₀ hκ hq ha.1 (ha.2.trans hr21))
    hm_lt (holderMu2_le_one hκ₀ hκ₀κ hq hb.1 hb.2)

/-- Continuity of `μ₃` on `[0, ρ₂]`. -/
theorem holderMu3_continuousOn (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    ContinuousOn (holderMu3 κ₀ κ q) (Icc 0 (holderRho2 κ₀ κ q)) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  have hr21 : holderRho2 κ₀ κ q ≤ holderRho1 κ₀ κ q := (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  exact continuousOn_holderStepAmp_comp hκ₀ hκ hq hr21
    ((holderMu2_continuousOn hκ₀ hκ hq).mono (Icc_subset_Icc_right hr21))
    (fun a ha ↦ ⟨holderMu2_nonneg hκ₀ hκ hq ha.1 (ha.2.trans hr21),
      holderMu2_le_one hκ₀ hκ₀κ hq ha.1 ha.2⟩)

/-- Unique root specification for `ρ₃` on `[0, ρ₂]`: `0 < ρ₃ < ρ₂`, `μ₃(ρ₃) = 1`, and
`μ₃(a) < 1` on `[0, ρ₃)`. -/
theorem holderRho3_spec (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    0 < holderRho3 κ₀ κ q ∧ holderRho3 κ₀ κ q < holderRho2 κ₀ κ q ∧
      holderMu3 κ₀ κ q (holderRho3 κ₀ κ q) = 1 ∧
      (∀ a ∈ Ico 0 (holderRho3 κ₀ κ q), holderMu3 κ₀ κ q a < 1) ∧
      ∀ r' ∈ Icc 0 (holderRho2 κ₀ κ q), holderMu3 κ₀ κ q r' = 1 → r' = holderRho3 κ₀ κ q :=
  exists_unique_root_Icc (holderRho2_pos hκ₀ hκ₀κ hq)
    (holderMu3_continuousOn hκ₀ hκ₀κ hq) (holderMu3_strictMonoOn hκ₀ hκ₀κ hq)
    (by rw [holderMu3_zero hq]; norm_num) (holderMu3_rho2_gt_one hκ₀ hκ₀κ hq)

/-- Positivity `0 < ρ₃` for `0 < κ₀ ≤ κ` and `0 < q`. -/
theorem holderRho3_pos (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    0 < holderRho3 κ₀ κ q := (holderRho3_spec hκ₀ hκ₀κ hq).1

/-- Strict inequality `ρ₃ < ρ₂`. -/
theorem holderRho3_lt_rho2 (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    holderRho3 κ₀ κ q < holderRho2 κ₀ κ q := (holderRho3_spec hκ₀ hκ₀κ hq).2.1

/-- Root identity `μ₃(ρ₃) = 1`. -/
theorem holderMu3_rho3 (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    holderMu3 κ₀ κ q (holderRho3 κ₀ κ q) = 1 := (holderRho3_spec hκ₀ hκ₀κ hq).2.2.1

/-- Strict bound `μ₃(a) < 1` on `[0, ρ₃)`. -/
theorem holderMu3_lt_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha3 : a < holderRho3 κ₀ κ q) :
    holderMu3 κ₀ κ q a < 1 :=
  (holderRho3_spec hκ₀ hκ₀κ hq).2.2.2.1 a ⟨ha0, ha3⟩

/-- Upper bound `μ₃(a) ≤ 1` on `[0, ρ₃]`. -/
theorem holderMu3_le_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha3 : a ≤ holderRho3 κ₀ κ q) :
    holderMu3 κ₀ κ q a ≤ 1 := by
  rcases ha3.eq_or_lt with rfl | hlt
  · exact (holderMu3_rho3 hκ₀ hκ₀κ hq).le
  · exact (holderMu3_lt_one hκ₀ hκ₀κ hq ha0 hlt).le

/-! ### 5. Analysis of `holderMu4`, `holderRho4`, and `holderRho` -/

/-- Initial value `μ₄(0) = 0` for `0 < q`. -/
theorem holderMu4_zero (hq : 0 < q) : holderMu4 κ₀ κ q 0 = 0 := by
  rw [holderMu4, holderMu3_zero hq, holderStepAmp_zero_right]

/-- Nonnegativity `0 ≤ μ₄(a)` on `[0, ρ₃]`. -/
theorem holderMu4_nonneg {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha3 : a ≤ holderRho3 κ₀ κ q) :
    0 ≤ holderMu4 κ₀ κ q a := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  have ha2 : a ≤ holderRho2 κ₀ κ q := ha3.trans (holderRho3_lt_rho2 hκ₀ hκ₀κ hq).le
  have ha1 : a ≤ holderRho1 κ₀ κ q := ha2.trans (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  exact holderStepAmp_nonneg hκ₀ hκ hq ha0 ha1 (holderMu3_nonneg hκ₀ hκ₀κ hq ha0 ha2)
    (holderMu3_le_one hκ₀ hκ₀κ hq ha0 ha3)

/-- At `a = ρ₃`, since `μ₂(ρ₃) < 1 = μ₃(ρ₃)` and `holderStepAmp` is strictly increasing in `m`,
we immediately obtain `μ₄(ρ₃) = F(ρ₃, μ₃(ρ₃)) > F(ρ₃, μ₂(ρ₃)) = μ₃(ρ₃) = 1`. -/
theorem holderMu4_rho3_gt_one (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    1 < holderMu4 κ₀ κ q (holderRho3 κ₀ κ q) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  set a := holderRho3 κ₀ κ q
  have ha_pos : 0 < a := holderRho3_pos hκ₀ hκ₀κ hq
  have ha2 : a < holderRho2 κ₀ κ q := holderRho3_lt_rho2 hκ₀ hκ₀κ hq
  have ha1 : a ≤ holderRho1 κ₀ κ q := ha2.le.trans (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  have hm3 : holderMu3 κ₀ κ q a = 1 := holderMu3_rho3 hκ₀ hκ₀κ hq
  have hm2_lt : holderMu2 κ₀ κ q a < holderMu3 κ₀ κ q a := by
    rw [hm3]
    exact holderMu2_lt_one hκ₀ hκ₀κ hq ha_pos.le ha2
  calc (1 : ℝ) = holderMu3 κ₀ κ q a := hm3.symm
    _ = holderStepAmp κ₀ κ q a (holderMu2 κ₀ κ q a) := rfl
    _ < holderStepAmp κ₀ κ q a (holderMu3 κ₀ κ q a) :=
        holderStepAmp_lt_of_le_of_lt hκ₀ hκ hq ha_pos.le le_rfl ha1 ha_pos
          (holderMu2_nonneg hκ₀ hκ hq ha_pos.le ha1) hm2_lt hm3.le
    _ = holderMu4 κ₀ κ q a := rfl

/-- Strict monotonicity of `μ₄` on `[0, ρ₃]`. -/
theorem holderMu4_strictMonoOn (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    StrictMonoOn (holderMu4 κ₀ κ q) (Icc 0 (holderRho3 κ₀ κ q)) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  have hr32 : holderRho3 κ₀ κ q ≤ holderRho2 κ₀ κ q := (holderRho3_lt_rho2 hκ₀ hκ₀κ hq).le
  have hr31 : holderRho3 κ₀ κ q ≤ holderRho1 κ₀ κ q :=
    hr32.trans (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  intro a ha b hb hab
  have hm_lt : holderMu3 κ₀ κ q a < holderMu3 κ₀ κ q b :=
    holderMu3_strictMonoOn hκ₀ hκ₀κ hq ⟨ha.1, ha.2.trans hr32⟩ ⟨hb.1, hb.2.trans hr32⟩ hab
  exact holderStepAmp_lt_of_le_of_lt hκ₀ hκ hq ha.1 hab.le (hb.2.trans hr31)
    (ha.1.trans_lt hab) (holderMu3_nonneg hκ₀ hκ₀κ hq ha.1 (ha.2.trans hr32))
    hm_lt (holderMu3_le_one hκ₀ hκ₀κ hq hb.1 hb.2)

/-- Continuity of `μ₄` on `[0, ρ₃]`. -/
theorem holderMu4_continuousOn (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    ContinuousOn (holderMu4 κ₀ κ q) (Icc 0 (holderRho3 κ₀ κ q)) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  have hr32 : holderRho3 κ₀ κ q ≤ holderRho2 κ₀ κ q := (holderRho3_lt_rho2 hκ₀ hκ₀κ hq).le
  have hr31 : holderRho3 κ₀ κ q ≤ holderRho1 κ₀ κ q :=
    hr32.trans (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  exact continuousOn_holderStepAmp_comp hκ₀ hκ hq hr31
    ((holderMu3_continuousOn hκ₀ hκ₀κ hq).mono (Icc_subset_Icc_right hr32))
    (fun a ha ↦ ⟨holderMu3_nonneg hκ₀ hκ₀κ hq ha.1 (ha.2.trans hr32),
      holderMu3_le_one hκ₀ hκ₀κ hq ha.1 ha.2⟩)

/-- Unique root specification for `ρ₄` on `[0, ρ₃]`: `0 < ρ₄ < ρ₃`, `μ₄(ρ₄) = 1`, and
`μ₄(a) < 1` on `[0, ρ₄)`. -/
theorem holderRho4_spec (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    0 < holderRho4 κ₀ κ q ∧ holderRho4 κ₀ κ q < holderRho3 κ₀ κ q ∧
      holderMu4 κ₀ κ q (holderRho4 κ₀ κ q) = 1 ∧
      (∀ a ∈ Ico 0 (holderRho4 κ₀ κ q), holderMu4 κ₀ κ q a < 1) ∧
      ∀ r' ∈ Icc 0 (holderRho3 κ₀ κ q), holderMu4 κ₀ κ q r' = 1 → r' = holderRho4 κ₀ κ q :=
  exists_unique_root_Icc (holderRho3_pos hκ₀ hκ₀κ hq)
    (holderMu4_continuousOn hκ₀ hκ₀κ hq) (holderMu4_strictMonoOn hκ₀ hκ₀κ hq)
    (by rw [holderMu4_zero hq]; norm_num) (holderMu4_rho3_gt_one hκ₀ hκ₀κ hq)

/-- Positivity `0 < ρ₄` for `0 < κ₀ ≤ κ` and `0 < q`. -/
theorem holderRho4_pos (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    0 < holderRho4 κ₀ κ q := (holderRho4_spec hκ₀ hκ₀κ hq).1

/-- Strict inequality `ρ₄ < ρ₃`. -/
theorem holderRho4_lt_rho3 (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    holderRho4 κ₀ κ q < holderRho3 κ₀ κ q := (holderRho4_spec hκ₀ hκ₀κ hq).2.1

/-- Root identity `μ₄(ρ₄) = 1`. -/
theorem holderMu4_rho4 (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    holderMu4 κ₀ κ q (holderRho4 κ₀ κ q) = 1 := (holderRho4_spec hκ₀ hκ₀κ hq).2.2.1

/-- Strict bound `μ₄(a) < 1` on `[0, ρ₄)`. -/
theorem holderMu4_lt_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha4 : a < holderRho4 κ₀ κ q) :
    holderMu4 κ₀ κ q a < 1 :=
  (holderRho4_spec hκ₀ hκ₀κ hq).2.2.2.1 a ⟨ha0, ha4⟩

/-- The minimum radius `holderRho` coincides with `holderRho4`. -/
theorem holderRho_eq_rho4 (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    holderRho κ₀ κ q = holderRho4 κ₀ κ q := by
  have h43 := (holderRho4_lt_rho3 hκ₀ hκ₀κ hq).le
  have h32 := (holderRho3_lt_rho2 hκ₀ hκ₀κ hq).le
  have h21 := (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  rw [holderRho, min_eq_right h21, min_eq_right h43, min_eq_right (h43.trans h32)]

/-- Strict ordering chain `0 < ρ = ρ₄ < ρ₃ < ρ₂ < ρ₁ < (1 / κ₀) ^ (1 / q)`. -/
theorem holderRho_chain (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    0 < holderRho κ₀ κ q ∧
      holderRho κ₀ κ q < holderRho3 κ₀ κ q ∧
      holderRho3 κ₀ κ q < holderRho2 κ₀ κ q ∧
      holderRho2 κ₀ κ q < holderRho1 κ₀ κ q ∧
      holderRho1 κ₀ κ q < (1 / κ₀) ^ (1 / q) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  rw [holderRho_eq_rho4 hκ₀ hκ₀κ hq]
  exact ⟨holderRho4_pos hκ₀ hκ₀κ hq, holderRho4_lt_rho3 hκ₀ hκ₀κ hq,
    holderRho3_lt_rho2 hκ₀ hκ₀κ hq, holderRho2_lt_rho1 hκ₀ hκ₀κ hq,
    holderRho1_lt_inv_rpow hκ₀ hκ hq⟩

/-- On `[0, ρ)`, all four scalar majorants lie strictly in `[0, 1)`. -/
theorem holderMu_all_lt_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha : a < holderRho κ₀ κ q) :
    (0 ≤ holderMu1 κ₀ κ q a ∧ holderMu1 κ₀ κ q a < 1) ∧
      (0 ≤ holderMu2 κ₀ κ q a ∧ holderMu2 κ₀ κ q a < 1) ∧
      (0 ≤ holderMu3 κ₀ κ q a ∧ holderMu3 κ₀ κ q a < 1) ∧
      (0 ≤ holderMu4 κ₀ κ q a ∧ holderMu4 κ₀ κ q a < 1) := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  have hc := holderRho_chain hκ₀ hκ₀κ hq
  rw [holderRho_eq_rho4 hκ₀ hκ₀κ hq] at ha
  have ha3 : a < holderRho3 κ₀ κ q := ha.trans (holderRho4_lt_rho3 hκ₀ hκ₀κ hq)
  have ha2 : a < holderRho2 κ₀ κ q := ha3.trans hc.2.2.1
  have ha1 : a < holderRho1 κ₀ κ q := ha2.trans hc.2.2.2.1
  exact ⟨⟨holderMu1_nonneg hκ₀ hκ hq ha0 ha1.le, holderMu1_lt_one hκ₀ hκ hq ha0 ha1⟩,
    ⟨holderMu2_nonneg hκ₀ hκ hq ha0 ha1.le, holderMu2_lt_one hκ₀ hκ₀κ hq ha0 ha2⟩,
    ⟨holderMu3_nonneg hκ₀ hκ₀κ hq ha0 ha2.le, holderMu3_lt_one hκ₀ hκ₀κ hq ha0 ha3⟩,
    ⟨holderMu4_nonneg hκ₀ hκ₀κ hq ha0 ha3.le, holderMu4_lt_one hκ₀ hκ₀κ hq ha0 ha⟩⟩

/-- Convenience inequality: `holderRho < ((q + 1) / κ₀) ^ (1 / q)`. -/
theorem holderRho_lt_uniqueness_bound (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q) :
    holderRho κ₀ κ q < ((q + 1) / κ₀) ^ (1 / q) := by
  have hc := holderRho_chain hκ₀ hκ₀κ hq
  have h1 : holderRho κ₀ κ q < (1 / κ₀) ^ (1 / q) :=
    hc.2.1.trans (hc.2.2.1.trans (hc.2.2.2.1.trans hc.2.2.2.2))
  have h2 : (1 / κ₀) ^ (1 / q) < ((q + 1) / κ₀) ^ (1 / q) :=
    Real.rpow_lt_rpow (by positivity) (by gcongr; linarith) (by positivity)
  exact h1.trans h2

/-- Lower-bound bracketing for `holderRho2`: `μ₂(a) < 1` on `[0, ρ₁]` implies `a < ρ₂`. -/
theorem holderRho2_gt_of_lt_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha1 : a ≤ holderRho1 κ₀ κ q) (hlt : holderMu2 κ₀ κ q a < 1) :
    a < holderRho2 κ₀ κ q := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  by_contra hle
  rw [not_lt] at hle
  have hr2_pos : 0 ≤ holderRho2 κ₀ κ q := (holderRho2_pos hκ₀ hκ₀κ hq).le
  have hr2_le : holderRho2 κ₀ κ q ≤ holderRho1 κ₀ κ q := (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  have hmono := (holderMu2_strictMonoOn hκ₀ hκ hq).monotoneOn ⟨hr2_pos, hr2_le⟩ ⟨ha0, ha1⟩ hle
  rw [holderMu2_rho2 hκ₀ hκ₀κ hq] at hmono
  linarith

/-- Upper-bound bracketing for `holderRho2`: `1 < μ₂(b)` on `[0, ρ₁]` implies `ρ₂ < b`. -/
theorem holderRho2_lt_of_one_lt {b : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (hb0 : 0 ≤ b) (hb1 : b ≤ holderRho1 κ₀ κ q) (hgt : 1 < holderMu2 κ₀ κ q b) :
    holderRho2 κ₀ κ q < b := by
  have hκ : 0 < κ := hκ₀.trans_le hκ₀κ
  by_contra hle
  rw [not_lt] at hle
  have hr2_pos : 0 ≤ holderRho2 κ₀ κ q := (holderRho2_pos hκ₀ hκ₀κ hq).le
  have hr2_le : holderRho2 κ₀ κ q ≤ holderRho1 κ₀ κ q := (holderRho2_lt_rho1 hκ₀ hκ₀κ hq).le
  have hmono := (holderMu2_strictMonoOn hκ₀ hκ hq).monotoneOn ⟨hb0, hb1⟩ ⟨hr2_pos, hr2_le⟩ hle
  rw [holderMu2_rho2 hκ₀ hκ₀κ hq] at hmono
  linarith

/-- Lower-bound bracketing for `holderRho3`: `μ₃(a) < 1` on `[0, ρ₂]` implies `a < ρ₃`. -/
theorem holderRho3_gt_of_lt_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha2 : a ≤ holderRho2 κ₀ κ q) (hlt : holderMu3 κ₀ κ q a < 1) :
    a < holderRho3 κ₀ κ q := by
  by_contra hle
  rw [not_lt] at hle
  have hr3_pos : 0 ≤ holderRho3 κ₀ κ q := (holderRho3_pos hκ₀ hκ₀κ hq).le
  have hr3_le : holderRho3 κ₀ κ q ≤ holderRho2 κ₀ κ q := (holderRho3_lt_rho2 hκ₀ hκ₀κ hq).le
  have hmono := (holderMu3_strictMonoOn hκ₀ hκ₀κ hq).monotoneOn ⟨hr3_pos, hr3_le⟩ ⟨ha0, ha2⟩ hle
  rw [holderMu3_rho3 hκ₀ hκ₀κ hq] at hmono
  linarith

/-- Upper-bound bracketing for `holderRho3`: `1 < μ₃(b)` on `[0, ρ₂]` implies `ρ₃ < b`. -/
theorem holderRho3_lt_of_one_lt {b : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (hb0 : 0 ≤ b) (hb2 : b ≤ holderRho2 κ₀ κ q) (hgt : 1 < holderMu3 κ₀ κ q b) :
    holderRho3 κ₀ κ q < b := by
  by_contra hle
  rw [not_lt] at hle
  have hr3_pos : 0 ≤ holderRho3 κ₀ κ q := (holderRho3_pos hκ₀ hκ₀κ hq).le
  have hr3_le : holderRho3 κ₀ κ q ≤ holderRho2 κ₀ κ q := (holderRho3_lt_rho2 hκ₀ hκ₀κ hq).le
  have hmono := (holderMu3_strictMonoOn hκ₀ hκ₀κ hq).monotoneOn ⟨hb0, hb2⟩ ⟨hr3_pos, hr3_le⟩ hle
  rw [holderMu3_rho3 hκ₀ hκ₀κ hq] at hmono
  linarith

/-- Lower-bound bracketing for `holderRho4`: `μ₄(a) < 1` on `[0, ρ₃]` implies `a < ρ₄`. -/
theorem holderRho4_gt_of_lt_one {a : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (ha0 : 0 ≤ a) (ha3 : a ≤ holderRho3 κ₀ κ q) (hlt : holderMu4 κ₀ κ q a < 1) :
    a < holderRho4 κ₀ κ q := by
  by_contra hle
  rw [not_lt] at hle
  have hr4_pos : 0 ≤ holderRho4 κ₀ κ q := (holderRho4_pos hκ₀ hκ₀κ hq).le
  have hr4_le : holderRho4 κ₀ κ q ≤ holderRho3 κ₀ κ q := (holderRho4_lt_rho3 hκ₀ hκ₀κ hq).le
  have hmono := (holderMu4_strictMonoOn hκ₀ hκ₀κ hq).monotoneOn ⟨hr4_pos, hr4_le⟩ ⟨ha0, ha3⟩ hle
  rw [holderMu4_rho4 hκ₀ hκ₀κ hq] at hmono
  linarith

/-- Upper-bound bracketing for `holderRho4`: `1 < μ₄(b)` on `[0, ρ₃]` implies `ρ₄ < b`. -/
theorem holderRho4_lt_of_one_lt {b : ℝ} (hκ₀ : 0 < κ₀) (hκ₀κ : κ₀ ≤ κ) (hq : 0 < q)
    (hb0 : 0 ≤ b) (hb3 : b ≤ holderRho3 κ₀ κ q) (hgt : 1 < holderMu4 κ₀ κ q b) :
    holderRho4 κ₀ κ q < b := by
  by_contra hle
  rw [not_lt] at hle
  have hr4_pos : 0 ≤ holderRho4 κ₀ κ q := (holderRho4_pos hκ₀ hκ₀κ hq).le
  have hr4_le : holderRho4 κ₀ κ q ≤ holderRho3 κ₀ κ q := (holderRho4_lt_rho3 hκ₀ hκ₀κ hq).le
  have hmono := (holderMu4_strictMonoOn hκ₀ hκ₀κ hq).monotoneOn ⟨hb0, hb3⟩ ⟨hr4_pos, hr4_le⟩ hle
  rw [holderMu4_rho4 hκ₀ hκ₀κ hq] at hmono
  linarith

end ScalarAnalysis

end Papers.arxiv_2112_04080.SeventhOrderConvergence
