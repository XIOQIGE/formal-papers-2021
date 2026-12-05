module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.PoyntingAndCharacteristics

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Multi-Bounce Characteristic Representations and Boundary Magnetic Identities

This module formalizes the multi-bounce reflected characteristic formulas (Lemma 2.5), the
moving-radius discrepancy with an explicit smooth Maxwell counterexample, and the boundary
magnetic field identities (Remark 2.6) from Section 2.2 of Jang, Strain, and Wong
(`arXiv:2111.04583`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».reflectionCount`,
  `Papers.«arxiv-2111.04583».reflectionCount_mul_le`,
  `Papers.«arxiv-2111.04583».lt_succ_reflectionCount_mul`,
  `Papers.«arxiv-2111.04583».reflectionCount_sub_width`:
  radial crossing count $M = \lfloor t / (r_2 - r_1) \rfloor$ and its basic inequalities.
- `Papers.«arxiv-2111.04583».charPlus_r1_eq_neg_charMinus`,
  `Papers.«arxiv-2111.04583».charMinus_r2_eq_neg_charPlus`,
  `Papers.«arxiv-2111.04583».charPlus_r2_of_ge`,
  `Papers.«arxiv-2111.04583».charPlus_r2_of_lt`,
  `Papers.«arxiv-2111.04583».charMinus_r1_of_ge`,
  `Papers.«arxiv-2111.04583».charMinus_r1_of_lt`,
  `Papers.«arxiv-2111.04583».charPlus_r1_even`,
  `Papers.«arxiv-2111.04583».charPlus_r1_odd`:
  single-crossing and $M$-bounce characteristic representations of $P_\pm$ on $\{r_1, r_2\}$.
- `Papers.«arxiv-2111.04583».charPlus_r2_sub_fixed_radius_formula`,
  `Papers.«arxiv-2111.04583».exists_counterexample_lemma2_5_fixed_radius`:
  exact moving-radius discrepancy and explicit smooth Maxwell counterexample on $[0, 1/2] \times
  [1, 2]$.
- `Papers.«arxiv-2111.04583».boundaryMagField_r1_eq`,
  `Papers.«arxiv-2111.04583».boundaryMagField_r2_eq`:
  boundary magnetic field formulas $B(t, r_i) = P_+(t, r_i) / r_i - E_\theta^b(t, r_i)$.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- `\label{Pplus lemma}`: `charPlus_r1_even`, `charPlus_r1_odd`, `charPlus_r2_of_ge`,
  `charPlus_r2_of_lt`.
- `\label{missingboundary remark}`: `boundaryMagField_r1_eq`, `boundaryMagField_r2_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff

/-! ### 1. Reflection count and multi-bounce characteristic formulas -/

/-- Number of radial crossings $M = \lfloor t / (r_2 - r_1) \rfloor$ completed by time $t$. -/
def reflectionCount (r₁ r₂ t : ℝ) : ℕ := ⌊t / (r₂ - r₁)⌋₊

theorem reflectionCount_def (r₁ r₂ t : ℝ) : reflectionCount r₁ r₂ t = ⌊t / (r₂ - r₁)⌋₊ := rfl

@[simp, grind =]
theorem reflectionCount_apply (r₁ r₂ t : ℝ) : reflectionCount r₁ r₂ t = ⌊t / (r₂ - r₁)⌋₊ := rfl

theorem reflectionCount_mul_le {r₁ r₂ t : ℝ} (hr : r₁ < r₂) (ht : 0 ≤ t) :
    (reflectionCount r₁ r₂ t : ℝ) * (r₂ - r₁) ≤ t := by
  have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
  rw [reflectionCount_apply, ← le_div_iff₀ hL]
  exact Nat.floor_le (div_nonneg ht hL.le)

theorem lt_succ_reflectionCount_mul {r₁ r₂ t : ℝ} (hr : r₁ < r₂) (_ht : 0 ≤ t) :
    t < ((reflectionCount r₁ r₂ t + 1 : ℕ) : ℝ) * (r₂ - r₁) := by
  have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
  rw [reflectionCount_apply, ← div_lt_iff₀ hL]
  push_cast
  exact Nat.lt_floor_add_one (t / (r₂ - r₁))

theorem reflectionCount_sub_width {r₁ r₂ t : ℝ} (hr : r₁ < r₂) (ht : r₂ - r₁ ≤ t) :
    reflectionCount r₁ r₂ (t - (r₂ - r₁)) + 1 = reflectionCount r₁ r₂ t := by
  have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hdiv : (t - (r₂ - r₁)) / (r₂ - r₁) + 1 = t / (r₂ - r₁) := by
    field_simp [hL.ne']; ring
  have hnn : 0 ≤ (t - (r₂ - r₁)) / (r₂ - r₁) := div_nonneg (sub_nonneg.mpr ht) hL.le
  rw [reflectionCount_apply, reflectionCount_apply, ← hdiv, Nat.floor_add_one hnn]

/-- Boundary reflection $P_+(t, r_1) = -P_-(t, r_1) + 2 r_1 E_\theta^b(t, r_1)$. -/
theorem charPlus_r1_eq_neg_charMinus {Eb Eθ B : ℝ → ℝ → ℝ} {t r₁ : ℝ}
    (hbdry : Eθ t r₁ = Eb t r₁) :
    charPlus Eθ B t r₁ = -charMinus Eθ B t r₁ + 2 * r₁ * Eb t r₁ := by
  rw [charPlus_apply, charMinus_apply, hbdry]; ring

/-- Boundary reflection $P_-(s, r_2) = -P_+(s, r_2) + 2 r_2 E_\theta^b(s, r_2)$. -/
theorem charMinus_r2_eq_neg_charPlus {Eb Eθ B : ℝ → ℝ → ℝ} {s r₂ : ℝ}
    (hbdry : Eθ s r₂ = Eb s r₂) :
    charMinus Eθ B s r₂ = -charPlus Eθ B s r₂ + 2 * r₂ * Eb s r₂ := by
  rw [charPlus_apply, charMinus_apply, hbdry]; ring

/-- Single-crossing representation of $P_+(t, r_2)$ when $t \ge r_2 - r_1$. -/
theorem charPlus_r2_of_ge {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hge : r₂ - r₁ ≤ t) :
    charPlus Eθ B t r₂ = charPlus Eθ B (t - (r₂ - r₁)) r₁ +
      ∫ τ in (t - (r₂ - r₁))..t,
        (B τ (r₂ - t + τ) - (r₂ - t + τ) * angularCurrent f τ (r₂ - t + τ)) := by
  have h := charPlus_eq_charFormula hr₁ hr hT hmaxwell t ht r₂ ⟨hr.le, le_rfl⟩
  have ht₁ : charHitTimeLeft r₁ t r₂ = t - (r₂ - r₁) := by
    rw [charHitTimeLeft_apply, max_eq_right (by linarith)]; ring
  have hr_eq : r₂ - t + (t - (r₂ - r₁)) = r₁ := by ring
  rw [ht₁, hr_eq] at h; exact h

/-- Initial-line representation of $P_+(t, r_2)$ when $0 \le t < r_2 - r_1$. -/
theorem charPlus_r2_of_lt {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hlt : t < r₂ - r₁) :
    charPlus Eθ B t r₂ = charPlus Eθ B 0 (r₂ - t) +
      ∫ τ in (0 : ℝ)..t,
        (B τ (r₂ - t + τ) - (r₂ - t + τ) * angularCurrent f τ (r₂ - t + τ)) := by
  have h := charPlus_eq_charFormula hr₁ hr hT hmaxwell t ht r₂ ⟨hr.le, le_rfl⟩
  have ht₁ : charHitTimeLeft r₁ t r₂ = 0 := by
    rw [charHitTimeLeft_apply, max_eq_left (by linarith)]
  have hr_eq : r₂ - t + 0 = r₂ - t := by ring
  rw [ht₁, hr_eq] at h; exact h

/-- Single-crossing representation of $P_-(t, r_1)$ when $t \ge r_2 - r_1$. -/
theorem charMinus_r1_of_ge {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hge : r₂ - r₁ ≤ t) :
    charMinus Eθ B t r₁ = charMinus Eθ B (t - (r₂ - r₁)) r₂ +
      ∫ τ in (t - (r₂ - r₁))..t,
        (B τ (r₁ + t - τ) - (r₁ + t - τ) * angularCurrent f τ (r₁ + t - τ)) := by
  have h := charMinus_eq_charFormula hr₁ hr hT hmaxwell t ht r₁ ⟨le_rfl, hr.le⟩
  have ht₂ : charHitTimeRight r₂ t r₁ = t - (r₂ - r₁) := by
    rw [charHitTimeRight_apply, max_eq_right (by linarith)]; ring
  have hr_eq : r₁ + t - (t - (r₂ - r₁)) = r₂ := by ring
  rw [ht₂, hr_eq] at h; exact h

/-- Initial-line representation of $P_-(t, r_1)$ when $0 \le t < r_2 - r_1$. -/
theorem charMinus_r1_of_lt {r₁ r₂ T : ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hlt : t < r₂ - r₁) :
    charMinus Eθ B t r₁ = charMinus Eθ B 0 (r₁ + t) +
      ∫ τ in (0 : ℝ)..t,
        (B τ (r₁ + t - τ) - (r₁ + t - τ) * angularCurrent f τ (r₁ + t - τ)) := by
  have h := charMinus_eq_charFormula hr₁ hr hT hmaxwell t ht r₁ ⟨le_rfl, hr.le⟩
  have ht₂ : charHitTimeRight r₂ t r₁ = 0 := by
    rw [charHitTimeRight_apply, max_eq_left (by linarith)]
  have hr_eq : r₁ + t - 0 = r₁ + t := by ring
  rw [ht₂, hr_eq] at h; exact h

private theorem charPlus_r1_double_bounce {r₁ r₂ T : ℝ} {Eb : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) (h2L : 2 * (r₂ - r₁) ≤ t) :
    charPlus Eθ B t r₁ =
      charPlus Eθ B (t - 2 * (r₂ - r₁)) r₁ +
        2 * r₁ * Eb t r₁ - 2 * r₂ * Eb (t - (r₂ - r₁)) r₂ +
        (∫ τ in (t - 2 * (r₂ - r₁))..(t - (r₂ - r₁)),
          (B τ (r₂ - t + (r₂ - r₁) + τ) -
            (r₂ - t + (r₂ - r₁) + τ) * angularCurrent f τ (r₂ - t + (r₂ - r₁) + τ))) -
        ∫ τ in (t - (r₂ - r₁))..t,
          (B τ (r₁ + t - τ) - (r₁ + t - τ) * angularCurrent f τ (r₁ + t - τ)) := by
  have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hs1 : t - (r₂ - r₁) ∈ Icc 0 T := ⟨by linarith, by linarith [ht.2]⟩
  rw [charPlus_r1_eq_neg_charMinus (hbdry_Eθ t ht).1,
    charMinus_r1_of_ge hr₁ hr hT hmaxwell ht (by linarith),
    charMinus_r2_eq_neg_charPlus (hbdry_Eθ _ hs1).2,
    charPlus_r2_of_ge hr₁ hr hT hmaxwell hs1 (by linarith)]
  have ht2 : t - (r₂ - r₁) - (r₂ - r₁) = t - 2 * (r₂ - r₁) := by ring
  have hr_eq : ∀ τ : ℝ, r₂ - (t - (r₂ - r₁)) + τ = r₂ - t + (r₂ - r₁) + τ := fun _ ↦ by ring
  rw [ht2]; simp_rw [hr_eq]; ring

/-- Multi-bounce characteristic representation of $P_+(t, r_1)$ when $M = \lfloor t / (r_2 - r_1)
\rfloor$ is even, with moving characteristic radii in every source integral. -/
theorem charPlus_r1_even {r₁ r₂ T : ℝ} {Eb : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) (heven : Even (reflectionCount r₁ r₂ t)) :
    let L : ℝ := r₂ - r₁
    let M : ℕ := reflectionCount r₁ r₂ t
    charPlus Eθ B t r₁ =
      -charMinus Eθ B 0 (t - (M : ℝ) * L + r₁) -
        (∫ τ in (0 : ℝ)..(t - (M : ℝ) * L),
          (B τ (r₁ + t - (M : ℝ) * L - τ) -
            (r₁ + t - (M : ℝ) * L - τ) * angularCurrent f τ (r₁ + t - (M : ℝ) * L - τ))) +
        2 * r₁ * ∑ k ∈ Finset.range (M / 2 + 1), Eb (t - (2 * k : ℕ) * L) r₁ -
        2 * r₂ * ∑ k ∈ Finset.range (M / 2), Eb (t - (2 * k + 1 : ℕ) * L) r₂ +
        (∑ k ∈ Finset.range (M / 2),
          ∫ τ in (t - (2 * (k + 1) : ℕ) * L)..(t - (2 * k + 1 : ℕ) * L),
            (B τ (r₂ - t + (2 * k + 1 : ℕ) * L + τ) -
              (r₂ - t + (2 * k + 1 : ℕ) * L + τ) *
                angularCurrent f τ (r₂ - t + (2 * k + 1 : ℕ) * L + τ))) -
        ∑ k ∈ Finset.range (M / 2),
          ∫ τ in (t - (2 * k + 1 : ℕ) * L)..(t - (2 * k : ℕ) * L),
            (B τ (r₁ + t - (2 * k : ℕ) * L - τ) -
              (r₁ + t - (2 * k : ℕ) * L - τ) *
                angularCurrent f τ (r₁ + t - (2 * k : ℕ) * L - τ)) := by
  dsimp only
  obtain ⟨m, hm⟩ := heven
  have hM : reflectionCount r₁ r₂ t = 2 * m := by omega
  clear hm
  induction m generalizing t with
  | zero =>
    have hM0 : reflectionCount r₁ r₂ t = 0 := by simpa using hM
    have hlt : t < r₂ - r₁ := by
      have h1 := lt_succ_reflectionCount_mul hr ht.1
      rw [hM0] at h1; simpa using h1
    rw [hM0, charPlus_r1_eq_neg_charMinus (hbdry_Eθ t ht).1,
      charMinus_r1_of_lt hr₁ hr hT hmaxwell ht hlt,
      Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.zero_div, mul_zero,
      Finset.range_zero, Finset.sum_empty]
    have hr0 : t + r₁ = r₁ + t := by ring
    rw [hr0]; ring
  | succ m ih =>
    have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
    have h2L : 2 * (r₂ - r₁) ≤ t := by
      have h1 := reflectionCount_mul_le hr ht.1
      rw [hM] at h1
      have hge2 : (2 : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ 2 * (m + 1) by omega)
      nlinarith
    set t' : ℝ := t - 2 * (r₂ - r₁)
    have ht' : t' ∈ Icc 0 T := ⟨by linarith, by linarith [ht.2]⟩
    have hM' : reflectionCount r₁ r₂ t' = 2 * m := by
      have hs1 := reflectionCount_sub_width hr (by linarith : r₂ - r₁ ≤ t)
      have hs2 := reflectionCount_sub_width hr (by linarith : r₂ - r₁ ≤ t - (r₂ - r₁))
      have hsub : t - (r₂ - r₁) - (r₂ - r₁) = t' := by dsimp only [t']; ring
      rw [hsub] at hs2; omega
    have h_ih := ih ht' hM'
    rw [hM'] at h_ih; rw [hM]
    rw [charPlus_r1_double_bounce hr₁ hr hT hmaxwell hbdry_Eθ ht h2L, h_ih]
    have hdiv1 : 2 * m / 2 + 1 = m + 1 := by omega
    have hdiv2 : 2 * m / 2 = m := by omega
    have hdiv3 : 2 * (m + 1) / 2 + 1 = (m + 1) + 1 := by omega
    have hdiv4 : 2 * (m + 1) / 2 = m + 1 := by omega
    rw [hdiv1, hdiv2, hdiv3, hdiv4,
      Finset.sum_range_succ' (fun k ↦ Eb (t - (2 * k : ℕ) * (r₂ - r₁)) r₁),
      Finset.sum_range_succ' (fun k ↦ Eb (t - (2 * k + 1 : ℕ) * (r₂ - r₁)) r₂),
      Finset.sum_range_succ' (fun k ↦
        ∫ τ in (t - (2 * (k + 1) : ℕ) * (r₂ - r₁))..(t - (2 * k + 1 : ℕ) * (r₂ - r₁)),
          (B τ (r₂ - t + (2 * k + 1 : ℕ) * (r₂ - r₁) + τ) -
            (r₂ - t + (2 * k + 1 : ℕ) * (r₂ - r₁) + τ) *
              angularCurrent f τ (r₂ - t + (2 * k + 1 : ℕ) * (r₂ - r₁) + τ))),
      Finset.sum_range_succ' (fun k ↦
        ∫ τ in (t - (2 * k + 1 : ℕ) * (r₂ - r₁))..(t - (2 * k : ℕ) * (r₂ - r₁)),
          (B τ (r₁ + t - (2 * k : ℕ) * (r₂ - r₁) - τ) -
            (r₁ + t - (2 * k : ℕ) * (r₂ - r₁) - τ) *
              angularCurrent f τ (r₁ + t - (2 * k : ℕ) * (r₂ - r₁) - τ)))]
    have hshift : ∀ k : ℕ, t' - (k : ℝ) * (r₂ - r₁) = t - ((k + 2 : ℕ) : ℝ) * (r₂ - r₁) :=
      fun k ↦ by dsimp only [t']; push_cast; ring
    have harg : ∀ (n : ℕ) (τ : ℝ),
        r₂ - t' + (n : ℝ) * (r₂ - r₁) + τ =
          r₂ - t + ((n + 2 : ℕ) : ℝ) * (r₂ - r₁) + τ := fun n τ ↦ by
      dsimp only [t']; push_cast; ring
    have harg2 : ∀ (n : ℕ) (τ : ℝ),
        r₁ + t' - (n : ℝ) * (r₂ - r₁) - τ =
          r₁ + t - ((n + 2 : ℕ) : ℝ) * (r₂ - r₁) - τ := fun n τ ↦ by
      dsimp only [t']; push_cast; ring
    simp_rw [hshift, harg, harg2]
    simp only [mul_zero, Nat.cast_zero, zero_mul, sub_zero]
    have hidx1 : ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 := fun k ↦ by omega
    have hidx2 : ∀ k : ℕ, 2 * k + 2 + 1 = 2 * k + 1 + 2 := fun k ↦ by omega
    simp_rw [hidx1, hidx2]
    have ht2 : t - ((0 + 1 : ℕ) : ℝ) * (r₂ - r₁) = t - (r₂ - r₁) := by push_cast; ring
    have ht3 : t - ((2 * 0 + 2 : ℕ) : ℝ) * (r₂ - r₁) = t - 2 * (r₂ - r₁) := by push_cast; ring
    have ha0 : ∀ τ : ℝ, r₂ - t + ((0 + 1 : ℕ) : ℝ) * (r₂ - r₁) + τ = r₂ - t + (r₂ - r₁) + τ :=
      fun _ ↦ by push_cast; ring
    simp_rw [ht2, ht3, ha0]
    ring

/-- Multi-bounce characteristic representation of $P_+(t, r_1)$ when $M = \lfloor t / (r_2 - r_1)
\rfloor$ is odd, with moving characteristic radii in every source integral. -/
theorem charPlus_r1_odd {r₁ r₂ T : ℝ} {Eb : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hodd : Odd (reflectionCount r₁ r₂ t)) :
    let L : ℝ := r₂ - r₁
    let M : ℕ := reflectionCount r₁ r₂ t
    charPlus Eθ B t r₁ =
      charPlus Eθ B 0 (r₂ - t + (M : ℝ) * L) +
        (∫ τ in (0 : ℝ)..(t - (M : ℝ) * L),
          (B τ (r₂ - t + (M : ℝ) * L + τ) -
            (r₂ - t + (M : ℝ) * L + τ) * angularCurrent f τ (r₂ - t + (M : ℝ) * L + τ))) +
        2 * r₁ * ∑ k ∈ Finset.range ((M - 1) / 2 + 1), Eb (t - (2 * k : ℕ) * L) r₁ -
        2 * r₂ * ∑ k ∈ Finset.range ((M - 1) / 2 + 1), Eb (t - (2 * k + 1 : ℕ) * L) r₂ +
        (∑ k ∈ Finset.range ((M - 1) / 2),
          ∫ τ in (t - (2 * (k + 1) : ℕ) * L)..(t - (2 * k + 1 : ℕ) * L),
            (B τ (r₂ - t + (2 * k + 1 : ℕ) * L + τ) -
              (r₂ - t + (2 * k + 1 : ℕ) * L + τ) *
                angularCurrent f τ (r₂ - t + (2 * k + 1 : ℕ) * L + τ))) -
        ∑ k ∈ Finset.range ((M - 1) / 2 + 1),
          ∫ τ in (t - (2 * k + 1 : ℕ) * L)..(t - (2 * k : ℕ) * L),
            (B τ (r₁ + t - (2 * k : ℕ) * L - τ) -
              (r₁ + t - (2 * k : ℕ) * L - τ) *
                angularCurrent f τ (r₁ + t - (2 * k : ℕ) * L - τ)) := by
  dsimp only
  obtain ⟨m, hm⟩ := hodd
  have hM : reflectionCount r₁ r₂ t = 2 * m + 1 := by omega
  clear hm
  induction m generalizing t with
  | zero =>
    have hM1 : reflectionCount r₁ r₂ t = 1 := by simpa using hM
    have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
    have hge : r₂ - r₁ ≤ t := by
      have h1 := reflectionCount_mul_le hr ht.1
      rw [hM1] at h1; simpa using h1
    have hlt : t - (r₂ - r₁) < r₂ - r₁ := by
      have h1 := lt_succ_reflectionCount_mul hr ht.1
      rw [hM1] at h1; push_cast at h1; linarith
    have hs1 : t - (r₂ - r₁) ∈ Icc 0 T := ⟨by linarith, by linarith [ht.2]⟩
    rw [hM1, charPlus_r1_eq_neg_charMinus (hbdry_Eθ t ht).1,
      charMinus_r1_of_ge hr₁ hr hT hmaxwell ht hge,
      charMinus_r2_eq_neg_charPlus (hbdry_Eθ _ hs1).2,
      charPlus_r2_of_lt hr₁ hr hT hmaxwell hs1 hlt]
    have hdiv0 : (1 - 1) / 2 = 0 := rfl
    rw [hdiv0, Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_one,
      Finset.sum_range_zero]
    simp only [zero_add, Nat.cast_one, one_mul, mul_zero, Nat.cast_zero, zero_mul, sub_zero]
    have hr0 : r₂ - (t - (r₂ - r₁)) = r₂ - t + (r₂ - r₁) := by ring
    rw [hr0]; ring
  | succ m ih =>
    have hM3 : reflectionCount r₁ r₂ t = 2 * m + 3 := by omega
    have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
    have h2L : 2 * (r₂ - r₁) ≤ t := by
      have h1 := reflectionCount_mul_le hr ht.1
      rw [hM3] at h1
      have hge2 : (2 : ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ 2 * m + 3 by omega)
      nlinarith
    set t' : ℝ := t - 2 * (r₂ - r₁)
    have ht' : t' ∈ Icc 0 T := ⟨by linarith, by linarith [ht.2]⟩
    have hM' : reflectionCount r₁ r₂ t' = 2 * m + 1 := by
      have hs1 := reflectionCount_sub_width hr (by linarith : r₂ - r₁ ≤ t)
      have hs2 := reflectionCount_sub_width hr (by linarith : r₂ - r₁ ≤ t - (r₂ - r₁))
      have hsub : t - (r₂ - r₁) - (r₂ - r₁) = t' := by dsimp only [t']; ring
      rw [hsub] at hs2; omega
    have h_ih := ih ht' hM'
    rw [hM'] at h_ih; rw [hM3]
    rw [charPlus_r1_double_bounce hr₁ hr hT hmaxwell hbdry_Eθ ht h2L, h_ih]
    have hdiv1 : (2 * m + 1 - 1) / 2 + 1 = m + 1 := by omega
    have hdiv2 : (2 * m + 1 - 1) / 2 = m := by omega
    have hdiv3 : (2 * m + 3 - 1) / 2 + 1 = (m + 1) + 1 := by omega
    have hdiv4 : (2 * m + 3 - 1) / 2 = m + 1 := by omega
    rw [hdiv1, hdiv2, hdiv3, hdiv4,
      Finset.sum_range_succ' (fun k ↦ Eb (t - (2 * k : ℕ) * (r₂ - r₁)) r₁),
      Finset.sum_range_succ' (fun k ↦ Eb (t - (2 * k + 1 : ℕ) * (r₂ - r₁)) r₂),
      Finset.sum_range_succ' (fun k ↦
        ∫ τ in (t - (2 * (k + 1) : ℕ) * (r₂ - r₁))..(t - (2 * k + 1 : ℕ) * (r₂ - r₁)),
          (B τ (r₂ - t + (2 * k + 1 : ℕ) * (r₂ - r₁) + τ) -
            (r₂ - t + (2 * k + 1 : ℕ) * (r₂ - r₁) + τ) *
              angularCurrent f τ (r₂ - t + (2 * k + 1 : ℕ) * (r₂ - r₁) + τ))),
      Finset.sum_range_succ' (fun k ↦
        ∫ τ in (t - (2 * k + 1 : ℕ) * (r₂ - r₁))..(t - (2 * k : ℕ) * (r₂ - r₁)),
          (B τ (r₁ + t - (2 * k : ℕ) * (r₂ - r₁) - τ) -
            (r₁ + t - (2 * k : ℕ) * (r₂ - r₁) - τ) *
              angularCurrent f τ (r₁ + t - (2 * k : ℕ) * (r₂ - r₁) - τ)))]
    have hshift : ∀ k : ℕ, t' - (k : ℝ) * (r₂ - r₁) = t - ((k + 2 : ℕ) : ℝ) * (r₂ - r₁) :=
      fun k ↦ by dsimp only [t']; push_cast; ring
    have harg0 : ∀ n : ℕ,
        r₂ - t' + (n : ℝ) * (r₂ - r₁) = r₂ - t + ((n + 2 : ℕ) : ℝ) * (r₂ - r₁) :=
      fun n ↦ by dsimp only [t']; push_cast; ring
    have harg : ∀ (n : ℕ) (τ : ℝ),
        r₂ - t' + (n : ℝ) * (r₂ - r₁) + τ =
          r₂ - t + ((n + 2 : ℕ) : ℝ) * (r₂ - r₁) + τ := fun n τ ↦ by
      dsimp only [t']; push_cast; ring
    have harg2 : ∀ (n : ℕ) (τ : ℝ),
        r₁ + t' - (n : ℝ) * (r₂ - r₁) - τ =
          r₁ + t - ((n + 2 : ℕ) : ℝ) * (r₂ - r₁) - τ := fun n τ ↦ by
      dsimp only [t']; push_cast; ring
    simp_rw [hshift, harg, harg0, harg2]
    simp only [mul_zero, Nat.cast_zero, zero_mul, sub_zero]
    have hidx1 : ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 := fun k ↦ by omega
    have hidx2 : ∀ k : ℕ, 2 * k + 2 + 1 = 2 * k + 1 + 2 := fun k ↦ by omega
    simp_rw [hidx1, hidx2]
    have ht2 : t - ((0 + 1 : ℕ) : ℝ) * (r₂ - r₁) = t - (r₂ - r₁) := by push_cast; ring
    have ht3 : t - ((2 * 0 + 2 : ℕ) : ℝ) * (r₂ - r₁) = t - 2 * (r₂ - r₁) := by push_cast; ring
    have ha0 : ∀ τ : ℝ, r₂ - t + ((0 + 1 : ℕ) : ℝ) * (r₂ - r₁) + τ = r₂ - t + (r₂ - r₁) + τ :=
      fun _ ↦ by push_cast; ring
    simp_rw [ht2, ht3, ha0]
    ring

/-! ### 2. Moving-radius discrepancy and explicit Maxwell counterexample -/

/-- Exact difference between $P_+(t, r_2)$ ($0 \le t < r_2 - r_1$) and the fixed-radius source
formula using $r_2 j_\theta$ in place of $(r_2 - t + \tau) j_\theta$. -/
theorem charPlus_r2_sub_fixed_radius_formula {r₁ r₂ T : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hlt : t < r₂ - r₁) :
    charPlus Eθ B t r₂ -
      (charPlus Eθ B 0 (r₂ - t) +
        ∫ τ in (0 : ℝ)..t, (B τ (r₂ - t + τ) - r₂ * angularCurrent f τ (r₂ - t + τ))) =
    ∫ τ in (0 : ℝ)..t, (t - τ) * angularCurrent f τ (r₂ - t + τ) := by
  rw [charPlus_r2_of_lt hr₁ hr hT hmaxwell ht hlt]
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, hEθ_c1, hB_c1, _, _, hamp_θ, _⟩ := hmw
  have hjθ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ angularCurrent f q.1 q.2)
      (Icc 0 T ×ˢ Icc r₁ r₂) :=
    ((continuousOn_derivWithin_fst_of_contDiffOn_prod hT hr hEθ_c1).neg.sub
      (continuousOn_derivWithin_snd_of_contDiffOn_prod hT hr hB_c1)).congr fun ⟨τ, r⟩ hq ↦ by
        simp only [Pi.sub_apply, Pi.neg_apply]; linarith [hamp_θ τ hq.1 r hq.2]
  have hcurve : MapsTo (fun τ : ℝ ↦ (τ, r₂ - t + τ)) (Icc 0 t) (Icc 0 T ×ˢ Icc r₁ r₂) :=
    fun τ hτ ↦ ⟨⟨hτ.1, hτ.2.trans ht.2⟩, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
  have hrad : ContinuousOn (fun τ : ℝ ↦ r₂ - t + τ) (Icc 0 t) :=
    (continuousOn_const (c := r₂ - t)).add continuousOn_id
  have hj_line : ContinuousOn (fun τ ↦ angularCurrent f τ (r₂ - t + τ)) (Icc 0 t) :=
    hjθ_cont.comp (continuousOn_id.prodMk hrad) hcurve
  have hB_line : ContinuousOn (fun τ ↦ B τ (r₂ - t + τ)) (Icc 0 t) :=
    hB_c1.continuousOn.comp (continuousOn_id.prodMk hrad) hcurve
  have hc1 : ContinuousOn
      (fun τ ↦ B τ (r₂ - t + τ) - (r₂ - t + τ) * angularCurrent f τ (r₂ - t + τ)) (Icc 0 t) :=
    hB_line.sub (hrad.fun_mul hj_line)
  have hc2 : ContinuousOn
      (fun τ ↦ B τ (r₂ - t + τ) - r₂ * angularCurrent f τ (r₂ - t + τ)) (Icc 0 t) :=
    hB_line.sub ((continuousOn_const (c := r₂)).fun_mul hj_line)
  have hsub := intervalIntegral.integral_sub
    (hc1.intervalIntegrable_of_Icc (μ := volume) ht.1)
    (hc2.intervalIntegrable_of_Icc (μ := volume) ht.1)
  have hlin : (∫ τ in (0 : ℝ)..t,
      ((B τ (r₂ - t + τ) - (r₂ - t + τ) * angularCurrent f τ (r₂ - t + τ)) -
        (B τ (r₂ - t + τ) - r₂ * angularCurrent f τ (r₂ - t + τ)))) =
      ∫ τ in (0 : ℝ)..t, (t - τ) * angularCurrent f τ (r₂ - t + τ) :=
    intervalIntegral.integral_congr fun τ _ ↦ by ring
  linarith only [hsub, hlin]

/-- Explicit smooth Maxwell solution on $[0, 1/2] \times [1, 2]$ with compactly supported
nonnegative $f$ vanishing on $\{r = 1, 2\}$ for which the fixed-radius formula for $P_+(1/2, 2)$
is strictly smaller than the true value. -/
theorem exists_counterexample_lemma2_5_fixed_radius :
    ∃ (f : ℝ → ℝ → Vec2 → ℝ) (Er Eθ B : ℝ → ℝ → ℝ),
      IsMaxwellSolutionOn 1 2 (1 / 2) f Er Eθ B ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ r ∈ Icc (1 : ℝ) 2, ∀ p : Vec2, 0 ≤ f t r p) ∧
      (∃ Rp ≥ 0, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ r ∈ Icc (1 : ℝ) 2, ∀ p : Vec2,
        Rp < ‖p‖ → f t r p = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ p : Vec2, f t 1 p = 0 ∧ f t 2 p = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), Eθ t 1 = 0 ∧ Eθ t 2 = 0) ∧
      charPlus Eθ B 0 (2 - 1 / 2) +
        (∫ τ in (0 : ℝ)..(1 / 2),
          (B τ (2 - 1 / 2 + τ) - 2 * angularCurrent f τ (2 - 1 / 2 + τ))) <
      charPlus Eθ B (1 / 2) 2 := by
  let η : ℝ → ℝ := fun r ↦ (r - 1) ^ 2 * (2 - r) ^ 2
  let ψ₀ : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let ψ₁ : ContDiffBump (1 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let ψ : Vec2 → ℝ := fun p ↦ ψ₀ (p 0) * ψ₁ (p 1)
  let Cρ : ℝ := ∫ p : Vec2, ψ p
  let Cj : ℝ := ∫ p : Vec2, relVelTheta p * ψ p
  let Pρ : ℝ → ℝ := fun r ↦
    (1 / 6) * r ^ 6 - (6 / 5) * r ^ 5 + (13 / 4) * r ^ 4 - 4 * r ^ 3 + 2 * r ^ 2 - 47 / 60
  let Pj : ℝ → ℝ := fun r ↦
    (1 / 5) * r ^ 5 - (3 / 2) * r ^ 4 + (13 / 3) * r ^ 3 - 6 * r ^ 2 + 4 * r - 16 / 15
  let f : ℝ → ℝ → Vec2 → ℝ := fun _ r p ↦ η r * ψ p
  let Er : ℝ → ℝ → ℝ := fun _ r ↦ (Cρ / r) * Pρ r
  let Eθ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let B : ℝ → ℝ → ℝ := fun _ r ↦ -Cj * Pj r
  have hψ_cont : Continuous ψ :=
    (ψ₀.continuous.comp contDiff_coord_zero.continuous).mul
      (ψ₁.continuous.comp contDiff_coord_one.continuous)
  have hψ_nonneg : ∀ p : Vec2, 0 ≤ ψ p := fun _ ↦ mul_nonneg ψ₀.nonneg ψ₁.nonneg
  have hψ_supp : ∀ p : Vec2, (2 : ℝ) < ‖p‖ → ψ p = 0 := fun p hp ↦ by
    have hsq : 4 < (p 0) ^ 2 + (p 1) ^ 2 := by
      have : (2 : ℝ) ^ 2 < ‖p‖ ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos (by norm_num), abs_of_nonneg (norm_nonneg _)]; exact hp)
      linarith [norm_sq_eq_coords p]
    by_cases h0 : 1 < |p 0|
    · have hz : ψ₀ (p 0) = 0 := ψ₀.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]; dsimp only [ψ₀]; linarith)
      dsimp only [ψ]; rw [hz, zero_mul]
    · push Not at h0
      have h0sq : (p 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h0]
      have h1dist : 1 / 2 ≤ dist (p 1) 1 := by
        rw [Real.dist_eq, le_abs]
        by_contra hlt; push Not at hlt
        nlinarith [hlt.1, hlt.2]
      have hz : ψ₁ (p 1) = 0 := ψ₁.zero_of_le_dist (by dsimp only [ψ₁]; exact h1dist)
      dsimp only [ψ]; rw [hz, mul_zero]
  have hψ_even : ∀ x y : ℝ, ψ (vec2 (-x) y) = ψ (vec2 x y) := fun x y ↦ by
    dsimp only [ψ]; rw [vec2_zero_apply, vec2_zero_apply, vec2_one_apply, vec2_one_apply, ψ₀.neg]
  have hρ_eq : ∀ t r, chargeDensity f t r = η r * Cρ := fun _ r ↦ by
    rw [chargeDensity_apply]; exact MeasureTheory.integral_const_mul (η r) _
  have hjr_eq : ∀ t r, radialCurrent f t r = 0 := fun _ r ↦ by
    rw [radialCurrent_apply]
    have hmul : (∫ p : Vec2, relVelR p * (η r * ψ p)) = η r * ∫ p : Vec2, relVelR p * ψ p := by
      have : (fun p : Vec2 ↦ relVelR p * (η r * ψ p)) = fun p ↦ η r * (relVelR p * ψ p) := by
        ext p; ring
      rw [this, MeasureTheory.integral_const_mul]
    rw [hmul, integral_vec2_eq_iterated_intervalIntegral_of_norm_gt (Rp := 2)
      (contDiff_relVelR.continuous.fun_mul hψ_cont) (by norm_num)
      fun p hp ↦ by rw [hψ_supp p hp, mul_zero]]
    have hswap := intervalIntegral.integral_symm (-((2 : ℝ) + 1)) ((2 : ℝ) + 1) (μ := volume)
      (f := fun x ↦ ∫ y in (-((2 : ℝ) + 1))..((2 : ℝ) + 1), relVelR (vec2 x y) * ψ (vec2 x y))
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x ↦ ∫ y in (-((2 : ℝ) + 1))..((2 : ℝ) + 1), relVelR (vec2 x y) * ψ (vec2 x y))
      (a := -((2 : ℝ) + 1)) (b := (2 : ℝ) + 1)
    have hneg_a : -(-((2 : ℝ) + 1)) = (2 : ℝ) + 1 := by ring
    rw [hneg_a] at hcomp
    have hodd_int : (∫ x in (-((2 : ℝ) + 1))..((2 : ℝ) + 1),
        ∫ y in (-((2 : ℝ) + 1))..((2 : ℝ) + 1), relVelR (vec2 (-x) y) * ψ (vec2 (-x) y)) =
        -(∫ x in (-((2 : ℝ) + 1))..((2 : ℝ) + 1),
          ∫ y in (-((2 : ℝ) + 1))..((2 : ℝ) + 1), relVelR (vec2 x y) * ψ (vec2 x y)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [hψ_even, relVelR_apply, relVelR_apply, vec2_zero_apply, vec2_zero_apply]
      have hγ : MeasureTheory.lorentzFactor (vec2 (-x) y) =
          MeasureTheory.lorentzFactor (vec2 x y) := by
        rw [MeasureTheory.lorentzFactor_def, MeasureTheory.lorentzFactor_def,
          norm_vec2_sq, norm_vec2_sq]; ring_nf
      rw [hγ]; ring
    have hint_z : (∫ x in (-((2 : ℝ) + 1))..((2 : ℝ) + 1),
        ∫ y in (-((2 : ℝ) + 1))..((2 : ℝ) + 1), relVelR (vec2 x y) * ψ (vec2 x y)) = 0 := by
      linarith only [hswap, hcomp, hodd_int]
    rw [hint_z, mul_zero]
  have hjθ_eq : ∀ t r, angularCurrent f t r = η r * Cj := fun _ r ↦ by
    rw [angularCurrent_apply]
    have : (fun p : Vec2 ↦ relVelTheta p * (η r * ψ p)) =
        fun p ↦ η r * (relVelTheta p * ψ p) := by ext p; ring
    rw [this, MeasureTheory.integral_const_mul]
  have hCj_pos : 0 < Cj := by
    dsimp only [Cj]
    rw [integral_vec2_eq_iterated_intervalIntegral_of_norm_gt (Rp := 2)
      (contDiff_relVelTheta.continuous.fun_mul hψ_cont) (by norm_num)
      fun p hp ↦ by rw [hψ_supp p hp, mul_zero]]
    have hpt_nn : ∀ x y : ℝ, 0 ≤ relVelTheta (vec2 x y) * ψ (vec2 x y) := fun x y ↦ by
      by_cases hy : 0 ≤ y
      · refine mul_nonneg ?_ (hψ_nonneg _)
        rw [relVelTheta_apply, vec2_one_apply]
        exact div_nonneg hy (MeasureTheory.lorentzFactor_pos _).le
      · push Not at hy
        have hzero : ψ₁ y = 0 := ψ₁.zero_of_le_dist (by
          rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp only [ψ₁]; linarith)
        dsimp only [ψ]; rw [vec2_one_apply, hzero, mul_zero, mul_zero]
    have hjoint_cont : Continuous (fun q : ℝ × ℝ ↦
        relVelTheta (vec2 q.1 q.2) * ψ (vec2 q.1 q.2)) :=
      (contDiff_relVelTheta.continuous.comp continuous_vec2_uncurry).fun_mul
        (hψ_cont.comp continuous_vec2_uncurry)
    have hinner_cont : ContinuousOn (fun x : ℝ ↦
        ∫ y in (-((2 : ℝ) + 1))..((2 : ℝ) + 1), relVelTheta (vec2 x y) * ψ (vec2 x y))
        (Icc (-((2 : ℝ) + 1)) ((2 : ℝ) + 1)) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn
        (F := fun y x ↦ relVelTheta (vec2 x y) * ψ (vec2 x y))
        (hjoint_cont.comp continuous_swap).continuousOn ⟨le_rfl, by norm_num⟩
        continuousOn_const fun _ _ ↦ ⟨by norm_num, le_rfl⟩
    refine intervalIntegral.integral_pos (by norm_num) hinner_cont
      (fun x _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ hpt_nn x y) ?_
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    refine intervalIntegral.integral_pos (by norm_num)
      (hjoint_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun y _ ↦ hpt_nn 0 y) ?_
    refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only [ψ]
    rw [vec2_zero_apply, vec2_one_apply,
      ψ₀.one_of_mem_closedBall (mem_closedBall_self ψ₀.rIn_pos.le),
      ψ₁.one_of_mem_closedBall (mem_closedBall_self ψ₁.rIn_pos.le),
      one_mul, mul_one, relVelTheta_apply, vec2_one_apply]
    exact div_pos zero_lt_one (MeasureTheory.lorentzFactor_pos _)
  have hPρ_deriv : ∀ r : ℝ, HasDerivAt Pρ (r * η r) r := fun r ↦ by
    dsimp only [Pρ, η]
    convert ((((hasDerivAt_pow 6 r).const_mul (1 / 6 : ℝ)).sub
      ((hasDerivAt_pow 5 r).const_mul (6 / 5 : ℝ))).add
      ((hasDerivAt_pow 4 r).const_mul (13 / 4 : ℝ))).sub
      ((hasDerivAt_pow 3 r).const_mul (4 : ℝ)) |>.add
      ((hasDerivAt_pow 2 r).const_mul (2 : ℝ)) |>.sub_const (47 / 60 : ℝ) using 1
    ring
  have hPj_deriv : ∀ r : ℝ, HasDerivAt Pj (η r) r := fun r ↦ by
    dsimp only [Pj, η]
    convert ((((hasDerivAt_pow 5 r).const_mul (1 / 5 : ℝ)).sub
      ((hasDerivAt_pow 4 r).const_mul (3 / 2 : ℝ))).add
      ((hasDerivAt_pow 3 r).const_mul (13 / 3 : ℝ))).sub
      ((hasDerivAt_pow 2 r).const_mul (6 : ℝ)) |>.add
      ((hasDerivAt_id r).const_mul (4 : ℝ)) |>.sub_const (16 / 15 : ℝ) using 1
    · ext x; simp [id]
    · ring
  have hEr_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er q.1 q.2)
      (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 : ℝ) 2) := by
    have hP_c1 : ContDiff ℝ 1 Pρ := by dsimp only [Pρ]; fun_prop
    refine (contDiffOn_const.div contDiffOn_snd fun q hq ↦ by linarith [hq.2.1]).mul
      (hP_c1.contDiffOn.comp contDiffOn_snd fun _ _ ↦ mem_univ _)
  have hB_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2)
      (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (1 : ℝ) 2) := by
    have hP_c1 : ContDiff ℝ 1 Pj := by dsimp only [Pj]; fun_prop
    exact contDiffOn_const.mul (hP_c1.contDiffOn.comp contDiffOn_snd fun _ _ ↦ mem_univ _)
  have hmaxwell : IsMaxwellSolutionOn 1 2 (1 / 2) f Er Eθ B := by
    rw [isMaxwellSolutionOn_def]
    refine ⟨hEr_c1, contDiffOn_const, hB_c1, ?_, ?_, ?_, ?_⟩
    · intro t _ r hr_m
      have hr_ne : r ≠ 0 := by linarith [hr_m.1]
      have hd : HasDerivAt (fun s ↦ s * Er t s) (Cρ * (r * η r)) r := by
        have hcongr : (fun s ↦ s * Er t s) =ᶠ[𝓝 r] fun s ↦ Cρ * Pρ s := by
          filter_upwards [eventually_ne_nhds hr_ne] with s hs
          dsimp only [Er]; field_simp [hs]
        exact ((hPρ_deriv r).const_mul Cρ).congr_of_eventuallyEq hcongr
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) r hr_m), hρ_eq]
      field_simp [hr_ne]
    · intro t ht r _
      rw [(hasDerivWithinAt_const t (Icc (0 : ℝ) (1 / 2)) (Er t r)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) t ht), hjr_eq, neg_zero]
    · intro t ht r hr_m
      have hd : HasDerivAt (fun s ↦ B t s) (-Cj * η r) r := (hPj_deriv r).const_mul (-Cj)
      rw [(hasDerivWithinAt_const t (Icc (0 : ℝ) (1 / 2)) (Eθ t r)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) t ht),
        hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) r hr_m), hjθ_eq]
      ring
    · intro t ht r hr_m
      dsimp only [Eθ]; simp only [mul_zero]
      rw [(hasDerivWithinAt_const t (Icc (0 : ℝ) (1 / 2)) (B t r)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) t ht),
        (hasDerivWithinAt_const r (Icc (1 : ℝ) 2) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) r hr_m)]
      ring
  refine ⟨f, Er, Eθ, B, hmaxwell, ?_, ⟨2, by norm_num, ?_⟩, ?_, ?_, ?_⟩
  · intro _ _ r _ p; dsimp only [f, η]; exact mul_nonneg (by positivity) (hψ_nonneg p)
  · intro _ _ r _ p hp; dsimp only [f]; rw [hψ_supp p hp, mul_zero]
  · intro _ _ p; dsimp only [f, η]; constructor <;> ring
  · intro _ _; exact ⟨rfl, rfl⟩
  · have hdisc := charPlus_r2_sub_fixed_radius_formula (by norm_num) (by norm_num)
      (by norm_num) hmaxwell ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hpos : 0 < ∫ τ in (0 : ℝ)..(1 / 2),
        ((1 / 2 : ℝ) - τ) * angularCurrent f τ (2 - 1 / 2 + τ) := by
      refine intervalIntegral.integral_pos (by norm_num) ?_ (fun τ hτ ↦ ?_)
        ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      · have hcont : Continuous (fun τ : ℝ ↦
            ((1 / 2 : ℝ) - τ) * (η (2 - 1 / 2 + τ) * Cj)) := by
          dsimp only [η]; fun_prop
        exact hcont.continuousOn.congr fun τ _ ↦ by rw [hjθ_eq]
      · rw [hjθ_eq]; dsimp only [η]
        have : 0 ≤ (1 / 2 : ℝ) - τ := sub_nonneg.mpr hτ.2
        positivity
      · rw [hjθ_eq]; dsimp only [η]; positivity
    linarith

/-! ### 3. Boundary magnetic field identities (Remark 2.6) -/

/-- Boundary magnetic field formula
$B(t, r_1) = P_+(t, r_1) / r_1 - E_\theta^b(t, r_1)$. -/
theorem boundaryMagField_r1_eq {Eb Eθ B : ℝ → ℝ → ℝ} {t r₁ : ℝ}
    (hr₁ : r₁ ≠ 0) (hbdry : Eθ t r₁ = Eb t r₁) :
    B t r₁ = charPlus Eθ B t r₁ / r₁ - Eb t r₁ := by
  rw [charPlus_apply, hbdry]; field_simp [hr₁]; ring

/-- Boundary magnetic field formula
$B(t, r_2) = P_+(t, r_2) / r_2 - E_\theta^b(t, r_2)$. -/
theorem boundaryMagField_r2_eq {Eb Eθ B : ℝ → ℝ → ℝ} {s r₂ : ℝ}
    (hr₂ : r₂ ≠ 0) (hbdry : Eθ s r₂ = Eb s r₂) :
    B s r₂ = charPlus Eθ B s r₂ / r₂ - Eb s r₂ := by
  rw [charPlus_apply, hbdry]; field_simp [hr₂]; ring

end Papers.arxiv_2111_04583
