module

/- Source paper attribution (adapted work):
   Adapted from: Wayne M. Lawton, "An Explanation of Mellin's 1921 Paper",
   arXiv:2110.00281 (v1), https://arxiv.org/abs/2110.00281. Copyright (c) 2021 Wayne M. Lawton,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: formalized in Lean 4; no endorsement by the original author is
   implied.
-/

public import Papers.arxiv_2110_00281.SimplexIntegral

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Mellin Inversion Formula for `Z^α` and Sectorial Holomorphicity (Section 2, Equation (5))

Lean 4 formalization of Section 2 (``, lines 370–404) of Wayne M. Lawton,
*An Explanation of Mellin's 1921 Paper*, `arXiv:2110.00281v1`, building on
`Papers.arxiv_2110_00281.SimplexIntegral`.

## Main declarations

* `mellinSectorAngle`, `mellinComplexSector`: sector angle
  `n_s π / (2n)` and Mellin's polysector `{z : Fin p → ℂ | ∀ s, z s ≠ 0 ∧ |(z s).arg| < θ s}`.
* `exists_vertical_Gamma_global_bounds`: global 1D vertical Stirling bounds for
  `0 < σ` and all `b : ℝ` with `(1 + |b|) ^ (σ - 1 / 2) * exp (-π |b| / 2)`.
* `continuous_mellinGammaKernel_vertical`, `exists_exp_decay_mellinGammaKernel`,
  `mvVerticalIntegrable_mellinGammaKernel`: continuity and sub-sectorial
  exponential decay of `mellinGammaKernel α n nSeq` along vertical lines `a + i ℝ^p`.
* `mvMellinInv_mellinGammaKernel_eq`, `mellinPrincipalSolution_rpow_eq_contour_prefactor`:
  Equation (5) on the positive orthant `(0, ∞)^p` (`mvMellinInv` and `(2πi)^(-p)`
  contour-prefactor form).
* `analyticOnNhd_holomorphicMvMellinInv_mellinGammaKernel`,
  `differentiableOn_holomorphicMvMellinInv_mellinGammaKernel`,
  `holomorphicMvMellinInv_mellinGammaKernel_ofReal_eq`,
  `mellinReducedPoly_holomorphicMvMellinInv_eq_zero`: holomorphic continuation of
  `Z^α` to Mellin's sector `mellinComplexSector n nSeq` and proof that for `α = 1`, Equation (5)
  satisfies Equation (1) throughout the entire complex polysector.

## Source correspondence

* Section 2, Equation (5) (``), lines 370–404
-/

@[expose] public section

namespace Papers.arxiv_2110_00281

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped BigOperators Real Topology

section SectorAndDecay

/-- Coordinatewise sector angle `θ_s := n_s π / (2n)`. -/
noncomputable def mellinSectorAngle {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) : Fin p → ℝ :=
  fun s ↦ (nSeq s : ℝ) * Real.pi / (2 * (n : ℝ))

/-- Mellin's complex sector `{z : Fin p → ℂ | ∀ s, z s ≠ 0 ∧ |(z s).arg| < n_s π / (2n)}`. -/
def mellinComplexSector {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) : Set (Fin p → ℂ) :=
  {z | ∀ s : Fin p, z s ≠ 0 ∧ |(z s).arg| < mellinSectorAngle n nSeq s}

theorem mellinSectorAngle_def {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) :
    mellinSectorAngle n nSeq = fun s ↦ (nSeq s : ℝ) * Real.pi / (2 * (n : ℝ)) := rfl

@[simp, grind =]
theorem mellinSectorAngle_apply {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (s : Fin p) :
    mellinSectorAngle n nSeq s = (nSeq s : ℝ) * Real.pi / (2 * (n : ℝ)) := rfl

theorem mellinComplexSector_def {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) :
    mellinComplexSector n nSeq =
      {z | ∀ s : Fin p, z s ≠ 0 ∧ |(z s).arg| < mellinSectorAngle n nSeq s} := rfl

@[simp, grind =]
theorem mem_mellinComplexSector_iff {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (z : Fin p → ℂ) :
    z ∈ mellinComplexSector n nSeq ↔
      ∀ s : Fin p, z s ≠ 0 ∧ |(z s).arg| < mellinSectorAngle n nSeq s := Iff.rfl

/-- Each sector angle `n_s π / (2n)` is strictly positive when `0 < n_s < n`. -/
theorem mellinSectorAngle_pos {p n : ℕ} {nSeq : Fin p → ℕ} (hPos : ∀ i, 0 < nSeq i)
    (hLt : ∀ i, nSeq i < n) (s : Fin p) : 0 < mellinSectorAngle n nSeq s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (hPos s) (hLt s))
  exact div_pos (mul_pos (Nat.cast_pos.mpr (hPos s)) Real.pi_pos) (by positivity)

/-- Each sector angle `n_s π / (2n)` is strictly less than `π / 2` when `0 < n_s < n`. -/
theorem mellinSectorAngle_lt_pi_div_two {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) (s : Fin p) :
    mellinSectorAngle n nSeq s < Real.pi / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (hPos s) (hLt s))
  have hns : (nSeq s : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (hLt s)
  rw [mellinSectorAngle_apply, show Real.pi / 2 = (n : ℝ) * Real.pi / (2 * (n : ℝ)) by
    field_simp [hn_pos.ne']]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hns Real.pi_pos) (by positivity)

/-- Every point of `posOrthant p` embeds into `mellinComplexSector n nSeq`. -/
theorem ofReal_mem_mellinComplexSector {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    (fun s ↦ (x s : ℂ)) ∈ mellinComplexSector n nSeq := fun s ↦ by
  have hxs : 0 < x s := mem_posOrthant_iff.mp hx s
  refine ⟨Complex.ofReal_ne_zero.mpr hxs.ne', ?_⟩
  rw [Complex.arg_ofReal_of_nonneg hxs.le, abs_zero]
  exact mellinSectorAngle_pos hPos hLt s

/-- Global two-sided Stirling comparability for `‖Complex.Gamma (σ + b * I)‖` with
`(1 + |b|) ^ (σ - 1 / 2) * Real.exp (-π * |b| / 2)` for all `b : ℝ` when `0 < σ`. -/
theorem exists_vertical_Gamma_global_bounds {σ : ℝ} (hσ : 0 < σ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ b : ℝ,
      c₁ * (1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2) ≤
        ‖Complex.Gamma ((σ : ℂ) + (b : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        c₂ * (1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := Complex.exists_vertical_Gamma_bounds σ
  let q : ℝ → ℝ := fun b ↦
    ‖Complex.Gamma ((σ : ℂ) + (b : ℂ) * Complex.I)‖ /
      ((1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2))
  have hre_pos : ∀ b : ℝ, 0 < ((σ : ℂ) + (b : ℂ) * Complex.I).re := fun b ↦ by
    simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im] using hσ
  have hq_cont : Continuous q := by
    refine Continuous.div ?_ ?_ (fun b ↦
      mul_ne_zero (Real.rpow_pos_of_pos (by linarith [abs_nonneg b]) _).ne'
        (Real.exp_pos _).ne')
    · refine Continuous.norm (continuous_iff_continuousAt.mpr fun b ↦ ?_)
      have hne : ∀ m : ℕ, (σ : ℂ) + (b : ℂ) * Complex.I ≠ -(m : ℂ) := fun m hm ↦ by
        have hre := congrArg Complex.re hm
        have hb_re := hre_pos b
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      exact ContinuousAt.comp (g := Complex.Gamma)
        (f := fun b' : ℝ ↦ (σ : ℂ) + (b' : ℂ) * Complex.I)
        (Complex.differentiableAt_Gamma _ hne).continuousAt
        (by fun_prop : Continuous fun b' : ℝ ↦ (σ : ℂ) + (b' : ℂ) * Complex.I).continuousAt
    · refine Continuous.mul ?_ (Real.continuous_exp.comp (by fun_prop))
      exact Continuous.rpow_const (continuous_const.add continuous_abs) fun b ↦
        Or.inl (by linarith [abs_nonneg b])
  have hq_pos : ∀ b : ℝ, 0 < q b := fun b ↦
    div_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (hre_pos b)))
      (mul_pos (Real.rpow_pos_of_pos (by linarith [abs_nonneg b]) _) (Real.exp_pos _))
  have hIcc_ne : (Icc (-1 : ℝ) 1).Nonempty := nonempty_Icc.mpr (by norm_num)
  obtain ⟨b_min, _, hb_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hq_cont.continuousOn
  obtain ⟨b_max, _, hb_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hq_cont.continuousOn
  let c₁_tail : ℝ := k₁ * min 1 ((2 : ℝ) ^ (-(σ - 1 / 2)))
  let c₂_tail : ℝ := k₂ * max 1 ((2 : ℝ) ^ (-(σ - 1 / 2)))
  have hc₁_tail_pos : 0 < c₁_tail :=
    mul_pos hk₁ (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _))
  refine ⟨min (q b_min) c₁_tail, max (q b_max) c₂_tail,
    lt_min (hq_pos b_min) hc₁_tail_pos, lt_max_of_lt_left (hq_pos b_max), fun b ↦ ?_⟩
  have hden_pos : 0 < (1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by linarith [abs_nonneg b]) _) (Real.exp_pos _)
  rcases le_or_gt |b| 1 with hb1 | hb1
  · have hb_mem : b ∈ Icc (-1 : ℝ) 1 := abs_le.mp hb1
    have hlo : q b_min ≤ q b := hb_min hb_mem
    have hhi : q b ≤ q b_max := hb_max hb_mem
    rw [mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hden_pos.le).trans
        ((le_div_iff₀ hden_pos).mp hlo),
      ((div_le_iff₀ hden_pos).mp hhi).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hden_pos.le)⟩
  · have hb_ge : 1 ≤ |b| := hb1.le
    have hba : 0 < |b| := by linarith
    obtain ⟨ht_lo, ht_hi⟩ := hk b hb_ge
    have hratio1 : 1 ≤ (1 + |b|) / |b| := (one_le_div hba).mpr (by linarith)
    have hratio2 : (1 + |b|) / |b| ≤ 2 := (div_le_iff₀ hba).mpr (by linarith)
    have hpow_cmp_lo : min 1 ((2 : ℝ) ^ (-(σ - 1 / 2))) * (1 + |b|) ^ (σ - 1 / 2) ≤
        |b| ^ (σ - 1 / 2) := by
      have h1 : |b| ^ (σ - 1 / 2) =
          (((1 + |b|) / |b|) ^ (-(σ - 1 / 2))) * (1 + |b|) ^ (σ - 1 / 2) := by
        rw [Real.div_rpow (by linarith) hba.le, Real.rpow_neg (by linarith),
          Real.rpow_neg hba.le]
        field_simp
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos (by linarith) _).le
      rcases le_or_gt 0 (-(σ - 1 / 2)) with hs | hs
      · exact (min_le_left _ _).trans (Real.one_le_rpow hratio1 hs)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by positivity) hratio2 hs.le)
    have hpow_cmp_hi : |b| ^ (σ - 1 / 2) ≤
        max 1 ((2 : ℝ) ^ (-(σ - 1 / 2))) * (1 + |b|) ^ (σ - 1 / 2) := by
      have h1 : |b| ^ (σ - 1 / 2) =
          (((1 + |b|) / |b|) ^ (-(σ - 1 / 2))) * (1 + |b|) ^ (σ - 1 / 2) := by
        rw [Real.div_rpow (by linarith) hba.le, Real.rpow_neg (by linarith),
          Real.rpow_neg hba.le]
        field_simp
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos (by linarith) _).le
      rcases le_or_gt 0 (-(σ - 1 / 2)) with hs | hs
      · exact (Real.rpow_le_rpow (by positivity) hratio2 hs).trans (le_max_right _ _)
      · exact (Real.rpow_le_one_of_one_le_of_nonpos hratio1 hs.le).trans (le_max_left _ _)
    rw [mul_assoc, mul_assoc]
    refine ⟨?_, ?_⟩
    · calc min (q b_min) c₁_tail * ((1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2))
          ≤ c₁_tail * ((1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hden_pos.le
        _ = k₁ * (min 1 ((2 : ℝ) ^ (-(σ - 1 / 2))) * (1 + |b|) ^ (σ - 1 / 2)) *
              Real.exp (-Real.pi * |b| / 2) := by dsimp [c₁_tail]; ring
        _ ≤ k₁ * |b| ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_cmp_lo hk₁.le)
              (Real.exp_pos _).le
        _ ≤ ‖Complex.Gamma ((σ : ℂ) + (b : ℂ) * Complex.I)‖ := ht_lo
    · calc ‖Complex.Gamma ((σ : ℂ) + (b : ℂ) * Complex.I)‖
          ≤ k₂ * |b| ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := ht_hi
        _ ≤ k₂ * (max 1 ((2 : ℝ) ^ (-(σ - 1 / 2))) * (1 + |b|) ^ (σ - 1 / 2)) *
              Real.exp (-Real.pi * |b| / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_cmp_hi hk₂.le)
              (Real.exp_pos _).le
        _ = c₂_tail * ((1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2)) := by
            dsimp [c₂_tail]; ring
        _ ≤ max (q b_max) c₂_tail * ((1 + |b|) ^ (σ - 1 / 2) * Real.exp (-Real.pi * |b| / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hden_pos.le

private lemma mellinGammaKernel_vertical_re_im {p n : ℕ} {nSeq : Fin p → ℕ}
    (α : ℝ) (a t : Fin p → ℝ) :
    let u : Fin p → ℂ := fun s ↦ (a s : ℂ) + (t s : ℂ) * Complex.I
    let A : ℝ := α / (n : ℝ) - ∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * a s
    let B : ℝ := -∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * t s
    let C : ℝ := α / (n : ℝ) + ∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * a s + 1
    let D : ℝ := ∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * t s
    mellinAuxU α n nSeq u = (A : ℂ) + (B : ℂ) * Complex.I ∧
      mellinAuxU α n nSeq u + (∑ s : Fin p, u s) + 1 = (C : ℂ) + (D : ℂ) * Complex.I := by
  intro u A B C D
  have hu_aux : mellinAuxU α n nSeq u = (A : ℂ) + (B : ℂ) * Complex.I := by
    rw [mellinAuxU_apply]
    have hcastA : (A : ℂ) = (α : ℂ) / (n : ℂ) -
        ∑ s : Fin p, ((nSeq s : ℂ) / (n : ℂ)) * (a s : ℂ) := by
      dsimp only [A]; push_cast; rfl
    have hcastB : (B : ℂ) = -∑ s : Fin p, ((nSeq s : ℂ) / (n : ℂ)) * (t s : ℂ) := by
      dsimp only [B]; push_cast; rfl
    rw [hcastA, hcastB]
    dsimp only [u]
    have hmulI : ∑ s : Fin p, ((nSeq s : ℂ) / (n : ℂ)) * ((a s : ℂ) + (t s : ℂ) * Complex.I) =
        (∑ s : Fin p, ((nSeq s : ℂ) / (n : ℂ)) * (a s : ℂ)) +
          (∑ s : Fin p, ((nSeq s : ℂ) / (n : ℂ)) * (t s : ℂ)) * Complex.I := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hmulI]; ring
  have hsum_u : mellinAuxU α n nSeq u + (∑ s : Fin p, u s) + 1 = (C : ℂ) + (D : ℂ) * Complex.I := by
    rw [hu_aux]
    have hcastC : (C : ℂ) = (A : ℂ) + (∑ s : Fin p, (a s : ℂ)) + 1 := by
      have hr : C = A + (∑ s : Fin p, a s) + 1 := by
        dsimp only [A, C]
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
        ring
      rw [hr]; push_cast; rfl
    have hcastD : (D : ℂ) = (B : ℂ) + ∑ s : Fin p, (t s : ℂ) := by
      have hr : D = B + ∑ s : Fin p, t s := by
        dsimp only [B, D]
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
        ring
      rw [hr]; push_cast; rfl
    rw [hcastC, hcastD]
    dsimp only [u]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  exact ⟨hu_aux, hsum_u⟩

private lemma mellinAuxU_re_pos {p n : ℕ} (hn : n ≠ 0) {nSeq : Fin p → ℕ}
    {α : ℝ} {a : Fin p → ℝ} (hαa : 0 < α - ∑ s : Fin p, (nSeq s : ℝ) * a s) :
    0 < (mellinAuxU α n nSeq (fun s ↦ (a s : ℂ))).re := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h0 := (mellinGammaKernel_vertical_re_im (n := n) (nSeq := nSeq) α a 0).1
  have hu0 : (fun s : Fin p ↦ (a s : ℂ) + ((0 : Fin p → ℝ) s : ℂ) * Complex.I) =
      fun s ↦ (a s : ℂ) := by ext s; simp
  rw [hu0] at h0
  rw [h0]
  have hre : (((α / (n : ℝ) - ∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * a s : ℝ) : ℂ) +
      ((-∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * (0 : Fin p → ℝ) s : ℝ) : ℂ) * Complex.I).re =
      α / (n : ℝ) - ∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * a s := by
    simp
  rw [hre]
  have hsum : ∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * a s =
      (∑ s : Fin p, (nSeq s : ℝ) * a s) / (n : ℝ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum, ← sub_div]
  exact div_pos hαa hn_pos

/-- Continuity of `mellinGammaKernel α n nSeq` along `a + i ℝ^p` when `1 ≤ p`, `∀ i, nSeq i < n`,
`∀ s, 0 < a s`, and `0 < α - ∑ s, n_s a_s`. -/
theorem continuous_mellinGammaKernel_vertical {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hLt : ∀ i, nSeq i < n) {α : ℝ} {a : Fin p → ℝ}
    (ha : ∀ s, 0 < a s) (hαa : 0 < α - ∑ s : Fin p, (nSeq s : ℝ) * a s) :
    Continuous (fun t : Fin p → ℝ ↦
      mellinGammaKernel α n nSeq (fun s ↦ (a s : ℂ) + (t s : ℂ) * Complex.I)) := by
  have hn : n ≠ 0 := Nat.ne_zero_of_lt (hLt ⟨0, hp⟩)
  rw [continuous_iff_continuousAt]
  intro t₀
  let u : (Fin p → ℝ) → Fin p → ℂ := fun t s ↦ (a s : ℂ) + (t s : ℂ) * Complex.I
  have hu_cont : ∀ s, Continuous (fun t : Fin p → ℝ ↦ u t s) := fun s ↦ by
    dsimp only [u]; fun_prop
  have hu_aux_cont : Continuous (fun t : Fin p → ℝ ↦ mellinAuxU α n nSeq (u t)) := by
    simp_rw [mellinAuxU_apply]
    exact continuous_const.sub (continuous_finsetSum Finset.univ fun s _ ↦
      continuous_const.mul (hu_cont s))
  have hden_cont : Continuous
      (fun t : Fin p → ℝ ↦ mellinAuxU α n nSeq (u t) + (∑ s : Fin p, u t s) + 1) :=
    (hu_aux_cont.add (continuous_finsetSum Finset.univ fun s _ ↦ hu_cont s)).add continuous_const
  have hnot_neg_nat : ∀ {z : ℂ}, 0 < z.re → ∀ m : ℕ, z ≠ -(m : ℂ) := fun {z} hz m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have haux_re : 0 < (mellinAuxU α n nSeq (u t₀)).re := by
    have hre_eq : (mellinAuxU α n nSeq (u t₀)).re =
        (mellinAuxU α n nSeq (fun s ↦ (a s : ℂ))).re := by
      obtain ⟨h1, _⟩ := mellinGammaKernel_vertical_re_im (n := n) (nSeq := nSeq) α a t₀
      obtain ⟨h2, _⟩ := mellinGammaKernel_vertical_re_im (n := n) (nSeq := nSeq) α a 0
      have hu0 : u 0 = fun s ↦ (a s : ℂ) := by ext s; simp [u]
      rw [← hu0]
      change (mellinAuxU α n nSeq (u t₀)).re = (mellinAuxU α n nSeq (u 0)).re
      rw [h1, h2]
      simp
    rw [hre_eq]
    exact mellinAuxU_re_pos hn hαa
  have hden_re : 0 < (mellinAuxU α n nSeq (u t₀) + (∑ s : Fin p, u t₀ s) + 1).re := by
    have hre_sum : (mellinAuxU α n nSeq (u t₀) + (∑ s : Fin p, u t₀ s) + 1).re =
        (mellinAuxU α n nSeq (u t₀)).re + (∑ s : Fin p, a s) + 1 := by
      simp [u]
    rw [hre_sum]
    have hsum_pos : 0 ≤ ∑ s : Fin p, a s := Finset.sum_nonneg fun s _ ↦ (ha s).le
    linarith
  have hΓ_aux : ContinuousAt (fun t ↦ Complex.Gamma (mellinAuxU α n nSeq (u t))) t₀ :=
    ContinuousAt.comp (g := Complex.Gamma) (f := fun t ↦ mellinAuxU α n nSeq (u t))
      (Complex.differentiableAt_Gamma _ (hnot_neg_nat haux_re)).continuousAt
      hu_aux_cont.continuousAt
  have hΓ_u : Continuous (fun t ↦ ∏ s : Fin p, Complex.Gamma (u t s)) :=
    continuous_finsetProd Finset.univ fun s _ ↦
      continuous_iff_continuousAt.mpr fun t ↦
        ContinuousAt.comp (g := Complex.Gamma) (f := fun t' ↦ u t' s)
          (Complex.differentiableAt_Gamma _ (hnot_neg_nat (by simp [u, ha s]))).continuousAt
          (hu_cont s).continuousAt
  have hΓ_den : ContinuousAt
      (fun t ↦ Complex.Gamma (mellinAuxU α n nSeq (u t) + (∑ s : Fin p, u t s) + 1)) t₀ :=
    ContinuousAt.comp (g := Complex.Gamma)
      (f := fun t ↦ mellinAuxU α n nSeq (u t) + (∑ s : Fin p, u t s) + 1)
      (Complex.differentiableAt_Gamma _ (hnot_neg_nat hden_re)).continuousAt
      hden_cont.continuousAt
  have hΓ_den_ne : Complex.Gamma (mellinAuxU α n nSeq (u t₀) + (∑ s : Fin p, u t₀ s) + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos hden_re
  exact continuousAt_const.mul ((hΓ_aux.mul hΓ_u.continuousAt).div hΓ_den hΓ_den_ne)

private lemma poly_mul_exp_neg_bounded {r δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ r * Real.exp (-δ * x) ≤ K := by
  have hlim : Tendsto (fun x : ℝ ↦ (1 + x) ^ r * Real.exp (-δ * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y ^ r * Real.exp (-δ * y) * Real.exp δ) atTop (𝓝 0) := by
      have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r δ hδ).mul_const (Real.exp δ)
      simpa using hp
    have hcomp := h1.comp (tendsto_const_nhds.add_atTop tendsto_id :
      Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop)
    refine hcomp.congr fun x ↦ ?_
    dsimp only [Function.comp_apply]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ r * Real.exp (-δ * x)) (Icc 0 (max R 0)) :=
    ContinuousOn.mul ((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦ by
      left; have : 0 ≤ x := hx.1; change 1 + x ≠ 0; linarith)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨x_max, _, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_max_right R 0)) hcont
  refine ⟨max 1 ((1 + x_max) ^ r * Real.exp (-δ * x_max)), by positivity, fun x hx ↦ ?_⟩
  rcases le_total x (max R 0) with hxR | hxR
  · exact (hx_max ⟨hx, hxR⟩).trans (le_max_right _ _)
  · have hdist := hR x ((le_max_left R 0).trans hxR)
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.exp_pos _).le)] at hdist
    exact hdist.le.trans (le_max_left _ _)

/-- Along `a + i ℝ^p` with `0 < a s` and `0 < α - ∑ s, n_s a_s` (`1 ≤ p`, `0 < n_s < n`), for any
sub-sectorial rates `0 < η s < n_s π / (2n)`, `‖mellinGammaKernel α n nSeq (a + t * I)‖` is
bounded by `M * exp (-∑ s, η s * |t s|)`. -/
theorem exists_exp_decay_mellinGammaKernel {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} {a : Fin p → ℝ}
    (ha : ∀ s, 0 < a s) (hαa : 0 < α - ∑ s : Fin p, (nSeq s : ℝ) * a s) :
    ∀ η : Fin p → ℝ, (∀ s, 0 < η s ∧ η s < mellinSectorAngle n nSeq s) →
      ∃ M : ℝ, ∀ t : Fin p → ℝ,
        ‖mellinGammaKernel α n nSeq (fun s ↦ (a s : ℂ) + (t s : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-∑ s : Fin p, η s * |t s|) := by
  intro η hη
  have i0 : Fin p := ⟨0, hp⟩
  have : Nonempty (Fin p) := ⟨i0⟩
  have hsum_a_pos : 0 < ∑ s : Fin p, (nSeq s : ℝ) * a s :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (hPos i0)) (ha i0))
      (Finset.single_le_sum (fun s _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha s).le)
        (Finset.mem_univ i0))
  have hα : 0 < α := by linarith
  have hn : n ≠ 0 := Nat.ne_zero_of_lt (hLt i0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let A : ℝ := α / (n : ℝ) - ∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * a s
  let C : ℝ := α / (n : ℝ) + ∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * a s + 1
  have hA_pos : 0 < A := by
    dsimp only [A]
    have hsum_eq : (∑ s : Fin p, (nSeq s : ℝ) * a s) / (n : ℝ) =
        ∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * a s := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [← hsum_eq, ← sub_div]
    exact div_pos hαa hn_pos
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hsum_nn : 0 ≤ ∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * a s :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (sub_nonneg.mpr
        ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (hLt s).le))) (ha s).le
    have hαn : 0 < α / (n : ℝ) := div_pos hα hn_pos
    linarith
  obtain ⟨_, c₂A, _, hc₂A, hGA⟩ := exists_vertical_Gamma_global_bounds hA_pos
  obtain ⟨c₁C, _, hc₁C, _, hGC⟩ := exists_vertical_Gamma_global_bounds hC_pos
  have hGs : ∀ s : Fin p, ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ b : ℝ,
      ‖Complex.Gamma ((a s : ℂ) + (b : ℂ) * Complex.I)‖ ≤
        c₂ * (1 + |b|) ^ (a s - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := fun s ↦ by
    obtain ⟨_, c₂, _, hc₂, h⟩ := exists_vertical_Gamma_global_bounds (ha s)
    exact ⟨c₂, hc₂, fun b ↦ (h b).2⟩
  choose c₂s hc₂s_pos hGs_bd using hGs
  let δ : Fin p → ℝ := fun s ↦ mellinSectorAngle n nSeq s - η s
  have hδ_pos : ∀ s, 0 < δ s := fun s ↦ sub_pos.mpr (hη s).2
  have hpoly_A : ∃ KA : ℝ, 0 ≤ KA ∧ ∀ t : Fin p → ℝ,
      (1 + |(-∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * t s)|) ^ (A - 1 / 2) *
        Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) ≤ KA := by
    rcases le_or_gt (A - 1 / 2) 0 with hAe | hAe
    · refine ⟨1, zero_le_one, fun t ↦ ?_⟩
      have hnn := abs_nonneg (-∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * t s)
      have h1 : (1 + |(-∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * t s)|) ^ (A - 1 / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hAe
      have h2 : Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun s _ ↦
          mul_nonneg (by linarith [hδ_pos s]) (abs_nonneg _)))
      exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    · let δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ δ s / 3)
      have hδmin : 0 < δmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦
        div_pos (hδ_pos s) (by norm_num)
      obtain ⟨K, hK0, hK⟩ := poly_mul_exp_neg_bounded (r := A - 1 / 2) hδmin
      refine ⟨K, hK0, fun t ↦ ?_⟩
      have hB_le : |(-∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * t s)| ≤ ∑ s : Fin p, |t s| := by
        rw [abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (hLt s).le))
      have hpow_le : (1 + |(-∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * t s)|) ^ (A - 1 / 2) ≤
          (1 + ∑ s : Fin p, |t s|) ^ (A - 1 / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hAe.le
      have hexp_le : Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) ≤
          Real.exp (-δmin * ∑ s : Fin p, |t s|) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_mul, neg_le_neg_iff, Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le (fun r ↦ δ r / 3) (Finset.mem_univ s))
            (abs_nonneg _)
      exact (mul_le_mul hpow_le hexp_le (Real.exp_pos _).le
        (Real.rpow_nonneg (by positivity) _)).trans
        (hK _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hpoly_C : ∃ KC : ℝ, 0 ≤ KC ∧ ∀ t : Fin p → ℝ,
      (1 + |∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * t s|) ^ (-(C - 1 / 2)) *
        Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) ≤ KC := by
    rcases le_or_gt (-(C - 1 / 2)) 0 with hCe | hCe
    · refine ⟨1, zero_le_one, fun t ↦ ?_⟩
      have hnn := abs_nonneg (∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * t s)
      have h1 : (1 + |∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * t s|) ^ (-(C - 1 / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hCe
      have h2 : Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun s _ ↦
          mul_nonneg (by linarith [hδ_pos s]) (abs_nonneg _)))
      exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    · let δmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun s ↦ δ s / 3)
      have hδmin : 0 < δmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦
        div_pos (hδ_pos s) (by norm_num)
      obtain ⟨K, hK0, hK⟩ := poly_mul_exp_neg_bounded (r := -(C - 1 / 2)) hδmin
      refine ⟨K, hK0, fun t ↦ ?_⟩
      have hD_le : |∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * t s| ≤ ∑ s : Fin p, |t s| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        have hcoeff_nn : 0 ≤ 1 - (nSeq s : ℝ) / (n : ℝ) :=
          sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (hLt s).le))
        have hcoeff_le : 1 - (nSeq s : ℝ) / (n : ℝ) ≤ 1 := by
          linarith [div_nonneg (Nat.cast_nonneg (nSeq s)) hn_pos.le]
        rw [abs_mul, abs_of_nonneg hcoeff_nn]
        exact mul_le_of_le_one_left (abs_nonneg _) hcoeff_le
      have hpow_le : (1 + |∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * t s|) ^ (-(C - 1 / 2)) ≤
          (1 + ∑ s : Fin p, |t s|) ^ (-(C - 1 / 2)) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hCe.le
      have hexp_le : Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) ≤
          Real.exp (-δmin * ∑ s : Fin p, |t s|) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_mul, neg_le_neg_iff, Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le (fun r ↦ δ r / 3) (Finset.mem_univ s))
            (abs_nonneg _)
      exact (mul_le_mul hpow_le hexp_le (Real.exp_pos _).le
        (Real.rpow_nonneg (by positivity) _)).trans
        (hK _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hpoly_s : ∀ s : Fin p, ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ τ : ℝ,
      (1 + |τ|) ^ (a s - 1 / 2) * Real.exp (-(δ s / 3) * |τ|) ≤ Ks := fun s ↦ by
    have hδ3 : 0 < δ s / 3 := div_pos (hδ_pos s) (by norm_num)
    obtain ⟨K, hK0, hK⟩ := poly_mul_exp_neg_bounded (r := a s - 1 / 2) hδ3
    exact ⟨K, hK0, fun τ ↦ hK |τ| (abs_nonneg _)⟩
  obtain ⟨KA, hKA0, hKA⟩ := hpoly_A
  obtain ⟨KC, hKC0, hKC⟩ := hpoly_C
  choose Ks hKs0 hKs using hpoly_s
  let M : ℝ := (α / (n : ℝ)) * (c₂A / c₁C) * (∏ s : Fin p, c₂s s) * KA * KC * (∏ s : Fin p, Ks s)
  refine ⟨M, fun t ↦ ?_⟩
  let u : Fin p → ℂ := fun s ↦ (a s : ℂ) + (t s : ℂ) * Complex.I
  let B : ℝ := -∑ s : Fin p, ((nSeq s : ℝ) / (n : ℝ)) * t s
  let D : ℝ := ∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * t s
  obtain ⟨hAB, hCD⟩ := mellinGammaKernel_vertical_re_im (n := n) (nSeq := nSeq) α a t
  change ‖mellinGammaKernel α n nSeq u‖ ≤ M * Real.exp (-∑ s : Fin p, η s * |t s|)
  have hCD' : mellinAuxU α n nSeq u + (∑ s : Fin p, u s) + 1 = (C : ℂ) + (D : ℂ) * Complex.I := hCD
  have hAB' : mellinAuxU α n nSeq u = (A : ℂ) + (B : ℂ) * Complex.I := hAB
  rw [mellinGammaKernel_apply, hCD', hAB', norm_mul,
    norm_div (Complex.Gamma ((A : ℂ) + (B : ℂ) * Complex.I) * ∏ i : Fin p, Complex.Gamma (u i)),
    norm_mul, norm_prod]
  have hpre : ‖(α : ℂ) / (n : ℂ)‖ = α / (n : ℝ) := by
    rw [show (α : ℂ) / (n : ℂ) = ((α / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (div_pos hα hn_pos).le]
  have hGA_bd := (hGA B).2
  have hGC_bd := (hGC D).1
  have hdiv_bd : ‖Complex.Gamma ((A : ℂ) + (B : ℂ) * Complex.I)‖ *
        (∏ s : Fin p, ‖Complex.Gamma (u s)‖) /
        ‖Complex.Gamma ((C : ℂ) + (D : ℂ) * Complex.I)‖ ≤
      (c₂A / c₁C) * (∏ s : Fin p, c₂s s) *
        ((1 + |B|) ^ (A - 1 / 2) * (1 + |D|) ^ (-(C - 1 / 2)) *
          (∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2))) *
        Real.exp (-Real.pi * |B| / 2 + Real.pi * |D| / 2 - ∑ s : Fin p, Real.pi * |t s| / 2) := by
    have hprod_s : ∏ s : Fin p, ‖Complex.Gamma (u s)‖ ≤
        (∏ s : Fin p, c₂s s) * (∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2)) *
          Real.exp (-∑ s : Fin p, Real.pi * |t s| / 2) := by
      calc ∏ s : Fin p, ‖Complex.Gamma (u s)‖
          ≤ ∏ s : Fin p, (c₂s s * (1 + |t s|) ^ (a s - 1 / 2) * Real.exp (-Real.pi * |t s| / 2)) :=
            Finset.prod_le_prod₀ (fun s _ ↦ norm_nonneg _) fun s _ ↦ hGs_bd s (t s)
        _ = (∏ s : Fin p, c₂s s) * (∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2)) *
              ∏ s : Fin p, Real.exp (-Real.pi * |t s| / 2) := by
            simp only [Finset.prod_mul_distrib]
        _ = _ := by
            congr 1
            rw [← Real.exp_sum]
            congr 1
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hc₂s_prod_nn : 0 ≤ ∏ s : Fin p, c₂s s :=
      Finset.prod_nonneg fun s _ ↦ (hc₂s_pos s).le
    have hpt_prod_nn : 0 ≤ ∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2) :=
      Finset.prod_nonneg fun s _ ↦ Real.rpow_nonneg (by positivity) _
    have hnum_le : ‖Complex.Gamma ((A : ℂ) + (B : ℂ) * Complex.I)‖ *
          (∏ s : Fin p, ‖Complex.Gamma (u s)‖) ≤
        c₂A * (∏ s : Fin p, c₂s s) *
          ((1 + |B|) ^ (A - 1 / 2) * (∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2))) *
          (Real.exp (-Real.pi * |B| / 2) * Real.exp (-∑ s : Fin p, Real.pi * |t s| / 2)) := by
      calc ‖Complex.Gamma ((A : ℂ) + (B : ℂ) * Complex.I)‖ * (∏ s : Fin p, ‖Complex.Gamma (u s)‖)
          ≤ (c₂A * (1 + |B|) ^ (A - 1 / 2) * Real.exp (-Real.pi * |B| / 2)) *
              ((∏ s : Fin p, c₂s s) * (∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2)) *
                Real.exp (-∑ s : Fin p, Real.pi * |t s| / 2)) :=
            mul_le_mul hGA_bd hprod_s (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (mul_nonneg (mul_nonneg hc₂A.le (Real.rpow_nonneg (by linarith [abs_nonneg B]) _))
                (Real.exp_pos _).le)
        _ = _ := by ring
    have hden_ge : c₁C * (1 + |D|) ^ (C - 1 / 2) * Real.exp (-Real.pi * |D| / 2) ≤
        ‖Complex.Gamma ((C : ℂ) + (D : ℂ) * Complex.I)‖ := hGC_bd
    have hden_pos : 0 < c₁C * (1 + |D|) ^ (C - 1 / 2) * Real.exp (-Real.pi * |D| / 2) :=
      mul_pos (mul_pos hc₁C (Real.rpow_pos_of_pos (by linarith [abs_nonneg D]) _))
        (Real.exp_pos _)
    have hnum_rhs_nn : 0 ≤ c₂A * (∏ s : Fin p, c₂s s) *
        ((1 + |B|) ^ (A - 1 / 2) * (∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2))) *
        (Real.exp (-Real.pi * |B| / 2) * Real.exp (-∑ s : Fin p, Real.pi * |t s| / 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hc₂A.le hc₂s_prod_nn)
        (mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg B]) _) hpt_prod_nn))
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    refine (div_le_div₀ hnum_rhs_nn hnum_le hden_pos hden_ge).trans (le_of_eq ?_)
    rw [Real.rpow_neg (by linarith [abs_nonneg D]),
      show -Real.pi * |B| / 2 + Real.pi * |D| / 2 - ∑ s : Fin p, Real.pi * |t s| / 2 =
        (-Real.pi * |B| / 2) + (-∑ s : Fin p, Real.pi * |t s| / 2) - (-Real.pi * |D| / 2) by ring,
      Real.exp_sub, Real.exp_add]
    have h1D : (1 + |D|) ^ (C - 1 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith [abs_nonneg D]) _).ne'
    have hexp_D : Real.exp (-Real.pi * |D| / 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hc₁C.ne', h1D, hexp_D]
  have hexp_core :
      -Real.pi * |B| / 2 + Real.pi * |D| / 2 - ∑ s : Fin p, Real.pi * |t s| / 2 ≤
        -(∑ s : Fin p, η s * |t s|) - ∑ s : Fin p, δ s * |t s| := by
    have hB_nn : 0 ≤ Real.pi * |B| / 2 := by positivity
    have hD_le : Real.pi * |D| / 2 ≤
        ∑ s : Fin p, (Real.pi / 2) * (1 - (nSeq s : ℝ) / (n : ℝ)) * |t s| := by
      have habs : |D| ≤ ∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * |t s| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        have hnn : 0 ≤ 1 - (nSeq s : ℝ) / (n : ℝ) :=
          sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (hLt s).le))
        rw [abs_mul, abs_of_nonneg hnn]
      calc Real.pi * |D| / 2
          = (Real.pi / 2) * |D| := by ring
        _ ≤ (Real.pi / 2) * ∑ s : Fin p, (1 - (nSeq s : ℝ) / (n : ℝ)) * |t s| :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = ∑ s : Fin p, (Real.pi / 2) * (1 - (nSeq s : ℝ) / (n : ℝ)) * |t s| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hsum_diff : (∑ s : Fin p, (Real.pi / 2) * (1 - (nSeq s : ℝ) / (n : ℝ)) * |t s|) -
          ∑ s : Fin p, Real.pi * |t s| / 2 =
        -(∑ s : Fin p, mellinSectorAngle n nSeq s * |t s|) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mellinSectorAngle_apply]
      field_simp [hn_pos.ne']; ring
    have hsplit : -(∑ s : Fin p, mellinSectorAngle n nSeq s * |t s|) =
        -(∑ s : Fin p, η s * |t s|) - ∑ s : Fin p, δ s * |t s| := by
      have hadd : (∑ s : Fin p, η s * |t s|) + ∑ s : Fin p, δ s * |t s| =
          ∑ s : Fin p, mellinSectorAngle n nSeq s * |t s| := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [δ]; ring
      linarith
    linarith [hB_nn, hD_le, hsum_diff, hsplit]
  have hexp_le :
      Real.exp (-Real.pi * |B| / 2 + Real.pi * |D| / 2 - ∑ s : Fin p, Real.pi * |t s| / 2) ≤
      Real.exp (-∑ s : Fin p, η s * |t s|) *
        (Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) *
          Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) *
          ∏ s : Fin p, Real.exp (-(δ s / 3) * |t s|)) := by
    refine (Real.exp_le_exp.mpr hexp_core).trans (le_of_eq ?_)
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsum3 : ∑ s : Fin p, (-(δ s / 3) * |t s|) = -∑ s : Fin p, (δ s / 3) * |t s| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hsum_δ : (∑ s : Fin p, (δ s / 3) * |t s|) * 3 = ∑ s : Fin p, δ s * |t s| := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsum3]; linarith
  have hprod_coeff_nn : 0 ≤ (c₂A / c₁C) * (∏ s : Fin p, c₂s s) *
      ((1 + |B|) ^ (A - 1 / 2) * (1 + |D|) ^ (-(C - 1 / 2)) *
        (∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2))) :=
    mul_nonneg (mul_nonneg (div_pos hc₂A hc₁C).le (Finset.prod_nonneg fun s _ ↦ (hc₂s_pos s).le))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg B]) _)
        (Real.rpow_nonneg (by linarith [abs_nonneg D]) _))
        (Finset.prod_nonneg fun s _ ↦ Real.rpow_nonneg (by positivity) _))
  have hprod_merge : (∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2)) *
      (∏ s : Fin p, Real.exp (-(δ s / 3) * |t s|)) =
      ∏ s : Fin p, ((1 + |t s|) ^ (a s - 1 / 2) * Real.exp (-(δ s / 3) * |t s|)) :=
    (Finset.prod_mul_distrib).symm
  calc ‖(α : ℂ) / (n : ℂ)‖ *
        (‖Complex.Gamma ((A : ℂ) + (B : ℂ) * Complex.I)‖ *
          (∏ s : Fin p, ‖Complex.Gamma (u s)‖) /
          ‖Complex.Gamma ((C : ℂ) + (D : ℂ) * Complex.I)‖)
      ≤ (α / (n : ℝ)) * ((c₂A / c₁C) * (∏ s : Fin p, c₂s s) *
          ((1 + |B|) ^ (A - 1 / 2) * (1 + |D|) ^ (-(C - 1 / 2)) *
            (∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2))) *
          (Real.exp (-∑ s : Fin p, η s * |t s|) *
            (Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) *
              Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) *
              ∏ s : Fin p, Real.exp (-(δ s / 3) * |t s|)))) := by
        rw [hpre]
        refine mul_le_mul_of_nonneg_left (hdiv_bd.trans ?_) (div_pos hα hn_pos).le
        exact mul_le_mul_of_nonneg_left hexp_le hprod_coeff_nn
    _ = (α / (n : ℝ)) * (c₂A / c₁C) * (∏ s : Fin p, c₂s s) *
          ((1 + |B|) ^ (A - 1 / 2) * Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|)) *
          ((1 + |D|) ^ (-(C - 1 / 2)) * Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|)) *
          ((∏ s : Fin p, (1 + |t s|) ^ (a s - 1 / 2)) *
            (∏ s : Fin p, Real.exp (-(δ s / 3) * |t s|))) *
          Real.exp (-∑ s : Fin p, η s * |t s|) := by ring
    _ = (α / (n : ℝ)) * (c₂A / c₁C) * (∏ s : Fin p, c₂s s) *
          ((1 + |B|) ^ (A - 1 / 2) * Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|)) *
          ((1 + |D|) ^ (-(C - 1 / 2)) * Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|)) *
          (∏ s : Fin p, ((1 + |t s|) ^ (a s - 1 / 2) * Real.exp (-(δ s / 3) * |t s|))) *
          Real.exp (-∑ s : Fin p, η s * |t s|) := by rw [hprod_merge]
    _ ≤ M * Real.exp (-∑ s : Fin p, η s * |t s|) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 := hKA t
        have h2 := hKC t
        have h3 : ∏ s : Fin p, ((1 + |t s|) ^ (a s - 1 / 2) * Real.exp (-(δ s / 3) * |t s|)) ≤
            ∏ s : Fin p, Ks s :=
          Finset.prod_le_prod₀ (fun s _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Real.exp_pos _).le) fun s _ ↦ hKs s (t s)
        have hconst_pos : 0 ≤ (α / (n : ℝ)) * (c₂A / c₁C) * (∏ s : Fin p, c₂s s) :=
          mul_nonneg (mul_nonneg (div_pos hα hn_pos).le (div_pos hc₂A hc₁C).le)
            (Finset.prod_nonneg fun s _ ↦ (hc₂s_pos s).le)
        have hA_nn : 0 ≤ (1 + |B|) ^ (A - 1 / 2) * Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) :=
          mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg B]) _) (Real.exp_pos _).le
        have hC_nn : 0 ≤ (1 + |D|) ^ (-(C - 1 / 2)) * Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|) :=
          mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg D]) _) (Real.exp_pos _).le
        have hP_nn : 0 ≤ ∏ s : Fin p,
            ((1 + |t s|) ^ (a s - 1 / 2) * Real.exp (-(δ s / 3) * |t s|)) :=
          Finset.prod_nonneg fun s _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
        dsimp only [M]
        calc (α / (n : ℝ)) * (c₂A / c₁C) * (∏ s : Fin p, c₂s s) *
              ((1 + |B|) ^ (A - 1 / 2) * Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|)) *
              ((1 + |D|) ^ (-(C - 1 / 2)) * Real.exp (-∑ s : Fin p, (δ s / 3) * |t s|)) *
              (∏ s : Fin p, ((1 + |t s|) ^ (a s - 1 / 2) * Real.exp (-(δ s / 3) * |t s|)))
            ≤ (α / (n : ℝ)) * (c₂A / c₁C) * (∏ s : Fin p, c₂s s) * KA * KC *
                (∏ s : Fin p, Ks s) := by
              refine mul_le_mul ?_ h3 hP_nn
                (mul_nonneg (mul_nonneg hconst_pos hKA0) hKC0)
              refine mul_le_mul ?_ h2 hC_nn (mul_nonneg hconst_pos hKA0)
              exact mul_le_mul_of_nonneg_left h1 hconst_pos

/-- Vertical integrability of `mellinGammaKernel α n nSeq` along `a + i ℝ^p`. -/
theorem mvVerticalIntegrable_mellinGammaKernel {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} {a : Fin p → ℝ}
    (ha : ∀ s, 0 < a s) (hαa : 0 < α - ∑ s : Fin p, (nSeq s : ℝ) * a s) :
    MvVerticalIntegrable (mellinGammaKernel α n nSeq) a :=
  mvVerticalIntegrable_of_exp_decay (mellinSectorAngle_pos hPos hLt)
    (continuous_mellinGammaKernel_vertical hp hLt ha hαa).aestronglyMeasurable
    (exists_exp_decay_mellinGammaKernel hp hPos hLt ha hαa)

end SectorAndDecay

section Equation5

/-- On `posOrthant p` (`1 ≤ p`, `0 < n_s < n`, `0 < a_s`, `0 < α - ∑ s, n_s a_s`),
`mvMellinInv a (mellinGammaKernel α n nSeq) x` equals
`((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ)`. -/
theorem mvMellinInv_mellinGammaKernel_eq {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} {a : Fin p → ℝ}
    (ha : ∀ s, 0 < a s) (hαa : 0 < α - ∑ s : Fin p, (nSeq s : ℝ) * a s)
    {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    mvMellinInv a (mellinGammaKernel α n nSeq) x =
      ((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ) := by
  have hn : n ≠ 0 := Nat.ne_zero_of_lt (hLt ⟨0, hp⟩)
  have hu0 : 0 < (mellinAuxU α n nSeq (fun s ↦ (a s : ℂ))).re :=
    mellinAuxU_re_pos hn hαa
  have hconv : MvMellinConvergent (fun y ↦ ((mellinPrincipalSolution n nSeq y ^ α : ℝ) : ℂ))
      (fun s ↦ (a s : ℂ)) :=
    (hasMvMellin_iff.mp
      (hasMvMellin_mellinPrincipalSolution_rpow hp hPos hLt (by simpa using ha) hu0)).1
  have hu0_vert : ∀ t : Fin p → ℝ,
      0 < (mellinAuxU α n nSeq (fun s ↦ (a s : ℂ) + (t s : ℂ) * Complex.I)).re := fun t ↦ by
    obtain ⟨h1, _⟩ := mellinGammaKernel_vertical_re_im (n := n) (nSeq := nSeq) α a t
    obtain ⟨h2, _⟩ := mellinGammaKernel_vertical_re_im (n := n) (nSeq := nSeq) α a 0
    have hu_z : (fun s : Fin p ↦ (a s : ℂ) + ((0 : Fin p → ℝ) s : ℂ) * Complex.I) =
        fun s ↦ (a s : ℂ) := by ext s; simp
    rw [hu_z] at h2
    have hre : (mellinAuxU α n nSeq (fun s ↦ (a s : ℂ) + (t s : ℂ) * Complex.I)).re =
        (mellinAuxU α n nSeq (fun s ↦ (a s : ℂ))).re := by
      rw [h1, h2]; simp
    rw [hre]; exact hu0
  have hvi : MvVerticalIntegrable
      (mvMellin (fun y ↦ ((mellinPrincipalSolution n nSeq y ^ α : ℝ) : ℂ))) a := by
    rw [mvVerticalIntegrable_iff]
    have hvi0 := (mvVerticalIntegrable_iff.mp
      (mvVerticalIntegrable_mellinGammaKernel hp hPos hLt ha hαa))
    exact hvi0.congr (.of_forall fun t ↦ (mvMellin_mellinPrincipalSolution_rpow
      hp hPos hLt (by simpa using ha) (hu0_vert t)).symm)
  have hcont : ContinuousAt (fun y : Fin p → ℝ ↦ ((mellinPrincipalSolution n nSeq y ^ α : ℝ) : ℂ))
      x := by
    have hsm := contDiffOn_mellinPrincipalSolution_posOrthant hp hPos hLt
    have hnhds : (Set.pi Set.univ fun _ : Fin p ↦ Set.Ioi (0 : ℝ)) ∈ 𝓝 x := by
      rw [← posOrthant_def]; exact (isOpen_posOrthant p).mem_nhds hx
    have hcont_Z : ContinuousAt (mellinPrincipalSolution n nSeq) x :=
      hsm.continuousOn.continuousAt hnhds
    have hcont_rpow : ContinuousAt (fun y : ℝ ↦ y ^ α) (mellinPrincipalSolution n nSeq x) :=
      Real.continuousAt_rpow_const _ _ (Or.inl (mellinPrincipalSolution_pos n nSeq x).ne')
    exact Complex.continuous_ofReal.continuousAt.comp (hcont_rpow.comp hcont_Z)
  have hinv := mvMellinInv_mvMellin_eq a (fun y ↦ ((mellinPrincipalSolution n nSeq y ^ α : ℝ) : ℂ))
    hx hconv hvi hcont
  rw [← hinv, mvMellinInv_apply, mvMellinInv_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [mvMellin_mellinPrincipalSolution_rpow hp hPos hLt (by simpa using ha) (hu0_vert t)]

/-- Contour-prefactor representation of `((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ)` on
`posOrthant p` with prefactor `((2 * π * I) ^ p)⁻¹`. -/
theorem mellinPrincipalSolution_rpow_eq_contour_prefactor {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} {a : Fin p → ℝ}
    (ha : ∀ s, 0 < a s) (hαa : 0 < α - ∑ s : Fin p, (nSeq s : ℝ) * a s)
    {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    ((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ) =
      ((2 * Real.pi * Complex.I) ^ p)⁻¹ *
        ∫ t : Fin p → ℝ,
          mellinGammaKernel α n nSeq (fun s ↦ (a s : ℂ) + (t s : ℂ) * Complex.I) *
            (∏ s : Fin p, (x s : ℂ) ^ (-((a s : ℂ) + (t s : ℂ) * Complex.I))) *
            Complex.I ^ p := by
  rw [← mvMellinInv_mellinGammaKernel_eq hp hPos hLt ha hαa hx,
    mvMellinInv_eq_contour_prefactor]

/-- `holomorphicMvMellinInv a (mellinGammaKernel α n nSeq)` is jointly complex analytic
(`AnalyticOnNhd ℂ`) on `mellinComplexSector n nSeq`. -/
theorem analyticOnNhd_holomorphicMvMellinInv_mellinGammaKernel {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} {a : Fin p → ℝ}
    (ha : ∀ s, 0 < a s) (hαa : 0 < α - ∑ s : Fin p, (nSeq s : ℝ) * a s) :
    AnalyticOnNhd ℂ (holomorphicMvMellinInv a (mellinGammaKernel α n nSeq))
      (mellinComplexSector n nSeq) :=
  analyticOnNhd_holomorphicMvMellinInv_of_exp_decay
    (fun s ↦ (mellinSectorAngle_lt_pi_div_two hPos hLt s).le.trans (half_le_self Real.pi_pos.le))
    (continuous_mellinGammaKernel_vertical hp hLt ha hαa).aestronglyMeasurable
    (exists_exp_decay_mellinGammaKernel hp hPos hLt ha hαa)

/-- `holomorphicMvMellinInv a (mellinGammaKernel α n nSeq)` is `DifferentiableOn ℂ` on
`mellinComplexSector n nSeq`. -/
theorem differentiableOn_holomorphicMvMellinInv_mellinGammaKernel {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} {a : Fin p → ℝ}
    (ha : ∀ s, 0 < a s) (hαa : 0 < α - ∑ s : Fin p, (nSeq s : ℝ) * a s) :
    DifferentiableOn ℂ (holomorphicMvMellinInv a (mellinGammaKernel α n nSeq))
      (mellinComplexSector n nSeq) :=
  (analyticOnNhd_holomorphicMvMellinInv_mellinGammaKernel
    hp hPos hLt ha hαa).differentiableOn

/-- On `posOrthant p`, `holomorphicMvMellinInv a (mellinGammaKernel α n nSeq)` evaluates to
`((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ)`. -/
theorem holomorphicMvMellinInv_mellinGammaKernel_ofReal_eq {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {α : ℝ} {a : Fin p → ℝ}
    (ha : ∀ s, 0 < a s) (hαa : 0 < α - ∑ s : Fin p, (nSeq s : ℝ) * a s)
    {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    holomorphicMvMellinInv a (mellinGammaKernel α n nSeq) (fun s ↦ (x s : ℂ)) =
      ((mellinPrincipalSolution n nSeq x ^ α : ℝ) : ℂ) := by
  rw [holomorphicMvMellinInv_ofReal_eq_mvMellinInv a (mellinGammaKernel α n nSeq) hx]
  exact mvMellinInv_mellinGammaKernel_eq hp hPos hLt ha hαa hx

private lemma isPreconnected_sector1D {θ : ℝ} (hθ : 0 < θ) (hθ_le : θ ≤ Real.pi / 2) :
    IsPreconnected {w : ℂ | w ≠ 0 ∧ |w.arg| < θ} := by
  let B : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo (-θ) θ
  have hB_pc : IsPreconnected B :=
    ((convex_univ.isPathConnected Set.univ_nonempty).prod
      ((convex_Ioo (-θ) θ).isPathConnected ⟨0, by linarith, hθ⟩)).isConnected.isPreconnected
  let φ : ℝ × ℝ → ℂ := fun p ↦ (Real.exp p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have himg : φ '' B = {w : ℂ | w ≠ 0 ∧ |w.arg| < θ} := by
    ext w
    simp only [mem_image, mem_prod, mem_univ, true_and, mem_Ioo, B, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨r, t⟩, ⟨ht1, ht2⟩, rfl⟩
      have hexp_pos : 0 < Real.exp r := Real.exp_pos r
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne') (Complex.exp_ne_zero _), ?_⟩
      rw [Complex.arg_real_mul _ hexp_pos, Complex.arg_exp_mul_I]
      have ht_mem : t ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [(toIocMod_eq_self Real.two_pi_pos).mpr ht_mem, abs_lt]
      exact ⟨ht1, ht2⟩
    · rintro ⟨hw0, hw_arg⟩
      refine ⟨(Real.log ‖w‖, w.arg), abs_lt.mp hw_arg, ?_⟩
      dsimp only [φ]
      rw [Real.exp_log (norm_pos_iff.mpr hw0), Complex.norm_mul_exp_arg_mul_I]
  rw [← himg]
  exact hB_pc.image φ (by fun_prop : Continuous φ).continuousOn

/-- For `α = 1`, `holomorphicMvMellinInv a (mellinGammaKernel 1 n nSeq) z` satisfies
`mellinReducedPoly n nSeq z _ = 0` at every `z ∈ mellinComplexSector n nSeq`. -/
theorem mellinReducedPoly_holomorphicMvMellinInv_eq_zero {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {a : Fin p → ℝ}
    (ha : ∀ s, 0 < a s) (hαa : 0 < 1 - ∑ s : Fin p, (nSeq s : ℝ) * a s)
    {z : Fin p → ℂ} (hz : z ∈ mellinComplexSector n nSeq) :
    mellinReducedPoly n nSeq z
        (holomorphicMvMellinInv a (mellinGammaKernel 1 n nSeq) z) = 0 := by
  let Z : (Fin p → ℂ) → ℂ := holomorphicMvMellinInv a (mellinGammaKernel 1 n nSeq)
  let Φ : (Fin p → ℂ) → ℂ := fun ζ ↦ mellinReducedPoly n nSeq ζ (Z ζ)
  have hZ_an : AnalyticOnNhd ℂ Z (mellinComplexSector n nSeq) :=
    analyticOnNhd_holomorphicMvMellinInv_mellinGammaKernel hp hPos hLt ha hαa
  have hΦ_an : AnalyticOnNhd ℂ Φ (mellinComplexSector n nSeq) := fun ζ hζ ↦ by
    have hZζ := hZ_an ζ hζ
    have hcoord : ∀ i : Fin p, AnalyticAt ℂ (fun ξ : Fin p → ℂ ↦ ξ i) ζ := fun i ↦
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) i).analyticAt ζ
    have hsum : AnalyticAt ℂ
        (fun ξ : Fin p → ℂ ↦ ∑ i : Fin p, ξ i * Z ξ ^ nSeq i) ζ :=
      Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (hcoord i).mul (hZζ.pow (nSeq i))
    exact ((hZζ.pow n).add hsum).sub analyticAt_const
  have hbase : ∀ x : Fin p → ℝ, x ∈ posOrthant p → Φ (fun s ↦ (x s : ℂ)) = 0 := by
    intro x hx
    dsimp only [Φ, Z]
    rw [holomorphicMvMellinInv_mellinGammaKernel_ofReal_eq hp hPos hLt ha hαa hx,
      Real.rpow_one, mellinReducedPoly_ofReal]
    have hsol := (isMellinPrincipalSolution_mellinPrincipalSolution hp hPos hLt).2.1 x
      (posOrthant_subset_Ici p hx)
    rw [hsol, Complex.ofReal_zero]
  have hind : ∀ k : ℕ, k ≤ p → ∀ ζ : Fin p → ℂ, ζ ∈ mellinComplexSector n nSeq →
      (∀ i : Fin p, k ≤ i.1 → ∃ t : ℝ, 0 < t ∧ ζ i = (t : ℂ)) → Φ ζ = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ ζ _ hreal
      choose t ht_pos ht_eq using fun i : Fin p ↦ hreal i (Nat.zero_le _)
      have hζ_eq : ζ = fun i ↦ (t i : ℂ) := funext ht_eq
      rw [hζ_eq]
      exact hbase t (mem_posOrthant_iff.mpr ht_pos)
    | succ k ih =>
      intro hk_le ζ hζ hreal
      let i : Fin p := ⟨k, hk_le⟩
      let S₁ : Set ℂ := {w : ℂ | w ≠ 0 ∧ |w.arg| < mellinSectorAngle n nSeq i}
      let g : ℂ → ℂ := fun w ↦ Φ (Function.update ζ i w)
      have hg_an : AnalyticOnNhd ℂ g S₁ := fun w hw ↦ by
        have hupd_mem : Function.update ζ i w ∈ mellinComplexSector n nSeq := fun s ↦ by
          by_cases hsi : s = i
          · subst hsi; rw [Function.update_self]; exact hw
          · rw [Function.update_of_ne hsi]; exact hζ s
        have hupd_an : AnalyticAt ℂ (Function.update ζ i) w := by
          rw [analyticAt_pi_iff]
          intro s
          by_cases hsi : s = i
          · subst hsi
            have heq : (fun w' : ℂ ↦ Function.update ζ i w' i) = id := by ext; simp
            rw [heq]; exact analyticAt_id
          · have heq : (fun w' : ℂ ↦ Function.update ζ i w' s) = fun _ ↦ ζ s := by
              ext; simp [Function.update_of_ne hsi]
            rw [heq]; exact analyticAt_const
        exact (hΦ_an (Function.update ζ i w) hupd_mem).comp hupd_an
      have hg_pos : ∀ t : ℝ, 0 < t → g (t : ℂ) = 0 := fun t ht ↦ by
        refine ih (Nat.le_of_succ_le hk_le) (Function.update ζ i (t : ℂ))
          (fun s ↦ ?_) (fun j hj ↦ ?_)
        · by_cases hsi : s = i
          · subst hsi
            rw [Function.update_self]
            refine ⟨Complex.ofReal_ne_zero.mpr ht.ne', ?_⟩
            rw [Complex.arg_ofReal_of_nonneg ht.le, abs_zero]
            exact mellinSectorAngle_pos hPos hLt i
          · rw [Function.update_of_ne hsi]; exact hζ s
        · rcases eq_or_lt_of_le hj with hjk | hjk
          · have hji : j = i := Fin.ext hjk.symm
            subst hji; exact ⟨t, ht, by simp⟩
          · obtain ⟨s, hs_pos, hs_eq⟩ := hreal j hjk
            refine ⟨s, hs_pos, ?_⟩
            have hji : j ≠ i := fun h ↦ by
              have hv : j.1 = k := congrArg Fin.val h
              omega
            rw [Function.update_of_ne hji, hs_eq]
      have h1_mem : (1 : ℂ) ∈ S₁ := ⟨one_ne_zero, by
        simpa using mellinSectorAngle_pos hPos hLt i⟩
      have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), g w = 0 := by
        rw [Filter.frequently_iff]
        intro U hU
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
        rcases hU with ⟨V, hV_nhds, hV_sub⟩
        rcases Metric.mem_nhds_iff.mp hV_nhds with ⟨ε, hε_pos, hε_ball⟩
        have hδ_pos : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε_pos) (by norm_num)
        let t : ℝ := 1 + min (ε / 2) (1 / 2)
        have ht_pos : 0 < t := by dsimp only [t]; linarith
        have ht_ne1 : (t : ℂ) ≠ 1 := by
          intro h
          have hre := congrArg Complex.re h
          simp only [Complex.ofReal_re, Complex.one_re, t] at hre
          linarith
        have ht_ball : (t : ℂ) ∈ Metric.ball (1 : ℂ) ε := by
          have ht_sub : t - 1 = min (ε / 2) (1 / 2) := by dsimp only [t]; ring
          rw [Metric.mem_ball, dist_eq_norm,
            show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (ht_sub ▸ hδ_pos.le), ht_sub]
          have hle : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
          linarith
        exact ⟨(t : ℂ), hV_sub ⟨hε_ball ht_ball, ht_ne1⟩, hg_pos t ht_pos⟩
      have hS₁_pc : IsPreconnected S₁ :=
        isPreconnected_sector1D (mellinSectorAngle_pos hPos hLt i)
          (mellinSectorAngle_lt_pi_div_two hPos hLt i).le
      have hzi_eq :=
        hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hS₁_pc h1_mem hfreq (hζ i)
      simpa [g, Function.update_eq_self] using hzi_eq
  exact hind p le_rfl z hz fun i hi ↦ absurd i.isLt (not_lt.mpr hi)

end Equation5

end Papers.arxiv_2110_00281
