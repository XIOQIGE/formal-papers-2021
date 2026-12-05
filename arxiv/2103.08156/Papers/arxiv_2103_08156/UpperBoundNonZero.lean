/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, Katsuaki Morisawa,
   Hiroyuki Takamura, "The lifespan of classical solutions of semilinear wave equations with
   spatial weights and compactly supported data in one space dimension", arXiv:2103.08156,
   https://arxiv.org/abs/2103.08156, DOI: https://doi.org/10.1016/j.jde.2021.10.062. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08156.Defs
public import Papers.arxiv_2103_08156.WeightedScales

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2103_08156.NullLowerBounds

/-!
# Upper Bounds on Lifespan for Nonzero Total Initial Velocity

Finite-time blow-up and sharp lifespan upper bounds for classical `C²` solutions of the 1D
weighted semilinear wave Cauchy problem
`(∂_t² - ∂_x²) u(t, x) = |u(t, x)| ^ p / (1 + x ^ 2) ^ ((1 + a) / 2)` on `[0, T) × ℝ` with
compactly supported initial data `(ε * f, ε * g)` satisfying `0 < ∫ x, g x` (`p > 1`, `a ∈ ℝ`).

Using the fundamental null-coordinate lower bound `classicalSol_ge_nullIntegral_add_initialStrip`
and superlinear power-recurrence iteration (`Real.false_of_superlinear_geomAffineSeq_bound`), we
establish the three regime-specific blow-up theorems (`0 < a`, `a = 0`, and all `a < 0` including
`a < -1`) together with the unified upper lifespan theorem.

## Main declarations

* `Papers.arxiv_2103_08156.not_exists_classicalSol_upperBound_nonZero_pos`
* `Papers.arxiv_2103_08156.not_exists_classicalSol_upperBound_nonZero_zero`
* `Papers.arxiv_2103_08156.not_exists_classicalSol_upperBound_nonZero_neg`
* `Papers.arxiv_2103_08156.not_exists_classicalSol_upperBound_nonZero`

## Source correspondence

* `main.tex`:
  - Section 2 (``, ``,
    ``): `not_exists_classicalSol_upperBound_nonZero`.
  - Section 4.1 (``, ``, ``, ``,
    ``, ``): `not_exists_classicalSol_upperBound_nonZero_pos`,
    `not_exists_classicalSol_upperBound_nonZero_zero`,
    `not_exists_classicalSol_upperBound_nonZero_neg`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_08156

open MeasureTheory Set intervalIntegral

/-! ### Shared null-coordinate iteration and integral helpers -/

private lemma false_of_spatial_propagation {p C₁ M₀ : ℝ} {Ω : Set (ℝ × ℝ)} {D : ℝ × ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hC₁ : 0 < C₁) (hM₀ : 0 < M₀)
    (hbase : ∀ z ∈ Ω, M₀ ≤ u z.1 z.2)
    (hstep : ∀ q m : ℝ, 0 ≤ q → 0 < m → (∀ z ∈ Ω, m * D z ^ q ≤ u z.1 z.2) →
      ∀ z ∈ Ω, (C₁ * m ^ p / (p * q + 1) ^ 2) * D z ^ (p * q + 1) ≤ u z.1 z.2)
    {t₀ x₀ : ℝ} (hz₀ : (t₀, x₀) ∈ Ω) (hD₀ : 0 < D (t₀, x₀))
    (hlarge : Real.exp (2 * p / (p - 1) * Real.log p) <
      ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * D (t₀, x₀)) : False := by
  refine Real.false_of_superlinear_geomAffineSeq_bound
    (P := fun a b m ↦ a = b ∧ ∀ z ∈ Ω, m * D z ^ a ≤ u z.1 z.2)
    (u := u t₀ x₀) hp (Or.inl rfl) hC₁ hM₀ hD₀ zero_lt_one ?_ ?_ ?_ ?_
  · exact ⟨rfl, fun z hz ↦ by simpa using hbase z hz⟩
  · rintro q _ m hq _ hm ⟨rfl, hP⟩
    exact ⟨rfl, by simpa [sq] using hstep q m hq hm hP⟩
  · rintro q _ m ⟨_, hP⟩
    simpa using hP (t₀, x₀) hz₀
  · simpa using hlarge

private lemma nullStrip_nonneg (p a : ℝ) {R T t x : ℝ} (u : ℝ → ℝ → ℝ)
    (htx : (t, x) ∈ upperInteriorDomain R T) (hR : 1 ≤ R) :
    0 ≤ ∫ β in (0 : ℝ)..R, ∫ α in β..(t + x),
      |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := by
  rw [mem_upperInteriorDomain_iff] at htx
  refine intervalIntegral.integral_nonneg (by linarith) fun β hβ ↦ ?_
  refine intervalIntegral.integral_nonneg (by linarith [hβ.2, htx.2.1, htx.2.2]) fun α hα ↦ ?_
  exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    (Real.rpow_pos_of_pos (by linarith [hα.1]) _).le

private lemma nullWake_nonneg (p a : ℝ) {R T t x : ℝ} (u : ℝ → ℝ → ℝ)
    (htx : (t, x) ∈ upperInteriorDomain R T) :
    0 ≤ ∫ β in R..(t - x), ∫ α in β..(t + x),
      |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := by
  have htx' := mem_upperInteriorDomain_iff.mp htx
  refine intervalIntegral.integral_nonneg htx'.2.2.le fun β hβ ↦ ?_
  refine intervalIntegral.integral_nonneg (by linarith [hβ.2, htx'.2.1]) fun α hα ↦ ?_
  exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    (Real.rpow_pos_of_pos (by linarith [hα.1]) _).le

private lemma classicalSol_ge_const_of_mem_upperInterior {p a ε R : ℝ} (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeightedWaveClassicalSol p a ε f g T u) {t x : ℝ}
    (htx : (t, x) ∈ upperInteriorDomain R T) :
    ((1 / 2 : ℝ) * ∫ y : ℝ, g y) * ε ≤ u t x := by
  have hframe := classicalSol_ge_nullIntegral_add_initialStrip hR hf_cont hf_supp hg_supp hu htx
  have h1 := mul_nonneg (nullLowerConst_pos a).le (nullStrip_nonneg p a u htx hR)
  have h2 := mul_nonneg (nullLowerConst_pos a).le (nullWake_nonneg p a u htx)
  linarith

private lemma nullLowerConst_mul_integral_le_of_mem_upperInterior {p a ε R : ℝ} (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) (hg_pos : 0 < ∫ x : ℝ, g x) {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) (hε : 0 < ε) {t x : ℝ}
    (htx : (t, x) ∈ upperInteriorDomain R T) :
    nullLowerConst a * (∫ β in R..(t - x), ∫ α in β..(t + x),
      |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a)) ≤ u t x := by
  have hframe := classicalSol_ge_nullIntegral_add_initialStrip hR hf_cont hf_supp hg_supp hu htx
  have h1 := mul_nonneg (nullLowerConst_pos a).le (nullStrip_nonneg p a u htx hR)
  have h0 : 0 ≤ (ε / 2) * (∫ y : ℝ, g y) := mul_nonneg (by positivity) hg_pos.le
  linarith

private lemma mem_upperInteriorDomain_nullCoords {R T t x β γ α : ℝ} (hR : 1 ≤ R)
    (htx : (t, x) ∈ upperInteriorDomain R T) (hβ : β ∈ Ioo R (t - x))
    (hγ : γ ≤ t + x) (hα : α ∈ Ioo β γ) :
    ((α + β) / 2, (α - β) / 2) ∈ upperInteriorDomain R T := by
  rw [mem_upperInteriorDomain_iff] at htx ⊢
  refine ⟨⟨by linarith [hβ.1, hα.1], by linarith [hβ.2, hα.2, hγ, htx.1.2]⟩,
    by linarith [hα.1], by ring_nf; exact hβ.1⟩

private lemma rpow_le_abs_rpow_of_le {b v p : ℝ} (hb : 0 ≤ b) (hbv : b ≤ v) (hp : 0 ≤ p) :
    b ^ p ≤ |v| ^ p :=
  Real.rpow_le_rpow hb (hbv.trans (le_abs_self v)) hp

private lemma intervalIntegral_sub_div_two_rpow (β γ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable (fun α ↦ ((α - β) / 2) ^ r) volume β γ ∧
      ∫ α in β..γ, ((α - β) / 2) ^ r = 2 / (r + 1) * ((γ - β) / 2) ^ (r + 1) := by
  refine ⟨((Real.continuous_rpow_const hr).comp
    ((continuous_id.sub continuous_const).div_const 2)).intervalIntegrable β γ, ?_⟩
  rw [intervalIntegral.integral_comp_sub_right (fun z ↦ (z / 2) ^ r) β, sub_self,
    intervalIntegral.integral_comp_div (fun w ↦ w ^ r) (by norm_num : (2 : ℝ) ≠ 0),
    zero_div, smul_eq_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]
  ring

private lemma outer_integral_rpow_sub_le {p a ε R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) (hg_pos : 0 < ∫ x : ℝ, g x) {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) (hε : 0 < ε)
    {t x c q : ℝ} (htx : (t, x) ∈ upperInteriorDomain R T) (hp : 1 < p) (hq : 0 ≤ q)
    (hinner : ∀ β ∈ Ioo R (t - x), c * (β - R) ^ (p * q) ≤ ∫ α in β..(t + x),
      |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a)) :
    nullLowerConst a * (c / (p * q + 1)) * (t - x - R) ^ (p * q + 1) ≤ u t x := by
  have htx' := mem_upperInteriorDomain_iff.mp htx
  have hpq : 0 ≤ p * q := mul_nonneg (by linarith) hq
  have hint_lhs : IntervalIntegrable (fun β ↦ c * (β - R) ^ (p * q)) volume R (t - x) :=
    (continuous_const.mul ((Real.continuous_rpow_const hpq).comp
      (continuous_id.sub continuous_const))).intervalIntegrable R (t - x)
  have hint_rhs := hu.intervalIntegrable_nullIntegrand_outer htx ⟨by linarith, htx'.2.2.le⟩
    ⟨by linarith, le_rfl⟩
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo htx'.2.2.le hint_lhs hint_rhs hinner
  have heval : ∫ β in R..(t - x), c * (β - R) ^ (p * q) =
      (c / (p * q + 1)) * (t - x - R) ^ (p * q + 1) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun z ↦ z ^ (p * q)) R, sub_self,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : p * q + 1 ≠ 0),
      sub_zero]
    ring
  rw [heval] at hmono
  have hle := nullLowerConst_mul_integral_le_of_mem_upperInterior hR hf_cont hf_supp hg_supp hg_pos
    hu hε htx
  have hmul := mul_le_mul_of_nonneg_left hmono (nullLowerConst_pos a).le
  linarith

private lemma le_mul_rpow_neg_of_le {A B μ ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hμ : 0 < μ)
    (hε : 0 < ε) (hle : ε ≤ (A / B) ^ (1 / μ)) : B ≤ A * ε ^ (-μ) := by
  have hε_pow : ε ^ μ ≤ A / B := by
    refine (Real.rpow_le_rpow hε.le hle hμ.le).trans_eq ?_
    rw [← Real.rpow_mul (div_pos hA hB).le, one_div_mul_cancel hμ.ne', Real.rpow_one]
  rw [Real.rpow_neg hε.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε μ)]
  have hmul := mul_le_mul_of_nonneg_left hε_pow hB.le
  rwa [mul_div_cancel₀ _ hB.ne'] at hmul

private lemma rpow_mul_rpow_neg {ε r : ℝ} (hε : 0 < ε) : ε ^ r * ε ^ (-r) = 1 := by
  rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]

/-! ### Case 1: `0 < a` -/

private lemma boundedInterior_step_pos {p a ε R : ℝ} (hp : 1 < p) (ha : 0 < a) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) (hg_pos : 0 < ∫ x : ℝ, g x) {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) (hε : 0 < ε)
    {q m : ℝ} (hq : 0 ≤ q) (hm : 0 < m)
    (hle : ∀ z ∈ boundedInteriorDomain R T, m * ((z.1 - z.2 - R) * z.2) ^ q ≤ u z.1 z.2) :
    ∀ z ∈ boundedInteriorDomain R T,
      ((2 * nullLowerConst a / (1 + R) ^ (1 + a)) * m ^ p / (p * q + 1) ^ 2) *
        ((z.1 - z.2 - R) * z.2) ^ (p * q + 1) ≤ u z.1 z.2 := by
  rintro ⟨t, x⟩ hz
  rw [mem_boundedInteriorDomain_iff] at hz
  have htx := hz.1
  have htx' := mem_upperInteriorDomain_iff.mp htx
  have hxR : x ≤ R := hz.2
  have hpq : 0 ≤ p * q := mul_nonneg (by linarith) hq
  have h1R : 0 < (1 + R) ^ (1 + a) := Real.rpow_pos_of_pos (by linarith) _
  have hinner : ∀ β ∈ Ioo R (t - x),
      ((2 * m ^ p / ((1 + R) ^ (1 + a) * (p * q + 1))) * x ^ (p * q + 1)) * (β - R) ^ (p * q) ≤
        ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := by
    intro β hβ
    have hβ_Icc : β ∈ Icc 0 (t - x) := ⟨by linarith [hβ.1], hβ.2.le⟩
    have hγ_Icc : β + 2 * x ∈ Icc β (t + x) := ⟨by linarith [htx'.2.1], by linarith [hβ.2]⟩
    have hmono_right := hu.nullIntegral_inner_mono_right htx hβ_Icc hγ_Icc
    obtain ⟨hint_sub, heval_sub⟩ := intervalIntegral_sub_div_two_rpow β (β + 2 * x) hpq
    have hint_lhs : IntervalIntegrable
        (fun α ↦ (m ^ p * (β - R) ^ (p * q) / (1 + R) ^ (1 + a)) *
          ((α - β) / 2) ^ (p * q)) volume β (β + 2 * x) :=
      hint_sub.const_mul _
    have hint_rhs := hu.intervalIntegrable_nullIntegrand_inner htx hβ_Icc
      ⟨le_rfl, by linarith [hβ.2, htx'.2.1]⟩ hγ_Icc
    have hmono_in : (∫ α in β..(β + 2 * x),
        (m ^ p * (β - R) ^ (p * q) / (1 + R) ^ (1 + a)) * ((α - β) / 2) ^ (p * q)) ≤
        ∫ α in β..(β + 2 * x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith [htx'.2.1])
        hint_lhs hint_rhs fun α hα ↦ ?_
      have hmem_upper := mem_upperInteriorDomain_nullCoords hR htx hβ (by linarith [hβ.2]) hα
      have hmem_bdd : ((α + β) / 2, (α - β) / 2) ∈ boundedInteriorDomain R T :=
        mem_boundedInteriorDomain_iff.mpr ⟨hmem_upper, by linarith [hα.2]⟩
      have hu_ge := hle _ hmem_bdd
      rw [show (α + β) / 2 - (α - β) / 2 - R = β - R by ring] at hu_ge
      have hβR : 0 ≤ β - R := by linarith [hβ.1]
      have hy : 0 ≤ (α - β) / 2 := by linarith [hα.1]
      have hrpow_ge : (m * ((β - R) * ((α - β) / 2)) ^ q) ^ p ≤
          |u ((α + β) / 2) ((α - β) / 2)| ^ p :=
        rpow_le_abs_rpow_of_le (mul_nonneg hm.le (Real.rpow_nonneg (mul_nonneg hβR hy) q))
          hu_ge (by linarith)
      have hpow_eq : (m * ((β - R) * ((α - β) / 2)) ^ q) ^ p =
          m ^ p * (β - R) ^ (p * q) * ((α - β) / 2) ^ (p * q) := by
        rw [Real.mul_rpow hm.le (Real.rpow_nonneg (mul_nonneg hβR hy) q), Real.mul_rpow hβR hy,
          Real.mul_rpow (Real.rpow_nonneg hβR q) (Real.rpow_nonneg hy q),
          ← Real.rpow_mul hβR, ← Real.rpow_mul hy, mul_comm q p]
        ring
      have hden_le : (1 + (α - β) / 2) ^ (1 + a) ≤ (1 + R) ^ (1 + a) :=
        Real.rpow_le_rpow (by linarith) (by linarith [hα.2]) (by linarith)
      calc (m ^ p * (β - R) ^ (p * q) / (1 + R) ^ (1 + a)) * ((α - β) / 2) ^ (p * q)
          = (m ^ p * (β - R) ^ (p * q) * ((α - β) / 2) ^ (p * q)) / (1 + R) ^ (1 + a) := by
            ring
        _ ≤ |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + R) ^ (1 + a) :=
          div_le_div_of_nonneg_right (hpow_eq ▸ hrpow_ge) h1R.le
        _ ≤ |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)
            (Real.rpow_pos_of_pos (by linarith) _) hden_le
    rw [intervalIntegral.integral_const_mul, heval_sub,
      show β + 2 * x - β = 2 * x by ring, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      at hmono_in
    calc ((2 * m ^ p / ((1 + R) ^ (1 + a) * (p * q + 1))) * x ^ (p * q + 1)) * (β - R) ^ (p * q)
        = (m ^ p * (β - R) ^ (p * q) / (1 + R) ^ (1 + a)) *
            (2 / (p * q + 1) * x ^ (p * q + 1)) := by
          field_simp [h1R.ne', (by linarith : p * q + 1 ≠ 0)]
      _ ≤ ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) :=
        hmono_in.trans hmono_right
  have houter := outer_integral_rpow_sub_le hR hf_cont hf_supp hg_supp hg_pos hu hε htx hp hq hinner
  have hprod_pow : (t - x - R) ^ (p * q + 1) * x ^ (p * q + 1) =
      ((t - x - R) * x) ^ (p * q + 1) :=
    (Real.mul_rpow (by linarith [htx'.2.2]) htx'.2.1.le).symm
  refine le_trans (le_of_eq ?_) houter
  rw [← hprod_pow]
  field_simp [h1R.ne', (by linarith : p * q + 1 ≠ 0)]

/-- Finite-time blow-up and sharp lifespan upper bound `C * ε ^ (-(p - 1))` in the super-decaying
weight case `0 < a`. -/
theorem not_exists_classicalSol_upperBound_nonZero_pos {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 < a)
    {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x : ℝ, g x) :
    ∃ ε₃ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₃ → ∀ T, lifespanNonZeroBound p a C ε ≤ T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let C_g : ℝ := (1 / 2 : ℝ) * ∫ y : ℝ, g y
  have hC_g : 0 < C_g := mul_pos (by norm_num) hg_pos
  let C₁ : ℝ := 2 * nullLowerConst a / (1 + R) ^ (1 + a)
  have hC₁ : 0 < C₁ := div_pos (mul_pos two_pos (nullLowerConst_pos a))
    (Real.rpow_pos_of_pos (by linarith) _)
  let E_p : ℝ := Real.exp (2 * p / (p - 1) * Real.log p)
  let K₁ : ℝ := (p - 1) ^ 2 * C₁ * C_g ^ (p - 1)
  have hK₁ : 0 < K₁ := mul_pos (mul_pos (sq_pos_of_pos hp1) hC₁) (Real.rpow_pos_of_pos hC_g _)
  let C_crit : ℝ := 2 * E_p / (K₁ * R)
  have hC_crit : 0 < C_crit :=
    div_pos (mul_pos two_pos (Real.exp_pos _)) (mul_pos hK₁ (by linarith))
  let ε₃ : ℝ := ((3 / 2 : ℝ) * C_crit / (4 * R)) ^ (1 / (p - 1))
  refine ⟨ε₃, Real.rpow_pos_of_pos (div_pos (by positivity) (by linarith)) _, 2 * C_crit,
    by positivity, fun ε hε hε_le T hT ⟨u, hu⟩ ↦ ?_⟩
  let t₀ : ℝ := (3 / 2 : ℝ) * C_crit * ε ^ (-(p - 1))
  have ht₀_ge : 4 * R ≤ t₀ := le_mul_rpow_neg_of_le (by positivity) (by linarith) hp1 hε hε_le
  have ht₀_lt : t₀ < T := by
    have hlt : t₀ < (2 * C_crit) * ε ^ (-(p - 1)) := by
      dsimp only [t₀]
      have hpos := mul_pos hC_crit (Real.rpow_pos_of_pos hε (-(p - 1)))
      linarith
    rw [lifespanNonZeroBound_of_gt ha] at hT
    exact hlt.trans_le hT
  have hz₀ : (t₀, R) ∈ boundedInteriorDomain R T := by
    rw [mem_boundedInteriorDomain_iff, mem_upperInteriorDomain_iff]
    exact ⟨⟨⟨by linarith, ht₀_lt⟩, by linarith, by linarith⟩, le_rfl⟩
  have hD₀ : 0 < (t₀ - R - R) * R := mul_pos (by linarith) (by linarith)
  have hD₀_ge : (t₀ / 2) * R ≤ (t₀ - R - R) * R :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hlarge : E_p < ((p - 1) ^ 2 * C₁) * (C_g * ε) ^ (p - 1) * ((t₀ - R - R) * R) := by
    have hsplit : ((p - 1) ^ 2 * C₁) * (C_g * ε) ^ (p - 1) = K₁ * ε ^ (p - 1) := by
      dsimp only [K₁]; rw [Real.mul_rpow hC_g.le hε.le]; ring
    have heq : (K₁ * ε ^ (p - 1)) * ((t₀ / 2) * R) = (3 / 2 : ℝ) * E_p := by
      dsimp only [t₀, C_crit]
      calc (K₁ * ε ^ (p - 1)) * (((3 / 2 : ℝ) * (2 * E_p / (K₁ * R)) *
              ε ^ (-(p - 1)) / 2) * R)
          = (3 / 2 : ℝ) * (K₁ * R * (E_p / (K₁ * R))) * (ε ^ (p - 1) * ε ^ (-(p - 1))) := by ring
        _ = (3 / 2 : ℝ) * E_p := by
            rw [mul_div_cancel₀ _ (mul_pos hK₁ (by linarith)).ne', rpow_mul_rpow_neg hε, mul_one]
    have hle := mul_le_mul_of_nonneg_left hD₀_ge
      (mul_pos hK₁ (Real.rpow_pos_of_pos hε (p - 1))).le
    rw [hsplit]; linarith [Real.exp_pos (2 * p / (p - 1) * Real.log p)]
  exact false_of_spatial_propagation hp hC₁ (mul_pos hC_g hε)
    (fun z hz ↦ classicalSol_ge_const_of_mem_upperInterior hR hf_cont hf_supp hg_supp hu
      (mem_boundedInteriorDomain_iff.mp hz).1)
    (fun q m hq hm hle ↦ boundedInterior_step_pos hp ha hR hf_cont hf_supp hg_supp hg_pos hu hε
      hq hm hle)
    hz₀ hD₀ hlarge

/-! ### Case 2: `a = 0` -/

private lemma intervalIntegral_log_one_add_div_two {β γ r : ℝ} (hβγ : β ≤ γ) (hr : 0 ≤ r) :
    IntervalIntegrable (fun α ↦ (Real.log (1 + (α - β) / 2)) ^ r / (1 + (α - β) / 2))
        volume β γ ∧
      ∫ α in β..γ, (Real.log (1 + (α - β) / 2)) ^ r / (1 + (α - β) / 2) =
        (2 / (r + 1)) * (Real.log (1 + (γ - β) / 2)) ^ (r + 1) := by
  let F : ℝ → ℝ := fun α ↦ (2 / (r + 1)) * (Real.log (1 + (α - β) / 2)) ^ (r + 1)
  have hderiv : ∀ α ∈ uIcc β γ, HasDerivAt F
      ((Real.log (1 + (α - β) / 2)) ^ r / (1 + (α - β) / 2)) α := by
    intro α hα
    rw [uIcc_of_le hβγ] at hα
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + (x - β) / 2) (1 / 2 : ℝ) α := by
      simpa using ((hasDerivAt_id α).sub_const β).div_const 2 |>.const_add (1 : ℝ)
    have hpos : 0 < 1 + (α - β) / 2 := by linarith [hα.1]
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + (x - β) / 2))
        ((1 / 2 : ℝ) / (1 + (α - β) / 2)) α := (h1.log hpos.ne').congr_deriv (by ring)
    refine ((h2.rpow_const (p := r + 1) (Or.inr (by linarith))).const_mul (2 / (r + 1))).congr_deriv
      ?_
    rw [show r + 1 - 1 = r by ring]
    field_simp [(by linarith : r + 1 ≠ 0), hpos.ne']
  have hcont : ContinuousOn
      (fun α ↦ (Real.log (1 + (α - β) / 2)) ^ r / (1 + (α - β) / 2)) (uIcc β γ) := by
    have harg : Continuous (fun α : ℝ ↦ 1 + (α - β) / 2) :=
      continuous_const.add ((continuous_id.sub continuous_const).div_const 2)
    have hlog : ContinuousOn (fun α : ℝ ↦ Real.log (1 + (α - β) / 2)) (uIcc β γ) :=
      Real.continuousOn_log.comp harg.continuousOn fun α hα ↦ by
        rw [uIcc_of_le hβγ] at hα; exact ne_of_gt (by linarith [hα.1])
    exact ((Real.continuous_rpow_const hr).comp_continuousOn hlog).div harg.continuousOn
      fun α hα ↦ by rw [uIcc_of_le hβγ] at hα; exact ne_of_gt (by linarith [hα.1])
  refine ⟨hcont.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  rw [sub_self, zero_div, add_zero, Real.log_one, Real.zero_rpow (by linarith : r + 1 ≠ 0),
    mul_zero, sub_zero]

private lemma upperInterior_step_zero {p ε R : ℝ} (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) (hg_pos : 0 < ∫ x : ℝ, g x) {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p 0 ε f g T u) (hε : 0 < ε)
    {q m : ℝ} (hq : 0 ≤ q) (hm : 0 < m)
    (hle : ∀ z ∈ upperInteriorDomain R T,
      m * ((z.1 - z.2 - R) * Real.log (1 + z.2)) ^ q ≤ u z.1 z.2) :
    ∀ z ∈ upperInteriorDomain R T,
      ((2 * nullLowerConst 0) * m ^ p / (p * q + 1) ^ 2) *
        ((z.1 - z.2 - R) * Real.log (1 + z.2)) ^ (p * q + 1) ≤ u z.1 z.2 := by
  rintro ⟨t, x⟩ htx
  have htx' := mem_upperInteriorDomain_iff.mp htx
  have hpq : 0 ≤ p * q := mul_nonneg (by linarith) hq
  have hlogx : 0 < Real.log (1 + x) := Real.log_pos (by linarith [htx'.2.1])
  have hinner : ∀ β ∈ Ioo R (t - x),
      ((2 * m ^ p / (p * q + 1)) * (Real.log (1 + x)) ^ (p * q + 1)) * (β - R) ^ (p * q) ≤
        ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + (0 : ℝ)) := by
    intro β hβ
    have hβ_Icc : β ∈ Icc 0 (t - x) := ⟨by linarith [hβ.1], hβ.2.le⟩
    have hβ_tx : β ≤ t + x := by linarith [hβ.2, htx'.2.1]
    obtain ⟨hint_log, heval_log⟩ := intervalIntegral_log_one_add_div_two hβ_tx hpq
    have hint_rhs := hu.intervalIntegrable_nullIntegrand_inner htx hβ_Icc
      ⟨le_rfl, hβ_tx⟩ ⟨hβ_tx, le_rfl⟩
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hβ_tx
      (hint_log.const_mul (m ^ p * (β - R) ^ (p * q))) hint_rhs fun α hα ↦ by
        have hmem := mem_upperInteriorDomain_nullCoords hR htx hβ le_rfl hα
        have hu_ge := hle _ hmem
        rw [show (α + β) / 2 - (α - β) / 2 - R = β - R by ring] at hu_ge
        have hβR : 0 ≤ β - R := by linarith [hβ.1]
        have hlog_nn : 0 ≤ Real.log (1 + (α - β) / 2) := (Real.log_pos (by linarith [hα.1])).le
        have hrpow_ge : (m * ((β - R) * Real.log (1 + (α - β) / 2)) ^ q) ^ p ≤
            |u ((α + β) / 2) ((α - β) / 2)| ^ p :=
          rpow_le_abs_rpow_of_le
            (mul_nonneg hm.le (Real.rpow_nonneg (mul_nonneg hβR hlog_nn) q)) hu_ge (by linarith)
        have hpow_eq : (m * ((β - R) * Real.log (1 + (α - β) / 2)) ^ q) ^ p =
            m ^ p * (β - R) ^ (p * q) * (Real.log (1 + (α - β) / 2)) ^ (p * q) := by
          rw [Real.mul_rpow hm.le (Real.rpow_nonneg (mul_nonneg hβR hlog_nn) q),
            Real.mul_rpow hβR hlog_nn,
            Real.mul_rpow (Real.rpow_nonneg hβR q) (Real.rpow_nonneg hlog_nn q),
            ← Real.rpow_mul hβR, ← Real.rpow_mul hlog_nn, mul_comm q p]
          ring
        rw [show (1 + (α - β) / 2) ^ (1 + (0 : ℝ)) = 1 + (α - β) / 2 by
          rw [add_zero, Real.rpow_one]]
        calc (m ^ p * (β - R) ^ (p * q)) *
              ((Real.log (1 + (α - β) / 2)) ^ (p * q) / (1 + (α - β) / 2))
            = (m ^ p * (β - R) ^ (p * q) * (Real.log (1 + (α - β) / 2)) ^ (p * q)) /
                (1 + (α - β) / 2) := by ring
          _ ≤ |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) :=
            div_le_div_of_nonneg_right (hpow_eq ▸ hrpow_ge) (by linarith [hα.1])
    rw [intervalIntegral.integral_const_mul, heval_log] at hmono
    have hrpow_log_le : (Real.log (1 + x)) ^ (p * q + 1) ≤
        (Real.log (1 + (t + x - β) / 2)) ^ (p * q + 1) :=
      Real.rpow_le_rpow hlogx.le (Real.log_le_log (by linarith [htx'.2.1]) (by linarith [hβ.2]))
        (by linarith)
    have hfac_nn : 0 ≤ (2 * m ^ p / (p * q + 1)) * (β - R) ^ (p * q) :=
      mul_nonneg (div_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg hm.le p)) (by linarith))
        (Real.rpow_nonneg (by linarith [hβ.1]) _)
    calc ((2 * m ^ p / (p * q + 1)) * (Real.log (1 + x)) ^ (p * q + 1)) * (β - R) ^ (p * q)
        = ((2 * m ^ p / (p * q + 1)) * (β - R) ^ (p * q)) * (Real.log (1 + x)) ^ (p * q + 1) := by
          ring
      _ ≤ ((2 * m ^ p / (p * q + 1)) * (β - R) ^ (p * q)) *
            (Real.log (1 + (t + x - β) / 2)) ^ (p * q + 1) :=
        mul_le_mul_of_nonneg_left hrpow_log_le hfac_nn
      _ = (m ^ p * (β - R) ^ (p * q)) *
            (2 / (p * q + 1) * (Real.log (1 + (t + x - β) / 2)) ^ (p * q + 1)) := by ring
      _ ≤ ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + (0 : ℝ)) := hmono
  have houter := outer_integral_rpow_sub_le hR hf_cont hf_supp hg_supp hg_pos hu hε htx hp hq hinner
  have hprod_pow : (t - x - R) ^ (p * q + 1) * (Real.log (1 + x)) ^ (p * q + 1) =
      ((t - x - R) * Real.log (1 + x)) ^ (p * q + 1) :=
    (Real.mul_rpow (by linarith [htx'.2.2]) hlogx.le).symm
  refine le_trans (le_of_eq ?_) houter
  rw [← hprod_pow]
  field_simp [(by linarith : p * q + 1 ≠ 0)]

private lemma two_mul_log_one_add_half_ge {t : ℝ} (ht : 2 ≤ t) :
    Real.log (2 + t) ≤ 2 * Real.log (1 + t / 2) := by
  have hsq : 2 + t ≤ (1 + t / 2) ^ 2 := by nlinarith
  have hlog := Real.log_le_log (by linarith) hsq
  rwa [Real.log_pow, Nat.cast_ofNat] at hlog

/-- Finite-time blow-up and sharp lifespan upper bound `Real.invMulLogPow 1 (C * ε ^ (-(p - 1)))`
in the critical-decay case `a = 0`. -/
theorem not_exists_classicalSol_upperBound_nonZero_zero {p : ℝ} (hp : 1 < p)
    {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x : ℝ, g x) :
    ∃ ε₃ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₃ → ∀ T, lifespanNonZeroBound p 0 C ε ≤ T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p 0 ε f g T u := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let C_g : ℝ := (1 / 2 : ℝ) * ∫ y : ℝ, g y
  have hC_g : 0 < C_g := mul_pos (by norm_num) hg_pos
  let C₁ : ℝ := 2 * nullLowerConst 0
  have hC₁ : 0 < C₁ := mul_pos two_pos (nullLowerConst_pos 0)
  let E_p : ℝ := Real.exp (2 * p / (p - 1) * Real.log p)
  let K₂ : ℝ := (p - 1) ^ 2 * C₁ * C_g ^ (p - 1)
  have hK₂ : 0 < K₂ := mul_pos (mul_pos (sq_pos_of_pos hp1) hC₁) (Real.rpow_pos_of_pos hC_g _)
  let C_crit : ℝ := 8 * E_p / K₂
  have hC_crit : 0 < C_crit := div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hK₂
  let M4R : ℝ := Real.mulLogPow 1 (4 * R)
  have hM4R : 0 < M4R := Real.mulLogPow_pos (by linarith)
  let ε₃ : ℝ := ((3 / 2 : ℝ) * C_crit / M4R) ^ (1 / (p - 1))
  refine ⟨ε₃, Real.rpow_pos_of_pos (div_pos (by positivity) hM4R) _, 2 * C_crit,
    by positivity, fun ε hε hε_le T hT ⟨u, hu⟩ ↦ ?_⟩
  let ξ₀ : ℝ := (3 / 2 : ℝ) * C_crit * ε ^ (-(p - 1))
  have hξ₀ : 0 < ξ₀ := mul_pos (by positivity) (Real.rpow_pos_of_pos hε _)
  let t₀ : ℝ := Real.invMulLogPow 1 ξ₀
  have ht₀_ge : 4 * R ≤ t₀ := by
    refine (Real.le_invMulLogPow_iff zero_le_one (by linarith) hξ₀.le).mpr ?_
    exact le_mul_rpow_neg_of_le (by positivity) hM4R hp1 hε hε_le
  have ht₀_lt : t₀ < T := by
    have hlt : t₀ < Real.invMulLogPow 1 ((2 * C_crit) * ε ^ (-(p - 1))) :=
      Real.strictMonoOn_invMulLogPow zero_le_one hξ₀.le
        (mul_pos (by linarith) (Real.rpow_pos_of_pos hε (-(p - 1)))).le
        (by
          dsimp only [ξ₀]
          have hpos := mul_pos hC_crit (Real.rpow_pos_of_pos hε (-(p - 1)))
          linarith)
    rw [lifespanNonZeroBound_of_zero rfl] at hT
    exact hlt.trans_le hT
  have hz₀ : (t₀, t₀ / 2) ∈ upperInteriorDomain R T := by
    rw [mem_upperInteriorDomain_iff]
    exact ⟨⟨by linarith, ht₀_lt⟩, by linarith, by linarith⟩
  have hD₀ : 0 < (t₀ - t₀ / 2 - R) * Real.log (1 + t₀ / 2) :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have hD₀_ge : (1 / 8 : ℝ) * Real.mulLogPow 1 t₀ ≤ (t₀ - t₀ / 2 - R) * Real.log (1 + t₀ / 2) := by
    rw [Real.mulLogPow_def, Real.rpow_one]
    have hlog_half : (1 / 2 : ℝ) * Real.log (2 + t₀) ≤ Real.log (1 + t₀ / 2) := by
      linarith [two_mul_log_one_add_half_ge (by linarith : 2 ≤ t₀)]
    have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (2 + t₀) :=
      mul_nonneg (by norm_num) (Real.log_pos (by linarith)).le
    calc (1 / 8 : ℝ) * (t₀ * Real.log (2 + t₀))
        = (t₀ / 4) * ((1 / 2 : ℝ) * Real.log (2 + t₀)) := by ring
      _ ≤ (t₀ - t₀ / 2 - R) * Real.log (1 + t₀ / 2) :=
        mul_le_mul (by linarith) hlog_half hlog_nn (by linarith)
  have hlarge : E_p < ((p - 1) ^ 2 * C₁) * (C_g * ε) ^ (p - 1) *
      ((t₀ - t₀ / 2 - R) * Real.log (1 + t₀ / 2)) := by
    have hsplit : ((p - 1) ^ 2 * C₁) * (C_g * ε) ^ (p - 1) = K₂ * ε ^ (p - 1) := by
      dsimp only [K₂]; rw [Real.mul_rpow hC_g.le hε.le]; ring
    have heq : (K₂ * ε ^ (p - 1)) * ((1 / 8 : ℝ) * Real.mulLogPow 1 t₀) = (3 / 2 : ℝ) * E_p := by
      rw [Real.mulLogPow_invMulLogPow zero_le_one hξ₀.le]
      dsimp only [ξ₀, C_crit]
      calc (K₂ * ε ^ (p - 1)) * ((1 / 8 : ℝ) * ((3 / 2 : ℝ) * (8 * E_p / K₂) *
              ε ^ (-(p - 1))))
          = (3 / 2 : ℝ) * (K₂ * (E_p / K₂)) * (ε ^ (p - 1) * ε ^ (-(p - 1))) := by ring
        _ = (3 / 2 : ℝ) * E_p := by rw [mul_div_cancel₀ _ hK₂.ne', rpow_mul_rpow_neg hε, mul_one]
    have hle := mul_le_mul_of_nonneg_left hD₀_ge
      (mul_pos hK₂ (Real.rpow_pos_of_pos hε (p - 1))).le
    rw [hsplit]; linarith [Real.exp_pos (2 * p / (p - 1) * Real.log p)]
  exact false_of_spatial_propagation hp hC₁ (mul_pos hC_g hε)
    (fun z hz ↦ classicalSol_ge_const_of_mem_upperInterior hR hf_cont hf_supp hg_supp hu hz)
    (fun q m hq hm hle ↦ upperInterior_step_zero hp hR hf_cont hf_supp hg_supp hg_pos hu hε
      hq hm hle)
    hz₀ hD₀ hlarge

/-! ### Case 3: `a < 0` (covering all `a < 0`, including `a < -1`) -/

private lemma upperInterior_step_neg {p a ε R : ℝ} (hp : 1 < p) (ha : a < 0) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : tsupport f ⊆ Icc (-R) R)
    (hg_supp : tsupport g ⊆ Icc (-R) R) (hg_pos : 0 < ∫ x : ℝ, g x) {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeightedWaveClassicalSol p a ε f g T u) (hε : 0 < ε)
    {q m : ℝ} (hq : 0 ≤ q) (hm : 0 < m)
    (hle : ∀ z ∈ upperInteriorDomain R T,
      m * ((z.1 - z.2 - R) * z.2 ^ (1 - a) / (1 + z.1 + z.2)) ^ q ≤ u z.1 z.2) :
    ∀ z ∈ upperInteriorDomain R T,
      ((2 * nullLowerConst a / (1 - a)) * m ^ p / (p * q + 1) ^ 2) *
        ((z.1 - z.2 - R) * z.2 ^ (1 - a) / (1 + z.1 + z.2)) ^ (p * q + 1) ≤ u z.1 z.2 := by
  rintro ⟨t, x⟩ htx
  have htx' := mem_upperInteriorDomain_iff.mp htx
  have h1a : 0 < 1 - a := by linarith
  have hpq : 0 ≤ p * q := mul_nonneg (by linarith) hq
  have hr_nn : 0 ≤ (1 - a) * (p * q) - a := by nlinarith
  have hr_succ : (1 - a) * (p * q) - a + 1 = (1 - a) * (p * q + 1) := by ring
  have htx1_pos : 0 < 1 + t + x := by linarith [htx'.1.1, htx'.2.1]
  have hx_pos : 0 < x := htx'.2.1
  have hinner : ∀ β ∈ Ioo R (t - x),
      ((2 * m ^ p / ((1 - a) * (p * q + 1) * (1 + t + x) ^ (p * q + 1))) *
          x ^ ((1 - a) * (p * q + 1))) * (β - R) ^ (p * q) ≤
        ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := by
    intro β hβ
    have hβ_Icc : β ∈ Icc 0 (t - x) := ⟨by linarith [hβ.1], hβ.2.le⟩
    have hβ_tx : β ≤ t + x := by linarith [hβ.2, htx'.2.1]
    obtain ⟨hint_sub, heval_sub⟩ := intervalIntegral_sub_div_two_rpow β (t + x) hr_nn
    have hint_lhs : IntervalIntegrable
        (fun α ↦ (m ^ p * (β - R) ^ (p * q) / (1 + t + x) ^ (p * q + 1)) *
          ((α - β) / 2) ^ ((1 - a) * (p * q) - a)) volume β (t + x) :=
      hint_sub.const_mul _
    have hint_rhs := hu.intervalIntegrable_nullIntegrand_inner htx hβ_Icc
      ⟨le_rfl, hβ_tx⟩ ⟨hβ_tx, le_rfl⟩
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hβ_tx hint_lhs hint_rhs
      fun α hα ↦ by
        have hmem := mem_upperInteriorDomain_nullCoords hR htx hβ le_rfl hα
        have hu_ge := hle _ hmem
        rw [show (α + β) / 2 - (α - β) / 2 - R = β - R by ring,
          show 1 + (α + β) / 2 + (α - β) / 2 = 1 + α by ring] at hu_ge
        have hβR : 0 ≤ β - R := by linarith [hβ.1]
        have hy : 0 < (α - β) / 2 := by linarith [hα.1]
        have hfrac_le : (β - R) * ((α - β) / 2) ^ (1 - a) / (1 + t + x) ≤
            (β - R) * ((α - β) / 2) ^ (1 - a) / (1 + α) :=
          div_le_div_of_nonneg_left (mul_nonneg hβR (Real.rpow_nonneg hy.le _))
            (by linarith [hβ.1, hα.1]) (by linarith [hα.2])
        have hrpow_ge : (m * ((β - R) * ((α - β) / 2) ^ (1 - a) / (1 + t + x)) ^ q) ^ p ≤
            |u ((α + β) / 2) ((α - β) / 2)| ^ p :=
          rpow_le_abs_rpow_of_le
            (mul_nonneg hm.le (Real.rpow_nonneg
              (div_nonneg (mul_nonneg hβR (Real.rpow_nonneg hy.le _)) htx1_pos.le) q))
            ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
              (div_nonneg (mul_nonneg hβR (Real.rpow_nonneg hy.le _)) htx1_pos.le)
              hfrac_le hq) hm.le).trans hu_ge) (by linarith)
        have hpow_eq : (m * ((β - R) * ((α - β) / 2) ^ (1 - a) / (1 + t + x)) ^ q) ^ p =
            m ^ p * (β - R) ^ (p * q) * ((α - β) / 2) ^ ((1 - a) * (p * q)) /
              (1 + t + x) ^ (p * q) := by
          rw [Real.mul_rpow hm.le (Real.rpow_nonneg
              (div_nonneg (mul_nonneg hβR (Real.rpow_nonneg hy.le _)) htx1_pos.le) q),
            Real.div_rpow (mul_nonneg hβR (Real.rpow_nonneg hy.le _)) htx1_pos.le,
            Real.mul_rpow hβR (Real.rpow_nonneg hy.le _),
            Real.div_rpow (mul_nonneg (Real.rpow_nonneg hβR q)
              (Real.rpow_nonneg (Real.rpow_nonneg hy.le _) q))
              (Real.rpow_nonneg htx1_pos.le q),
            Real.mul_rpow (Real.rpow_nonneg hβR q) (Real.rpow_nonneg (Real.rpow_nonneg hy.le _) q),
            ← Real.rpow_mul hβR, ← Real.rpow_mul hy.le, ← Real.rpow_mul hy.le,
            ← Real.rpow_mul htx1_pos.le, mul_comm q p, mul_assoc (1 - a) q p, mul_comm q p]
          ring
        have h1y_pos : 0 < 1 + (α - β) / 2 := by linarith
        have hwt_le : ((α - β) / 2) ^ (-a) / (1 + t + x) ≤ ((1 + (α - β) / 2) ^ (1 + a))⁻¹ := by
          rw [← Real.rpow_neg h1y_pos.le,
            show -(1 + a) = -a + (-1 : ℝ) by ring, Real.rpow_add h1y_pos, Real.rpow_neg_one,
            ← div_eq_mul_inv]
          exact div_le_div₀ (Real.rpow_nonneg h1y_pos.le _)
            (Real.rpow_le_rpow hy.le (by linarith) (by linarith : 0 ≤ -a))
            h1y_pos (by linarith [hβ.1, hα.2])
        have hy_combine : ((α - β) / 2) ^ ((1 - a) * (p * q)) * ((α - β) / 2) ^ (-a) =
            ((α - β) / 2) ^ ((1 - a) * (p * q) - a) := by
          rw [← Real.rpow_add hy, ← sub_eq_add_neg ((1 - a) * (p * q)) a]
        calc (m ^ p * (β - R) ^ (p * q) / (1 + t + x) ^ (p * q + 1)) *
              ((α - β) / 2) ^ ((1 - a) * (p * q) - a)
            = (m ^ p * (β - R) ^ (p * q) * ((α - β) / 2) ^ ((1 - a) * (p * q)) /
                (1 + t + x) ^ (p * q)) * (((α - β) / 2) ^ (-a) / (1 + t + x)) := by
              rw [← hy_combine, Real.rpow_add htx1_pos, Real.rpow_one]
              field_simp [(Real.rpow_pos_of_pos htx1_pos (p * q)).ne', htx1_pos.ne']
          _ ≤ |u ((α + β) / 2) ((α - β) / 2)| ^ p * ((1 + (α - β) / 2) ^ (1 + a))⁻¹ :=
            mul_le_mul (hpow_eq ▸ hrpow_ge) hwt_le
              (div_nonneg (Real.rpow_nonneg hy.le _) htx1_pos.le)
              (Real.rpow_nonneg (abs_nonneg _) p)
          _ = |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) :=
            (div_eq_mul_inv _ _).symm
    rw [intervalIntegral.integral_const_mul, heval_sub, hr_succ] at hmono
    have hx_le : x ^ ((1 - a) * (p * q + 1)) ≤ ((t + x - β) / 2) ^ ((1 - a) * (p * q + 1)) :=
      Real.rpow_le_rpow hx_pos.le (by linarith [hβ.2]) (by positivity)
    have hfac_nn : 0 ≤ (2 * m ^ p / ((1 - a) * (p * q + 1) * (1 + t + x) ^ (p * q + 1))) *
        (β - R) ^ (p * q) :=
      mul_nonneg (div_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg hm.le p))
        (mul_nonneg (mul_nonneg h1a.le (by linarith)) (Real.rpow_nonneg htx1_pos.le _)))
        (Real.rpow_nonneg (by linarith [hβ.1]) _)
    calc ((2 * m ^ p / ((1 - a) * (p * q + 1) * (1 + t + x) ^ (p * q + 1))) *
            x ^ ((1 - a) * (p * q + 1))) * (β - R) ^ (p * q)
        = ((2 * m ^ p / ((1 - a) * (p * q + 1) * (1 + t + x) ^ (p * q + 1))) *
            (β - R) ^ (p * q)) * x ^ ((1 - a) * (p * q + 1)) := by ring
      _ ≤ ((2 * m ^ p / ((1 - a) * (p * q + 1) * (1 + t + x) ^ (p * q + 1))) *
            (β - R) ^ (p * q)) * ((t + x - β) / 2) ^ ((1 - a) * (p * q + 1)) :=
        mul_le_mul_of_nonneg_left hx_le hfac_nn
      _ = (m ^ p * (β - R) ^ (p * q) / (1 + t + x) ^ (p * q + 1)) *
            (2 / ((1 - a) * (p * q + 1)) * ((t + x - β) / 2) ^ ((1 - a) * (p * q + 1))) := by
        field_simp [h1a.ne', (by linarith : p * q + 1 ≠ 0),
          (Real.rpow_pos_of_pos htx1_pos (p * q + 1)).ne']
      _ ≤ ∫ α in β..(t + x),
          |u ((α + β) / 2) ((α - β) / 2)| ^ p / (1 + (α - β) / 2) ^ (1 + a) := hmono
  have houter := outer_integral_rpow_sub_le hR hf_cont hf_supp hg_supp hg_pos hu hε htx hp hq hinner
  have hprod_pow : ((t - x - R) * x ^ (1 - a) / (1 + t + x)) ^ (p * q + 1) =
      (t - x - R) ^ (p * q + 1) * x ^ ((1 - a) * (p * q + 1)) /
        (1 + t + x) ^ (p * q + 1) := by
    rw [Real.div_rpow (mul_nonneg (by linarith [htx'.2.2]) (Real.rpow_nonneg hx_pos.le _))
        htx1_pos.le,
      Real.mul_rpow (by linarith [htx'.2.2]) (Real.rpow_nonneg hx_pos.le _),
      ← Real.rpow_mul hx_pos.le]
  refine le_trans (le_of_eq ?_) houter
  rw [hprod_pow]
  field_simp [h1a.ne', (by linarith : p * q + 1 ≠ 0),
    (Real.rpow_pos_of_pos htx1_pos (p * q + 1)).ne']

/-- Finite-time blow-up and sharp lifespan upper bound `C * ε ^ (-(p - 1) / (1 - a))` for all
`a < 0` (including `a < -1`). -/
theorem not_exists_classicalSol_upperBound_nonZero_neg {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : a < 0)
    {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x : ℝ, g x) :
    ∃ ε₃ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₃ → ∀ T, lifespanNonZeroBound p a C ε ≤ T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u := by
  have h1a : 0 < 1 - a := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let C_g : ℝ := (1 / 2 : ℝ) * ∫ y : ℝ, g y
  have hC_g : 0 < C_g := mul_pos (by norm_num) hg_pos
  let C₁ : ℝ := 2 * nullLowerConst a / (1 - a)
  have hC₁ : 0 < C₁ := div_pos (mul_pos two_pos (nullLowerConst_pos a)) h1a
  let E_p : ℝ := Real.exp (2 * p / (p - 1) * Real.log p)
  have hE_p : 0 < E_p := Real.exp_pos _
  let K₃ : ℝ := (p - 1) ^ 2 * C₁ * C_g ^ (p - 1)
  have hK₃ : 0 < K₃ := mul_pos (mul_pos (sq_pos_of_pos hp1) hC₁) (Real.rpow_pos_of_pos hC_g _)
  let c_a : ℝ := 8 * (2 : ℝ) ^ (1 - a)
  have hc_a : 0 < c_a := mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)
  let C_crit : ℝ := (c_a * E_p / K₃) ^ (1 / (1 - a))
  have hC_crit : 0 < C_crit := Real.rpow_pos_of_pos (div_pos (mul_pos hc_a hE_p) hK₃) _
  let μ : ℝ := (p - 1) / (1 - a)
  have hμ : 0 < μ := div_pos hp1 h1a
  let ε₃ : ℝ := ((3 / 2 : ℝ) * C_crit / (4 * R)) ^ (1 / μ)
  refine ⟨ε₃, Real.rpow_pos_of_pos (div_pos (by positivity) (by linarith)) _, 2 * C_crit,
    by positivity, fun ε hε hε_le T hT ⟨u, hu⟩ ↦ ?_⟩
  let t₀ : ℝ := (3 / 2 : ℝ) * C_crit * ε ^ (-μ)
  have ht₀_ge : 4 * R ≤ t₀ := le_mul_rpow_neg_of_le (by positivity) (by linarith) hμ hε hε_le
  have ht₀_lt : t₀ < T := by
    have hlt : t₀ < (2 * C_crit) * ε ^ (-μ) := by
      dsimp only [t₀]
      have hpos := mul_pos hC_crit (Real.rpow_pos_of_pos hε (-μ))
      linarith
    rw [lifespanNonZeroBound_of_lt ha, show -(p - 1) / (1 - a) = -μ by dsimp only [μ]; ring] at hT
    exact hlt.trans_le hT
  have hz₀ : (t₀, t₀ / 2) ∈ upperInteriorDomain R T := by
    rw [mem_upperInteriorDomain_iff]
    exact ⟨⟨by linarith, ht₀_lt⟩, by linarith, by linarith⟩
  have hD₀ : 0 < (t₀ - t₀ / 2 - R) * (t₀ / 2) ^ (1 - a) / (1 + t₀ + t₀ / 2) :=
    div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)) (by linarith)
  have hD₀_ge : t₀ ^ (1 - a) / c_a ≤
      (t₀ - t₀ / 2 - R) * (t₀ / 2) ^ (1 - a) / (1 + t₀ + t₀ / 2) := by
    have hdiv_ge : (1 / 8 : ℝ) ≤ (t₀ - t₀ / 2 - R) / (1 + t₀ + t₀ / 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [ht₀_ge]
    have ht2_nn : 0 ≤ (t₀ / 2) ^ (1 - a) :=
      (Real.rpow_pos_of_pos (by linarith : 0 < t₀ / 2) (1 - a)).le
    have hmul := mul_le_mul_of_nonneg_right hdiv_ge ht2_nn
    have hlhs : (1 / 8 : ℝ) * (t₀ / 2) ^ (1 - a) = t₀ ^ (1 - a) / c_a := by
      dsimp only [c_a]
      rw [Real.div_rpow (by linarith) two_pos.le]
      ring
    rw [hlhs, div_mul_eq_mul_div] at hmul
    exact hmul
  have hlarge : E_p < ((p - 1) ^ 2 * C₁) * (C_g * ε) ^ (p - 1) *
      ((t₀ - t₀ / 2 - R) * (t₀ / 2) ^ (1 - a) / (1 + t₀ + t₀ / 2)) := by
    have hsplit : ((p - 1) ^ 2 * C₁) * (C_g * ε) ^ (p - 1) = K₃ * ε ^ (p - 1) := by
      dsimp only [K₃]; rw [Real.mul_rpow hC_g.le hε.le]; ring
    have hC_crit_pow : C_crit ^ (1 - a) = c_a * E_p / K₃ := by
      dsimp only [C_crit]
      rw [← Real.rpow_mul (div_pos (mul_pos hc_a hE_p) hK₃).le,
        one_div_mul_cancel h1a.ne', Real.rpow_one]
    have ht₀_pow : ((3 / 2 : ℝ) ^ (1 - a) * C_crit ^ (1 - a)) * ε ^ (-(p - 1)) = t₀ ^ (1 - a) := by
      dsimp only [t₀]
      rw [Real.mul_rpow (mul_pos (by norm_num) hC_crit).le (Real.rpow_pos_of_pos hε (-μ)).le,
        Real.mul_rpow (by norm_num) hC_crit.le, ← Real.rpow_mul hε.le,
        show (-μ) * (1 - a) = -(p - 1) by dsimp only [μ]; field_simp [h1a.ne']]
    have h32 : (1 : ℝ) < (3 / 2 : ℝ) ^ (1 - a) := Real.one_lt_rpow (by norm_num) h1a
    have heq : (K₃ * ε ^ (p - 1)) * (t₀ ^ (1 - a) / c_a) = (3 / 2 : ℝ) ^ (1 - a) * E_p := by
      rw [← ht₀_pow, hC_crit_pow]
      calc (K₃ * ε ^ (p - 1)) *
            (((3 / 2 : ℝ) ^ (1 - a) * (c_a * E_p / K₃)) * ε ^ (-(p - 1)) / c_a)
          = (3 / 2 : ℝ) ^ (1 - a) * (K₃ * (E_p / K₃)) * (c_a / c_a) *
              (ε ^ (p - 1) * ε ^ (-(p - 1))) := by ring
        _ = (3 / 2 : ℝ) ^ (1 - a) * E_p := by
            rw [mul_div_cancel₀ _ hK₃.ne', div_self hc_a.ne', rpow_mul_rpow_neg hε, mul_one,
              mul_one]
    have hmain : E_p < (K₃ * ε ^ (p - 1)) * (t₀ ^ (1 - a) / c_a) := by
      rw [heq]; exact lt_mul_of_one_lt_left hE_p h32
    have hle := mul_le_mul_of_nonneg_left hD₀_ge
      (mul_pos hK₃ (Real.rpow_pos_of_pos hε (p - 1))).le
    rw [hsplit]; linarith
  exact false_of_spatial_propagation hp hC₁ (mul_pos hC_g hε)
    (fun z hz ↦ classicalSol_ge_const_of_mem_upperInterior hR hf_cont hf_supp hg_supp hu hz)
    (fun q m hq hm hle ↦ upperInterior_step_neg hp ha hR hf_cont hf_supp hg_supp hg_pos hu hε
      hq hm hle)
    hz₀ hD₀ hlarge

/-! ### Unified Theorem 2.3 (``) -/

/-- **Finite-time blow-up for nonzero total initial velocity** (`0 < ∫ g`): for any `1 < p`,
`a : ℝ`, `1 ≤ R`, and compactly supported data `(f, g)` (`f` continuous) with
`tsupport f ⊆ [-R, R]`, `tsupport g ⊆ [-R, R]`, and `0 < ∫ x, g x`, there exist `ε₃ > 0` and
`C > 0` such that no classical `C²` solution on `[0, T) × ℝ` exists whenever `0 < ε ≤ ε₃` and
`lifespanNonZeroBound p a C ε ≤ T`. -/
theorem not_exists_classicalSol_upperBound_nonZero {p : ℝ} (hp : 1 < p) (a : ℝ)
    {R : ℝ} (hR : 1 ≤ R) {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x : ℝ, g x) :
    ∃ ε₃ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₃ → ∀ T, lifespanNonZeroBound p a C ε ≤ T →
      ¬ ∃ u : ℝ → ℝ → ℝ, IsWeightedWaveClassicalSol p a ε f g T u := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · exact not_exists_classicalSol_upperBound_nonZero_neg hp ha hR hf_cont hf_supp hg_supp hg_pos
  · exact not_exists_classicalSol_upperBound_nonZero_zero hp hR hf_cont hf_supp hg_supp hg_pos
  · exact not_exists_classicalSol_upperBound_nonZero_pos hp ha hR hf_cont hf_supp hg_supp hg_pos

end Papers.arxiv_2103_08156
