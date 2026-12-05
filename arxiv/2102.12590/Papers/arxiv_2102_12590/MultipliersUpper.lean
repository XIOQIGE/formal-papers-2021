module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_12590.Multipliers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 Upper Multiplier Estimates (Lemmas 3.2–3.6) and Errata Counterexamples

This module completes Section 3 of `arXiv:2102.12590v1` (`main.tex:516-637`):
1. **Lemma 3.2** (`\label{l2s3}`, `\eqref{e2s3}`): `multiplierI2_deriv_le`.
2. **Lemma 3.4** (`\label{l4s3}`, `\eqref{e4s3}`): `multiplierI4_deriv_le`.
3. **Lemma 3.5** (`\label{l5s3}`, `\eqref{e5s3}`): `multiplierI5_deriv_le`.
4. **Lemma 3.3** (`\label{l3s3}`, `\eqref{e3s3}`): `multiplierI3_deriv_le`.
5. **Lemma 3.6** (`\label{l6s3}`, `\eqref{e6s3}`): `multiplierI6_deriv_le`.
6. **Errata Items 2 & 3** (`main.tex:603, 617`): `errata_multiplierI6_printed_counterexample` and
   `errata_multiplierI6_deriv_printed_counterexample`.
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

/-- Explicit parameter-only constant for Lemma 3.2 (`\label{l2s3}`). -/
noncomputable def cI2 (P : BresseParams) : ℝ :=
  max 1 ((P.ρ₁ * P.k₁) ^ 2 * poincareConst P.L / 4)

lemma cI2_ge_one (P : BresseParams) : 1 ≤ cI2 P := le_max_left _ _

/-- **Lemma 3.2** (`\label{l2s3}`, `\eqref{e2s3}`, `main.tex:516-537`) with explicit constant
`cI2 P`. -/
theorem multiplierI2_deriv_le_explicit {P : BresseParams} {g : ℝ → ℝ}
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∀ t ≥ 0, ∀ ε₀ > 0, ∀ δ₁ > 0, ∃ d₂ : ℝ,
      HasDerivWithinAt (multiplierI2 P φ ψ w) d₂ (Ici 0) t ∧
      d₂ ≤ P.k₁ ^ 2 * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 -
        P.k₃ ^ 2 * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 +
        (cI2 P / ε₀) * ‖dtL2 ψ t‖ ^ 2 +
        (ε₀ - P.ρ₁ * P.k₁ + P.l * P.ρ₁ * |P.k₃ - P.k₁| * δ₁ / 2) * ‖dtL2 φ t‖ ^ 2 +
        P.ρ₁ * (P.k₃ + poincareConst P.L * P.l * |P.k₃ - P.k₁| / (2 * δ₁)) *
          ‖dtL2 w t‖ ^ 2 := by
  let c₀ := poincareConst P.L
  intro t ht ε₀ hε₀ δ₁ hδ₁
  let D : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (φ τ) + h1ValL P.L (ψ τ) + P.l • h1ValL P.L (w τ)
  let B : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (w τ) - P.l • h1ValL P.L (φ τ)
  have hI2_eq : ∀ τ ≥ 0, multiplierI2 P φ ψ w τ =
      P.ρ₁ * P.k₃ * ⟪h1ValL P.L (w τ), dtL2 w τ⟫_ℝ +
        P.l * P.ρ₁ * P.k₃ * ⟪h1ValL P.L (φ τ), primL2 P.hL (dtL2 w τ)⟫_ℝ -
        P.ρ₁ * P.k₁ * ⟪dtL2 φ τ,
          h1ValL P.L (φ τ) + primL2 P.hL (h1ValL P.L (ψ τ)) +
            P.l • primL2 P.hL (h1ValL P.L (w τ))⟫_ℝ := fun τ hτ ↦ by
    rw [multiplierI2_def]
    have hibp1 := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL (w τ)
      (primH1_mem_dirichletH1 P.hL (hW.mem_dt_w τ hτ))
    rw [h1DerivL_primH1] at hibp1
    have hD_prim : h1ValL P.L (primH1 P.hL (D τ)) =
        h1ValL P.L (φ τ) + primL2 P.hL (h1ValL P.L (ψ τ)) +
          P.l • primL2 P.hL (h1ValL P.L (w τ)) := by
      rw [h1ValL_primH1]; dsimp only [D]
      rw [map_add, map_add, map_smul, primL2_h1DerivL_eq_of_mem_dirichletH1 P.hL (hW.mem_φ τ hτ)]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hibp1, h1ValL_primH1, hD_prim]; ring
  have hd_w : HasDerivWithinAt (fun τ ↦ P.ρ₁ * P.k₃ * ⟪h1ValL P.L (w τ), dtL2 w τ⟫_ℝ)
      (P.k₃ * (-P.k₃ * ⟪B t, h1DerivL P.L (w t)⟫_ℝ - P.l * P.k₁ * ⟪D t, h1ValL P.L (w t)⟫_ℝ) +
        P.ρ₁ * P.k₃ * ⟪dtL2 w t, dtL2 w t⟫_ℝ) (Ici 0) t := by
    have hd1 := ((hW.weak_pde3 (w t) (hW.mem_w t ht) t ht).const_mul P.k₃).congr
      (fun τ _ ↦ by
        change P.ρ₁ * P.k₃ * ⟪h1ValL P.L (w t), dtL2 w τ⟫_ℝ =
          P.k₃ * (P.ρ₁ * ⟪dtL2 w τ, h1ValL P.L (w t)⟫_ℝ)
        rw [real_inner_comm (h1ValL P.L (w t)) (dtL2 w τ)]; ring)
      (by
        change P.ρ₁ * P.k₃ * ⟪h1ValL P.L (w t), dtL2 w t⟫_ℝ =
          P.k₃ * (P.ρ₁ * ⟪dtL2 w t, h1ValL P.L (w t)⟫_ℝ)
        rw [real_inner_comm (h1ValL P.L (w t)) (dtL2 w t)]; ring)
    exact (hasDerivWithinAt_inner_symm_of_partial ht hW.cont_dt_w
      (fun τ hτ ↦ (hW.diff_w τ hτ).hasDerivWithinAt) hd1).congr_deriv
      (by dsimp only [Function.comp_apply, B, D]; rw [← dtL2_def])
  obtain ⟨zφ, hzφ_mem, hzφ_eq, hzφ_deriv⟩ :=
    exists_meanZeroH1_shift_primH1 P.hL (h1ValL P.L (φ t))
  have hD_mz : D t ∈ MeanZeroL2 P.L :=
    strainD_mem_meanZeroL2 (hW.mem_φ t ht) (hW.mem_ψ t ht) (hW.mem_w t ht)
  have hd_φw : HasDerivWithinAt
      (fun τ ↦ P.l * P.ρ₁ * P.k₃ * ⟪h1ValL P.L (φ τ), primL2 P.hL (dtL2 w τ)⟫_ℝ)
      (P.l * P.k₃ * (P.k₃ * ⟪B t, h1ValL P.L (φ t)⟫_ℝ +
          P.l * P.k₁ * ⟪D t, primL2 P.hL (h1ValL P.L (φ t))⟫_ℝ) +
        P.l * P.ρ₁ * P.k₃ * ⟪dtL2 φ t, primL2 P.hL (dtL2 w t)⟫_ℝ) (Ici 0) t := by
    have hd1 : HasDerivWithinAt
        (fun τ ↦ P.l * P.ρ₁ * P.k₃ * ⟪h1ValL P.L (φ t), primL2 P.hL (dtL2 w τ)⟫_ℝ)
        (P.l * P.k₃ * (P.k₃ * ⟪B t, h1ValL P.L (φ t)⟫_ℝ +
          P.l * P.k₁ * ⟪D t, primL2 P.hL (h1ValL P.L (φ t))⟫_ℝ))
        (Ici 0) t := by
      have hcongr1 : ∀ τ ∈ Ici 0,
          P.l * P.ρ₁ * P.k₃ * ⟪h1ValL P.L (φ t), primL2 P.hL (dtL2 w τ)⟫_ℝ =
          -P.l * P.k₃ * (P.ρ₁ * ⟪dtL2 w τ, h1ValL P.L zφ⟫_ℝ) :=
        fun τ (hτ : 0 ≤ τ) ↦ by
          have h1 := hzφ_eq (dtL2 w τ) (hW.mem_dt_w τ hτ)
          have h2 := inner_eq_neg_inner_primL2_of_mem_meanZeroL2 P.hL
            (h1ValL P.L (φ t)) (hW.mem_dt_w τ hτ)
          rw [real_inner_comm (h1ValL P.L zφ) (dtL2 w τ), h1, h2]
          ring
      refine (((hW.weak_pde3 zφ hzφ_mem t ht).const_mul (-P.l * P.k₃)).congr hcongr1
        (hcongr1 t ht)).congr_deriv ?_
      have h1 := hzφ_eq (D t) hD_mz
      have h2 : ⟪D t, h1ValL P.L zφ⟫_ℝ = ⟪D t, primL2 P.hL (h1ValL P.L (φ t))⟫_ℝ := by
        rw [real_inner_comm, h1, real_inner_comm]
      dsimp only [B, D] at h2 ⊢
      rw [hzφ_deriv, h2]
      ring
    exact (hasDerivWithinAt_inner_symm_of_partial ht
      ((primL2 P.hL).continuous.comp_continuousOn hW.cont_dt_w)
      (fun τ hτ ↦ (hW.diff_φ τ hτ).hasDerivWithinAt) hd1).congr_deriv
      (by dsimp only [Function.comp_apply]; rw [← dtL2_def])
  let Z : ℝ → SpaceL2 P.L := fun τ ↦
    h1ValL P.L (φ τ) + primL2 P.hL (h1ValL P.L (ψ τ)) + P.l • primL2 P.hL (h1ValL P.L (w τ))
  let Z' : ℝ → SpaceL2 P.L := fun τ ↦
    dtL2 φ τ + primL2 P.hL (dtL2 ψ τ) + P.l • primL2 P.hL (dtL2 w τ)
  have hZt_mem : primH1 P.hL (D t) ∈ DirichletH1 P.L := primH1_mem_dirichletH1 P.hL hD_mz
  have hZt_eq : Z t = h1ValL P.L (primH1 P.hL (D t)) := by
    rw [h1ValL_primH1]; dsimp only [Z, D]
    rw [map_add, map_add, map_smul, primL2_h1DerivL_eq_of_mem_dirichletH1 P.hL (hW.mem_φ t ht)]
  have hd_D : HasDerivWithinAt (fun τ ↦ -P.ρ₁ * P.k₁ * ⟪dtL2 φ τ, Z τ⟫_ℝ)
      (P.k₁ ^ 2 * ⟪D t, D t⟫_ℝ - P.l * P.k₁ * P.k₃ * ⟪B t, h1ValL P.L (primH1 P.hL (D t))⟫_ℝ -
        P.ρ₁ * P.k₁ * ⟪dtL2 φ t, Z' t⟫_ℝ) (Ici 0) t := by
    have hd1 : HasDerivWithinAt (fun τ ↦ -P.ρ₁ * P.k₁ * ⟪dtL2 φ τ, Z t⟫_ℝ)
        (P.k₁ ^ 2 * ⟪D t, D t⟫_ℝ - P.l * P.k₁ * P.k₃ * ⟪B t, h1ValL P.L (primH1 P.hL (D t))⟫_ℝ)
        (Ici 0) t :=
      (((hW.weak_pde1 (primH1 P.hL (D t)) hZt_mem t ht).const_mul (-P.k₁)).congr
        (fun _ _ ↦ by rw [hZt_eq]; ring)
        (by rw [hZt_eq]; ring)).congr_deriv
        (by rw [h1DerivL_primH1]; ring)
    have hdZ : ∀ τ ≥ 0, HasDerivWithinAt Z (Z' τ) (Ici 0) τ := fun τ hτ ↦ by
      dsimp only [Z, Z']; simp only [dtL2_def]
      exact (((hW.diff_φ τ hτ).hasDerivWithinAt.add
        ((primL2 P.hL).hasFDerivAt.comp_hasDerivWithinAt τ (hW.diff_ψ τ hτ).hasDerivWithinAt)).add
        (((primL2 P.hL).hasFDerivAt.comp_hasDerivWithinAt τ
          (hW.diff_w τ hτ).hasDerivWithinAt).const_smul P.l))
    exact (hasDerivWithinAt_inner_of_partial ht hW.cont_dt_φ hdZ hd1).congr_deriv (by ring)
  refine ⟨_, ((hd_w.add hd_φw).add hd_D).congr
    (fun x hx ↦ by simp only [Pi.add_apply]; dsimp only [Z]; rw [hI2_eq x hx]; ring)
    (by simp only [Pi.add_apply]; dsimp only [Z]; rw [hI2_eq t ht]; ring), ?_⟩
  have hibp_D : ⟪B t, h1ValL P.L (primH1 P.hL (D t))⟫_ℝ =
      -⟪h1ValL P.L (w t), D t⟫_ℝ - P.l * ⟪h1ValL P.L (φ t), h1ValL P.L (primH1 P.hL (D t))⟫_ℝ := by
    have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL (w t) hZt_mem
    rw [h1DerivL_primH1] at h; dsimp only [B]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, h]
  have hprim_D : ⟪h1ValL P.L (φ t), h1ValL P.L (primH1 P.hL (D t))⟫_ℝ =
      -⟪D t, primL2 P.hL (h1ValL P.L (φ t))⟫_ℝ := by
    rw [h1ValL_primH1, inner_eq_neg_inner_primL2_of_mem_meanZeroL2 P.hL _ hD_mz, real_inner_comm]
  have hcancel :
      P.k₃ * (-P.k₃ * ⟪B t, h1DerivL P.L (w t)⟫_ℝ - P.l * P.k₁ * ⟪D t, h1ValL P.L (w t)⟫_ℝ) +
      P.ρ₁ * P.k₃ * ⟪dtL2 w t, dtL2 w t⟫_ℝ +
      (P.l * P.k₃ * (P.k₃ * ⟪B t, h1ValL P.L (φ t)⟫_ℝ +
          P.l * P.k₁ * ⟪D t, primL2 P.hL (h1ValL P.L (φ t))⟫_ℝ) +
        P.l * P.ρ₁ * P.k₃ * ⟪dtL2 φ t, primL2 P.hL (dtL2 w t)⟫_ℝ) +
      (P.k₁ ^ 2 * ⟪D t, D t⟫_ℝ - P.l * P.k₁ * P.k₃ * ⟪B t, h1ValL P.L (primH1 P.hL (D t))⟫_ℝ -
        P.ρ₁ * P.k₁ * ⟪dtL2 φ t, Z' t⟫_ℝ) =
      P.k₁ ^ 2 * ‖D t‖ ^ 2 - P.k₃ ^ 2 * ‖B t‖ ^ 2 +
        P.ρ₁ * P.k₃ * ‖dtL2 w t‖ ^ 2 - P.ρ₁ * P.k₁ * ‖dtL2 φ t‖ ^ 2 +
        P.l * P.ρ₁ * (P.k₃ - P.k₁) * ⟪dtL2 φ t, primL2 P.hL (dtL2 w t)⟫_ℝ -
        P.ρ₁ * P.k₁ * ⟪dtL2 φ t, primL2 P.hL (dtL2 ψ t)⟫_ℝ := by
    rw [hibp_D, hprim_D]; dsimp only [Z', B]
    simp only [inner_add_right, inner_smul_right, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [real_inner_comm (D t) (h1ValL P.L (w t)),
      real_inner_comm (h1DerivL P.L (w t)) (h1ValL P.L (φ t))]; ring
  rw [hcancel]
  have hy_ψ : -(P.ρ₁ * P.k₁ * ⟪dtL2 φ t, primL2 P.hL (dtL2 ψ t)⟫_ℝ) ≤
      ε₀ * ‖dtL2 φ t‖ ^ 2 + (cI2 P / ε₀) * ‖dtL2 ψ t‖ ^ 2 := by
    have h1 := young_inner_le (-P.ρ₁ * P.k₁) (dtL2 φ t) (primL2 P.hL (dtL2 ψ t)) hε₀
    have h1' : -(P.ρ₁ * P.k₁ * ⟪dtL2 φ t, primL2 P.hL (dtL2 ψ t)⟫_ℝ) ≤
        ε₀ * ‖dtL2 φ t‖ ^ 2 + (-P.ρ₁ * P.k₁) ^ 2 / (4 * ε₀) *
          ‖primL2 P.hL (dtL2 ψ t)‖ ^ 2 := by
      linarith [h1, show -(P.ρ₁ * P.k₁ * ⟪dtL2 φ t, primL2 P.hL (dtL2 ψ t)⟫_ℝ) =
        -P.ρ₁ * P.k₁ * ⟪dtL2 φ t, primL2 P.hL (dtL2 ψ t)⟫_ℝ by ring]
    have h2 : ‖primL2 P.hL (dtL2 ψ t)‖ ^ 2 ≤ c₀ * ‖dtL2 ψ t‖ ^ 2 := by
      rw [← h1ValL_primH1]; exact norm_h1ValL_primH1_sq_le P.hL (dtL2 ψ t)
    have h3 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right (1 : ℝ) ((P.ρ₁ * P.k₁) ^ 2 * c₀ / 4)) hε₀.le)
      (sq_nonneg ‖dtL2 ψ t‖)
    change -(P.ρ₁ * P.k₁ * ⟪dtL2 φ t, primL2 P.hL (dtL2 ψ t)⟫_ℝ) ≤
      ε₀ * ‖dtL2 φ t‖ ^ 2 + (max 1 ((P.ρ₁ * P.k₁) ^ 2 * c₀ / 4) / ε₀) * ‖dtL2 ψ t‖ ^ 2
    nlinarith [mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ (-P.ρ₁ * P.k₁) ^ 2 / (4 * ε₀)),
      show (-P.ρ₁ * P.k₁) ^ 2 / (4 * ε₀) * (c₀ * ‖dtL2 ψ t‖ ^ 2) =
        ((P.ρ₁ * P.k₁) ^ 2 * c₀ / 4) / ε₀ * ‖dtL2 ψ t‖ ^ 2 by ring]
  have hy_w := young_abs_mul_inner_le (P.l * P.ρ₁) (P.k₃ - P.k₁)
    (mul_nonneg P.hl.le P.hρ₁.le) hδ₁ (dtL2 φ t) (primL2 P.hL (dtL2 w t))
  have hw_poinc : ‖primL2 P.hL (dtL2 w t)‖ ^ 2 ≤ c₀ * ‖dtL2 w t‖ ^ 2 := by
    rw [← h1ValL_primH1]; exact norm_h1ValL_primH1_sq_le P.hL (dtL2 w t)
  have hw_bound : P.l * P.ρ₁ * |P.k₃ - P.k₁| / (2 * δ₁) * ‖primL2 P.hL (dtL2 w t)‖ ^ 2 ≤
      P.l * P.ρ₁ * |P.k₃ - P.k₁| / (2 * δ₁) * (c₀ * ‖dtL2 w t‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hw_poinc (by have := P.hl; have := P.hρ₁; positivity)
  dsimp only [D, B, c₀] at hy_w hw_bound ⊢
  calc P.k₁ ^ 2 * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 -
        P.k₃ ^ 2 * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 +
        P.ρ₁ * P.k₃ * ‖dtL2 w t‖ ^ 2 - P.ρ₁ * P.k₁ * ‖dtL2 φ t‖ ^ 2 +
        P.l * P.ρ₁ * (P.k₃ - P.k₁) * ⟪dtL2 φ t, primL2 P.hL (dtL2 w t)⟫_ℝ -
        P.ρ₁ * P.k₁ * ⟪dtL2 φ t, primL2 P.hL (dtL2 ψ t)⟫_ℝ
      = P.k₁ ^ 2 * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 -
          P.k₃ ^ 2 * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 +
          P.ρ₁ * P.k₃ * ‖dtL2 w t‖ ^ 2 - P.ρ₁ * P.k₁ * ‖dtL2 φ t‖ ^ 2 +
          P.l * P.ρ₁ * (P.k₃ - P.k₁) * ⟪dtL2 φ t, primL2 P.hL (dtL2 w t)⟫_ℝ +
          (-(P.ρ₁ * P.k₁ * ⟪dtL2 φ t, primL2 P.hL (dtL2 ψ t)⟫_ℝ)) := by ring
    _ ≤ P.k₁ ^ 2 * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 -
          P.k₃ ^ 2 * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 +
          P.ρ₁ * P.k₃ * ‖dtL2 w t‖ ^ 2 - P.ρ₁ * P.k₁ * ‖dtL2 φ t‖ ^ 2 +
          (P.l * P.ρ₁ * |P.k₃ - P.k₁| * δ₁ / 2 * ‖dtL2 φ t‖ ^ 2 +
            P.l * P.ρ₁ * |P.k₃ - P.k₁| / (2 * δ₁) * (poincareConst P.L * ‖dtL2 w t‖ ^ 2)) +
          (ε₀ * ‖dtL2 φ t‖ ^ 2 + (cI2 P / ε₀) * ‖dtL2 ψ t‖ ^ 2) := by
        have hw_comb : P.l * P.ρ₁ * (P.k₃ - P.k₁) * ⟪dtL2 φ t, primL2 P.hL (dtL2 w t)⟫_ℝ ≤
            P.l * P.ρ₁ * |P.k₃ - P.k₁| * δ₁ / 2 * ‖dtL2 φ t‖ ^ 2 +
            P.l * P.ρ₁ * |P.k₃ - P.k₁| / (2 * δ₁) * (poincareConst P.L * ‖dtL2 w t‖ ^ 2) := by
          linarith only [hy_w, hw_bound]
        linarith only [hw_comb, hy_ψ]
    _ = P.k₁ ^ 2 * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 -
          P.k₃ ^ 2 * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 +
          (cI2 P / ε₀) * ‖dtL2 ψ t‖ ^ 2 +
          (ε₀ - P.ρ₁ * P.k₁ + P.l * P.ρ₁ * |P.k₃ - P.k₁| * δ₁ / 2) * ‖dtL2 φ t‖ ^ 2 +
          P.ρ₁ * (P.k₃ + poincareConst P.L * P.l * |P.k₃ - P.k₁| / (2 * δ₁)) *
            ‖dtL2 w t‖ ^ 2 := by ring

/-- **Lemma 3.2** (`\label{l2s3}`, `\eqref{e2s3}`, `main.tex:516-537`): differential estimate for
`I₂(t)` along a weak solution. -/
theorem multiplierI2_deriv_le {P : BresseParams} {g : ℝ → ℝ}
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∃ c > 0, ∀ t ≥ 0, ∀ ε₀ > 0, ∀ δ₁ > 0, ∃ d₂ : ℝ,
      HasDerivWithinAt (multiplierI2 P φ ψ w) d₂ (Ici 0) t ∧
      d₂ ≤ P.k₁ ^ 2 * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 -
        P.k₃ ^ 2 * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 +
        (c / ε₀) * ‖dtL2 ψ t‖ ^ 2 +
        (ε₀ - P.ρ₁ * P.k₁ + P.l * P.ρ₁ * |P.k₃ - P.k₁| * δ₁ / 2) * ‖dtL2 φ t‖ ^ 2 +
        P.ρ₁ * (P.k₃ + poincareConst P.L * P.l * |P.k₃ - P.k₁| / (2 * δ₁)) *
          ‖dtL2 w t‖ ^ 2 :=
  ⟨cI2 P, lt_of_lt_of_le zero_lt_one (cI2_ge_one P), multiplierI2_deriv_le_explicit hW⟩

/-- Explicit parameter-only constant for Lemma 3.4 (`\label{l4s3}`). -/
noncomputable def cI4 (g : ℝ → ℝ) : ℝ := max 1 (kernelMass g / 4)

lemma cI4_ge_one (g : ℝ → ℝ) : 1 ≤ cI4 g := le_max_left _ _

/-- **Lemma 3.4** (`\label{l4s3}`, `\eqref{e4s3}`, `main.tex:559-577`) with explicit constant
`cI4 g`. -/
theorem multiplierI4_deriv_le_explicit {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∀ t ≥ 0, ∀ δ > 0, ∃ d₄ : ℝ,
      HasDerivWithinAt (multiplierI4 P φ ψ w) d₄ (Ici 0) t ∧
      d₄ ≤ -(P.ρ₁ * ‖dtL2 φ t‖ ^ 2 + P.ρ₂ * ‖dtL2 ψ t‖ ^ 2 + P.ρ₁ * ‖dtL2 w t‖ ^ 2) +
        P.k₁ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
        P.k₃ * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 +
        (P.k₂ + δ - ∫ s in (0 : ℝ)..t, g s) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
        (cI4 g / δ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t := by
  let g₀ := kernelMass g
  intro t ht δ hδ
  let D : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (φ τ) + h1ValL P.L (ψ τ) + P.l • h1ValL P.L (w τ)
  let B : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (w τ) - P.l • h1ValL P.L (φ τ)
  have hd_φ := hasDerivWithinAt_inner_symm_of_partial ht hW.cont_dt_φ
    (fun τ hτ ↦ (hW.diff_φ τ hτ).hasDerivWithinAt)
    ((hW.weak_pde1 (φ t) (hW.mem_φ t ht) t ht).congr
      (fun τ _ ↦ by rw [real_inner_comm (h1ValL P.L (φ t)) (dtL2 φ τ)])
      (by rw [real_inner_comm (h1ValL P.L (φ t)) (dtL2 φ t)]))
  have hd_ψ := hasDerivWithinAt_inner_symm_of_partial ht hW.cont_dt_ψ
    (fun τ hτ ↦ (hW.diff_ψ τ hτ).hasDerivWithinAt)
    ((hW.weak_pde2 (ψ t) (hW.mem_ψ t ht) t ht).congr
      (fun τ _ ↦ by rw [real_inner_comm (h1ValL P.L (ψ t)) (dtL2 ψ τ)])
      (by rw [real_inner_comm (h1ValL P.L (ψ t)) (dtL2 ψ t)]))
  have hd_w := hasDerivWithinAt_inner_symm_of_partial ht hW.cont_dt_w
    (fun τ hτ ↦ (hW.diff_w τ hτ).hasDerivWithinAt)
    ((hW.weak_pde3 (w t) (hW.mem_w t ht) t ht).congr
      (fun τ _ ↦ by rw [real_inner_comm (h1ValL P.L (w t)) (dtL2 w τ)])
      (by rw [real_inner_comm (h1ValL P.L (w t)) (dtL2 w t)]))
  refine ⟨_, ((hd_φ.add hd_ψ).add hd_w).neg.congr
    (fun τ _ ↦ by
      simp only [Pi.neg_apply, Pi.add_apply]
      rw [multiplierI4_def])
    (by
      simp only [Pi.neg_apply, Pi.add_apply]
      rw [multiplierI4_def]), ?_⟩
  let Mg : SpaceL2 P.L := ∫ s in (0 : ℝ)..t, g (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))
  have hmem_split := integral_kernel_inner_h1DerivL_eq hA1 hW.cont_ψ (h1DerivL P.L (ψ t)) ht
  have hid : -((-P.k₁ * ⟪D t, h1DerivL P.L (φ t)⟫_ℝ + P.l * P.k₃ * ⟪B t, h1ValL P.L (φ t)⟫_ℝ +
        P.ρ₁ * ⟪dtL2 φ t, dtL2 φ t⟫_ℝ) +
      (-P.k₂ * ⟪h1DerivL P.L (ψ t), h1DerivL P.L (ψ t)⟫_ℝ - P.k₁ * ⟪D t, h1ValL P.L (ψ t)⟫_ℝ +
        (∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L (ψ t)⟫_ℝ) +
        P.ρ₂ * ⟪dtL2 ψ t, dtL2 ψ t⟫_ℝ) +
      (-P.k₃ * ⟪B t, h1DerivL P.L (w t)⟫_ℝ - P.l * P.k₁ * ⟪D t, h1ValL P.L (w t)⟫_ℝ +
        P.ρ₁ * ⟪dtL2 w t, dtL2 w t⟫_ℝ)) =
      -(P.ρ₁ * ‖dtL2 φ t‖ ^ 2 + P.ρ₂ * ‖dtL2 ψ t‖ ^ 2 + P.ρ₁ * ‖dtL2 w t‖ ^ 2) +
        P.k₁ * ‖D t‖ ^ 2 + P.k₃ * ‖B t‖ ^ 2 +
        (P.k₂ - ∫ s in (0 : ℝ)..t, g s) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
        1 * ⟪h1DerivL P.L (ψ t), Mg⟫_ℝ := by
    rw [hmem_split]
    dsimp only [D, B]
    simp only [real_inner_self_eq_norm_sq, inner_add_left, inner_sub_left, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, norm_add_sq_real, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    rw [real_inner_comm (h1DerivL P.L (φ t)) (h1ValL P.L (ψ t))]
    rw [real_inner_comm (h1DerivL P.L (φ t)) (h1ValL P.L (w t))]
    rw [real_inner_comm (h1ValL P.L (ψ t)) (h1ValL P.L (w t))]
    rw [real_inner_comm (h1DerivL P.L (w t)) (h1ValL P.L (φ t))]
    ring
  rw [← dtL2_def, ← dtL2_def, ← dtL2_def]
  change -((-P.k₁ * ⟪D t, h1DerivL P.L (φ t)⟫_ℝ + P.l * P.k₃ * ⟪B t, h1ValL P.L (φ t)⟫_ℝ +
        P.ρ₁ * ⟪dtL2 φ t, dtL2 φ t⟫_ℝ) +
      (-P.k₂ * ⟪h1DerivL P.L (ψ t), h1DerivL P.L (ψ t)⟫_ℝ - P.k₁ * ⟪D t, h1ValL P.L (ψ t)⟫_ℝ +
        (∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L (ψ t)⟫_ℝ) +
        P.ρ₂ * ⟪dtL2 ψ t, dtL2 ψ t⟫_ℝ) +
      (-P.k₃ * ⟪B t, h1DerivL P.L (w t)⟫_ℝ - P.l * P.k₁ * ⟪D t, h1ValL P.L (w t)⟫_ℝ +
        P.ρ₁ * ⟪dtL2 w t, dtL2 w t⟫_ℝ)) ≤ _
  rw [hid]
  have hy := young_inner_le 1 (h1DerivL P.L (ψ t)) Mg hδ
  have hb := (mul_le_mul_of_nonneg_left (memory_h1DerivL_norm_sq_le hA1 hW.cont_ψ ht)
    (by positivity : 0 ≤ (1 : ℝ) ^ 2 / (4 * δ))).trans
    ((by ring : (1 : ℝ) ^ 2 / (4 * δ) * (g₀ * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t) =
      (g₀ / 4) / δ * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t).le.trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right (1 : ℝ) _) hδ.le)
        (memoryConv_nonneg hA1.nonneg _ ht)))
  dsimp only [D, B, cI4, g₀] at hy hb ⊢; linarith

/-- **Lemma 3.4** (`\label{l4s3}`, `\eqref{e4s3}`, `main.tex:559-577`): differential estimate for
`I₄(t)` along a weak solution. -/
theorem multiplierI4_deriv_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∃ c > 0, ∀ t ≥ 0, ∀ δ > 0, ∃ d₄ : ℝ,
      HasDerivWithinAt (multiplierI4 P φ ψ w) d₄ (Ici 0) t ∧
      d₄ ≤ -(P.ρ₁ * ‖dtL2 φ t‖ ^ 2 + P.ρ₂ * ‖dtL2 ψ t‖ ^ 2 + P.ρ₁ * ‖dtL2 w t‖ ^ 2) +
        P.k₁ * ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
        P.k₃ * ‖h1DerivL P.L (w t) - P.l • h1ValL P.L (φ t)‖ ^ 2 +
        (P.k₂ + δ - ∫ s in (0 : ℝ)..t, g s) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
        (c / δ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t :=
  ⟨cI4 g, lt_of_lt_of_le zero_lt_one (cI4_ge_one g), multiplierI4_deriv_le_explicit hA1 hW⟩

/-- Explicit parameter-only constant for Lemma 3.5 (`\label{l5s3}`). -/
noncomputable def cI5 (g : ℝ → ℝ) : ℝ := max 1 (kernelMass g / 4)

lemma cI5_ge_one (g : ℝ → ℝ) : 1 ≤ cI5 g := le_max_left _ _

/-- **Lemma 3.5** (`\label{l5s3}`, `\eqref{e5s3}`, `main.tex:579-599`) with explicit constant
`cI5 g`. -/
theorem multiplierI5_deriv_le_explicit {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∀ t ≥ 0, ∀ δ > 0, ∀ δ₂ > 0, ∃ d₅ : ℝ,
      HasDerivWithinAt (multiplierI5 P ψ) d₅ (Ici 0) t ∧
      d₅ ≤ P.ρ₂ * ‖dtL2 ψ t‖ ^ 2 +
        (P.k₁ / (2 * δ₂) + (∫ s in (0 : ℝ)..t, g s) + δ - P.k₂) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
        (poincareConst P.L * P.k₁ * δ₂ / 2) *
          ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
        (cI5 g / δ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t := by
  let g₀ := kernelMass g
  intro t ht δ hδ δ₂ hδ₂
  let D : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (φ τ) + h1ValL P.L (ψ τ) + P.l • h1ValL P.L (w τ)
  have hI5_eq : ∀ τ ≥ 0, multiplierI5 P ψ τ = P.ρ₂ * ⟪h1ValL P.L (ψ τ), dtL2 ψ τ⟫_ℝ := fun τ hτ ↦ by
    rw [multiplierI5_def]
    have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL (ψ τ)
      (primH1_mem_dirichletH1 P.hL (hW.mem_dt_ψ τ hτ))
    rw [h1DerivL_primH1] at h; rw [h]; ring
  have hd_ψ := hasDerivWithinAt_inner_symm_of_partial ht hW.cont_dt_ψ
    (fun τ hτ ↦ (hW.diff_ψ τ hτ).hasDerivWithinAt)
    ((hW.weak_pde2 (ψ t) (hW.mem_ψ t ht) t ht).congr
      (fun τ _ ↦ by rw [real_inner_comm (h1ValL P.L (ψ t)) (dtL2 ψ τ)])
      (by rw [real_inner_comm (h1ValL P.L (ψ t)) (dtL2 ψ t)]))
  refine ⟨_, hd_ψ.congr hI5_eq (hI5_eq t ht), ?_⟩
  let Mg : SpaceL2 P.L := ∫ s in (0 : ℝ)..t, g (t - s) • (h1DerivL P.L (ψ t) - h1DerivL P.L (ψ s))
  have hmem_split := integral_kernel_inner_h1DerivL_eq hA1 hW.cont_ψ (h1DerivL P.L (ψ t)) ht
  have hD_mz : D t ∈ MeanZeroL2 P.L :=
    strainD_mem_meanZeroL2 (hW.mem_φ t ht) (hW.mem_ψ t ht) (hW.mem_w t ht)
  have hD_ibp : -P.k₁ * ⟪D t, h1ValL P.L (ψ t)⟫_ℝ =
      P.k₁ * ⟪h1DerivL P.L (ψ t), primL2 P.hL (D t)⟫_ℝ := by
    have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL (ψ t)
      (primH1_mem_dirichletH1 P.hL hD_mz)
    rw [h1ValL_primH1, h1DerivL_primH1] at h
    rw [h, real_inner_comm (D t) (h1ValL P.L (ψ t))]; ring
  have hid : -P.k₂ * ⟪h1DerivL P.L (ψ t), h1DerivL P.L (ψ t)⟫_ℝ - P.k₁ * ⟪D t, h1ValL P.L (ψ t)⟫_ℝ +
      (∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L (ψ t)⟫_ℝ) +
      P.ρ₂ * ⟪dtL2 ψ t, dtL2 ψ t⟫_ℝ =
      P.ρ₂ * ‖dtL2 ψ t‖ ^ 2 + ((∫ s in (0 : ℝ)..t, g s) - P.k₂) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
        P.k₁ * ⟪h1DerivL P.L (ψ t), primL2 P.hL (D t)⟫_ℝ + (-1) * ⟪h1DerivL P.L (ψ t), Mg⟫_ℝ := by
    rw [hmem_split, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    dsimp only [D] at hD_ibp ⊢
    linear_combination hD_ibp
  rw [← dtL2_def]
  change -P.k₂ * ⟪h1DerivL P.L (ψ t), h1DerivL P.L (ψ t)⟫_ℝ - P.k₁ * ⟪D t, h1ValL P.L (ψ t)⟫_ℝ +
      (∫ s in (0 : ℝ)..t, g (t - s) * ⟪h1DerivL P.L (ψ s), h1DerivL P.L (ψ t)⟫_ℝ) +
      P.ρ₂ * ⟪dtL2 ψ t, dtL2 ψ t⟫_ℝ ≤ _
  rw [hid]
  have hy_D : P.k₁ * ⟪h1DerivL P.L (ψ t), primL2 P.hL (D t)⟫_ℝ ≤
      (P.k₁ / (2 * δ₂)) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
        (poincareConst P.L * P.k₁ * δ₂ / 2) * ‖D t‖ ^ 2 := by
    have hpos : 0 < P.k₁ * δ₂ / 2 := mul_pos (mul_pos P.hk₁ hδ₂) (by norm_num)
    have h1 := young_inner_le P.k₁ (primL2 P.hL (D t)) (h1DerivL P.L (ψ t)) hpos
    have h2 : ‖primL2 P.hL (D t)‖ ^ 2 ≤ poincareConst P.L * ‖D t‖ ^ 2 := by
      rw [← h1ValL_primH1]; exact norm_h1ValL_primH1_sq_le P.hL (D t)
    have hid2 : P.k₁ ^ 2 / (4 * (P.k₁ * δ₂ / 2)) = P.k₁ / (2 * δ₂) := by
      field_simp [ne_of_gt P.hk₁, ne_of_gt hδ₂]; ring
    rw [real_inner_comm, hid2] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le]
  have hy_M := young_inner_le (-1) (h1DerivL P.L (ψ t)) Mg hδ
  have hb := (mul_le_mul_of_nonneg_left (memory_h1DerivL_norm_sq_le hA1 hW.cont_ψ ht)
    (by positivity : 0 ≤ (-1 : ℝ) ^ 2 / (4 * δ))).trans
    ((by ring : (-1 : ℝ) ^ 2 / (4 * δ) * (g₀ * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t) =
      (g₀ / 4) / δ * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t).le.trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right (1 : ℝ) _) hδ.le)
        (memoryConv_nonneg hA1.nonneg _ ht)))
  dsimp only [D, cI5, g₀] at hy_D hy_M hb ⊢; linarith

/-- **Lemma 3.5** (`\label{l5s3}`, `\eqref{e5s3}`, `main.tex:579-599`): differential estimate for
`I₅(t)` along a weak solution. -/
theorem multiplierI5_deriv_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH1 P.L} {φ₁ : SpaceL2 P.L}
    {ψ₀ : SpaceH1 P.L} {ψ₁ : SpaceL2 P.L}
    {w₀ : SpaceH1 P.L} {w₁ : SpaceL2 P.L}
    {φ ψ w : ℝ → SpaceH1 P.L}
    (hW : IsWeakSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∃ c > 0, ∀ t ≥ 0, ∀ δ > 0, ∀ δ₂ > 0, ∃ d₅ : ℝ,
      HasDerivWithinAt (multiplierI5 P ψ) d₅ (Ici 0) t ∧
      d₅ ≤ P.ρ₂ * ‖dtL2 ψ t‖ ^ 2 +
        (P.k₁ / (2 * δ₂) + (∫ s in (0 : ℝ)..t, g s) + δ - P.k₂) * ‖h1DerivL P.L (ψ t)‖ ^ 2 +
        (poincareConst P.L * P.k₁ * δ₂ / 2) *
          ‖h1DerivL P.L (φ t) + h1ValL P.L (ψ t) + P.l • h1ValL P.L (w t)‖ ^ 2 +
        (c / δ) * memoryConv g (fun s ↦ h1DerivL P.L (ψ s)) t :=
  ⟨cI5 g, lt_of_lt_of_le zero_lt_one (cI5_ge_one g), multiplierI5_deriv_le_explicit hA1 hW⟩

/-- Explicit parameter-only constant for Lemma 3.3 (`\label{l3s3}`). -/
noncomputable def cI3 (P : BresseParams) : ℝ := max 1 (P.ρ₁ ^ 2 / 4)

lemma cI3_ge_one (P : BresseParams) : 1 ≤ cI3 P := le_max_left _ _

/-- **Lemma 3.3** (`\label{l3s3}`, `\eqref{e3s3}`, `main.tex:539-557`) with explicit constant
`cI3 P`. -/
theorem multiplierI3_deriv_le_explicit {P : BresseParams} {g : ℝ → ℝ}
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∀ t ≥ 0, ∀ ε₀ > 0, ∃ d₃ : ℝ,
      HasDerivWithinAt (multiplierI3 P
        (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ)) (fun τ ↦ h2ToH1L P.L (w τ)))
        d₃ (Ici 0) t ∧
      d₃ ≤ P.l * P.k₁ * ‖h1DerivL P.L (h2ToH1L P.L (φ t)) + h2ValL P.L (ψ t) +
          P.l • h2ValL P.L (w t)‖ ^ 2 -
        (P.l * P.k₃ ^ 2 / P.k₁) * ‖h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h2ValL P.L (φ t)‖ ^ 2 +
        (cI3 P / ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
        (P.l * P.ρ₁ * P.k₃ / P.k₁) * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 +
        (ε₀ - P.l * P.ρ₁) * ‖h1ValL P.L (dtH1 w t)‖ ^ 2 +
        P.ρ₁ * (P.k₃ / P.k₁ - 1) * ⟪h1DerivL P.L (dtH1 φ t), h1ValL P.L (dtH1 w t)⟫_ℝ := by
  intro t ht ε₀ hε₀
  let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
  let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
  let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
  let D : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (φ₁t τ) + h1ValL P.L (ψ₁t τ) + P.l • h1ValL P.L (w₁t τ)
  let B : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (w₁t τ) - P.l • h1ValL P.L (φ₁t τ)
  have hd_D : ∀ τ ≥ 0, HasDerivWithinAt D
      (h1DerivL P.L (dtH1 φ τ) + h1ValL P.L (dtH1 ψ τ) + P.l • h1ValL P.L (dtH1 w τ)) (Ici 0) τ :=
    fun τ hτ ↦ by
      rw [dtH1_def, dtH1_def, dtH1_def]
      exact ((((h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt τ
          (hS.diff_φ τ hτ).hasDerivWithinAt).add
        ((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt τ
          (hS.diff_ψ τ hτ).hasDerivWithinAt)).add
        (((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt τ
          (hS.diff_w τ hτ).hasDerivWithinAt).const_smul P.l))
  have hd_B : ∀ τ ≥ 0, HasDerivWithinAt B
      (h1DerivL P.L (dtH1 w τ) - P.l • h1ValL P.L (dtH1 φ τ)) (Ici 0) τ := fun τ hτ ↦ by
    rw [dtH1_def, dtH1_def]
    exact (((h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt τ
        (hS.diff_w τ hτ).hasDerivWithinAt).sub
      (((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt τ
        (hS.diff_φ τ hτ).hasDerivWithinAt).const_smul P.l))
  have hD_cont : ContinuousOn D (Ici 0) :=
    (((h1DerivL P.L).continuous.comp_continuousOn
        ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_φ)).add
      ((h1ValL P.L).continuous.comp_continuousOn
        ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_ψ))).add
      (((h1ValL P.L).continuous.comp_continuousOn
        ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_w)).const_smul P.l)
  have hB_cont : ContinuousOn B (Ici 0) :=
    ((h1DerivL P.L).continuous.comp_continuousOn
      ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_w)).sub
      (((h1ValL P.L).continuous.comp_continuousOn
        ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_φ)).const_smul P.l)
  have hd1 := hasDerivWithinAt_const_inner (-P.ρ₁) hD_cont hd_D
    (fun τ hτ ↦ (hS.diff2_w τ hτ).hasDerivWithinAt) ht
  have hd2 := hasDerivWithinAt_const_inner (-(P.k₃ * P.ρ₁ / P.k₁)) hB_cont hd_B
    (fun τ hτ ↦ (hS.diff2_φ τ hτ).hasDerivWithinAt) ht
  have hcongr : ∀ τ ≥ 0, -P.ρ₁ * ⟪D τ, h1ValL P.L (dtH1 w τ)⟫_ℝ +
      -(P.k₃ * P.ρ₁ / P.k₁) * ⟪B τ, h1ValL P.L (dtH1 φ τ)⟫_ℝ =
      multiplierI3 P φ₁t ψ₁t w₁t τ := fun τ hτ ↦ by
    rw [multiplierI3_def]
    rw [dtL2_comp_h2ToH1L hS.diff_φ hτ, dtL2_comp_h2ToH1L hS.diff_w hτ]; ring
  refine ⟨_, (hd1.add hd2).congr (fun τ hτ ↦ (hcongr τ hτ).symm) (hcongr t ht).symm, ?_⟩
  rw [← dtL2_def, ← dtL2_def, ← dttL2_def, ← dttL2_def]
  have hpde1 := congrArg (fun u ↦ ⟪B t, u⟫_ℝ) (hS.pde1 t ht)
  have hpde3 := congrArg (fun u ↦ ⟪D t, u⟫_ℝ) (hS.pde3 t ht)
  simp only [inner_sub_right, inner_add_right, inner_smul_right, inner_zero_right] at hpde1 hpde3
  have hibp_wt :=
    inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL (dtH1 w t) (hS.mem_dt_φ t ht)
  let zD : SpaceH1 P.L := h2DerivH1L P.L (φ t) + ψ₁t t + P.l • w₁t t
  have hzD_val : h1ValL P.L zD = D t := by
    dsimp only [zD, D, φ₁t, ψ₁t, w₁t]; rw [map_add, map_add, map_smul, h1ValL_h2DerivH1L]
  have hzD_deriv : h1DerivL P.L zD =
      h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t) := by
    dsimp only [zD, φ₁t, ψ₁t, w₁t]; rw [map_add, map_add, map_smul, h1DerivL_h2DerivH1L]
  have hibp_D : ⟪D t, h2Deriv2L P.L (w t)⟫_ℝ =
      -⟪h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t),
        h1DerivL P.L (w₁t t)⟫_ℝ := by
    have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL zD
      (mem_neumannH2_iff.mp (mem_meanZeroNeumannH2_iff.mp (hS.mem_w t ht)).1)
    rw [hzD_val, hzD_deriv, h1ValL_h2DerivH1L, h1DerivL_h2DerivH1L] at h
    linarith [h]
  have hibp_φ : ⟪h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t),
      h1ValL P.L (φ₁t t)⟫_ℝ = -⟪D t, h1DerivL P.L (φ₁t t)⟫_ℝ := by
    have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL zD
      (mem_dirichletH2_iff.mp (hS.mem_φ t ht))
    rwa [hzD_val, hzD_deriv] at h
  have hcancel : -P.ρ₁ * (⟪h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) +
        P.l • h1ValL P.L (dtH1 w t), h1ValL P.L (dtH1 w t)⟫_ℝ + ⟪D t, dttL2 w t⟫_ℝ) +
      -(P.k₃ * P.ρ₁ / P.k₁) * (⟪h1DerivL P.L (dtH1 w t) - P.l • h1ValL P.L (dtH1 φ t),
        h1ValL P.L (dtH1 φ t)⟫_ℝ + ⟪B t, dttL2 φ t⟫_ℝ) =
      -P.ρ₁ * ⟪h1ValL P.L (dtH1 ψ t), h1ValL P.L (dtH1 w t)⟫_ℝ +
        P.l * P.k₁ * ‖D t‖ ^ 2 - (P.l * P.k₃ ^ 2 / P.k₁) * ‖B t‖ ^ 2 +
        (P.l * P.ρ₁ * P.k₃ / P.k₁) * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 -
        P.l * P.ρ₁ * ‖h1ValL P.L (dtH1 w t)‖ ^ 2 +
        P.ρ₁ * (P.k₃ / P.k₁ - 1) * ⟪h1DerivL P.L (dtH1 φ t), h1ValL P.L (dtH1 w t)⟫_ℝ := by
    have hk₁_ne : P.k₁ ≠ 0 := ne_of_gt P.hk₁
    have hp1 : P.ρ₁ * ⟪B t, dttL2 φ t⟫_ℝ =
        P.k₁ * ⟪B t, h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t)⟫_ℝ +
          P.l * P.k₃ * ⟪B t, B t⟫_ℝ := by
      dsimp only [B, φ₁t, ψ₁t, w₁t] at *
      rw [← h2ValL_apply] at hpde1 ⊢
      simp only [inner_add_right, inner_smul_right, inner_sub_right]
      linear_combination hpde1
    have hp3 : P.ρ₁ * ⟪D t, dttL2 w t⟫_ℝ =
        P.k₃ * (⟪D t, h2Deriv2L P.L (w t)⟫_ℝ - P.l * ⟪D t, h1DerivL P.L (φ₁t t)⟫_ℝ) -
          P.l * P.k₁ * ⟪D t, D t⟫_ℝ := by
      dsimp only [D, φ₁t, ψ₁t, w₁t] at *
      rw [← h2ValL_apply, ← h2ValL_apply] at hpde3 ⊢
      simp only [inner_add_right, inner_smul_right]
      linear_combination hpde3
    have hBZ : ⟪B t, h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t)⟫_ℝ =
        ⟪h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t),
          h1DerivL P.L (w₁t t)⟫_ℝ + P.l * ⟪D t, h1DerivL P.L (φ₁t t)⟫_ℝ := by
      change ⟪h1DerivL P.L (w₁t t) - P.l • h1ValL P.L (φ₁t t),
        h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t)⟫_ℝ = _
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm (_ + _ + _) (h1DerivL P.L (w₁t t)),
        real_inner_comm (_ + _ + _) (h1ValL P.L (φ₁t t)), hibp_φ]
      ring
    have hmul_lhs : -P.ρ₁ * (⟪h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) +
          P.l • h1ValL P.L (dtH1 w t), h1ValL P.L (dtH1 w t)⟫_ℝ + ⟪D t, dttL2 w t⟫_ℝ) +
        -(P.k₃ * P.ρ₁ / P.k₁) * (⟪h1DerivL P.L (dtH1 w t) - P.l • h1ValL P.L (dtH1 φ t),
          h1ValL P.L (dtH1 φ t)⟫_ℝ + ⟪B t, dttL2 φ t⟫_ℝ) =
        -⟪h1DerivL P.L (dtH1 φ t) + h1ValL P.L (dtH1 ψ t) +
          P.l • h1ValL P.L (dtH1 w t), h1ValL P.L (dtH1 w t)⟫_ℝ * P.ρ₁ -
          (P.ρ₁ * ⟪D t, dttL2 w t⟫_ℝ) -
          (P.k₃ * P.ρ₁ / P.k₁) * ⟪h1DerivL P.L (dtH1 w t) - P.l • h1ValL P.L (dtH1 φ t),
            h1ValL P.L (dtH1 φ t)⟫_ℝ -
          (P.k₃ / P.k₁) * (P.ρ₁ * ⟪B t, dttL2 φ t⟫_ℝ) := by
      ring
    rw [hmul_lhs, hp1, hp3, hBZ, hibp_D,
      inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_sub_left, inner_smul_left, RCLike.conj_to_real, hibp_wt,
      real_inner_comm (h1DerivL P.L (dtH1 φ t)) (h1ValL P.L (dtH1 w t))]
    simp only [real_inner_self_eq_norm_sq]
    field_simp [hk₁_ne]; ring
  rw [hcancel]
  have hy := young_inner_le (-P.ρ₁) (h1ValL P.L (dtH1 w t)) (h1ValL P.L (dtH1 ψ t)) hε₀
  rw [real_inner_comm (h1ValL P.L (dtH1 ψ t))] at hy
  have hb := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right (1 : ℝ) (P.ρ₁ ^ 2 / 4)) hε₀.le)
    (sq_nonneg ‖h1ValL P.L (dtH1 ψ t)‖)
  dsimp only [D, B, φ₁t, ψ₁t, w₁t]
  rw [← h2ValL_apply, ← h2ValL_apply, ← h2ValL_apply]
  have hmax : max 1 (P.ρ₁ ^ 2 / 4) = cI3 P := rfl
  rw [hmax] at hb
  linarith [show (-P.ρ₁) ^ 2 / (4 * ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 =
    (P.ρ₁ ^ 2 / 4) / ε₀ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 by ring,
    show -P.ρ₁ * ⟪h1ValL P.L (dtH1 ψ t), h1ValL P.L (dtH1 w t)⟫_ℝ =
      (-P.ρ₁) * ⟪h1ValL P.L (dtH1 ψ t), h1ValL P.L (dtH1 w t)⟫_ℝ by ring]

/-- **Lemma 3.3** (`\label{l3s3}`, `\eqref{e3s3}`, `main.tex:539-557`): differential estimate for
`I₃(t)` along a strong solution. -/
theorem multiplierI3_deriv_le {P : BresseParams} {g : ℝ → ℝ}
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∃ c > 0, ∀ t ≥ 0, ∀ ε₀ > 0, ∃ d₃ : ℝ,
      HasDerivWithinAt (multiplierI3 P
        (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ)) (fun τ ↦ h2ToH1L P.L (w τ)))
        d₃ (Ici 0) t ∧
      d₃ ≤ P.l * P.k₁ * ‖h1DerivL P.L (h2ToH1L P.L (φ t)) + h2ValL P.L (ψ t) +
          P.l • h2ValL P.L (w t)‖ ^ 2 -
        (P.l * P.k₃ ^ 2 / P.k₁) * ‖h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h2ValL P.L (φ t)‖ ^ 2 +
        (c / ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
        (P.l * P.ρ₁ * P.k₃ / P.k₁) * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 +
        (ε₀ - P.l * P.ρ₁) * ‖h1ValL P.L (dtH1 w t)‖ ^ 2 +
        P.ρ₁ * (P.k₃ / P.k₁ - 1) * ⟪h1DerivL P.L (dtH1 φ t), h1ValL P.L (dtH1 w t)⟫_ℝ :=
  ⟨cI3 P, lt_of_lt_of_le zero_lt_one (cI3_ge_one P), multiplierI3_deriv_le_explicit hS⟩

private lemma multiplierI6_deriv_alg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k₁ k₂ k₃ ρ₁ ρ₂ l g₀ gt : ℝ} (hk₁ : k₁ ≠ 0)
    {D B ψx ψxx ψxx_g zDx Cψ Mg Mg' vφ vψ vw dφt dψt aφ aψ : E}
    (hibp_k2 : ⟪ψxx, D⟫_ℝ + ⟪zDx, ψx⟫_ℝ = 0)
    (hibp_mem : ⟪ψxx_g, D⟫_ℝ + ⟪zDx, Cψ⟫_ℝ = 0)
    (hibp_dt : ⟪dψt, vφ⟫_ℝ = -⟪vψ, dφt⟫_ℝ)
    (hp1a : ρ₁ * ⟪ψx, aφ⟫_ℝ = k₁ * ⟪ψx, zDx⟫_ℝ + l * k₃ * ⟪ψx, B⟫_ℝ)
    (hp1b : ρ₁ * ⟪Cψ, aφ⟫_ℝ = k₁ * ⟪Cψ, zDx⟫_ℝ + l * k₃ * ⟪Cψ, B⟫_ℝ)
    (hp2 : ρ₂ * ⟪D, aψ⟫_ℝ = k₂ * ⟪D, ψxx⟫_ℝ - k₁ * ⟪D, D⟫_ℝ - ⟪D, ψxx_g⟫_ℝ)
    (hC_inner : ⟪Cψ, B⟫_ℝ = g₀ * ⟪B, ψx⟫_ℝ - ⟪B, Mg⟫_ℝ) :
    ρ₂ * (⟪aψ, D⟫_ℝ + ⟪vψ, dφt + vψ + l • vw⟫_ℝ) +
      (k₂ * ρ₁ / k₁) * (⟪aφ, ψx⟫_ℝ + ⟪vφ, dψt⟫_ℝ) +
      (-(ρ₁ / k₁) * ⟪aφ, Cψ⟫_ℝ +
        -(ρ₁ / k₁) * (gt * ⟪vφ, ψx⟫_ℝ - ⟪vφ, Mg'⟫_ℝ)) =
    -k₁ * ‖D‖ ^ 2 + ρ₂ * ‖vψ‖ ^ 2 + l * ρ₂ * ⟪vψ, vw⟫_ℝ +
      (l * k₂ * k₃ / k₁) * ⟪B, ψx⟫_ℝ -
      (l * k₃ / k₁) * g₀ * ⟪B, ψx⟫_ℝ +
      (l * k₃ / k₁) * ⟪B, Mg⟫_ℝ -
      (ρ₁ / k₁ * gt) * ⟪vφ, ψx⟫_ℝ +
      (ρ₁ / k₁) * ⟪vφ, Mg'⟫_ℝ +
      (k₂ * ρ₁ / k₁ - ρ₂) * ⟪vφ, dψt⟫_ℝ := by
  have h1 : ⟪ψx, zDx⟫_ℝ = -⟪D, ψxx⟫_ℝ := by
    rw [real_inner_comm zDx ψx, real_inner_comm ψxx D]; linarith [hibp_k2]
  have h2 : ⟪Cψ, zDx⟫_ℝ = -⟪D, ψxx_g⟫_ℝ := by
    rw [real_inner_comm zDx Cψ, real_inner_comm ψxx_g D]; linarith [hibp_mem]
  have hdt : ⟪vψ, dφt⟫_ℝ = -⟪vφ, dψt⟫_ℝ := by
    rw [real_inner_comm dψt vφ]; linarith [hibp_dt]
  have ha1 : ⟪aψ, D⟫_ℝ = ⟪D, aψ⟫_ℝ := real_inner_comm _ _
  have ha2 : ⟪aφ, ψx⟫_ℝ = ⟪ψx, aφ⟫_ℝ := real_inner_comm _ _
  have ha3 : ⟪aφ, Cψ⟫_ℝ = ⟪Cψ, aφ⟫_ℝ := real_inner_comm _ _
  have hb : ⟪ψx, B⟫_ℝ = ⟪B, ψx⟫_ℝ := real_inner_comm _ _
  have hd : ⟪D, D⟫_ℝ = ‖D‖ ^ 2 := real_inner_self_eq_norm_sq D
  have hv : ⟪vψ, vψ⟫_ℝ = ‖vψ‖ ^ 2 := real_inner_self_eq_norm_sq vψ
  rw [inner_add_right, inner_add_right, inner_smul_right, hdt, ha1, ha2, ha3, hv]
  have hre : ρ₂ * (⟪D, aψ⟫_ℝ + (-⟪vφ, dψt⟫_ℝ + ‖vψ‖ ^ 2 + l * ⟪vψ, vw⟫_ℝ)) +
      (k₂ * ρ₁ / k₁) * (⟪ψx, aφ⟫_ℝ + ⟪vφ, dψt⟫_ℝ) +
      (-(ρ₁ / k₁) * ⟪Cψ, aφ⟫_ℝ + -(ρ₁ / k₁) * (gt * ⟪vφ, ψx⟫_ℝ - ⟪vφ, Mg'⟫_ℝ)) =
      ρ₂ * ⟪D, aψ⟫_ℝ + ρ₂ * (-⟪vφ, dψt⟫_ℝ + ‖vψ‖ ^ 2 + l * ⟪vψ, vw⟫_ℝ) +
      (k₂ / k₁) * (ρ₁ * ⟪ψx, aφ⟫_ℝ) + (k₂ * ρ₁ / k₁) * ⟪vφ, dψt⟫_ℝ -
      (1 / k₁) * (ρ₁ * ⟪Cψ, aφ⟫_ℝ) - (ρ₁ / k₁ * gt) * ⟪vφ, ψx⟫_ℝ +
      (ρ₁ / k₁) * ⟪vφ, Mg'⟫_ℝ := by ring
  rw [hre, hp2, hp1a, hp1b, hC_inner, h1, h2, hb, hd]
  field_simp [hk₁]; ring

private lemma multiplierI6_hasDerivWithinAt {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    {t : ℝ} (ht : 0 ≤ t) :
    let D := h1DerivL P.L (h2ToH1L P.L (φ t)) + h2ValL P.L (ψ t) + P.l • h2ValL P.L (w t)
    let B := h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h2ValL P.L (φ t)
    let Mg := ∫ s in (0 : ℝ)..t, g (t - s) •
      (h1DerivL P.L (h2ToH1L P.L (ψ t)) - h1DerivL P.L (h2ToH1L P.L (ψ s)))
    let Mg' := ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) •
      (h1DerivL P.L (h2ToH1L P.L (ψ t)) - h1DerivL P.L (h2ToH1L P.L (ψ s)))
    HasDerivWithinAt (multiplierI6 P g
      (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ)) (fun τ ↦ h2ToH1L P.L (w τ)))
      (-P.k₁ * ‖D‖ ^ 2 + P.ρ₂ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
        P.l * P.ρ₂ * ⟪h1ValL P.L (dtH1 ψ t), h1ValL P.L (dtH1 w t)⟫_ℝ +
        (P.l * P.k₂ * P.k₃ / P.k₁) * ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ -
        (P.l * P.k₃ / P.k₁) * (∫ s in (0 : ℝ)..t, g s) *
          ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
        (P.l * P.k₃ / P.k₁) * ⟪B, Mg⟫_ℝ -
        (P.ρ₁ / P.k₁ * g t) * ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
        (P.ρ₁ / P.k₁) * ⟪h1ValL P.L (dtH1 φ t), Mg'⟫_ℝ +
        (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) * ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ)
      (Ici 0) t := by
  let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
  let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
  let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
  let D : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (φ₁t τ) + h1ValL P.L (ψ₁t τ) + P.l • h1ValL P.L (w₁t τ)
  let B : ℝ → SpaceL2 P.L := fun τ ↦
    h1DerivL P.L (w₁t τ) - P.l • h1ValL P.L (φ₁t τ)
  have hdt_step : ∀ {f : ℝ → SpaceH2 P.L},
      DifferentiableOn ℝ (fun τ ↦ h2ToH1L P.L (f τ)) (Ici 0) →
      ∀ τ ≥ 0, HasDerivWithinAt (fun τ ↦ h2ToH1L P.L (f τ)) (dtH1 f τ) (Ici 0) τ :=
    fun hf τ hτ ↦ by rw [dtH1_def]; exact (hf τ hτ).hasDerivWithinAt
  have hd_D : ∀ τ ≥ 0, HasDerivWithinAt D
      (h1DerivL P.L (dtH1 φ τ) + h1ValL P.L (dtH1 ψ τ) + P.l • h1ValL P.L (dtH1 w τ)) (Ici 0) τ :=
    fun τ hτ ↦
      ((((h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt τ (hdt_step hS.diff_φ τ hτ)).add
        ((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt τ (hdt_step hS.diff_ψ τ hτ))).add
        (((h1ValL P.L).hasFDerivAt.comp_hasDerivWithinAt τ
          (hdt_step hS.diff_w τ hτ)).const_smul P.l))
  have hD_cont : ContinuousOn D (Ici 0) :=
    (((h1DerivL P.L).continuous.comp_continuousOn
        ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_φ)).add
      ((h1ValL P.L).continuous.comp_continuousOn
        ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_ψ))).add
      (((h1ValL P.L).continuous.comp_continuousOn
        ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_w)).const_smul P.l)
  have hd1 := hasDerivWithinAt_const_inner P.ρ₂
    ((h1ValL P.L).continuous.comp_continuousOn hS.cont_dt_ψ)
    (fun τ hτ ↦ (hS.diff2_ψ τ hτ).hasDerivWithinAt) hd_D ht
  have hd2 := hasDerivWithinAt_const_inner (P.k₂ * P.ρ₁ / P.k₁)
    ((h1ValL P.L).continuous.comp_continuousOn hS.cont_dt_φ)
    (fun τ hτ ↦ (hS.diff2_φ τ hτ).hasDerivWithinAt)
    (fun τ hτ ↦ (h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt τ (hdt_step hS.diff_ψ τ hτ)) ht
  let u : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (ψ₁t s)
  let u' : ℝ → SpaceL2 P.L := fun s ↦ h1DerivL P.L (dtH1 ψ s)
  have hu_cont : ContinuousOn u (Ici 0) :=
    (h1DerivL P.L).continuous.comp_continuousOn
      ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_ψ)
  have hu'_cont : ContinuousOn u' (Ici 0) :=
    (h1DerivL P.L).continuous.comp_continuousOn hS.cont_dt_ψ
  have hdu : ∀ τ ≥ 0, HasDerivWithinAt u (u' τ) (Ici 0) τ := fun τ hτ ↦
    (h1DerivL P.L).hasFDerivAt.comp_hasDerivWithinAt τ (hdt_step hS.diff_ψ τ hτ)
  let Cψ : ℝ → SpaceL2 P.L := fun τ ↦ ∫ s in (0 : ℝ)..τ, g (τ - s) • u s
  let Mg : SpaceL2 P.L := ∫ s in (0 : ℝ)..t, g (t - s) • (u t - u s)
  let Mg' : SpaceL2 P.L := ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) • (u t - u s)
  have hd3_1 : HasDerivWithinAt (fun τ ↦ -(P.ρ₁ / P.k₁) * ⟪h1ValL P.L (dtH1 φ τ), Cψ t⟫_ℝ)
      (-(P.ρ₁ / P.k₁) * ⟪dttL2 φ t, Cψ t⟫_ℝ) (Ici 0) t := by
    have h := ((innerSL ℝ (Cψ t)).hasFDerivAt.comp_hasDerivWithinAt t
      (hS.diff2_φ t ht).hasDerivWithinAt).const_mul (-(P.ρ₁ / P.k₁))
    refine (h.congr (fun _ _ ↦ by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
      (by rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])).congr_deriv ?_
    rw [innerSL_apply_apply, real_inner_comm, dttL2_def, dtL2_def]
  have hd3 := hasDerivWithinAt_inner_of_weak_partial ht
    ((h1ValL P.L).continuous.comp_continuousOn hS.cont_dt_φ) hd3_1
    (hasDerivWithinAt_inner_conv hA1 (h1ValL P.L (dtH1 φ t)) hu_cont hu'_cont hdu ht)
    (norm_slope_conv_eventually_le hA1 hu_cont hu'_cont hdu ht)
  have hcongr : ∀ τ ≥ 0, P.ρ₂ * ⟪h1ValL P.L (dtH1 ψ τ), D τ⟫_ℝ +
      (P.k₂ * P.ρ₁ / P.k₁) * ⟪h1ValL P.L (dtH1 φ τ), h1DerivL P.L (ψ₁t τ)⟫_ℝ +
      -(P.ρ₁ / P.k₁) * ⟪h1ValL P.L (dtH1 φ τ), Cψ τ⟫_ℝ =
      multiplierI6 P g φ₁t ψ₁t w₁t τ := fun τ hτ ↦ by
    rw [multiplierI6_def]
    rw [dtL2_comp_h2ToH1L hS.diff_φ hτ, dtL2_comp_h2ToH1L hS.diff_ψ hτ]; ring
  refine ((hd1.add hd2).add hd3).congr (fun τ hτ ↦ (hcongr τ hτ).symm) (hcongr t ht).symm
    |>.congr_deriv ?_
  let zD : SpaceH1 P.L := h2DerivH1L P.L (φ t) + ψ₁t t + P.l • w₁t t
  have hzD_val : h1ValL P.L zD = D t := by
    dsimp only [zD, D, φ₁t, ψ₁t, w₁t]; rw [map_add, map_add, map_smul, h1ValL_h2DerivH1L]
  have hzD_deriv : h1DerivL P.L zD =
      h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t) := by
    dsimp only [zD, φ₁t, ψ₁t, w₁t]; rw [map_add, map_add, map_smul, h1DerivL_h2DerivH1L]
  have hibp_k2 : ⟪h2Deriv2L P.L (ψ t), D t⟫_ℝ +
      ⟪h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t),
        h1DerivL P.L (ψ₁t t)⟫_ℝ = 0 := by
    have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL zD
      (mem_neumannH2_iff.mp (mem_meanZeroNeumannH2_iff.mp (hS.mem_ψ t ht)).1)
    rw [hzD_val, hzD_deriv, h1ValL_h2DerivH1L, h1DerivL_h2DerivH1L] at h
    rw [real_inner_comm (D t) (h2Deriv2L P.L (ψ t)), h]; ring
  have hibp_mem : ⟪∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (ψ s), D t⟫_ℝ +
      ⟪h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t), Cψ t⟫_ℝ = 0 := by
    have hcont1 : ContinuousOn (fun s ↦ g (t - s) • h2Deriv2L P.L (ψ s)) (Icc 0 t) :=
      (hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul
        ((h2Deriv2L P.L).continuous.comp_continuousOn (hS.cont_ψ.mono Icc_subset_Ici_self))
    have hcont2 : ContinuousOn (fun s ↦ g (t - s) • u s) (Icc 0 t) :=
      (hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul
        (hu_cont.mono Icc_subset_Ici_self)
    have hint1 : IntervalIntegrable (fun s ↦ g (t - s) • h2Deriv2L P.L (ψ s)) volume 0 t :=
      hcont1.intervalIntegrable_of_Icc ht
    have hint2 : IntervalIntegrable (fun s ↦ g (t - s) • u s) volume 0 t :=
      hcont2.intervalIntegrable_of_Icc ht
    have hint1_ip : IntervalIntegrable
        (fun s ↦ (innerSL ℝ (D t)) (g (t - s) • h2Deriv2L P.L (ψ s))) volume 0 t :=
      ((innerSL ℝ (D t)).continuous.comp_continuousOn hcont1).intervalIntegrable_of_Icc ht
    have hint2_ip : IntervalIntegrable
        (fun s ↦ (innerSL ℝ (h1DerivL P.L zD)) (g (t - s) • u s)) volume 0 t :=
      ((innerSL ℝ (h1DerivL P.L zD)).continuous.comp_continuousOn
        hcont2).intervalIntegrable_of_Icc ht
    rw [real_inner_comm (D t) (∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (ψ s)),
      ← innerSL_apply_apply ℝ (D t),
      ← (innerSL ℝ (D t)).intervalIntegral_comp_comm hint1,
      ← hzD_deriv,
      ← innerSL_apply_apply ℝ (h1DerivL P.L zD),
      ← (innerSL ℝ (h1DerivL P.L zD)).intervalIntegral_comp_comm hint2,
      ← intervalIntegral.integral_add hint1_ip hint2_ip]
    have hzero : ∀ s ∈ uIcc 0 t, (innerSL ℝ (D t)) (g (t - s) • h2Deriv2L P.L (ψ s)) +
        (innerSL ℝ (h1DerivL P.L zD)) (g (t - s) • u s) = 0 := by
      intro s hs; rw [uIcc_of_le ht] at hs; simp only [innerSL_apply_apply, inner_smul_right]
      have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL zD
        (mem_neumannH2_iff.mp (mem_meanZeroNeumannH2_iff.mp (hS.mem_ψ s hs.1)).1)
      rw [hzD_val, h1ValL_h2DerivH1L, h1DerivL_h2DerivH1L] at h
      dsimp only [u, ψ₁t]; rw [h]; ring
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  have hibp_dt :=
    inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 P.hL (dtH1 ψ t) (hS.mem_dt_φ t ht)
  have hpde1_ψ := congrArg (fun x ↦ ⟪h1DerivL P.L (ψ₁t t), x⟫_ℝ) (hS.pde1 t ht)
  have hpde1_C := congrArg (fun x ↦ ⟪Cψ t, x⟫_ℝ) (hS.pde1 t ht)
  have hpde2_D := congrArg (fun x ↦ ⟪D t, x⟫_ℝ) (hS.pde2 t ht)
  simp only [inner_sub_right, inner_add_right, inner_smul_right,
    inner_zero_right] at hpde1_ψ hpde1_C hpde2_D
  have hk₁_ne : P.k₁ ≠ 0 := ne_of_gt P.hk₁
  have hp1a : P.ρ₁ * ⟪h1DerivL P.L (ψ₁t t), dttL2 φ t⟫_ℝ =
      P.k₁ * ⟪h1DerivL P.L (ψ₁t t),
        h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t)⟫_ℝ +
        P.l * P.k₃ * ⟪h1DerivL P.L (ψ₁t t), B t⟫_ℝ := by
    dsimp only [B, φ₁t, ψ₁t, w₁t] at *
    rw [h2ValL_apply] at hpde1_ψ
    simp only [inner_add_right, inner_smul_right, inner_sub_right]
    linear_combination hpde1_ψ
  have hp1b : P.ρ₁ * ⟪Cψ t, dttL2 φ t⟫_ℝ =
      P.k₁ * ⟪Cψ t,
        h2Deriv2L P.L (φ t) + h1DerivL P.L (ψ₁t t) + P.l • h1DerivL P.L (w₁t t)⟫_ℝ +
        P.l * P.k₃ * ⟪Cψ t, B t⟫_ℝ := by
    dsimp only [B, φ₁t, ψ₁t, w₁t] at *
    rw [h2ValL_apply] at hpde1_C
    simp only [inner_add_right, inner_smul_right, inner_sub_right]
    linear_combination hpde1_C
  have hp2 : P.ρ₂ * ⟪D t, dttL2 ψ t⟫_ℝ =
      P.k₂ * ⟪D t, h2Deriv2L P.L (ψ t)⟫_ℝ - P.k₁ * ⟪D t, D t⟫_ℝ -
        ⟪D t, ∫ s in (0 : ℝ)..t, g (t - s) • h2Deriv2L P.L (ψ s)⟫_ℝ := by
    dsimp only [D, φ₁t, ψ₁t, w₁t] at *
    rw [← h2ValL_apply, ← h2ValL_apply] at hpde2_D ⊢
    simp only [inner_add_right, inner_smul_right]
    linear_combination hpde2_D
  have hC_inner : ⟪Cψ t, B t⟫_ℝ =
      (∫ s in (0 : ℝ)..t, g s) * ⟪B t, h1DerivL P.L (ψ₁t t)⟫_ℝ - ⟪B t, Mg⟫_ℝ := by
    have hMg_eq : Mg = (∫ s in (0 : ℝ)..t, g s) • u t - Cψ t := by
      dsimp only [Mg, Cψ]
      have hint_a : IntervalIntegrable (fun s ↦ g (t - s) • u t) volume 0 t :=
        ((hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
          fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul
          continuousOn_const).intervalIntegrable_of_Icc ht
      have hint_b : IntervalIntegrable (fun s ↦ g (t - s) • u s) volume 0 t :=
        ((hA1.continuousOn.comp (continuousOn_const.sub continuousOn_id)
          fun _ (hs : _ ∈ Icc 0 t) ↦ sub_nonneg.mpr hs.2).smul
          (hu_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
      have hsub2 : ∀ s, g (t - s) • (u t - u s) = g (t - s) • u t - g (t - s) • u s :=
        fun _ ↦ smul_sub _ _ _
      simp_rw [hsub2, intervalIntegral.integral_sub hint_a hint_b]
      have hconst : (∫ s in (0 : ℝ)..t, g (t - s) • u t) = (∫ s in (0 : ℝ)..t, g s) • u t := by
        rw [intervalIntegral.integral_smul_const]
        have hcomp := intervalIntegral.integral_comp_sub_left g t (a := 0) (b := t)
        simp only [sub_self, sub_zero] at hcomp
        rw [hcomp]
      rw [hconst]
    have hsub' : Cψ t = (∫ s in (0 : ℝ)..t, g s) • u t - Mg := by
      rw [hMg_eq]; abel
    rw [hsub', inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    dsimp only [u]
    rw [real_inner_comm (B t) (h1DerivL P.L (ψ₁t t)), real_inner_comm (B t) Mg]
  have hd_dt_ψ : derivWithin (fun t ↦ h1ValL P.L (dtH1 ψ t)) (Ici 0) t = dttL2 ψ t := by
    rw [dttL2_def, dtL2_def]
  have hd_dt_φ : derivWithin (fun t ↦ h1ValL P.L (dtH1 φ t)) (Ici 0) t = dttL2 φ t := by
    rw [dttL2_def, dtL2_def]
  dsimp only [Function.comp_apply]
  rw [hd_dt_ψ, hd_dt_φ,
    show (∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) • (u t - u s)) = Mg' from rfl,
    show u t = h1DerivL P.L (ψ₁t t) from rfl,
    multiplierI6_deriv_alg hk₁_ne hibp_k2 hibp_mem hibp_dt hp1a hp1b hp2 hC_inner]
  dsimp only [D, B, φ₁t, ψ₁t, w₁t, u, Mg, Mg']
  rw [← h2ValL_apply, ← h2ValL_apply, ← h2ValL_apply]

/-- Explicit parameter-only constant for Lemma 3.6 (`\label{l6s3}`). -/
noncomputable def cI6 (P : BresseParams) (g : ℝ → ℝ) : ℝ :=
  max 1 (P.ρ₂ + (P.l * P.ρ₂) ^ 2 / 4 +
    ((P.l * P.k₃ / P.k₁) ^ 2 / 4) * kernelMass g +
    ((P.ρ₁ / P.k₁) ^ 2 / 2) * g 0)

lemma cI6_ge_one (P : BresseParams) (g : ℝ → ℝ) : 1 ≤ cI6 P g := le_max_left _ _

/-- **Lemma 3.6** (`\label{l6s3}`, `\eqref{e6s3}`, `main.tex:601-637`) with explicit constant
`cI6 P g`. -/
theorem multiplierI6_deriv_le_explicit {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∀ t ≥ 0, ∀ ε₀ > 0, ε₀ ≤ 1 → ∀ ε₁ > 0, ∀ ε₂ > 0, ∀ δ > 0, ∃ d₆ : ℝ,
      HasDerivWithinAt (multiplierI6 P g
        (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ)) (fun τ ↦ h2ToH1L P.L (w τ)))
        d₆ (Ici 0) t ∧
      d₆ ≤ -P.k₁ * ‖h1DerivL P.L (h2ToH1L P.L (φ t)) + h2ValL P.L (ψ t) +
          P.l • h2ValL P.L (w t)‖ ^ 2 +
        (P.l * P.k₂ * P.k₃ * ε₁ / (2 * P.k₁) +
          (P.l * P.k₃ * ε₂ / (2 * P.k₁)) * (∫ s in (0 : ℝ)..t, g s) + δ) *
          ‖h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h2ValL P.L (φ t)‖ ^ 2 +
        δ * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 +
        (P.l * P.k₂ * P.k₃ / (2 * P.k₁ * ε₁) +
          (P.l * P.k₃ / (2 * P.k₁ * ε₂)) * (∫ s in (0 : ℝ)..t, g s) + (cI6 P g / δ) * g t) *
          ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2 +
        ε₀ * ‖h1ValL P.L (dtH1 w t)‖ ^ 2 +
        (cI6 P g / ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
        (cI6 P g / δ) * (memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t -
          memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) +
        (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) * ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ := by
  let g₀ := kernelMass g
  let A₁ := P.ρ₂ + (P.l * P.ρ₂) ^ 2 / 4
  let A₂ := ((P.l * P.k₃ / P.k₁) ^ 2 / 4) * g₀
  let A₃ := ((P.ρ₁ / P.k₁) ^ 2 / 2) * g 0
  let c : ℝ := cI6 P g
  have hA1_nn : 0 ≤ A₁ := by have := P.hρ₂; positivity
  have hA2_nn : 0 ≤ A₂ := by have := hA1.kernelMass_nonneg; positivity
  have hA3_nn : 0 ≤ A₃ := by have := hA1.zero_pos; positivity
  intro t ht ε₀ hε₀ hε₀1 ε₁ hε₁ ε₂ hε₂ δ hδ
  refine ⟨_, multiplierI6_hasDerivWithinAt hA1 hS ht, ?_⟩
  let D : SpaceL2 P.L :=
    h1DerivL P.L (h2ToH1L P.L (φ t)) + h2ValL P.L (ψ t) + P.l • h2ValL P.L (w t)
  let B : SpaceL2 P.L :=
    h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h2ValL P.L (φ t)
  let Mg : SpaceL2 P.L := ∫ s in (0 : ℝ)..t, g (t - s) •
    (h1DerivL P.L (h2ToH1L P.L (ψ t)) - h1DerivL P.L (h2ToH1L P.L (ψ s)))
  let Mg' : SpaceL2 P.L := ∫ s in (0 : ℝ)..t, kernelDeriv g (t - s) •
    (h1DerivL P.L (h2ToH1L P.L (ψ t)) - h1DerivL P.L (h2ToH1L P.L (ψ s)))
  have hk₁_ne : P.k₁ ≠ 0 := ne_of_gt P.hk₁
  have hy_ψw : P.l * P.ρ₂ * ⟪h1ValL P.L (dtH1 ψ t), h1ValL P.L (dtH1 w t)⟫_ℝ ≤
      ε₀ * ‖h1ValL P.L (dtH1 w t)‖ ^ 2 +
        (P.l * P.ρ₂) ^ 2 / (4 * ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 := by
    rw [real_inner_comm (h1ValL P.L (dtH1 w t)) (h1ValL P.L (dtH1 ψ t))]
    exact young_inner_le (P.l * P.ρ₂) (h1ValL P.L (dtH1 w t)) (h1ValL P.L (dtH1 ψ t)) hε₀
  have hpos_B1 : 0 < P.l * P.k₂ * P.k₃ * ε₁ / (2 * P.k₁) := by
    have := P.hl; have := P.hk₂; have := P.hk₃; have := P.hk₁; positivity
  have hy_B1 := young_inner_le (P.l * P.k₂ * P.k₃ / P.k₁) B (h1DerivL P.L (h2ToH1L P.L (ψ t)))
    hpos_B1
  have hid_B1 : (P.l * P.k₂ * P.k₃ / P.k₁) ^ 2 /
      (4 * (P.l * P.k₂ * P.k₃ * ε₁ / (2 * P.k₁))) = P.l * P.k₂ * P.k₃ / (2 * P.k₁ * ε₁) := by
    field_simp [ne_of_gt P.hl, ne_of_gt P.hk₂, ne_of_gt P.hk₃, hk₁_ne, ne_of_gt hε₁]; ring
  rw [hid_B1] at hy_B1
  have hpos_B2 : 0 ≤ P.l * P.k₃ / P.k₁ * ∫ s in (0 : ℝ)..t, g s :=
    mul_nonneg (by have := P.hl; have := P.hk₃; have := P.hk₁; positivity)
      (intervalIntegral.integral_nonneg ht fun s hs ↦ hA1.nonneg s hs.1)
  have hy_B2 := young_abs_mul_inner_le ((P.l * P.k₃ / P.k₁) * ∫ s in (0 : ℝ)..t, g s) (-1)
    hpos_B2 hε₂ B (h1DerivL P.L (h2ToH1L P.L (ψ t)))
  rw [abs_neg, abs_one, mul_one] at hy_B2
  have hy_BM := young_inner_le (P.l * P.k₃ / P.k₁) B Mg hδ
  have hy_gt := young_inner_le (-(P.ρ₁ / P.k₁ * g t))
    (h1ValL P.L (dtH1 φ t)) (h1DerivL P.L (h2ToH1L P.L (ψ t))) (half_pos hδ)
  have hy_Mg' := young_inner_le (P.ρ₁ / P.k₁) (h1ValL P.L (dtH1 φ t)) Mg' (half_pos hδ)
  have hMg_sq := memory_h1DerivL_norm_sq_le hA1
    ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_ψ) ht
  have hMg'_sq := memory_kernelDeriv_h1DerivL_norm_sq_le hA1
    ((h2ToH1L P.L).continuous.comp_continuousOn hS.cont_ψ) ht
  have hc_ge_sum : A₁ + A₂ + A₃ ≤ c := by
    change P.ρ₂ + (P.l * P.ρ₂) ^ 2 / 4 +
      ((P.l * P.k₃ / P.k₁) ^ 2 / 4) * g₀ + ((P.ρ₁ / P.k₁) ^ 2 / 2) * g 0 ≤
      max 1 (P.ρ₂ + (P.l * P.ρ₂) ^ 2 / 4 +
        ((P.l * P.k₃ / P.k₁) ^ 2 / 4) * g₀ + ((P.ρ₁ / P.k₁) ^ 2 / 2) * g 0)
    exact le_max_right _ _
  have hc1 : A₁ ≤ c := by linarith
  have hc2 : A₂ ≤ c := by linarith
  have hc3 : A₃ ≤ c := by linarith
  have hb_ψt : P.ρ₂ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
      (P.l * P.ρ₂) ^ 2 / (4 * ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 ≤
      (c / ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 := by
    have h1 : P.ρ₂ ≤ P.ρ₂ / ε₀ := (le_div_iff₀ hε₀).mpr (mul_le_of_le_one_right P.hρ₂.le hε₀1)
    have hcoeff : P.ρ₂ + (P.l * P.ρ₂) ^ 2 / (4 * ε₀) ≤ c / ε₀ :=
      calc P.ρ₂ + (P.l * P.ρ₂) ^ 2 / (4 * ε₀)
          ≤ P.ρ₂ / ε₀ + (P.l * P.ρ₂) ^ 2 / (4 * ε₀) := add_le_add h1 le_rfl
        _ = A₁ / ε₀ := by dsimp [A₁]; ring
        _ ≤ c / ε₀ := div_le_div_of_nonneg_right hc1 hε₀.le
    calc P.ρ₂ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
          (P.l * P.ρ₂) ^ 2 / (4 * ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2
        = (P.ρ₂ + (P.l * P.ρ₂) ^ 2 / (4 * ε₀)) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 := by ring
      _ ≤ (c / ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hb_gt : (-(P.ρ₁ / P.k₁ * g t)) ^ 2 / (4 * (δ / 2)) *
      ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2 ≤
      (c / δ) * g t * ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2 := by
    have hgt_nn := hA1.nonneg t ht
    have h1 : ((P.ρ₁ / P.k₁) ^ 2 / 2) * g t ≤ A₃ :=
      mul_le_mul_of_nonneg_left (hA1.antitone le_rfl ht ht) (by positivity)
    have h2 : (-(P.ρ₁ / P.k₁ * g t)) ^ 2 / (4 * (δ / 2)) ≤ (c / δ) * g t :=
      calc (-(P.ρ₁ / P.k₁ * g t)) ^ 2 / (4 * (δ / 2))
          = ((((P.ρ₁ / P.k₁) ^ 2 / 2) * g t) / δ) * g t := by ring
        _ ≤ (c / δ) * g t :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h1.trans hc3) hδ.le) hgt_nn
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hb_M : (P.l * P.k₃ / P.k₁) ^ 2 / (4 * δ) * ‖Mg‖ ^ 2 +
      (P.ρ₁ / P.k₁) ^ 2 / (4 * (δ / 2)) * ‖Mg'‖ ^ 2 ≤
      (c / δ) * (memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t -
        memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) := by
    have hmc_g_nn := memoryConv_nonneg hA1.nonneg (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) ht
    have hmc_gd_nn : 0 ≤
        -memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t := by
      have hneg_eq : memoryConv (fun r ↦ -kernelDeriv g r)
          (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t =
          -memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t := by
        rw [memoryConv_def, memoryConv_def, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by simp
      rw [← hneg_eq]
      exact memoryConv_nonneg (fun s hs ↦ neg_nonneg.mpr (hA1.kernelDeriv_nonpos hs)) _ ht
    have ha_id : (P.l * P.k₃ / P.k₁) ^ 2 / (4 * δ) *
        (g₀ * memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) =
        (A₂ / δ) * memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t := by
      dsimp [A₂]; ring
    have hb_id : (P.ρ₁ / P.k₁) ^ 2 / (4 * (δ / 2)) *
        (g 0 * (-memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t)) =
        (A₃ / δ) * (-memoryConv (kernelDeriv g)
          (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) := by
      dsimp [A₃]; ring
    have ha : (P.l * P.k₃ / P.k₁) ^ 2 / (4 * δ) * ‖Mg‖ ^ 2 ≤
        (c / δ) * memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t := by
      calc (P.l * P.k₃ / P.k₁) ^ 2 / (4 * δ) * ‖Mg‖ ^ 2
          ≤ (P.l * P.k₃ / P.k₁) ^ 2 / (4 * δ) *
              (g₀ * memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) :=
            mul_le_mul_of_nonneg_left hMg_sq (by positivity)
        _ = (A₂ / δ) * memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t := ha_id
        _ ≤ (c / δ) * memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc2 hδ.le) hmc_g_nn
    have hb : (P.ρ₁ / P.k₁) ^ 2 / (4 * (δ / 2)) * ‖Mg'‖ ^ 2 ≤
        (c / δ) * (-memoryConv (kernelDeriv g)
          (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) := by
      calc (P.ρ₁ / P.k₁) ^ 2 / (4 * (δ / 2)) * ‖Mg'‖ ^ 2
          ≤ (P.ρ₁ / P.k₁) ^ 2 / (4 * (δ / 2)) *
              (g 0 * (-memoryConv (kernelDeriv g)
                (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t)) :=
            mul_le_mul_of_nonneg_left hMg'_sq (by positivity)
        _ = (A₃ / δ) * (-memoryConv (kernelDeriv g)
              (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) := hb_id
        _ ≤ (c / δ) * (-memoryConv (kernelDeriv g)
              (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc3 hδ.le) hmc_gd_nn
    exact (add_le_add ha hb).trans_eq (by ring)
  have hy_B2' : -(P.l * P.k₃ / P.k₁) * (∫ s in (0 : ℝ)..t, g s) *
        ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ ≤
      (P.l * P.k₃ * ε₂ / (2 * P.k₁) * ∫ s in (0 : ℝ)..t, g s) * ‖B‖ ^ 2 +
        (P.l * P.k₃ / (2 * P.k₁ * ε₂) * ∫ s in (0 : ℝ)..t, g s) *
          ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2 := by
    rw [show -(P.l * P.k₃ / P.k₁) * (∫ s in (0 : ℝ)..t, g s) *
          ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ =
        (P.l * P.k₃ / P.k₁ * ∫ s in (0 : ℝ)..t, g s) * (-1) *
          ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ by ring]
    exact hy_B2.trans_eq (by ring)
  have h1_6 :
      (P.ρ₂ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
        P.l * P.ρ₂ * ⟪h1ValL P.L (dtH1 ψ t), h1ValL P.L (dtH1 w t)⟫_ℝ) +
      ((P.l * P.k₂ * P.k₃ / P.k₁) * ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ -
        (P.l * P.k₃ / P.k₁) * (∫ s in (0 : ℝ)..t, g s) * ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
        (P.l * P.k₃ / P.k₁) * ⟪B, Mg⟫_ℝ -
        (P.ρ₁ / P.k₁ * g t) * ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
        (P.ρ₁ / P.k₁) * ⟪h1ValL P.L (dtH1 φ t), Mg'⟫_ℝ) ≤
      (P.l * P.k₂ * P.k₃ * ε₁ / (2 * P.k₁) +
        (P.l * P.k₃ * ε₂ / (2 * P.k₁)) * (∫ s in (0 : ℝ)..t, g s) + δ) * ‖B‖ ^ 2 +
        δ * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 +
        (P.l * P.k₂ * P.k₃ / (2 * P.k₁ * ε₁) +
          (P.l * P.k₃ / (2 * P.k₁ * ε₂)) * (∫ s in (0 : ℝ)..t, g s) + (c / δ) * g t) *
          ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2 +
        ε₀ * ‖h1ValL P.L (dtH1 w t)‖ ^ 2 +
        (c / ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
        (c / δ) * (memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t -
          memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) := by
    have ha := add_le_add
      (add_le_add (le_refl (P.ρ₂ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2)) hy_ψw)
      (add_le_add (add_le_add (add_le_add hy_B1 hy_B2') hy_BM) (add_le_add hy_gt hy_Mg'))
    let rest : ℝ := ε₀ * ‖h1ValL P.L (dtH1 w t)‖ ^ 2 +
      (P.l * P.k₂ * P.k₃ * ε₁ / (2 * P.k₁) +
        (P.l * P.k₃ * ε₂ / (2 * P.k₁)) * (∫ s in (0 : ℝ)..t, g s) + δ) * ‖B‖ ^ 2 +
      δ * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 +
      (P.l * P.k₂ * P.k₃ / (2 * P.k₁ * ε₁) +
        (P.l * P.k₃ / (2 * P.k₁ * ε₂)) * (∫ s in (0 : ℝ)..t, g s)) *
        ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2
    have hb := add_le_add_left (add_le_add (add_le_add hb_ψt hb_gt) hb_M) rest
    calc _ = P.ρ₂ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
            P.l * P.ρ₂ * ⟪h1ValL P.L (dtH1 ψ t), h1ValL P.L (dtH1 w t)⟫_ℝ +
            ((P.l * P.k₂ * P.k₃ / P.k₁) * ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
              -(P.l * P.k₃ / P.k₁) * (∫ s in (0 : ℝ)..t, g s) *
                ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
              (P.l * P.k₃ / P.k₁) * ⟪B, Mg⟫_ℝ +
              (-(P.ρ₁ / P.k₁ * g t) *
                  ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
                (P.ρ₁ / P.k₁) * ⟪h1ValL P.L (dtH1 φ t), Mg'⟫_ℝ)) := by ring
      _ ≤ _ := ha
      _ = ((P.ρ₂ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
              (P.l * P.ρ₂) ^ 2 / (4 * ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2) +
            (-(P.ρ₁ / P.k₁ * g t)) ^ 2 / (4 * (δ / 2)) *
              ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2 +
            ((P.l * P.k₃ / P.k₁) ^ 2 / (4 * δ) * ‖Mg‖ ^ 2 +
              (P.ρ₁ / P.k₁) ^ 2 / (4 * (δ / 2)) * ‖Mg'‖ ^ 2)) + rest := by
          dsimp only [rest]; ring
      _ ≤ _ := hb
      _ = _ := by dsimp only [rest]; ring
  calc -P.k₁ * ‖D‖ ^ 2 + P.ρ₂ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
        P.l * P.ρ₂ * ⟪h1ValL P.L (dtH1 ψ t), h1ValL P.L (dtH1 w t)⟫_ℝ +
        (P.l * P.k₂ * P.k₃ / P.k₁) * ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ -
        (P.l * P.k₃ / P.k₁) * (∫ s in (0 : ℝ)..t, g s) *
          ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
        (P.l * P.k₃ / P.k₁) * ⟪B, Mg⟫_ℝ -
        (P.ρ₁ / P.k₁ * g t) * ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
        (P.ρ₁ / P.k₁) * ⟪h1ValL P.L (dtH1 φ t), Mg'⟫_ℝ +
        (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) * ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ
      = (-P.k₁ * ‖D‖ ^ 2 + (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) *
          ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ) +
        ((P.ρ₂ * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
          P.l * P.ρ₂ * ⟪h1ValL P.L (dtH1 ψ t), h1ValL P.L (dtH1 w t)⟫_ℝ) +
        ((P.l * P.k₂ * P.k₃ / P.k₁) * ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ -
          (P.l * P.k₃ / P.k₁) * (∫ s in (0 : ℝ)..t, g s) *
            ⟪B, h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
          (P.l * P.k₃ / P.k₁) * ⟪B, Mg⟫_ℝ -
          (P.ρ₁ / P.k₁ * g t) * ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (h2ToH1L P.L (ψ t))⟫_ℝ +
          (P.ρ₁ / P.k₁) * ⟪h1ValL P.L (dtH1 φ t), Mg'⟫_ℝ)) := by ring
    _ ≤ (-P.k₁ * ‖D‖ ^ 2 + (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) *
          ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ) + _ := add_le_add le_rfl h1_6
    _ = _ := by dsimp only [D, B, c]; ring

/-- **Lemma 3.6** (`\label{l6s3}`, `\eqref{e6s3}`, `main.tex:601-637`): differential estimate for
`I₆(t)` along a strong solution (`0 < ε₀ ≤ 1`). -/
theorem multiplierI6_deriv_le {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g)
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w) :
    ∃ c > 0, ∀ t ≥ 0, ∀ ε₀ > 0, ε₀ ≤ 1 → ∀ ε₁ > 0, ∀ ε₂ > 0, ∀ δ > 0, ∃ d₆ : ℝ,
      HasDerivWithinAt (multiplierI6 P g
        (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ)) (fun τ ↦ h2ToH1L P.L (w τ)))
        d₆ (Ici 0) t ∧
      d₆ ≤ -P.k₁ * ‖h1DerivL P.L (h2ToH1L P.L (φ t)) + h2ValL P.L (ψ t) +
          P.l • h2ValL P.L (w t)‖ ^ 2 +
        (P.l * P.k₂ * P.k₃ * ε₁ / (2 * P.k₁) +
          (P.l * P.k₃ * ε₂ / (2 * P.k₁)) * (∫ s in (0 : ℝ)..t, g s) + δ) *
          ‖h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h2ValL P.L (φ t)‖ ^ 2 +
        δ * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 +
        (P.l * P.k₂ * P.k₃ / (2 * P.k₁ * ε₁) +
          (P.l * P.k₃ / (2 * P.k₁ * ε₂)) * (∫ s in (0 : ℝ)..t, g s) + (c / δ) * g t) *
          ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2 +
        ε₀ * ‖h1ValL P.L (dtH1 w t)‖ ^ 2 +
        (c / ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
        (c / δ) * (memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t -
          memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) +
        (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) * ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ :=
  ⟨cI6 P g, lt_of_lt_of_le zero_lt_one (cI6_ge_one P g), multiplierI6_deriv_le_explicit hA1 hS⟩

/-! ### Errata Items 2 & 3 Counterexamples (`main.tex:603, 617`) -/

private noncomputable def errataF1 : SpaceL2 1 :=
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := Real.isFiniteMeasure_restrict_Ioo 0 1
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

private noncomputable def errataU : SpaceH1 1 :=
  primH1 zero_lt_one (errataF1 - (2 : ℝ) • primL2 zero_lt_one errataF1)

private lemma errata_inner_values :
    errataU ∈ DirichletH1 1 ∧
      ⟪h1DerivL 1 errataU, h1ValL 1 errataU⟫_ℝ = 0 ∧
      ⟪h1ValL 1 errataU, h1ValL 1 errataU⟫_ℝ = 1 / 30 := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := Real.isFiniteMeasure_restrict_Ioo 0 1
  have hf1_ae : (errataF1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) :=
    (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2
      (volume.restrict (Ioo (0 : ℝ) 1))).coeFn_toLp
  have hp1_ae : (primL2 zero_lt_one errataF1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ x := by
    filter_upwards [primL2_coeFn_ae zero_lt_one errataF1, ae_restrict_mem measurableSet_Ioo] with
      x hx hxI
    have hsub : Ioc (0 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := fun _ hy ↦ ⟨hy.1, lt_of_le_of_lt hy.2 hxI.2⟩
    rw [hx, intervalIntegral.integral_of_le hxI.1.le,
      setIntegral_congr_ae measurableSet_Ioc
        (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub hf1_ae)),
      ← intervalIntegral.integral_of_le hxI.1.le, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
  have hdu_eq : h1DerivL 1 errataU = errataF1 - (2 : ℝ) • primL2 zero_lt_one errataF1 :=
    h1DerivL_primH1 zero_lt_one _
  have hdu_ae : (h1DerivL 1 errataU : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ 1 - 2 * x := by
    rw [hdu_eq]
    filter_upwards [Lp.coeFn_sub errataF1 ((2 : ℝ) • primL2 zero_lt_one errataF1),
      Lp.coeFn_smul (2 : ℝ) (primL2 zero_lt_one errataF1), hf1_ae, hp1_ae] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  have hu_ae : (h1ValL 1 errataU : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ x - x ^ 2 := by
    have hu_eq : h1ValL 1 errataU = primL2 zero_lt_one (h1DerivL 1 errataU) := by
      dsimp only [errataU]; rw [h1ValL_primH1, h1DerivL_primH1]
    rw [hu_eq]
    filter_upwards [primL2_coeFn_ae zero_lt_one (h1DerivL 1 errataU),
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    have hsub : Ioc (0 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := fun _ hy ↦ ⟨hy.1, lt_of_le_of_lt hy.2 hxI.2⟩
    rw [hx, intervalIntegral.integral_of_le hxI.1.le,
      setIntegral_congr_ae measurableSet_Ioc
        (ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsub hdu_ae)),
      ← intervalIntegral.integral_of_le hxI.1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun y ↦ 1 - 2 * y)
        (fun y _ ↦ by convert (hasDerivAt_id y).sub (hasDerivAt_pow 2 y) using 1; ring)
        ((by fun_prop : Continuous fun y : ℝ ↦ 1 - 2 * y).intervalIntegrable 0 x)]
    dsimp only [Pi.sub_apply, id_eq]; ring
  have hmean0 : h1DerivL 1 errataU ∈ MeanZeroL2 1 := by
    rw [mem_meanZeroL2_iff, integral_congr_ae hdu_ae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun y ↦ 1 - 2 * y)
        (fun y _ ↦ by convert (hasDerivAt_id y).sub (hasDerivAt_pow 2 y) using 1; ring)
        ((by fun_prop : Continuous fun y : ℝ ↦ 1 - 2 * y).intervalIntegrable 0 1)]
    norm_num
  have hpoly : ∀ (f : ℝ → ℝ) (P : ℝ → ℝ),
      (∀ x, HasDerivAt P (f x) x) → Continuous f → (∫ x in Ioo (0 : ℝ) 1, f x) = P 1 - P 0 :=
    fun f P hP hf ↦ by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hP x) (hf.intervalIntegrable 0 1)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [errataU]; rw [← hdu_eq]; exact primH1_mem_dirichletH1 zero_lt_one hmean0
  · rw [L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((h1DerivL 1 errataU : ℝ → ℝ) x) ((h1ValL 1 errataU : ℝ → ℝ) x)) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x - 3 * x ^ 2 + 2 * x ^ 3 := by
      filter_upwards [hdu_ae, hu_ae] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, RCLike.conj_to_real]; ring
    rw [integral_congr_ae hae, hpoly _ (fun x ↦ x ^ 2 / 2 - x ^ 3 + x ^ 4 / 2) (fun x ↦ by
        convert (((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_pow 3 x)).add
          ((hasDerivAt_pow 4 x).div_const 2) using 1; norm_num; ring) (by fun_prop)]
    norm_num
  · rw [L2.inner_def]
    have hae : (fun x ↦ inner ℝ ((h1ValL 1 errataU : ℝ → ℝ) x) ((h1ValL 1 errataU : ℝ → ℝ) x)) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x ^ 2 - 2 * x ^ 3 + x ^ 4 := by
      filter_upwards [hu_ae] with x hx
      rw [hx, RCLike.inner_apply, RCLike.conj_to_real]; ring
    rw [integral_congr_ae hae, hpoly _ (fun x ↦ x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5) (fun x ↦ by
        convert (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 2)).add
          ((hasDerivAt_pow 5 x).div_const 5) using 1; norm_num; ring) (by fun_prop)]
    norm_num

/-- **Erratum Item 2 Counterexample** (`main.tex:603`): replacing `P.k₂` by an arbitrary constant
`b ≠ P.k₂` in `printedMultiplierI6` changes the value of `I₆(0)`. -/
theorem errata_multiplierI6_printed_counterexample {P : BresseParams} (hL : P.L = 1)
    {b : ℝ} (hb : b ≠ P.k₂) (g : ℝ → ℝ) :
    ∃ (φ ψ w : ℝ → SpaceH1 P.L),
      printedMultiplierI6 P b g φ ψ w 0 ≠ multiplierI6 P g φ ψ w 0 := by
  obtain ⟨L, l, k₁, k₂, k₃, ρ₁, ρ₂, hLpos, hl, hk₁, hk₂, hk₃, hρ₁, hρ₂⟩ := P
  dsimp only at hL; subst hL
  obtain ⟨_, _, hu_norm⟩ := errata_inner_values
  let φ : ℝ → SpaceH1 1 := fun t ↦ t • errataU
  let ψ : ℝ → SpaceH1 1 := fun _ ↦ primH1 zero_lt_one (h1ValL 1 errataU)
  let w : ℝ → SpaceH1 1 := fun _ ↦ 0
  have hdt_φ : dtL2 φ 0 = h1ValL 1 errataU := by
    have hd : HasDerivWithinAt (fun t : ℝ ↦ h1ValL 1 (φ t)) (h1ValL 1 errataU) (Ici 0) 0 := by
      simpa [φ, map_smul] using (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).smul_const (h1ValL 1 errataU)
    rw [dtL2_def]; exact hd.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hdt_ψ : dtL2 ψ 0 = 0 := by
    have hd : HasDerivWithinAt (fun t : ℝ ↦ h1ValL 1 (ψ t)) 0 (Ici 0) 0 :=
      hasDerivWithinAt_const (0 : ℝ) (Ici 0) (h1ValL 1 (ψ 0))
    rw [dtL2_def]; exact hd.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  refine ⟨φ, ψ, w, ?_⟩
  rw [printedMultiplierI6_def, multiplierI6_def]
  simp only [hdt_φ, hdt_ψ, inner_zero_left, mul_zero, zero_add,
    intervalIntegral.integral_same]
  have hψ_deriv : h1DerivL 1 (ψ 0) = h1ValL 1 errataU := h1DerivL_primH1 zero_lt_one _
  rw [hψ_deriv, hu_norm]
  intro heq
  have hdiff : (b - k₂) * (ρ₁ / k₁) * (1 / 30) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · rcases mul_eq_zero.mp h1 with h1a | h1b
    · exact hb (sub_eq_zero.mp h1a)
    · exact div_ne_zero (ne_of_gt hρ₁) (ne_of_gt hk₁) h1b
  · norm_num at h2

/-- **Erratum Item 3 Counterexample** (`main.tex:617`): the printed proof line replaces
`⟪φ_t, ψ_{xt}⟫` by `⟪φ_x, ψ_{xt}⟫`; for `φ_t(x) = x(1 - x)` (`φ_t ∈ H¹_0(0, 1)`) and
`ψ_{xt}(x) = x(1 - x)`, `⟪φ_x, ψ_{xt}⟫ = 0` whereas `⟪φ_t, ψ_{xt}⟫ = 1 / 30 ≠ 0`. -/
theorem errata_multiplierI6_deriv_printed_counterexample {P : BresseParams} (hL : P.L = 1)
    (hne : P.k₂ * P.ρ₁ / P.k₁ ≠ P.ρ₂) :
    ∃ φt ψt : SpaceH1 P.L, φt ∈ DirichletH1 P.L ∧
      (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) * ⟪h1DerivL P.L φt, h1DerivL P.L ψt⟫_ℝ ≠
        (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) * ⟪h1ValL P.L φt, h1DerivL P.L ψt⟫_ℝ := by
  obtain ⟨L, l, k₁, k₂, k₃, ρ₁, ρ₂, hLpos, hl, hk₁, hk₂, hk₃, hρ₁, hρ₂⟩ := P
  dsimp only at hL; subst hL
  obtain ⟨hu_dir, hu_orth, hu_norm⟩ := errata_inner_values
  refine ⟨errataU, primH1 zero_lt_one (h1ValL 1 errataU), hu_dir, ?_⟩
  rw [h1DerivL_primH1, hu_orth, hu_norm, mul_zero]
  intro heq
  rcases mul_eq_zero.mp heq.symm with h1 | h2
  · exact hne (sub_eq_zero.mp h1)
  · norm_num at h2

/-- **Erratum Item 5 Counterexample** (`\label{l6s3}`, `\eqref{e6s3}`, `main.tex:602`):
for any `(P, g)` satisfying `(A1)`, there is a strong solution (single mode `n = 0` with
`ψ₁ = cosModeH1 P.hL 0` and all other initial components zero) for which `I₆'(0) = P.ρ₂ > 0`,
refuting the printed `\eqref{e6s3}` inequality for large `ε₀ > 1` (`c / ε₀ < P.ρ₂`) when `c > 0`
is independent of `ε₀`. -/
theorem errata_multiplierI6_eps0_printed_counterexample {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) :
    ∃ (φ₀ : SpaceH2 P.L) (φ₁ : SpaceH1 P.L)
      (ψ₀ : SpaceH2 P.L) (ψ₁ : SpaceH1 P.L)
      (w₀ : SpaceH2 P.L) (w₁ : SpaceH1 P.L)
      (φ ψ w : ℝ → SpaceH2 P.L),
      IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w ∧
      ¬ ∃ c > 0, ∀ t ≥ 0, ∀ ε₀ > 0, ∀ ε₁ > 0, ∀ ε₂ > 0, ∀ δ > 0, ∃ d₆ : ℝ,
        HasDerivWithinAt (multiplierI6 P g
          (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
          (fun τ ↦ h2ToH1L P.L (w τ))) d₆ (Ici 0) t ∧
        d₆ ≤ -P.k₁ * ‖h1DerivL P.L (h2ToH1L P.L (φ t)) + h2ValL P.L (ψ t) +
            P.l • h2ValL P.L (w t)‖ ^ 2 +
          (P.l * P.k₂ * P.k₃ * ε₁ / (2 * P.k₁) +
            (P.l * P.k₃ * ε₂ / (2 * P.k₁)) * (∫ s in (0 : ℝ)..t, g s) + δ) *
            ‖h1DerivL P.L (h2ToH1L P.L (w t)) - P.l • h2ValL P.L (φ t)‖ ^ 2 +
          δ * ‖h1ValL P.L (dtH1 φ t)‖ ^ 2 +
          (P.l * P.k₂ * P.k₃ / (2 * P.k₁ * ε₁) +
            (P.l * P.k₃ / (2 * P.k₁ * ε₂)) * (∫ s in (0 : ℝ)..t, g s) + (c / δ) * g t) *
            ‖h1DerivL P.L (h2ToH1L P.L (ψ t))‖ ^ 2 +
          ε₀ * ‖h1ValL P.L (dtH1 w t)‖ ^ 2 +
          (c / ε₀) * ‖h1ValL P.L (dtH1 ψ t)‖ ^ 2 +
          (c / δ) * (memoryConv g (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t -
            memoryConv (kernelDeriv g) (fun s ↦ h1DerivL P.L (h2ToH1L P.L (ψ s))) t) +
          (P.k₂ * P.ρ₁ / P.k₁ - P.ρ₂) *
            ⟪h1ValL P.L (dtH1 φ t), h1DerivL P.L (dtH1 ψ t)⟫_ℝ := by
  let φ : ℝ → SpaceH2 P.L := fun t ↦ modePhi P g 0 0 0 0 1 0 0 t • sinModeH2 P.hL 0
  let ψ : ℝ → SpaceH2 P.L := fun t ↦ modePsi P g 0 0 0 0 1 0 0 t • cosModeH2 P.hL 0
  let w : ℝ → SpaceH2 P.L := fun t ↦ modeW P g 0 0 0 0 1 0 0 t • cosModeH2 P.hL 0
  have hS : IsStrongSolution P g 0 0 0 (cosModeH1 P.hL 0) 0 0 φ ψ w := by
    simpa only [zero_smul, one_smul] using
      isStrongSolution_singleMode P hA1.continuousOn 0 0 0 0 1 0 0
  refine ⟨0, 0, 0, cosModeH1 P.hL 0, 0, 0, φ, ψ, w, hS, ?_⟩
  rintro ⟨c, hc, hbd⟩
  have hd_exact := multiplierI6_hasDerivWithinAt hA1 hS le_rfl
  obtain ⟨d₆, hd₆, hle⟩ :=
    hbd 0 le_rfl (c / P.ρ₂ + 1) (by have := P.hρ₂; positivity) 1 zero_lt_one 1 zero_lt_one
      1 zero_lt_one
  have hcos_norm : ‖h1ValL P.L (dtH1 ψ 0)‖ = 1 := by
    rw [hS.ic_ψt, h1ValL_cosModeH1]; exact (orthonormal_cosModeL2 P.hL).1 0
  have hD0 : h1DerivL P.L (h2ToH1L P.L (φ 0)) + h2ValL P.L (ψ 0) + P.l • h2ValL P.L (w 0) = 0 := by
    rw [hS.ic_φ, hS.ic_ψ, hS.ic_w]; simp
  have hB0 : h1DerivL P.L (h2ToH1L P.L (w 0)) - P.l • h2ValL P.L (φ 0) = 0 := by
    rw [hS.ic_φ, hS.ic_w]; simp
  have hψx0 : h1DerivL P.L (h2ToH1L P.L (ψ 0)) = 0 := by rw [hS.ic_ψ]; simp
  have hd_eq : d₆ = P.ρ₂ := by
    have huniq : d₆ = _ :=
      (hd₆.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
        (hd_exact.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))
    rw [huniq]; simp only [hD0, hB0, hψx0, hS.ic_φt, hS.ic_wt, intervalIntegral.integral_same,
      map_zero, norm_zero, inner_zero_left, inner_zero_right, zero_pow two_ne_zero, mul_zero,
      sub_zero, add_zero, zero_add, hcos_norm, one_pow, mul_one]
  rw [hd_eq, hD0, hB0, hψx0, hS.ic_φt, hS.ic_wt] at hle
  simp only [map_zero, norm_zero, inner_zero_left, zero_pow two_ne_zero, mul_zero, add_zero,
    zero_add, memoryConv_zero, sub_self, hcos_norm, one_pow, mul_one] at hle
  have hε₀ : 0 < c / P.ρ₂ + 1 := by have := P.hρ₂; positivity
  have hcontr : c < P.ρ₂ * (c / P.ρ₂ + 1) := by
    rw [mul_add, mul_div_cancel₀ c P.hρ₂.ne', mul_one]
    linarith [P.hρ₂]
  linarith [(le_div_iff₀ hε₀).mp hle]

end Papers.arxiv_2102_12590
end
