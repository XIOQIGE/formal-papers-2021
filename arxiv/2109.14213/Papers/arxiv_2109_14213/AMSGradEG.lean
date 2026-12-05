/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehao Dou, Yuanzhi Li, "On the One-sided
   Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization",
   arXiv:2109.14213 (v1), https://arxiv.org/abs/2109.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_14213.AMSGradEGPrimal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extra Gradient AMSGrad (AMSGrad-EG) Convergence Theorems

Formalization of Theorem 1 (``, `main.tex:132-151`) and its momentum-decay
and deterministic corollaries for Algorithm 1 (`AMSGrad-EG`) from Dou and Li (`arXiv:2109.14213v1`),
*On the One-sided Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max
Optimization*, built on `AMSGradEGBase.lean`, `AMSGradEGMeas.lean`, and `AMSGradEGPrimal.lean`.

## Main declarations

- `thm_amsgradeg`: unconditional convergence of `AMSGrad-EG` under standard MVI, `L`-Lipschitz
  continuity, bounded stochastic gradients, and step size `η ≤ δ / (3 * L)` with exact constants
  `(6, 12, 150, 48, 108)`.
- `thm_amsgradeg_uniform_draw`: uniform-draw expectation formulation over `{0, …, N - 1}`.
- `sum_Icc_one_geom_le`, `thm_amsgradeg_geom_decay`, `thm_amsgradeg_harmonic_decay`: geometric
  (`β₁ t = β₀ * λ ^ (t - 1)`) and harmonic (`β₁ t = 1 / t`) momentum-decay corollaries.
- `thm_amsgradeg_deterministic`: exact-gradient (`σ = 0`) specialization for `amsgradEGDetIter`.
- `exists_nontrivial_amsgradEG`: concrete 2D bilinear saddle-game stochastic witness verifying
  all hypotheses of `thm_amsgradeg` jointly with random shadow iterates.

## Source correspondence

- `main.tex:132-151` (``): `thm_amsgradeg` and corollaries.

## Formalization notes

- Main Theorem 1 (``) holds unconditionally as stated with its exact
  published constants `(6, 12, 150, 48, 108)` (despite the factor-of-4 and shadow-displacement
  omissions in Lemmas A.2 and A.4, documented in `README.md` and `Errata.lean`).
-/

open scoped InnerProductSpace MeasureTheory ProbabilityTheory BigOperators ENNReal
open MeasureTheory ProbabilityTheory

public section

namespace Papers.arxiv_2109_14213

section StochasticAnalysis

/-- Unconditional convergence of Extra Gradient AMSGrad (`thm-amsgradeg`, `main.tex:132-144`)
under standard MVI, `L`-Lipschitz continuity, bounded mini-batch stochastic gradients, and
step size `η ≤ δ / (3 * L)` with exact published constants `(6, 12, 150, 48, 108)`. -/
theorem thm_amsgradeg {d N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {zStar : EuclideanSpace ℝ (Fin d)} (hmvi : IsStandardMVI V zStar)
    {L G D δ η σ β₂ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hη : 0 < η) (hη_le : η ≤ δ / (3 * L))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (β₁ : ℕ → ℝ) (hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1)
    (M : ℕ → ℕ) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z₀ : Ω → EuclideanSpace ℝ (Fin d)} (hz0_meas : StronglyMeasurable[ℱ 0] z₀)
    {g gHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1)) μ V
        (fun ω ↦ amsgradEGIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) (t - 1))
        (g (t - 1)) (M t) σ G)
    (hgHat : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1) + 1) μ V
        (fun ω ↦ amsgradEGShadow η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t)
        (gHat t) (M t) σ G)
    (hz_bdd : ∀ t ≤ N, ∀ ω, ‖amsgradEGIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D) :
    let z := fun t ω ↦ amsgradEGIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ ≤
      (1 / (N : ℝ)) *
        (6 * (d : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 +
          12 * (d : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2) +
      150 * σ ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) +
      48 * G * D * (δ + G) / ((N : ℝ) * η) * ∑ t ∈ Finset.Icc 1 N, β₁ t +
      108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 := by
  intro z
  have hV_cont : Continuous V := lip_continuous hL hLip
  have hstep_eta : η * L ≤ δ / 3 := by
    have := mul_le_mul_of_nonneg_right hη_le hL.le
    linarith [show (δ / (3 * L)) * L = δ / 3 by field_simp [hL.ne']]
  let zHat : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ amsgradEGShadow η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t
  let mX : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ amsgradMom β₁ (g · ω) (gHat · ω) t
  let mHatX : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ amsgradMomHat β₁ (g · ω) (gHat · ω) t
  let Hx : ℕ → Ω → Fin d → ℝ := fun t ω ↦ amsgradH δ β₂ (g · ω) (gHat · ω) t
  let HhatX : ℕ → Ω → Fin d → ℝ := fun t ω ↦ amsgradHhat δ β₂ (g · ω) (gHat · ω) t
  obtain ⟨hm_meas, hm_odd⟩ := amsgrad_primal_meas ℱ β₁ hG.le hβ₂0 hβ₂1
    (η := η) (δ := δ) (x := z) (gX := g) (gHatX := gHat)
    (by simpa only [z, amsgradEGIter_zero] using hz0_meas)
    (fun t ht ω ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp only [z, amsgradEGIter_succ, Nat.add_sub_cancel])
    (fun t ht ↦ (hg t ht).g_meas)
    (fun t ht ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      rw [show 2 * t = 2 * (t - 1) + 1 + 1 by omega]
      exact (hgHat t ht).g_meas)
    (fun t ht ω ↦ (hg t ht).g_bdd ω)
    (fun t ht ω ↦ (hgHat t ht).g_bdd ω)
  have hVx_bound : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖V (z (t - 1) ω)‖ ≤ 2 * L * D := by
    intro t ht ω
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
    have hdist : ‖z (t - 1) ω - zStar‖ ≤ 2 * D :=
      (norm_sub_le _ zStar).trans (by linarith [hz_bdd (t - 1) (by omega) ω])
    exact (norm_le_lip_of_isStandardMVI hL.le hLip hmvi (z (t - 1) ω)).trans
      ((mul_le_mul_of_nonneg_left hdist hL.le).trans_eq (by ring))
  have hmain := amsgrad_primal_block_bound μ ℱ β₁ M hN hδ hη hG hL.le hD hstep_eta
    hβ₂0 hβ₂1 hβ₁
    (x := z) (xHat := zHat) (mX := mX) (mHatX := mHatX)
    (gX := g) (gHatX := gHat) (VxPrev := fun t ω ↦ V (z (t - 1) ω))
    (VxHat := fun t ω ↦ V (zHat t ω)) (Hx := Hx) (HhatX := HhatX) (xStar := zStar)
    (σ := σ) (Y := fun _ _ ↦ 0) (Sy := fun _ _ ↦ 0) 0 0
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (by simp) (by simp)
    (fun ω ↦ amsgradMom_zero β₁ (g · ω) (gHat · ω))
    (fun ω ↦ amsgradMomHat_zero β₁ (g · ω) (gHat · ω))
    (fun t ht ω ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp [mX, mHatX])
    (fun t ht ω ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp [mHatX, mX])
    (fun t ht ω ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp [zHat, z, Hx, mX])
    (fun t ht ω ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp [z, HhatX, mHatX])
    (fun t ht ↦ (hm_meas t ht).2.2.2.2)
    (fun t ht ↦ (hm_odd t ht).1)
    (fun t ht ↦ (hm_odd t ht).2)
    (fun t ht i ↦ ((hm_meas t (Finset.mem_Icc.mp ht).2).2.2.2.1 i).mono (ℱ.le _))
    (fun t ht ↦ (hg t ht).g_meas)
    (fun t ht ↦ (hgHat t ht).g_meas.mono (ℱ.le _))
    (fun t ht ↦ hV_cont.comp_stronglyMeasurable (hg t ht).z_meas)
    (fun t ht ↦ hV_cont.comp_stronglyMeasurable (hgHat t ht).z_meas)
    (fun t ht ω ↦ (hg t ht).g_bdd ω) (fun t ht ω ↦ (hgHat t ht).g_bdd ω)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun t ht ω ↦ (norm_sub_le _ zStar).trans (by linarith [hz_bdd t ht ω]))
    (fun t ht ω ↦ isStandardMVI_iff.mp hmvi (zHat t ω))
    hVx_bound
    (fun t ht ↦ (hg t ht).ae_norm_V_le hV_cont)
    (fun t ht ω ↦ by rw [add_zero]; exact hLip (zHat t ω) (z (t - 1) ω))
    (fun t ht ω ↦ by
      rw [mul_zero, add_zero]
      have hl := hLip (zHat t ω) (z (t - 1) ω)
      exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (mul_pow _ _ 2))
    (fun t ht ↦ by
      have hdx : ∀ ω, ‖zHat t ω - zStar‖ ≤ 2 * D + η * G / δ := fun ω ↦ by
        have ht1 := (Finset.mem_Icc.mp ht).1
        have htN := (Finset.mem_Icc.mp ht).2
        have hstep : ‖zHat t ω - z (t - 1) ω‖ ≤ η * G / δ := by
          obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
          simp only [zHat, z, amsgradEGShadow_succ, add_sub_cancel_left, Nat.add_sub_cancel]
          have hsub_s := icc_sub htN
          have hm_le := (amsgradMom_norm_le (β₁ := β₁) (g := (g · ω)) (gHat := (gHat · ω))
            (t := k + 1) hG.le (fun s hs ↦ hβ₁ s (hsub_s s hs))
            (fun s hs ↦ (hg s (hsub_s s hs)).g_bdd ω)
            (fun s hs ↦ (hgHat s (hsub_s s hs)).g_bdd ω)).1
          have hH_ge := fun i ↦ (amsgradH_bounds (δ := δ) (β₂ := β₂) (g := (g · ω))
            (gHat := (gHat · ω)) (t := k + 1) hG.le hβ₂0 hβ₂1
            (fun s hs ↦ (hg s (hsub_s s hs)).g_bdd ω)
            (fun s hs ↦ (hgHat s (hsub_s s hs)).g_bdd ω) i).1
          exact (norm_smul_diagMul_diagInv_le hδ hη.le hH_ge _).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hη.le) hδ.le)
        have hz_d : ‖z (t - 1) ω - zStar‖ ≤ 2 * D :=
          (norm_sub_le _ zStar).trans (by linarith [hz_bdd (t - 1) (by omega) ω])
        have hsub : zHat t ω - zStar = (zHat t ω - z (t - 1) ω) + (z (t - 1) ω - zStar) := by
          abel
        rw [hsub]
        exact (norm_add_le _ _).trans (add_le_add hstep hz_d |>.trans_eq (by ring))
      exact cross_zero_of_batchOracle (hgHat t ht) hdx)
    (fun t ht ↦ (hg t ht).var_le) (fun t ht ↦ (hgHat t ht).var_le)
  have hshift : ∑ k ∈ Finset.range N, ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ =
      ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖V (z (t - 1) ω)‖ ^ 2 ∂μ :=
    Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun t ht ↦ ⟨t - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega),
        by have := (Finset.mem_Icc.mp ht).1; omega⟩)
      (fun k _ ↦ by simp)
  rw [hshift]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdiv := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  simp only [mul_zero, add_zero] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hN_pos.ne', hδ.ne', hη.ne']

/-- Uniform-draw reformulation of Theorem 1 (`thm-amsgradeg`): averaging over `k ∈ Finset.range N`
is `𝔼[‖V(z_k)‖²]` where `k` is drawn uniformly from `{0, …, N - 1}`. -/
theorem thm_amsgradeg_uniform_draw {d N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {zStar : EuclideanSpace ℝ (Fin d)} (hmvi : IsStandardMVI V zStar)
    {L G D δ η σ β₂ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hη : 0 < η) (hη_le : η ≤ δ / (3 * L))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (β₁ : ℕ → ℝ) (hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1)
    (M : ℕ → ℕ) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z₀ : Ω → EuclideanSpace ℝ (Fin d)} (hz0_meas : StronglyMeasurable[ℱ 0] z₀)
    {g gHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1)) μ V
        (fun ω ↦ amsgradEGIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) (t - 1))
        (g (t - 1)) (M t) σ G)
    (hgHat : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1) + 1) μ V
        (fun ω ↦ amsgradEGShadow η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t)
        (gHat t) (M t) σ G)
    (hz_bdd : ∀ t ≤ N, ∀ ω, ‖amsgradEGIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D) :
    let z := fun t ω ↦ amsgradEGIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t
    (∑ k ∈ Finset.range N, (1 / (N : ℝ)) * ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ) ≤
      (1 / (N : ℝ)) *
        (6 * (d : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 +
          12 * (d : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2) +
      150 * σ ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) +
      48 * G * D * (δ + G) / ((N : ℝ) * η) * ∑ t ∈ Finset.Icc 1 N, β₁ t +
      108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 := by
  intro z
  rw [← Finset.mul_sum]
  exact thm_amsgradeg hN hmvi hL hG hD hδ hη hη_le hβ₂0 hβ₂1 β₁ hβ₁ M hLip
    hz0_meas hg hgHat hz_bdd hzStar

/-- Geometric series upper bound: `∑ t ∈ Finset.Icc 1 N, β₁ * r ^ (t - 1) ≤ β₁ / (1 - r)`
for `0 ≤ β₁` and `0 ≤ r < 1`. -/
theorem sum_Icc_one_geom_le {β₁ r : ℝ} (hβ₁ : 0 ≤ β₁) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ t ∈ Finset.Icc 1 N, β₁ * r ^ (t - 1) ≤ β₁ / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsum : ∑ t ∈ Finset.Icc 1 N, r ^ (t - 1) ≤ 1 / (1 - r) := by
    have hshift : ∑ t ∈ Finset.Icc 1 N, r ^ (t - 1) = ∑ k ∈ Finset.range N, r ^ k :=
      Finset.sum_bij (fun t _ ↦ t - 1)
        (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
        (fun _ ht₁ _ ht₂ h ↦ by
          have := (Finset.mem_Icc.mp ht₁).1; have := (Finset.mem_Icc.mp ht₂).1; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
          by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hshift, geom_sum_eq hr1.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 N)) h1r.le
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum hβ₁).trans_eq (mul_one_div β₁ (1 - r))

/-- Geometric momentum decay corollary (`main.tex:147`): for `β₁ t = β₀ * lam ^ (t - 1)` with
`0 ≤ β₀ ≤ 1` and `0 ≤ lam < 1`, both `∑ β₁ t` and `∑ (β₁ t)²` are `O(1)` (`≤ β₀ / (1 - lam)` and
`≤ β₀² / (1 - lam²)`), yielding an `O(d / N) + O(1 / N) ∑ (1 / M_t)` convergence rate. -/
theorem thm_amsgradeg_geom_decay {d N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {zStar : EuclideanSpace ℝ (Fin d)} (hmvi : IsStandardMVI V zStar)
    {L G D δ η σ β₀ lam β₂ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hη : 0 < η) (hη_le : η ≤ δ / (3 * L))
    (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (M : ℕ → ℕ) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z₀ : Ω → EuclideanSpace ℝ (Fin d)} (hz0_meas : StronglyMeasurable[ℱ 0] z₀)
    {g gHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1)) μ V
        (fun ω ↦ amsgradEGIter η δ (fun k ↦ β₀ * lam ^ (k - 1)) β₂ (z₀ ω) (g · ω) (gHat · ω)
          (t - 1))
        (g (t - 1)) (M t) σ G)
    (hgHat : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1) + 1) μ V
        (fun ω ↦ amsgradEGShadow η δ (fun k ↦ β₀ * lam ^ (k - 1)) β₂ (z₀ ω) (g · ω) (gHat · ω)
          t)
        (gHat t) (M t) σ G)
    (hz_bdd : ∀ t ≤ N, ∀ ω,
      ‖amsgradEGIter η δ (fun k ↦ β₀ * lam ^ (k - 1)) β₂ (z₀ ω) (g · ω) (gHat · ω) t‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D) :
    let β₁ := fun k ↦ β₀ * lam ^ (k - 1)
    let z := fun t ω ↦ amsgradEGIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ ≤
      (1 / (N : ℝ)) *
        (6 * (d : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 +
          12 * (d : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 +
          48 * G * D * (δ + G) * β₀ / (η * (1 - lam)) +
          108 * η ^ 2 * G ^ 2 * (δ + G) * β₀ ^ 2 / (δ * (1 - lam ^ 2))) +
      150 * σ ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) := by
  intro β₁ z
  have hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1 := fun t _ ↦
    ⟨mul_nonneg hβ₀0 (pow_nonneg hlam0 _),
      (mul_le_mul hβ₀1 (pow_le_one₀ hlam0 hlam1.le) (pow_nonneg hlam0 _) zero_le_one).trans_eq
        (mul_one 1)⟩
  have hmain := thm_amsgradeg hN hmvi hL hG hD hδ hη hη_le hβ₂0 hβ₂1 β₁ hβ₁ M hLip
    hz0_meas hg hgHat hz_bdd hzStar
  have hs1 : ∑ t ∈ Finset.Icc 1 N, β₁ t ≤ β₀ / (1 - lam) :=
    sum_Icc_one_geom_le hβ₀0 hlam0 hlam1 N
  have hs2 : ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 ≤ β₀ ^ 2 / (1 - lam ^ 2) := by
    have hpow : ∀ t, (β₁ t) ^ 2 = β₀ ^ 2 * (lam ^ 2) ^ (t - 1) := fun t ↦ by
      dsimp only [β₁]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (t - 1)]
    simp_rw [hpow]
    exact sum_Icc_one_geom_le (sq_nonneg β₀) (sq_nonneg lam) (by nlinarith) N
  have hc1 := mul_le_mul_of_nonneg_left hs1
    (show 0 ≤ 48 * G * D * (δ + G) / ((N : ℝ) * η) by positivity)
  have hc2 := mul_le_mul_of_nonneg_left hs2
    (show 0 ≤ 108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) by positivity)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1lam2 : 0 < 1 - lam ^ 2 := by nlinarith
  linarith [show 48 * G * D * (δ + G) / ((N : ℝ) * η) * (β₀ / (1 - lam)) =
      (1 / (N : ℝ)) * (48 * G * D * (δ + G) * β₀ / (η * (1 - lam))) by
      field_simp [hN_pos.ne', hη.ne', h1lam.ne'],
    show 108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) * (β₀ ^ 2 / (1 - lam ^ 2)) =
      (1 / (N : ℝ)) * (108 * η ^ 2 * G ^ 2 * (δ + G) * β₀ ^ 2 / (δ * (1 - lam ^ 2))) by
      field_simp [hN_pos.ne', hδ.ne', h1lam2.ne']]

/-- Harmonic momentum decay corollary (`main.tex:147`): for `β₁ t = 1 / t`, `∑_{t=1}^N β₁ t ≤
1 + log N` and `∑_{t=1}^N (β₁ t)² ≤ 2`, yielding an `O((d + log N) / N) + O(1 / N) ∑ (1 / M_t)`
convergence rate. -/
theorem thm_amsgradeg_harmonic_decay {d N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {zStar : EuclideanSpace ℝ (Fin d)} (hmvi : IsStandardMVI V zStar)
    {L G D δ η σ β₂ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hη : 0 < η) (hη_le : η ≤ δ / (3 * L))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (M : ℕ → ℕ) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z₀ : Ω → EuclideanSpace ℝ (Fin d)} (hz0_meas : StronglyMeasurable[ℱ 0] z₀)
    {g gHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1)) μ V
        (fun ω ↦ amsgradEGIter η δ (fun k ↦ (1 : ℝ) / (k : ℝ)) β₂ (z₀ ω) (g · ω) (gHat · ω)
          (t - 1))
        (g (t - 1)) (M t) σ G)
    (hgHat : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1) + 1) μ V
        (fun ω ↦ amsgradEGShadow η δ (fun k ↦ (1 : ℝ) / (k : ℝ)) β₂ (z₀ ω) (g · ω) (gHat · ω) t)
        (gHat t) (M t) σ G)
    (hz_bdd : ∀ t ≤ N, ∀ ω,
      ‖amsgradEGIter η δ (fun k ↦ (1 : ℝ) / (k : ℝ)) β₂ (z₀ ω) (g · ω) (gHat · ω) t‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D) :
    let β₁ := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)
    let z := fun t ω ↦ amsgradEGIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖V (z k ω)‖ ^ 2 ∂μ ≤
      (1 / (N : ℝ)) *
        (6 * (d : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 +
          12 * (d : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 +
          48 * G * D * (δ + G) * (1 + Real.log (N : ℝ)) / η +
          216 * η ^ 2 * G ^ 2 * (δ + G) / δ) +
      150 * σ ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) := by
  intro β₁ z
  have hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1 := fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
    exact ⟨by positivity, div_le_one_of_le₀ ht1 (by linarith)⟩
  have hmain := thm_amsgradeg hN hmvi hL hG hD hδ hη hη_le hβ₂0 hβ₂1 β₁ hβ₁ M hLip
    hz0_meas hg hgHat hz_bdd hzStar
  have hs1 : ∑ t ∈ Finset.Icc 1 N, β₁ t ≤ 1 + Real.log (N : ℝ) :=
    sum_Icc_one_inv_le_one_add_log hN
  have hs2 : ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 ≤ 2 := by
    simpa only [β₁, one_div, inv_pow] using sum_Icc_one_inv_sq_le_two N
  have hc1 := mul_le_mul_of_nonneg_left hs1
    (show 0 ≤ 48 * G * D * (δ + G) / ((N : ℝ) * η) by positivity)
  have hc2 := mul_le_mul_of_nonneg_left hs2
    (show 0 ≤ 108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) by positivity)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  linarith [show 48 * G * D * (δ + G) / ((N : ℝ) * η) * (1 + Real.log (N : ℝ)) =
      (1 / (N : ℝ)) * (48 * G * D * (δ + G) * (1 + Real.log (N : ℝ)) / η) by
      field_simp [hN_pos.ne', hη.ne'],
    show 108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) * 2 =
      (1 / (N : ℝ)) * (216 * η ^ 2 * G ^ 2 * (δ + G) / δ) by
      field_simp [hN_pos.ne', hδ.ne']; ring]

/-- Deterministic (`σ = 0`) complexity corollary (`main.tex:150`) for `amsgradEGDetIter`. -/
theorem thm_amsgradeg_deterministic {d N : ℕ} (hN : 1 ≤ N)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {zStar z₀ : EuclideanSpace ℝ (Fin d)} (hmvi : IsStandardMVI V zStar)
    {L G D δ η β₂ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hη : 0 < η) (hη_le : η ≤ δ / (3 * L))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (β₁ : ℕ → ℝ) (hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1)
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    (hz_bdd : ∀ t ≤ N, ‖amsgradEGDetIter η δ β₁ β₂ V z₀ t‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D)
    (hg_bdd : ∀ k < N, ‖V (amsgradEGDetIter η δ β₁ β₂ V z₀ k)‖ ≤ G)
    (hgHat_bdd : ∀ t ∈ Finset.Icc 1 N, ‖V (amsgradEGDetShadow η δ β₁ β₂ V z₀ t)‖ ≤ G) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ‖V (amsgradEGDetIter η δ β₁ β₂ V z₀ k)‖ ^ 2 ≤
      (1 / (N : ℝ)) *
        (6 * (d : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 +
          12 * (d : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2) +
      48 * G * D * (δ + G) / ((N : ℝ) * η) * ∑ t ∈ Finset.Icc 1 N, β₁ t +
      108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 := by
  let Ω := Unit
  let mΩ : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun _ ↦ ⊤
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ ↦ le_rfl }
  let g : ℕ → Unit → EuclideanSpace ℝ (Fin d) :=
    fun k _ ↦ V (amsgradEGDetIter η δ β₁ β₂ V z₀ k)
  let gHat : ℕ → Unit → EuclideanSpace ℝ (Fin d) :=
    fun t _ ↦ V (amsgradEGDetShadow η δ β₁ β₂ V z₀ t)
  have hdet_eq : ∀ t : ℕ,
      (amsgradEGIter η δ β₁ β₂ z₀ (g · ()) (gHat · ()) t,
        amsgradMomHat β₁ (g · ()) (gHat · ()) t,
        amsgradVelHat β₂ (g · ()) (gHat · ()) t) =
      amsgradEGDetState η δ β₁ β₂ V z₀ t ∧
      amsgradEGShadow η δ β₁ β₂ z₀ (g · ()) (gHat · ()) t =
      amsgradEGDetShadow η δ β₁ β₂ V z₀ t := by
    intro t
    induction t with
    | zero =>
      simp only [amsgradEGIter_zero, amsgradMomHat_zero, amsgradVelHat_zero,
        amsgradEGDetState_zero, amsgradEGShadow_zero, amsgradEGDetShadow_zero, and_self]
    | succ r ih =>
      obtain ⟨ihst, _⟩ := ih
      have hz_r : amsgradEGIter η δ β₁ β₂ z₀ (g · ()) (gHat · ()) r =
          (amsgradEGDetState η δ β₁ β₂ V z₀ r).1 := congrArg Prod.fst ihst
      have hm_r : amsgradMomHat β₁ (g · ()) (gHat · ()) r =
          (amsgradEGDetState η δ β₁ β₂ V z₀ r).2.1 := congrArg (fun p ↦ p.2.1) ihst
      have hv_r : amsgradVelHat β₂ (g · ()) (gHat · ()) r =
          (amsgradEGDetState η δ β₁ β₂ V z₀ r).2.2 := congrArg (fun p ↦ p.2.2) ihst
      have hsh : amsgradEGShadow η δ β₁ β₂ z₀ (g · ()) (gHat · ()) (r + 1) =
          amsgradEGDetShadow η δ β₁ β₂ V z₀ (r + 1) := by
        rw [amsgradEGShadow_succ, amsgradEGDetShadow_succ]
        dsimp only
        rw [hz_r, amsgradMom_succ, hm_r,
          show g r () = V (amsgradEGDetState η δ β₁ β₂ V z₀ r).1 from by
            change V (amsgradEGDetIter η δ β₁ β₂ V z₀ r) = _
            rw [amsgradEGDetIter_apply]]
        have hv1 : amsgradVel β₂ (g · ()) (gHat · ()) (r + 1) =
            fun i ↦ amsgradVelStep β₂ ((amsgradEGDetState η δ β₁ β₂ V z₀ r).2.2 i)
              (V (amsgradEGDetState η δ β₁ β₂ V z₀ r).1 i) := by
          ext i; rw [amsgradVel_succ, hv_r]
          change amsgradVelStep _ _ (V (amsgradEGDetIter _ _ _ _ _ _ r) i) = _
          rw [amsgradEGDetIter_apply]
        rw [amsgradH_def, hv1]
      have hnext : (amsgradEGIter η δ β₁ β₂ z₀ (g · ()) (gHat · ()) (r + 1),
          amsgradMomHat β₁ (g · ()) (gHat · ()) (r + 1),
          amsgradVelHat β₂ (g · ()) (gHat · ()) (r + 1)) =
          amsgradEGDetState η δ β₁ β₂ V z₀ (r + 1) := by
        rw [amsgradEGDetState_succ]
        dsimp only
        have hm1 : amsgradMom β₁ (g · ()) (gHat · ()) (r + 1) =
            amsgradMomStep (β₁ (r + 1)) (amsgradEGDetState η δ β₁ β₂ V z₀ r).2.1
              (V (amsgradEGDetState η δ β₁ β₂ V z₀ r).1) := by
          rw [amsgradMom_succ, hm_r]
          change amsgradMomStep _ _ (V (amsgradEGDetIter _ _ _ _ _ _ r)) = _
          rw [amsgradEGDetIter_apply]
        have hmH1 : amsgradMomHat β₁ (g · ()) (gHat · ()) (r + 1) =
            amsgradMomStep (β₁ (r + 1)) (amsgradMom β₁ (g · ()) (gHat · ()) (r + 1))
              (V ((amsgradEGDetState η δ β₁ β₂ V z₀ r).1 +
                η • diagMul (diagInv (amsgradPrecond δ
                  (fun i ↦ amsgradVelStep β₂ ((amsgradEGDetState η δ β₁ β₂ V z₀ r).2.2 i)
                    (V (amsgradEGDetState η δ β₁ β₂ V z₀ r).1 i))))
                  (amsgradMomStep (β₁ (r + 1)) (amsgradEGDetState η δ β₁ β₂ V z₀ r).2.1
                    (V (amsgradEGDetState η δ β₁ β₂ V z₀ r).1)))) := by
          rw [amsgradMomHat_succ]; congr 1
          change V (amsgradEGDetShadow η δ β₁ β₂ V z₀ (r + 1)) = _
          rw [amsgradEGDetShadow_succ]
        have hv1 : amsgradVel β₂ (g · ()) (gHat · ()) (r + 1) =
            fun i ↦ amsgradVelStep β₂ ((amsgradEGDetState η δ β₁ β₂ V z₀ r).2.2 i)
              (V (amsgradEGDetState η δ β₁ β₂ V z₀ r).1 i) := by
          ext i; rw [amsgradVel_succ, hv_r]
          change amsgradVelStep _ _ (V (amsgradEGDetIter _ _ _ _ _ _ r) i) = _
          rw [amsgradEGDetIter_apply]
        have hvH1 : amsgradVelHat β₂ (g · ()) (gHat · ()) (r + 1) =
            fun i ↦ amsgradVelStep β₂
              (amsgradVelStep β₂ ((amsgradEGDetState η δ β₁ β₂ V z₀ r).2.2 i)
                (V (amsgradEGDetState η δ β₁ β₂ V z₀ r).1 i))
              (V ((amsgradEGDetState η δ β₁ β₂ V z₀ r).1 +
                η • diagMul (diagInv (amsgradPrecond δ
                  (fun i ↦ amsgradVelStep β₂ ((amsgradEGDetState η δ β₁ β₂ V z₀ r).2.2 i)
                    (V (amsgradEGDetState η δ β₁ β₂ V z₀ r).1 i))))
                  (amsgradMomStep (β₁ (r + 1)) (amsgradEGDetState η δ β₁ β₂ V z₀ r).2.1
                    (V (amsgradEGDetState η δ β₁ β₂ V z₀ r).1))) i) := by
          ext i; rw [amsgradVelHat_succ, hv1]; congr 1
          change V (amsgradEGDetShadow η δ β₁ β₂ V z₀ (r + 1)) i = _
          rw [amsgradEGDetShadow_succ]
        have hz1 : amsgradEGIter η δ β₁ β₂ z₀ (g · ()) (gHat · ()) (r + 1) =
            (amsgradEGDetState η δ β₁ β₂ V z₀ r).1 +
              η • diagMul (diagInv (amsgradPrecond δ
                (amsgradVelHat β₂ (g · ()) (gHat · ()) (r + 1))))
                (amsgradMomHat β₁ (g · ()) (gHat · ()) (r + 1)) := by
          rw [amsgradEGIter_succ, hz_r]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMul_apply,
            diagInv_apply, amsgradHhat_apply, amsgradPrecond_apply]
        ext1
        · exact hz1.trans (by rw [hvH1, hmH1, hm1])
        · ext1
          · exact hmH1.trans (by rw [hm1])
          · exact hvH1
      exact ⟨hnext, hsh⟩
  have hiter_eq : ∀ t, amsgradEGIter η δ β₁ β₂ z₀ (g · ()) (gHat · ()) t =
      amsgradEGDetIter η δ β₁ β₂ V z₀ t := fun t ↦ by
    rw [amsgradEGDetIter_apply]; exact congrArg Prod.fst (hdet_eq t).1
  have hsh_eq : ∀ t, amsgradEGShadow η δ β₁ β₂ z₀ (g · ()) (gHat · ()) t =
      amsgradEGDetShadow η δ β₁ β₂ V z₀ t := fun t ↦ (hdet_eq t).2
  have hunit_sm : ∀ f : Unit → EuclideanSpace ℝ (Fin d), StronglyMeasurable f := fun f ↦ by
    rw [show f = fun _ ↦ f () from funext fun () ↦ rfl]
    exact stronglyMeasurable_const
  have hbo : ∀ (n : ℕ) (zF gF : Unit → EuclideanSpace ℝ (Fin d)),
      (∀ u, gF u = V (zF u)) → (∀ u, ‖gF u‖ ≤ G) →
      BatchOracleEval ℱ n μ V zF gF 1 0 G := fun n zF gF heq hgb ↦
    { batch_pos := le_rfl
      z_meas := hunit_sm zF
      g_meas := hunit_sm gF
      g_int := integrable_const (μ := μ) (gF ())
      z_int := integrable_const (μ := μ) (V (zF ()))
      err_L2 := by
        have hz0 : (fun ω ↦ gF ω - V (zF ω)) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) :=
          funext fun u ↦ sub_eq_zero.mpr (heq u)
        rw [hz0]; exact memLp_const (0 : EuclideanSpace ℝ (Fin d))
      unbiased := by
        have hz0 : (fun ω ↦ gF ω - V (zF ω)) = 0 := funext fun u ↦ sub_eq_zero.mpr (heq u)
        rw [hz0, condExp_zero]
      var_le := by
        have hz0 : ∀ ω, ‖gF ω - V (zF ω)‖ ^ 2 = 0 := fun ω ↦ by
          rw [heq ω, sub_self, norm_zero, zero_pow two_ne_zero]
        simp_rw [hz0]
        simp only [integral_zero, sq, mul_zero, zero_div, le_refl]
      g_bdd := hgb }
  have hmain := thm_amsgradeg hN (ℱ := ℱ) (μ := μ) hmvi hL hG hD hδ hη hη_le hβ₂0 hβ₂1
    β₁ hβ₁ (fun _ ↦ 1) hLip (z₀ := fun _ ↦ z₀) stronglyMeasurable_const
    (g := g) (gHat := gHat)
    (fun t ht ↦ hbo _ _ _ (fun u ↦ by simp only [g, hiter_eq]) (fun _ ↦ by
      have ht1 := (Finset.mem_Icc.mp ht).1
      have htN := (Finset.mem_Icc.mp ht).2
      exact hg_bdd (t - 1) (by omega)))
    (fun t ht ↦ hbo _ _ _ (fun u ↦ by simp only [gHat, hsh_eq]) (fun _ ↦ hgHat_bdd t ht))
    (fun t ht _ ↦ by rw [hiter_eq]; exact hz_bdd t ht) hzStar
  simpa only [hiter_eq, integral_const, probReal_univ, one_smul, zero_pow two_ne_zero, mul_zero,
    zero_mul, zero_div, Finset.sum_mul, add_zero] using hmain

end StochasticAnalysis

/-! ### Non-Vacuity Witness on a 2D Bilinear Saddle Game -/

section NonVacuityWitness

private noncomputable def amsgradCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j _ := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def amsgradCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_amsgradCoinMeasure :
    IsProbabilityMeasure amsgradCoinMeasure where
  measure_univ := by
    simp only [amsgradCoinMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma stronglyMeasurable_top_bool {E : Type*} [TopologicalSpace E] (f : Bool → E) :
    StronglyMeasurable[⊤] f := by
  have heq : f = fun b ↦ if b = true then f true else f false := by
    funext b; cases b <;> rfl
  rw [heq]
  exact StronglyMeasurable.ite (by trivial : MeasurableSet[⊤] {b : Bool | b = true})
    stronglyMeasurable_const stronglyMeasurable_const

private lemma memLp_bool {E : Type*} [NormedAddCommGroup E] (μ : Measure Bool)
    [IsProbabilityMeasure μ] (f : Bool → E) : MemLp f 2 μ :=
  MemLp.of_bound (stronglyMeasurable_top_bool f |>.mono le_top).aestronglyMeasurable
    (max ‖f true‖ ‖f false‖)
    (ae_of_all μ fun b ↦ by cases b <;> simp)

/-- Concrete 2D bilinear saddle-game stochastic witness verifying all hypotheses of `thm_amsgradeg`
jointly (`d = 2`, `N = 1`, `M = 1`, `σ = 1`, `β₁ = 1 / 10`, `β₂ = 0`, `δ = 3`, `η = 1 ≤ δ / (3 L)`,
`G = 2`, `D = 2`, `V = -GameTheory.planarSkew`, `z₀ = (1, 0)`, fair-coin Rademacher noise),
with strictly random shadow iterates `zHat 1 true ≠ zHat 1 false`. -/
theorem exists_nontrivial_amsgradEG :
    let V : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -GameTheory.planarSkew x
    let β₁ : ℕ → ℝ := fun _ ↦ 1 / 10
    let M : ℕ → ℕ := fun _ ↦ 1
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (z₀ : Bool → EuclideanSpace ℝ (Fin 2))
      (g gHat : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧
      IsStandardMVI V 0 ∧
      (∀ u v, ‖V u - V v‖ ≤ 1 * ‖u - v‖) ∧
      StronglyMeasurable[ℱ 0] z₀ ∧
      (∀ ω, ‖z₀ ω‖ = 1) ∧
      (∀ t ∈ Finset.Icc 1 1,
        BatchOracleEval ℱ (2 * (t - 1)) μ V
          (fun ω ↦ amsgradEGIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) (t - 1))
          (g (t - 1)) (M t) 1 2) ∧
      (∀ t ∈ Finset.Icc 1 1,
        BatchOracleEval ℱ (2 * (t - 1) + 1) μ V
          (fun ω ↦ amsgradEGShadow 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) t)
          (gHat t) (M t) 1 2) ∧
      (∀ t ≤ 1, ∀ ω, ‖amsgradEGIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) t‖ ≤ 2) ∧
      amsgradEGShadow 1 3 β₁ 0 (z₀ true) (g · true) (gHat · true) 1 ≠
        amsgradEGShadow 1 3 β₁ 0 (z₀ false) (g · false) (gHat · false) 1 := by
  intro V β₁ M
  let : IsProbabilityMeasure amsgradCoinMeasure := isProbabilityMeasure_amsgradCoinMeasure
  let z₀_pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hz0_norm : ‖z₀_pt‖ = 1 := by
    have hsq : ‖z₀_pt‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_two]
      simp [z₀_pt]
    nlinarith [norm_nonneg z₀_pt]
  let z₀ : Bool → EuclideanSpace ℝ (Fin 2) := fun _ ↦ z₀_pt
  let noise0 : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then z₀_pt else -z₀_pt
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun k b ↦ if k = 0 then V z₀_pt + noise0 b else 0
  let zHat1 : Bool → EuclideanSpace ℝ (Fin 2) :=
    fun b ↦ amsgradEGShadow 1 3 β₁ 0 z₀_pt (g · b) (fun _ ↦ 0) 1
  let gHat : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun t b ↦ if t = 1 then V (zHat1 b) else 0
  have hmvi : IsStandardMVI V 0 := by
    refine isStandardMVI_iff.mpr fun x ↦ ?_
    simp only [V, sub_zero, inner_neg_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Fin.isValue, GameTheory.planarSkew_apply_zero,
      GameTheory.planarSkew_apply_one]
    linarith
  have hLip : ∀ u v, ‖V u - V v‖ ≤ 1 * ‖u - v‖ := by
    intro u v
    have hh := GameTheory.lipschitzWith_one_planarSkew.dist_le_mul u v
    have hneg : V u - V v = -(GameTheory.planarSkew u - GameTheory.planarSkew v) := by
      dsimp only [V]; abel
    rw [hneg, norm_neg]
    simpa only [NNReal.coe_one, dist_eq_norm] using hh
  have hV0 : V 0 = 0 := isStandardMVI_eq_zero_at_sol zero_le_one hLip hmvi
  have hV_norm : ∀ u, ‖V u‖ ≤ ‖u‖ := fun u ↦ by
    simpa only [hV0, sub_zero, one_mul] using hLip u 0
  have hzHat_eq : ∀ b, amsgradEGShadow 1 3 β₁ 0 (z₀ b) (g · b) (gHat · b) 1 = zHat1 b := fun b ↦ by
    have hm_eq : amsgradMom β₁ (g · b) (gHat · b) 1 = amsgradMom β₁ (g · b) (fun _ ↦ 0) 1 := by
      simp [amsgradMom_succ, amsgradMomHat_zero]
    have hH_eq : amsgradH 3 0 (g · b) (gHat · b) 1 = amsgradH 3 0 (g · b) (fun _ ↦ 0) 1 := by
      ext i; simp [amsgradH_apply, amsgradVel_succ, amsgradVelHat_zero]
    dsimp only [zHat1, z₀]
    simp only [amsgradEGShadow_succ, amsgradEGIter_zero, hm_eq, hH_eq]
  have hnoise_norm : ∀ b, ‖noise0 b‖ = 1 := by
    rintro (_ | _) <;> simp [noise0, hz0_norm]
  have hg0_bdd : ∀ b, ‖g 0 b‖ ≤ 2 := fun b ↦ by
    simp only [g, ↓reduceIte]
    have hVz : ‖V z₀_pt‖ ≤ 1 := (hV_norm z₀_pt).trans_eq hz0_norm
    linarith [norm_add_le (V z₀_pt) (noise0 b), hnoise_norm b]
  have hzHat1_bdd : ∀ b, ‖zHat1 b‖ ≤ 2 := fun b ↦ by
    have hg1 : ∀ s ∈ Finset.Icc 1 1, ‖g (s - 1) b‖ ≤ 2 := fun s hs ↦ by
      have hs1 : s = 1 := by simp only [Finset.mem_Icc] at hs; omega
      subst hs1; simpa using hg0_bdd b
    have hm_le : ‖amsgradMom β₁ (g · b) (fun _ ↦ 0) 1‖ ≤ 2 :=
      (amsgradMom_norm_le (β₁ := β₁) (g := (g · b)) (gHat := fun _ ↦ 0) (t := 1)
        (by norm_num : (0 : ℝ) ≤ 2) (fun _ _ ↦ ⟨by norm_num [β₁], by norm_num [β₁]⟩)
        hg1 (fun _ _ ↦ by norm_num)).1
    have hH_ge : ∀ i, (3 : ℝ) ≤ amsgradH 3 0 (g · b) (fun _ ↦ 0) 1 i := fun i ↦
      (amsgradH_bounds (δ := 3) (β₂ := 0) (G := 2) (g := (g · b)) (gHat := fun _ ↦ 0) (t := 1)
        (by norm_num : (0 : ℝ) ≤ 2) le_rfl zero_le_one hg1 (fun _ _ ↦ by norm_num) i).1
    have hstep : ‖zHat1 b - z₀_pt‖ ≤ 1 * 2 / 3 := by
      rw [show zHat1 b - z₀_pt = (1 : ℝ) • diagMul (diagInv (amsgradH 3 0 (g · b) (fun _ ↦ 0) 1))
          (amsgradMom β₁ (g · b) (fun _ ↦ 0) 1) by
        dsimp only [zHat1]; rw [amsgradEGShadow_succ, amsgradEGIter_zero, add_sub_cancel_left]]
      exact (norm_smul_diagMul_diagInv_le (by norm_num) zero_le_one hH_ge _).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le zero_le_one) (by norm_num))
    have htri : ‖zHat1 b‖ ≤ ‖zHat1 b - z₀_pt‖ + ‖z₀_pt‖ := by
      simpa [sub_add_cancel] using norm_add_le (zHat1 b - z₀_pt) z₀_pt
    linarith [hz0_norm]
  have hgHat1_bdd : ∀ b, ‖gHat 1 b‖ ≤ 2 := fun b ↦ by
    simp only [gHat, ↓reduceIte]
    exact (hV_norm (zHat1 b)).trans (hzHat1_bdd b)
  refine ⟨amsgradCoinMeasure, amsgradCoinFiltration, z₀, g, gHat,
    isProbabilityMeasure_amsgradCoinMeasure, hmvi, hLip, stronglyMeasurable_const,
    fun _ ↦ hz0_norm, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht1 : t = 1 := by simp only [Finset.mem_Icc] at ht; omega
    subst ht1
    have hz0_pt : ∀ ω, amsgradEGIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) (1 - 1) = z₀_pt :=
      fun ω ↦ by simp [amsgradEGIter_zero, z₀]
    refine
      { batch_pos := le_rfl
        z_meas := by simp_rw [hz0_pt]; exact stronglyMeasurable_const
        g_meas := stronglyMeasurable_top_bool _
        g_int := (memLp_bool amsgradCoinMeasure _).integrable one_le_two
        z_int := by simp_rw [hz0_pt]; exact integrable_const (μ := amsgradCoinMeasure) (V z₀_pt)
        err_L2 := by
          have heq : (fun ω ↦ g (1 - 1) ω - V (amsgradEGIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω)
              (1 - 1))) = noise0 := by
            ext ω; simp [g, z₀]
          rw [heq]; exact memLp_bool amsgradCoinMeasure noise0
        unbiased := by
          have heq : (fun ω ↦ g (1 - 1) ω - V (amsgradEGIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω)
              (1 - 1))) = noise0 := by
            ext ω; simp [g, z₀]
          rw [heq]
          change amsgradCoinMeasure[noise0 | ⊥] =ᵐ[amsgradCoinMeasure] 0
          rw [condExp_bot]
          refine Filter.Eventually.of_forall fun _ ↦ ?_
          simp only [Pi.zero_apply, amsgradCoinMeasure]
          rw [integral_add_measure
              (Integrable.smul_measure Integrable.of_finite (by simp))
              (Integrable.smul_measure Integrable.of_finite (by simp)),
            integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
          simp only [ENNReal.toReal_inv, noise0, ↓reduceIte, Bool.false_eq_true, smul_neg,
            add_neg_cancel]
        var_le := by
          have hnorm : ∀ ω, ‖g (1 - 1) ω - V (amsgradEGIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω)
              (1 - 1))‖ ^ 2 = 1 := fun ω ↦ by
            simp only [Nat.sub_self, amsgradEGIter_zero, g, ↓reduceIte, z₀, add_sub_cancel_left]
            rw [hnoise_norm ω, one_pow]
          simp_rw [hnorm]
          simp only [integral_const, probReal_univ, one_smul, M, one_pow, Nat.cast_one, div_one,
            le_refl]
        g_bdd := hg0_bdd }
  · intro t ht
    have ht1 : t = 1 := by simp only [Finset.mem_Icc] at ht; omega
    subst ht1
    refine
      { batch_pos := le_rfl
        z_meas := stronglyMeasurable_top_bool _
        g_meas := stronglyMeasurable_top_bool _
        g_int := (memLp_bool amsgradCoinMeasure _).integrable one_le_two
        z_int := (memLp_bool amsgradCoinMeasure _).integrable one_le_two
        err_L2 := by
          have heq : (fun ω ↦ gHat 1 ω -
              V (amsgradEGShadow 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) 1)) =
              fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
            ext ω; rw [hzHat_eq ω]; simp [gHat]
          rw [heq]; exact memLp_const 0
        unbiased := by
          have heq : (fun ω ↦ gHat 1 ω -
              V (amsgradEGShadow 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) 1)) = 0 := by
            ext ω; rw [hzHat_eq ω]; simp [gHat]
          rw [heq, condExp_zero]
        var_le := by
          have heq : ∀ ω, ‖gHat 1 ω -
              V (amsgradEGShadow 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) 1)‖ ^ 2 = 0 := fun ω ↦ by
            rw [hzHat_eq ω]; simp [gHat]
          simp_rw [heq]
          simp only [integral_zero, M, one_pow, Nat.cast_one, div_one, zero_le_one]
        g_bdd := hgHat1_bdd }
  · intro t ht ω
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [amsgradEGIter_zero, z₀]; linarith [hz0_norm]
    · rw [amsgradEGIter_succ, amsgradEGIter_zero]
      have hg1 : ∀ s ∈ Finset.Icc 1 1, ‖g (s - 1) ω‖ ≤ 2 := fun s hs ↦ by
        have hs1 : s = 1 := by simp only [Finset.mem_Icc] at hs; omega
        subst hs1; exact hg0_bdd ω
      have hgH1 : ∀ s ∈ Finset.Icc 1 1, ‖gHat s ω‖ ≤ 2 := fun s hs ↦ by
        have hs1 : s = 1 := by simp only [Finset.mem_Icc] at hs; omega
        subst hs1; exact hgHat1_bdd ω
      have hm_le : ‖amsgradMomHat β₁ (g · ω) (gHat · ω) 1‖ ≤ 2 :=
        (amsgradMom_norm_le (β₁ := β₁) (g := (g · ω)) (gHat := (gHat · ω)) (t := 1)
          (by norm_num : (0 : ℝ) ≤ 2) (fun _ _ ↦ ⟨by norm_num [β₁], by norm_num [β₁]⟩)
          hg1 hgH1).2
      have hH_ge : ∀ i, (3 : ℝ) ≤ amsgradHhat 3 0 (g · ω) (gHat · ω) 1 i := fun i ↦ by
        have hb := amsgradH_bounds (δ := 3) (β₂ := 0) (G := 2) (g := (g · ω))
          (gHat := (gHat · ω)) (t := 1) (by norm_num : (0 : ℝ) ≤ 2) le_rfl zero_le_one hg1 hgH1 i
        exact hb.1.trans hb.2.1
      have hstep : ‖(1 : ℝ) • diagMul (diagInv (amsgradHhat 3 0 (g · ω) (gHat · ω) 1))
          (amsgradMomHat β₁ (g · ω) (gHat · ω) 1)‖ ≤ 1 * 2 / 3 :=
        (norm_smul_diagMul_diagInv_le (by norm_num) zero_le_one hH_ge _).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le zero_le_one) (by norm_num))
      have htri : ‖z₀ ω + (1 : ℝ) • diagMul (diagInv (amsgradHhat 3 0 (g · ω) (gHat · ω) 1))
          (amsgradMomHat β₁ (g · ω) (gHat · ω) 1)‖ ≤
          ‖z₀ ω‖ + ‖(1 : ℝ) • diagMul (diagInv (amsgradHhat 3 0 (g · ω) (gHat · ω) 1))
            (amsgradMomHat β₁ (g · ω) (gHat · ω) 1)‖ := norm_add_le _ _
      have hz0w : ‖z₀ ω‖ = 1 := hz0_norm
      linarith
  · rw [hzHat_eq true, hzHat_eq false]
    have hgT0 : (g 0 true) 0 = 1 := by
      simp [g, V, z₀_pt, noise0, GameTheory.planarSkew_apply_zero]
    have hgF0 : (g 0 false) 0 = -1 := by
      simp [g, V, z₀_pt, noise0, GameTheory.planarSkew_apply_zero]
    have hz00 : z₀_pt 0 = 1 := by simp [z₀_pt]
    have hb1 : β₁ 1 = 1 / 10 := rfl
    have hT0 : (zHat1 true) 0 = 49 / 40 := by
      dsimp only [zHat1]
      rw [amsgradEGShadow_succ, amsgradEGIter_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        diagMul_apply, diagInv_apply, amsgradH_apply, amsgradVel_succ, amsgradVelHat_zero,
        amsgradVelStep_apply, amsgradMom_succ, amsgradMomHat_zero, amsgradMomStep_apply]
      simp only [Pi.zero_apply, smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul, hgT0, hz00,
        hb1]
      norm_num
    have hF0 : (zHat1 false) 0 = 31 / 40 := by
      dsimp only [zHat1]
      rw [amsgradEGShadow_succ, amsgradEGIter_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        diagMul_apply, diagInv_apply, amsgradH_apply, amsgradVel_succ, amsgradVelHat_zero,
        amsgradVelStep_apply, amsgradMom_succ, amsgradMomHat_zero, amsgradMomStep_apply]
      simp only [Pi.zero_apply, smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul, hgF0, hz00,
        hb1]
      norm_num
    intro h
    have h0 := congrArg (fun u ↦ u 0) h
    linarith

end NonVacuityWitness

end Papers.arxiv_2109_14213
