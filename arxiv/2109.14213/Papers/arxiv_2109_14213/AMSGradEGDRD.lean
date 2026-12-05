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

public import Papers.arxiv_2109_14213.AMSGradEGDRDBase
public import Papers.arxiv_2109_14213.AMSGradEGPrimal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extra Gradient AMSGrad with Dual Rate Decay (AMSGrad-EG-DRD) Convergence Theorems

Formalization of Theorem 2 (``, `main.tex:215-227`) and its momentum-decay
and deterministic corollaries for Algorithm 2 (`AMSGrad-EG-DRD`) from Dou and Li
(`arXiv:2109.14213v1`), *On the One-sided Convergence of Adam-type Algorithms in Non-convex
Non-concave Min-max Optimization*, built on `AMSGradEGDRDBase.lean`, `AMSGradEGMeas.lean`, and
`AMSGradEGPrimal.lean`.

## Main declarations

- `thm_amsgradeg_drd`: unconditional one-sided convergence of `AMSGrad-EG-DRD` under one-sided
  MVI (`IsOneSidedMVI`), `L`-Lipschitz continuity, bounded stochastic gradients, and step size
  `η ≤ δ / (3 * L)` with exact published constants `(15 + 3 log N, 6, 150, 48, 108)`.
- `thm_amsgradeg_drd_uniform_draw`: uniform-draw expectation formulation over `{0, …, N - 1}`.
- `thm_amsgradeg_drd_geom_decay`, `thm_amsgradeg_drd_harmonic_decay`: geometric
  (`β₁ t = β₀ * lam ^ (t - 1)`) and harmonic (`β₁ t = 1 / t`) momentum-decay corollaries.
- `thm_amsgradeg_drd_deterministic`: exact-gradient (`σ = 0`) specialization for
  `amsgradEGDrdDetIter`.
- `exists_nontrivial_amsgradEG_drd`: concrete 2D non-monotone saddle-game stochastic witness
  satisfying `IsOneSidedMVI` while violating `IsStandardMVI` at every point, verifying all
  hypotheses of `thm_amsgradeg_drd` jointly with random shadow iterates.

## Source correspondence

- `main.tex:215-230` (``): `thm_amsgradeg_drd` and corollaries.

## Formalization notes

- Main Theorem 2 (``) holds unconditionally as stated with its exact
  published constants `(15 + 3 log N, 6, 150, 48, 108)` (despite the primal shadow-displacement and
  factor-of-4 slips in Lemmas B.1 and B.3, documented in `README.md` and `Errata.lean`).
-/

open scoped InnerProductSpace MeasureTheory ProbabilityTheory BigOperators ENNReal
open MeasureTheory ProbabilityTheory

public section

namespace Papers.arxiv_2109_14213

section StochasticAnalysisDRD

private lemma prod_norm_le_add_norm {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) :
    ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  have hsq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 z
  have hmul : 0 ≤ 2 * ‖z.fst‖ * ‖z.snd‖ :=
    mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _)
  have hle : ‖z‖ ^ 2 ≤ (‖z.fst‖ + ‖z.snd‖) ^ 2 := by nlinarith
  nlinarith [norm_nonneg z, norm_nonneg z.fst, norm_nonneg z.snd]

private lemma fst_norm_le_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) :
    ‖z.fst‖ ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 z
  nlinarith [norm_nonneg z, norm_nonneg z.fst, sq_nonneg ‖z.snd‖]

private lemma snd_norm_le_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (z : WithLp 2 (E₁ × E₂)) :
    ‖z.snd‖ ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 z
  nlinarith [norm_nonneg z, norm_nonneg z.snd, sq_nonneg ‖z.fst‖]

private lemma sm_prod_fst {Ω E₁ E₂ : Type*} {m₀ : MeasurableSpace Ω}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {f : Ω → WithLp 2 (E₁ × E₂)} (hf : StronglyMeasurable[m₀] f) :
    StronglyMeasurable[m₀] (fun ω ↦ (f ω).fst) :=
  (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).comp_stronglyMeasurable hf

private lemma sm_prod_snd {Ω E₁ E₂ : Type*} {m₀ : MeasurableSpace Ω}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {f : Ω → WithLp 2 (E₁ × E₂)} (hf : StronglyMeasurable[m₀] f) :
    StronglyMeasurable[m₀] (fun ω ↦ (f ω).snd) :=
  (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂)).comp_stronglyMeasurable hf

private lemma sum_Icc_one_geom_drd_le {β₁ r : ℝ} (hβ₁ : 0 ≤ β₁) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (N : ℕ) :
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

private lemma drd_coeff_bound {n₁ n₂ N : ℕ} (hN : 1 ≤ N) {L G D δ η : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ) (hη : 0 < η) (hη_le : η ≤ δ / (3 * L)) :
    let C_Y : ℝ := if n₂ = 0 then 0 else L ^ 2 * (η ^ 2 * G ^ 2 / δ ^ 2) * (1 + Real.log (N : ℝ))
    let C_Sy : ℝ := if n₂ = 0 then 0 else (G ^ 2 / δ) * (1 + Real.log (N : ℝ))
    6 * (n₁ : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 ≤
        6 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 ∧
      12 * (n₁ : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 +
        (212 / 637) * (δ + G) * C_Sy +
        (13880965 / 684775) * ((δ + G) / δ) * C_Y ≤
      (15 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 := by
  intro C_Y C_Sy
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hstep_eta : η * L ≤ δ / 3 := by
    have := mul_le_mul_of_nonneg_right hη_le hL.le
    linarith [show (δ / (3 * L)) * L = δ / 3 by field_simp [hL.ne']]
  have hn1_le : (n₁ : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n₁ n₂
  have hD_mono : 6 * (n₁ : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 ≤
      6 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 := by
    have hcoeff : 0 ≤ 6 * D ^ 2 * (δ + G) ^ 2 / η ^ 2 := by positivity
    calc
      6 * (n₁ : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2
          = (6 * D ^ 2 * (δ + G) ^ 2 / η ^ 2) * (n₁ : ℝ) := by ring
      _ ≤ (6 * D ^ 2 * (δ + G) ^ 2 / η ^ 2) * ((n₁ + n₂ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hn1_le hcoeff
      _ = 6 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 := by ring
  refine ⟨hD_mono, ?_⟩
  by_cases hn2 : n₂ = 0
  · simp only [C_Sy, C_Y, hn2, ↓reduceIte, mul_zero, add_zero]
    have hterm_nn : 0 ≤ (n₁ : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 := by positivity
    have hc : (12 : ℝ) ≤ 15 + 3 * Real.log (N : ℝ) := by linarith
    calc
      12 * (n₁ : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2
          = 12 * ((n₁ : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2) := by ring
      _ ≤ (15 + 3 * Real.log (N : ℝ)) * ((n₁ : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_right hc hterm_nn
      _ = (15 + 3 * Real.log (N : ℝ)) * ((n₁ + 0 : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 := by
          simp only [Nat.add_zero]; ring
  · have hn12_ge1 : (1 : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₁ + n₂)
    have hηL_sq : (η * L / δ) ^ 2 ≤ 1 / 9 := by
      have h1 : 0 ≤ η * L / δ := by positivity
      have h2 : η * L / δ ≤ 1 / 3 := (div_le_iff₀ hδ).mpr (by linarith)
      nlinarith
    have hcoef3 : (212 / 637 : ℝ) + (13880965 / 684775) * (η * L / δ) ^ 2 ≤ 3 := by
      have h1 : (13880965 / 684775 : ℝ) * (η * L / δ) ^ 2 ≤ (13880965 / 684775) * (1 / 9) :=
        mul_le_mul_of_nonneg_left hηL_sq (by norm_num)
      linarith
    have hcomb_eq :
        (212 / 637 : ℝ) * (δ + G) * C_Sy + (13880965 / 684775) * ((δ + G) / δ) * C_Y =
          ((212 / 637 : ℝ) + (13880965 / 684775) * (η * L / δ) ^ 2) *
            ((δ + G) * (G ^ 2 / δ) * (1 + Real.log (N : ℝ))) := by
      simp only [C_Sy, C_Y, hn2, ↓reduceIte]
      field_simp [hδ.ne']
    have hbase_le : (δ + G) * (G ^ 2 / δ) ≤ G ^ 2 * (δ + G) ^ 2 / δ ^ 2 := by
      have hdiff : G ^ 2 * (δ + G) ^ 2 / δ ^ 2 - (δ + G) * (G ^ 2 / δ) =
          G ^ 3 * (δ + G) / δ ^ 2 := by field_simp [hδ.ne']; ring
      have hpos : 0 ≤ G ^ 3 * (δ + G) / δ ^ 2 := by positivity
      linarith
    have hcomb_le :
        (212 / 637 : ℝ) * (δ + G) * C_Sy + (13880965 / 684775) * ((δ + G) / δ) * C_Y ≤
          3 * (1 + Real.log (N : ℝ)) * (G ^ 2 * (δ + G) ^ 2 / δ ^ 2) := by
      rw [hcomb_eq]
      have hA : 0 ≤ (δ + G) * (G ^ 2 / δ) * (1 + Real.log (N : ℝ)) := by positivity
      have h3log : 0 ≤ 3 * (1 + Real.log (N : ℝ)) := by linarith
      have h1 := mul_le_mul_of_nonneg_right hcoef3 hA
      have h2 := mul_le_mul_of_nonneg_right hbase_le h3log
      linarith [show 3 * ((δ + G) * (G ^ 2 / δ) * (1 + Real.log (N : ℝ))) =
          (δ + G) * (G ^ 2 / δ) * (3 * (1 + Real.log (N : ℝ))) by ring,
        show G ^ 2 * (δ + G) ^ 2 / δ ^ 2 * (3 * (1 + Real.log (N : ℝ))) =
          3 * (1 + Real.log (N : ℝ)) * (G ^ 2 * (δ + G) ^ 2 / δ ^ 2) by ring]
    have h1_le :
        3 * (1 + Real.log (N : ℝ)) * (G ^ 2 * (δ + G) ^ 2 / δ ^ 2) ≤
          (3 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 := by
      have hc : 0 ≤ (3 + 3 * Real.log (N : ℝ)) * (G ^ 2 * (δ + G) ^ 2 / δ ^ 2) := by positivity
      have hm := le_mul_of_one_le_left hc hn12_ge1
      linarith [show ((n₁ + n₂ : ℕ) : ℝ) * ((3 + 3 * Real.log (N : ℝ)) *
            (G ^ 2 * (δ + G) ^ 2 / δ ^ 2)) =
          (3 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 by ring,
        show 3 * (1 + Real.log (N : ℝ)) * (G ^ 2 * (δ + G) ^ 2 / δ ^ 2) =
          (3 + 3 * Real.log (N : ℝ)) * (G ^ 2 * (δ + G) ^ 2 / δ ^ 2) by ring]
    have h2_le :
        12 * (n₁ : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 ≤
          12 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 := by
      have hc : 0 ≤ 12 * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 := by positivity
      calc
        12 * (n₁ : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2
            = (12 * G ^ 2 * (δ + G) ^ 2 / δ ^ 2) * (n₁ : ℝ) := by ring
        _ ≤ (12 * G ^ 2 * (δ + G) ^ 2 / δ ^ 2) * ((n₁ + n₂ : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hn1_le hc
        _ = 12 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 := by ring
    calc
      12 * (n₁ : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 +
          (212 / 637) * (δ + G) * C_Sy + (13880965 / 684775) * ((δ + G) / δ) * C_Y
          ≤ 12 * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 +
              (3 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 := by
              linarith
      _ = (15 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 := by
          ring

/-- Unconditional one-sided convergence of Extra Gradient AMSGrad with Dual Rate Decay
(`thm-amsgradegDRD`, `main.tex:215-227`) under one-sided MVI, `L`-Lipschitz continuity,
bounded mini-batch stochastic gradients, and step size `η ≤ δ / (3 * L)` with exact published
constants `(15 + 3 * Real.log N, 6, 150, 48, 108)`. -/
theorem thm_amsgradeg_drd {n₁ n₂ N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hmvi : IsOneSidedMVI V zStar)
    {L G D δ η σ β₂ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hη : 0 < η) (hη_le : η ≤ δ / (3 * L))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (β₁ : ℕ → ℝ) (hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1)
    (M : ℕ → ℕ) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z₀ : Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hz0_meas : StronglyMeasurable[ℱ 0] z₀)
    {g gHat : ℕ → Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hg : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1)) μ V
        (fun ω ↦ amsgradEGDrdIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) (t - 1))
        (g (t - 1)) (M t) σ G)
    (hgHat : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1) + 1) μ V
        (fun ω ↦ amsgradEGDrdShadow η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t)
        (gHat t) (M t) σ G)
    (hz_bdd : ∀ t ≤ N, ∀ ω, ‖amsgradEGDrdIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D) :
    let z := fun t ω ↦ amsgradEGDrdIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖(V (z k ω)).fst‖ ^ 2 ∂μ ≤
      (15 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 /
          ((N : ℝ) * δ ^ 2) +
        6 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * (δ + G) ^ 2 / ((N : ℝ) * η ^ 2) +
        150 * σ ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) +
        48 * G * D * (δ + G) / ((N : ℝ) * η) * ∑ t ∈ Finset.Icc 1 N, β₁ t +
        108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 := by
  intro z
  have hV_cont : Continuous V := lip_continuous hL hLip
  have hstep_eta : η * L ≤ δ / 3 := by
    have := mul_le_mul_of_nonneg_right hη_le hL.le
    linarith [show (δ / (3 * L)) * L = δ / 3 by field_simp [hL.ne']]
  let zHat : ℕ → Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
    fun t ω ↦ amsgradEGDrdShadow η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin n₁) := fun t ω ↦ (z t ω).fst
  let xHat : ℕ → Ω → EuclideanSpace ℝ (Fin n₁) := fun t ω ↦ (zHat t ω).fst
  let gX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁) := fun k ω ↦ (g k ω).fst
  let gHatX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁) := fun k ω ↦ (gHat k ω).fst
  let mX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁) := fun t ω ↦ amsgradMom β₁ (gX · ω) (gHatX · ω) t
  let mHatX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁) :=
    fun t ω ↦ amsgradMomHat β₁ (gX · ω) (gHatX · ω) t
  let Hx : ℕ → Ω → Fin n₁ → ℝ := fun t ω ↦ amsgradH δ β₂ (gX · ω) (gHatX · ω) t
  let HhatX : ℕ → Ω → Fin n₁ → ℝ := fun t ω ↦ amsgradHhat δ β₂ (gX · ω) (gHatX · ω) t
  let Y : ℕ → Ω → ℝ := fun t ω ↦ L * ‖(zHat t ω).snd - (z (t - 1) ω).snd‖
  let Sy : ℕ → Ω → ℝ := fun t ω ↦ δ * ‖(zHat t ω).snd - (z (t - 1) ω).snd‖ ^ 2
  let C_Y : ℝ := if n₂ = 0 then 0 else L ^ 2 * (η ^ 2 * G ^ 2 / δ ^ 2) * (1 + Real.log (N : ℝ))
  let C_Sy : ℝ := if n₂ = 0 then 0 else (G ^ 2 / δ) * (1 + Real.log (N : ℝ))
  have hx0_meas : StronglyMeasurable[ℱ 0] (x 0) :=
    sm_prod_fst (by simpa only [z, amsgradEGDrdIter_zero] using hz0_meas)
  have hx_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      x t ω = x (t - 1) ω +
        η • diagMul (diagInv (amsgradHhat δ β₂ (gX · ω) (gHatX · ω) t))
          (amsgradMomHat β₁ (gX · ω) (gHatX · ω) t) := by
    intro t ht ω
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [x, z, amsgradEGDrdIter_fst_eq, amsgradEGIter_succ, Nat.add_sub_cancel, gX, gHatX]
  have hxHat_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      xHat t ω = x (t - 1) ω + η • diagMul (diagInv (Hx t ω)) (mX t ω) := by
    intro t ht ω
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [xHat, x, zHat, z, Hx, mX, amsgradEGDrdShadow_fst_eq, amsgradEGDrdIter_fst_eq,
      amsgradEGShadow_succ, Nat.add_sub_cancel, gX, gHatX]
  have hgX_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (gX (t - 1)) :=
    fun t ht ↦ sm_prod_fst (hg t ht).g_meas
  have hgHatX_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * t)] (gHatX t) := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    rw [show 2 * t = 2 * (t - 1) + 1 + 1 by omega]
    exact sm_prod_fst (hgHat t ht).g_meas
  have hgX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gX (t - 1) ω‖ ≤ G :=
    fun t ht ω ↦ (fst_norm_le_prod _).trans ((hg t ht).g_bdd ω)
  have hgHatX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gHatX t ω‖ ≤ G :=
    fun t ht ω ↦ (fst_norm_le_prod _).trans ((hgHat t ht).g_bdd ω)
  obtain ⟨hm_meas, hm_odd⟩ := amsgrad_primal_meas ℱ β₁ hG.le hβ₂0 hβ₂1
    hx0_meas hx_rec hgX_meas hgHatX_meas hgX_bdd hgHatX_bdd
  have hdual_pt : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      ‖(zHat t ω).snd - (z (t - 1) ω).snd‖ ^ 2 ≤ (η ^ 2 / (t : ℝ)) * (G ^ 2 / δ ^ 2) := by
    intro t ht ω
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hsub := icc_sub (Finset.mem_Icc.mp ht).2
    exact amsgrad_drd_dual_step_norm_sq hδ hη.le hG.le hβ₂0 hβ₂1 ht1
      (fun s hs ↦ hβ₁ s (hsub s hs)) (fun s hs ↦ (hg s (hsub s hs)).g_bdd ω)
      (fun s hs ↦ (hgHat s (hsub s hs)).g_bdd ω)
  have hY_sm : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[mΩ] (Y t) := fun t ht ↦ by
    have hdz : StronglyMeasurable[mΩ] (fun ω ↦ (zHat t ω).snd - (z (t - 1) ω).snd) :=
      (sm_prod_snd ((hgHat t ht).z_meas.mono (ℱ.le _))).sub
        (sm_prod_snd ((hg t ht).z_meas.mono (ℱ.le _)))
    exact sm_const_mul L hdz.norm
  have hY_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ (Y t ω) ^ 2) μ := fun t ht ↦ by
    refine int_bdd (C := L ^ 2 * ((η ^ 2 / (t : ℝ)) * (G ^ 2 / δ ^ 2)))
      (sm_pow_two (hY_sm t ht)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h2 : (Y t ω) ^ 2 = L ^ 2 * ‖(zHat t ω).snd - (z (t - 1) ω).snd‖ ^ 2 := by
      dsimp only [Y]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hdual_pt t ht ω) (sq_nonneg L)
  have hSy_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦ Sy t ω / η ^ 2) μ := fun t ht ↦ by
    have hsm : StronglyMeasurable[mΩ] (fun ω ↦ Sy t ω / η ^ 2) := by
      have heq : (fun ω ↦ Sy t ω / η ^ 2) =
          fun ω ↦ (δ / η ^ 2) * ‖(zHat t ω).snd - (z (t - 1) ω).snd‖ ^ 2 := by
        ext ω; dsimp only [Sy]; ring
      rw [heq]
      have hdz : StronglyMeasurable[mΩ] (fun ω ↦ (zHat t ω).snd - (z (t - 1) ω).snd) :=
        (sm_prod_snd ((hgHat t ht).z_meas.mono (ℱ.le _))).sub
          (sm_prod_snd ((hg t ht).z_meas.mono (ℱ.le _)))
      exact sm_const_mul (δ / η ^ 2) (sm_pow_two hdz.norm)
    refine int_bdd (C := G ^ 2 / δ) hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ Sy t ω / η ^ 2 := by dsimp only [Sy]; positivity
    rw [Real.norm_of_nonneg hnn]
    have h1 : Sy t ω / η ^ 2 ≤ G ^ 2 / ((t : ℝ) * δ) := by
      dsimp only [Sy]
      have hd := mul_le_mul_of_nonneg_left (hdual_pt t ht ω) hδ.le
      have hdiv := div_le_div_of_nonneg_right hd (sq_nonneg η)
      refine hdiv.trans_eq ?_
      field_simp [hη.ne', hδ.ne']
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
    have htd : δ ≤ (t : ℝ) * δ := le_mul_of_one_le_left hδ.le ht1
    exact h1.trans (div_le_div_of_nonneg_left (sq_nonneg G) hδ htd)
  have hY_sum : ∑ t ∈ Finset.Icc 1 N, ∫ ω, (Y t ω) ^ 2 ∂μ ≤ C_Y := by
    by_cases hn2 : n₂ = 0
    · have hy0 : ∀ t ∈ Finset.Icc 1 N, ∀ ω, Y t ω = 0 := fun t _ ω ↦ by
        subst hn2
        have heq : (zHat t ω).snd - (z (t - 1) ω).snd = 0 := Subsingleton.elim _ _
        simp [Y, heq]
      have hs0 : ∑ t ∈ Finset.Icc 1 N, ∫ ω, (Y t ω) ^ 2 ∂μ = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          simp_rw [hy0 t ht, zero_pow two_ne_zero, integral_zero]
      rw [hs0]; simp [C_Y, hn2]
    · have hsum_int := int_sum (Finset.Icc 1 N) (fun t ω ↦ (Y t ω) ^ 2) hY_int
      rw [← integral_sum_finset (Finset.Icc 1 N) _ hY_int]
      refine (integral_mono hsum_int (integrable_const C_Y) fun ω ↦ ?_).trans_eq
        (by simp only [integral_const, probReal_univ, one_smul])
      have hds := amsgrad_drd_dual_sum (z₀ := z₀ ω) (g := (g · ω)) (gHat := (gHat · ω))
        hN hδ hη.le hG.le hβ₂0 hβ₂1 hβ₁ (fun s hs ↦ (hg s hs).g_bdd ω)
        (fun s hs ↦ (hgHat s hs).g_bdd ω)
      dsimp only at hds
      have hmul := mul_le_mul_of_nonneg_left hds (sq_nonneg L)
      simp only [Y, mul_pow, ← Finset.mul_sum]
      refine hmul.trans_eq ?_
      simp only [C_Y, hn2, ↓reduceIte]; ring
  have hSy_sum : ∑ t ∈ Finset.Icc 1 N, ∫ ω, Sy t ω / η ^ 2 ∂μ ≤ C_Sy := by
    by_cases hn2 : n₂ = 0
    · have hsy0 : ∀ t ∈ Finset.Icc 1 N, ∀ ω, Sy t ω = 0 := fun t _ ω ↦ by
        subst hn2
        have heq : (zHat t ω).snd - (z (t - 1) ω).snd = 0 := Subsingleton.elim _ _
        simp [Sy, heq]
      have hs0 : ∑ t ∈ Finset.Icc 1 N, ∫ ω, Sy t ω / η ^ 2 ∂μ = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by simp_rw [hsy0 t ht, zero_div, integral_zero]
      rw [hs0]; simp [C_Sy, hn2]
    · have hsum_int := int_sum (Finset.Icc 1 N) (fun t ω ↦ Sy t ω / η ^ 2) hSy_int
      rw [← integral_sum_finset (Finset.Icc 1 N) _ hSy_int]
      refine (integral_mono hsum_int (integrable_const C_Sy) fun ω ↦ ?_).trans_eq
        (by simp only [integral_const, probReal_univ, one_smul])
      have hds := amsgrad_drd_dual_sum (z₀ := z₀ ω) (g := (g · ω)) (gHat := (gHat · ω))
        hN hδ hη.le hG.le hβ₂0 hβ₂1 hβ₁ (fun s hs ↦ (hg s hs).g_bdd ω)
        (fun s hs ↦ (hgHat s hs).g_bdd ω)
      dsimp only at hds
      have hmul := mul_le_mul_of_nonneg_left hds (by positivity : 0 ≤ δ / η ^ 2)
      have hsum_eq : ∑ t ∈ Finset.Icc 1 N, Sy t ω / η ^ 2 =
          (δ / η ^ 2) * ∑ t ∈ Finset.Icc 1 N, ‖(zHat t ω).snd - (z (t - 1) ω).snd‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only [Sy]; ring
      rw [hsum_eq]
      refine hmul.trans_eq ?_
      simp only [C_Sy, hn2, ↓reduceIte]; field_simp [hη.ne', hδ.ne']
  have hVx_bound : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖(V (z (t - 1) ω)).fst‖ ≤ 2 * L * D := by
    intro t ht ω
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
    have hdist : ‖(z (t - 1) ω).fst - zStar.fst‖ ≤ 2 * D := by
      have h1 : ‖(z (t - 1) ω).fst - zStar.fst‖ = ‖(z (t - 1) ω - zStar).fst‖ := rfl
      rw [h1]
      exact (fst_norm_le_prod _).trans
        ((norm_sub_le (z (t - 1) ω) zStar).trans (by linarith [hz_bdd (t - 1) (by omega) ω]))
    exact (norm_fst_le_lip_of_isOneSidedMVI hL.le hLip hmvi (z (t - 1) ω)).trans
      ((mul_le_mul_of_nonneg_left hdist hL.le).trans_eq (by ring))
  have hVx_aeG : ∀ t ∈ Finset.Icc 1 N, ∀ᵐ ω ∂μ, ‖(V (z (t - 1) ω)).fst‖ ≤ G := by
    intro t ht
    filter_upwards [(hg t ht).ae_norm_V_le hV_cont] with ω hV_le
    exact (fst_norm_le_prod (V (z (t - 1) ω))).trans hV_le
  have hVxHat_lip : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      ‖(V (zHat t ω)).fst - (V (z (t - 1) ω)).fst‖ ≤ L * ‖xHat t ω - x (t - 1) ω‖ + Y t ω := by
    intro t _ ω
    have h1 : ‖(V (zHat t ω)).fst - (V (z (t - 1) ω)).fst‖ =
        ‖(V (zHat t ω) - V (z (t - 1) ω)).fst‖ := rfl
    rw [h1]
    have h2 : ‖V (zHat t ω) - V (z (t - 1) ω)‖ ≤ L * ‖zHat t ω - z (t - 1) ω‖ :=
      hLip (zHat t ω) (z (t - 1) ω)
    have h3 : ‖zHat t ω - z (t - 1) ω‖ ≤
        ‖xHat t ω - x (t - 1) ω‖ + ‖(zHat t ω).snd - (z (t - 1) ω).snd‖ :=
      prod_norm_le_add_norm (zHat t ω - z (t - 1) ω)
    calc ‖(V (zHat t ω) - V (z (t - 1) ω)).fst‖
        ≤ ‖V (zHat t ω) - V (z (t - 1) ω)‖ := fst_norm_le_prod _
      _ ≤ L * ‖zHat t ω - z (t - 1) ω‖ := h2
      _ ≤ L * (‖xHat t ω - x (t - 1) ω‖ + ‖(zHat t ω).snd - (z (t - 1) ω).snd‖) :=
          mul_le_mul_of_nonneg_left h3 hL.le
      _ = L * ‖xHat t ω - x (t - 1) ω‖ + Y t ω := by dsimp only [Y]; ring
  have hVxHat_lip_sq : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      ‖(V (zHat t ω)).fst - (V (z (t - 1) ω)).fst‖ ^ 2 ≤
        L ^ 2 * ‖xHat t ω - x (t - 1) ω‖ ^ 2 + (L ^ 2 / δ) * Sy t ω := by
    intro t _ ω
    have h1 : ‖(V (zHat t ω)).fst - (V (z (t - 1) ω)).fst‖ ≤
        L * ‖zHat t ω - z (t - 1) ω‖ :=
      (fst_norm_le_prod (V (zHat t ω) - V (z (t - 1) ω))).trans (hLip (zHat t ω) (z (t - 1) ω))
    have h2 : ‖(V (zHat t ω)).fst - (V (z (t - 1) ω)).fst‖ ^ 2 ≤
        L ^ 2 * ‖zHat t ω - z (t - 1) ω‖ ^ 2 := by
      have hLnn : 0 ≤ L * ‖zHat t ω - z (t - 1) ω‖ := by positivity
      nlinarith [norm_nonneg ((V (zHat t ω)).fst - (V (z (t - 1) ω)).fst)]
    refine h2.trans_eq ?_
    rw [prod_norm_sq_eq]
    change L ^ 2 * (‖xHat t ω - x (t - 1) ω‖ ^ 2 + ‖(zHat t ω).snd - (z (t - 1) ω).snd‖ ^ 2) = _
    dsimp only [Sy]
    field_simp [hδ.ne']
  have hcross_zero : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ⟪gHatX t ω - (V (zHat t ω)).fst, xHat t ω - zStar.fst⟫_ℝ ∂μ = 0 := by
    intro t ht
    let embedX : EuclideanSpace ℝ (Fin n₁) →
        WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
      fun u ↦ WithLp.toLp 2 (u, 0)
    have hembed_cont : Continuous embedX :=
      (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_id.prodMk continuous_const)
    let u : Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
      fun ω ↦ embedX ((zHat t ω - zStar).fst)
    have hu_meas : StronglyMeasurable[ℱ (2 * (t - 1) + 1)] u :=
      hembed_cont.comp_stronglyMeasurable
        (sm_prod_fst ((hgHat t ht).z_meas.sub stronglyMeasurable_const))
    have hdx : ∀ ω, ‖xHat t ω - zStar.fst‖ ≤ 2 * D + η * G / δ := fun ω ↦ by
      have ht1 := (Finset.mem_Icc.mp ht).1
      have htN := (Finset.mem_Icc.mp ht).2
      have hstep : ‖xHat t ω - x (t - 1) ω‖ ≤ η * G / δ := by
        rw [hxHat_rec t ht ω, add_sub_cancel_left]
        have hsub_s := icc_sub htN
        have hm_le := (amsgradMom_norm_le (β₁ := β₁) (g := (gX · ω)) (gHat := (gHatX · ω))
          (t := t) hG.le (fun s hs ↦ hβ₁ s (hsub_s s hs))
          (fun s hs ↦ hgX_bdd s (hsub_s s hs) ω)
          (fun s hs ↦ hgHatX_bdd s (hsub_s s hs) ω)).1
        have hH_ge := fun i ↦ (amsgradH_bounds (δ := δ) (β₂ := β₂) (g := (gX · ω))
          (gHat := (gHatX · ω)) (t := t) hG.le hβ₂0 hβ₂1
          (fun s hs ↦ hgX_bdd s (hsub_s s hs) ω)
          (fun s hs ↦ hgHatX_bdd s (hsub_s s hs) ω) i).1
        exact (norm_smul_diagMul_diagInv_le hδ hη.le hH_ge _).trans
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hη.le) hδ.le)
      have hxp : ‖x (t - 1) ω - zStar.fst‖ ≤ 2 * D :=
        (fst_norm_le_prod (z (t - 1) ω - zStar)).trans
          ((norm_sub_le _ zStar).trans (by linarith [hz_bdd (t - 1) (by omega) ω]))
      rw [show xHat t ω - zStar.fst = (xHat t ω - x (t - 1) ω) + (x (t - 1) ω - zStar.fst) by
        abel]
      exact (norm_add_le _ _).trans (add_le_add hstep hxp |>.trans_eq (by ring))
    have hu_bdd : ∀ ω, ‖u ω‖ ≤ 2 * D + η * G / δ := fun ω ↦ by
      have hsq : ‖u ω‖ ^ 2 ≤ (2 * D + η * G / δ) ^ 2 := by
        rw [prod_norm_sq_eq]
        change ‖xHat t ω - zStar.fst‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin n₂))‖ ^ 2 ≤ _
        rw [norm_zero, sq (0 : ℝ), mul_zero, add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdx ω) 2
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hu_L2 : MemLp u 2 μ :=
      MemLp.of_bound (hu_meas.mono (ℱ.le _)).aestronglyMeasurable (2 * D + η * G / δ)
        (ae_of_all μ hu_bdd)
    have hinner_eq : (fun ω ↦ ⟪gHatX t ω - (V (zHat t ω)).fst, xHat t ω - zStar.fst⟫_ℝ) =
        fun ω ↦ ⟪gHat t ω - V (zHat t ω), u ω⟫_ℝ := by
      ext ω
      rw [WithLp.prod_inner_apply]
      change ⟪gHatX t ω - (V (zHat t ω)).fst, xHat t ω - zStar.fst⟫_ℝ =
        ⟪gHatX t ω - (V (zHat t ω)).fst, xHat t ω - zStar.fst⟫_ℝ +
          ⟪(gHat t ω - V (zHat t ω)).snd, 0⟫_ℝ
      simp
    rw [hinner_eq]
    exact (hgHat t ht).integral_err_inner_eq_zero hu_meas hu_L2
  have hvar_prev : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ‖gX (t - 1) ω - (V (z (t - 1) ω)).fst‖ ^ 2 ∂μ ≤ σ ^ 2 / (M t : ℝ) := by
    intro t ht
    have herr_sq_int : Integrable (fun ω ↦ ‖g (t - 1) ω - V (z (t - 1) ω)‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hg t ht).err_L2.aestronglyMeasurable).mp (hg t ht).err_L2
    have hfst_m : AEStronglyMeasurable
        (fun ω ↦ ‖gX (t - 1) ω - (V (z (t - 1) ω)).fst‖ ^ 2) μ :=
      (sm_pow_two ((sm_prod_fst ((hg t ht).g_meas.mono (ℱ.le _))).sub
        (sm_prod_fst (hV_cont.comp_stronglyMeasurable
          ((hg t ht).z_meas.mono (ℱ.le _))))).norm).aestronglyMeasurable
    have hfst_int : Integrable (fun ω ↦ ‖gX (t - 1) ω - (V (z (t - 1) ω)).fst‖ ^ 2) μ := by
      refine herr_sq_int.mono' hfst_m (ae_of_all μ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖gX (t - 1) ω - (V (z (t - 1) ω)).fst‖ ≤ ‖g (t - 1) ω - V (z (t - 1) ω)‖ :=
        fst_norm_le_prod (g (t - 1) ω - V (z (t - 1) ω))
      nlinarith [norm_nonneg (gX (t - 1) ω - (V (z (t - 1) ω)).fst)]
    have hmono := integral_mono hfst_int herr_sq_int fun ω ↦ by
      have h1 : ‖gX (t - 1) ω - (V (z (t - 1) ω)).fst‖ ≤ ‖g (t - 1) ω - V (z (t - 1) ω)‖ :=
        fst_norm_le_prod (g (t - 1) ω - V (z (t - 1) ω))
      nlinarith [norm_nonneg (gX (t - 1) ω - (V (z (t - 1) ω)).fst)]
    exact hmono.trans (hg t ht).var_le
  have hvar_hat : ∀ t ∈ Finset.Icc 1 N,
      ∫ ω, ‖gHatX t ω - (V (zHat t ω)).fst‖ ^ 2 ∂μ ≤ σ ^ 2 / (M t : ℝ) := by
    intro t ht
    have herr_sq_int : Integrable (fun ω ↦ ‖gHat t ω - V (zHat t ω)‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hgHat t ht).err_L2.aestronglyMeasurable).mp
        (hgHat t ht).err_L2
    have hfst_m : AEStronglyMeasurable (fun ω ↦ ‖gHatX t ω - (V (zHat t ω)).fst‖ ^ 2) μ :=
      (sm_pow_two ((sm_prod_fst ((hgHat t ht).g_meas.mono (ℱ.le _))).sub
        (sm_prod_fst (hV_cont.comp_stronglyMeasurable
          ((hgHat t ht).z_meas.mono (ℱ.le _))))).norm).aestronglyMeasurable
    have hfst_int : Integrable (fun ω ↦ ‖gHatX t ω - (V (zHat t ω)).fst‖ ^ 2) μ := by
      refine herr_sq_int.mono' hfst_m (ae_of_all μ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖gHatX t ω - (V (zHat t ω)).fst‖ ≤ ‖gHat t ω - V (zHat t ω)‖ :=
        fst_norm_le_prod (gHat t ω - V (zHat t ω))
      nlinarith [norm_nonneg (gHatX t ω - (V (zHat t ω)).fst)]
    have hmono := integral_mono hfst_int herr_sq_int fun ω ↦ by
      have h1 : ‖gHatX t ω - (V (zHat t ω)).fst‖ ≤ ‖gHat t ω - V (zHat t ω)‖ :=
        fst_norm_le_prod (gHat t ω - V (zHat t ω))
      nlinarith [norm_nonneg (gHatX t ω - (V (zHat t ω)).fst)]
    exact hmono.trans (hgHat t ht).var_le
  have hmain := amsgrad_primal_block_bound μ ℱ β₁ M hN hδ hη hG hL.le hD hstep_eta
    hβ₂0 hβ₂1 hβ₁
    (x := x) (xHat := xHat) (mX := mX) (mHatX := mHatX)
    (gX := gX) (gHatX := gHatX) (VxPrev := fun t ω ↦ (V (z (t - 1) ω)).fst)
    (VxHat := fun t ω ↦ (V (zHat t ω)).fst) (Hx := Hx) (HhatX := HhatX) (xStar := zStar.fst)
    (σ := σ) (Y := Y) (Sy := Sy) C_Y C_Sy
    (fun t _ ω ↦ mul_nonneg hL.le (norm_nonneg _))
    (fun t _ ω ↦ mul_nonneg hδ.le (sq_nonneg _))
    hY_int hSy_int hY_sum hSy_sum
    (fun ω ↦ amsgradMom_zero β₁ (gX · ω) (gHatX · ω))
    (fun ω ↦ amsgradMomHat_zero β₁ (gX · ω) (gHatX · ω))
    (fun t ht ω ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp [mX, mHatX])
    (fun t ht ω ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp [mHatX, mX])
    hxHat_rec hx_rec
    (fun t ht ↦ (hm_meas t ht).2.2.2.2)
    (fun t ht ↦ (hm_odd t ht).1)
    (fun t ht ↦ (hm_odd t ht).2)
    (fun t ht i ↦ ((hm_meas t (Finset.mem_Icc.mp ht).2).2.2.2.1 i).mono (ℱ.le _))
    hgX_meas
    (fun t ht ↦ (hgHatX_meas t ht).mono (ℱ.le _))
    (fun t ht ↦ sm_prod_fst (hV_cont.comp_stronglyMeasurable (hg t ht).z_meas))
    (fun t ht ↦ sm_prod_fst (hV_cont.comp_stronglyMeasurable (hgHat t ht).z_meas))
    hgX_bdd hgHatX_bdd (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun t ht ω ↦ (fst_norm_le_prod (z t ω - zStar)).trans
      ((norm_sub_le _ zStar).trans (by linarith [hz_bdd t ht ω])))
    (fun t _ ω ↦ isOneSidedMVI_iff.mp hmvi (zHat t ω))
    hVx_bound hVx_aeG hVxHat_lip hVxHat_lip_sq hcross_zero hvar_prev hvar_hat
  have hshift : ∑ k ∈ Finset.range N, ∫ ω, ‖(V (z k ω)).fst‖ ^ 2 ∂μ =
      ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖(V (z (t - 1) ω)).fst‖ ^ 2 ∂μ :=
    Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun t ht ↦ ⟨t - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega),
        by have := (Finset.mem_Icc.mp ht).1; omega⟩)
      (fun k _ ↦ by simp)
  obtain ⟨hD_mono, hG_drd_bd⟩ :=
    drd_coeff_bound (n₁ := n₁) (n₂ := n₂) (N := N) hN hL hG hD hδ hη hη_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [hshift]
  have hsum_tot : ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖(V (z (t - 1) ω)).fst‖ ^ 2 ∂μ ≤
      (15 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 / δ ^ 2 +
      6 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * (δ + G) ^ 2 / η ^ 2 +
      150 * σ ^ 2 * (δ + G) / δ * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) +
      48 * G * D * (δ + G) / η * ∑ t ∈ Finset.Icc 1 N, β₁ t +
      108 * η ^ 2 * G ^ 2 * (δ + G) / δ * ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 := by
    linarith only [hmain, hD_mono, hG_drd_bd]
  have hdiv := mul_le_mul_of_nonneg_left hsum_tot (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  refine hdiv.trans_eq ?_
  field_simp [hN_pos.ne', hδ.ne', hη.ne']

/-- Uniform-draw reformulation of Theorem 2 (`thm-amsgradegDRD`): averaging over
`k ∈ Finset.range N` is `𝔼[‖Vₓ(z_k)‖²]` where `k` is drawn uniformly from `{0, …, N - 1}`. -/
theorem thm_amsgradeg_drd_uniform_draw {n₁ n₂ N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hmvi : IsOneSidedMVI V zStar)
    {L G D δ η σ β₂ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hη : 0 < η) (hη_le : η ≤ δ / (3 * L))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (β₁ : ℕ → ℝ) (hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1)
    (M : ℕ → ℕ) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z₀ : Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hz0_meas : StronglyMeasurable[ℱ 0] z₀)
    {g gHat : ℕ → Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hg : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1)) μ V
        (fun ω ↦ amsgradEGDrdIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) (t - 1))
        (g (t - 1)) (M t) σ G)
    (hgHat : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1) + 1) μ V
        (fun ω ↦ amsgradEGDrdShadow η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t)
        (gHat t) (M t) σ G)
    (hz_bdd : ∀ t ≤ N, ∀ ω, ‖amsgradEGDrdIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D) :
    let z := fun t ω ↦ amsgradEGDrdIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t
    (∑ k ∈ Finset.range N, (1 / (N : ℝ)) * ∫ ω, ‖(V (z k ω)).fst‖ ^ 2 ∂μ) ≤
      (15 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 /
          ((N : ℝ) * δ ^ 2) +
        6 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * (δ + G) ^ 2 / ((N : ℝ) * η ^ 2) +
        150 * σ ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) +
        48 * G * D * (δ + G) / ((N : ℝ) * η) * ∑ t ∈ Finset.Icc 1 N, β₁ t +
        108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 := by
  intro z
  rw [← Finset.mul_sum]
  exact thm_amsgradeg_drd hN hmvi hL hG hD hδ hη hη_le hβ₂0 hβ₂1 β₁ hβ₁ M hLip
    hz0_meas hg hgHat hz_bdd hzStar

/-- Geometric momentum decay corollary of Theorem 2 (`thm-amsgradegDRD`): for
`β₁ t = β₀ * lam ^ (t - 1)` with `0 ≤ β₀ ≤ 1` and `0 ≤ lam < 1`, both `∑ β₁ t` and
`∑ (β₁ t)²` are `O(1)`, yielding an `O((d log N) / N) + O(1 / N) ∑ (1 / M_t)` rate. -/
theorem thm_amsgradeg_drd_geom_decay {n₁ n₂ N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hmvi : IsOneSidedMVI V zStar)
    {L G D δ η σ β₀ lam β₂ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hη : 0 < η) (hη_le : η ≤ δ / (3 * L))
    (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (M : ℕ → ℕ) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z₀ : Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hz0_meas : StronglyMeasurable[ℱ 0] z₀)
    {g gHat : ℕ → Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hg : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1)) μ V
        (fun ω ↦ amsgradEGDrdIter η δ (fun k ↦ β₀ * lam ^ (k - 1)) β₂ (z₀ ω) (g · ω) (gHat · ω)
          (t - 1))
        (g (t - 1)) (M t) σ G)
    (hgHat : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1) + 1) μ V
        (fun ω ↦ amsgradEGDrdShadow η δ (fun k ↦ β₀ * lam ^ (k - 1)) β₂ (z₀ ω) (g · ω) (gHat · ω)
          t)
        (gHat t) (M t) σ G)
    (hz_bdd : ∀ t ≤ N, ∀ ω,
      ‖amsgradEGDrdIter η δ (fun k ↦ β₀ * lam ^ (k - 1)) β₂ (z₀ ω) (g · ω) (gHat · ω) t‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D) :
    let β₁ := fun k ↦ β₀ * lam ^ (k - 1)
    let z := fun t ω ↦ amsgradEGDrdIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖(V (z k ω)).fst‖ ^ 2 ∂μ ≤
      (15 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 /
          ((N : ℝ) * δ ^ 2) +
        6 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * (δ + G) ^ 2 / ((N : ℝ) * η ^ 2) +
        (48 * G * D * (δ + G) * β₀ / (η * (1 - lam)) +
          108 * η ^ 2 * G ^ 2 * (δ + G) * β₀ ^ 2 / (δ * (1 - lam ^ 2))) / (N : ℝ) +
        150 * σ ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) := by
  intro β₁ z
  have hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1 := fun t _ ↦
    ⟨mul_nonneg hβ₀0 (pow_nonneg hlam0 _),
      (mul_le_mul hβ₀1 (pow_le_one₀ hlam0 hlam1.le) (pow_nonneg hlam0 _) zero_le_one).trans_eq
        (mul_one 1)⟩
  have hmain := thm_amsgradeg_drd hN hmvi hL hG hD hδ hη hη_le hβ₂0 hβ₂1 β₁ hβ₁ M hLip
    hz0_meas hg hgHat hz_bdd hzStar
  have hs1 : ∑ t ∈ Finset.Icc 1 N, β₁ t ≤ β₀ / (1 - lam) :=
    sum_Icc_one_geom_drd_le hβ₀0 hlam0 hlam1 N
  have hs2 : ∑ t ∈ Finset.Icc 1 N, (β₁ t) ^ 2 ≤ β₀ ^ 2 / (1 - lam ^ 2) := by
    have hpow : ∀ t, (β₁ t) ^ 2 = β₀ ^ 2 * (lam ^ 2) ^ (t - 1) := fun t ↦ by
      dsimp only [β₁]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (t - 1)]
    simp_rw [hpow]
    exact sum_Icc_one_geom_drd_le (sq_nonneg β₀) (sq_nonneg lam) (by nlinarith) N
  have hc1 := mul_le_mul_of_nonneg_left hs1
    (show 0 ≤ 48 * G * D * (δ + G) / ((N : ℝ) * η) by positivity)
  have hc2 := mul_le_mul_of_nonneg_left hs2
    (show 0 ≤ 108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) by positivity)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1lam2 : 0 < 1 - lam ^ 2 := by nlinarith
  linarith [show 48 * G * D * (δ + G) / ((N : ℝ) * η) * (β₀ / (1 - lam)) +
      108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) * (β₀ ^ 2 / (1 - lam ^ 2)) =
      (48 * G * D * (δ + G) * β₀ / (η * (1 - lam)) +
        108 * η ^ 2 * G ^ 2 * (δ + G) * β₀ ^ 2 / (δ * (1 - lam ^ 2))) / (N : ℝ) by
      field_simp [hN_pos.ne', hη.ne', hδ.ne', h1lam.ne', h1lam2.ne']]

/-- Harmonic momentum decay corollary of Theorem 2 (`thm-amsgradegDRD`): for `β₁ t = 1 / t`,
`∑_{t=1}^N β₁ t ≤ 1 + log N` and `∑_{t=1}^N (β₁ t)² ≤ 2`, yielding an
`O((d log N) / N) + O(1 / N) ∑ (1 / M_t)` rate. -/
theorem thm_amsgradeg_drd_harmonic_decay {n₁ n₂ N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {zStar : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hmvi : IsOneSidedMVI V zStar)
    {L G D δ η σ β₂ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hη : 0 < η) (hη_le : η ≤ δ / (3 * L))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (M : ℕ → ℕ) (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    {z₀ : Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hz0_meas : StronglyMeasurable[ℱ 0] z₀)
    {g gHat : ℕ → Ω → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hg : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1)) μ V
        (fun ω ↦ amsgradEGDrdIter η δ (fun k ↦ (1 : ℝ) / (k : ℝ)) β₂ (z₀ ω) (g · ω) (gHat · ω)
          (t - 1))
        (g (t - 1)) (M t) σ G)
    (hgHat : ∀ t ∈ Finset.Icc 1 N,
      BatchOracleEval ℱ (2 * (t - 1) + 1) μ V
        (fun ω ↦ amsgradEGDrdShadow η δ (fun k ↦ (1 : ℝ) / (k : ℝ)) β₂ (z₀ ω) (g · ω) (gHat · ω)
          t)
        (gHat t) (M t) σ G)
    (hz_bdd : ∀ t ≤ N, ∀ ω,
      ‖amsgradEGDrdIter η δ (fun k ↦ (1 : ℝ) / (k : ℝ)) β₂ (z₀ ω) (g · ω) (gHat · ω) t‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D) :
    let β₁ := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)
    let z := fun t ω ↦ amsgradEGDrdIter η δ β₁ β₂ (z₀ ω) (g · ω) (gHat · ω) t
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, ∫ ω, ‖(V (z k ω)).fst‖ ^ 2 ∂μ ≤
      (15 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 /
          ((N : ℝ) * δ ^ 2) +
        6 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * (δ + G) ^ 2 / ((N : ℝ) * η ^ 2) +
        (48 * G * D * (δ + G) * (1 + Real.log (N : ℝ)) / η +
          216 * η ^ 2 * G ^ 2 * (δ + G) / δ) / (N : ℝ) +
        150 * σ ^ 2 * (δ + G) / ((N : ℝ) * δ) * ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (M t : ℝ) := by
  intro β₁ z
  have hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1 := fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
    exact ⟨by positivity, div_le_one_of_le₀ ht1 (by linarith)⟩
  have hmain := thm_amsgradeg_drd hN hmvi hL hG hD hδ hη hη_le hβ₂0 hβ₂1 β₁ hβ₁ M hLip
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
  linarith [show 48 * G * D * (δ + G) / ((N : ℝ) * η) * (1 + Real.log (N : ℝ)) +
      108 * η ^ 2 * G ^ 2 * (δ + G) / ((N : ℝ) * δ) * 2 =
      (48 * G * D * (δ + G) * (1 + Real.log (N : ℝ)) / η +
        216 * η ^ 2 * G ^ 2 * (δ + G) / δ) / (N : ℝ) by
      field_simp [hN_pos.ne', hη.ne', hδ.ne']; ring]

/-- Deterministic (`σ = 0`) complexity corollary (`main.tex:228`) for `amsgradEGDrdDetIter`. -/
theorem thm_amsgradeg_drd_deterministic {n₁ n₂ N : ℕ} (hN : 1 ≤ N)
    {V : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    {zStar z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))}
    (hmvi : IsOneSidedMVI V zStar)
    {L G D δ η β₂ : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 < δ)
    (hη : 0 < η) (hη_le : η ≤ δ / (3 * L))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (β₁ : ℕ → ℝ) (hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1)
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖)
    (hz_bdd : ∀ t ≤ N, ‖amsgradEGDrdDetIter η δ β₁ β₂ V z₀ t‖ ≤ D)
    (hzStar : ‖zStar‖ ≤ D)
    (hg_bdd : ∀ k < N, ‖V (amsgradEGDrdDetIter η δ β₁ β₂ V z₀ k)‖ ≤ G)
    (hgHat_bdd : ∀ t ∈ Finset.Icc 1 N, ‖V (amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ t)‖ ≤ G) :
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        ‖(V (amsgradEGDrdDetIter η δ β₁ β₂ V z₀ k)).fst‖ ^ 2 ≤
      (15 + 3 * Real.log (N : ℝ)) * ((n₁ + n₂ : ℕ) : ℝ) * G ^ 2 * (δ + G) ^ 2 /
          ((N : ℝ) * δ ^ 2) +
        6 * ((n₁ + n₂ : ℕ) : ℝ) * D ^ 2 * (δ + G) ^ 2 / ((N : ℝ) * η ^ 2) +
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
  let g : ℕ → Unit → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
    fun k _ ↦ V (amsgradEGDrdDetIter η δ β₁ β₂ V z₀ k)
  let gHat : ℕ → Unit → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
    fun t _ ↦ V (amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ t)
  have hdet_eq : ∀ t : ℕ,
      (amsgradEGDrdIter η δ β₁ β₂ z₀ (g · ()) (gHat · ()) t,
        amsgradMomHat β₁ (g · ()) (gHat · ()) t,
        (amsgradVelHat β₂ (fun k ↦ (g k ()).fst) (fun k ↦ (gHat k ()).fst) t,
          amsgradVelHat β₂ (fun k ↦ (g k ()).snd) (fun k ↦ (gHat k ()).snd) t)) =
      amsgradEGDrdDetState η δ β₁ β₂ V z₀ t ∧
      amsgradEGDrdShadow η δ β₁ β₂ z₀ (g · ()) (gHat · ()) t =
      amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ t := by
    intro t
    induction t with
    | zero =>
      simp only [amsgradEGDrdIter_zero, amsgradMomHat_zero, amsgradVelHat_zero,
        amsgradEGDrdDetState_zero, amsgradEGDrdShadow_zero, amsgradEGDrdDetShadow_zero, and_self]
    | succ r ih =>
      obtain ⟨ihst, _⟩ := ih
      have hz_r : amsgradEGDrdIter η δ β₁ β₂ z₀ (g · ()) (gHat · ()) r =
          (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1 := congrArg Prod.fst ihst
      have hm_r : amsgradMomHat β₁ (g · ()) (gHat · ()) r =
          (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).2.1 := congrArg (fun p ↦ p.2.1) ihst
      have hvx_r : amsgradVelHat β₂ (fun k ↦ (g k ()).fst) (fun k ↦ (gHat k ()).fst) r =
          (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).2.2.1 :=
        congrArg (fun p ↦ p.2.2.1) ihst
      have hvy_r : amsgradVelHat β₂ (fun k ↦ (g k ()).snd) (fun k ↦ (gHat k ()).snd) r =
          (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).2.2.2 :=
        congrArg (fun p ↦ p.2.2.2) ihst
      have hm1 : amsgradMom β₁ (g · ()) (gHat · ()) (r + 1) =
          amsgradMomStep (β₁ (r + 1)) (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).2.1
            (V (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1) := by
        rw [amsgradMom_succ, hm_r]
        change amsgradMomStep _ _ (V (amsgradEGDrdDetIter _ _ _ _ _ _ r)) = _
        rw [amsgradEGDrdDetIter_apply]
      have hvx1 : amsgradVel β₂ (fun k ↦ (g k ()).fst) (fun k ↦ (gHat k ()).fst) (r + 1) =
          fun i ↦ amsgradVelStep β₂ ((amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).2.2.1 i)
            ((V (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1).fst i) := by
        ext i; rw [amsgradVel_succ, hvx_r]
        change amsgradVelStep _ _ ((V (amsgradEGDrdDetIter _ _ _ _ _ _ r)).fst i) = _
        rw [amsgradEGDrdDetIter_apply]
      have hvy1 : amsgradVel β₂ (fun k ↦ (g k ()).snd) (fun k ↦ (gHat k ()).snd) (r + 1) =
          fun l ↦ amsgradVelStep β₂ ((amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).2.2.2 l)
            ((V (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1).snd l) := by
        ext l; rw [amsgradVel_succ, hvy_r]
        change amsgradVelStep _ _ ((V (amsgradEGDrdDetIter _ _ _ _ _ _ r)).snd l) = _
        rw [amsgradEGDrdDetIter_apply]
      have hsh : amsgradEGDrdShadow η δ β₁ β₂ z₀ (g · ()) (gHat · ()) (r + 1) =
          amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ (r + 1) := by
        rw [amsgradEGDrdShadow_succ, amsgradEGDrdDetShadow_succ]
        dsimp only
        rw [hz_r, hm1, amsgradDrdHX_apply, amsgradDrdHY_apply, amsgradH_def, amsgradH_def,
          hvx1, hvy1]
      have hmH1 : amsgradMomHat β₁ (g · ()) (gHat · ()) (r + 1) =
          amsgradMomStep (β₁ (r + 1)) (amsgradMom β₁ (g · ()) (gHat · ()) (r + 1))
            (V (amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ (r + 1))) := by
        rw [amsgradMomHat_succ]
      have hvxH1 : amsgradVelHat β₂ (fun k ↦ (g k ()).fst) (fun k ↦ (gHat k ()).fst) (r + 1) =
          fun i ↦ amsgradVelStep β₂
            (amsgradVel β₂ (fun k ↦ (g k ()).fst) (fun k ↦ (gHat k ()).fst) (r + 1) i)
            ((V (amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ (r + 1))).fst i) := by
        ext i; rw [amsgradVelHat_succ]
      have hvyH1 : amsgradVelHat β₂ (fun k ↦ (g k ()).snd) (fun k ↦ (gHat k ()).snd) (r + 1) =
          fun l ↦ amsgradVelStep β₂
            (amsgradVel β₂ (fun k ↦ (g k ()).snd) (fun k ↦ (gHat k ()).snd) (r + 1) l)
            ((V (amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ (r + 1))).snd l) := by
        ext l; rw [amsgradVelHat_succ]
      have hsh_det : amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ (r + 1) =
          WithLp.toLp 2
            ((amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1.fst +
                η • diagMul (diagInv (amsgradPrecond δ
                  (fun i ↦ amsgradVelStep β₂ ((amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).2.2.1 i)
                    ((V (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1).fst i))))
                  (amsgradMomStep (β₁ (r + 1)) (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).2.1
                    (V (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1)).fst,
              (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1.snd +
                (η / Real.sqrt ((r + 1 : ℕ) : ℝ)) • diagMul (diagInv (amsgradPrecond δ
                  (fun l ↦ amsgradVelStep β₂ ((amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).2.2.2 l)
                    ((V (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1).snd l))))
                  (amsgradMomStep (β₁ (r + 1)) (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).2.1
                    (V (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1)).snd) :=
        amsgradEGDrdDetShadow_succ η δ β₁ β₂ V z₀ r
      have hnext : (amsgradEGDrdIter η δ β₁ β₂ z₀ (g · ()) (gHat · ()) (r + 1),
          amsgradMomHat β₁ (g · ()) (gHat · ()) (r + 1),
          (amsgradVelHat β₂ (fun k ↦ (g k ()).fst) (fun k ↦ (gHat k ()).fst) (r + 1),
            amsgradVelHat β₂ (fun k ↦ (g k ()).snd) (fun k ↦ (gHat k ()).snd) (r + 1))) =
          amsgradEGDrdDetState η δ β₁ β₂ V z₀ (r + 1) := by
        rw [amsgradEGDrdDetState_succ]
        dsimp only
        have hz1 : amsgradEGDrdIter η δ β₁ β₂ z₀ (g · ()) (gHat · ()) (r + 1) =
            WithLp.toLp 2
              ((amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1.fst +
                  η • diagMul (diagInv (amsgradPrecond δ
                    (amsgradVelHat β₂ (fun k ↦ (g k ()).fst)
                      (fun k ↦ (gHat k ()).fst) (r + 1))))
                    (amsgradMomHat β₁ (g · ()) (gHat · ()) (r + 1)).fst,
                (amsgradEGDrdDetState η δ β₁ β₂ V z₀ r).1.snd +
                  (η / Real.sqrt ((r + 1 : ℕ) : ℝ)) • diagMul (diagInv (amsgradPrecond δ
                    (amsgradVelHat β₂ (fun k ↦ (g k ()).snd)
                      (fun k ↦ (gHat k ()).snd) (r + 1))))
                    (amsgradMomHat β₁ (g · ()) (gHat · ()) (r + 1)).snd) := by
          have hHX_eq : amsgradDrdHhatX δ β₂ (g · ()) (gHat · ()) (r + 1) =
              amsgradPrecond δ (amsgradVelHat β₂ (fun k ↦ (g k ()).fst)
                (fun k ↦ (gHat k ()).fst) (r + 1)) := by
            rw [amsgradDrdHhatX_apply]; ext i; simp only [amsgradHhat_apply, amsgradPrecond_apply]
          have hHY_eq : amsgradDrdHhatY δ β₂ (g · ()) (gHat · ()) (r + 1) =
              amsgradPrecond δ (amsgradVelHat β₂ (fun k ↦ (g k ()).snd)
                (fun k ↦ (gHat k ()).snd) (r + 1)) := by
            rw [amsgradDrdHhatY_apply]; ext l; simp only [amsgradHhat_apply, amsgradPrecond_apply]
          rw [amsgradEGDrdIter_succ, hz_r, hHX_eq, hHY_eq]
        ext1
        · exact hz1.trans (by
            congr 1; exact Prod.ext
              (by rw [hvxH1, hvx1, hmH1, hm1, hsh_det])
              (by rw [hvyH1, hvy1, hmH1, hm1, hsh_det]))
        · ext1
          · exact hmH1.trans (by rw [hm1, hsh_det])
          · ext1
            · exact hvxH1.trans (by rw [hvx1, hsh_det])
            · exact hvyH1.trans (by rw [hvy1, hsh_det])
      exact ⟨hnext, hsh⟩
  have hiter_eq : ∀ t, amsgradEGDrdIter η δ β₁ β₂ z₀ (g · ()) (gHat · ()) t =
      amsgradEGDrdDetIter η δ β₁ β₂ V z₀ t := fun t ↦ by
    rw [amsgradEGDrdDetIter_apply]; exact congrArg Prod.fst (hdet_eq t).1
  have hsh_eq : ∀ t, amsgradEGDrdShadow η δ β₁ β₂ z₀ (g · ()) (gHat · ()) t =
      amsgradEGDrdDetShadow η δ β₁ β₂ V z₀ t := fun t ↦ (hdet_eq t).2
  have hunit_sm : ∀ (f : Unit → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))),
      StronglyMeasurable f := fun f ↦ by
    rw [show f = fun _ ↦ f () from funext fun () ↦ rfl]
    exact stronglyMeasurable_const
  have hbo : ∀ (n : ℕ)
      (zF gF : Unit → WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))),
      (∀ u, gF u = V (zF u)) → (∀ u, ‖gF u‖ ≤ G) →
      BatchOracleEval ℱ n μ V zF gF 1 0 G := fun n zF gF heq hgb ↦
    { batch_pos := le_rfl
      z_meas := hunit_sm zF
      g_meas := hunit_sm gF
      g_int := integrable_const (μ := μ) (gF ())
      z_int := integrable_const (μ := μ) (V (zF ()))
      err_L2 := by
        have hz0 : (fun ω ↦ gF ω - V (zF ω)) =
            fun _ ↦ (0 : WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :=
          funext fun u ↦ sub_eq_zero.mpr (heq u)
        rw [hz0]; exact memLp_const _
      unbiased := by
        have hz0 : (fun ω ↦ gF ω - V (zF ω)) = 0 := funext fun u ↦ sub_eq_zero.mpr (heq u)
        rw [hz0, condExp_zero]
      var_le := by
        have hz0 : ∀ ω, ‖gF ω - V (zF ω)‖ ^ 2 = 0 := fun ω ↦ by
          rw [heq ω, sub_self, norm_zero, zero_pow two_ne_zero]
        simp_rw [hz0]
        simp only [integral_zero, sq, mul_zero, zero_div, le_refl]
      g_bdd := hgb }
  have hmain := thm_amsgradeg_drd hN (ℱ := ℱ) (μ := μ) hmvi hL hG hD hδ hη hη_le hβ₂0 hβ₂1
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

end StochasticAnalysisDRD

/-! ### Non-Vacuity Witness on a Non-Monotone Two-Block Saddle Game -/

section NonVacuityWitnessDRD

private noncomputable def drdCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j _ := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def drdCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_drdCoinMeasure :
    IsProbabilityMeasure drdCoinMeasure where
  measure_univ := by
    simp only [drdCoinMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma stronglyMeasurable_top_bool_drd {E : Type*} [TopologicalSpace E] (f : Bool → E) :
    StronglyMeasurable[⊤] f := by
  have heq : f = fun b ↦ if b = true then f true else f false := by
    funext b; cases b <;> rfl
  rw [heq]
  exact StronglyMeasurable.ite (by trivial : MeasurableSet[⊤] {b : Bool | b = true})
    stronglyMeasurable_const stronglyMeasurable_const

private lemma memLp_bool_drd {E : Type*} [NormedAddCommGroup E] (μ : Measure Bool)
    [IsProbabilityMeasure μ] (f : Bool → E) : MemLp f 2 μ :=
  MemLp.of_bound (stronglyMeasurable_top_bool_drd f |>.mono le_top).aestronglyMeasurable
    (max ‖f true‖ ‖f false‖)
    (ae_of_all μ fun b ↦ by cases b <;> simp)

/-- Concrete 2D (`n₁ = 1, n₂ = 1`) non-monotone saddle-game stochastic witness for
`thm_amsgradeg_drd` (`V(x, y) = (-x, y)`), satisfying `IsOneSidedMVI V 0` while failing
`IsStandardMVI V zStar` at **every** `zStar`, with random shadow iterates
`zHat 1 true ≠ zHat 1 false`. -/
theorem exists_nontrivial_amsgradEG_drd :
    let V : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      fun z ↦ WithLp.toLp 2 (-z.fst, z.snd)
    let β₁ : ℕ → ℝ := fun _ ↦ 1 / 10
    let M : ℕ → ℕ := fun _ ↦ 1
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (z₀ : Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (g gHat : ℕ → Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure μ ∧
      IsOneSidedMVI V 0 ∧
      (∀ zStar, ¬ IsStandardMVI V zStar) ∧
      (∀ u v, ‖V u - V v‖ ≤ 1 * ‖u - v‖) ∧
      StronglyMeasurable[ℱ 0] z₀ ∧
      (∀ ω, ‖z₀ ω‖ = 1) ∧
      (∀ t ∈ Finset.Icc 1 1,
        BatchOracleEval ℱ (2 * (t - 1)) μ V
          (fun ω ↦ amsgradEGDrdIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) (t - 1))
          (g (t - 1)) (M t) 1 2) ∧
      (∀ t ∈ Finset.Icc 1 1,
        BatchOracleEval ℱ (2 * (t - 1) + 1) μ V
          (fun ω ↦ amsgradEGDrdShadow 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) t)
          (gHat t) (M t) 1 2) ∧
      (∀ t ≤ 1, ∀ ω, ‖amsgradEGDrdIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) t‖ ≤ 2) ∧
      amsgradEGDrdShadow 1 3 β₁ 0 (z₀ true) (g · true) (gHat · true) 1 ≠
        amsgradEGDrdShadow 1 3 β₁ 0 (z₀ false) (g · false) (gHat · false) 1 := by
  intro V β₁ M
  let : IsProbabilityMeasure drdCoinMeasure := isProbabilityMeasure_drdCoinMeasure
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let z₀_pt : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (e1, 0)
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by rw [norm_sq_eq_sum_sq]; simp [e1]
    nlinarith [norm_nonneg e1]
  have hz0_norm : ‖z₀_pt‖ = 1 := by
    have hsq : ‖z₀_pt‖ ^ 2 = 1 := by
      rw [prod_norm_sq_eq]
      change ‖e1‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1
      rw [he1_norm, norm_zero]; norm_num
    nlinarith [norm_nonneg z₀_pt]
  let z₀ : Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun _ ↦ z₀_pt
  let noise0 : Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun b ↦ if b then z₀_pt else -z₀_pt
  let g : ℕ → Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun k b ↦ if k = 0 then V z₀_pt + noise0 b else 0
  let zHat1 : Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun b ↦ amsgradEGDrdShadow 1 3 β₁ 0 z₀_pt (g · b) (fun _ ↦ 0) 1
  let gHat : ℕ → Bool → WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    fun t b ↦ if t = 1 then V (zHat1 b) else 0
  have hmvi : IsOneSidedMVI V 0 := by
    refine isOneSidedMVI_iff.mpr fun z ↦ ?_
    change ⟪-z.fst, z.fst - 0⟫_ℝ ≤ 0
    rw [sub_zero, inner_neg_left, real_inner_self_eq_norm_sq, neg_nonpos]
    exact sq_nonneg _
  have hnot_std : ∀ zStar, ¬ IsStandardMVI V zStar := by
    intro zStar hstd
    let dlt : ℝ := if 0 ≤ zStar.snd 0 then 1 else -1
    let y : EuclideanSpace ℝ (Fin 1) := zStar.snd + WithLp.toLp 2 (fun _ ↦ dlt)
    let zTest : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      WithLp.toLp 2 (zStar.fst, y)
    have hle := isStandardMVI_iff.mp hstd zTest
    rw [WithLp.prod_inner_apply] at hle
    change ⟪(V zTest).fst, zTest.fst - zStar.fst⟫_ℝ +
      ⟪(V zTest).snd, zTest.snd - zStar.snd⟫_ℝ ≤ 0 at hle
    have hf : ⟪(V zTest).fst, zTest.fst - zStar.fst⟫_ℝ = 0 := by
      change ⟪-zStar.fst, zStar.fst - zStar.fst⟫_ℝ = 0
      simp
    have hs : ⟪(V zTest).snd, zTest.snd - zStar.snd⟫_ℝ = y 0 * dlt := by
      change ⟪y, y - zStar.snd⟫_ℝ = _
      have hsub : y - zStar.snd = WithLp.toLp 2 (fun _ ↦ dlt) := by dsimp only [y]; abel
      rw [hsub, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp [mul_comm]
    rw [hf, zero_add, hs] at hle
    have hy0 : y 0 = zStar.snd 0 + dlt := rfl
    rw [hy0] at hle
    by_cases h0 : 0 ≤ zStar.snd 0
    · simp only [dlt, h0, ↓reduceIte] at hle; linarith
    · simp only [dlt, h0, ↓reduceIte] at hle; linarith
  have hLip : ∀ u v, ‖V u - V v‖ ≤ 1 * ‖u - v‖ := by
    intro u v
    have hsq : ‖V u - V v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [prod_norm_sq_eq, prod_norm_sq_eq]
      change ‖-u.fst - -v.fst‖ ^ 2 + ‖u.snd - v.snd‖ ^ 2 =
        ‖u.fst - v.fst‖ ^ 2 + ‖u.snd - v.snd‖ ^ 2
      rw [show -u.fst - -v.fst = -(u.fst - v.fst) by abel, norm_neg]
    have h1 : ‖V u - V v‖ ≤ ‖u - v‖ := by nlinarith [norm_nonneg (V u - V v), norm_nonneg (u - v)]
    simpa only [one_mul] using h1
  have hV_norm : ∀ u, ‖V u‖ = ‖u‖ := fun u ↦ by
    have hsq : ‖V u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [prod_norm_sq_eq, prod_norm_sq_eq]
      change ‖-u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2
      rw [norm_neg]
    nlinarith [norm_nonneg (V u), norm_nonneg u]
  have hzHat_eq : ∀ b, amsgradEGDrdShadow 1 3 β₁ 0 (z₀ b) (g · b) (gHat · b) 1 = zHat1 b := by
    intro b
    have hm_eq : amsgradMom β₁ (g · b) (gHat · b) 1 = amsgradMom β₁ (g · b) (fun _ ↦ 0) 1 := by
      simp [amsgradMom_succ, amsgradMomHat_zero]
    have hHX_eq : amsgradDrdHX 3 0 (g · b) (gHat · b) 1 =
        amsgradDrdHX 3 0 (g · b) (fun _ ↦ 0) 1 := by
      ext i; simp [amsgradDrdHX_apply, amsgradH_apply, amsgradVel_succ, amsgradVelHat_zero]
    have hHY_eq : amsgradDrdHY 3 0 (g · b) (gHat · b) 1 =
        amsgradDrdHY 3 0 (g · b) (fun _ ↦ 0) 1 := by
      ext l; simp [amsgradDrdHY_apply, amsgradH_apply, amsgradVel_succ, amsgradVelHat_zero]
    dsimp only [zHat1, z₀]
    simp only [amsgradEGDrdShadow_succ, amsgradEGDrdIter_zero, hm_eq, hHX_eq, hHY_eq]
  have hnoise_norm : ∀ b, ‖noise0 b‖ = 1 := by
    rintro (_ | _) <;> simp [noise0, hz0_norm]
  have hg0_bdd : ∀ b, ‖g 0 b‖ ≤ 2 := fun b ↦ by
    simp only [g, ↓reduceIte]
    have hVz : ‖V z₀_pt‖ = 1 := (hV_norm z₀_pt).trans hz0_norm
    linarith [norm_add_le (V z₀_pt) (noise0 b), hnoise_norm b]
  have hzHat1_bdd : ∀ b, ‖zHat1 b‖ ≤ 2 := fun b ↦ by
    have hgX : ∀ s ∈ Finset.Icc 1 1, ‖(g (s - 1) b).fst‖ ≤ 2 := fun s hs ↦ by
      have hs1 : s = 1 := by simp only [Finset.mem_Icc] at hs; omega
      subst hs1; exact (fst_norm_le_prod _).trans (hg0_bdd b)
    have hmX_le : ‖amsgradMom β₁ (fun k ↦ (g k b).fst) (fun _ ↦ 0) 1‖ ≤ 2 :=
      (amsgradMom_norm_le (β₁ := β₁) (g := fun k ↦ (g k b).fst) (gHat := fun _ ↦ 0) (t := 1)
        (by norm_num : (0 : ℝ) ≤ 2) (fun _ _ ↦ ⟨by norm_num [β₁], by norm_num [β₁]⟩)
        hgX (fun _ _ ↦ by norm_num)).1
    have hHX_ge : ∀ i, (3 : ℝ) ≤
        amsgradH 3 0 (fun k ↦ (g k b).fst) (fun _ ↦ 0) 1 i := fun i ↦
      (amsgradH_bounds (δ := 3) (β₂ := 0) (G := 2) (g := fun k ↦ (g k b).fst)
        (gHat := fun _ ↦ 0) (t := 1) (by norm_num : (0 : ℝ) ≤ 2) le_rfl zero_le_one
        hgX (fun _ _ ↦ by norm_num) i).1
    have hstepX : ‖(zHat1 b).fst - z₀_pt.fst‖ ≤ 1 * 2 / 3 := by
      have heq : (zHat1 b).fst - z₀_pt.fst =
          (1 : ℝ) • diagMul (diagInv (amsgradH 3 0 (fun k ↦ (g k b).fst) (fun _ ↦ 0) 1))
            (amsgradMom β₁ (fun k ↦ (g k b).fst) (fun _ ↦ 0) 1) := by
        dsimp only [zHat1]
        rw [amsgradEGDrdShadow_fst_eq, amsgradEGShadow_succ, amsgradEGIter_zero,
          add_sub_cancel_left]
        rfl
      rw [heq]
      exact (norm_smul_diagMul_diagInv_le (by norm_num) zero_le_one hHX_ge _).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmX_le zero_le_one) (by norm_num))
    have hy0 : (zHat1 b).snd = 0 := by
      have hgsnd : (g 0 b).snd = 0 := by
        cases b <;> simp [g, V, z₀_pt, noise0]
      dsimp only [zHat1]
      rw [amsgradEGDrdShadow_succ, amsgradEGDrdIter_zero]
      ext l
      simp [z₀_pt, amsgradMom_succ, amsgradMomHat_zero, amsgradMomStep_apply, hgsnd]
    have hx_le : ‖(zHat1 b).fst‖ ≤ 5 / 3 := by
      have htri : ‖(zHat1 b).fst‖ ≤ ‖(zHat1 b).fst - z₀_pt.fst‖ + ‖z₀_pt.fst‖ := by
        simpa [sub_add_cancel] using norm_add_le ((zHat1 b).fst - z₀_pt.fst) z₀_pt.fst
      have hz0f : ‖z₀_pt.fst‖ = 1 := he1_norm
      linarith
    have hsq : ‖zHat1 b‖ ^ 2 ≤ 2 ^ 2 := by
      rw [prod_norm_sq_eq, hy0, norm_zero, sq (0 : ℝ), mul_zero, add_zero]
      nlinarith [norm_nonneg (zHat1 b).fst]
    nlinarith [norm_nonneg (zHat1 b)]
  have hgHat1_bdd : ∀ b, ‖gHat 1 b‖ ≤ 2 := fun b ↦ by
    simp only [gHat, ↓reduceIte, hV_norm]
    exact hzHat1_bdd b
  refine ⟨drdCoinMeasure, drdCoinFiltration, z₀, g, gHat,
    isProbabilityMeasure_drdCoinMeasure, hmvi, hnot_std, hLip, stronglyMeasurable_const,
    fun _ ↦ hz0_norm, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht1 : t = 1 := by simp only [Finset.mem_Icc] at ht; omega
    subst ht1
    have hz0_pt : ∀ ω, amsgradEGDrdIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) (1 - 1) = z₀_pt :=
      fun ω ↦ by simp [amsgradEGDrdIter_zero, z₀]
    refine
      { batch_pos := le_rfl
        z_meas := by simp_rw [hz0_pt]; exact stronglyMeasurable_const
        g_meas := stronglyMeasurable_top_bool_drd _
        g_int := (memLp_bool_drd drdCoinMeasure _).integrable one_le_two
        z_int := by simp_rw [hz0_pt]; exact integrable_const (μ := drdCoinMeasure) (V z₀_pt)
        err_L2 := by
          have heq : (fun ω ↦ g (1 - 1) ω -
              V (amsgradEGDrdIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) (1 - 1))) = noise0 := by
            ext ω; simp [g, z₀]
          rw [heq]; exact memLp_bool_drd drdCoinMeasure noise0
        unbiased := by
          have heq : (fun ω ↦ g (1 - 1) ω -
              V (amsgradEGDrdIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) (1 - 1))) = noise0 := by
            ext ω; simp [g, z₀]
          rw [heq]
          change drdCoinMeasure[noise0 | ⊥] =ᵐ[drdCoinMeasure] 0
          rw [condExp_bot]
          refine Filter.Eventually.of_forall fun _ ↦ ?_
          simp only [Pi.zero_apply, drdCoinMeasure]
          rw [integral_add_measure
              (Integrable.smul_measure Integrable.of_finite (by simp))
              (Integrable.smul_measure Integrable.of_finite (by simp)),
            integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
          simp only [ENNReal.toReal_inv, noise0, ↓reduceIte, Bool.false_eq_true, smul_neg,
            add_neg_cancel]
        var_le := by
          have hnorm : ∀ ω, ‖g (1 - 1) ω -
              V (amsgradEGDrdIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) (1 - 1))‖ ^ 2 = 1 := fun ω ↦ by
            simp only [Nat.sub_self, amsgradEGDrdIter_zero, g, ↓reduceIte, z₀, add_sub_cancel_left]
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
        z_meas := stronglyMeasurable_top_bool_drd _
        g_meas := stronglyMeasurable_top_bool_drd _
        g_int := (memLp_bool_drd drdCoinMeasure _).integrable one_le_two
        z_int := (memLp_bool_drd drdCoinMeasure _).integrable one_le_two
        err_L2 := by
          have heq : (fun ω ↦ gHat 1 ω -
              V (amsgradEGDrdShadow 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) 1)) =
              fun _ ↦ 0 := by
            ext ω; rw [hzHat_eq ω]; simp [gHat]
          rw [heq]; exact memLp_const 0
        unbiased := by
          have heq : (fun ω ↦ gHat 1 ω -
              V (amsgradEGDrdShadow 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) 1)) = 0 := by
            ext ω; rw [hzHat_eq ω]; simp [gHat]
          rw [heq, condExp_zero]
        var_le := by
          have heq : ∀ ω, ‖gHat 1 ω -
              V (amsgradEGDrdShadow 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) 1)‖ ^ 2 = 0 := fun ω ↦ by
            rw [hzHat_eq ω]; simp [gHat]
          simp_rw [heq]
          simp only [integral_zero, M, one_pow, Nat.cast_one, div_one, zero_le_one]
        g_bdd := hgHat1_bdd }
  · intro t ht ω
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [amsgradEGDrdIter_zero, z₀]; linarith [hz0_norm]
    · have hg1 : ∀ s ∈ Finset.Icc 1 1, ‖g (s - 1) ω‖ ≤ 2 := fun s hs ↦ by
        have hs1 : s = 1 := by simp only [Finset.mem_Icc] at hs; omega
        subst hs1; exact hg0_bdd ω
      have hgH1 : ∀ s ∈ Finset.Icc 1 1, ‖gHat s ω‖ ≤ 2 := fun s hs ↦ by
        have hs1 : s = 1 := by simp only [Finset.mem_Icc] at hs; omega
        subst hs1; exact hgHat1_bdd ω
      have hβ₁_1 : ∀ s ∈ Finset.Icc 1 1, 0 ≤ β₁ s ∧ β₁ s ≤ 1 :=
        fun _ _ ↦ ⟨by norm_num [β₁], by norm_num [β₁]⟩
      have hm_le := (amsgradMom_norm_le (β₁ := β₁) (g := (g · ω)) (gHat := (gHat · ω)) (t := 1)
        (by norm_num : (0 : ℝ) ≤ 2) hβ₁_1 hg1 hgH1).2
      have hHX_ge : ∀ i, (3 : ℝ) ≤ amsgradDrdHhatX 3 0 (g · ω) (gHat · ω) 1 i := fun i ↦ by
        have hb := amsgradH_bounds (δ := 3) (β₂ := 0) (G := 2) (t := 1)
          (g := fun k ↦ (g k ω).fst) (gHat := fun k ↦ (gHat k ω).fst)
          (by norm_num) le_rfl zero_le_one
          (fun s hs ↦ (fst_norm_le_prod _).trans (hg1 s hs))
          (fun s hs ↦ (fst_norm_le_prod _).trans (hgH1 s hs)) i
        rw [amsgradDrdHhatX_apply]
        exact hb.1.trans hb.2.1
      have hHY_ge : ∀ l, (3 : ℝ) ≤ amsgradDrdHhatY 3 0 (g · ω) (gHat · ω) 1 l := fun l ↦ by
        have hb := amsgradH_bounds (δ := 3) (β₂ := 0) (G := 2) (t := 1)
          (g := fun k ↦ (g k ω).snd) (gHat := fun k ↦ (gHat k ω).snd)
          (by norm_num) le_rfl zero_le_one
          (fun s hs ↦ (snd_norm_le_prod _).trans (hg1 s hs))
          (fun s hs ↦ (snd_norm_le_prod _).trans (hgH1 s hs)) l
        rw [amsgradDrdHhatY_apply]
        exact hb.1.trans hb.2.1
      have hmX_le : ‖(amsgradMomHat β₁ (g · ω) (gHat · ω) 1).fst‖ ≤ 2 :=
        (fst_norm_le_prod _).trans hm_le
      have hmY_le : ‖(amsgradMomHat β₁ (g · ω) (gHat · ω) 1).snd‖ ≤ 2 :=
        (snd_norm_le_prod _).trans hm_le
      have hdx : ‖(1 : ℝ) • diagMul (diagInv (amsgradDrdHhatX 3 0 (g · ω) (gHat · ω) 1))
          (amsgradMomHat β₁ (g · ω) (gHat · ω) 1).fst‖ ≤ 2 / 3 :=
        (norm_smul_diagMul_diagInv_le (by norm_num) zero_le_one hHX_ge _).trans
          (by linarith [mul_le_mul_of_nonneg_left hmX_le zero_le_one])
      have hdy : ‖((1 : ℝ) / Real.sqrt ((0 + 1 : ℕ) : ℝ)) •
          diagMul (diagInv (amsgradDrdHhatY 3 0 (g · ω) (gHat · ω) 1))
          (amsgradMomHat β₁ (g · ω) (gHat · ω) 1).snd‖ ≤ 2 / 3 := by
        have hsq1 : (1 : ℝ) / Real.sqrt ((0 + 1 : ℕ) : ℝ) = 1 := by simp
        rw [hsq1]
        exact (norm_smul_diagMul_diagInv_le (by norm_num) zero_le_one hHY_ge _).trans
          (by linarith [mul_le_mul_of_nonneg_left hmY_le zero_le_one])
      have hstep_norm : ‖amsgradEGDrdIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) 1 - z₀ ω‖ ≤ 1 := by
        rw [amsgradEGDrdIter_succ, amsgradEGDrdIter_zero]
        have hsq : ‖WithLp.toLp 2
            ((z₀ ω).fst + (1 : ℝ) • diagMul (diagInv (amsgradDrdHhatX 3 0 (g · ω) (gHat · ω) 1))
              (amsgradMomHat β₁ (g · ω) (gHat · ω) 1).fst,
            (z₀ ω).snd + ((1 : ℝ) / Real.sqrt ((0 + 1 : ℕ) : ℝ)) •
              diagMul (diagInv (amsgradDrdHhatY 3 0 (g · ω) (gHat · ω) 1))
              (amsgradMomHat β₁ (g · ω) (gHat · ω) 1).snd) - z₀ ω‖ ^ 2 ≤ 1 ^ 2 := by
          rw [prod_norm_sq_eq]
          change ‖(z₀ ω).fst + _ - (z₀ ω).fst‖ ^ 2 + ‖(z₀ ω).snd + _ - (z₀ ω).snd‖ ^ 2 ≤ 1 ^ 2
          rw [add_sub_cancel_left, add_sub_cancel_left]
          nlinarith [norm_nonneg ((1 : ℝ) • diagMul (diagInv (amsgradDrdHhatX 3 0 (g · ω)
            (gHat · ω) 1)) (amsgradMomHat β₁ (g · ω) (gHat · ω) 1).fst),
            norm_nonneg (((1 : ℝ) / Real.sqrt ((0 + 1 : ℕ) : ℝ)) •
              diagMul (diagInv (amsgradDrdHhatY 3 0 (g · ω) (gHat · ω) 1))
              (amsgradMomHat β₁ (g · ω) (gHat · ω) 1).snd)]
        nlinarith [norm_nonneg (WithLp.toLp 2
          ((z₀ ω).fst + (1 : ℝ) • diagMul (diagInv (amsgradDrdHhatX 3 0 (g · ω) (gHat · ω) 1))
            (amsgradMomHat β₁ (g · ω) (gHat · ω) 1).fst,
          (z₀ ω).snd + ((1 : ℝ) / Real.sqrt ((0 + 1 : ℕ) : ℝ)) •
            diagMul (diagInv (amsgradDrdHhatY 3 0 (g · ω) (gHat · ω) 1))
            (amsgradMomHat β₁ (g · ω) (gHat · ω) 1).snd) - z₀ ω)]
      have htri : ‖amsgradEGDrdIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) 1‖ ≤
          ‖amsgradEGDrdIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) 1 - z₀ ω‖ + ‖z₀ ω‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (amsgradEGDrdIter 1 3 β₁ 0 (z₀ ω) (g · ω) (gHat · ω) 1 - z₀ ω) (z₀ ω)
      have hz0w : ‖z₀ ω‖ = 1 := hz0_norm
      linarith
  · rw [hzHat_eq true, hzHat_eq false]
    have hgT0 : (g 0 true).fst 0 = 0 := by
      simp [g, V, z₀_pt, noise0, e1]
    have hgF0 : (g 0 false).fst 0 = -2 := by
      simp [g, V, z₀_pt, noise0, e1]; norm_num
    have hz00 : z₀_pt.fst 0 = 1 := rfl
    have hb1 : β₁ 1 = 1 / 10 := rfl
    have hT0 : (zHat1 true).fst 0 = 1 := by
      dsimp only [zHat1]
      rw [amsgradEGDrdShadow_fst_eq, amsgradEGShadow_succ, amsgradEGIter_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, diagMul_apply, diagInv_apply, amsgradH_apply,
        amsgradVel_succ, amsgradVelHat_zero, amsgradVelStep_apply, amsgradMom_succ,
        amsgradMomHat_zero, amsgradMomStep_apply]
      simp only [Pi.zero_apply, smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul, hgT0, hz00,
        hb1]
      norm_num
    have hF0 : (zHat1 false).fst 0 = 16 / 25 := by
      dsimp only [zHat1]
      rw [amsgradEGDrdShadow_fst_eq, amsgradEGShadow_succ, amsgradEGIter_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, diagMul_apply, diagInv_apply, amsgradH_apply,
        amsgradVel_succ, amsgradVelHat_zero, amsgradVelStep_apply, amsgradMom_succ,
        amsgradMomHat_zero, amsgradMomStep_apply]
      simp only [Pi.zero_apply, smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul, hgF0, hz00,
        hb1]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [h4]
    intro h
    have h0 := congrArg (fun u ↦ u.fst 0) h
    linarith

end NonVacuityWitnessDRD

end Papers.arxiv_2109_14213
