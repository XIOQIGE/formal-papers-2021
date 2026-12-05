module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03451.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2101_03451.PracticalAggregation.CompleteNetwork
import Papers.arxiv_2101_03451.WellPosedness

/-!
# Delay-Step Domain Counterexamples on the Two-Dimensional Hermitian Sphere

This module constructs genuine-carrier counterexamples on `HS 2` with `N = 3` particles satisfying
all standing assumptions of `arXiv:2101.03451v1` (`0 < κ₀`, `0 < τ`, skew-Hermitian free-flow
matrices `Ω_j`, symmetric positive interaction weights, continuous unit-sphere initial histories `φ`
on `[-τ, 0]`, and global delayed solutions) showing that `τ ≤ t` is required for delay-difference
and pairwise differential inequalities whose proofs integrate `\dot{z}_j` across `[t - τ, t]`:

1. **`sl_delay_step_counterexample_at_zero`**: at `t = 0`, even for a synchronous history
   (`D(φ) = 0` on `[-τ, 0]`) rotating uniformly by `π`, `‖z 0 0 - z (-τ) 0‖ = 2`,
   `‖pairDeficit z 0 0 0 - delayedPairDeficit z τ 0 0 0‖ = 2`, and `delayedEnsembleDiam = 2`,
   exceeding the unguarded `O(τ)` bounds of `Lemmas L3.4, L3.6, L4.3, L4.7` and the `< 1 / 2`
   trapping claims of `Theorems T3.1` and `T3.2` Step A on `[0, τ)`.
2. **`complete_pairDeficit_deriv_counterexample_lt_delay`**: at `t = τ / 2 ∈ (0, τ)`, where the
   ODE holds strictly (`t > 0`), `deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) (τ / 2)` strictly
   exceeds the complete-graph pairwise upper bound of `Lemma L4.4`.

## Main declarations

* `hs2Vec`, `hs2Vec_def`, `hs2Vec_zero`, `hs2Vec_one`, `inner_hs2Vec`, `norm_sq_hs2Vec`,
  `norm_hs2Vec_eq_of_sq`, `hs2Vec_sub`, `continuous_hs2Vec`, `unit_arc_continuous`, `unit_arc_norm`
* `norm_sub_le_of_isGlobalCompleteLHSSol_zero_k1`, `deriv_sq_complete_k1_zero`
* `sl_delay_step_counterexample_at_zero`
* `complete_pairDeficit_deriv_counterexample_lt_delay`

## Source correspondence

* `arXiv:2101.03451v1`, Section 3 (`Theorem T3.1` Step A, `Lemma L3.4`, `Theorem T3.2` Step A,
  `Lemma L3.6`) and Section 4 (`Lemma L4.3`, `Lemma L4.4`, `Lemma L4.7`):
  `sl_delay_step_counterexample_at_zero`, `complete_pairDeficit_deriv_counterexample_lt_delay`.

## Formalization notes

* Delay-difference and pairwise differential estimates proved by integrating `\dot{z}_j` over
  `[t - τ, t]` (`Lemmas L3.4, L3.6, L4.3, L4.4, L4.7` and Step A of `Theorems T3.1` and `T3.2`)
  require `τ ≤ t`: for `0 ≤ t < τ`, `[t - τ, t]` overlaps `[-τ, 0]`, where continuous unit-sphere
  initial histories can rotate by up to `π`.
-/

public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

/-! ### 1. Two-Dimensional Hermitian Sphere Coordinates and Perturbation Helpers -/

/-- Two-component vector constructor on `HS 2 = EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def hs2Vec (a b : ℂ) : HS 2 :=
  WithLp.toLp 2 ![a, b]

/-- Definitional unfolding for `hs2Vec`. -/
theorem hs2Vec_def (a b : ℂ) : hs2Vec a b = WithLp.toLp 2 ![a, b] := by
  unfold hs2Vec; rfl

@[simp]
theorem hs2Vec_zero (a b : ℂ) : hs2Vec a b 0 = a := by
  unfold hs2Vec; rfl

@[simp]
theorem hs2Vec_one (a b : ℂ) : hs2Vec a b 1 = b := by
  unfold hs2Vec; rfl

/-- Hermitian inner product of two vectors constructed via `hs2Vec`. -/
theorem inner_hs2Vec (a₁ b₁ a₂ b₂ : ℂ) :
    inner ℂ (hs2Vec a₁ b₁) (hs2Vec a₂ b₂) =
      starRingEnd ℂ a₁ * a₂ + starRingEnd ℂ b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, hs2Vec_zero, hs2Vec_one, hs2Vec_zero, hs2Vec_one]
  simp [RCLike.inner_apply, mul_comm]

/-- Squared Euclidean norm of `hs2Vec a b`. -/
theorem norm_sq_hs2Vec (a b : ℂ) : ‖hs2Vec a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hs2Vec_zero, hs2Vec_one]

/-- Norm evaluation criterion for `hs2Vec a b` from `‖a‖ ^ 2 + ‖b‖ ^ 2 = r ^ 2`. -/
theorem norm_hs2Vec_eq_of_sq {a b : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = r ^ 2) : ‖hs2Vec a b‖ = r := by
  have hsq : ‖hs2Vec a b‖ ^ 2 = r ^ 2 := (norm_sq_hs2Vec a b).trans h
  nlinarith [norm_nonneg (hs2Vec a b)]

/-- Coordinatewise subtraction of `hs2Vec` vectors. -/
theorem hs2Vec_sub (a₁ b₁ a₂ b₂ : ℂ) :
    hs2Vec a₁ b₁ - hs2Vec a₂ b₂ = hs2Vec (a₁ - a₂) (b₁ - b₂) := by
  ext i
  fin_cases i <;> rfl

/-- Continuity of `x ↦ hs2Vec (f x) (g x)` from coordinatewise continuity. -/
theorem continuous_hs2Vec {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ hs2Vec (f x) (g x)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- Continuity of a real planar unit-circle arc `s ↦ hs2Vec (cos (θ s)) (sin (θ s))` in `HS 2`. -/
theorem unit_arc_continuous (θ : ℝ → ℝ) (hθ : Continuous θ) :
    Continuous (fun s ↦ hs2Vec (Real.cos (θ s)) (Real.sin (θ s))) :=
  continuous_hs2Vec (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ))
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ))

/-- Every point `hs2Vec (cos θ) (sin θ)` lies on the unit sphere in `HS 2`. -/
theorem unit_arc_norm (θ : ℝ) : ‖hs2Vec (Real.cos θ) (Real.sin θ)‖ = 1 := by
  refine norm_hs2Vec_eq_of_sq zero_le_one ?_
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.cos_sq_add_sin_sq]
  norm_num

private lemma hN3 : 0 < 3 := by decide

private lemma mem_skewAdjoint_zero_ens {d N : ℕ} :
    ∀ _ : Fin N, (0 : Matrix (Fin d) (Fin d) ℂ) ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
  fun _ ↦ zero_mem _

private lemma norm_inner_sub_inner_le {d : ℕ} {u₁ v₁ u₂ v₂ : HS d}
    (hu₁ : ‖u₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    ‖inner ℂ u₁ v₁ - inner ℂ u₂ v₂‖ ≤ ‖v₁ - v₂‖ + ‖u₁ - u₂‖ := by
  have hsplit : inner ℂ u₁ v₁ - inner ℂ u₂ v₂ =
      inner ℂ u₁ (v₁ - v₂) + inner ℂ (u₁ - u₂) v₂ := by
    rw [inner_sub_right, inner_sub_left]; ring
  rw [hsplit]
  calc
    ‖inner ℂ u₁ (v₁ - v₂) + inner ℂ (u₁ - u₂) v₂‖
        ≤ ‖inner ℂ u₁ (v₁ - v₂)‖ + ‖inner ℂ (u₁ - u₂) v₂‖ := norm_add_le _ _
    _ ≤ ‖u₁‖ * ‖v₁ - v₂‖ + ‖u₁ - u₂‖ * ‖v₂‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = ‖v₁ - v₂‖ + ‖u₁ - u₂‖ := by rw [hu₁, hv₂, one_mul, mul_one]

private lemma norm_complex_mul_sub_le {a₁ b₁ a₂ b₂ : ℂ} {ε₁ ε₂ B₁ B₂ : ℝ}
    (ha₁ : ‖a₁‖ ≤ B₁) (hb₂ : ‖b₂‖ ≤ B₂) (he₁ : ‖a₁ - a₂‖ ≤ ε₁) (he₂ : ‖b₁ - b₂‖ ≤ ε₂) :
    ‖a₁ * b₁ - a₂ * b₂‖ ≤ B₁ * ε₂ + ε₁ * B₂ := by
  have hsplit : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [hsplit]
  calc
    ‖a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂‖
        ≤ ‖a₁ * (b₁ - b₂)‖ + ‖(a₁ - a₂) * b₂‖ := norm_add_le _ _
    _ = ‖a₁‖ * ‖b₁ - b₂‖ + ‖a₁ - a₂‖ * ‖b₂‖ := by rw [norm_mul, norm_mul]
    _ ≤ B₁ * ε₂ + ε₁ * B₂ :=
        add_le_add (mul_le_mul ha₁ he₂ (norm_nonneg _) (le_trans (norm_nonneg _) ha₁))
          (mul_le_mul he₁ hb₂ (norm_nonneg _) (le_trans (norm_nonneg _) he₁))

private lemma abs_re_sub_le_norm_sub (w₁ w₂ : ℂ) : |w₁.re - w₂.re| ≤ ‖w₁ - w₂‖ := by
  simpa [Complex.sub_re] using Complex.abs_re_le_norm (w₁ - w₂)

/-- Short-time displacement bound `‖z t j - φ 0 j‖ ≤ t * (2 * ((N - 1) / N) * κ₀)` along a
complete-graph zero-free-flow delayed LHS solution with `κ₁ = 0`. -/
theorem norm_sub_le_of_isGlobalCompleteLHSSol_zero_k1 {d N : ℕ} (hN : 0 < N)
    (κ₀ τ : ℝ) (hκ₀ : 0 ≤ κ₀) (hτ : 0 ≤ τ) (φ z : ℝ → Ensemble d N)
    (hφ : ∀ j : Fin N, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    (hz : IsGlobalCompleteLHSSol κ₀ 0 φ τ z) (j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ‖z t j - φ 0 j‖ ≤ t * (2 * (((N : ℝ) - 1) / (N : ℝ)) * κ₀) := by
  have hz' := (isGlobalCompleteLHSSol_iff κ₀ 0 φ τ z).mp hz
  have h0 : z 0 j = φ 0 j := by
    rw [((isGlobalLHSSol_iff κ₀ 0 (fun _ _ ↦ 1) (fun _ ↦ 0) φ τ z).mp hz').1 0
      ⟨neg_nonpos.mpr hτ, le_rfl⟩]
  have hle := norm_sub_le_mul_generalOpDelayConst κ₀ 0 (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun _ ↦ 0) mem_skewAdjoint_zero_ens φ τ hτ hκ₀ hφ hz' j le_rfl ht
  rw [h0, sub_zero] at hle
  have hconst : generalOpDelayConst κ₀ 0 (fun _ _ : Fin N ↦ (1 : ℝ))
      (fun _ : Fin N ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) =
      2 * (((N : ℝ) - 1) / (N : ℝ)) * κ₀ := by
    rw [generalOpDelayConst_def]
    have hsup0 : ((Finset.univ.sup (fun _ : Fin N ↦
        ‖(0 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin.toContinuousLinearMap‖₊) : ℝ≥0) : ℝ) =
        0 := by
      have h1 : Finset.univ.sup (fun _ : Fin N ↦
          ‖(0 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin.toContinuousLinearMap‖₊) ≤ 0 :=
        Finset.sup_le fun _ _ ↦ by simp
      exact NNReal.coe_eq_zero.mpr (le_antisymm h1 bot_le)
    have hmax1 : Matrix.entryMaxNorm (Matrix.of fun _ _ : Fin N ↦ (1 : ℝ)) = 1 := by
      refine le_antisymm
        ((Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun _ _ ↦ by norm_num⟩) ?_
      simpa using Matrix.abs_entry_le_entryMaxNorm
        (Matrix.of fun _ _ : Fin N ↦ (1 : ℝ)) ⟨0, hN⟩ ⟨0, hN⟩
    rw [hsup0, hmax1]
    simp
  rwa [hconst] at hle

/-- Exact derivative of `s ↦ ‖pairDeficit z i j s‖ ^ 2` for `N = 3` on `HS 2` along a
complete-graph zero-free-flow delayed LHS solution with `κ₁ = 0`. -/
theorem deriv_sq_complete_k1_zero (κ₀ τ : ℝ) (hτ : 0 ≤ τ)
    (φ z : ℝ → Ensemble 2 3)
    (hφ : ∀ j : Fin 3, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1)
    (hz : IsGlobalCompleteLHSSol κ₀ 0 φ τ z) (i j : Fin 3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ‖pairDeficit z i j s‖ ^ 2)
      (-(2 * κ₀ / (3 : ℝ)) * ∑ k : Fin 3,
          ((2 - starRingEnd ℂ (delayedPairDeficit z τ k i t) -
              delayedPairDeficit z τ k j t) * ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ)).re +
       (2 * κ₀ / (3 : ℝ)) *
          ((2 - starRingEnd ℂ (delayedPairDeficit z τ i i t) -
              delayedPairDeficit z τ j j t) * ((‖pairDeficit z i j t‖ ^ 2 : ℝ) : ℂ) +
            (delayedPairDeficit z τ j j t - delayedPairDeficit z τ i j t +
              starRingEnd ℂ (delayedPairDeficit z τ i i t) -
              starRingEnd ℂ (delayedPairDeficit z τ j i t)) * pairDeficit z j i t).re) t := by
  have hd := general_norm_sq_pairDeficit_hasDerivAt κ₀ 0 (fun _ _ ↦ 1) (fun _ ↦ 0)
    mem_skewAdjoint_zero_ens φ τ hτ hφ ((isGlobalCompleteLHSSol_iff κ₀ 0 φ τ z).mp hz) i j ht
  refine hd.congr_deriv ?_
  simp only [sub_self, map_zero, LinearMap.zero_apply, inner_zero_left, mul_zero, Complex.zero_re,
    zero_sub, Complex.ofReal_one, one_mul, zero_div, zero_mul, add_zero, sub_zero]
  norm_num

/-! ### 2. Counterexample 1a: Delay-Difference Bounds and Trapping Claim at `t = 0` -/

private noncomputable def ce1aHist (t : ℝ) : Ensemble 2 3 :=
  fun _ ↦ hs2Vec (Real.cos (Real.pi * t / (1 / 32 : ℝ))) (Real.sin (Real.pi * t / (1 / 32 : ℝ)))

private lemma ce1aHist_norm (t : ℝ) (j : Fin 3) : ‖ce1aHist t j‖ = 1 :=
  unit_arc_norm _

private lemma ce1aHist_continuous : Continuous ce1aHist :=
  continuous_pi fun _ ↦
    unit_arc_continuous (fun t ↦ Real.pi * t / (1 / 32 : ℝ))
      ((continuous_const.mul continuous_id).div_const _)

/-- On `HS 2` with `N = 3`, `κ₀ = 1`, `κ₁ = -1 / 2`, and `τ = 1 / 32`, there exist a synchronous
continuous unit-sphere initial history `φ` on `[-τ, 0]` (`ensembleDiam = 0` on `[-τ, 0]`) and a
global solution `z` to the Stuart–Landau, close-to-SL (`κtilde = 0`), and complete-graph delayed
LHS systems such that at `t = 0`, `‖z 0 0 - z (0 - τ) 0‖ = 2`,
`‖pairDeficit z 0 0 0 - delayedPairDeficit z τ 0 0 0‖ = 2`, and
`delayedEnsembleDiam hN z τ 0 = 2`, violating the unguarded `O(τ)` delay bounds and `< 1 / 2`
trapping bound on `[0, τ)`. -/
theorem sl_delay_step_counterexample_at_zero :
    ∃ (φ z : ℝ → Ensemble 2 3),
      ContinuousOn φ (Set.Icc (-(1 / 32 : ℝ)) 0) ∧
      (∀ j : Fin 3, ∀ t ∈ Set.Icc (-(1 / 32 : ℝ)) 0, ‖φ t j‖ = 1) ∧
      (∀ t ∈ Set.Icc (-(1 / 32 : ℝ)) 0, ensembleDiam (by decide : 0 < 3) (φ t) = 0) ∧
      slDelayConst 1 (-1 / 2) 3 * (1 / 32 : ℝ) < 1 / 8 ∧
      IsGlobalSLLHSSol 1 φ (1 / 32) z ∧
      IsGlobalCloseSLLHSSol 1 0 φ (1 / 32) z ∧
      IsGlobalCompleteLHSSol 1 (-1 / 2) φ (1 / 32) z ∧
      ‖z 0 0 - z (0 - 1 / 32) 0‖ = 2 ∧
      ¬ (‖z 0 0 - z (0 - 1 / 32) 0‖ ≤ 2 * 1 * (1 / 32 : ℝ) * (((3 : ℝ) - 1) / 3)) ∧
      ¬ (‖z 0 0 - z (0 - 1 / 32) 0‖ ≤ slDelayConst 1 (-1 / 2) 3 * (1 / 32 : ℝ)) ∧
      ‖pairDeficit z 0 0 0 - delayedPairDeficit z (1 / 32) 0 0 0‖ = 2 ∧
      ¬ (‖pairDeficit z 0 0 0 - delayedPairDeficit z (1 / 32) 0 0 0‖ ≤
          (1 / 32 : ℝ) * completeDelayConst 1 (-1 / 2) 3) ∧
      ¬ (‖pairDeficit z 0 0 0 - delayedPairDeficit z (1 / 32) 0 0 0‖ ≤
          (1 / 32 : ℝ) * generalEntryDelayConst 1 (-1 / 2) (fun _ _ : Fin 3 ↦ 1)
            (fun _ : Fin 3 ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      delayedEnsembleDiam (by decide : 0 < 3) z (1 / 32) 0 = 2 ∧
      ¬ (delayedEnsembleDiam (by decide : 0 < 3) z (1 / 32) 0 < 1 / 2) := by
  have hτ_pos : (0 : ℝ) < 1 / 32 := by norm_num
  obtain ⟨z, hz_lhs, -⟩ := existsUnique_isGlobalLHSSol 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0)
    mem_skewAdjoint_zero_ens ce1aHist hτ_pos ce1aHist_continuous.continuousOn
  have hz_comp : IsGlobalCompleteLHSSol 1 (-1 / 2) ce1aHist (1 / 32) z :=
    (isGlobalCompleteLHSSol_iff _ _ _ _ _).mpr hz_lhs
  have hz_close : IsGlobalCloseSLLHSSol 1 0 ce1aHist (1 / 32) z := by
    rw [isGlobalCloseSLLHSSol_iff]
    rcases (isGlobalLHSSol_iff 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) ce1aHist (1 / 32) z).mp
      hz_lhs with ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j t ht ↦ ?_⟩
    have heq := congr_fun (lhsRHS_complete_eq_closeSLRHS 1 (-1 / 2) (z t) (z (t - 1 / 32))) j
    rw [show (1 : ℝ) / 2 + -1 / 2 = 0 by ring] at heq
    rw [← heq]
    exact h3 j t ht
  have hz_sl : IsGlobalSLLHSSol 1 ce1aHist (1 / 32) z := by
    rw [isGlobalSLLHSSol_iff]
    rcases (isGlobalLHSSol_iff 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) ce1aHist (1 / 32) z).mp
      hz_lhs with ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j t ht ↦ ?_⟩
    have hnorm : ∀ k : Fin 3, ‖z t k‖ = 1 := fun k ↦
      norm_eq_one_of_isGlobalLHSSol 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) mem_skewAdjoint_zero_ens
        ce1aHist (1 / 32) hτ_pos.le (fun m r _ ↦ ce1aHist_norm r m) hz_lhs k t ht.le
    have heq := congr_fun (lhsRHS_sl_eq_slRHS 1 hnorm (zτ := z (t - 1 / 32))) j
    rw [show -(1 : ℝ) / 2 = -1 / 2 by ring] at heq
    rw [← heq]
    exact h3 j t ht
  have hinit := ((isGlobalLHSSol_iff 1 (-1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) ce1aHist (1 / 32) z).mp
    hz_lhs).1
  have hz0 : ∀ j : Fin 3, z 0 j = hs2Vec 1 0 := fun j ↦ by
    rw [hinit 0 ⟨by norm_num, le_rfl⟩]
    simp [ce1aHist]
  have hz_neg : ∀ j : Fin 3, z (0 - 1 / 32) j = hs2Vec (-1) 0 := fun j ↦ by
    have hmem : (0 - 1 / 32 : ℝ) ∈ Set.Icc (-(1 / 32 : ℝ)) 0 := ⟨by norm_num, by norm_num⟩
    rw [hinit (0 - 1 / 32) hmem]
    change hs2Vec (Real.cos (Real.pi * (0 - 1 / 32) / (1 / 32)))
      (Real.sin (Real.pi * (0 - 1 / 32) / (1 / 32))) = hs2Vec (-1) 0
    rw [show Real.pi * (0 - 1 / 32 : ℝ) / (1 / 32) = -Real.pi by ring,
      Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
    simp
  have hdiff_two : ∀ i j : Fin 3, ‖z 0 i - z (0 - 1 / 32) j‖ = 2 := fun i j ↦ by
    rw [hz0 i, hz_neg j, hs2Vec_sub]
    refine norm_hs2Vec_eq_of_sq (by positivity) ?_
    norm_num
  have hdef_two : ‖pairDeficit z 0 0 0 - delayedPairDeficit z (1 / 32) 0 0 0‖ = 2 := by
    rw [pairDeficit_def, delayedPairDeficit_def, hz0 0, hz_neg 0, inner_hs2Vec, inner_hs2Vec]
    norm_num
  have hdel_diam : delayedEnsembleDiam hN3 z (1 / 32) 0 = 2 := by
    refine le_antisymm (delayedEnsembleDiam_le hN3 fun i j ↦ (hdiff_two i j).le) ?_
    have hle := norm_sub_delayed_le_delayedEnsembleDiam hN3 z (1 / 32) 0 0 0
    rwa [hdiff_two 0 0] at hle
  have hc1 : slDelayConst 1 (-1 / 2) 3 = 4 / 3 := by
    rw [slDelayConst_def]
    have hmin : min ((1 : ℝ) + |-1 / 2|) (1 + |(1 : ℝ) / 2 + -1 / 2|) = 1 := by norm_num
    rw [hmin]; norm_num
  have hc2 : completeDelayConst 1 (-1 / 2) 3 = 2 := by
    rw [completeDelayConst_def]; norm_num
  have hc3 : generalEntryDelayConst 1 (-1 / 2) (fun _ _ : Fin 3 ↦ 1)
      (fun _ : Fin 3 ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) = 2 := by
    rw [generalEntryDelayConst_def]
    have hsup0 : ((Finset.univ.sup
        (fun _ : Fin 3 ↦ ‖Matrix.entryMaxNorm ((0 : Matrix (Fin 2) (Fin 2) ℂ).map norm)‖₊) :
        ℝ≥0) : ℝ) = 0 := by
      have hzero : Matrix.entryMaxNorm ((0 : Matrix (Fin 2) (Fin 2) ℂ).map norm) = 0 := by
        simp
      rw [hzero]
      have hle : Finset.univ.sup (fun _ : Fin 3 ↦ ‖(0 : ℝ)‖₊) ≤ 0 :=
        Finset.sup_le fun _ _ ↦ by simp
      exact NNReal.coe_eq_zero.mpr (le_antisymm hle bot_le)
    have hmax1 : Matrix.entryMaxNorm (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) = 1 := by
      refine le_antisymm
        ((Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun _ _ ↦ by norm_num⟩) ?_
      simpa using Matrix.abs_entry_le_entryMaxNorm (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) 0 0
    rw [hsup0, hmax1]; norm_num
  have hdiam0 : ∀ t ∈ Set.Icc (-(1 / 32 : ℝ)) 0, ensembleDiam hN3 (ce1aHist t) = 0 := fun t _ ↦
    le_antisymm (ensembleDiam_le hN3 fun i j ↦ by simp [ce1aHist])
      (ensembleDiam_nonneg hN3 (ce1aHist t))
  refine ⟨ce1aHist, z, ce1aHist_continuous.continuousOn, fun j t _ ↦ ce1aHist_norm t j, hdiam0,
    ?_, hz_sl, hz_close, hz_comp, hdiff_two 0 0, ?_, ?_, hdef_two, ?_, ?_, hdel_diam, ?_⟩
  · rw [hc1]; norm_num
  · rw [hdiff_two 0 0]; norm_num
  · rw [hdiff_two 0 0, hc1]; norm_num
  · rw [hdef_two, hc2]; norm_num
  · rw [hdef_two, hc3]; norm_num
  · rw [hdel_diam]; norm_num

/-! ### 3. Counterexample 1b: Complete-Graph Pairwise Differential Inequality on `(0, τ)` -/

private noncomputable def ce1bTau : ℝ := 1 / 1000

private noncomputable def ce1bTheta (j : Fin 3) (s : ℝ) : ℝ :=
  match j with
  | 0 => -(Real.pi / 2) * (s / (ce1bTau / 2))
  | 1 => Real.pi / 2 + (Real.pi / 2) * (s / (ce1bTau / 2))
  | 2 => -(5 * Real.pi / 4) * (s / (ce1bTau / 2))

private noncomputable def ce1bHist (s : ℝ) : Ensemble 2 3 :=
  fun j ↦ hs2Vec (Real.cos (ce1bTheta j s)) (Real.sin (ce1bTheta j s))

private lemma ce1bHist_continuous : Continuous ce1bHist := by
  refine continuous_pi fun j ↦ unit_arc_continuous (ce1bTheta j) ?_
  fin_cases j
  · exact continuous_const.mul (continuous_id.div_const _)
  · exact continuous_const.add (continuous_const.mul (continuous_id.div_const _))
  · exact continuous_const.mul (continuous_id.div_const _)

private lemma ce1bHist_zero_0 : ce1bHist 0 0 = hs2Vec 1 0 := by
  simp [ce1bHist, ce1bTheta]

private lemma ce1bHist_zero_1 : ce1bHist 0 1 = hs2Vec 0 1 := by
  simp [ce1bHist, ce1bTheta]

private lemma ce1bHist_mid_0 : ce1bHist (-(ce1bTau / 2)) 0 = hs2Vec 0 1 := by
  have h : ce1bTheta 0 (-(ce1bTau / 2)) = Real.pi / 2 := by
    dsimp [ce1bTheta, ce1bTau]; ring
  simp [ce1bHist, h]

private lemma ce1bHist_mid_1 : ce1bHist (-(ce1bTau / 2)) 1 = hs2Vec 1 0 := by
  have h : ce1bTheta 1 (-(ce1bTau / 2)) = 0 := by
    dsimp [ce1bTheta, ce1bTau]; ring
  simp [ce1bHist, h]

private lemma ce1bHist_mid_2 :
    ce1bHist (-(ce1bTau / 2)) 2 = hs2Vec (-(Real.sqrt 2 / 2 : ℝ)) (-(Real.sqrt 2 / 2 : ℝ)) := by
  have h : ce1bTheta 2 (-(ce1bTau / 2)) = Real.pi / 4 + Real.pi := by
    dsimp [ce1bTheta, ce1bTau]; ring
  change hs2Vec (Real.cos (ce1bTheta 2 (-(ce1bTau / 2))))
    (Real.sin (ce1bTheta 2 (-(ce1bTau / 2)))) = _
  rw [h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four,
    Complex.ofReal_neg]

/-- On `HS 2` with `N = 3`, `κ₀ = 1`, `κ₁ = 0`, and `τ = 1 / 1000`, there exist a continuous
unit-sphere initial history `φ` on `[-τ, 0]` and a global solution `z` to the complete-graph
zero-free-flow delayed LHS system such that at `t = τ / 2 ∈ (0, τ)`, the exact derivative
`deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) (τ / 2)` strictly exceeds the right-hand side of
the complete-graph pairwise squared-deficit inequality (`0 < τ / 2 < τ`), proving that the
delay-step hypothesis `τ ≤ t` is necessary. -/
theorem complete_pairDeficit_deriv_counterexample_lt_delay :
    ∃ (φ z : ℝ → Ensemble 2 3),
      ContinuousOn φ (Set.Icc (-(1 / 1000 : ℝ)) 0) ∧
      (∀ j : Fin 3, ∀ r ∈ Set.Icc (-(1 / 1000 : ℝ)) 0, ‖φ r j‖ = 1) ∧
      IsGlobalCompleteLHSSol 1 0 φ (1 / 1000) z ∧
      let t : ℝ := (1 / 1000 : ℝ) / 2
      0 < t ∧ t < (1 / 1000 : ℝ) ∧
      HasDerivAt (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2)
        (deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) t) t ∧
      ¬ (deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) t ≤
          -(2 * (1 : ℝ) / 3) * ∑ k : Fin 3,
            ‖pairDeficit z 0 1 t‖ ^ 2 * (inner ℂ (z (t - 1 / 1000) k) (z t 0 + z t 1)).re +
          4 * |(0 : ℝ)| * ‖pairDeficit z 0 1 t‖ *
            (‖1 - inner ℂ (ensembleCenter (z t)) (z t 0)‖ +
             ‖1 - inner ℂ (ensembleCenter (z t)) (z t 1)‖ +
             2 * completeDelayConst 1 0 3 * (1 / 1000 : ℝ)) +
          ‖pairDeficit z 0 1 t‖ * (8 * completeDelayConst 1 0 3 * (1 / 1000 : ℝ) / 3) *
            (1 + |(0 : ℝ)|) +
          ‖pairDeficit z 0 1 t‖ ^ 2 * (4 * 1 * completeDelayConst 1 0 3 * (1 / 1000 : ℝ) / 3)) := by
  have hτ_pos : (0 : ℝ) < ce1bTau := by dsimp [ce1bTau]; norm_num
  obtain ⟨z, hz_lhs, -⟩ := existsUnique_isGlobalLHSSol 1 0 (fun _ _ ↦ 1) (fun _ ↦ 0)
    mem_skewAdjoint_zero_ens ce1bHist hτ_pos ce1bHist_continuous.continuousOn
  have hz_comp : IsGlobalCompleteLHSSol 1 0 ce1bHist ce1bTau z :=
    (isGlobalCompleteLHSSol_iff _ _ _ _ _).mpr hz_lhs
  have hφ_norm : ∀ j : Fin 3, ∀ r ∈ Set.Icc (-ce1bTau) 0, ‖ce1bHist r j‖ = 1 :=
    fun j r _ ↦ unit_arc_norm _
  let t : ℝ := (1 / 1000 : ℝ) / 2
  have ht_eq : t = ce1bTau / 2 := rfl
  have ht_pos : 0 < t := by dsimp [t]; norm_num
  have ht_lt : t < ce1bTau := by dsimp [t, ce1bTau]; norm_num
  have hnorm_t : ∀ j : Fin 3, ‖z t j‖ = 1 := fun j ↦
    norm_eq_one_of_isGlobalLHSSol 1 0 (fun _ _ ↦ 1) (fun _ ↦ 0) mem_skewAdjoint_zero_ens
      ce1bHist ce1bTau hτ_pos.le hφ_norm hz_lhs j t ht_pos.le
  have hshift_eq : t - ce1bTau = -(ce1bTau / 2) := by dsimp [t, ce1bTau]; ring
  have hinit :=
    ((isGlobalLHSSol_iff 1 0 (fun _ _ ↦ 1) (fun _ ↦ 0) ce1bHist ce1bTau z).mp hz_lhs).1
  have hdel_mem : t - ce1bTau ∈ Set.Icc (-ce1bTau) 0 := by
    rw [hshift_eq]; constructor <;> dsimp [ce1bTau] <;> norm_num
  have hdel0 : z (t - ce1bTau) 0 = hs2Vec 0 1 := by
    rw [hinit (t - ce1bTau) hdel_mem, hshift_eq, ce1bHist_mid_0]
  have hdel1 : z (t - ce1bTau) 1 = hs2Vec 1 0 := by
    rw [hinit (t - ce1bTau) hdel_mem, hshift_eq, ce1bHist_mid_1]
  have hnorm_del : ∀ k : Fin 3, ‖z (t - ce1bTau) k‖ = 1 := fun k ↦ by
    rw [hinit (t - ce1bTau) hdel_mem]; exact unit_arc_norm _
  have hclose : ∀ j : Fin 3, ‖z t j - ce1bHist 0 j‖ ≤ 1 / 1000 := fun j ↦ by
    have h1 := norm_sub_le_of_isGlobalCompleteLHSSol_zero_k1 hN3 1 ce1bTau zero_le_one hτ_pos.le
      ce1bHist z hφ_norm hz_comp j ht_pos.le
    dsimp [t, ce1bTau] at h1 ⊢
    linarith
  have hL01_err : ‖pairDeficit z 0 1 t - 1‖ ≤ 2 / 1000 := by
    have h01 : inner ℂ (ce1bHist 0 0) (ce1bHist 0 1) = 0 := by
      rw [ce1bHist_zero_0, ce1bHist_zero_1, inner_hs2Vec]; simp
    have hdiff : pairDeficit z 0 1 t - 1 =
        -(inner ℂ (z t 0) (z t 1) - inner ℂ (ce1bHist 0 0) (ce1bHist 0 1)) := by
      rw [pairDeficit_def, h01]; ring
    rw [hdiff, norm_neg]
    exact (norm_inner_sub_inner_le (hnorm_t 0) (show ‖ce1bHist 0 1‖ = 1 from unit_arc_norm _)).trans
      (by linarith [hclose 0, hclose 1])
  have hL10_err : ‖pairDeficit z 1 0 t - 1‖ ≤ 2 / 1000 := by
    have hconj : pairDeficit z 1 0 t - 1 = starRingEnd ℂ (pairDeficit z 0 1 t - 1) := by
      rw [pairDeficit_def, pairDeficit_def, map_sub, map_sub, map_one, inner_conj_symm]
    rw [hconj, Complex.norm_conj]
    exact hL01_err
  have hL01_norm_lo : (998 / 1000 : ℝ) ≤ ‖pairDeficit z 0 1 t‖ := by
    have hrev : 1 - ‖pairDeficit z 0 1 t‖ ≤ ‖pairDeficit z 0 1 t - 1‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) (pairDeficit z 0 1 t)
    linarith [hrev.trans hL01_err]
  have hL01_norm_hi : ‖pairDeficit z 0 1 t‖ ≤ 1002 / 1000 := by
    have hrev : ‖pairDeficit z 0 1 t‖ - 1 ≤ ‖pairDeficit z 0 1 t - 1‖ := by
      simpa using norm_sub_norm_le (pairDeficit z 0 1 t) (1 : ℂ)
    linarith [hrev.trans hL01_err]
  have hdel_err : ∀ k p : Fin 3,
      ‖delayedPairDeficit z ce1bTau k p t -
        (1 - inner ℂ (z (t - ce1bTau) k) (ce1bHist 0 p))‖ ≤ 1 / 1000 := fun k p ↦ by
    have hsub : delayedPairDeficit z ce1bTau k p t -
        (1 - inner ℂ (z (t - ce1bTau) k) (ce1bHist 0 p)) =
        -inner ℂ (z (t - ce1bTau) k) (z t p - ce1bHist 0 p) := by
      rw [delayedPairDeficit_def, inner_sub_right]; ring
    rw [hsub, norm_neg]
    calc
      ‖inner ℂ (z (t - ce1bTau) k) (z t p - ce1bHist 0 p)‖
          ≤ ‖z (t - ce1bTau) k‖ * ‖z t p - ce1bHist 0 p‖ := norm_inner_le_norm _ _
      _ = ‖z t p - ce1bHist 0 p‖ := by rw [hnorm_del k, one_mul]
      _ ≤ 1 / 1000 := hclose p
  have hL00_err : ‖delayedPairDeficit z ce1bTau 0 0 t - 1‖ ≤ 1 / 1000 := by
    have h := hdel_err 0 0
    rwa [hdel0, ce1bHist_zero_0, inner_hs2Vec,
      show (starRingEnd ℂ 0 * 1 + starRingEnd ℂ 1 * 0 : ℂ) = 0 by simp, sub_zero] at h
  have hL11_err : ‖delayedPairDeficit z ce1bTau 1 1 t - 1‖ ≤ 1 / 1000 := by
    have h := hdel_err 1 1
    rwa [hdel1, ce1bHist_zero_1, inner_hs2Vec,
      show (starRingEnd ℂ 1 * 0 + starRingEnd ℂ 0 * 1 : ℂ) = 0 by simp, sub_zero] at h
  have hL01d_err : ‖delayedPairDeficit z ce1bTau 0 1 t‖ ≤ 1 / 1000 := by
    have h := hdel_err 0 1
    rwa [hdel0, ce1bHist_zero_1, inner_hs2Vec,
      show (starRingEnd ℂ 0 * 0 + starRingEnd ℂ 1 * 1 : ℂ) = 1 by simp, sub_self, sub_zero] at h
  have hL10d_err : ‖delayedPairDeficit z ce1bTau 1 0 t‖ ≤ 1 / 1000 := by
    have h := hdel_err 1 0
    rwa [hdel1, ce1bHist_zero_0, inner_hs2Vec,
      show (starRingEnd ℂ 1 * 1 + starRingEnd ℂ 0 * 0 : ℂ) = 1 by simp, sub_self, sub_zero] at h
  have hd := deriv_sq_complete_k1_zero 1 ce1bTau hτ_pos.le ce1bHist z hφ_norm hz_comp 0 1 ht_pos
  have hderiv_eq : deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) t =
      -(2 * (1 : ℝ) / 3) * ∑ k : Fin 3,
          ‖pairDeficit z 0 1 t‖ ^ 2 * (inner ℂ (z (t - ce1bTau) k) (z t 0 + z t 1)).re +
      (2 * (1 : ℝ) / 3) *
        ((2 - starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t) -
            delayedPairDeficit z ce1bTau 1 1 t) * ((‖pairDeficit z 0 1 t‖ ^ 2 : ℝ) : ℂ) +
          (delayedPairDeficit z ce1bTau 1 1 t - delayedPairDeficit z ce1bTau 0 1 t +
            starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t) -
            starRingEnd ℂ (delayedPairDeficit z ce1bTau 1 0 t)) * pairDeficit z 1 0 t).re := by
    rw [hd.deriv]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : (inner ℂ (z (t - ce1bTau) k) (z t 0 + z t 1)).re =
        2 - (delayedPairDeficit z ce1bTau k 0 t).re -
          (delayedPairDeficit z ce1bTau k 1 t).re := by
      rw [inner_add_right, Complex.add_re]
      simp only [delayedPairDeficit_def, Complex.sub_re, Complex.one_re]; ring
    rw [hinner]
    simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, sub_zero, mul_zero]
    ring
  set diagTerm : ℂ :=
    (2 - starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t) -
        delayedPairDeficit z ce1bTau 1 1 t) * ((‖pairDeficit z 0 1 t‖ ^ 2 : ℝ) : ℂ) +
      (delayedPairDeficit z ce1bTau 1 1 t - delayedPairDeficit z ce1bTau 0 1 t +
        starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t) -
        starRingEnd ℂ (delayedPairDeficit z ce1bTau 1 0 t)) * pairDeficit z 1 0 t
  have hdiag_re : (3 / 2 : ℝ) ≤ diagTerm.re := by
    set w₁ : ℂ := 2 - starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t) -
      delayedPairDeficit z ce1bTau 1 1 t
    set w₂ : ℂ := delayedPairDeficit z ce1bTau 1 1 t - delayedPairDeficit z ce1bTau 0 1 t +
      starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t) -
      starRingEnd ℂ (delayedPairDeficit z ce1bTau 1 0 t)
    have hw₁ : ‖w₁‖ ≤ 2 / 1000 := by
      have heq : w₁ = -(starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t - 1)) -
          (delayedPairDeficit z ce1bTau 1 1 t - 1) := by
        dsimp [w₁]; rw [map_sub, map_one]; ring
      rw [heq]
      calc ‖-(starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t - 1)) -
              (delayedPairDeficit z ce1bTau 1 1 t - 1)‖
          ≤ ‖-(starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t - 1))‖ +
            ‖delayedPairDeficit z ce1bTau 1 1 t - 1‖ := norm_sub_le _ _
        _ = ‖delayedPairDeficit z ce1bTau 0 0 t - 1‖ +
            ‖delayedPairDeficit z ce1bTau 1 1 t - 1‖ := by rw [norm_neg, Complex.norm_conj]
        _ ≤ 1 / 1000 + 1 / 1000 := add_le_add hL00_err hL11_err
        _ = 2 / 1000 := by norm_num
    have hw₂ : ‖w₂ - 2‖ ≤ 4 / 1000 := by
      have heq : w₂ - 2 = (delayedPairDeficit z ce1bTau 1 1 t - 1) -
          delayedPairDeficit z ce1bTau 0 1 t +
          starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t - 1) -
          starRingEnd ℂ (delayedPairDeficit z ce1bTau 1 0 t) := by
        dsimp [w₂]; rw [map_sub, map_one]; ring
      rw [heq]
      calc ‖(delayedPairDeficit z ce1bTau 1 1 t - 1) - delayedPairDeficit z ce1bTau 0 1 t +
              starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t - 1) -
              starRingEnd ℂ (delayedPairDeficit z ce1bTau 1 0 t)‖
          ≤ ‖(delayedPairDeficit z ce1bTau 1 1 t - 1) - delayedPairDeficit z ce1bTau 0 1 t +
              starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t - 1)‖ +
            ‖starRingEnd ℂ (delayedPairDeficit z ce1bTau 1 0 t)‖ := norm_sub_le _ _
        _ ≤ (‖(delayedPairDeficit z ce1bTau 1 1 t - 1) - delayedPairDeficit z ce1bTau 0 1 t‖ +
              ‖starRingEnd ℂ (delayedPairDeficit z ce1bTau 0 0 t - 1)‖) +
            ‖starRingEnd ℂ (delayedPairDeficit z ce1bTau 1 0 t)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((‖delayedPairDeficit z ce1bTau 1 1 t - 1‖ + ‖delayedPairDeficit z ce1bTau 0 1 t‖) +
              ‖delayedPairDeficit z ce1bTau 0 0 t - 1‖) +
            ‖delayedPairDeficit z ce1bTau 1 0 t‖ := by
            rw [Complex.norm_conj, Complex.norm_conj]
            exact add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
        _ ≤ ((1 / 1000 + 1 / 1000) + 1 / 1000) + 1 / 1000 :=
            add_le_add (add_le_add (add_le_add hL11_err hL01d_err) hL00_err) hL10d_err
        _ = 4 / 1000 := by norm_num
    have hterm1 : ‖w₁ * ((‖pairDeficit z 0 1 t‖ ^ 2 : ℝ) : ℂ)‖ ≤ 3 / 1000 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg w₁, hw₁, hL01_norm_hi, norm_nonneg (pairDeficit z 0 1 t)]
    have hw₂_norm : ‖w₂‖ ≤ 3 := by
      have h : ‖w₂‖ - 2 ≤ ‖w₂ - 2‖ := by
        simpa [show ‖(2 : ℂ)‖ = 2 by norm_num] using norm_sub_norm_le w₂ (2 : ℂ)
      linarith [hw₂, h]
    have hterm2 : ‖w₂ * pairDeficit z 1 0 t - 2‖ ≤ 10 / 1000 := by
      have h := norm_complex_mul_sub_le (a₁ := w₂) (b₁ := pairDeficit z 1 0 t) (a₂ := 2) (b₂ := 1)
        (B₂ := 1) hw₂_norm (by norm_num) hw₂ hL10_err
      rw [mul_one] at h
      linarith
    have hre1 : -((3 / 1000 : ℝ)) ≤ (w₁ * ((‖pairDeficit z 0 1 t‖ ^ 2 : ℝ) : ℂ)).re := by
      have h := Complex.abs_re_le_norm (w₁ * ((‖pairDeficit z 0 1 t‖ ^ 2 : ℝ) : ℂ))
      linarith [(abs_le.mp (h.trans hterm1)).1]
    have hre2 : (1990 / 1000 : ℝ) ≤ (w₂ * pairDeficit z 1 0 t).re := by
      have h := (abs_re_sub_le_norm_sub (w₂ * pairDeficit z 1 0 t) 2).trans hterm2
      rw [show (2 : ℂ).re = 2 by norm_num] at h
      linarith [(abs_le.mp h).1]
    change (3 / 2 : ℝ) ≤ (w₁ * ((‖pairDeficit z 0 1 t‖ ^ 2 : ℝ) : ℂ) +
      w₂ * pairDeficit z 1 0 t).re
    rw [Complex.add_re]
    linarith
  have hc2 : completeDelayConst 1 0 3 = 4 / 3 := by
    rw [completeDelayConst_def]; norm_num
  refine ⟨ce1bHist, z, ce1bHist_continuous.continuousOn, hφ_norm, hz_comp, ht_pos, ht_lt,
    hd.deriv ▸ hd, ?_⟩
  intro hle
  change deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) t ≤ _ at hle
  rw [hderiv_eq] at hle
  change -(2 * (1 : ℝ) / 3) * ∑ k : Fin 3,
      ‖pairDeficit z 0 1 t‖ ^ 2 * (inner ℂ (z (t - ce1bTau) k) (z t 0 + z t 1)).re +
      (2 * (1 : ℝ) / 3) * diagTerm.re ≤ _ at hle
  change _ ≤ -(2 * (1 : ℝ) / 3) * ∑ k : Fin 3,
      ‖pairDeficit z 0 1 t‖ ^ 2 * (inner ℂ (z (t - ce1bTau) k) (z t 0 + z t 1)).re + _ + _ + _
    at hle
  rw [hc2] at hle
  simp only [abs_zero, mul_zero, zero_mul, add_zero] at hle
  nlinarith

end Papers.arxiv_2101_03451
