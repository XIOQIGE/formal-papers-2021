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

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.Razumikhin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2101_03451.CompleteAggregation.CloseSLPairwise
import Papers.arxiv_2101_03451.WellPosednessSpecial

/-!
# Complete Aggregation for Close-to-Stuart–Landau Delayed LHS Ensembles

This module proves Theorem `T3.2` of `arXiv:2101.03451v1`: asymptotic complete aggregation for
homogeneous Lohe Hermitian sphere (LHS) ensembles on complete graphs with zero free flow under a
close-to-Stuart–Landau coupling gain pair (`|κ̃| = |κ₀ / 2 + κ₁| < (9 / 256) κ₀`), small time
delay (`𝒞₁ τ < 1 / 8`), and concentrated unit-sphere initial data (`D(φ(t)) < 1 / 8` on `[-τ, 0]`).

## Main declarations

* `closeSL_delayedEnsembleDiam_lt_half_of_ge`: repaired trapping-set invariance
  `D^{0,τ}(t) < 1 / 2` for all `t ≥ τ` (`Theorem T3.2`, Step A).
* `closeSL_tendsto_norm_sub_zero`: pairwise convergence `‖z_i(t) - z_j(t)‖ → 0` via
  Lyapunov–Krasovskii dissipation and Barbălat's lemma (`Theorem T3.2`, Step B).
* `closeSL_completeAggregation_of_sol`: asymptotic complete aggregation along a given global
  solution (`Theorem T3.2`).
* `closeSL_completeAggregation`: unconditional asymptotic complete aggregation from continuous
  unit-sphere initial data (`Theorem T3.2`).

## Source correspondence

* `arXiv:2101.03451v1`, Section 3.2 (Theorem `T3.2`, Steps A and B):
  `closeSL_delayedEnsembleDiam_lt_half_of_ge`, `closeSL_tendsto_norm_sub_zero`,
  `closeSL_completeAggregation_of_sol`, `closeSL_completeAggregation`.

## Formalization notes

* In `arXiv:2101.03451v1`, Theorem `T3.2` (Step A) claims `D^{0,τ}(t) < 1 / 2` for all `t ≥ 0`,
  whereas `D^{0,τ}(t)` for `t ∈ [0, τ)` compares `z_i(t)` against `φ_j(t - τ)` and can approach `2`
  when `φ` oscillates rapidly on `[-τ, 0]`. Restricting the trapping invariant to `t ≥ τ` (and
  bounding `(z_i(t) - z_i(t - τ)) - (z_j(t - τ) - z_j(t - 2τ))` directly by `2 𝒞₁ τ` on `[2τ, ∞)`
  so `[0, τ)` never enters) yields `D^{0,τ}(t) < 1 / 2` for all `t ≥ τ` and preserves complete
  aggregation.
-/

public section

open Filter Finset MeasureTheory Metric Real Set Topology
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2101_03451

/-! ### 1. Trapping-Set Invariance on `[τ, ∞)` -/

private lemma hasDerivAt_shift_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t c : ℝ} (hf : HasDerivAt f f' (t + c)) :
    HasDerivAt (fun u ↦ f (u + c)) f' t := by
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).add_const c)

private lemma seq_add_div_mem_Ico {a b : ℝ} (hab : a < b) (n : ℕ) :
    b + (a - b) / ((n : ℝ) + 2) ∈ Set.Ico a b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : (b - a) / ((n : ℝ) + 2) < b - a :=
    div_lt_self (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab) hn_pos
  rw [show (a - b) / ((n : ℝ) + 2) = -((b - a) / ((n : ℝ) + 2)) by ring]
  exact ⟨by linarith, by linarith⟩

private lemma seq_add_div_mem_Ioc {a b : ℝ} (hab : a < b) (n : ℕ) :
    a + (b - a) / ((n : ℝ) + 2) ∈ Set.Ioc a b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have h1 : (b - a) / ((n : ℝ) + 2) < b - a :=
    div_lt_self (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab) hn_pos
  exact ⟨by linarith, by linarith⟩

private lemma closeSL_delayedEnsembleDiam_lt_half_Icc (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀) (hτ : 0 < τ)
    (hC₁ : slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ < 1 / 8) (hN3 : 3 ≤ N)
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, ensembleDiam (by omega : 0 < N) (φ t) < 1 / 8)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z) :
    ∀ t ∈ Set.Icc τ (2 * τ), delayedEnsembleDiam (by omega : 0 < N) z τ t < 1 / 2 := by
  have hN : 0 < N := by omega
  have hsol := (isGlobalCloseSLLHSSol_iff κ₀ κtilde φ τ z).mp hz
  have hz' : IsGlobalCloseSLLHSSol κ₀ (κ₀ / 2 + (κtilde - κ₀ / 2)) φ τ z := by
    rw [show κ₀ / 2 + (κtilde - κ₀ / 2) = κtilde by ring]; exact hz
  have hC₁_nn := slDelayConst_nonneg (κ₁ := κtilde - κ₀ / 2) hN hκ₀.le
  have hstep : ∀ (a b : ℝ) (k : Fin N), 0 ≤ a → a ≤ b → b - a ≤ τ → ‖z b k - z a k‖ < 1 / 8 := by
    intro a b k ha hab hba
    exact lt_of_le_of_lt ((norm_sub_le_slDelayConst_mul φ τ hτ.le hκ₀.le hφ_norm hz'
      k a b ha hab).trans (mul_le_mul_of_nonneg_left hba hC₁_nn)) hC₁
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-τ) 0 := ⟨by linarith, le_rfl⟩
  have hτ_diam : delayedEnsembleDiam hN z τ τ < 1 / 4 := by
    refine delayedEnsembleDiam_lt hN fun i j ↦ ?_
    have h1 := hstep 0 τ i le_rfl hτ.le (by ring_nf; exact le_rfl)
    have h2 : ‖z 0 i - z 0 j‖ < 1 / 8 := by
      rw [hsol.1 0 h0_mem]
      exact (norm_sub_le_ensembleDiam hN (φ 0) i j).trans_lt (hφ_diam 0 h0_mem)
    rw [sub_self, show z τ i - z 0 j = (z τ i - z 0 i) + (z 0 i - z 0 j) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  intro t ht
  refine delayedEnsembleDiam_lt hN fun i j ↦ ?_
  have h1 := hstep τ t i hτ.le ht.1 (by linarith [ht.2])
  have h2 : ‖z τ i - z 0 j‖ < 1 / 4 := by
    have h := norm_sub_delayed_le_delayedEnsembleDiam hN z τ τ i j
    rw [sub_self] at h
    exact h.trans_lt hτ_diam
  have h3 : ‖z 0 j - z (t - τ) j‖ < 1 / 8 := by
    rw [norm_sub_rev]
    exact hstep 0 (t - τ) j le_rfl (by linarith [ht.1]) (by linarith [ht.2])
  rw [show z t i - z (t - τ) j = (z t i - z τ i + (z τ i - z 0 j)) + (z 0 j - z (t - τ) j) by abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

private lemma closeSL_upperRightDini_delayedEnsembleDiam_lt_zero (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀)
    (hκtilde : |κtilde| < (9 / 256) * κ₀) (hτ : 0 < τ)
    (hC₁ : slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ < 1 / 8) (hN3 : 3 ≤ N)
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z) :
    let A : ℝ :=
      κ₀ * (slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ) +
      (2 * κ₀ / (N : ℝ)) * (slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ) +
      2 * |κtilde| * (slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ + 1 / 2) + (2 / (N : ℝ)) * |κtilde|
    let c₀ : ℝ := A / ((7 / 8) * κ₀)
    0 ≤ c₀ ∧ c₀ < 1 / 2 ∧ ∀ s : ℝ, 2 * τ ≤ s →
        c₀ < delayedEnsembleDiam (by omega : 0 < N) z τ s →
        delayedEnsembleDiam (by omega : 0 < N) z τ s ≤ 1 / 2 →
        delayedEnsembleDiam (by omega : 0 < N) z τ (s - τ) ≤ 1 / 2 →
        Real.upperRightDini (delayedEnsembleDiam (by omega : 0 < N) z τ) s < 0 := by
  have hN : 0 < N := by omega
  have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set Cτ := slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ
  have hCτ_nn := mul_nonneg (slDelayConst_nonneg (κ₁ := κtilde - κ₀ / 2) hN hκ₀.le) hτ.le
  set A :=
    κ₀ * Cτ + (2 * κ₀ / (N : ℝ)) * Cτ + 2 * |κtilde| * (Cτ + 1 / 2) + (2 / (N : ℝ)) * |κtilde|
  set c₀ := A / ((7 / 8) * κ₀)
  have h78_pos : (0 : ℝ) < (7 / 8) * κ₀ := by positivity
  have hc₀_nn : 0 ≤ c₀ := div_nonneg (by positivity : 0 ≤ A) h78_pos.le
  have hA_lt : A < (7 / 16) * κ₀ := by
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * κ₀) (by norm_num) hN_ge3
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ (2 : ℝ)) (by norm_num) hN_ge3
    dsimp [A]
    nlinarith [abs_nonneg κtilde]
  have hc₀_lt : c₀ < 1 / 2 := by rw [div_lt_iff₀ h78_pos]; linarith
  refine ⟨hc₀_nn, hc₀_lt, fun s hs_ge hc₀_lt_Ds hDs_le hDsτ_le ↦ ?_⟩
  set D := delayedEnsembleDiam hN z τ s
  have hD_pos := hc₀_nn.trans_lt hc₀_lt_Ds
  have hsol := (isGlobalCloseSLLHSSol_iff κ₀ κtilde φ τ z).mp hz
  set p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  have hD_dini : Real.upperRightDini (delayedEnsembleDiam hN z τ) s ≤
      ((A - (7 / 8) * κ₀ * D : ℝ) : EReal) := by
    refine Real.upperRightDini_finset_sup'_le ⟨p₀, Finset.mem_univ p₀⟩
      (fun p _ ↦ continuousWithinAt_delayedPairNorm z τ hτ.le hsol.2.1 s (by linarith) p) ?_
    rintro p _ hact
    rcases p with ⟨i, j⟩
    change ‖z s i - z (s - τ) j‖ = D at hact
    have hcenter_le : ‖ensembleCenter (z (s - τ)) - ensembleCenter (z (s - 2 * τ))‖ ≤ Cτ := by
      rw [ensembleCenter_def, ensembleCenter_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      have hsum_k : ∑ k : Fin N, ‖z (s - τ) k - z (s - 2 * τ) k‖ ≤ (N : ℝ) * Cτ := by
        have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
            ‖z (s - τ) k - z (s - 2 * τ) k‖ ≤ Cτ := fun k _ ↦ by
          rw [show s - 2 * τ = s - τ - τ by ring]
          exact closeSL_norm_sub_delayed_le_of_tilde κ₀ κtilde φ τ hτ.le hκ₀.le hφ_norm hz k
            (s - τ) (by linarith)
        exact (Finset.sum_le_sum hterm).trans_eq (by simp)
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum_k)
        (inv_nonneg.mpr hN_pos.le)).trans_eq (inv_mul_cancel_left₀ hN_pos.ne' Cτ)
    have hpair_le : ‖z (s - τ) i - z (s - 2 * τ) j‖ ≤ 1 / 2 := by
      rw [show s - 2 * τ = s - τ - τ by ring]
      exact (norm_sub_delayed_le_delayedEnsembleDiam hN z τ (s - τ) i j).trans hDsτ_le
    have hB₃ : -((inner ℂ (z s i - z (s - τ) j) (z (s - τ) i - z (s - 2 * τ) j)).re - D ^ 2) ≤
        D * (2 * Cτ) := by
      have h1 := closeSL_norm_sub_delayed_le_of_tilde κ₀ κtilde φ τ hτ.le hκ₀.le hφ_norm hz i s
        (by linarith)
      have h2 : ‖z (s - τ) j - z (s - 2 * τ) j‖ ≤ Cτ := by
        rw [show s - 2 * τ = s - τ - τ by ring]
        exact closeSL_norm_sub_delayed_le_of_tilde κ₀ κtilde φ τ hτ.le hκ₀.le hφ_norm hz j
          (s - τ) (by linarith)
      have hself : (inner ℂ (z s i - z (s - τ) j) (z s i - z (s - τ) j)).re = D ^ 2 := by
        rw [← hact]
        exact (real_inner_hs_eq_re' _ _).symm.trans (real_inner_self_eq_norm_sq _)
      have hid : -((inner ℂ (z s i - z (s - τ) j) (z (s - τ) i - z (s - 2 * τ) j)).re - D ^ 2) =
          (inner ℂ (z s i - z (s - τ) j)
            ((z s i - z (s - τ) i) - (z (s - τ) j - z (s - 2 * τ) j))).re := by
        rw [show (z s i - z (s - τ) i) - (z (s - τ) j - z (s - 2 * τ) j) =
            (z s i - z (s - τ) j) - (z (s - τ) i - z (s - 2 * τ) j) by abel]
        conv_rhs => rw [inner_sub_right (𝕜 := ℂ), Complex.sub_re, hself]
        ring
      rw [hid]
      have hnorm_le : ‖(z s i - z (s - τ) i) - (z (s - τ) j - z (s - 2 * τ) j)‖ ≤ 2 * Cτ :=
        (norm_sub_le _ _).trans (by linarith)
      exact ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (norm_inner_le_norm (𝕜 := ℂ) _ _))).trans
        (by rw [hact]; exact mul_le_mul_of_nonneg_left hnorm_le hD_pos.le)
    exact (closeSL_delayedPair_norm_deriv_le κ₀ κtilde hN φ τ hτ hκ₀ hφ_norm hz hs_ge hD_pos i j
      hact Cτ (1 / 2) (1 / 2) (1 / 2) (2 * Cτ) hcenter_le hDs_le hDsτ_le hpair_le hB₃).trans_eq
      (EReal.coe_eq_coe_iff.mpr (by dsimp [A]; ring))
  have hrhs_neg : A - (7 / 8) * κ₀ * D < 0 := by
    have hmul : (7 / 8) * κ₀ * (A / ((7 / 8) * κ₀)) = A := mul_div_cancel₀ A (by positivity)
    nlinarith
  exact hD_dini.trans_lt (EReal.coe_neg'.mpr hrhs_neg)

private lemma tendsto_delayedEnsembleDiam_seq {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N)
    (τ : ℝ) (hD_cont : ContinuousOn (delayedEnsembleDiam hN z τ) (Set.Ici 0))
    (a b : ℝ) (ha : 0 ≤ a) (hmem : ∀ n : ℕ, 0 ≤ a + (b - a) / ((n : ℝ) + 2)) :
    Tendsto (fun n : ℕ ↦ delayedEnsembleDiam hN z τ (a + (b - a) / ((n : ℝ) + 2))) atTop
      (𝓝 (delayedEnsembleDiam hN z τ a)) :=
  (hD_cont a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
      Eventually.of_forall hmem⟩)

/-- Trapping-set invariance on `[τ, ∞)`: along a global solution `z` to the close-to-Stuart–Landau
delayed LHS system satisfying `0 < κ₀`, `|κtilde| < (9 / 256) * κ₀`, `0 < τ`, `3 ≤ N`, small delay
`slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ < 1 / 8`, and unit-sphere initial data with diameter
`< 1 / 8` on `[-τ, 0]`, the delayed ensemble diameter satisfies
`delayedEnsembleDiam hN z τ t < 1 / 2` for all `t ≥ τ`. -/
theorem closeSL_delayedEnsembleDiam_lt_half_of_ge (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀)
    (hκtilde : |κtilde| < (9 / 256) * κ₀) (hτ : 0 < τ)
    (hC₁ : slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ < 1 / 8) (hN3 : 3 ≤ N)
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, ensembleDiam (by omega : 0 < N) (φ t) < 1 / 8)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z) :
    ∀ t : ℝ, τ ≤ t → delayedEnsembleDiam (by omega : 0 < N) z τ t < 1 / 2 := by
  have hN : 0 < N := by omega
  have hIcc := closeSL_delayedEnsembleDiam_lt_half_Icc κ₀ κtilde φ τ hκ₀ hτ hC₁ hN3 hφ_norm
    hφ_diam hz
  intro t ht
  rcases le_or_gt t (2 * τ) with ht2 | ht2
  · exact hIcc t ⟨ht, ht2⟩
  · by_contra! hnot
    have hsol := (isGlobalCloseSLLHSSol_iff κ₀ κtilde φ τ z).mp hz
    have hD_cont := continuousOn_delayedEnsembleDiam hN hτ.le (continuousOn_pi.mpr hsol.2.1)
    have hD_cont2 := hD_cont.mono fun s (hs : s ∈ Set.Ici (2 * τ)) ↦
      show s ∈ Set.Ici 0 from hs.trans' (by linarith)
    have hclosed_pre : ∀ (b : ℝ) (K : Set ℝ), IsClosed K →
        IsClosed (Set.Icc (2 * τ) b ∩ delayedEnsembleDiam hN z τ ⁻¹' K) := fun b K hK ↦
      (hD_cont2.mono fun s (hs : s ∈ Set.Icc (2 * τ) b) ↦ hs.1).preimage_isClosed_of_isClosed
        isClosed_Icc hK
    let S := Set.Icc (2 * τ) t ∩ delayedEnsembleDiam hN z τ ⁻¹' Set.Ici (1 / 2)
    have hS_bdd : BddBelow S := ⟨2 * τ, fun _ hs ↦ hs.1.1⟩
    let t₁ := sInf S
    have ht₁S : t₁ ∈ S := (hclosed_pre t (Set.Ici (1 / 2)) isClosed_Ici).csInf_mem
      ⟨t, ⟨⟨ht2.le, le_rfl⟩, hnot⟩⟩ hS_bdd
    have ht₁_half : 1 / 2 ≤ delayedEnsembleDiam hN z τ t₁ := ht₁S.2
    have ht₁_gt : 2 * τ < t₁ := lt_of_le_of_ne ht₁S.1.1 fun heq ↦ by
      linarith [heq ▸ ht₁_half, hIcc (2 * τ) ⟨by linarith, le_rfl⟩]
    have hD_lt_Ico : ∀ s ∈ Set.Ico (2 * τ) t₁, delayedEnsembleDiam hN z τ s < 1 / 2 := by
      intro s hs
      by_contra! hs_ge
      exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁S.1.2⟩, hs_ge⟩)
    have hDt₁_le : delayedEnsembleDiam hN z τ t₁ ≤ 1 / 2 := by
      have hu_mem := seq_add_div_mem_Ico ht₁_gt
      exact le_of_tendsto (tendsto_delayedEnsembleDiam_seq hN z τ hD_cont t₁ (2 * τ)
        (by linarith [ht₁S.1.1]) fun n ↦ by linarith [(hu_mem n).1])
        (Eventually.of_forall fun n ↦ (hD_lt_Ico _ (hu_mem n)).le)
    have hD_le_τ_t₁ : ∀ s ∈ Set.Icc τ t₁, delayedEnsembleDiam hN z τ s ≤ 1 / 2 := fun s hs ↦ by
      rcases le_or_gt s (2 * τ) with hs2 | hs2
      · exact (hIcc s ⟨hs.1, hs2⟩).le
      · rcases eq_or_lt_of_le hs.2 with rfl | hst₁
        · exact hDt₁_le
        · exact (hD_lt_Ico s ⟨hs2.le, hst₁⟩).le
    obtain ⟨hc₀_nn, hc₀_lt, hdini_neg⟩ := closeSL_upperRightDini_delayedEnsembleDiam_lt_zero
      κ₀ κtilde φ τ hκ₀ hκtilde hτ hC₁ hN3 hφ_norm hz
    set Cτ := slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ
    set c₀ := (κ₀ * Cτ + (2 * κ₀ / (N : ℝ)) * Cτ + 2 * |κtilde| * (Cτ + 1 / 2) +
      (2 / (N : ℝ)) * |κtilde|) / ((7 / 8) * κ₀)
    let c := (max c₀ (delayedEnsembleDiam hN z τ (2 * τ)) + 1 / 2) / 2
    have hD2τ := hIcc (2 * τ) ⟨by linarith, le_rfl⟩
    have hc₀_lt_c : c₀ < c :=
      by have := le_max_left c₀ (delayedEnsembleDiam hN z τ (2 * τ)); dsimp [c]; linarith
    have hD2τ_lt_c : delayedEnsembleDiam hN z τ (2 * τ) < c :=
      by have := le_max_right c₀ (delayedEnsembleDiam hN z τ (2 * τ)); dsimp [c]; linarith
    have hc_lt_half : c < 1 / 2 := by dsimp [c]; linarith [max_lt hc₀_lt hD2τ]
    let T₀ := Set.Icc (2 * τ) t₁ ∩ delayedEnsembleDiam hN z τ ⁻¹' Set.Iic c
    have hT₀_bdd : BddAbove T₀ := ⟨t₁, fun _ hs ↦ hs.1.2⟩
    let t₀ := sSup T₀
    have ht₀_T₀ : t₀ ∈ T₀ := (hclosed_pre t₁ (Set.Iic c) isClosed_Iic).csSup_mem
      ⟨2 * τ, ⟨⟨le_rfl, ht₁_gt.le⟩, hD2τ_lt_c.le⟩⟩ hT₀_bdd
    have ht₀_c : delayedEnsembleDiam hN z τ t₀ ≤ c := ht₀_T₀.2
    have ht₀_lt : t₀ < t₁ :=
      lt_of_le_of_ne ht₀_T₀.1.2 fun heq ↦ by linarith [heq ▸ ht₀_c, ht₁_half]
    have hc_lt_Ioc : ∀ s ∈ Set.Ioc t₀ t₁, c < delayedEnsembleDiam hN z τ s := fun s hs ↦ by
      by_contra! hs_le
      exact not_le_of_gt hs.1 (le_csSup hT₀_bdd ⟨⟨ht₀_T₀.1.1.trans hs.1.le, hs.2⟩, hs_le⟩)
    have hDt₀_ge : c ≤ delayedEnsembleDiam hN z τ t₀ := by
      have hv_mem := seq_add_div_mem_Ioc ht₀_lt
      exact ge_of_tendsto (tendsto_delayedEnsembleDiam_seq hN z τ hD_cont t₀ t₁
        (by linarith [ht₀_T₀.1.1]) fun n ↦ by linarith [(hv_mem n).1, ht₀_T₀.1.1, hτ])
        (Eventually.of_forall fun n ↦ (hc_lt_Ioc _ (hv_mem n)).le)
    have hDt₀_eq := le_antisymm ht₀_c hDt₀_ge
    have hlt_main := Real.lt_of_pos_of_upperRightDini_neg_Ico ht₀_lt
      (hD_cont2.mono fun s hs ↦ hs.1.trans' ht₀_T₀.1.1)
      (fun s _ ↦ delayedEnsembleDiam_nonneg hN z τ s)
      (fun s hs _ ↦ hdini_neg s (ht₀_T₀.1.1.trans hs.1) (hc₀_lt_c.trans_le (by
        rcases eq_or_lt_of_le hs.1 with rfl | hlt_s
        · exact hDt₀_ge
        · exact (hc_lt_Ioc s ⟨hlt_s, hs.2.le⟩).le))
        (hD_le_τ_t₁ s ⟨by linarith [ht₀_T₀.1.1, hs.1], hs.2.le⟩)
        (hD_le_τ_t₁ (s - τ) ⟨by linarith [ht₀_T₀.1.1, hs.1], by linarith [hs.2]⟩))
      (hDt₀_eq ▸ (hc₀_nn.trans_lt hc₀_lt_c))
    linarith [ht₁_half, hDt₀_eq, hc_lt_half]

/-! ### 2. Lyapunov–Krasovskii Energy Dissipation and Asymptotic Complete Aggregation -/

private lemma closeSL_energy_dissip (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀)
    (hκtilde : |κtilde| < (9 / 256) * κ₀) (hτ : 0 < τ)
    (hC₁ : slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ < 1 / 8) (hN3 : 3 ≤ N)
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, ensembleDiam (by omega : 0 < N) (φ t) < 1 / 8)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    (i j : Fin N) (f₀ F₀ : ℝ → ℝ) (hf₀_eq : ∀ s : ℝ, -τ ≤ s → f₀ s = ‖z s i - z s j‖ ^ 2)
    (hF₀_deriv : ∀ x : ℝ, HasDerivAt F₀ (f₀ x) x) (γ β : ℝ)
    (hγ : γ = (κ₀ + 2 * |κtilde|) / (N : ℝ))
    (hβ : β = -((-7 / 4 + 4 / (N : ℝ)) * κ₀ + (4 + 8 / (N : ℝ)) * |κtilde|)) :
    0 < β ∧ ∀ t : ℝ, 0 ≤ t →
      ∃ e' : ℝ, HasDerivAt (fun u ↦ f₀ (u + 2 * τ) + γ * (F₀ (u + 2 * τ) - F₀ (u + τ))) e' t ∧
        e' ≤ -β * f₀ (t + 2 * τ) := by
  have hN : 0 < N := by omega
  have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have htrap := closeSL_delayedEnsembleDiam_lt_half_of_ge κ₀ κtilde φ τ hκ₀ hκtilde hτ hC₁ hN3
    hφ_norm hφ_diam hz
  have hβ_pos : 0 < β := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by norm_num) hN_ge3
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by norm_num) hN_ge3
    rw [hβ]
    nlinarith [abs_nonneg κtilde]
  refine ⟨hβ_pos, fun t ht ↦ ?_⟩
  set r := t + 2 * τ
  obtain ⟨dval, hd_sq, hd_le⟩ := closeSL_pair_diff_norm_sq_deriv_le κ₀ κtilde φ τ hτ.le
    hκ₀.le hφ_norm hz i j 0 r le_rfl (by linarith)
  have hd_sq_shift : HasDerivAt (fun u ↦ f₀ (u + 2 * τ)) dval t :=
    (hasDerivAt_shift_add hd_sq).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds (by linarith : -3 * τ < t)] with u hu
      rw [Set.mem_Ioi] at hu
      simp only [sub_zero]
      exact hf₀_eq (u + 2 * τ) (by linarith))
  have hF_shift := ((hasDerivAt_shift_add (hF₀_deriv (t + 2 * τ))).sub
    (hasDerivAt_shift_add (hF₀_deriv (t + τ)))).const_mul γ
  refine ⟨dval + γ * (f₀ (t + 2 * τ) - f₀ (t + τ)), hd_sq_shift.add hF_shift, ?_⟩
  rw [hf₀_eq (t + 2 * τ) (by linarith), hf₀_eq (t + τ) (by linarith)]
  have hr_sub : r - τ = t + τ := by dsimp [r]; ring
  simp only [sub_zero, zero_add, sub_self, norm_zero, inner_zero_left, Complex.zero_re,
    mul_zero, zero_sub] at hd_le
  have hDr := htrap r (by linarith)
  have hre_c : ∀ m : Fin N, 7 / 8 ≤ (inner ℂ (ensembleCenter (z (r - τ))) (z r m)).re :=
    fun m ↦ by
      have h1 := re_inner_ensembleCenter_ge hN (z (r - τ))
        (fun k ↦ norm_eq_one_of_ge_closeSL hτ.le hφ_norm hz k (by linarith)) (z r m)
        (norm_eq_one_of_ge_closeSL hτ.le hφ_norm hz m (by linarith)) (1 / 2)
        (fun k ↦ (norm_sub_delayed_le_delayedEnsembleDiam hN z τ r m k).trans hDr.le)
      linarith
  set a := ‖z r i - z r j‖
  set b := ‖z (r - τ) i - z (r - τ) j‖
  have hab_cs : -(inner ℂ (z r i - z r j) (z (r - τ) i - z (r - τ) j)).re ≤ a * b :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _))
  have hyoung : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h1 : -(κ₀ * a ^ 2 * ((inner ℂ (ensembleCenter (z (r - τ))) (z r i)).re +
      (inner ℂ (ensembleCenter (z (r - τ))) (z r j)).re)) ≤ -(7 / 4) * κ₀ * a ^ 2 := by
    have := hre_c i
    have := hre_c j
    have : 0 ≤ κ₀ * a ^ 2 := by positivity
    nlinarith
  have h2 : -(2 * κ₀ / (N : ℝ)) *
      ((inner ℂ (z r i - z r j) (z (r - τ) i - z (r - τ) j)).re - a ^ 2) ≤
      (3 * κ₀ / (N : ℝ)) * a ^ 2 + (κ₀ / (N : ℝ)) * b ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith :
      -((inner ℂ (z r i - z r j) (z (r - τ) i - z (r - τ) j)).re - a ^ 2) ≤
        (3 / 2) * a ^ 2 + (1 / 2) * b ^ 2)
      (by positivity : 0 ≤ 2 * κ₀ / (N : ℝ))
    linarith [show (2 * κ₀ / (N : ℝ)) * ((3 / 2) * a ^ 2 + (1 / 2) * b ^ 2) =
        (3 * κ₀ / (N : ℝ)) * a ^ 2 + (κ₀ / (N : ℝ)) * b ^ 2 by ring]
  have h3 : 4 * |κtilde| * a * a + (4 / (N : ℝ)) * |κtilde| * a * (a + b) ≤
      (4 * |κtilde| + 6 * |κtilde| / (N : ℝ)) * a ^ 2 + (2 * |κtilde| / (N : ℝ)) * b ^ 2 := by
    have := mul_le_mul_of_nonneg_left hyoung (by positivity : 0 ≤ 2 * |κtilde| / (N : ℝ))
    linarith [show 4 * |κtilde| * a * a + (4 / (N : ℝ)) * |κtilde| * a * (a + b) =
        (4 * |κtilde| + 4 * |κtilde| / (N : ℝ)) * a ^ 2 + (2 * |κtilde| / (N : ℝ)) * (2 * a * b)
        by ring,
      show (4 * |κtilde| + 4 * |κtilde| / (N : ℝ)) * a ^ 2 +
          (2 * |κtilde| / (N : ℝ)) * (a ^ 2 + b ^ 2) =
        (4 * |κtilde| + 6 * |κtilde| / (N : ℝ)) * a ^ 2 + (2 * |κtilde| / (N : ℝ)) * b ^ 2
        by ring]
  have hid_cancel :
      (-(7 / 4) * κ₀ * a ^ 2 + ((3 * κ₀ / (N : ℝ)) * a ^ 2 + (κ₀ / (N : ℝ)) * b ^ 2) +
        ((4 * |κtilde| + 6 * |κtilde| / (N : ℝ)) * a ^ 2 + (2 * |κtilde| / (N : ℝ)) * b ^ 2)) +
        γ * (a ^ 2 - b ^ 2) = -β * a ^ 2 := by
    rw [hγ, hβ]
    ring
  rw [← hr_sub]
  change dval + γ * (a ^ 2 - b ^ 2) ≤ -β * a ^ 2
  linarith

/-- Pairwise convergence along a global solution `z` to the close-to-Stuart–Landau delayed LHS
system under small-delay and close-to-Stuart–Landau assumptions: `‖z t i - z t j‖ → 0` as
`t → ∞` for every pair of particles `i, j`. -/
theorem closeSL_tendsto_norm_sub_zero (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀)
    (hκtilde : |κtilde| < (9 / 256) * κ₀) (hτ : 0 < τ)
    (hC₁ : slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ < 1 / 8) (hN3 : 3 ≤ N)
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, ensembleDiam (by omega : 0 < N) (φ t) < 1 / 8)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z) (i j : Fin N) :
    Tendsto (fun t ↦ ‖z t i - z t j‖) atTop (𝓝 0) := by
  have hsol := (isGlobalCloseSLLHSSol_iff κ₀ κtilde φ τ z).mp hz
  let f₀ : ℝ → ℝ := fun s ↦ if -τ ≤ s then ‖z s i - z s j‖ ^ 2 else ‖φ (-τ) i - φ (-τ) j‖ ^ 2
  have hf₀_eq : ∀ s : ℝ, -τ ≤ s → f₀ s = ‖z s i - z s j‖ ^ 2 :=
    fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ (h hs).elim
  have hf₀_nn : ∀ s : ℝ, 0 ≤ f₀ s := fun s ↦ by dsimp [f₀]; split_ifs <;> exact sq_nonneg _
  have hf₀_cont : Continuous f₀ := by
    rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := -τ)]
    refine ContinuousOn.union_of_isClosed (continuousOn_const.congr fun s (hs : s ≤ -τ) ↦ by
        rcases eq_or_lt_of_le hs with rfl | hlt
        · rw [hf₀_eq (-τ) le_rfl, hsol.1 (-τ) ⟨le_rfl, by linarith⟩]
        · exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hlt h).elim)
      ((((hsol.2.1 i).sub (hsol.2.1 j)).norm.pow 2).congr fun s hs ↦ hf₀_eq s hs)
      isClosed_Iic isClosed_Ici
  let F₀ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f₀ s
  have hF₀_deriv : ∀ x : ℝ, HasDerivAt F₀ (f₀ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hf₀_cont.intervalIntegrable 0 x)
      (hf₀_cont.stronglyMeasurableAtFilter _ _) hf₀_cont.continuousAt
  have hF₀_cont : Continuous F₀ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf₀_cont.intervalIntegrable a b) 0
  set γ := (κ₀ + 2 * |κtilde|) / (N : ℝ)
  set β := -((-7 / 4 + 4 / (N : ℝ)) * κ₀ + (4 + 8 / (N : ℝ)) * |κtilde|)
  obtain ⟨hβ_pos, hE_dissip⟩ := closeSL_energy_dissip κ₀ κtilde φ τ hκ₀ hκtilde hτ hC₁ hN3
    hφ_norm hφ_diam hz i j f₀ F₀ hf₀_eq hF₀_deriv γ β rfl rfl
  let E : ℝ → ℝ := fun t ↦ f₀ (t + 2 * τ) + γ * (F₀ (t + 2 * τ) - F₀ (t + τ))
  have hE_nn : ∀ t : ℝ, 0 ≤ E t := fun t ↦ by
    have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
      (hf₀_cont.intervalIntegrable 0 (t + 2 * τ)) (hf₀_cont.intervalIntegrable 0 (t + τ))
    have hint_nn : 0 ≤ ∫ s in (t + τ)..(t + 2 * τ), f₀ s :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ hf₀_nn s
    have hγ_nn : 0 ≤ γ := by positivity
    dsimp [E, F₀]
    rw [hsub]
    positivity
  let H : ℝ → ℝ := fun t ↦ E t + β * (F₀ (t + 2 * τ) - F₀ (2 * τ))
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt (fun u ↦ β * (F₀ (u + 2 * τ) - F₀ (2 * τ))) (β * f₀ (t + 2 * τ)) t := fun t ↦
    ((hasDerivAt_shift_add (hF₀_deriv (t + 2 * τ))).sub_const (F₀ (2 * τ))).const_mul β
  have hH_deriv : ∀ t e' : ℝ,
      HasDerivAt (fun u ↦ f₀ (u + 2 * τ) + γ * (F₀ (u + 2 * τ) - F₀ (u + τ))) e' t →
      HasDerivAt H (e' + β * f₀ (t + 2 * τ)) t := fun t _ he' ↦ he'.add (hF_deriv t)
  have hH_anti : AntitoneOn H (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) (((hf₀_cont.comp (continuous_add_const (2 * τ))).add
        (continuous_const.mul ((hF₀_cont.comp (continuous_add_const (2 * τ))).sub
          (hF₀_cont.comp (continuous_add_const τ))))).add (continuous_const.mul
        ((hF₀_cont.comp (continuous_add_const (2 * τ))).sub continuous_const))).continuousOn
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        obtain ⟨e', he', _⟩ := hE_dissip t ht.le
        exact (hH_deriv t e' he').differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        obtain ⟨e', he', he'_le⟩ := hE_dissip t ht.le
        rw [(hH_deriv t e' he').deriv]
        linarith)
  let u : ℝ → ℝ := fun s ↦ f₀ (s + 2 * τ)
  have hu_int : IntegrableOn u (Set.Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (E 0 / β) 0
      (fun T ↦ (hf₀_cont.comp (continuous_add_const (2 * τ))).integrableOn_Ioc) tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T (hT : 0 ≤ T)
    have hH_le := hH_anti self_mem_Ici hT hT
    have hF_le : F₀ (T + 2 * τ) - F₀ (2 * τ) ≤ E 0 / β := by
      rw [le_div_iff₀ hβ_pos]
      have hH0 : H 0 = E 0 := by simp [H]
      dsimp [H] at hH_le
      have := hE_nn T
      linarith
    refine (le_of_eq ?_).trans hF_le
    rw [show (fun s ↦ ‖u s‖) = u from funext fun s ↦ Real.norm_of_nonneg (hf₀_nn _)]
    exact (by simp : ∫ s in (0 : ℝ)..T, f₀ (s + 2 * τ) = ∫ s in (2 * τ)..(T + 2 * τ), f₀ s).trans
      (intervalIntegral.integral_interval_sub_left (hf₀_cont.intervalIntegrable 0 (T + 2 * τ))
        (hf₀_cont.intervalIntegrable 0 (2 * τ))).symm
  let ν : ℝ → ℝ := fun t ↦ 2 * (inner ℂ (z (t + 2 * τ) i - z (t + 2 * τ) j)
    (closeSLRHS κ₀ κtilde (z (t + 2 * τ)) (z (t + τ)) i -
      closeSLRHS κ₀ κtilde (z (t + 2 * τ)) (z (t + τ)) j)).re
  have hu_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt u (0 + ν t) t := fun t ht ↦ by
    have hd := hasDerivAt_closeSL_pair_diff_norm_sq κ₀ κtilde φ τ hz i j 0 (t + 2 * τ)
      (by linarith) (by linarith)
    have heq_ev : (fun s ↦ ‖z (s + 2 * τ) i - z (s + 2 * τ - 0) j‖ ^ 2) =ᶠ[𝓝 t] u := by
      filter_upwards [Ioi_mem_nhds (by linarith : -3 * τ < t)] with s hs
      rw [Set.mem_Ioi] at hs
      simp only [sub_zero]
      exact (hf₀_eq (s + 2 * τ) (by linarith)).symm
    convert (hasDerivAt_shift_add hd).congr_of_eventuallyEq heq_ev.symm using 2
    simp [ν, show t + 2 * τ - τ = t + τ by ring]
  have hsh : ∀ r : ℝ, 0 ≤ r → ContinuousOn (fun t ↦ z (t + r)) (Set.Ici 0) := fun r hr ↦
    (continuousOn_pi.mpr hsol.2.1).comp (continuous_add_const r).continuousOn
      fun t ht ↦ by simp only [Set.mem_Ici] at ht ⊢; linarith
  have hν_meas : AEStronglyMeasurable ν (volume.restrict (Set.Ici 0)) :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((((continuous_apply i).comp_continuousOn (hsh (2 * τ) (by positivity))).sub
        ((continuous_apply j).comp_continuousOn (hsh (2 * τ) (by positivity)))).inner (𝕜 := ℂ)
        ((continuousOn_closeSLRHS_comp κ₀ κtilde (hsh (2 * τ) (by positivity)) (hsh τ hτ.le) i).sub
          (continuousOn_closeSLRHS_comp κ₀ κtilde
            (hsh (2 * τ) (by positivity)) (hsh τ hτ.le) j))))).aestronglyMeasurable
      measurableSet_Ici
  set K := slDelayConst κ₀ (κtilde - κ₀ / 2) N
  have hν_bd : ∀ t ≥ (0 : ℝ), ‖ν t‖ ≤ 8 * K := fun t ht ↦ by
    have hz1 : ∀ r ≥ (0 : ℝ), ∀ k : Fin N, ‖z (t + r) k‖ = 1 :=
      fun r hr k ↦ norm_eq_one_of_ge_closeSL hτ.le hφ_norm hz k (by linarith)
    have hrhs : ∀ m : Fin N, ‖closeSLRHS κ₀ κtilde (z (t + 2 * τ)) (z (t + τ)) m‖ ≤ K :=
      fun m ↦ by
        have h := norm_closeSLRHS_le hκ₀.le (z (t + 2 * τ)) (z (t + τ)) m
          (hz1 (2 * τ) (by positivity)) (hz1 τ hτ.le) (κ₁ := κtilde - κ₀ / 2)
        rwa [show κ₀ / 2 + (κtilde - κ₀ / 2) = κtilde by ring] at h
    have h1 : ‖z (t + 2 * τ) i - z (t + 2 * τ) j‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [hz1 _ (by positivity) i, hz1 _ (by positivity) j]; norm_num)
    have h2 : ‖closeSLRHS κ₀ κtilde (z (t + 2 * τ)) (z (t + τ)) i -
        closeSLRHS κ₀ κtilde (z (t + 2 * τ)) (z (t + τ)) j‖ ≤ 2 * K :=
      (norm_sub_le _ _).trans (by linarith [hrhs i, hrhs j])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) zero_le_two)))
      zero_le_two).trans_eq (by ring)
  have hsqrt_tend : Tendsto (fun t ↦ ‖z (t + 2 * τ) i - z (t + 2 * τ) j‖) atTop (𝓝 0) := by
    have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp
      (ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound
        hu_int hu_deriv integrableOn_zero hν_meas hν_bd).2
    rw [Real.sqrt_zero] at h1
    refine h1.congr' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ ?_)
    dsimp [u]
    rw [hf₀_eq (t + 2 * τ) (by linarith), Real.sqrt_sq (norm_nonneg _)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hsqrt_tend ε hε
  exact ⟨T + 2 * τ, fun t ht ↦ by simpa only [sub_add_cancel] using hT (t - 2 * τ) (by linarith)⟩

/-- Asymptotic complete aggregation for global solutions to the close-to-Stuart–Landau delayed
LHS system under small-delay and concentrated unit-sphere initial data hypotheses. -/
theorem closeSL_completeAggregation_of_sol (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀)
    (hκtilde : |κtilde| < (9 / 256) * κ₀) (hτ : 0 < τ)
    (hC₁ : slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ < 1 / 8) (hN3 : 3 ≤ N)
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, ensembleDiam (by omega : 0 < N) (φ t) < 1 / 8)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z) :
    IsCompleteAggregation (by omega : 0 < N) z := by
  have hN : 0 < N := by omega
  rw [isCompleteAggregation_iff, Metric.tendsto_atTop]
  intro ε hε
  have hpair : ∀ p : Fin N × Fin N, ∃ T : ℝ, ∀ t ≥ T, ‖z t p.1 - z t p.2‖ < ε := fun p ↦ by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (closeSL_tendsto_norm_sub_zero κ₀ κtilde φ τ hκ₀
      hκtilde hτ hC₁ hN3 hφ_norm hφ_diam hz p.1 p.2) ε hε
    exact ⟨T, fun t ht ↦ by simpa [Real.dist_eq] using hT t ht⟩
  choose T hT using hpair
  refine ⟨Finset.univ.sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ensembleDiam_nonneg hN (z t))]
  exact ensembleDiam_lt hN fun i j ↦
    hT (i, j) t ((Finset.le_sup' T (Finset.mem_univ (i, j))).trans ht)

/-- Unconditional asymptotic complete aggregation for the close-to-Stuart–Landau delayed LHS
system from continuous, concentrated unit-sphere initial data `φ` on `[-τ, 0]`. -/
theorem closeSL_completeAggregation (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hκ₀ : 0 < κ₀)
    (hκtilde : |κtilde| < (9 / 256) * κ₀) (hτ : 0 < τ)
    (hC₁ : slDelayConst κ₀ (κtilde - κ₀ / 2) N * τ < 1 / 8) (hN3 : 3 ≤ N)
    (hφ_cont : ContinuousOn φ (Set.Icc (-τ) 0))
    (hφ_norm : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    (hφ_diam : ∀ t ∈ Set.Icc (-τ) 0, ensembleDiam (by omega : 0 < N) (φ t) < 1 / 8) :
    ∃ z : ℝ → Ensemble d N,
      IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z ∧
      (∀ w : ℝ → Ensemble d N, IsGlobalCloseSLLHSSol κ₀ κtilde φ τ w →
        Set.EqOn w z (Set.Ici (-τ))) ∧
      IsCompleteAggregation (by omega : 0 < N) z := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_isGlobalCloseSLLHSSol κ₀ κtilde φ hτ hφ_cont
  exact ⟨z, hz, huniq, closeSL_completeAggregation_of_sol κ₀ κtilde φ τ hκ₀ hκtilde hτ hC₁ hN3
    hφ_norm hφ_diam hz⟩

end Papers.arxiv_2101_03451
