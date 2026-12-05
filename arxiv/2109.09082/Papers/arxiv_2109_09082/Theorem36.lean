module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Shiqing Zhang, "On the
   convergence and applications of the inertial-like method for null-point problems",
   arXiv:2109.09082, https://arxiv.org/abs/2109.09082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09082.Theorem36Cases

import PaperLib.Optimization.MonotoneOperator.SumTheorem

/-!
# Strong Convergence Theorem (Theorem 3.6) for Algorithm 3.2: Case (I) and Unified Statement

Proof of Case (I) (`θ_n ∈ (0, 1)` with `liminf θ_n (1 - θ_n) > 0`) and the unified Theorem 3.6
(`\label{Theorem3.6}`) establishing strong convergence of the Halpern-type inertial-like method
(Algorithm 3.2) to the minimum-norm solution `z = P_Ω(0)` across all three inertial regimes.

## Main declarations

- `Papers.«arxiv-2109.09082».alg2Seq_tendsto_caseI`: Theorem 3.6, Case (I) (`θ_n ∈ (0, 1)`).
- `Papers.«arxiv-2109.09082».alg2Seq_tendsto_nearestPointProj`: unified Theorem 3.6.

## Source correspondence

- `the_inertial_like_method_for_null_point_problems.tex`
  (`arXiv:2109.09082`, Section 3.3, `\label{Theorem3.6}`, lines 572–800):
  - Case (I) (lines 579–800): `alg2Seq_tendsto_caseI`.
  - Unified statement (lines 572–575): `alg2Seq_tendsto_nearestPointProj`.

## Formalization notes

- **Theorem 3.6, Case (I) & Case (II) proof lines 754, 777, 878, 894**: The proof estimates
  `‖x_{σ(n)-1} - z‖^2 ≤ ‖x_{σ(n)} - z‖^2` along Maingé's index sequence for `Γ_n = ‖x_n - z‖^2`,
  which does not hold in general; Case (I) is proved here without that step by applying Maingé's
  lemma to `Ψ_n = max (‖x_{n+1} - z‖^2) (‖x_n - z‖^2)`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2109_09082

section Theorem36CaseI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sum_range_two_mul (f : ℕ → ℝ) (K : ℕ) :
    ∑ m ∈ Finset.range (2 * K), f m =
      (∑ j ∈ Finset.range K, f (2 * j)) + (∑ j ∈ Finset.range K, f (2 * j + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    abel

private lemma caseI_bound312 {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε δ α_lo α_hi : ℝ} (hγ : 0 < γ)
    {B : H → H} (hB : IsCocoercive γ B) {θ α β τ : ℕ → ℝ}
    (hδ : 0 < δ) (hθ_prod : ∀ n, δ ≤ θ n * (1 - θ n))
    (hα_lo : 0 < α_lo) (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε) (x₀ x₁ : H)
    {z : H} (hz : z ∈ nullPointSet A B) (n : ℕ) :
    let x := alg2Seq A B θ α β τ x₀ x₁
    let w := alg2W A B θ α β τ x₀ x₁
    let y := alg2Z A B θ α β τ x₀ x₁
    let Γ : ℕ → ℝ := fun k ↦ ‖x k - z‖ ^ 2
    Γ (n + 2) + (α_lo * (ε / (2 * γ))) * ‖w (n + 1) - y (n + 1)‖ ^ 2 +
        (α_lo * δ) * ‖x (n + 1) - x n‖ ^ 2 ≤
      (1 - β (n + 1)) * (θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * Γ n) +
        β (n + 1) * ‖z‖ ^ 2 := by
  intro x w y Γ
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ hα_lo.le.trans (hα k).1
  have hβ0 : ∀ k, 0 ≤ β k := fun k ↦ (hβ_pos k).le
  have hαβ1 : ∀ k, α k + β k ≤ 1 := fun k ↦ (hαβ k).le
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ hε.trans (hτ k).1
  have hstep := alg2Seq_one_step_norm_sq_bound hA hγ hB (θ := θ) hα0 hβ0 hαβ1 hτ_pos x₀ x₁ hz n
  dsimp only at hstep
  have h2 : 0 ≤ 2 * γ * τ (n + 1) * α (n + 1) *
      ‖B (w (n + 1)) - B z - (2 * γ)⁻¹ • (w (n + 1) - y (n + 1))‖ ^ 2 := by
    have := hτ_pos (n + 1); have := hα0 (n + 1); positivity
  have hcw_le : α_lo * (ε / (2 * γ)) ≤
      α (n + 1) * (2 - τ (n + 1) / (2 * γ) - α (n + 1) - β (n + 1)) := by
    have h1 : ε / (2 * γ) ≤ 2 - τ (n + 1) / (2 * γ) - α (n + 1) - β (n + 1) := by
      have hrem : 0 ≤ 1 - α (n + 1) - β (n + 1) := by linarith [hαβ (n + 1)]
      have hτ_part : ε / (2 * γ) ≤ 1 - τ (n + 1) / (2 * γ) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]; linarith [(hτ (n + 1)).2]
      linarith
    calc α_lo * (ε / (2 * γ)) ≤ α (n + 1) * (ε / (2 * γ)) :=
          mul_le_mul_of_nonneg_right (hα (n + 1)).1 (by positivity)
      _ ≤ α (n + 1) * (2 - τ (n + 1) / (2 * γ) - α (n + 1) - β (n + 1)) :=
          mul_le_mul_of_nonneg_left h1 (hα0 (n + 1))
  have hcx_le : α_lo * δ ≤ (1 - β (n + 1)) * (θ (n + 1) * (1 - θ (n + 1))) := by
    have h1mβ : α_lo ≤ 1 - β (n + 1) := by linarith [(hα (n + 1)).1, hαβ (n + 1)]
    calc α_lo * δ ≤ (1 - β (n + 1)) * δ := mul_le_mul_of_nonneg_right h1mβ hδ.le
      _ ≤ (1 - β (n + 1)) * (θ (n + 1) * (1 - θ (n + 1))) :=
          mul_le_mul_of_nonneg_left (hθ_prod (n + 1)) (by linarith [hα0 (n + 1), hαβ1 (n + 1)])
  have hm1 : (α_lo * (ε / (2 * γ))) * ‖w (n + 1) - y (n + 1)‖ ^ 2 ≤
      α (n + 1) * (2 - τ (n + 1) / (2 * γ) - α (n + 1) - β (n + 1)) *
        ‖w (n + 1) - y (n + 1)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcw_le (sq_nonneg _)
  have hm2 : (α_lo * δ) * ‖x (n + 1) - x n‖ ^ 2 ≤
      (1 - β (n + 1)) * (θ (n + 1) * (1 - θ (n + 1))) * ‖x (n + 1) - x n‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcx_le (sq_nonneg _)
  change Γ (n + 2) ≤ _ at hstep
  dsimp only [Γ]
  linarith

private lemma caseI_bound313 {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ δ α_lo α_hi : ℝ} (hγ : 0 < γ)
    {B : H → H} (hB : IsCocoercive γ B) {θ α β τ : ℕ → ℝ}
    (hδ : 0 < δ) (hθ_prod : ∀ n, δ ≤ θ n * (1 - θ n))
    (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1) (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hτ : ∀ n, τ n ∈ Set.Ioo (0 : ℝ) (2 * γ)) (x₀ x₁ : H)
    {z : H} (hz : z ∈ nullPointSet A B) (n : ℕ) :
    let x := alg2Seq A B θ α β τ x₀ x₁
    let w := alg2W A B θ α β τ x₀ x₁
    let y := alg2Z A B θ α β τ x₀ x₁
    let Γ : ℕ → ℝ := fun k ↦ ‖x k - z‖ ^ 2
    Γ (n + 2) ≤
      (1 - β (n + 1)) * (θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * Γ n) +
        β (n + 1) * (2 * ⟪α (n + 1) • (y (n + 1) - w (n + 1)) - z, x (n + 2) - z⟫_ℝ) := by
  intro x w y Γ
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ hα_lo.le.trans (hα k).1
  have hβ0 : ∀ k, 0 ≤ β k := fun k ↦ (hβ_pos k).le
  have hαβ1 : ∀ k, α k + β k ≤ 1 := fun k ↦ (hαβ k).le
  have hstep := alg2Seq_one_step_inner_bound hA hγ hB (θ := θ) hα0 hβ0 hαβ1 hτ x₀ x₁ hz n
  dsimp only at hstep
  have h1mβ : 0 ≤ 1 - β (n + 1) := by linarith [hα0 (n + 1), hαβ1 (n + 1)]
  have h1mα : 0 ≤ 1 - α (n + 1) := by linarith [(hα (n + 1)).2, hα_hi]
  have hdrop1 : 0 ≤ (1 - β (n + 1)) * (θ (n + 1) * (1 - θ (n + 1)) * ‖x (n + 1) - x n‖ ^ 2) := by
    have hθ_nn : 0 ≤ θ (n + 1) * (1 - θ (n + 1)) := hδ.le.trans (hθ_prod (n + 1))
    positivity
  have hdrop2 : 0 ≤ α (n + 1) * (1 - α (n + 1)) * (1 - β (n + 1)) ^ 2 *
      ‖y (n + 1) - w (n + 1)‖ ^ 2 := by
    have := hα0 (n + 1); positivity
  change Γ (n + 2) ≤ _ at hstep
  dsimp only [Γ]
  linarith

private lemma caseI_b_bound {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε α_lo α_hi : ℝ} (hγ : 0 < γ)
    {B : H → H} (hB : IsCocoercive γ B) {θ α β τ : ℕ → ℝ}
    (hθ : ∀ n, θ n ∈ Set.Icc (0 : ℝ) 1)
    (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1) (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε) (x₀ x₁ : H)
    {z : H} (hz : z ∈ nullPointSet A B) (k : ℕ) :
    let x := alg2Seq A B θ α β τ x₀ x₁
    let w := alg2W A B θ α β τ x₀ x₁
    let y := alg2Z A B θ α β τ x₀ x₁
    let M : ℝ := max (max ‖x₀ - z‖ ‖x₁ - z‖) ‖z‖
    2 * ⟪α (k + 1) • (y (k + 1) - w (k + 1)) - z, x (k + 2) - z⟫_ℝ ≤
      2 * ((2 * M + ‖z‖) * M) := by
  intro x w y M
  have hα0 : ∀ n, 0 ≤ α n := fun n ↦ hα_lo.le.trans (hα n).1
  have hβ0 : ∀ n, 0 ≤ β n := fun n ↦ (hβ_pos n).le
  have hαβ1 : ∀ n, α n + β n ≤ 1 := fun n ↦ (hαβ n).le
  have hx_sub_le : ∀ n, ‖x n - z‖ ≤ M :=
    alg2Seq_norm_sub_le_max hA hγ hB hθ hα0 hβ0 hαβ1 hτ hε x₀ x₁ hz
  have hM0 : 0 ≤ M := (norm_nonneg z).trans (le_max_right _ _)
  have hw_le : ‖w (k + 1) - z‖ ≤ M := by
    have hθ0 : 0 ≤ θ (k + 1) := (hθ (k + 1)).1
    have h1m : 0 ≤ 1 - θ (k + 1) := sub_nonneg.mpr (hθ (k + 1)).2
    have hrew : w (k + 1) - z =
        (1 - θ (k + 1)) • (x k - z) + θ (k + 1) • (x (k + 1) - z) := by
      have hz_eq : z = (1 - θ (k + 1)) • z + θ (k + 1) • z := by
        rw [← add_smul, sub_add_cancel, one_smul]
      calc w (k + 1) - z =
            (x k + θ (k + 1) • (x (k + 1) - x k)) -
              ((1 - θ (k + 1)) • z + θ (k + 1) • z) := by rw [← hz_eq]; rfl
        _ = (1 - θ (k + 1)) • (x k - z) + θ (k + 1) • (x (k + 1) - z) := by module
    calc ‖w (k + 1) - z‖
        ≤ (1 - θ (k + 1)) * ‖x k - z‖ + θ (k + 1) * ‖x (k + 1) - z‖ := by
          rw [hrew]
          exact (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1m, Real.norm_of_nonneg hθ0])
      _ ≤ (1 - θ (k + 1)) * M + θ (k + 1) * M :=
          add_le_add (mul_le_mul_of_nonneg_left (hx_sub_le _) h1m)
            (mul_le_mul_of_nonneg_left (hx_sub_le _) hθ0)
      _ = M := by ring
  have hy_le : ‖y (k + 1) - z‖ ≤ M := by
    have hstep := resolvent_sub_smul_norm_sq_le hA hγ hB (hε.trans (hτ (k + 1)).1) hz (w (k + 1))
    dsimp only at hstep
    have hy_eq : y (k + 1) = MonotoneOperator.resolvent A (τ (k + 1))
        (w (k + 1) - τ (k + 1) • B (w (k + 1))) := rfl
    rw [← hy_eq] at hstep
    have h2 : 0 ≤ 2 * γ * τ (k + 1) *
        ‖B (w (k + 1)) - B z - (2 * γ)⁻¹ • (w (k + 1) - y (k + 1))‖ ^ 2 := by
      have := hε.trans (hτ (k + 1)).1; positivity
    have h3 : τ (k + 1) / (2 * γ) - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one (by positivity)]; linarith [(hτ (k + 1)).2]
    have h4 : (τ (k + 1) / (2 * γ) - 1) * ‖w (k + 1) - y (k + 1)‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h3 (sq_nonneg _)
    have hsq : ‖y (k + 1) - z‖ ^ 2 ≤ M ^ 2 := by
      have : ‖w (k + 1) - z‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (w (k + 1) - z)]
      linarith
    nlinarith [norm_nonneg (y (k + 1) - z)]
  have hwy_le : ‖y (k + 1) - w (k + 1)‖ ≤ 2 * M := by
    calc ‖y (k + 1) - w (k + 1)‖ = ‖(y (k + 1) - z) - (w (k + 1) - z)‖ := by abel_nf
      _ ≤ ‖y (k + 1) - z‖ + ‖w (k + 1) - z‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith
  have hα1 : α (k + 1) ≤ 1 := (hα (k + 1)).2.trans hα_hi.le
  have hbd : ‖α (k + 1) • (y (k + 1) - w (k + 1)) - z‖ ≤ 2 * M + ‖z‖ := by
    calc ‖α (k + 1) • (y (k + 1) - w (k + 1)) - z‖
        ≤ ‖α (k + 1) • (y (k + 1) - w (k + 1))‖ + ‖z‖ := norm_sub_le _ _
      _ = α (k + 1) * ‖y (k + 1) - w (k + 1)‖ + ‖z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hα0 _)]
      _ ≤ 1 * (2 * M) + ‖z‖ := by nlinarith [norm_nonneg (y (k + 1) - w (k + 1))]
      _ = 2 * M + ‖z‖ := by ring
  have hin := (real_inner_le_norm _ (x (k + 2) - z)).trans
    (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
  have hin2 := hin.trans (mul_le_mul_of_nonneg_left (hx_sub_le (k + 2)) (by positivity))
  linarith

private lemma two_step_descent {Ψ Γ θ β : ℕ → ℝ} {N₁ : ℕ} {α_lo δ L : ℝ}
    (hα_lo : 0 < α_lo) (hα_lo1 : α_lo ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL : 0 < L)
    (hΨ_def : ∀ k, Ψ k = max (Γ (k + 1)) (Γ k))
    (hΨ_anti : ∀ n ≥ N₁, Ψ (n + 1) ≤ Ψ n)
    (hΨ_ge : ∀ n ≥ N₁, L ≤ Ψ n)
    (hθ0 : ∀ k, 0 ≤ θ k) (hθ1 : ∀ k, θ k ≤ 1) (hθ_ge : ∀ k, δ ≤ θ k)
    (hβ0 : ∀ k, 0 ≤ β k) (h1mβ : ∀ k, α_lo ≤ 1 - β k)
    (hstep : ∀ n ≥ N₁,
      Γ (n + 2) ≤ (1 - β (n + 1)) * (θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * Γ n) +
        β (n + 1) * (L / 2)) :
    ∀ n ≥ N₁, Ψ (n + 2) + (α_lo * δ * (L / 2)) * β (n + 1) ≤ Ψ n := by
  intro n hn
  let c_step : ℝ := α_lo * δ * (L / 2)
  have h1mβ1 : 0 ≤ 1 - β (n + 1) := hα_lo.le.trans (h1mβ (n + 1))
  have h1mβ2 : α_lo ≤ 1 - β (n + 2) := h1mβ (n + 2)
  have h1mβ2_pos : 0 ≤ 1 - β (n + 2) := hα_lo.le.trans h1mβ2
  have hθ1_0 : 0 ≤ θ (n + 1) := hθ0 (n + 1)
  have hθ1_1 : 0 ≤ 1 - θ (n + 1) := sub_nonneg.mpr (hθ1 (n + 1))
  have hθ2_0 : δ ≤ θ (n + 2) := hθ_ge (n + 2)
  have hθ2_1 : 0 ≤ 1 - θ (n + 2) := sub_nonneg.mpr (hθ1 (n + 2))
  have hΓ1_le : Γ (n + 1) ≤ Ψ n := by rw [hΨ_def]; exact le_max_left _ _
  have hΓ0_le : Γ n ≤ Ψ n := by rw [hΨ_def]; exact le_max_right _ _
  have hconv1 : θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * Γ n ≤ Ψ n := by nlinarith
  have hΨL : L ≤ Ψ n := hΨ_ge n hn
  have hΓ2 : Γ (n + 2) ≤ Ψ n - (L / 2) * β (n + 1) := by
    have hs := hstep n hn
    have hβ1 := hβ0 (n + 1)
    nlinarith
  have hΨ1_le : Ψ (n + 1) ≤ Ψ n := hΨ_anti n hn
  have hconv2 : θ (n + 2) * Γ (n + 2) + (1 - θ (n + 2)) * Γ (n + 1) ≤
      Ψ n - δ * (L / 2) * β (n + 1) := by
    have hΓ2_nonneg : 0 ≤ (L / 2) * β (n + 1) := by have := hβ0 (n + 1); positivity
    nlinarith
  have hΓ3 : Γ (n + 3) ≤ Ψ n - c_step * β (n + 1) := by
    have hs := hstep (n + 1) (by omega)
    have hβ2_0 : 0 ≤ β (n + 2) := hβ0 (n + 2)
    have hβ1_0 : 0 ≤ β (n + 1) := hβ0 (n + 1)
    have hpos_rhs : 0 ≤ δ * (L / 2) * β (n + 1) := by positivity
    have hprod_ge : c_step * β (n + 1) ≤ (1 - β (n + 2)) * (δ * (L / 2) * β (n + 1)) := by
      calc c_step * β (n + 1) = α_lo * (δ * (L / 2) * β (n + 1)) := by dsimp [c_step]; ring
        _ ≤ (1 - β (n + 2)) * (δ * (L / 2) * β (n + 1)) :=
            mul_le_mul_of_nonneg_right h1mβ2 hpos_rhs
    nlinarith
  have hΓ2' : Γ (n + 2) ≤ Ψ n - c_step * β (n + 1) := by
    have hβ1_0 : 0 ≤ β (n + 1) := hβ0 (n + 1)
    have hprod1 : α_lo * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hδ1 hα_lo.le).trans (by linarith)
    have hc_le : c_step ≤ L / 2 := by
      calc c_step = (α_lo * δ) * (L / 2) := rfl
        _ ≤ 1 * (L / 2) := mul_le_mul_of_nonneg_right hprod1 (by positivity)
        _ = L / 2 := by ring
    have hmul : c_step * β (n + 1) ≤ (L / 2) * β (n + 1) :=
      mul_le_mul_of_nonneg_right hc_le hβ1_0
    linarith
  have hmax : Ψ (n + 2) ≤ Ψ n - c_step * β (n + 1) := by
    rw [hΨ_def]; exact max_le hΓ3 hΓ2'
  dsimp only [c_step] at hmax
  linarith

private lemma two_step_telescope_not_summable {Ψ β : ℕ → ℝ} {N₁ : ℕ} {c : ℝ}
    (hc : 0 < c) (hΨ0 : ∀ n, 0 ≤ Ψ n) (hβ0 : ∀ n, 0 ≤ β n) (hβ_nsum : ¬ Summable β)
    (hstep : ∀ n ≥ N₁, Ψ (n + 2) + c * β (n + 1) ≤ Ψ n) : False := by
  have htele : ∀ K : ℕ,
      Ψ (N₁ + 2 * K) + c * ∑ j ∈ Finset.range K, β (N₁ + 2 * j + 1) ≤ Ψ N₁ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add c]
      have hs := hstep (N₁ + 2 * K) (Nat.le_add_right N₁ (2 * K))
      rw [show N₁ + 2 * (K + 1) = N₁ + 2 * K + 2 by omega]
      linarith
  have htele_odd : ∀ K : ℕ,
      Ψ (N₁ + 1 + 2 * K) + c * ∑ j ∈ Finset.range K, β (N₁ + 1 + 2 * j + 1) ≤
        Ψ (N₁ + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add c]
      have hs := hstep (N₁ + 1 + 2 * K) (by omega)
      rw [show N₁ + 1 + 2 * (K + 1) = N₁ + 1 + 2 * K + 2 by omega]
      linarith
  have hsum_bdd : ∀ K : ℕ,
      c * ∑ m ∈ Finset.range (2 * K), β (N₁ + 1 + m) ≤ Ψ N₁ + Ψ (N₁ + 1) := by
    intro K
    have hsplit := sum_range_two_mul (fun m ↦ β (N₁ + 1 + m)) K
    have hsum1 : (∑ j ∈ Finset.range K, β (N₁ + 1 + 2 * j)) =
        ∑ j ∈ Finset.range K, β (N₁ + 2 * j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
    have hsum2 : (∑ j ∈ Finset.range K, β (N₁ + 1 + (2 * j + 1))) =
        ∑ j ∈ Finset.range K, β (N₁ + 1 + 2 * j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by congr 1
    have h1 := htele K
    have h2 := htele_odd K
    have h0a := hΨ0 (N₁ + 2 * K)
    have h0b := hΨ0 (N₁ + 1 + 2 * K)
    rw [hsplit, hsum1, hsum2, mul_add]
    linarith
  have hβ_shift_nsum : ¬ Summable (fun m ↦ β (N₁ + 1 + m)) := by
    have heq : (fun m ↦ β (N₁ + 1 + m)) = (fun m ↦ β (m + (N₁ + 1))) := by
      ext m; congr 1; omega
    rw [heq, summable_nat_add_iff (N₁ + 1)]
    exact hβ_nsum
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    fun m ↦ hβ0 (N₁ + 1 + m)).mp hβ_shift_nsum
  have htwo_top : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ by omega⟩
  have hdiv2 := (hdiv.comp htwo_top).const_mul_atTop hc
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_atTop.mp hdiv2) (Ψ N₁ + Ψ (N₁ + 1) + 1))
  have hKK := hK K le_rfl
  dsimp only [Function.comp_def] at hKK
  linarith [hKK, hsum_bdd K]

private lemma caseI_tendsto_zero_of_antitone {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε δ α_lo α_hi : ℝ} (hγ : 0 < γ)
    {B : H → H} (hB : IsCocoercive γ B) (hΩ : (nullPointSet A B).Nonempty)
    {θ α β τ : ℕ → ℝ} (hθ : ∀ n, θ n ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hθ_prod : ∀ n, δ ≤ θ n * (1 - θ n))
    (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1)
    (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε) (x₀ x₁ : H)
    {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀,
      max (‖alg2Seq A B θ α β τ x₀ x₁ (n + 2) - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2)
          (‖alg2Seq A B θ α β τ x₀ x₁ (n + 1) - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2) ≤
      max (‖alg2Seq A B θ α β τ x₀ x₁ (n + 1) - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2)
          (‖alg2Seq A B θ α β τ x₀ x₁ n - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2)) :
    Tendsto (fun n ↦
      max (‖alg2Seq A B θ α β τ x₀ x₁ (n + 1) - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2)
          (‖alg2Seq A B θ α β τ x₀ x₁ n - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2))
      atTop (𝓝 0) := by
  have hΩ_closed : IsClosed (nullPointSet A B) := isClosed_nullPointSet hA hγ hB
  have hΩ_conv : Convex ℝ (nullPointSet A B) := convex_nullPointSet hA hγ hB
  set z := Metric.nearestPointProj (nullPointSet A B) 0
  have hz : z ∈ nullPointSet A B :=
    nearestPointProj_mem_of_closed_convex hΩ hΩ_closed hΩ_conv 0
  set x := alg2Seq A B θ α β τ x₀ x₁
  set w := alg2W A B θ α β τ x₀ x₁
  set y := alg2Z A B θ α β τ x₀ x₁
  have hθ_icc : ∀ n, θ n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨(hθ n).1.le, (hθ n).2.le⟩
  have hθ_ge_δ : ∀ n, δ ≤ θ n := fun n ↦ by
    have h1m : 1 - θ n ≤ 1 := by linarith [(hθ n).1]
    have h0 : 0 ≤ θ n := (hθ n).1.le
    nlinarith [hθ_prod n]
  have hα0 : ∀ n, 0 ≤ α n := fun n ↦ hα_lo.le.trans (hα n).1
  have hβ0 : ∀ n, 0 ≤ β n := fun n ↦ (hβ_pos n).le
  have hαβ1 : ∀ n, α n + β n ≤ 1 := fun n ↦ (hαβ n).le
  have hτ_open : ∀ n, τ n ∈ Set.Ioo (0 : ℝ) (2 * γ) := fun n ↦
    ⟨hε.trans (hτ n).1, by linarith [(hτ n).2]⟩
  set M : ℝ := max (max ‖x₀ - z‖ ‖x₁ - z‖) ‖z‖
  have hx_sub_le : ∀ n, ‖x n - z‖ ≤ M :=
    alg2Seq_norm_sub_le_max hA hγ hB hθ_icc hα0 hβ0 hαβ1 hτ hε x₀ x₁ hz
  set Γ : ℕ → ℝ := fun n ↦ ‖x n - z‖ ^ 2
  set Ψ : ℕ → ℝ := fun n ↦ max (Γ (n + 1)) (Γ n)
  have hanti : Antitone (fun k ↦ Ψ (k + N₀)) :=
    antitone_nat_of_succ_le fun k ↦ by
      have := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      rwa [show k + 1 + N₀ = k + N₀ + 1 by omega]
  set L : ℝ := ⨅ k, Ψ (k + N₀)
  have hΨ_conv : Tendsto Ψ atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    exact tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have hL_nonneg : 0 ≤ L := le_ciInf fun k ↦ by positivity
  by_cases hL0 : L = 0
  · rwa [hL0] at hΨ_conv
  · exfalso
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    have hΓ_conv : Tendsto Γ atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      let η : ℝ := min (r / 2) (δ * (r / 2) / 4)
      have hη : 0 < η := lt_min (by linarith) (by positivity)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hΨ_conv).1 (L - η) (by linarith))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hΨ_conv).2 (L + η) (by linarith))
      obtain ⟨Nβ, hNβ⟩ := eventually_atTop.mp
        ((tendsto_order.mp (hβ_lim.comp (tendsto_add_atTop_nat 1))).2
          (η / (M ^ 2 + 1)) (by positivity))
      refine ⟨max (max N₁ N₂) Nβ + 1, fun m hm ↦ ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hup : Γ (n + 1) ≤ L + η :=
        (le_max_left (Γ (n + 1)) (Γ n)).trans (hN₂ n (by omega)).le
      have hlow : L - r / 2 ≤ Γ (n + 1) := by
        have hΨ_lo : L - η ≤ max (Γ (n + 2)) (Γ (n + 1)) := (hN₁ (n + 1) (by omega)).le
        rcases le_max_iff.mp hΨ_lo with hΓ2 | hΓ1
        · have h312 := caseI_bound312 hA hγ hB hδ hθ_prod hα_lo hα hβ_pos hαβ hτ hε x₀ x₁ hz n
          dsimp only at h312
          have hnonneg : 0 ≤ (α_lo * (ε / (2 * γ))) * ‖w (n + 1) - y (n + 1)‖ ^ 2 +
              (α_lo * δ) * ‖x (n + 1) - x n‖ ^ 2 := by positivity
          have hΓn_up : Γ n ≤ L + η :=
            (le_max_right (Γ (n + 1)) (Γ n)).trans (hN₂ n (by omega)).le
          have hθ0 : 0 ≤ θ (n + 1) := (hθ (n + 1)).1.le
          have h1m : 0 ≤ 1 - θ (n + 1) := sub_nonneg.mpr (hθ (n + 1)).2.le
          have h1mβ : 0 ≤ 1 - β (n + 1) := by linarith [hα0 (n + 1), hαβ1 (n + 1)]
          have hβ_le1 : 1 - β (n + 1) ≤ 1 := by linarith [hβ0 (n + 1)]
          have hβ_lt : β (n + 1) < η / (M ^ 2 + 1) := hNβ n (by omega)
          have hβz_le : β (n + 1) * ‖z‖ ^ 2 < η := by
            have hzM : ‖z‖ ^ 2 ≤ M ^ 2 := by
              nlinarith [norm_nonneg z, le_max_right (max ‖x₀ - z‖ ‖x₁ - z‖) ‖z‖]
            have hM1 : 0 < M ^ 2 + 1 := by positivity
            have h1 : β (n + 1) * (M ^ 2 + 1) < η := (lt_div_iff₀ hM1).mp hβ_lt
            nlinarith [hβ0 (n + 1)]
          have hconv_nonneg : 0 ≤ θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * Γ n := by positivity
          have hθ_ge : δ ≤ θ (n + 1) := hθ_ge_δ (n + 1)
          have hη1 : η ≤ r / 2 := min_le_left _ _
          have hη2 : η ≤ δ * (r / 2) / 4 := min_le_right _ _
          have hΓ2_le : L - η ≤ θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * (L + η) + η := by
            nlinarith
          have hθ_diff : δ * (L + η - Γ (n + 1)) ≤ θ (n + 1) * (L + η - Γ (n + 1)) :=
            mul_le_mul_of_nonneg_right hθ_ge (by linarith)
          have hprod : δ * (L + η - Γ (n + 1)) ≤ δ * (r / 2) := by linarith
          have hlin : L + η - Γ (n + 1) ≤ r / 2 := le_of_mul_le_mul_left hprod hδ
          linarith
        · have hη1 : η ≤ r / 2 := min_le_left _ _
          linarith
      rw [Real.dist_eq, abs_lt]
      have hη1 : η ≤ r / 2 := min_le_left _ _
      constructor <;> linarith
    set c_w : ℝ := α_lo * (ε / (2 * γ))
    have hcw_pos : 0 < c_w := by positivity
    set c_x : ℝ := α_lo * δ
    have hcx_pos : 0 < c_x := by positivity
    have hdiff1 : Tendsto (fun n ↦ Γ (n + 1) - Γ (n + 2)) atTop (𝓝 0) := by
      simpa using (hΓ_conv.comp (tendsto_add_atTop_nat 1)).sub
        (hΓ_conv.comp (tendsto_add_atTop_nat 2))
    have hdiff0 : Tendsto (fun n ↦ Γ n - Γ (n + 1)) atTop (𝓝 0) := by
      simpa using hΓ_conv.sub (hΓ_conv.comp (tendsto_add_atTop_nat 1))
    have hβ_term : Tendsto (fun n ↦ β (n + 1) * (‖z‖ ^ 2 + M ^ 2)) atTop (𝓝 0) := by
      simpa using (hβ_lim.comp (tendsto_add_atTop_nat 1)).mul_const (‖z‖ ^ 2 + M ^ 2)
    have hdiff_sum : Tendsto (fun n ↦
        (Γ (n + 1) - Γ (n + 2)) + (1 - θ (n + 1)) * (Γ n - Γ (n + 1)) +
          β (n + 1) * (‖z‖ ^ 2 + M ^ 2)) atTop (𝓝 0) := by
      have h0' : Tendsto (fun n ↦ (1 - θ (n + 1)) * (Γ n - Γ (n + 1))) atTop (𝓝 0) :=
        squeeze_zero_norm (a := fun n ↦ |Γ n - Γ (n + 1)|)
          (fun n ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hθ (n + 1)).2.le)]
            exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hθ (n + 1)).1]))
          (by simpa using hdiff0.abs)
      simpa using (hdiff1.add h0').add hβ_term
    have hdiss_le : ∀ n,
        c_w * ‖w (n + 1) - y (n + 1)‖ ^ 2 + c_x * ‖x (n + 1) - x n‖ ^ 2 ≤
          (Γ (n + 1) - Γ (n + 2)) + (1 - θ (n + 1)) * (Γ n - Γ (n + 1)) +
            β (n + 1) * (‖z‖ ^ 2 + M ^ 2) := fun n ↦ by
      have h312 := caseI_bound312 hA hγ hB hδ hθ_prod hα_lo hα hβ_pos hαβ hτ hε x₀ x₁ hz n
      dsimp only at h312
      have hθ0 : 0 ≤ θ (n + 1) := (hθ (n + 1)).1.le
      have h1m : 0 ≤ 1 - θ (n + 1) := sub_nonneg.mpr (hθ (n + 1)).2.le
      have hconv_le : θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * Γ n ≤ M ^ 2 := by
        have h1 : Γ (n + 1) ≤ M ^ 2 := by nlinarith [hx_sub_le (n + 1), norm_nonneg (x (n + 1) - z)]
        have h0 : Γ n ≤ M ^ 2 := by nlinarith [hx_sub_le n, norm_nonneg (x n - z)]
        nlinarith
      have hβ_mul : 0 ≤ β (n + 1) * (θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * Γ n) := by
        have := hβ0 (n + 1); positivity
      have hβ_up : β (n + 1) * (θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * Γ n) ≤
          β (n + 1) * M ^ 2 :=
        mul_le_mul_of_nonneg_left hconv_le (hβ0 (n + 1))
      have hident : θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * Γ n - Γ (n + 2) =
          (Γ (n + 1) - Γ (n + 2)) + (1 - θ (n + 1)) * (Γ n - Γ (n + 1)) := by ring
      linarith
    have hwy_sq : Tendsto (fun n ↦ ‖w (n + 1) - y (n + 1)‖ ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n ↦ c_w * ‖w (n + 1) - y (n + 1)‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ by positivity)
          (fun n ↦ by have : 0 ≤ c_x * ‖x (n + 1) - x n‖ ^ 2 := by positivity
                      linarith [hdiss_le n])
          hdiff_sum
      simpa only [inv_mul_cancel_left₀ hcw_pos.ne', mul_zero] using hsq.const_mul c_w⁻¹
    have hxx_sq : Tendsto (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n ↦ c_x * ‖x (n + 1) - x n‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ by positivity)
          (fun n ↦ by have : 0 ≤ c_w * ‖w (n + 1) - y (n + 1)‖ ^ 2 := by positivity
                      linarith [hdiss_le n])
          hdiff_sum
      simpa only [inv_mul_cancel_left₀ hcx_pos.ne', mul_zero] using hsq.const_mul c_x⁻¹
    have hwz : Tendsto (fun n ↦ ‖w (n + 1) - y (n + 1)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hwy_sq
    have hxx : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hxx_sq
    have hwx : Tendsto (fun n ↦ ‖w (n + 1) - x (n + 1)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hxx
      have hrew : w (n + 1) - x (n + 1) = (θ (n + 1) - 1) • (x (n + 1) - x n) := by
        dsimp only [w, alg2W_succ]; module
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [(hθ (n + 1)).2]),
        neg_sub]
      have h1m : 1 - θ (n + 1) ≤ 1 := by linarith [(hθ (n + 1)).1]
      nlinarith [norm_nonneg (x (n + 1) - x n)]
    let b : ℕ → ℝ := fun n ↦
      2 * ⟪α (n + 1) • (y (n + 1) - w (n + 1)) - z, x (n + 2) - z⟫_ℝ
    have hb_ls : limsup b atTop ≤ 0 := by
      have hls := limsup_alg2_rhs_le_zero hA hγ hB hΩ hθ_icc hα0 hβ0 hαβ1 hβ_lim hτ hε x₀ x₁
        (idx := id) tendsto_id hwz hwx
      dsimp only at hls
      exact hls
    have hcob_b : IsBoundedUnder (· ≤ ·) atTop b :=
      isBoundedUnder_of_eventually_le (a := 2 * ((2 * M + ‖z‖) * M))
        (Eventually.of_forall fun n ↦ caseI_b_bound hA hγ hB hθ_icc hα_lo hα_hi hα hβ_pos hαβ
          hτ hε x₀ x₁ hz n)
    obtain ⟨Nb, hNb⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (hb_ls.trans_lt (half_pos hL_pos)) hcob_b)
    let N₁ : ℕ := max N₀ Nb
    have hΨ_ge_L : ∀ n ≥ N₁, L ≤ Ψ n := fun n hn ↦ by
      have : ∃ k, n = k + N₀ := ⟨n - N₀, by omega⟩
      obtain ⟨k, rfl⟩ := this
      exact ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩ k
    have hΨ_two_step : ∀ n ≥ N₁, Ψ (n + 2) + (α_lo * δ * (L / 2)) * β (n + 1) ≤ Ψ n :=
      two_step_descent hα_lo ((hα 0).1.trans ((hα 0).2.trans hα_hi.le))
        hδ ((hθ_ge_δ 0).trans (hθ 0).2.le) hL_pos
        (fun _ ↦ rfl) (fun n hn ↦ hN₀ n (by omega)) hΨ_ge_L
        (fun k ↦ (hθ k).1.le) (fun k ↦ (hθ k).2.le) hθ_ge_δ
        hβ0 (fun k ↦ by linarith [(hα k).1, hαβ k])
        (fun n hn ↦ by
          have hb1 : b n < L / 2 := hNb n (by omega)
          have h3 := caseI_bound313 hA hγ hB hδ hθ_prod hα_lo hα_hi hα hβ_pos hαβ
            hτ_open x₀ x₁ hz n
          change Γ (n + 2) ≤ (1 - β (n + 1)) * (θ (n + 1) * Γ (n + 1) + (1 - θ (n + 1)) * Γ n) +
            β (n + 1) * b n at h3
          have hmul : β (n + 1) * b n ≤ β (n + 1) * (L / 2) :=
            mul_le_mul_of_nonneg_left hb1.le (hβ0 (n + 1))
          linarith)
    exact two_step_telescope_not_summable (Ψ := Ψ) (by positivity)
      (fun _ ↦ le_max_of_le_left (sq_nonneg _)) hβ0 hβ_nsum hΨ_two_step

private lemma caseI_tendsto_zero_of_not_antitone {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε δ α_lo α_hi : ℝ} (hγ : 0 < γ)
    {B : H → H} (hB : IsCocoercive γ B) (hΩ : (nullPointSet A B).Nonempty)
    {θ α β τ : ℕ → ℝ} (hθ : ∀ n, θ n ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hθ_prod : ∀ n, δ ≤ θ n * (1 - θ n))
    (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1)
    (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0))
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε) (x₀ x₁ : H)
    (hnd : ∀ N : ℕ, ∃ m ≥ N,
      max (‖alg2Seq A B θ α β τ x₀ x₁ (m + 1) - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2)
          (‖alg2Seq A B θ α β τ x₀ x₁ m - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2) <
      max (‖alg2Seq A B θ α β τ x₀ x₁ (m + 2) - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2)
        (‖alg2Seq A B θ α β τ x₀ x₁ (m + 1) - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2)) :
    Tendsto (fun n ↦
      max (‖alg2Seq A B θ α β τ x₀ x₁ (n + 1) - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2)
          (‖alg2Seq A B θ α β τ x₀ x₁ n - Metric.nearestPointProj (nullPointSet A B) 0‖ ^ 2))
      atTop (𝓝 0) := by
  have hΩ_closed : IsClosed (nullPointSet A B) := isClosed_nullPointSet hA hγ hB
  have hΩ_conv : Convex ℝ (nullPointSet A B) := convex_nullPointSet hA hγ hB
  set z := Metric.nearestPointProj (nullPointSet A B) 0
  have hz : z ∈ nullPointSet A B :=
    nearestPointProj_mem_of_closed_convex hΩ hΩ_closed hΩ_conv 0
  set x := alg2Seq A B θ α β τ x₀ x₁
  set w := alg2W A B θ α β τ x₀ x₁
  set y := alg2Z A B θ α β τ x₀ x₁
  have hθ_icc : ∀ n, θ n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨(hθ n).1.le, (hθ n).2.le⟩
  have hα0 : ∀ n, 0 ≤ α n := fun n ↦ hα_lo.le.trans (hα n).1
  have hβ0 : ∀ n, 0 ≤ β n := fun n ↦ (hβ_pos n).le
  have hαβ1 : ∀ n, α n + β n ≤ 1 := fun n ↦ (hαβ n).le
  have hτ_open : ∀ n, τ n ∈ Set.Ioo (0 : ℝ) (2 * γ) := fun n ↦
    ⟨hε.trans (hτ n).1, by linarith [(hτ n).2]⟩
  set M : ℝ := max (max ‖x₀ - z‖ ‖x₁ - z‖) ‖z‖
  have hx_sub_le : ∀ n, ‖x n - z‖ ≤ M :=
    alg2Seq_norm_sub_le_max hA hγ hB hθ_icc hα0 hβ0 hαβ1 hτ hε x₀ x₁ hz
  set Γ : ℕ → ℝ := fun n ↦ ‖x n - z‖ ^ 2
  set Ψ : ℕ → ℝ := fun n ↦ max (Γ (n + 1)) (Γ n)
  let σ : ℕ → ℕ := maingeIndex Ψ
  have hσ_top : Tendsto σ atTop atTop := maingeIndex_tendsto_atTop hnd
  obtain ⟨n₀, hn₀⟩ := maingeIndex_bounds hnd
  obtain ⟨n₁, hn₁⟩ := tendsto_atTop_atTop.mp hσ_top 1
  have hσ_step : ∀ n ≥ max n₀ n₁,
      Ψ (σ n) < Ψ (σ n + 1) ∧ Ψ n ≤ Ψ (σ n + 1) := fun n hn ↦
    hn₀ n (le_of_max_le_left hn)
  let idx : ℕ → ℕ := σ
  have hidx_top : Tendsto idx atTop atTop := hσ_top
  have hΓ_ascent : ∀ n ≥ max n₀ n₁,
      Γ (idx n + 1) < Γ (idx n + 2) ∧ Γ (idx n) < Γ (idx n + 2) ∧
        Ψ (σ n + 1) = Γ (idx n + 2) := fun n hn ↦ by
    have hlt : max (Γ (idx n + 1)) (Γ (idx n)) <
        max (Γ (idx n + 2)) (Γ (idx n + 1)) := (hσ_step n hn).1
    have h1 : Γ (idx n + 1) < max (Γ (idx n + 2)) (Γ (idx n + 1)) :=
      lt_of_le_of_lt (le_max_left _ _) hlt
    have h0 : Γ (idx n) < max (Γ (idx n + 2)) (Γ (idx n + 1)) :=
      lt_of_le_of_lt (le_max_right _ _) hlt
    have hmax : max (Γ (idx n + 2)) (Γ (idx n + 1)) = Γ (idx n + 2) := by
      rcases le_total (Γ (idx n + 2)) (Γ (idx n + 1)) with hle | hge
      · rw [max_eq_right hle] at h1; exact (lt_irrefl _ h1).elim
      · exact max_eq_left hge
    rw [hmax] at h1 h0
    exact ⟨h1, h0, hmax⟩
  set c_w : ℝ := α_lo * (ε / (2 * γ))
  have hcw_pos : 0 < c_w := by positivity
  set c_x : ℝ := α_lo * δ
  have hcx_pos : 0 < c_x := by positivity
  have hdiss_σ_lim : Tendsto (fun n ↦
      c_w * ‖w (idx n + 1) - y (idx n + 1)‖ ^ 2 + c_x * ‖x (idx n + 1) - x (idx n)‖ ^ 2)
      atTop (𝓝 0) := by
    have hβ_idx : Tendsto (fun n ↦ β (idx n + 1) * ‖z‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hβ_lim.comp (tendsto_add_atTop_nat 1)).comp hidx_top).mul_const (‖z‖ ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
      (eventually_atTop.mpr ⟨max n₀ n₁, fun n hn ↦ ?_⟩) hβ_idx
    obtain ⟨h1, h0, _⟩ := hΓ_ascent n hn
    have h312 := caseI_bound312 hA hγ hB hδ hθ_prod hα_lo hα hβ_pos hαβ hτ hε x₀ x₁ hz (idx n)
    dsimp only at h312
    have hθ0 : 0 ≤ θ (idx n + 1) := (hθ (idx n + 1)).1.le
    have h1m : 0 ≤ 1 - θ (idx n + 1) := sub_nonneg.mpr (hθ (idx n + 1)).2.le
    have h1mβ : 0 ≤ 1 - β (idx n + 1) := by linarith [hα0 (idx n + 1), hαβ1 (idx n + 1)]
    have hconv : θ (idx n + 1) * Γ (idx n + 1) + (1 - θ (idx n + 1)) * Γ (idx n) ≤
        Γ (idx n + 2) := by nlinarith
    have hβΓ : 0 ≤ β (idx n + 1) * Γ (idx n + 2) :=
      mul_nonneg (hβ0 (idx n + 1)) (sq_nonneg _)
    nlinarith
  have hwy_σ_sq : Tendsto (fun n ↦ ‖w (idx n + 1) - y (idx n + 1)‖ ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ c_w * ‖w (idx n + 1) - y (idx n + 1)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity)
        (fun n ↦ by have : 0 ≤ c_x * ‖x (idx n + 1) - x (idx n)‖ ^ 2 := by positivity
                    linarith)
        hdiss_σ_lim
    simpa only [inv_mul_cancel_left₀ hcw_pos.ne', mul_zero] using hsq.const_mul c_w⁻¹
  have hxx_σ_sq : Tendsto (fun n ↦ ‖x (idx n + 1) - x (idx n)‖ ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ c_x * ‖x (idx n + 1) - x (idx n)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity)
        (fun n ↦ by have : 0 ≤ c_w * ‖w (idx n + 1) - y (idx n + 1)‖ ^ 2 := by positivity
                    linarith)
        hdiss_σ_lim
    simpa only [inv_mul_cancel_left₀ hcx_pos.ne', mul_zero] using hsq.const_mul c_x⁻¹
  have hwz_σ : Tendsto (fun n ↦ ‖w (idx n + 1) - y (idx n + 1)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hwy_σ_sq
  have hxx_σ : Tendsto (fun n ↦ ‖x (idx n + 1) - x (idx n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hxx_σ_sq
  have hwx_σ : Tendsto (fun n ↦ ‖w (idx n + 1) - x (idx n + 1)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hxx_σ
    have hrew : w (idx n + 1) - x (idx n + 1) =
        (θ (idx n + 1) - 1) • (x (idx n + 1) - x (idx n)) := by
      dsimp only [w, alg2W_succ]; module
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [(hθ (idx n + 1)).2]),
      neg_sub]
    have h1m : 1 - θ (idx n + 1) ≤ 1 := by linarith [(hθ (idx n + 1)).1]
    nlinarith [norm_nonneg (x (idx n + 1) - x (idx n))]
  let b : ℕ → ℝ := fun n ↦
    2 * ⟪α (n + 1) • (y (n + 1) - w (n + 1)) - z, x (n + 2) - z⟫_ℝ
  have hb_σ_ls : limsup (fun n ↦ b (idx n)) atTop ≤ 0 := by
    have hls := limsup_alg2_rhs_le_zero hA hγ hB hΩ hθ_icc hα0 hβ0 hαβ1 hβ_lim hτ hε x₀ x₁
      hidx_top hwz_σ hwx_σ
    dsimp only at hls
    exact hls
  have hΨ_σ_le : ∀ n ≥ max n₀ n₁, Ψ (σ n + 1) ≤ b (idx n) := fun n hn ↦ by
    obtain ⟨h1, h0, hmax⟩ := hΓ_ascent n hn
    rw [hmax]
    have h313 := caseI_bound313 hA hγ hB hδ hθ_prod hα_lo hα_hi hα hβ_pos hαβ hτ_open x₀ x₁ hz
      (idx n)
    dsimp only at h313
    have hθ0 : 0 ≤ θ (idx n + 1) := (hθ (idx n + 1)).1.le
    have h1m : 0 ≤ 1 - θ (idx n + 1) := sub_nonneg.mpr (hθ (idx n + 1)).2.le
    have h1mβ : 0 ≤ 1 - β (idx n + 1) := by linarith [hα0 (idx n + 1), hαβ1 (idx n + 1)]
    have hconv : θ (idx n + 1) * Γ (idx n + 1) + (1 - θ (idx n + 1)) * Γ (idx n) ≤
        Γ (idx n + 2) := by nlinarith
    have hβ_p : 0 < β (idx n + 1) := hβ_pos (idx n + 1)
    have hmul : β (idx n + 1) * Γ (idx n + 2) ≤ β (idx n + 1) * b (idx n) := by nlinarith
    exact le_of_mul_le_mul_left hmul hβ_p
  have hcob_Ψ : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ Ψ (σ n + 1)) :=
    isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      (Eventually.of_forall fun _ ↦ by positivity)
  have hbdd_b : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ b (idx n)) :=
    isBoundedUnder_of_eventually_le (a := 2 * ((2 * M + ‖z‖) * M))
      (Eventually.of_forall fun n ↦ caseI_b_bound hA hγ hB hθ_icc hα_lo hα_hi hα hβ_pos hαβ
        hτ hε x₀ x₁ hz (idx n))
  have hls_Ψσ : limsup (fun n ↦ Ψ (σ n + 1)) atTop ≤ 0 :=
    (limsup_le_limsup (eventually_atTop.mpr ⟨max n₀ n₁, hΨ_σ_le⟩) hcob_Ψ hbdd_b).trans hb_σ_ls
  have hbdd_Ψσ : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ Ψ (σ n + 1)) :=
    isBoundedUnder_of_eventually_le (a := M ^ 2) (Eventually.of_forall fun n ↦ by
      have hM0 : 0 ≤ M := (norm_nonneg z).trans (le_max_right _ _)
      have h1 : Γ (σ n + 2) ≤ M ^ 2 := by
        have := hx_sub_le (σ n + 2)
        dsimp only [Γ]; nlinarith [norm_nonneg (x (σ n + 2) - z)]
      have h2 : Γ (σ n + 1) ≤ M ^ 2 := by
        have := hx_sub_le (σ n + 1)
        dsimp only [Γ]; nlinarith [norm_nonneg (x (σ n + 1) - z)]
      exact max_le h1 h2)
  have hΨσ_lim : Tendsto (fun n ↦ Ψ (σ n + 1)) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le hbdd_Ψσ.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦ by positivity))
      hls_Ψσ hbdd_Ψσ
      (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ ↦ by positivity))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
    (eventually_atTop.mpr ⟨max n₀ n₁, fun n hn ↦ (hσ_step n hn).2⟩) hΨσ_lim

/-- **Theorem 3.6, Case (I)** (`\label{Theorem3.6}`, `θ_n ∈ (0, 1)`): if `A` is maximally monotone,
`B` is `γ`-cocoercive (`0 < γ`), `Ω = nullPointSet A B` is nonempty, `θ_n ∈ (0, 1)` with
`0 < δ ≤ θ_n (1 - θ_n)`, `0 < α_lo ≤ α_n ≤ α_hi < 1`, `0 < β_n`, `α_n + β_n < 1`, `β_n → 0`,
`∑ β_n = ∞`, and `τ_n ∈ (ε, 2γ - ε)` (`0 < ε`), then Algorithm 3.2 converges in norm to
`z = Metric.nearestPointProj Ω 0`. -/
theorem alg2Seq_tendsto_caseI {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε δ α_lo α_hi : ℝ} (hγ : 0 < γ)
    {B : H → H} (hB : IsCocoercive γ B) (hΩ : (nullPointSet A B).Nonempty)
    {θ α β τ : ℕ → ℝ} (hθ : ∀ n, θ n ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : 0 < δ) (hθ_prod : ∀ n, δ ≤ θ n * (1 - θ n))
    (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1)
    (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε) (x₀ x₁ : H) :
    Tendsto (alg2Seq A B θ α β τ x₀ x₁) atTop
      (𝓝 (Metric.nearestPointProj (nullPointSet A B) 0)) := by
  set z := Metric.nearestPointProj (nullPointSet A B) 0
  set x := alg2Seq A B θ α β τ x₀ x₁
  set Γ : ℕ → ℝ := fun n ↦ ‖x n - z‖ ^ 2
  set Ψ : ℕ → ℝ := fun n ↦ max (Γ (n + 1)) (Γ n)
  have hΨ_lim_zero : Tendsto Ψ atTop (𝓝 0) := by
    by_cases hmono : ∃ N₀ : ℕ, ∀ n ≥ N₀, Ψ (n + 1) ≤ Ψ n
    · obtain ⟨N₀, hN₀⟩ := hmono
      exact caseI_tendsto_zero_of_antitone hA hγ hB hΩ hθ hδ hθ_prod hα_lo hα_hi hα
        hβ_pos hαβ hβ_lim hβ_nsum hτ hε x₀ x₁ hN₀
    · push Not at hmono
      exact caseI_tendsto_zero_of_not_antitone hA hγ hB hΩ hθ hδ hθ_prod hα_lo hα_hi hα
        hβ_pos hαβ hβ_lim hτ hε x₀ x₁ hmono
  have hΓ_lim_zero : Tendsto Γ atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ le_max_right (Γ (n + 1)) (Γ n)) hΨ_lim_zero
  have hnorm_lim : Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Γ, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hΓ_lim_zero
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- **Theorem 3.6** (`\label{Theorem3.6}`, unified statement across Cases I, II, and III): under
conditions `C1–C2`, `τ_n ∈ (ε, 2γ - ε)`, `0 < α_lo ≤ α_n ≤ α_hi < 1`, `0 < β_n`, `α_n + β_n < 1`,
`β_n → 0`, `∑ β_n = ∞`, and any of the three inertial regimes for `{θ_n}` (with both parity
subseries of `{β_n}` diverging in Case II), Algorithm 3.2 converges strongly to
`z = Metric.nearestPointProj (nullPointSet A B) 0`. -/
theorem alg2Seq_tendsto_nearestPointProj {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε α_lo α_hi : ℝ} (hγ : 0 < γ)
    {B : H → H} (hB : IsCocoercive γ B) (hΩ : (nullPointSet A B).Nonempty)
    {θ α β τ : ℕ → ℝ}
    (hθ_cases :
      (∃ δ > 0, (∀ n, θ n ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ n, δ ≤ θ n * (1 - θ n)) ∨
      ((∀ n, θ n = 0) ∧ ¬ Summable (fun k ↦ β (2 * k + 1)) ∧
        ¬ Summable (fun k ↦ β (2 * k + 2))) ∨
      (∀ n, θ n = 1))
    (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1)
    (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε) (x₀ x₁ : H) :
    Tendsto (alg2Seq A B θ α β τ x₀ x₁) atTop
      (𝓝 (Metric.nearestPointProj (nullPointSet A B) 0)) := by
  rcases hθ_cases with ⟨δ, hδ, hθ, hθ_prod⟩ | ⟨hθ0, hodd, heven⟩ | hθ1
  · exact alg2Seq_tendsto_caseI hA hγ hB hΩ hθ hδ hθ_prod hα_lo hα_hi hα hβ_pos hαβ
      hβ_lim hβ_nsum hτ hε x₀ x₁
  · have hθ_eq : θ = fun _ ↦ 0 := funext hθ0
    rw [hθ_eq]
    exact alg2Seq_tendsto_caseII hA hγ hB hΩ hα_lo hα_hi hα hβ_pos hαβ hβ_lim
      hodd heven hτ hε x₀ x₁
  · have hθ_eq : θ = fun _ ↦ 1 := funext hθ1
    rw [hθ_eq]
    exact alg2Seq_tendsto_caseIII hA hγ hB hΩ hα_lo hα_hi hα hβ_pos hαβ hβ_lim
      hβ_nsum hτ hε x₀ x₁

end Theorem36CaseI

end Papers.arxiv_2109_09082
