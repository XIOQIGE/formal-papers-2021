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

public import Papers.arxiv_2109_09082.StrongConvergence
public import Mathlib.Analysis.PSeries

import PaperLib.Optimization.MonotoneOperator.SumTheorem

/-!
# Strong Convergence for Theorem 3.6: Cases (II) and (III)

Formalization of Cases (III) (`θ_n ≡ 1`) and (II) (`θ_n ≡ 0`) of Theorem 3.6 (`\label{Theorem3.6}`)
for the Halpern-type inertial-like method (Algorithm 3.2), together with a counterexample showing
that Case (II) requires divergence of `∑ β_n` on both even and odd index subsequences.

## Main declarations

- `Papers.«arxiv-2109.09082».alg2Seq_tendsto_caseIII`: Theorem 3.6, Case (III) (`θ_n ≡ 1`).
- `Papers.«arxiv-2109.09082».alg2Seq_tendsto_caseII`: sharp repaired Theorem 3.6, Case (II)
  (`θ_n ≡ 0`).
- `Papers.«arxiv-2109.09082».alg2Seq_tendsto_caseII_of_antitone`: Case (II) for antitone `{β_n}`.
- `Papers.«arxiv-2109.09082».theorem3_6_caseII_counterexample`: counterexample to Case (II) when
  `∑ β_n = ∞` holds only on odd indices.

## Source correspondence

- `the_inertial_like_method_for_null_point_problems.tex`
  (`arXiv:2109.09082`, Section 3.3, `\label{Theorem3.6}`, lines 803–935):
  - Case (III) (lines 899–935): `alg2Seq_tendsto_caseIII`.
  - Case (II) (lines 803–897): `alg2Seq_tendsto_caseII`, `alg2Seq_tendsto_caseII_of_antitone`.

## Formalization notes

- **Theorem 3.6, Case (II) (`\label{Theorem3.6}`, lines 572–575 & 803–897)**: When `θ_n ≡ 0`,
  `w_n = x_{n-1}`, decoupling even iterates `{x_{2k}}` (using `{β_{2k+1}}`) from odd iterates
  `{x_{2k+1}}` (using `{β_{2k+2}}`). On `H = ℝ` with `A = N_ℝ`, `B = 0`, `γ = 1`, `τ_n = 1`,
  `θ_n = 0`, `α_n = 1/2`, `β_{2k+1} = 1/(2k+3)`, `β_{2k+2} = (1/2)^{2k+4}` (with `β_0 = 1/4`),
  `x_0 = 0`, `x_1 = 1`, all hypotheses hold (`∑ β_n = ∞`, `Ω = ℝ`, `z = P_ℝ(0) = 0`), yet
  `x_{2k} = 0` while `x_{2k+1} ≥ 1/2`. Requiring both `¬ Summable (fun k ↦ β (2 * k + 1))` and
  `¬ Summable (fun k ↦ β (2 * k + 2))` (automatic when `β` is antitone) repairs Case (II).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2109_09082

section Theorem36CaseIII

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 3.6, Case (III)** (`\label{Theorem3.6}`, `θ_n ≡ 1`): if `A` is maximally monotone,
`B` is `γ`-cocoercive (`0 < γ`), `Ω = nullPointSet A B` is nonempty, `0 < α_lo ≤ α_n ≤ α_hi < 1`,
`0 < β_n`, `α_n + β_n < 1`, `β_n → 0`, `∑ β_n = ∞`, and `τ_n ∈ (ε, 2γ - ε)` (`0 < ε`), then
Algorithm 3.2 with `θ_n ≡ 1` converges in norm to `z = Metric.nearestPointProj Ω 0`. -/
theorem alg2Seq_tendsto_caseIII {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε α_lo α_hi : ℝ} (hγ : 0 < γ)
    {B : H → H} (hB : IsCocoercive γ B) (hΩ : (nullPointSet A B).Nonempty)
    {α β τ : ℕ → ℝ} (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1)
    (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε) (x₀ x₁ : H) :
    Tendsto (alg2Seq A B (fun _ ↦ 1) α β τ x₀ x₁) atTop
      (𝓝 (Metric.nearestPointProj (nullPointSet A B) 0)) := by
  have hΩ_closed : IsClosed (nullPointSet A B) := isClosed_nullPointSet hA hγ hB
  have hΩ_conv : Convex ℝ (nullPointSet A B) := convex_nullPointSet hA hγ hB
  set z := Metric.nearestPointProj (nullPointSet A B) 0
  have hz : z ∈ nullPointSet A B :=
    nearestPointProj_mem_of_closed_convex hΩ hΩ_closed hΩ_conv 0
  set x := alg2Seq A B (fun _ ↦ 1) α β τ x₀ x₁
  set w := alg2W A B (fun _ ↦ 1) α β τ x₀ x₁
  set y := alg2Z A B (fun _ ↦ 1) α β τ x₀ x₁
  have hw_eq : ∀ n, w (n + 1) = x (n + 1) := fun n ↦ by
    dsimp only [w, alg2W_succ]; module
  have hw_eq_raw : ∀ n, alg2W A B (fun _ ↦ 1) α β τ x₀ x₁ (n + 1) =
      alg2Seq A B (fun _ ↦ 1) α β τ x₀ x₁ (n + 1) := hw_eq
  change ∀ n, w (n + 1) = x (n + 1) at hw_eq
  have hθ01 : ∀ _n : ℕ, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hα0 : ∀ n, 0 ≤ α n := fun n ↦ hα_lo.le.trans (hα n).1
  have hβ0 : ∀ n, 0 ≤ β n := fun n ↦ (hβ_pos n).le
  have hαβ1 : ∀ n, α n + β n ≤ 1 := fun n ↦ (hαβ n).le
  have hτ_pos : ∀ n, 0 < τ n := fun n ↦ hε.trans (hτ n).1
  have hτ_open : ∀ n, τ n ∈ Set.Ioo (0 : ℝ) (2 * γ) := fun n ↦
    ⟨hτ_pos n, by linarith [(hτ n).2]⟩
  set M : ℝ := max (max ‖x₀ - z‖ ‖x₁ - z‖) ‖z‖
  have hx_sub_le : ∀ n, ‖x n - z‖ ≤ M :=
    alg2Seq_norm_sub_le_max hA hγ hB hθ01 hα0 hβ0 hαβ1 hτ hε x₀ x₁ hz
  set Γ : ℕ → ℝ := fun n ↦ ‖x n - z‖ ^ 2
  set c_diss : ℝ := α_lo * (ε / (2 * γ))
  have hc_pos : 0 < c_diss := by positivity
  have hbound312 : ∀ n, Γ (n + 2) ≤ (1 - β (n + 1)) * Γ (n + 1) + β (n + 1) * ‖z‖ ^ 2 -
      c_diss * ‖x (n + 1) - y (n + 1)‖ ^ 2 := fun n ↦ by
    have hstep := alg2Seq_one_step_norm_sq_bound hA hγ hB (θ := fun _ ↦ 1) hα0 hβ0 hαβ1
      hτ_pos x₀ x₁ hz n
    rw [hw_eq_raw n] at hstep
    have h2 : 0 ≤ 2 * γ * τ (n + 1) * α (n + 1) *
        ‖B (x (n + 1)) - B z - (2 * γ)⁻¹ • (x (n + 1) - y (n + 1))‖ ^ 2 := by
      have := hτ_pos (n + 1); have := hα0 (n + 1); positivity
    have hcoef_ge : c_diss ≤ α (n + 1) * (2 - τ (n + 1) / (2 * γ) - α (n + 1) - β (n + 1)) := by
      have h1 : ε / (2 * γ) ≤ 2 - τ (n + 1) / (2 * γ) - α (n + 1) - β (n + 1) := by
        have hrem : 0 ≤ 1 - α (n + 1) - β (n + 1) := by linarith [hαβ n.succ]
        have hτ_part : ε / (2 * γ) ≤ 1 - τ (n + 1) / (2 * γ) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]; linarith [(hτ (n + 1)).2]
        linarith
      calc c_diss = α_lo * (ε / (2 * γ)) := rfl
        _ ≤ α (n + 1) * (ε / (2 * γ)) :=
            mul_le_mul_of_nonneg_right (hα (n + 1)).1 (by positivity)
        _ ≤ α (n + 1) * (2 - τ (n + 1) / (2 * γ) - α (n + 1) - β (n + 1)) :=
            mul_le_mul_of_nonneg_left h1 (hα0 (n + 1))
    have hmul : c_diss * ‖x (n + 1) - y (n + 1)‖ ^ 2 ≤
        α (n + 1) * (2 - τ (n + 1) / (2 * γ) - α (n + 1) - β (n + 1)) *
          ‖x (n + 1) - y (n + 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef_ge (sq_nonneg _)
    change Γ (n + 2) ≤ (1 - β (n + 1)) * (1 * Γ (n + 1) + (1 - 1) * Γ n -
        1 * (1 - 1) * ‖x (n + 1) - x n‖ ^ 2) + β (n + 1) * ‖z‖ ^ 2 +
      α (n + 1) * (τ (n + 1) / (2 * γ) - 2 + α (n + 1) + β (n + 1)) *
        ‖x (n + 1) - y (n + 1)‖ ^ 2 -
      2 * γ * τ (n + 1) * α (n + 1) *
        ‖B (x (n + 1)) - B z - (2 * γ)⁻¹ • (x (n + 1) - y (n + 1))‖ ^ 2 at hstep
    linarith
  let b : ℕ → ℝ := fun n ↦
    2 * ⟪α (n + 1) • (y (n + 1) - x (n + 1)) - z, x (n + 2) - z⟫_ℝ
  have hbound313 : ∀ n, Γ (n + 2) ≤ (1 - β (n + 1)) * Γ (n + 1) + β (n + 1) * b n := fun n ↦ by
    have hstep := alg2Seq_one_step_inner_bound hA hγ hB (θ := fun _ ↦ 1) hα0 hβ0 hαβ1
      hτ_open x₀ x₁ hz n
    rw [hw_eq_raw n] at hstep
    have h1mα : 0 ≤ 1 - α (n + 1) := by linarith [(hα (n + 1)).2, hα_hi]
    have hdrop : 0 ≤ α (n + 1) * (1 - α (n + 1)) * (1 - β (n + 1)) ^ 2 *
        ‖y (n + 1) - x (n + 1)‖ ^ 2 := by
      have := hα0 (n + 1); positivity
    dsimp only [b, x, y, Γ] at hstep ⊢
    linarith
  have hΓ_lim_zero : Tendsto Γ atTop (𝓝 0) := by
    by_cases hmono : ∃ N₀ : ℕ, ∀ n ≥ N₀, Γ (n + 1) ≤ Γ n
    · obtain ⟨N₀, hN₀⟩ := hmono
      have hanti : Antitone (fun k ↦ Γ (k + N₀)) :=
        antitone_nat_of_succ_le fun k ↦ by
          have := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
          rwa [show k + 1 + N₀ = k + N₀ + 1 by omega]
      have hΓ_conv : Tendsto Γ atTop (𝓝 (⨅ k, Γ (k + N₀))) := by
        rw [← tendsto_add_atTop_iff_nat N₀]
        exact tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
      have hdiff : Tendsto (fun n ↦ Γ (n + 1) - Γ (n + 2)) atTop (𝓝 0) := by
        simpa using (hΓ_conv.comp (tendsto_add_atTop_nat 1)).sub
          (hΓ_conv.comp (tendsto_add_atTop_nat 2))
      have hβz : Tendsto (fun n ↦ β (n + 1) * ‖z‖ ^ 2) atTop (𝓝 0) := by
        simpa using (hβ_lim.comp (tendsto_add_atTop_nat 1)).mul_const (‖z‖ ^ 2)
      have hxy_sq : Tendsto (fun n ↦ ‖x (n + 1) - y (n + 1)‖ ^ 2) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n ↦ c_diss * ‖x (n + 1) - y (n + 1)‖ ^ 2) atTop (𝓝 0) :=
          squeeze_zero (g := fun n ↦ (Γ (n + 1) - Γ (n + 2)) + β (n + 1) * ‖z‖ ^ 2)
            (fun _ ↦ by positivity)
            (fun n ↦ by
              have hβΓ : 0 ≤ β (n + 1) * Γ (n + 1) := mul_nonneg (hβ0 _) (sq_nonneg _)
              linarith [hbound312 n])
            (by simpa using hdiff.add hβz)
        simpa only [inv_mul_cancel_left₀ hc_pos.ne', mul_zero] using hsq.const_mul c_diss⁻¹
      have hxy : Tendsto (fun n ↦ ‖x (n + 1) - y (n + 1)‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hxy_sq
      have hwz : Tendsto (fun n ↦ ‖w (n + 1) - y (n + 1)‖) atTop (𝓝 0) := by
        simpa only [hw_eq] using hxy
      have hwx : Tendsto (fun n ↦ ‖w (n + 1) - x (n + 1)‖) atTop (𝓝 0) := by
        simp [hw_eq]
      have hb_ls : limsup b atTop ≤ 0 := by
        have hls := limsup_alg2_rhs_le_zero hA hγ hB hΩ hθ01 hα0 hβ0 hαβ1 hβ_lim hτ hε x₀ x₁
          (idx := id) tendsto_id hwz hwx
        dsimp only [b, x, y, z, id] at hls ⊢
        simpa only [hw_eq_raw] using hls
      have hb_bdd : IsBoundedUnder (· ≤ ·) atTop b := by
        refine isBoundedUnder_of_eventually_le (a := 2 * ((2 * M + ‖z‖) * M))
          (Eventually.of_forall fun n ↦ ?_)
        have hM0 : 0 ≤ M := (norm_nonneg z).trans (le_max_right _ _)
        have hα1 : α (n + 1) ≤ 1 := (hα (n + 1)).2.trans hα_hi.le
        have hbd : ‖α (n + 1) • (y (n + 1) - x (n + 1)) - z‖ ≤ 2 * M + ‖z‖ := by
          have hyx_le : ‖y (n + 1) - x (n + 1)‖ ≤ 2 * M := by
            have hy_le : ‖y (n + 1) - z‖ ≤ M := by
              have hstep := resolvent_sub_smul_norm_sq_le hA hγ hB (hτ_pos (n + 1)) hz (w (n + 1))
              dsimp only at hstep
              have hy_eq : y (n + 1) = MonotoneOperator.resolvent A (τ (n + 1))
                  (w (n + 1) - τ (n + 1) • B (w (n + 1))) := rfl
              rw [← hy_eq, hw_eq n] at hstep
              have h2 : 0 ≤ 2 * γ * τ (n + 1) *
                  ‖B (x (n + 1)) - B z - (2 * γ)⁻¹ • (x (n + 1) - y (n + 1))‖ ^ 2 := by
                have := hτ_pos (n + 1); positivity
              have h3 : τ (n + 1) / (2 * γ) - 1 ≤ 0 := by
                rw [sub_nonpos, div_le_one (by positivity)]; linarith [(hτ (n + 1)).2]
              have h4 : (τ (n + 1) / (2 * γ) - 1) * ‖x (n + 1) - y (n + 1)‖ ^ 2 ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg h3 (sq_nonneg _)
              have hsq : ‖y (n + 1) - z‖ ^ 2 ≤ M ^ 2 := by
                have : ‖x (n + 1) - z‖ ^ 2 ≤ M ^ 2 := by
                  nlinarith [hx_sub_le (n + 1), norm_nonneg (x (n + 1) - z)]
                linarith
              nlinarith [norm_nonneg (y (n + 1) - z), hM0]
            calc ‖y (n + 1) - x (n + 1)‖ = ‖(y (n + 1) - z) - (x (n + 1) - z)‖ := by abel_nf
              _ ≤ ‖y (n + 1) - z‖ + ‖x (n + 1) - z‖ := norm_sub_le _ _
              _ ≤ 2 * M := by linarith [hx_sub_le (n + 1)]
          calc ‖α (n + 1) • (y (n + 1) - x (n + 1)) - z‖
              ≤ ‖α (n + 1) • (y (n + 1) - x (n + 1))‖ + ‖z‖ := norm_sub_le _ _
            _ = α (n + 1) * ‖y (n + 1) - x (n + 1)‖ + ‖z‖ := by
                rw [norm_smul, Real.norm_of_nonneg (hα0 _)]
            _ ≤ 1 * (2 * M) + ‖z‖ := by nlinarith [norm_nonneg (y (n + 1) - x (n + 1))]
            _ = 2 * M + ‖z‖ := by ring
        have hin := (real_inner_le_norm _ (x (n + 2) - z)).trans
          (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
        have hin2 := hin.trans (mul_le_mul_of_nonneg_left (hx_sub_le (n + 2)) (by positivity))
        dsimp only [b]
        linarith
      have hβ_shift_nsum : ¬ Summable (fun n ↦ β (n + 1)) := by
        rwa [summable_nat_add_iff 1]
      have hΓ1_lim : Tendsto (fun n ↦ Γ (n + 1)) atTop (𝓝 0) :=
        xu_seq_tendsto_zero (a := fun n ↦ Γ (n + 1)) (β := fun n ↦ β (n + 1)) (b := b)
          (c := fun _ ↦ 0)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ ↦ hβ0 _)
          (Eventually.of_forall fun n ↦ by linarith [hα0 (n + 1), hαβ1 (n + 1)])
          (Eventually.of_forall fun _ ↦ le_rfl)
          (Eventually.of_forall fun n ↦ by have := hbound313 n; linarith)
          hβ_shift_nsum hb_bdd hb_ls (summable_zero)
      rwa [tendsto_add_atTop_iff_nat 1] at hΓ1_lim
    · push Not at hmono
      have hnd : ∀ N : ℕ, ∃ m ≥ N, Γ m < Γ (m + 1) := hmono
      let σ : ℕ → ℕ := maingeIndex Γ
      have hσ_top : Tendsto σ atTop atTop := maingeIndex_tendsto_atTop hnd
      obtain ⟨n₀, hn₀⟩ := maingeIndex_bounds hnd
      obtain ⟨n₁, hn₁⟩ := tendsto_atTop_atTop.mp hσ_top 1
      have hσ_gt1 : ∀ n ≥ max n₀ n₁, 1 ≤ σ n := fun n hn ↦ hn₁ n (le_of_max_le_right hn)
      have hσ_step : ∀ n ≥ max n₀ n₁,
          Γ (σ n) < Γ (σ n + 1) ∧ Γ n ≤ Γ (σ n + 1) := fun n hn ↦
        hn₀ n (le_of_max_le_left hn)
      let idx : ℕ → ℕ := fun n ↦ σ n - 1
      have hidx_succ : ∀ n ≥ max n₀ n₁, idx n + 1 = σ n := fun n hn ↦ by
        have := hσ_gt1 n hn; dsimp only [idx]; omega
      have hidx_top : Tendsto idx atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B_bound
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hσ_top (B_bound + 1)
        refine ⟨N, fun n hn ↦ ?_⟩
        have := hN n hn; dsimp only [idx]; omega
      have hxy_σ_sq : Tendsto (fun n ↦ ‖x (idx n + 1) - y (idx n + 1)‖ ^ 2) atTop (𝓝 0) := by
        have hβ_idx : Tendsto (fun n ↦ β (idx n + 1) * ‖z‖ ^ 2) atTop (𝓝 0) := by
          simpa using ((hβ_lim.comp (tendsto_add_atTop_nat 1)).comp hidx_top).mul_const (‖z‖ ^ 2)
        have hsq : Tendsto (fun n ↦ c_diss * ‖x (idx n + 1) - y (idx n + 1)‖ ^ 2) atTop (𝓝 0) :=
          squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
            (eventually_atTop.mpr ⟨max n₀ n₁, fun n hn ↦ by
              have h1 := hbound312 (idx n)
              have hidx2 : idx n + 2 = σ n + 1 := by have := hidx_succ n hn; omega
              rw [hidx_succ n hn, hidx2] at h1
              rw [hidx_succ n hn]
              have hlt := (hσ_step n hn).1
              have hβΓ : 0 ≤ β (σ n) * Γ (σ n) := mul_nonneg (hβ0 _) (sq_nonneg _)
              linarith⟩)
            hβ_idx
        simpa only [inv_mul_cancel_left₀ hc_pos.ne', mul_zero] using hsq.const_mul c_diss⁻¹
      have hxy_σ : Tendsto (fun n ↦ ‖x (idx n + 1) - y (idx n + 1)‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hxy_σ_sq
      have hwz_σ : Tendsto (fun n ↦ ‖w (idx n + 1) - y (idx n + 1)‖) atTop (𝓝 0) := by
        simpa only [hw_eq] using hxy_σ
      have hwx_σ : Tendsto (fun n ↦ ‖w (idx n + 1) - x (idx n + 1)‖) atTop (𝓝 0) := by
        simp [hw_eq]
      have hb_σ_ls : limsup (fun n ↦ b (idx n)) atTop ≤ 0 := by
        have hls := limsup_alg2_rhs_le_zero hA hγ hB hΩ hθ01 hα0 hβ0 hαβ1 hβ_lim hτ hε x₀ x₁
          hidx_top hwz_σ hwx_σ
        dsimp only [b, x, y, z] at hls ⊢
        simpa only [hw_eq_raw] using hls
      have hΓ_σ_le : ∀ n ≥ max n₀ n₁, Γ (σ n + 1) ≤ b (idx n) := fun n hn ↦ by
        have h1 := hbound313 (idx n)
        have hidx2 : idx n + 2 = σ n + 1 := by have := hidx_succ n hn; omega
        rw [hidx_succ n hn, hidx2] at h1
        have hlt := (hσ_step n hn).1
        have hβ_p : 0 < β (σ n) := hβ_pos (σ n)
        have h1mβ : 0 ≤ 1 - β (σ n) := by linarith [hα0 (σ n), hαβ1 (σ n)]
        have hmul : β (σ n) * Γ (σ n + 1) ≤ β (σ n) * b (idx n) := by nlinarith
        exact le_of_mul_le_mul_left hmul hβ_p
      have hcob_Γ : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ Γ (σ n + 1)) :=
        isCoboundedUnder_le_of_eventually_le atTop (x := 0)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hbdd_b : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ b (idx n)) := by
        refine isBoundedUnder_of_eventually_le (a := 2 * ((2 * M + ‖z‖) * M))
          (Eventually.of_forall fun n ↦ ?_)
        have hM0 : 0 ≤ M := (norm_nonneg z).trans (le_max_right _ _)
        have hα1 : α (idx n + 1) ≤ 1 := (hα (idx n + 1)).2.trans hα_hi.le
        have hbd : ‖α (idx n + 1) • (y (idx n + 1) - x (idx n + 1)) - z‖ ≤ 2 * M + ‖z‖ := by
          have hy_le : ‖y (idx n + 1) - z‖ ≤ M := by
            have hstep := resolvent_sub_smul_norm_sq_le hA hγ hB (hτ_pos (idx n + 1)) hz
              (w (idx n + 1))
            dsimp only at hstep
            have hy_eq : y (idx n + 1) = MonotoneOperator.resolvent A (τ (idx n + 1))
                (w (idx n + 1) - τ (idx n + 1) • B (w (idx n + 1))) := rfl
            rw [← hy_eq, hw_eq (idx n)] at hstep
            have h2 : 0 ≤ 2 * γ * τ (idx n + 1) *
                ‖B (x (idx n + 1)) - B z - (2 * γ)⁻¹ • (x (idx n + 1) - y (idx n + 1))‖ ^ 2 := by
              have := hτ_pos (idx n + 1); positivity
            have h3 : τ (idx n + 1) / (2 * γ) - 1 ≤ 0 := by
              rw [sub_nonpos, div_le_one (by positivity)]; linarith [(hτ (idx n + 1)).2]
            have h4 : (τ (idx n + 1) / (2 * γ) - 1) * ‖x (idx n + 1) - y (idx n + 1)‖ ^ 2 ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg h3 (sq_nonneg _)
            have hsq : ‖y (idx n + 1) - z‖ ^ 2 ≤ M ^ 2 := by
              have : ‖x (idx n + 1) - z‖ ^ 2 ≤ M ^ 2 := by
                nlinarith [hx_sub_le (idx n + 1), norm_nonneg (x (idx n + 1) - z)]
              linarith
            nlinarith [norm_nonneg (y (idx n + 1) - z), hM0]
          have hyx_le : ‖y (idx n + 1) - x (idx n + 1)‖ ≤ 2 * M := by
            calc ‖y (idx n + 1) - x (idx n + 1)‖ =
                  ‖(y (idx n + 1) - z) - (x (idx n + 1) - z)‖ := by abel_nf
              _ ≤ ‖y (idx n + 1) - z‖ + ‖x (idx n + 1) - z‖ := norm_sub_le _ _
              _ ≤ 2 * M := by linarith [hx_sub_le (idx n + 1)]
          calc ‖α (idx n + 1) • (y (idx n + 1) - x (idx n + 1)) - z‖
              ≤ ‖α (idx n + 1) • (y (idx n + 1) - x (idx n + 1))‖ + ‖z‖ := norm_sub_le _ _
            _ = α (idx n + 1) * ‖y (idx n + 1) - x (idx n + 1)‖ + ‖z‖ := by
                rw [norm_smul, Real.norm_of_nonneg (hα0 _)]
            _ ≤ 1 * (2 * M) + ‖z‖ := by nlinarith [norm_nonneg (y (idx n + 1) - x (idx n + 1))]
            _ = 2 * M + ‖z‖ := by ring
        have hin := (real_inner_le_norm _ (x (idx n + 2) - z)).trans
          (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
        have hin2 := hin.trans (mul_le_mul_of_nonneg_left (hx_sub_le (idx n + 2)) (by positivity))
        dsimp only [b]
        linarith
      have hls_Γσ : limsup (fun n ↦ Γ (σ n + 1)) atTop ≤ 0 :=
        (limsup_le_limsup (eventually_atTop.mpr ⟨max n₀ n₁, hΓ_σ_le⟩) hcob_Γ hbdd_b).trans hb_σ_ls
      have hbdd_Γσ : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ Γ (σ n + 1)) :=
        isBoundedUnder_of_eventually_le (a := M ^ 2) (Eventually.of_forall fun n ↦ by
          have hM0 : 0 ≤ M := (norm_nonneg z).trans (le_max_right _ _)
          have := hx_sub_le (σ n + 1)
          dsimp only [Γ]; nlinarith [norm_nonneg (x (σ n + 1) - z)])
      have hΓσ_lim : Tendsto (fun n ↦ Γ (σ n + 1)) atTop (𝓝 0) :=
        tendsto_of_le_liminf_of_limsup_le
          (le_liminf_of_le hbdd_Γσ.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦ sq_nonneg _))
          hls_Γσ hbdd_Γσ
          (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ ↦ sq_nonneg _))
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (eventually_atTop.mpr ⟨max n₀ n₁, fun n hn ↦ (hσ_step n hn).2⟩) hΓσ_lim
  have hnorm_lim : Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Γ, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hΓ_lim_zero
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

end Theorem36CaseIII

section Theorem36CaseII

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 3.6, Case (II)** (`\label{Theorem3.6}`, `θ_n ≡ 0`, repaired sharp form): when
`θ_n ≡ 0`, even and odd iterates decouple into two Case (III) sequences governed by
`{β_{2k+1}}` and `{β_{2k+2}}`; when both subseries diverge, `{x_n}` converges in norm to
`z = Metric.nearestPointProj Ω 0`. -/
theorem alg2Seq_tendsto_caseII {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε α_lo α_hi : ℝ} (hγ : 0 < γ)
    {B : H → H} (hB : IsCocoercive γ B) (hΩ : (nullPointSet A B).Nonempty)
    {α β τ : ℕ → ℝ} (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1)
    (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0))
    (hβ_odd_nsum : ¬ Summable (fun k ↦ β (2 * k + 1)))
    (hβ_even_nsum : ¬ Summable (fun k ↦ β (2 * k + 2)))
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε) (x₀ x₁ : H) :
    Tendsto (alg2Seq A B (fun _ ↦ 0) α β τ x₀ x₁) atTop
      (𝓝 (Metric.nearestPointProj (nullPointSet A B) 0)) := by
  let α_odd : ℕ → ℝ := fun m ↦ α (2 * m - 1)
  let β_odd : ℕ → ℝ := fun m ↦ β (2 * m - 1)
  let τ_odd : ℕ → ℝ := fun m ↦ τ (2 * m - 1)
  let α_even : ℕ → ℝ := fun m ↦ α (2 * m)
  let β_even : ℕ → ℝ := fun m ↦ β (2 * m)
  let τ_even : ℕ → ℝ := fun m ↦ τ (2 * m)
  have heven_eq : ∀ k : ℕ,
      alg2Seq A B (fun _ ↦ 0) α β τ x₀ x₁ (2 * k) =
        alg2Seq A B (fun _ ↦ 1) α_odd β_odd τ_odd x₀ x₀ (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, alg2Seq_succ_succ, alg2W_succ, alg2Z_succ,
        alg2W_succ]
      simp only [zero_smul, add_zero]
      rw [ih]
      have h1 : alg2Seq A B (fun _ ↦ 1) α_odd β_odd τ_odd x₀ x₀ (k + 1 + 1) =
          (1 - α_odd (k + 1) - β_odd (k + 1)) •
            alg2W A B (fun _ ↦ 1) α_odd β_odd τ_odd x₀ x₀ (k + 1) +
          α_odd (k + 1) • alg2Z A B (fun _ ↦ 1) α_odd β_odd τ_odd x₀ x₀ (k + 1) := rfl
      have hw1 : alg2W A B (fun _ ↦ 1) α_odd β_odd τ_odd x₀ x₀ (k + 1) =
          alg2Seq A B (fun _ ↦ 1) α_odd β_odd τ_odd x₀ x₀ (k + 1) := by
        rw [alg2W_succ]; module
      have hidx : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h1, hw1]
      simp only [alg2Z_succ, hw1, α_odd, β_odd, τ_odd, hidx]
  have hodd_eq : ∀ k : ℕ,
      alg2Seq A B (fun _ ↦ 0) α β τ x₀ x₁ (2 * k + 1) =
        alg2Seq A B (fun _ ↦ 1) α_even β_even τ_even x₁ x₁ (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, alg2Seq_succ_succ, alg2W_succ,
        alg2Z_succ, alg2W_succ]
      simp only [zero_smul, add_zero]
      rw [ih]
      have h1 : alg2Seq A B (fun _ ↦ 1) α_even β_even τ_even x₁ x₁ (k + 1 + 1) =
          (1 - α_even (k + 1) - β_even (k + 1)) •
            alg2W A B (fun _ ↦ 1) α_even β_even τ_even x₁ x₁ (k + 1) +
          α_even (k + 1) • alg2Z A B (fun _ ↦ 1) α_even β_even τ_even x₁ x₁ (k + 1) := rfl
      have hw1 : alg2W A B (fun _ ↦ 1) α_even β_even τ_even x₁ x₁ (k + 1) =
          alg2Seq A B (fun _ ↦ 1) α_even β_even τ_even x₁ x₁ (k + 1) := by
        rw [alg2W_succ]; module
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h1, hw1]
      simp only [alg2Z_succ, hw1, α_even, β_even, τ_even, hidx]
  have hβ_odd_lim : Tendsto β_odd atTop (𝓝 0) :=
    hβ_lim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun m hm ↦ by omega⟩)
  have hβ_even_lim : Tendsto β_even atTop (𝓝 0) :=
    hβ_lim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have hβ_odd_full : ¬ Summable β_odd := by
    intro hsum
    have hshift : Summable (fun k ↦ β_odd (k + 1)) := (summable_nat_add_iff 1).mpr hsum
    have heq : (fun k ↦ β_odd (k + 1)) = (fun k ↦ β (2 * k + 1)) :=
      funext fun k ↦ congrArg β (by omega)
    rw [heq] at hshift
    exact hβ_odd_nsum hshift
  have hβ_even_full : ¬ Summable β_even := by
    intro hsum
    have hshift : Summable (fun k ↦ β_even (k + 1)) := (summable_nat_add_iff 1).mpr hsum
    have heq : (fun k ↦ β_even (k + 1)) = (fun k ↦ β (2 * k + 2)) :=
      funext fun k ↦ congrArg β (by omega)
    rw [heq] at hshift
    exact hβ_even_nsum hshift
  have hlim_even : Tendsto (fun k ↦ alg2Seq A B (fun _ ↦ 0) α β τ x₀ x₁ (2 * k)) atTop
      (𝓝 (Metric.nearestPointProj (nullPointSet A B) 0)) := by
    have h3 := (alg2Seq_tendsto_caseIII hA hγ hB hΩ hα_lo hα_hi
      (α := α_odd) (β := β_odd) (τ := τ_odd)
      (fun m ↦ hα _) (fun m ↦ hβ_pos _) (fun m ↦ hαβ _)
      hβ_odd_lim hβ_odd_full (fun m ↦ hτ _) hε x₀ x₀).comp
      (tendsto_add_atTop_nat 1)
    exact h3.congr fun k ↦ (heven_eq k).symm
  have hlim_odd : Tendsto (fun k ↦ alg2Seq A B (fun _ ↦ 0) α β τ x₀ x₁ (2 * k + 1)) atTop
      (𝓝 (Metric.nearestPointProj (nullPointSet A B) 0)) := by
    have h3 := (alg2Seq_tendsto_caseIII hA hγ hB hΩ hα_lo hα_hi
      (α := α_even) (β := β_even) (τ := τ_even)
      (fun m ↦ hα _) (fun m ↦ hβ_pos _) (fun m ↦ hαβ _)
      hβ_even_lim hβ_even_full (fun m ↦ hτ _) hε x₁ x₁).comp
      (tendsto_add_atTop_nat 1)
    exact h3.congr fun k ↦ (hodd_eq k).symm
  rw [Metric.tendsto_atTop] at hlim_even hlim_odd ⊢
  intro r hr
  obtain ⟨N₁, hN₁⟩ := hlim_even r hr
  obtain ⟨N₂, hN₂⟩ := hlim_odd r hr
  refine ⟨2 * max N₁ N₂ + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · exact hN₁ k (by omega)
  · exact hN₂ k (by omega)

/-- Corollary of **Theorem 3.6, Case (II)**: when `{β_n}` is antitone and `¬ Summable β`, both
odd and even subseries diverge automatically, so Algorithm 3.2 with `θ_n ≡ 0` converges in norm
to `z = Metric.nearestPointProj Ω 0`. -/
theorem alg2Seq_tendsto_caseII_of_antitone {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε α_lo α_hi : ℝ} (hγ : 0 < γ)
    {B : H → H} (hB : IsCocoercive γ B) (hΩ : (nullPointSet A B).Nonempty)
    {α β τ : ℕ → ℝ} (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1)
    (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hβ_anti : Antitone β) (hβ_lim : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε) (x₀ x₁ : H) :
    Tendsto (alg2Seq A B (fun _ ↦ 0) α β τ x₀ x₁) atTop
      (𝓝 (Metric.nearestPointProj (nullPointSet A B) 0)) := by
  have hβ_odd_nsum : ¬ Summable (fun k ↦ β (2 * k + 1)) := by
    intro hsum
    have hsum2 : Summable (fun k ↦ β (2 * k + 2)) :=
      Summable.of_nonneg_of_le (fun k ↦ (hβ_pos _).le)
        (fun k ↦ hβ_anti (by omega)) hsum
    have hfull : Summable β := by
      refine summable_of_sum_range_le (fun n ↦ (hβ_pos n).le)
        (c := β 0 + ∑' k, β (2 * k + 1) + ∑' k, β (2 * k + 2)) fun N ↦ ?_
      have htwo : ∑ m ∈ Finset.range (2 * N), β m =
          (∑ k ∈ Finset.range N, β (2 * k)) + (∑ k ∈ Finset.range N, β (2 * k + 1)) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
          abel
      have heven_id : ∀ M : ℕ, ∑ k ∈ Finset.range (M + 1), β (2 * k) =
          β 0 + ∑ j ∈ Finset.range M, β (2 * j + 2) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have hidx : 2 * (M + 1) = 2 * M + 2 := by omega
          rw [hidx]
          abel
      have hsub : ∑ m ∈ Finset.range N, β m ≤ ∑ m ∈ Finset.range (2 * N), β m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ ↦ (hβ_pos _).le
      have heven_le : ∑ k ∈ Finset.range N, β (2 * k) ≤
          β 0 + ∑ j ∈ Finset.range N, β (2 * j + 2) := by
        rw [← heven_id N, Finset.sum_range_succ]
        linarith [(hβ_pos (2 * N)).le]
      have hpart : ∑ m ∈ Finset.range N, β m ≤
          β 0 + ∑ k ∈ Finset.range N, β (2 * k + 1) + ∑ k ∈ Finset.range N, β (2 * k + 2) := by
        linarith
      exact hpart.trans (add_le_add
        (add_le_add_right (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ (hβ_pos _).le) _)
        (hsum2.sum_le_tsum (Finset.range N) fun _ _ ↦ (hβ_pos _).le))
    exact hβ_nsum hfull
  have hβ_even_nsum : ¬ Summable (fun k ↦ β (2 * k + 2)) := by
    intro hsum
    have hsum3 : Summable (fun k ↦ β (2 * k + 3)) :=
      Summable.of_nonneg_of_le (fun k ↦ (hβ_pos _).le)
        (fun k ↦ hβ_anti (by omega)) hsum
    have hodd : Summable (fun k ↦ β (2 * k + 1)) := by
      have hshift : Summable (fun k ↦ β (2 * (k + 1) + 1)) := by
        simpa [mul_add] using hsum3
      exact (summable_nat_add_iff 1).mp hshift
    exact hβ_odd_nsum hodd
  exact alg2Seq_tendsto_caseII hA hγ hB hΩ hα_lo hα_hi hα hβ_pos hαβ hβ_lim
    hβ_odd_nsum hβ_even_nsum hτ hε x₀ x₁

end Theorem36CaseII

/-! ### Counterexample to Unrepaired Case (II) of Theorem 3.6 -/

section Theorem36Counterexample

/-- Counterexample to **Theorem 3.6, Case (II)** (`\label{Theorem3.6}`) when `∑ β_n = ∞` holds
only on odd indices: on `H = ℝ` with `A = convexNormalCone Set.univ` (`fun _ ↦ {0}`), `B = 0`,
`γ = 1`, `τ_n = 1`, `θ_n = 0`, `α_n = 1/2`, `β_{2k+1} = 1/(2k+3)`, `β_{2k+2} = (1/2)^{2k+4}`
(with `β_0 = 1/4`), `x_0 = 0`, and `x_1 = 1`, every stated hypothesis holds (`Ω = ℝ`,
`z = P_Ω(0) = 0`), yet `x_{2k} = 0` while `x_{2k+1} ≥ 1/2`. -/
theorem theorem3_6_caseII_counterexample :
    ∃ (A : ℝ → Set ℝ) (B : ℝ → ℝ) (θ α β τ : ℕ → ℝ) (x₀ x₁ : ℝ),
      MonotoneOperator.IsMaximalMonotone A ∧
      IsCocoercive 1 B ∧
      (nullPointSet A B).Nonempty ∧
      (∀ n, θ n = 0) ∧
      (∀ n, α n ∈ Set.Icc (1 / 2 : ℝ) (1 / 2)) ∧
      (∀ n, 0 < β n) ∧
      (∀ n, α n + β n < 1) ∧
      Tendsto β atTop (𝓝 0) ∧
      ¬ Summable β ∧
      (∀ n, τ n ∈ Set.Ioo (1 / 2 : ℝ) (2 * 1 - 1 / 2)) ∧
      ¬ Tendsto (alg2Seq A B θ α β τ x₀ x₁) atTop
          (𝓝 (Metric.nearestPointProj (nullPointSet A B) 0)) := by
  let A : ℝ → Set ℝ := VariationalAnalysis.convexNormalCone Set.univ
  have hA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone Set.univ_nonempty isClosed_univ convex_univ
  let B : ℝ → ℝ := fun _ ↦ 0
  have hB : IsCocoercive 1 B := fun x y ↦ by simp [B]
  let θ : ℕ → ℝ := fun _ ↦ 0
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let β : ℕ → ℝ := fun n ↦ if Even n then (1 / 2 : ℝ) ^ (n + 2) else 1 / ((n : ℝ) + 2)
  let τ : ℕ → ℝ := fun _ ↦ 1
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ by
    dsimp only [β]; split_ifs <;> positivity
  have hβ_lt_half : ∀ n, β n < 1 / 2 := fun n ↦ by
    dsimp only [β]; split_ifs with he
    · have hpow2 : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [show ((1 / 2 : ℝ) ^ 2 : ℝ) = 1 / 4 by norm_num]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : 1 ≤ n := by cases n with | zero => exfalso; exact he ⟨0, rfl⟩ | succ m => omega
        exact_mod_cast this
      have : (2 : ℝ) < (n : ℝ) + 2 := by linarith
      exact (one_div_lt_one_div (by positivity) (by norm_num)).mpr this
  have hpow_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / ((n : ℝ) + 2) := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [pow_succ]
      have h1 : (1 / 2 : ℝ) ^ (m + 2) * (1 / 2) ≤ (1 / ((m : ℝ) + 2)) * (1 / 2) :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      have h2 : (1 / ((m : ℝ) + 2)) * (1 / 2) ≤ 1 / (((m + 1 : ℕ) : ℝ) + 2) := by
        push_cast
        rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
        linarith
      exact h1.trans h2
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun n ↦ ?_
      push_cast
      ring_nf
    refine squeeze_zero (fun n ↦ (hβ_pos n).le) (fun n ↦ ?_) hdom
    dsimp only [β]; split_ifs with he
    · exact hpow_le n
    · exact le_rfl
  have hβ_nsum : ¬ Summable β := by
    intro hsum
    have hodd : Summable (fun k ↦ β (2 * k + 1)) :=
      hsum.comp_injective fun a b hab ↦ by omega
    have hlow : Summable (fun k : ℕ ↦ (1 / 3 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ)))) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hodd
      have hne : ¬ Even (2 * k + 1) := by
        rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
      simp only [β, hne, ↓reduceIte]
      push_cast
      rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
      linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    have hharm : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ))) := by
      simpa using hlow.mul_left (3 : ℝ)
    have hharm0 : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
        simpa [one_div] using hharm
      exact (summable_nat_add_iff 1).mp h1
    exact Real.not_summable_natCast_inv hharm0
  have hΩ_eq : nullPointSet A B = Set.univ := by
    ext x
    rw [mem_nullPointSet_iff, VariationalAnalysis.mem_convexNormalCone_iff]
    simp [B]
  refine ⟨A, B, θ, α, β, τ, 0, 1, hA, hB, ⟨0, by rw [hΩ_eq]; trivial⟩,
    fun _ ↦ rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩, hβ_pos,
    fun n ↦ by dsimp only [α]; linarith [hβ_lt_half n], hβ_lim, hβ_nsum,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  have hz_eq : Metric.nearestPointProj (nullPointSet A B) 0 = 0 := by
    rw [hΩ_eq]
    exact (eq_nearestPointProj_iff Set.univ_nonempty isClosed_univ convex_univ).mpr
      ⟨Set.mem_univ 0, fun y _ ↦ by simp⟩
  have hres : ∀ w : ℝ, MonotoneOperator.resolvent A 1 w = w := fun w ↦ by
    rw [MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj
      Set.univ_nonempty isClosed_univ convex_univ zero_lt_one]
    exact (eq_nearestPointProj_iff Set.univ_nonempty isClosed_univ convex_univ).mpr
      ⟨Set.mem_univ w, fun y _ ↦ by simp⟩
  have hodd_prod : ∀ k : ℕ,
      alg2Seq A B θ α β τ 0 1 (2 * k + 1) = ∏ j ∈ Finset.range k, (1 - β (2 * j + 2)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, alg2Seq_succ_succ, alg2W_succ,
        alg2Z_succ, alg2W_succ]
      simp only [θ, zero_smul, add_zero, τ, B, smul_zero, sub_zero, hres, ih,
        Finset.prod_range_succ]
      have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
      rw [hidx, ← add_smul, smul_eq_mul, mul_comm]
      ring
  have hprod_ge : ∀ k : ℕ, (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - β (2 * j + 2)) := by
    intro k
    have hgeo : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 2) ≤ 1 / 2 := by
      have hid : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 2) =
          1 / 2 - (1 / 2 : ℝ) ^ (m + 1) := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
      rw [hid]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
    have hsum_le : ∑ j ∈ Finset.range k, β (2 * j + 2) ≤ 1 / 2 := by
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hgeo
      have hev : Even (2 * j + 2) := ⟨j + 1, by omega⟩
      simp only [β, hev, ↓reduceIte]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hprod_lb : ∀ m : ℕ,
        1 - ∑ j ∈ Finset.range m, β (2 * j + 2) ≤ ∏ j ∈ Finset.range m, (1 - β (2 * j + 2)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.prod_range_succ]
        have hS0 : 0 ≤ ∑ j ∈ Finset.range m, β (2 * j + 2) :=
          Finset.sum_nonneg fun j _ ↦ (hβ_pos _).le
        have hβ0' : 0 ≤ β (2 * m + 2) := (hβ_pos _).le
        have hβ1' : β (2 * m + 2) ≤ 1 := by linarith [hβ_lt_half (2 * m + 2)]
        nlinarith
    linarith [hprod_lb k]
  rw [hz_eq]
  intro hlim
  have hodd_lim : Tendsto (fun k ↦ alg2Seq A B θ α β τ 0 1 (2 * k + 1)) atTop (𝓝 0) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hge0 : (1 / 2 : ℝ) ≤ 0 :=
    ge_of_tendsto' hodd_lim fun k ↦ by rw [hodd_prod k]; exact hprod_ge k
  norm_num at hge0

end Theorem36Counterexample

end Papers.arxiv_2109_09082
