module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii Novitskii, Alexander Gasnikov,
   "Improved Exploiting Higher Order Smoothness in Derivative-free Optimization and Continuous
   Bandit", arXiv:2101.03821v2, https://arxiv.org/abs/2101.03821. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03821.StronglyConvex

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Convergence Rate in the Convex Case (`Theorem 2` of `arXiv:2101.03821v2`)

Formalizes Section 3 Theorem 2 and the Section 4 quadratic test function
instantiation of Vasilii Novitskii and Alexander Gasnikov, *Improved Exploiting Higher Order
Smoothness in Derivative-free Optimization and Continuous Bandit* (`arXiv:2101.03821v2`, 2021).

## Main declarations

* **Logarithmic and regularization estimates (`Theorem 2` Steps 1–2)**:
  `Papers.arxiv_2101_03821.one_add_log_le_mul_rpow`,
  `Papers.arxiv_2101_03821.regularizedLipschitzConst`,
  `Papers.arxiv_2101_03821.lipschitzOn_regularizedObj_cthickening`,
  `Papers.arxiv_2101_03821.regularizedObj_sub_min_le`.
* **Iteration complexity threshold (`eq. (32)`) and main theorem (`Theorem 2`)**:
  `Papers.arxiv_2101_03821.theorem2IterationBound`,
  `Papers.arxiv_2101_03821.theorem_2`,
  `Papers.arxiv_2101_03821.theorem_2_legendreKernel`.
* **Discrepancy counterexamples and intended-domain non-vacuity check**:
  `Papers.arxiv_2101_03821.theorem2_unadjusted_intermediate_bound_counterexample`,
  `Papers.arxiv_2101_03821.regularizedObj_zero_not_zero_lipschitz`,
  `Papers.arxiv_2101_03821.section4QuadraticObj`,
  `Papers.arxiv_2101_03821.section4QuadraticObj_joint_hypotheses`.

## Source correspondence

* `main.tex` (`arXiv:2101.03821v2`):
  - Theorem 2 (lines 585–601) and proof Steps 1–2 (`eqs. (29)–(32)`,
    lines 603–639): `theorem2IterationBound`, `theorem_2`, `theorem_2_legendreKernel`.
  - Section 4 quadratic objective (`lines 644–648`): `section4QuadraticObj`,
    `section4QuadraticObj_joint_hypotheses`.

## Formalization notes

* In Theorem 2 (`main.tex` lines 597 and 626–635), bounding each of the two terms in
  `eq. (30)` by `γ ε / 2` gives a sum bounded by `γ ε` rather than `γ ε / 2`, and applying
  Theorem 1 to `f_γ(x) = f(x) + (γ / 2) ‖x - x₀‖^2` on `Metric.cthickening τ₁ Q` requires the
  regularized Lipschitz constant `G_γ = G + γ (diam(Q) + τ₁)` rather than `G`. Replacing the
  factor `2` under the square roots in `N(ε)` by `4` and `G` by `G_γ` yields
  `𝔼[f(\overline{x}_N) - f(x^*)] ≤ ε` with explicit constant `c' = (ρ + 1) / ρ`. See
  `theorem2IterationBound`, `theorem2_unadjusted_intermediate_bound_counterexample`, and
  `regularizedObj_zero_not_zero_lipschitz`.
-/

noncomputable section

open Finset MeasureTheory Metric Module Real Set
open scoped InnerProductSpace

namespace Papers.arxiv_2101_03821

public section

section ConvexRegularizationHelpers

/-- Explicit logarithmic-polynomial upper bound (`Step 2` of `Theorem 2`, `main.tex` line 632):
for every `N ≥ 1` and `ρ > 0`, `1 + ln N ≤ ((ρ + 1) / ρ) * N ^ (ρ / (ρ + 1))`. -/
theorem one_add_log_le_mul_rpow {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    1 + Real.log (N : ℝ) ≤ ((ρ + 1) / ρ) * (N : ℝ) ^ (ρ / (ρ + 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ1_pos : 0 < ρ + 1 := by linarith
  set q : ℝ := ρ / (ρ + 1)
  have hq_pos : 0 < q := div_pos hρ hρ1_pos
  have hNq_pos : 0 < (N : ℝ) ^ q := rpow_pos_of_pos hN_pos q
  have hlog_q : Real.log ((N : ℝ) ^ q) ≤ (N : ℝ) ^ q - 1 := Real.log_le_sub_one_of_pos hNq_pos
  rw [Real.log_rpow hN_pos] at hlog_q
  have hc_pos : 0 < (ρ + 1) / ρ := div_pos hρ1_pos hρ
  have hmul : ((ρ + 1) / ρ) * (q * Real.log (N : ℝ)) ≤ ((ρ + 1) / ρ) * ((N : ℝ) ^ q - 1) :=
    mul_le_mul_of_nonneg_left hlog_q hc_pos.le
  have hcancel : ((ρ + 1) / ρ) * (q * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
    dsimp only [q]
    field_simp [hρ.ne', hρ1_pos.ne']
  rw [hcancel] at hmul
  have hrhs : ((ρ + 1) / ρ) * ((N : ℝ) ^ q - 1) + 1 =
      ((ρ + 1) / ρ) * (N : ℝ) ^ q - 1 / ρ := by
    field_simp [hρ.ne']
    ring
  have hinv_nn : 0 ≤ 1 / ρ := by positivity
  linarith

/-- Lipschitz constant `G_γ = G + γ (diam(Q) + τ₁)` of `regularizedObj f γ x₀` on
`Metric.cthickening τ₁ Q` when `f` is `G`-Lipschitz on `Metric.cthickening τ₁ Q`. -/
@[expose] def regularizedLipschitzConst {E : Type*} [PseudoMetricSpace E]
    (Q : Set E) (G γ τ₁ : ℝ) : ℝ :=
  G + γ * (Metric.diam Q + τ₁)

/-- Nonnegativity of `regularizedLipschitzConst Q G γ τ₁` for `0 ≤ G, γ, τ₁`. -/
theorem regularizedLipschitzConst_nonneg {E : Type*} [PseudoMetricSpace E] (Q : Set E)
    {G γ τ₁ : ℝ} (hG : 0 ≤ G) (hγ : 0 ≤ γ) (hτ₁ : 0 ≤ τ₁) :
    0 ≤ regularizedLipschitzConst Q G γ τ₁ := by
  have hd : 0 ≤ Metric.diam Q := Metric.diam_nonneg
  unfold regularizedLipschitzConst
  positivity

/-- If `f` is `G`-Lipschitz on `Metric.cthickening τ₁ Q` (`Q` compact, `x₀ ∈ Q`, `0 ≤ γ`,
`0 ≤ τ₁`), then `regularizedObj f γ x₀` is `(regularizedLipschitzConst Q G γ τ₁)`-Lipschitz on
`Metric.cthickening τ₁ Q`. -/
theorem lipschitzOn_regularizedObj_cthickening {E : Type*} [NormedAddCommGroup E]
    {Q : Set E} (hQ_compact : IsCompact Q)
    {f : E → ℝ} {G : ℝ} {γ τ₁ : ℝ} (hγ : 0 ≤ γ) (hτ₁ : 0 ≤ τ₁)
    (hf_lip : ∀ y ∈ Metric.cthickening τ₁ Q, ∀ w ∈ Metric.cthickening τ₁ Q,
      |f y - f w| ≤ G * ‖y - w‖)
    {x₀ : E} (hx₀ : x₀ ∈ Q) :
    ∀ y ∈ Metric.cthickening τ₁ Q, ∀ w ∈ Metric.cthickening τ₁ Q,
      |regularizedObj f γ x₀ y - regularizedObj f γ x₀ w| ≤
        regularizedLipschitzConst Q G γ τ₁ * ‖y - w‖ := by
  intro y hy w hw
  have hnorm_bound : ∀ z ∈ Metric.cthickening τ₁ Q, ‖z - x₀‖ ≤ Metric.diam Q + τ₁ := by
    intro z hz
    obtain ⟨qz, hqz, hdist_eq⟩ := hQ_compact.exists_infEDist_eq_edist ⟨x₀, hx₀⟩ z
    have hzq : ‖z - qz‖ ≤ τ₁ := by
      rw [← dist_eq_norm]
      have hed : ENNReal.ofReal (dist z qz) ≤ ENNReal.ofReal τ₁ := by
        rw [← edist_dist, ← hdist_eq]
        exact Metric.mem_cthickening_iff.mp hz
      exact (ENNReal.ofReal_le_ofReal_iff hτ₁).mp hed
    have hqd : ‖qz - x₀‖ ≤ Metric.diam Q := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hQ_compact.isBounded hqz hx₀
    calc ‖z - x₀‖ = ‖(z - qz) + (qz - x₀)‖ := by congr 1; abel
      _ ≤ ‖z - qz‖ + ‖qz - x₀‖ := norm_add_le _ _
      _ ≤ τ₁ + Metric.diam Q := add_le_add hzq hqd
      _ = Metric.diam Q + τ₁ := add_comm _ _
  have hy_b : ‖y - x₀‖ ≤ Metric.diam Q + τ₁ := hnorm_bound y hy
  have hw_b : ‖w - x₀‖ ≤ Metric.diam Q + τ₁ := hnorm_bound w hw
  have hquad_diff :
      |(γ / 2) * ‖y - x₀‖ ^ 2 - (γ / 2) * ‖w - x₀‖ ^ 2| ≤
        γ * (Metric.diam Q + τ₁) * ‖y - w‖ := by
    have hfac : (γ / 2) * ‖y - x₀‖ ^ 2 - (γ / 2) * ‖w - x₀‖ ^ 2 =
        (γ / 2) * ((‖y - x₀‖ - ‖w - x₀‖) * (‖y - x₀‖ + ‖w - x₀‖)) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ / 2),
      abs_of_nonneg (by positivity : 0 ≤ ‖y - x₀‖ + ‖w - x₀‖)]
    have hrev : |‖y - x₀‖ - ‖w - x₀‖| ≤ ‖y - w‖ := by
      simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y - x₀) (w - x₀)
    have hsum : ‖y - x₀‖ + ‖w - x₀‖ ≤ 2 * (Metric.diam Q + τ₁) := by linarith
    calc (γ / 2) * (|‖y - x₀‖ - ‖w - x₀‖| * (‖y - x₀‖ + ‖w - x₀‖))
        ≤ (γ / 2) * (‖y - w‖ * (2 * (Metric.diam Q + τ₁))) := by
          gcongr
      _ = γ * (Metric.diam Q + τ₁) * ‖y - w‖ := by ring
  have hsplit : regularizedObj f γ x₀ y - regularizedObj f γ x₀ w =
      (f y - f w) + ((γ / 2) * ‖y - x₀‖ ^ 2 - (γ / 2) * ‖w - x₀‖ ^ 2) := by
    simp only [regularizedObj_apply]
    ring
  rw [hsplit]
  calc |(f y - f w) + ((γ / 2) * ‖y - x₀‖ ^ 2 - (γ / 2) * ‖w - x₀‖ ^ 2)|
      ≤ |f y - f w| + |(γ / 2) * ‖y - x₀‖ ^ 2 - (γ / 2) * ‖w - x₀‖ ^ 2| := abs_add_le _ _
    _ ≤ G * ‖y - w‖ + γ * (Metric.diam Q + τ₁) * ‖y - w‖ :=
        add_le_add (hf_lip y hy w hw) hquad_diff
    _ = regularizedLipschitzConst Q G γ τ₁ * ‖y - w‖ := by
        unfold regularizedLipschitzConst
        ring

/-- Deterministic regularization comparison (`Step 1`, `eq. (29)` of `arXiv:2101.03821v2`):
if `0 ≤ γ` and `f_γ(x_γ^*) ≤ f_γ(x^*)`, then for every `z`,
`f(z) - f(x^*) ≤ (f_γ(z) - f_γ(x_γ^*)) + (γ / 2) ‖x₀ - x^*‖^2`. -/
theorem regularizedObj_sub_min_le {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {x₀ xStar xγStar : E}
    (hxγ_min : regularizedObj f γ x₀ xγStar ≤ regularizedObj f γ x₀ xStar) (z : E) :
    f z - f xStar ≤
      (regularizedObj f γ x₀ z - regularizedObj f γ x₀ xγStar) + (γ / 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hquad_nn : 0 ≤ (γ / 2) * ‖z - x₀‖ ^ 2 := by positivity
  have hnorm_symm : ‖xStar - x₀‖ = ‖x₀ - xStar‖ := norm_sub_rev xStar x₀
  simp only [regularizedObj_apply] at hxγ_min ⊢
  rw [hnorm_symm] at hxγ_min
  linarith

end ConvexRegularizationHelpers

section Theorem2Complexity

/-- Iteration complexity threshold `N(ε)` in Theorem 2 (`arXiv:2101.03821v2`),
using `γ = ε / R ^ 2`, regularized Lipschitz constant `G_γ = G + γ (diam(Q) + τ₁)`, explicit
logarithmic constant `c' = (ρ + 1) / ρ`, and factor `4` under the square roots so each of the
two error terms is bounded by `γ ε / 4`. -/
@[expose] def theorem2IterationBound {E : Type*} [PseudoMetricSpace E] (Q : Set E) (K : ℝ → ℝ)
    (β L G σ R ε ρ : ℝ) (n : ℕ) : ℝ :=
  let γ := ε / R ^ 2
  let τ₁ := theorem1Tau K β L σ n 1
  let Gγ := regularizedLipschitzConst Q G γ τ₁
  let A₁ := theorem1ConstA1 K β L σ
  let A₂ := theorem1ConstA2 K Gγ
  let c' := (ρ + 1) / ρ
  max
    ((R * Real.sqrt (4 * A₁)) ^ ((2 * β) / (β - 1)) *
      ((n : ℝ) ^ (2 + 1 / (β - 1)) / ε ^ (2 + 2 / (β - 1))))
    ((R * Real.sqrt (4 * c' * A₂)) ^ (2 * (1 + ρ)) *
      ((n : ℝ) ^ (1 + ρ) / ε ^ (2 * (1 + ρ))))

/-- First-branch inequality (`eq. (31)`, first component): when `N ≥ theorem2IterationBound ...`,
`n ^ (2 - 1 / β) * A₁ / N ^ ((β - 1) / β) ≤ ε ^ 2 / (4 * R ^ 2)`. -/
theorem theorem2_first_term_le {E : Type*} [PseudoMetricSpace E] {Q : Set E} {K : ℝ → ℝ}
    {β L G σ R ε ρ : ℝ} (hβ : 2 < β) (hL : 0 < L) (hσ : 0 < σ) (hR : 0 < R) (hε : 0 < ε)
    (hK : IsPolyakTsybakovKernel β K) {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hN_ge : theorem2IterationBound Q K β L G σ R ε ρ n ≤ (N : ℝ)) :
    (n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ / (N : ℝ) ^ ((β - 1) / β) ≤
      ε ^ 2 / (4 * R ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  have hκ : 0 < Polynomial.polyakTsybakovKappaSq K := hK.polyakTsybakovKappaSq_pos
  have hκβ : 0 < Polynomial.polyakTsybakovKappaBeta β K :=
    hK.polyakTsybakovKappaBeta_pos hβ_pos
  have hA₁_pos : 0 < theorem1ConstA1 K β L σ := theorem1ConstA1_pos hβ hL hσ hK
  have hbase_pos : 0 < R * Real.sqrt (4 * theorem1ConstA1 K β L σ) := by positivity
  have hbranch1 :
      (R * Real.sqrt (4 * theorem1ConstA1 K β L σ)) ^ ((2 * β) / (β - 1)) *
        ((n : ℝ) ^ (2 + 1 / (β - 1)) / ε ^ (2 + 2 / (β - 1))) ≤ (N : ℝ) :=
    (le_max_left _ _).trans hN_ge
  have hexp_pos : 0 < (β - 1) / β := div_pos hβ1_pos hβ_pos
  have hrpow := rpow_le_rpow (by positivity) hbranch1 hexp_pos.le
  rw [mul_rpow (rpow_nonneg hbase_pos.le _) (by positivity),
    div_rpow (rpow_nonneg hn_pos.le _) (rpow_nonneg hε.le _),
    ← rpow_mul hbase_pos.le, ← rpow_mul hn_pos.le, ← rpow_mul hε.le] at hrpow
  have he1 : ((2 * β) / (β - 1)) * ((β - 1) / β) = (2 : ℕ) := by
    push_cast; field_simp [hβ_pos.ne', hβ1_pos.ne']
  have he2 : (2 + 1 / (β - 1)) * ((β - 1) / β) = 2 - 1 / β := by
    field_simp [hβ_pos.ne', hβ1_pos.ne']; ring
  have he3 : (2 + 2 / (β - 1)) * ((β - 1) / β) = (2 : ℕ) := by
    push_cast; field_simp [hβ_pos.ne', hβ1_pos.ne']; ring
  rw [he1, he2, he3, rpow_natCast, rpow_natCast] at hrpow
  have hsq_base : (R * Real.sqrt (4 * theorem1ConstA1 K β L σ)) ^ (2 : ℕ) =
      4 * R ^ 2 * theorem1ConstA1 K β L σ := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq_base] at hrpow
  have hN_rpow_pos : 0 < (N : ℝ) ^ ((β - 1) / β) := rpow_pos_of_pos hN_pos _
  rw [div_le_div_iff₀ hN_rpow_pos (by positivity : 0 < 4 * R ^ 2)]
  have hmul_ε : 4 * R ^ 2 * theorem1ConstA1 K β L σ * (n : ℝ) ^ (2 - 1 / β) ≤
      (N : ℝ) ^ ((β - 1) / β) * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hrpow (sq_nonneg ε)
    have hlhs : 4 * R ^ 2 * theorem1ConstA1 K β L σ *
        ((n : ℝ) ^ (2 - 1 / β) / ε ^ 2) * ε ^ 2 =
        4 * R ^ 2 * theorem1ConstA1 K β L σ * (n : ℝ) ^ (2 - 1 / β) := by
      field_simp [hε.ne']
    linarith
  linarith

/-- Second-branch inequality (`eq. (31)`, second component): when `N ≥ theorem2IterationBound ...`,
`A₂(G_γ) * (n * (1 + ln N) / N) ≤ ε ^ 2 / (4 * R ^ 2)`. -/
theorem theorem2_second_term_le {E : Type*} [PseudoMetricSpace E] {Q : Set E} {K : ℝ → ℝ}
    {β L G σ R ε ρ : ℝ} (hR : 0 < R) (hε : 0 < ε) (hρ : 0 < ρ)
    {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hN_ge : theorem2IterationBound Q K β L G σ R ε ρ n ≤ (N : ℝ)) :
    let γ := ε / R ^ 2
    let τ₁ := theorem1Tau K β L σ n 1
    let Gγ := regularizedLipschitzConst Q G γ τ₁
    theorem1ConstA2 K Gγ * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ)) ≤
      ε ^ 2 / (4 * R ^ 2) := by
  intro γ τ₁ Gγ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hρ1_pos : 0 < ρ + 1 := by linarith
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  set c' : ℝ := (ρ + 1) / ρ
  have hc'_pos : 0 < c' := div_pos hρ1_pos hρ
  have hA₂_nn : 0 ≤ theorem1ConstA2 K Gγ := theorem1ConstA2_nonneg K Gγ
  rcases eq_or_lt_of_le hA₂_nn with hA₂_zero | hA₂_pos
  · rw [← hA₂_zero, zero_mul]
    positivity
  · have hbase_pos : 0 < R * Real.sqrt (4 * c' * theorem1ConstA2 K Gγ) := by positivity
    have hbranch2 :
        (R * Real.sqrt (4 * c' * theorem1ConstA2 K Gγ)) ^ (2 * (1 + ρ)) *
          ((n : ℝ) ^ (1 + ρ) / ε ^ (2 * (1 + ρ))) ≤ (N : ℝ) :=
      (le_max_right _ _).trans hN_ge
    have hexp_pos : 0 < 1 / (1 + ρ) := div_pos zero_lt_one h1ρ_pos
    have hrpow := rpow_le_rpow (by positivity) hbranch2 hexp_pos.le
    rw [mul_rpow (rpow_nonneg hbase_pos.le _) (by positivity),
      div_rpow (rpow_nonneg hn_pos.le _) (rpow_nonneg hε.le _),
      ← rpow_mul hbase_pos.le, ← rpow_mul hn_pos.le, ← rpow_mul hε.le] at hrpow
    have he1 : (2 * (1 + ρ)) * (1 / (1 + ρ)) = (2 : ℕ) := by
      push_cast; field_simp [h1ρ_pos.ne']
    have he2 : (1 + ρ) * (1 / (1 + ρ)) = (1 : ℕ) := by
      push_cast; field_simp [h1ρ_pos.ne']
    rw [he1, he2, rpow_natCast, rpow_natCast, pow_one] at hrpow
    have hsq_base : (R * Real.sqrt (4 * c' * theorem1ConstA2 K Gγ)) ^ (2 : ℕ) =
        4 * R ^ 2 * c' * theorem1ConstA2 K Gγ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq_base] at hrpow
    have hlog := one_add_log_le_mul_rpow hN hρ
    have hN_split : (N : ℝ) ^ (ρ / (ρ + 1)) / (N : ℝ) = 1 / (N : ℝ) ^ (1 / (1 + ρ)) := by
      rw [div_eq_mul_inv, one_div, ← rpow_neg hN_pos.le, ← rpow_neg_one, ← rpow_add hN_pos]
      congr 1
      field_simp [hρ1_pos.ne', h1ρ_pos.ne']
      ring
    have hstep1 : theorem1ConstA2 K Gγ * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ)) ≤
        (theorem1ConstA2 K Gγ * c' * (n : ℝ)) / (N : ℝ) ^ (1 / (1 + ρ)) := by
      calc theorem1ConstA2 K Gγ * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ))
          ≤ theorem1ConstA2 K Gγ *
              ((n : ℝ) * (c' * (N : ℝ) ^ (ρ / (ρ + 1))) / (N : ℝ)) := by
            gcongr
        _ = theorem1ConstA2 K Gγ * c' * (n : ℝ) *
              ((N : ℝ) ^ (ρ / (ρ + 1)) / (N : ℝ)) := by ring
        _ = (theorem1ConstA2 K Gγ * c' * (n : ℝ)) / (N : ℝ) ^ (1 / (1 + ρ)) := by
            rw [hN_split, mul_one_div]
    have hNr_pos : 0 < (N : ℝ) ^ (1 / (1 + ρ)) := rpow_pos_of_pos hN_pos _
    have hstep2 : (theorem1ConstA2 K Gγ * c' * (n : ℝ)) / (N : ℝ) ^ (1 / (1 + ρ)) ≤
        ε ^ 2 / (4 * R ^ 2) := by
      rw [div_le_div_iff₀ hNr_pos (by positivity : 0 < 4 * R ^ 2)]
      rw [rpow_natCast] at hrpow
      have h1 := mul_le_mul_of_nonneg_right hrpow (sq_nonneg ε)
      have hlhs : 4 * R ^ 2 * c' * theorem1ConstA2 K Gγ * ((n : ℝ) / ε ^ 2) * ε ^ 2 =
          4 * R ^ 2 * c' * theorem1ConstA2 K Gγ * (n : ℝ) := by
        field_simp [hε.ne']
      linarith
    exact hstep1.trans hstep2

end Theorem2Complexity

section Theorem2Main

/-- **Theorem 2 (`arXiv:2101.03821v2`)**:
Let `f ∈ \mathcal{F}_\beta(L)` (`L > 0`, `β > 2`) be convex on a nonempty convex compact set
`Q ⊂ E`, `C^l` on an open neighborhood `V ⊇ Metric.cthickening τ₁ Q`, and `G`-Lipschitz on
`Metric.cthickening τ₁ Q`. Let `x₀ ∈ Q` with `‖x₀ - xStar‖ ≤ R` (`R > 0`), and set
`γ = ε / R ^ 2` (`ε > 0`). Running Algorithm 1 on the regularized objective
`regularizedObj f γ x₀` under `AdversarialNoiseAssumptions` (`σ > 0`) for any `N ≥ 1` with
`theorem2IterationBound Q K β L G σ R ε ρ (finrank ℝ E) ≤ N` (`ρ > 0`) achieves
`𝔼[f(\overline{x}_N) - f(x^*)] ≤ ε`. -/
theorem theorem_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ finrank ℝ E) {Q V : Set E} (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hQ_conv : Convex ℝ Q) (hV_open : IsOpen V)
    {β L G σ R ε ρ : ℝ} (hβ : 2 < β) (hL : 0 < L)
    (hG : 0 ≤ G) (hσ : 0 < σ) (hR : 0 < R) (hε : 0 < ε) (hρ : 0 < ρ)
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K)
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Q f)
    (hUV : Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q ⊆ V)
    (hfV : ContDiffOn ℝ (⌈β⌉₊ - 1) f V)
    (hf_smooth : IsHigherOrderHolderSmoothOn
      (Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q) β L f)
    (hf_lip : ∀ y ∈ Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q,
      ∀ w ∈ Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q,
      |f y - f w| ≤ G * ‖y - w‖)
    {x₀ xStar : E} (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q) (hR_dist : ‖x₀ - xStar‖ ≤ R)
    {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {x₁ : Ω → E}
    (hx₁ : ∀ ω, x₁ ω ∈ Q)
    (hnoise : AdversarialNoiseAssumptions P
      (algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv (finrank ℝ E)
        (regularizedObj f (ε / R ^ 2) x₀) K
        (theorem1Alpha (ε / R ^ 2)) (theorem1Tau K β L σ (finrank ℝ E)) r ξ ξ' e x₁)
      r ξ ξ' e σ)
    {N : ℕ} (hN : 1 ≤ N)
    (hN_ge : theorem2IterationBound Q K β L G σ R ε ρ (finrank ℝ E) ≤ (N : ℝ)) :
    let n := finrank ℝ E
    let γ := ε / R ^ 2
    let x := algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv n (regularizedObj f γ x₀) K
      (theorem1Alpha γ) (theorem1Tau K β L σ n) r ξ ξ' e x₁
    ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P ≤ ε := by
  intro n γ x
  have hγ_pos : 0 < γ := div_pos hε (sq_pos_of_pos hR)
  set τ₁ : ℝ := theorem1Tau K β L σ n 1
  have hτ₁_pos : 0 < τ₁ := theorem1Tau_pos hβ hL hσ hK hn le_rfl
  -- Regularized properties of `f_γ = regularizedObj f γ x₀`
  have hfγ_sc : StrongConvexOn Q γ (regularizedObj f γ x₀) :=
    strongConvexOn_regularizedObj hQ_conv hf_conv hγ_pos.le x₀
  have hfγ_smooth : IsHigherOrderHolderSmoothOn (Metric.cthickening τ₁ Q) β L
      (regularizedObj f γ x₀) :=
    isHigherOrderHolderSmoothOn_regularizedObj_of_contDiffOn hV_open hUV hβ hf_smooth hfV γ x₀
  set Gγ : ℝ := regularizedLipschitzConst Q G γ τ₁
  have hGγ_nn : 0 ≤ Gγ := regularizedLipschitzConst_nonneg Q hG hγ_pos.le hτ₁_pos.le
  have hfγ_lip : ∀ y ∈ Metric.cthickening τ₁ Q, ∀ w ∈ Metric.cthickening τ₁ Q,
      |regularizedObj f γ x₀ y - regularizedObj f γ x₀ w| ≤ Gγ * ‖y - w‖ :=
    lipschitzOn_regularizedObj_cthickening hQ_compact hγ_pos.le hτ₁_pos.le hf_lip hx₀
  -- Existence of a minimizer `xγStar ∈ Q` of `regularizedObj f γ x₀` on `Q`
  have hfγ_cont_Q : ContinuousOn (regularizedObj f γ x₀) Q :=
    hfγ_smooth.1.continuousOn.mono (Metric.self_subset_cthickening Q)
  obtain ⟨xγStar, hxγStar_mem, hxγStar_min⟩ := hQ_compact.exists_isMinOn hQ_ne hfγ_cont_Q
  -- Apply Theorem 1 to `regularizedObj f γ x₀` at `xγStar ∈ Q`
  have hthm1 := theorem_1 hn hQ_ne hQ_compact hQ_conv hγ_pos hβ hL hGγ_nn hσ hK
    hfγ_sc hfγ_smooth hfγ_lip hx₁ hnoise hxγStar_mem hN
  -- Bound the Theorem 1 RHS by `ε / 2` using the two branches of `theorem2IterationBound`
  have ht1 := theorem2_first_term_le hβ hL hσ hR hε hK hn hN hN_ge
  have ht2 := theorem2_second_term_le (Q := Q) (K := K) (β := β) (L := L) (G := G) (σ := σ)
    hR hε hρ hn hN hN_ge
  have hthm1_half :
      ∫ ω, (regularizedObj f γ x₀ (averagedIterate x N ω) -
        regularizedObj f γ x₀ xγStar) ∂P ≤ ε / 2 := by
    have hsum_le :
        (n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ / (N : ℝ) ^ ((β - 1) / β) +
          theorem1ConstA2 K Gγ * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ)) ≤
        ε ^ 2 / (4 * R ^ 2) + ε ^ 2 / (4 * R ^ 2) := add_le_add ht1 ht2
    have hdiv_γ : (1 / γ) * (ε ^ 2 / (4 * R ^ 2) + ε ^ 2 / (4 * R ^ 2)) = ε / 2 := by
      dsimp only [γ]
      field_simp [hε.ne', hR.ne']
      ring
    calc ∫ ω, (regularizedObj f γ x₀ (averagedIterate x N ω) -
            regularizedObj f γ x₀ xγStar) ∂P
        ≤ (1 / γ) *
            ((n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ / (N : ℝ) ^ ((β - 1) / β) +
              theorem1ConstA2 K Gγ * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ))) := hthm1
      _ ≤ (1 / γ) * (ε ^ 2 / (4 * R ^ 2) + ε ^ 2 / (4 * R ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ε / 2 := hdiv_γ
  -- Combine Step 1 (`regularizedObj_sub_min_le`) with `hthm1_half`
  have hquad_gap : (γ / 2) * ‖x₀ - xStar‖ ^ 2 ≤ ε / 2 := by
    have hsq : ‖x₀ - xStar‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hR_dist 2
    calc (γ / 2) * ‖x₀ - xStar‖ ^ 2 ≤ (γ / 2) * R ^ 2 := by gcongr
      _ = ε / 2 := by
          dsimp only [γ]
          field_simp [hR.ne']
  have hx_mem : ∀ j ω, x j ω ∈ Q := fun j ω ↦
    algorithm1Iterate_mem hQ_ne hQ_compact.isClosed hQ_conv n (regularizedObj f γ x₀) K
      (theorem1Alpha γ) (theorem1Tau K β L σ n) r ξ ξ' e x₁ (hx₁ ω) j
  have hf_cont_Q : ContinuousOn f Q :=
    hf_smooth.1.continuousOn.mono (Metric.self_subset_cthickening Q)
  have havg_meas : Measurable (averagedIterate x N) :=
    measurable_const.smul
      (Finset.measurable_fun_sum (Finset.range N) fun m _ ↦ hnoise.measurable_x m)
  have havg_mem : ∀ ω, averagedIterate x N ω ∈ Q := fun ω ↦
    averagedIterate_mem hQ_conv hN fun m _ ↦ hx_mem m ω
  have havg_Q : Measurable (fun ω ↦ (⟨averagedIterate x N ω, havg_mem ω⟩ : Q)) :=
    havg_meas.subtype_mk
  have havg_int : Integrable (fun ω ↦ f (averagedIterate x N ω) - f xStar) P := by
    obtain ⟨M0, hM0⟩ := hQ_compact.exists_bound_of_continuousOn hf_cont_Q
    set M : ℝ := max M0 0
    have haesm : AEStronglyMeasurable (fun ω ↦ f (averagedIterate x N ω) - f xStar) P :=
      (((hf_cont_Q.domRestrict.measurable).comp havg_Q).sub
        measurable_const).aestronglyMeasurable
    refine (integrable_const (M + |f xStar|)).mono' haesm (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hfz : |f (averagedIterate x N ω)| ≤ M := by
      simpa [Real.norm_eq_abs, M] using (hM0 _ (havg_mem ω)).trans (le_max_left M0 0)
    calc |f (averagedIterate x N ω) - f xStar|
        ≤ |f (averagedIterate x N ω)| + |f xStar| := abs_sub _ _
      _ ≤ M + |f xStar| := by gcongr
  have havg_reg_int : Integrable
      (fun ω ↦ regularizedObj f γ x₀ (averagedIterate x N ω) -
        regularizedObj f γ x₀ xγStar) P := by
    obtain ⟨M0, hM0⟩ := hQ_compact.exists_bound_of_continuousOn hfγ_cont_Q
    set M : ℝ := max M0 0
    have haesm : AEStronglyMeasurable
        (fun ω ↦ regularizedObj f γ x₀ (averagedIterate x N ω) -
          regularizedObj f γ x₀ xγStar) P :=
      (((hfγ_cont_Q.domRestrict.measurable).comp havg_Q).sub
        measurable_const).aestronglyMeasurable
    refine (integrable_const (M + |regularizedObj f γ x₀ xγStar|)).mono' haesm
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hfz : |regularizedObj f γ x₀ (averagedIterate x N ω)| ≤ M := by
      simpa [Real.norm_eq_abs, M] using (hM0 _ (havg_mem ω)).trans (le_max_left M0 0)
    calc |regularizedObj f γ x₀ (averagedIterate x N ω) - regularizedObj f γ x₀ xγStar|
        ≤ |regularizedObj f γ x₀ (averagedIterate x N ω)| +
            |regularizedObj f γ x₀ xγStar| := abs_sub _ _
      _ ≤ M + |regularizedObj f γ x₀ xγStar| := by gcongr
  have hpt : ∀ ω, f (averagedIterate x N ω) - f xStar ≤
      (regularizedObj f γ x₀ (averagedIterate x N ω) - regularizedObj f γ x₀ xγStar) +
        (γ / 2) * ‖x₀ - xStar‖ ^ 2 := fun ω ↦
    regularizedObj_sub_min_le hγ_pos.le (hxγStar_min hxStar) (averagedIterate x N ω)
  calc ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P
      ≤ ∫ ω, ((regularizedObj f γ x₀ (averagedIterate x N ω) -
          regularizedObj f γ x₀ xγStar) + (γ / 2) * ‖x₀ - xStar‖ ^ 2) ∂P :=
        integral_mono havg_int (havg_reg_int.add (integrable_const _)) hpt
    _ = (∫ ω, (regularizedObj f γ x₀ (averagedIterate x N ω) -
          regularizedObj f γ x₀ xγStar) ∂P) + (γ / 2) * ‖x₀ - xStar‖ ^ 2 := by
        rw [integral_add havg_reg_int (integrable_const _), integral_const, probReal_univ,
          one_smul]
    _ ≤ ε / 2 + ε / 2 := add_le_add hthm1_half hquad_gap
    _ = ε := add_halves ε

/-- Specialization of `theorem_2` to the canonical Legendre-polynomial Polyak–Tsybakov
smoothing kernel `Polynomial.polyakTsybakovKernel β` (`eq. (3)` of `arXiv:2101.03821v2`). -/
theorem theorem_2_legendreKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ finrank ℝ E) {Q V : Set E} (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hQ_conv : Convex ℝ Q) (hV_open : IsOpen V)
    {β L G σ R ε ρ : ℝ} (hβ : 2 < β) (hL : 0 < L)
    (hG : 0 ≤ G) (hσ : 0 < σ) (hR : 0 < R) (hε : 0 < ε) (hρ : 0 < ρ)
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Q f)
    (hUV : Metric.cthickening
      (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q ⊆ V)
    (hfV : ContDiffOn ℝ (⌈β⌉₊ - 1) f V)
    (hf_smooth : IsHigherOrderHolderSmoothOn
      (Metric.cthickening
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q) β L f)
    (hf_lip : ∀ y ∈ Metric.cthickening
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q,
      ∀ w ∈ Metric.cthickening
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q,
      |f y - f w| ≤ G * ‖y - w‖)
    {x₀ xStar : E} (hx₀ : x₀ ∈ Q) (hxStar : xStar ∈ Q) (hR_dist : ‖x₀ - xStar‖ ≤ R)
    {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {x₁ : Ω → E}
    (hx₁ : ∀ ω, x₁ ω ∈ Q)
    (hnoise : AdversarialNoiseAssumptions P
      (algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv (finrank ℝ E)
        (regularizedObj f (ε / R ^ 2) x₀) (Polynomial.polyakTsybakovKernel β)
        (theorem1Alpha (ε / R ^ 2))
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E)) r ξ ξ' e x₁)
      r ξ ξ' e σ)
    {N : ℕ} (hN : 1 ≤ N)
    (hN_ge : theorem2IterationBound Q (Polynomial.polyakTsybakovKernel β)
      β L G σ R ε ρ (finrank ℝ E) ≤ (N : ℝ)) :
    let n := finrank ℝ E
    let K := Polynomial.polyakTsybakovKernel β
    let γ := ε / R ^ 2
    let x := algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv n (regularizedObj f γ x₀) K
      (theorem1Alpha γ) (theorem1Tau K β L σ n) r ξ ξ' e x₁
    ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P ≤ ε :=
  theorem_2 hn hQ_ne hQ_compact hQ_conv hV_open hβ hL hG hσ hR hε hρ
    (isPolyakTsybakovKernel_polyakTsybakovKernel (by linarith))
    hf_conv hUV hfV hf_smooth hf_lip hx₀ hxStar hR_dist hx₁ hnoise hN hN_ge

end Theorem2Main

section ErrataAndNonVacuity

/-- **Discrepancy witness for `Theorem 2` (`main.tex` lines 597 and 622–635)**:
when `N_1 = (R √(2 A_1))^{2β/(β-1)} n^{2 + 1/(β-1)} / ε^{2 + 2/(β-1)}` (with factor `2` rather
than `4`) and `γ = ε / R^2`, the first error term in `(1 / γ) (first + second)` already equals
`ε / 2`, so for every `N_1 ≥ 1` and `G ≥ 0` the combined two-term bound is strictly greater than
`ε / 2` (hence exceeds `γ ε / 2` before dividing by `γ`). -/
theorem theorem2_unadjusted_intermediate_bound_counterexample {E : Type*} [PseudoMetricSpace E]
    (Q : Set E) {K : ℝ → ℝ} {β L G σ R ε : ℝ} (hβ : 2 < β) (hL : 0 < L) (hG : 0 ≤ G)
    (hσ : 0 < σ) (hR : 0 < R) (hε : 0 < ε) (hK : IsPolyakTsybakovKernel β K)
    {n : ℕ} (hn : 1 ≤ n) :
    let γ := ε / R ^ 2
    let τ₁ := theorem1Tau K β L σ n 1
    let Gγ := regularizedLipschitzConst Q G γ τ₁
    let A₁ := theorem1ConstA1 K β L σ
    let A₂ := theorem1ConstA2 K Gγ
    let N₁ := (R * Real.sqrt (2 * A₁)) ^ ((2 * β) / (β - 1)) *
      ((n : ℝ) ^ (2 + 1 / (β - 1)) / ε ^ (2 + 2 / (β - 1)))
    (1 / γ) * ((n : ℝ) ^ (2 - 1 / β) * A₁ / N₁ ^ ((β - 1) / β)) = ε / 2 ∧
      (1 ≤ N₁ →
        ε / 2 < (1 / γ) *
          ((n : ℝ) ^ (2 - 1 / β) * A₁ / N₁ ^ ((β - 1) / β) +
            A₂ * ((n : ℝ) * (1 + Real.log N₁) / N₁))) := by
  intro γ τ₁ Gγ A₁ A₂ N₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  have hγ_pos : 0 < γ := div_pos hε (sq_pos_of_pos hR)
  have hτ₁_pos : 0 < τ₁ := theorem1Tau_pos hβ hL hσ hK hn le_rfl
  have hκ : 0 < Polynomial.polyakTsybakovKappaSq K := hK.polyakTsybakovKappaSq_pos
  have hκβ : 0 < Polynomial.polyakTsybakovKappaBeta β K :=
    hK.polyakTsybakovKappaBeta_pos hβ_pos
  have hA₁_pos : 0 < A₁ := theorem1ConstA1_pos hβ hL hσ hK
  have hbase_pos : 0 < R * Real.sqrt (2 * A₁) := by positivity
  have hN₁_pow : N₁ ^ ((β - 1) / β) =
      2 * R ^ 2 * A₁ * ((n : ℝ) ^ (2 - 1 / β) / ε ^ 2) := by
    dsimp only [N₁]
    rw [mul_rpow (rpow_nonneg hbase_pos.le _) (by positivity),
      div_rpow (rpow_nonneg hn_pos.le _) (rpow_nonneg hε.le _),
      ← rpow_mul hbase_pos.le, ← rpow_mul hn_pos.le, ← rpow_mul hε.le]
    have he1 : ((2 * β) / (β - 1)) * ((β - 1) / β) = (2 : ℕ) := by
      push_cast; field_simp [hβ_pos.ne', hβ1_pos.ne']
    have he2 : (2 + 1 / (β - 1)) * ((β - 1) / β) = 2 - 1 / β := by
      field_simp [hβ_pos.ne', hβ1_pos.ne']; ring
    have he3 : (2 + 2 / (β - 1)) * ((β - 1) / β) = (2 : ℕ) := by
      push_cast; field_simp [hβ_pos.ne', hβ1_pos.ne']; ring
    rw [he1, he2, he3, rpow_natCast, rpow_natCast, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hval : (1 / γ) * ((n : ℝ) ^ (2 - 1 / β) * A₁ / N₁ ^ ((β - 1) / β)) = ε / 2 := by
    rw [hN₁_pow]
    dsimp only [γ]
    field_simp [hε.ne', hR.ne', hA₁_pos.ne', (rpow_pos_of_pos hn_pos (2 - 1 / β)).ne']
  refine ⟨hval, fun hN₁_ge1 ↦ ?_⟩
  have hN₁_pos : 0 < N₁ := by linarith
  have hlog_pos : 0 < 1 + Real.log N₁ := by
    linarith [Real.log_nonneg hN₁_ge1]
  have hd_nn : 0 ≤ Metric.diam Q := Metric.diam_nonneg
  have hGγ_pos : 0 < Gγ := by
    dsimp only [Gγ, regularizedLipschitzConst]
    positivity
  have hc_pos : 0 < shamirConstantStar := shamirConstantStar_pos
  have hA₂_pos : 0 < A₂ := by
    dsimp only [A₂]
    rw [theorem1ConstA2_def]
    positivity
  have hsecond_pos : 0 < (1 / γ) * (A₂ * ((n : ℝ) * (1 + Real.log N₁) / N₁)) := by
    positivity
  rw [mul_add, hval]
  linarith

/-- **Discrepancy witness for regularized Lipschitz constant (`main.tex` lines 609–615)**:
the constant function `f ≡ 0` on `Q = [0, 1]` is `0`-Lipschitz, yet its quadratic regularization
`regularizedObj f 1 0 x = (1 / 2) x^2` is not `0`-Lipschitz on `Q`. -/
theorem regularizedObj_zero_not_zero_lipschitz :
    let f : ℝ → ℝ := fun _ ↦ 0
    let Q : Set ℝ := Icc 0 1
    (∀ y w : ℝ, |f y - f w| ≤ 0 * ‖y - w‖) ∧
      (0 : ℝ) ∈ Q ∧ (1 : ℝ) ∈ Q ∧
      0 * ‖(1 : ℝ) - 0‖ < |regularizedObj f 1 0 1 - regularizedObj f 1 0 0| := by
  intro f Q
  refine ⟨fun _ _ ↦ by simp [f], left_mem_Icc.mpr zero_le_one,
    right_mem_Icc.mpr zero_le_one, ?_⟩
  simp [f, regularizedObj_apply]

/-- The quadratic test objective `f(x) = (1/4) x₁² + x₂² + 4 x₃²` on `EuclideanSpace ℝ (Fin 3)`
from Section 4 (`main.tex` line 646). -/
@[expose] noncomputable def section4QuadraticObj (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 4 : ℝ) * x 0 ^ 2 + x 1 ^ 2 + 4 * x 2 ^ 2

/-- Non-vacuity check on the Section 4 quadratic objective `section4QuadraticObj` on the unit
Euclidean ball `closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1` with the degree-2 Legendre kernel
`Polynomial.polyakTsybakovKernel 3`: all domain, strong-convexity, higher-order smoothness,
Lipschitz, and kernel admissibility hypotheses hold jointly. -/
theorem section4QuadraticObj_joint_hypotheses :
    let Q : Set (EuclideanSpace ℝ (Fin 3)) := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
    let K := Polynomial.polyakTsybakovKernel 3
    let τ₁ := theorem1Tau K 3 1 1 3 1
    1 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) ∧ Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧
      StrongConvexOn Q (1 / 2 : ℝ) section4QuadraticObj ∧
      IsHigherOrderHolderSmoothOn (Metric.cthickening τ₁ Q) 3 1 section4QuadraticObj ∧
      (∀ y ∈ Metric.cthickening τ₁ Q, ∀ w ∈ Metric.cthickening τ₁ Q,
        |section4QuadraticObj y - section4QuadraticObj w| ≤ 11 * (1 + τ₁) * ‖y - w‖) ∧
      IsPolyakTsybakovKernel 3 K := by
  intro Q K τ₁
  have hQ_ne : Q.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 1
  have hK : IsPolyakTsybakovKernel 3 K :=
    isPolyakTsybakovKernel_polyakTsybakovKernel (by norm_num)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hτ₁_pos : 0 < τ₁ := theorem1Tau_pos (by norm_num) zero_lt_one zero_lt_one hK
    (by omega) le_rfl
  refine ⟨by omega, hQ_ne, hQ_comp, convex_closedBall 0 1, ?_, ?_, ?_, hK⟩
  · -- `(1/2)`-strong convexity via the exact quadratic parallelogram identity
    refine ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hquad_id : ∀ t s : ℝ,
        (a * t + b * s) ^ 2 = a * t ^ 2 + b * s ^ 2 - a * b * (t - s) ^ 2 := by
      intro t s
      calc (a * t + b * s) ^ 2
          = (a + b) * (a * t ^ 2 + b * s ^ 2) - a * b * (t - s) ^ 2 := by ring
        _ = 1 * (a * t ^ 2 + b * s ^ 2) - a * b * (t - s) ^ 2 := by rw [hab]
        _ = a * t ^ 2 + b * s ^ 2 - a * b * (t - s) ^ 2 := by ring
    have hnorm_xy : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    simp only [smul_eq_mul, section4QuadraticObj, PiLp.add_apply, PiLp.smul_apply]
    rw [hquad_id (x 0) (y 0), hquad_id (x 1) (y 1), hquad_id (x 2) (y 2), hnorm_xy]
    have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
    have h0_nn : 0 ≤ (x 0 - y 0) ^ 2 := sq_nonneg _
    have h1_nn : 0 ≤ (x 1 - y 1) ^ 2 := sq_nonneg _
    have h2_nn : 0 ≤ (x 2 - y 2) ^ 2 := sq_nonneg _
    nlinarith
  · -- Quadratic polynomial has vanishing 3rd derivatives, hence belongs to `\mathcal{F}_3(1)`
    have hcoord_cd : ∀ (i : Fin 3) (c : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 3) ↦
          c * (EuclideanSpace.proj i y) ^ 2) := by
      intro i c
      fun_prop
    have hsmooth : ContDiff ℝ (⊤ : ℕ∞) section4QuadraticObj := by
      have heq : section4QuadraticObj = fun y : EuclideanSpace ℝ (Fin 3) ↦
          (1 / 4 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) y) ^ 2 +
          (EuclideanSpace.proj (1 : Fin 3) y) ^ 2 +
          4 * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2 := by
        ext y; simp [section4QuadraticObj]
      rw [heq]
      exact ((hcoord_cd 0 (1 / 4)).add (by simpa using hcoord_cd 1 1)).add (hcoord_cd 2 4)
    have hl_eq : ⌈(3 : ℝ)⌉₊ - 1 = 2 := by
      have hc : ⌈(3 : ℝ)⌉₊ = 3 := by
        rw [Nat.ceil_eq_iff (by norm_num)]
        norm_num
      omega
    refine ⟨(hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn, fun x _ z _ ↦ ?_⟩
    rw [hl_eq]
    let E := EuclideanSpace ℝ (Fin 3)
    have hrem0 : section4QuadraticObj z -
        ∑ j ∈ Finset.range 3,
          (1 / (j.factorial : ℝ)) *
            iteratedFDeriv ℝ j section4QuadraticObj x (fun _ : Fin j ↦ z - x) = 0 := by
      have hcoord_exact : ∀ (i : Fin 3) (c : ℝ),
          c * z i ^ 2 = ∑ j ∈ Finset.range 3,
            (1 / (j.factorial : ℝ)) *
              iteratedFDeriv ℝ j (fun y : E ↦ c * (EuclideanSpace.proj i y) ^ 2) x
                (fun _ : Fin j ↦ z - x) := by
        intro i c
        let L : E →L[ℝ] ℝ := EuclideanSpace.proj i
        have hcomp : (fun y : E ↦ c * (EuclideanSpace.proj i y) ^ 2) =
            (fun t : ℝ ↦ c * t ^ 2) ∘ L := rfl
        have h1d : ∀ j : ℕ,
            iteratedFDeriv ℝ j (fun y : E ↦ c * (EuclideanSpace.proj i y) ^ 2) x
              (fun _ : Fin j ↦ z - x) =
            iteratedDeriv j (fun t : ℝ ↦ c * t ^ 2) (L x) * (L (z - x)) ^ j := by
          intro j
          rw [hcomp, L.iteratedFDeriv_comp_right
              (by fun_prop : ContDiff ℝ ⊤ fun t : ℝ ↦ c * t ^ 2) x (i := j) le_top,
            ContinuousMultilinearMap.compContinuousLinearMap_apply]
          have hsmul : (fun _ : Fin j ↦ L (z - x)) = fun _ : Fin j ↦ (L (z - x)) • (1 : ℝ) := by
            ext; simp
          rw [hsmul, ContinuousMultilinearMap.map_smul_univ, iteratedDeriv_eq_iteratedFDeriv]
          simp [smul_eq_mul, mul_comm]
        simp_rw [h1d, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hd0 : iteratedDeriv 0 (fun t : ℝ ↦ c * t ^ 2) (L x) = c * (L x) ^ 2 := rfl
        have hd1 : iteratedDeriv 1 (fun t : ℝ ↦ c * t ^ 2) (L x) = 2 * c * L x := by
          rw [iteratedDeriv_one]
          have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * L x) (L x) := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using
              ((hasDerivAt_pow 2 (L x)).const_mul c)
          exact hd.deriv
        have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ c * t ^ 2) (L x) = 2 * c := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have hfn : deriv (fun t : ℝ ↦ c * t ^ 2) = fun t : ℝ ↦ 2 * c * t := by
            ext t
            have hd : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * t) t := by
              simpa [mul_assoc, mul_comm, mul_left_comm] using
                ((hasDerivAt_pow 2 t).const_mul c)
            exact hd.deriv
          rw [hfn]
          have hd : HasDerivAt (fun t : ℝ ↦ 2 * c * t) (2 * c) (L x) := by
            simpa using (hasDerivAt_id (L x)).const_mul (2 * c)
          exact hd.deriv
        rw [hd0, hd1, hd2]
        have hLx : L (z - x) = z i - x i := map_sub L z x
        change c * z i ^ 2 =
          (1 / (0 : ℕ).factorial) * (c * x i ^ 2 * (z i - x i) ^ 0) +
          (1 / (1 : ℕ).factorial) * (2 * c * x i * (z i - x i) ^ 1) +
          (1 / (2 : ℕ).factorial) * (2 * c * (z i - x i) ^ 2)
        norm_num
        ring
      have h0 := hcoord_exact 0 (1 / 4 : ℝ)
      have h1 := hcoord_exact 1 1
      have h2 := hcoord_exact 2 4
      have hsum3 : ∀ j ∈ Finset.range 3,
          iteratedFDeriv ℝ j section4QuadraticObj x =
            iteratedFDeriv ℝ j
              (fun y : E ↦ (1 / 4 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) y) ^ 2) x +
            iteratedFDeriv ℝ j
              (fun y : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) y) ^ 2) x +
            iteratedFDeriv ℝ j
              (fun y : E ↦ (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2) x := by
        intro j _
        have hfn_eq : section4QuadraticObj =
            (fun y : E ↦ (1 / 4 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) y) ^ 2) +
            ((fun y : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) y) ^ 2) +
              (fun y : E ↦ (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2)) := by
          ext y; simp [section4QuadraticObj, add_assoc]
        have h0cd : ContDiffAt ℝ (↑j)
            (fun y : E ↦ (1 / 4 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) y) ^ 2) x :=
          (hcoord_cd 0 (1 / 4)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
        have h1cd : ContDiffAt ℝ (↑j)
            (fun y : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) y) ^ 2) x :=
          (hcoord_cd 1 1).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
        have h2cd : ContDiffAt ℝ (↑j)
            (fun y : E ↦ (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2) x :=
          (hcoord_cd 2 4).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
        have h12 : iteratedFDeriv ℝ j
            (fun x : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) x) ^ 2 +
              (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) x) ^ 2) x =
            iteratedFDeriv ℝ j (fun y : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) y) ^ 2) x +
            iteratedFDeriv ℝ j (fun y : E ↦ (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2) x :=
          iteratedFDeriv_add_apply h1cd h2cd
        rw [hfn_eq]
        exact (iteratedFDeriv_add_apply h0cd (h1cd.add h2cd)).trans (by rw [h12, add_assoc])
      calc section4QuadraticObj z -
            ∑ j ∈ Finset.range 3,
              (1 / (j.factorial : ℝ)) *
                iteratedFDeriv ℝ j section4QuadraticObj x (fun _ : Fin j ↦ z - x)
          = ((1 / 4 : ℝ) * z 0 ^ 2 + (1 : ℝ) * z 1 ^ 2 + (4 : ℝ) * z 2 ^ 2) -
              ((∑ j ∈ Finset.range 3, (1 / (j.factorial : ℝ)) *
                  iteratedFDeriv ℝ j
                    (fun y : E ↦ (1 / 4 : ℝ) * (EuclideanSpace.proj (0 : Fin 3) y) ^ 2) x
                    (fun _ : Fin j ↦ z - x)) +
               (∑ j ∈ Finset.range 3, (1 / (j.factorial : ℝ)) *
                  iteratedFDeriv ℝ j
                    (fun y : E ↦ (1 : ℝ) * (EuclideanSpace.proj (1 : Fin 3) y) ^ 2) x
                    (fun _ : Fin j ↦ z - x)) +
               (∑ j ∈ Finset.range 3, (1 / (j.factorial : ℝ)) *
                  iteratedFDeriv ℝ j
                    (fun y : E ↦ (4 : ℝ) * (EuclideanSpace.proj (2 : Fin 3) y) ^ 2) x
                    (fun _ : Fin j ↦ z - x))) := by
              congr 1
              · simp [section4QuadraticObj]
              · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [hsum3 j hj]
                simp only [add_apply]
                ring
        _ = 0 := by linarith
    rw [hrem0, abs_zero]
    positivity
  · -- Explicit `11 * (1 + τ₁)`-Lipschitz bound on `Metric.cthickening τ₁ Q`
    intro y hy w hw
    have hnorm_le : ∀ z ∈ Metric.cthickening τ₁ Q, ‖z‖ ≤ 1 + τ₁ := by
      intro z hz
      obtain ⟨qz, hqz, hdist_eq⟩ := hQ_comp.exists_infEDist_eq_edist hQ_ne z
      have hzq : ‖z - qz‖ ≤ τ₁ := by
        rw [← dist_eq_norm]
        have hed : ENNReal.ofReal (dist z qz) ≤ ENNReal.ofReal τ₁ := by
          rw [← edist_dist, ← hdist_eq]
          exact Metric.mem_cthickening_iff.mp hz
        exact (ENNReal.ofReal_le_ofReal_iff hτ₁_pos.le).mp hed
      have hqz_norm : ‖qz‖ ≤ 1 := by simpa [Q] using hqz
      calc ‖z‖ = ‖(z - qz) + qz‖ := by congr 1; abel
        _ ≤ ‖z - qz‖ + ‖qz‖ := norm_add_le _ _
        _ ≤ τ₁ + 1 := add_le_add hzq hqz_norm
        _ = 1 + τ₁ := add_comm _ _
    have hy_norm : ‖y‖ ≤ 1 + τ₁ := hnorm_le y hy
    have hw_norm : ‖w‖ ≤ 1 + τ₁ := hnorm_le w hw
    have hcoord_sq : ∀ (i : Fin 3) (c : ℝ), 0 ≤ c →
        |c * y i ^ 2 - c * w i ^ 2| ≤ 2 * c * (1 + τ₁) * ‖y - w‖ := by
      intro i c hc
      have hyi : |y i| ≤ 1 + τ₁ :=
        (Real.norm_eq_abs (y i) ▸ PiLp.norm_apply_le y i).trans hy_norm
      have hwi : |w i| ≤ 1 + τ₁ :=
        (Real.norm_eq_abs (w i) ▸ PiLp.norm_apply_le w i).trans hw_norm
      have hdiffi : |y i - w i| ≤ ‖y - w‖ := by
        have h := PiLp.norm_apply_le (y - w) i
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h
      have hfac : c * y i ^ 2 - c * w i ^ 2 = c * ((y i - w i) * (y i + w i)) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg hc]
      have hsumi : |y i + w i| ≤ 2 * (1 + τ₁) := by
        calc |y i + w i| ≤ |y i| + |w i| := abs_add_le _ _
          _ ≤ (1 + τ₁) + (1 + τ₁) := add_le_add hyi hwi
          _ = 2 * (1 + τ₁) := by ring
      calc c * (|y i - w i| * |y i + w i|)
          ≤ c * (‖y - w‖ * (2 * (1 + τ₁))) := by gcongr
        _ = 2 * c * (1 + τ₁) * ‖y - w‖ := by ring
    have h0 := hcoord_sq 0 (1 / 4 : ℝ) (by norm_num)
    have h1 := hcoord_sq 1 1 zero_le_one
    have h2 := hcoord_sq 2 4 (by norm_num)
    have hsplit : section4QuadraticObj y - section4QuadraticObj w =
        ((1 / 4 : ℝ) * y 0 ^ 2 - (1 / 4 : ℝ) * w 0 ^ 2) +
        ((1 : ℝ) * y 1 ^ 2 - (1 : ℝ) * w 1 ^ 2) +
        ((4 : ℝ) * y 2 ^ 2 - (4 : ℝ) * w 2 ^ 2) := by
      dsimp only [section4QuadraticObj]; ring
    rw [hsplit]
    calc |((1 / 4 : ℝ) * y 0 ^ 2 - (1 / 4 : ℝ) * w 0 ^ 2) +
            ((1 : ℝ) * y 1 ^ 2 - (1 : ℝ) * w 1 ^ 2) +
            ((4 : ℝ) * y 2 ^ 2 - (4 : ℝ) * w 2 ^ 2)|
        ≤ |((1 / 4 : ℝ) * y 0 ^ 2 - (1 / 4 : ℝ) * w 0 ^ 2) +
              ((1 : ℝ) * y 1 ^ 2 - (1 : ℝ) * w 1 ^ 2)| +
            |(4 : ℝ) * y 2 ^ 2 - (4 : ℝ) * w 2 ^ 2| := abs_add_le _ _
      _ ≤ |(1 / 4 : ℝ) * y 0 ^ 2 - (1 / 4 : ℝ) * w 0 ^ 2| +
            |(1 : ℝ) * y 1 ^ 2 - (1 : ℝ) * w 1 ^ 2| +
            |(4 : ℝ) * y 2 ^ 2 - (4 : ℝ) * w 2 ^ 2| := by gcongr; exact abs_add_le _ _
      _ ≤ 2 * (1 / 4 : ℝ) * (1 + τ₁) * ‖y - w‖ +
            2 * (1 : ℝ) * (1 + τ₁) * ‖y - w‖ +
            2 * (4 : ℝ) * (1 + τ₁) * ‖y - w‖ := by linarith
      _ = (21 / 2 : ℝ) * (1 + τ₁) * ‖y - w‖ := by ring
      _ ≤ 11 * (1 + τ₁) * ‖y - w‖ := by
          have : 0 ≤ (1 + τ₁) * ‖y - w‖ := by positivity
          linarith

end ErrataAndNonVacuity

end

end Papers.arxiv_2101_03821
