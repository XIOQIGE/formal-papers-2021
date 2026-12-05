module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Eugenio
   Angriman, Maria Predari, Henning Meyerhenke, "New Approximation Algorithms for Forest
   Closeness Centrality -- for Individual Vertices and Vertex Groups", arXiv:2101.06192,
   https://arxiv.org/abs/2101.06192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import Papers.arxiv_2101_06192.SpanningTreeEstimator

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Approximation and Running-Time Analysis (Section 4 & Appendix A)

This module proves the matrix energy-norm equivalences (`main.tex:1285-1305`), Hoeffding and
union-bound concentration guarantees over `Cslib.Probability.PMF.pi`, the formal analysis of
**Algorithm 1** (`alg:approx-diag-omega`, `main.tex:622-656`) and **Theorem 1**
(`thm:time-approx`, `main.tex:709-719`), **Corollary 2** (`main.tex:725-730`), and
**Proposition 1** (`effres:time-complexity`, `main.tex:464-472`).

## Main definitions

- `matNorm`: matrix energy seminorm `‖x‖_A = √(xᵀ A x)`.
- `WeightedGraph.alg1LiteralEstimate`: literal Algorithm 1 Line 13 output
  `R[v] / τ - x̃(u⋆) + 2 x̃(v)` (`main.tex:647`).
- `WeightedGraph.alg1CorrectedEstimate`: shifted Algorithm 1 output
  `R[v] / τ - x̃(u⋆) + 2 x̃(v) + (n + 2) / (n + 1)²` targeting `Ω_α[v, v]`.
- `WeightedGraph.signedPathAvg`: empirical average of signed-path resistance estimates along a
  walk `p` over `τ` independent spanning trees (for **Proposition 1**).

## Main results

- `WeightedGraph.norm_le_matNorm_shiftedLaplacian`, `WeightedGraph.matNorm_shiftedLaplacian_le`:
  exact energy-norm equivalence `‖x‖_∞ ≤ ‖x‖_{L'} ≤ √(α (c + 2) vol(G)) ‖x‖_∞` (`main.tex:1291`).
- `WeightedGraph.norm_le_matNorm_augmentedLaplacian`,
  `WeightedGraph.solver_err_infNorm_le_of_augmentedLaplacian`: exact `‖z‖_∞ ≤ ‖z‖_{L_⋆}` on
  `z ⊥ 1` and solver `ℓ_∞` error bound `‖x̃ - x‖_∞ ≤ κ ε / 3` (`main.tex:1298-1302`).
- `counterexample_alg1_literal_shift`: explicit counterexample on `K₂` (`α = 1`, `ε = 1/4`)
  showing that Algorithm 1 Line 13 has a deterministic bias `-(n + 2)/(n + 1)² = -4/9` relative
  to `diag(Ω)` (`|2/9 - 2/3| = 4/9 > 1/4`).
- `WeightedGraph.theorem1_alg1_literal_approx_pinv_diag`,
  `WeightedGraph.theorem1_alg1_corrected_approx_forestMatrix_diag`,
  `WeightedGraph.theorem1_direct_ust_approx_forestMatrix_diag`,
  `WeightedGraph.theorem1_expected_ust_work_le`: **Theorem 1** (`thm:time-approx`,
  `main.tex:709-719`) probabilistic `(ε, δ)` guarantees and expected UST work bounds.
- `corollary2_unweighted_time_bound`, `corollary2_small_eps_simplification`: **Corollary 2**
  (`main.tex:725-730`) explicit complexity bounds for unweighted graphs at `δ = 1 / n`.
- `WeightedGraph.proposition1_approx_laplacian_pinv_diag`,
  `WeightedGraph.proposition1_expected_ust_work_le`: **Proposition 1** (`effres:time-complexity`,
  `main.tex:464-472`) signed-path `(ε, δ)` accuracy and `O(vol(G) ecc³(u) ε⁻² log(vol(G)/δ))`
  expected UST step bound.
-/

public section

open Finset Matrix Cslib.Probability.PMF

namespace Papers.arxiv_2101_06192

/-- Matrix energy seminorm `‖x‖_A = √(xᵀ A x)` for a finite real matrix `A`. -/
noncomputable def matNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ (A *ᵥ x))

/-- Nonnegativity of `matNorm`. -/
theorem matNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    0 ≤ matNorm A x :=
  Real.sqrt_nonneg _

/-! ### 1. Matrix Energy-Norm Equivalences (`main.tex:1285-1305`) -/

namespace WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lower norm equivalence (`main.tex:1291`): `‖x‖_∞ ≤ ‖x‖_{L'}` for `L' = α L + I` (`α ≥ 0`). -/
theorem norm_le_matNorm_shiftedLaplacian (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    (x : V → ℝ) :
    ‖x‖ ≤ matNorm (G.shiftedLaplacian α) x := by
  have hquad : ∑ v : V, (x v) ^ 2 ≤ x ⬝ᵥ (G.shiftedLaplacian α *ᵥ x) := by
    rw [shiftedLaplacian_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hL : 0 ≤ α * (x ⬝ᵥ (G.laplacian *ᵥ x)) :=
      mul_nonneg hα (G.dotProduct_laplacian_mulVec_nonneg x)
    have hsum : x ⬝ᵥ x = ∑ v : V, (x v) ^ 2 := by
      simp only [dotProduct, sq]
    linarith
  rw [pi_norm_le_iff_of_nonneg (matNorm_nonneg _ _)]
  intro v
  have hv : |x v| ≤ Real.sqrt ((x v) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
  have hle : (x v) ^ 2 ≤ x ⬝ᵥ (G.shiftedLaplacian α *ᵥ x) :=
    (Finset.single_le_sum (fun w _ ↦ sq_nonneg (x w)) (Finset.mem_univ v)).trans hquad
  exact hv.trans (Real.sqrt_le_sqrt hle)

omit [DecidableEq V] in
/-- Laplacian quadratic form bound: `xᵀ L x ≤ 2 * vol(G) * ‖x‖_∞²`. -/
theorem dotProduct_laplacian_mulVec_le_two_volume_mul_norm_sq (G : WeightedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) ≤ 2 * G.volume * ‖x‖ ^ 2 := by
  rw [G.dotProduct_laplacian_mulVec]
  have hterm : ∀ u v : V, G.weight u v * (x u - x v) ^ 2 ≤ G.weight u v * (4 * ‖x‖ ^ 2) := by
    intro u v
    refine mul_le_mul_of_nonneg_left ?_ (G.weight_nonneg u v)
    have hu : |x u| ≤ ‖x‖ := norm_le_pi_norm x u
    have hv : |x v| ≤ ‖x‖ := norm_le_pi_norm x v
    have hdiff : |x u - x v| ≤ 2 * ‖x‖ := by
      calc
        |x u - x v| = |x u + (-x v)| := by ring_nf
        _ ≤ |x u| + |-x v| := abs_add_le _ _
        _ = |x u| + |x v| := by rw [abs_neg]
        _ ≤ ‖x‖ + ‖x‖ := add_le_add hu hv
        _ = 2 * ‖x‖ := by ring
    have hsq : (x u - x v) ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
      rw [← sq_abs (x u - x v)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    linarith
  calc
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (4 * ‖x‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm u v
    _ = 2 * G.volume * ‖x‖ ^ 2 := by
            simp_rw [← Finset.sum_mul]
            rw [← G.volume_eq_sum_sum_weight]
            ring

/-- Upper norm equivalence (`main.tex:1291`): if `n ≤ c * α * vol(G)`, then
`‖x‖_{L'} ≤ √(α (c + 2) vol(G)) * ‖x‖_∞`. -/
theorem matNorm_shiftedLaplacian_le (G : WeightedGraph V) {α c : ℝ} (hα : 0 ≤ α)
    (hc : (Fintype.card V : ℝ) ≤ c * α * G.volume) (x : V → ℝ) :
    matNorm (G.shiftedLaplacian α) x ≤ Real.sqrt (α * (c + 2) * G.volume) * ‖x‖ := by
  have hquad : x ⬝ᵥ (G.shiftedLaplacian α *ᵥ x) ≤ α * (c + 2) * G.volume * ‖x‖ ^ 2 := by
    rw [shiftedLaplacian_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hL := mul_le_mul_of_nonneg_left
      (G.dotProduct_laplacian_mulVec_le_two_volume_mul_norm_sq x) hα
    have hI : x ⬝ᵥ x ≤ (Fintype.card V : ℝ) * ‖x‖ ^ 2 := by
      simp only [dotProduct]
      calc
        ∑ v : V, x v * x v ≤ ∑ _v : V, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hv : |x v| ≤ ‖x‖ := norm_le_pi_norm x v
          have hsq : (x v) ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [← sq_abs (x v)]
            exact pow_le_pow_left₀ (abs_nonneg _) hv 2
          simpa [sq] using hsq
        _ = (Fintype.card V : ℝ) * ‖x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcn : (Fintype.card V : ℝ) * ‖x‖ ^ 2 ≤ c * α * G.volume * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)
    nlinarith
  unfold matNorm
  calc
    Real.sqrt (x ⬝ᵥ (G.shiftedLaplacian α *ᵥ x))
        ≤ Real.sqrt (α * (c + 2) * G.volume * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hquad
    _ = Real.sqrt (α * (c + 2) * G.volume) * Real.sqrt (‖x‖ ^ 2) := by
          rw [Real.sqrt_mul]
          have h1 : (0 : ℝ) ≤ c * α * G.volume :=
            (Nat.cast_nonneg _).trans hc
          have h2 : (0 : ℝ) ≤ 2 * α * G.volume := by
            have := G.volume_nonneg; positivity
          nlinarith
    _ = Real.sqrt (α * (c + 2) * G.volume) * ‖x‖ := by
          rw [Real.sqrt_sq (norm_nonneg x)]

/-- `L'` solver error bound (`main.tex:1298-1302`): if `n ≤ c * α * vol(G)`, `‖x‖_∞ ≤ 2`,
`η = κ ε / (6 √(α (c + 2) vol(G)))`, and `‖x̃ - x‖_{L'} ≤ η ‖x‖_{L'}`, then `‖x̃ - x‖_∞ ≤ κ ε / 3`.
-/
theorem solver_err_infNorm_le_of_shiftedLaplacian (G : WeightedGraph V) {α c κ ε : ℝ}
    (hα : 0 ≤ α) (hc : (Fintype.card V : ℝ) ≤ c * α * G.volume)
    (hpos : 0 < α * (c + 2) * G.volume) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    {x xTilde : V → ℝ} (hx_le : ‖x‖ ≤ 2)
    (hrel : matNorm (G.shiftedLaplacian α) (xTilde - x) ≤
      (κ * ε / (6 * Real.sqrt (α * (c + 2) * G.volume))) * matNorm (G.shiftedLaplacian α) x) :
    ‖xTilde - x‖ ≤ κ * ε / 3 := by
  have hsqrt_pos : 0 < Real.sqrt (α * (c + 2) * G.volume) := Real.sqrt_pos.mpr hpos
  have hη_nn : 0 ≤ κ * ε / (6 * Real.sqrt (α * (c + 2) * G.volume)) := by positivity
  calc
    ‖xTilde - x‖ ≤ matNorm (G.shiftedLaplacian α) (xTilde - x) :=
      G.norm_le_matNorm_shiftedLaplacian hα (xTilde - x)
    _ ≤ (κ * ε / (6 * Real.sqrt (α * (c + 2) * G.volume))) * matNorm (G.shiftedLaplacian α) x :=
      hrel
    _ ≤ (κ * ε / (6 * Real.sqrt (α * (c + 2) * G.volume))) *
          (Real.sqrt (α * (c + 2) * G.volume) * ‖x‖) :=
      mul_le_mul_of_nonneg_left (G.matNorm_shiftedLaplacian_le hα hc x) hη_nn
    _ = κ * ε / 6 * ‖x‖ := by field_simp [hsqrt_pos.ne']
    _ ≤ κ * ε / 6 * 2 := mul_le_mul_of_nonneg_left hx_le (by positivity)
    _ = κ * ε / 3 := by ring

omit [DecidableEq V] in
/-- Exact `ℓ_∞`-to-`L_⋆` norm bound on `Option V`: for every vector `z : Option V → ℝ` orthogonal
to `1` (`∑ x, z x = 0`), `‖z‖_∞ ≤ ‖z‖_{L_⋆}`. -/
theorem norm_le_matNorm_augmentedLaplacian (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {z : Option V → ℝ} (hz : ∑ x : Option V, z x = 0) :
    ‖z‖ ≤ matNorm (G.augmentedGraph α hα).laplacian z := by
  have hsum_orig : ∑ v : V, z (some v) = -z none := by
    rw [Fintype.sum_option] at hz
    linarith
  have hquad_decomp : z ⬝ᵥ ((G.augmentedGraph α hα).laplacian *ᵥ z) =
      α * ((fun v ↦ z (some v)) ⬝ᵥ (G.laplacian *ᵥ (fun v ↦ z (some v)))) +
        ∑ v : V, (z (some v) - z none) ^ 2 := by
    rw [(G.augmentedGraph α hα).dotProduct_laplacian_mulVec, G.dotProduct_laplacian_mulVec]
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option, augmentedGraph_weight_none_none, augmentedGraph_weight_none_some,
      augmentedGraph_weight_some_none, augmentedGraph_weight_some_some, zero_mul, zero_add,
      one_mul, Finset.sum_add_distrib]
    have hsym : ∑ v : V, (z none - z (some v)) ^ 2 = ∑ v : V, (z (some v) - z none) ^ 2 :=
      Finset.sum_congr rfl fun v _ ↦ by ring
    have hmul : ∑ u : V, ∑ v : V, α * G.weight u v * (z (some u) - z (some v)) ^ 2 =
        α * ∑ u : V, ∑ v : V, G.weight u v * (z (some u) - z (some v)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hsym, hmul]
    ring
  have hstar_id : ∑ v : V, (z (some v) - z none) ^ 2 =
      (∑ x : Option V, (z x) ^ 2) + ((Fintype.card V : ℝ) + 1) * (z none) ^ 2 := by
    have hexp : ∑ v : V, (z (some v) - z none) ^ 2 =
        (∑ v : V, (z (some v)) ^ 2) - 2 * z none * (∑ v : V, z (some v)) +
          (Fintype.card V : ℝ) * (z none) ^ 2 := by
      have h1 : ∀ v : V, (z (some v) - z none) ^ 2 =
          (z (some v)) ^ 2 - 2 * z none * z (some v) + (z none) ^ 2 := fun v ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hsum_orig, Fintype.sum_option]
    ring
  have hsum_le : ∑ x : Option V, (z x) ^ 2 ≤ z ⬝ᵥ ((G.augmentedGraph α hα).laplacian *ᵥ z) := by
    rw [hquad_decomp, hstar_id]
    have h1 : 0 ≤ α * ((fun v ↦ z (some v)) ⬝ᵥ (G.laplacian *ᵥ (fun v ↦ z (some v)))) :=
      mul_nonneg hα (G.dotProduct_laplacian_mulVec_nonneg _)
    have h2 : 0 ≤ ((Fintype.card V : ℝ) + 1) * (z none) ^ 2 := by positivity
    linarith
  rw [pi_norm_le_iff_of_nonneg (matNorm_nonneg _ _)]
  intro x
  have hx : |z x| ≤ Real.sqrt ((z x) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
  have hle : (z x) ^ 2 ≤ z ⬝ᵥ ((G.augmentedGraph α hα).laplacian *ᵥ z) :=
    (Finset.single_le_sum (fun w _ ↦ sq_nonneg (z w)) (Finset.mem_univ x)).trans hsum_le
  exact hx.trans (Real.sqrt_le_sqrt hle)

/-- `‖pivotColumnSolution‖_{L_⋆} ≤ 1 / 2` for every weighted graph `G`. -/
theorem matNorm_augmentedLaplacian_pivotColumnSolution_le_half (G : WeightedGraph V)
    {α : ℝ} (hα : 0 ≤ α) :
    matNorm (G.augmentedGraph α hα).laplacian (G.pivotColumnSolution hα) ≤ 1 / 2 := by
  unfold matNorm
  rw [G.dotProduct_augmentedLaplacian_pivotColumnSolution hα]
  have hle : (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < ((Fintype.card V : ℝ) + 1) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg ((Fintype.card V : ℝ) - 1)]
  calc
    Real.sqrt ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + 1) ^ 2)
        ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 1 / 2 := Real.sqrt_sq (by norm_num)

/-- Exact solver `ℓ_∞` error bound for Algorithm 1 Line 11 (`main.tex:643, 1298-1302`):
for any nonempty graph (`1 ≤ n`) with `n ≤ c * α * vol(G)` (`α ≥ 0`), any orthogonal solver output
`x̃ ⊥ 1` achieving relative `L_⋆`-error `η = κ ε / (6 √(α (c + 2) vol(G)))` satisfies
`‖x̃ - x‖_∞ ≤ κ ε / 3`. -/
theorem solver_err_infNorm_le_of_augmentedLaplacian (G : WeightedGraph V) {α c κ ε : ℝ}
    (hα : 0 ≤ α) (hn1 : 1 ≤ Fintype.card V) (hc : (Fintype.card V : ℝ) ≤ c * α * G.volume)
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    {xTilde : Option V → ℝ} (hxTilde_orth : ∑ w : Option V, xTilde w = 0)
    (hrel : matNorm (G.augmentedGraph α hα).laplacian (xTilde - G.pivotColumnSolution hα) ≤
      (κ * ε / (6 * Real.sqrt (α * (c + 2) * G.volume))) *
        matNorm (G.augmentedGraph α hα).laplacian (G.pivotColumnSolution hα)) :
    ‖xTilde - G.pivotColumnSolution hα‖ ≤ κ * ε / 3 := by
  have h1_le_n : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn1
  have h1_le_rad : 1 ≤ α * (c + 2) * G.volume := by
    have h2 : 0 ≤ 2 * α * G.volume := mul_nonneg (mul_nonneg (by norm_num) hα) G.volume_nonneg
    nlinarith
  have h1_le_sqrt : 1 ≤ Real.sqrt (α * (c + 2) * G.volume) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1_le_rad
  have hdiff_orth : ∑ w : Option V, (xTilde - G.pivotColumnSolution hα) w = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hxTilde_orth, G.sum_pivotColumnSolution hα,
      sub_self]
  have hη_le : κ * ε / (6 * Real.sqrt (α * (c + 2) * G.volume)) ≤ κ * ε / 6 := by
    refine div_le_div_of_nonneg_left (mul_nonneg hκ hε) (by norm_num) ?_
    linarith
  have hη_nn : 0 ≤ κ * ε / (6 * Real.sqrt (α * (c + 2) * G.volume)) := by positivity
  calc
    ‖xTilde - G.pivotColumnSolution hα‖
        ≤ matNorm (G.augmentedGraph α hα).laplacian (xTilde - G.pivotColumnSolution hα) :=
          G.norm_le_matNorm_augmentedLaplacian hα hdiff_orth
    _ ≤ (κ * ε / (6 * Real.sqrt (α * (c + 2) * G.volume))) *
          matNorm (G.augmentedGraph α hα).laplacian (G.pivotColumnSolution hα) := hrel
    _ ≤ (κ * ε / (6 * Real.sqrt (α * (c + 2) * G.volume))) * (1 / 2) :=
          mul_le_mul_of_nonneg_left
            (G.matNorm_augmentedLaplacian_pivotColumnSolution_le_half hα) hη_nn
    _ ≤ (κ * ε / 6) * (1 / 2) := mul_le_mul_of_nonneg_right hη_le (by norm_num)
    _ ≤ κ * ε / 3 := by nlinarith

/-! ### 2. Hoeffding + Union Bound for UST Pivot-Edge Estimation -/

private lemma pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc
    p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ :=
      MeasureTheory.measure_mono (Set.subset_univ s)
    _ = 1 := by simp [PMF.toOuterMeasure_apply, p.tsum_coe]

private lemma toOuterMeasure_union_finset_le {α ι : Type*} (p : PMF α) (S : Finset ι)
    (E : ι → Set α) :
    (p.toOuterMeasure {a | ∃ i ∈ S, a ∈ E i}).toReal ≤
      ∑ i ∈ S, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S' hj ih =>
    have hset : {a | ∃ i ∈ insert j S', a ∈ E i} = E j ∪ {a | ∃ i ∈ S', a ∈ E i} := by
      ext a; simp
    rw [hset, Finset.sum_insert hj]
    have hle : p.toOuterMeasure (E j ∪ {a | ∃ i ∈ S', a ∈ E i}) ≤
        p.toOuterMeasure (E j) + p.toOuterMeasure {a | ∃ i ∈ S', a ∈ E i} :=
      MeasureTheory.measure_union_le _ _
    have htop1 : p.toOuterMeasure (E j) ≠ ⊤ := pmf_toOuterMeasure_ne_top p _
    have htop2 : p.toOuterMeasure {a | ∃ i ∈ S', a ∈ E i} ≠ ⊤ := pmf_toOuterMeasure_ne_top p _
    have hreal : (p.toOuterMeasure (E j ∪ {a | ∃ i ∈ S', a ∈ E i})).toReal ≤
        (p.toOuterMeasure (E j)).toReal + (p.toOuterMeasure {a | ∃ i ∈ S', a ∈ E i}).toReal := by
      rw [← ENNReal.toReal_add htop1 htop2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop1, htop2⟩) hle
    linarith

/-- Per-vertex Hoeffding tail bound for `ustPivotAvg` over `τ ≥ 1` i.i.d. spanning trees of `G_⋆`.
-/
theorem ustPivotAvg_tail_le (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) {τ : ℕ} (hτ : 0 < τ)
    {γ : ℝ} (hγ : 0 ≤ γ) (v : V) :
    let p := (G.augmentedGraph α hα).spanningTreePMF (G.augmentedGraph_connected α hα)
    ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p)).toOuterMeasure
      {samples | γ ≤ |G.ustPivotAvg hα τ samples v - G.forestMatrix α v v|}).toReal ≤
      2 * Real.exp (-2 * (τ : ℝ) * γ ^ 2) := by
  classical
  intro p
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  set score : Fin τ → (G.augmentedGraph α hα).SpanningTree → ℝ :=
    fun _ T ↦ if T.graph.Adj none (some v) then 1 else 0
  have hscore : ∀ i T, T ∈ p.support → score i T ∈ Set.Icc (0 : ℝ) 1 := fun _ T _ ↦ by
    dsimp only [score]; split_ifs <;> simp
  have hhoef := pi_sum_abs_sub_mean_ge_card_mul (p := fun _ : Fin τ ↦ p) (score := score) hscore hγ
  have hmean : ∑ _i : Fin τ, ∑ T : (G.augmentedGraph α hα).SpanningTree,
      (p T).toReal * score _i T = (τ : ℝ) * G.forestMatrix α v v := by
    have h1 : ∑ T : (G.augmentedGraph α hα).SpanningTree, (p T).toReal * score ⟨0, hτ⟩ T =
        G.forestMatrix α v v := by
      simpa only [p, score] using G.augmented_pivot_edge_prob_eq_forestMatrix_diag hα v
    have h2 : ∀ i : Fin τ, ∑ T : (G.augmentedGraph α hα).SpanningTree, (p T).toReal * score i T =
        G.forestMatrix α v v := fun _ ↦ h1
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hevent : {samples : Fin τ → (G.augmentedGraph α hα).SpanningTree |
        γ ≤ |G.ustPivotAvg hα τ samples v - G.forestMatrix α v v|} =
      {samples | (Fintype.card (Fin τ) : ℝ) * γ ≤
        |(∑ i : Fin τ, score i (samples i)) -
          ∑ i : Fin τ, ∑ T : (G.augmentedGraph α hα).SpanningTree, (p T).toReal * score i T|} := by
    ext samples
    simp only [Set.mem_ofPred_eq, hmean, Fintype.card_fin]
    have hdiff : (∑ i : Fin τ, score i (samples i)) - (τ : ℝ) * G.forestMatrix α v v =
        (τ : ℝ) * (G.ustPivotAvg hα τ samples v - G.forestMatrix α v v) := by
      rw [G.ustPivotAvg_eq]
      simp only [score]
      field_simp [hτ_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos hτ_pos]
    exact (mul_le_mul_iff_right₀ hτ_pos).symm
  rw [hevent]
  simpa only [Fintype.card_fin] using hhoef

/-- Simultaneous union-bound guarantee for `ustPivotAvg` across all vertices `v ∈ V`:
whenever `τ ≥ log(2 n / δ) / (2 γ²)` (`τ ≥ 1`, `γ > 0`, `δ > 0`), the probability that *any*
vertex `v ∈ V` deviates from `Ω_α[v, v]` by at least `γ` is at most `δ`. -/
theorem ustPivotAvg_union_tail_le (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) {τ : ℕ} (hτ : 0 < τ)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hτ_ge : Real.log (2 * (Fintype.card V : ℝ) / δ) / (2 * γ ^ 2) ≤ (τ : ℝ)) :
    let p := (G.augmentedGraph α hα).spanningTreePMF (G.augmentedGraph_connected α hα)
    ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p)).toOuterMeasure
      {samples | ∃ v : V, γ ≤ |G.ustPivotAvg hα τ samples v - G.forestMatrix α v v|}).toReal ≤
      δ := by
  intro p
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    have hempty : {samples : Fin τ → (G.augmentedGraph α hα).SpanningTree |
        ∃ v : V, γ ≤ |G.ustPivotAvg hα τ samples v - G.forestMatrix α v v|} = ∅ := by
      ext _; simp
    rw [hempty]
    simp [hδ.le]
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hset : {samples : Fin τ → (G.augmentedGraph α hα).SpanningTree |
        ∃ v : V, γ ≤ |G.ustPivotAvg hα τ samples v - G.forestMatrix α v v|} =
      {samples | ∃ v ∈ (Finset.univ : Finset V),
        samples ∈ {s | γ ≤ |G.ustPivotAvg hα τ s v - G.forestMatrix α v v|}} := by
      ext s; simp
    rw [hset]
    have hunion := toOuterMeasure_union_finset_le (Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p))
      Finset.univ (fun v ↦ {s | γ ≤ |G.ustPivotAvg hα τ s v - G.forestMatrix α v v|})
    have hsum_le : ∑ v : V, ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p)).toOuterMeasure
          {s | γ ≤ |G.ustPivotAvg hα τ s v - G.forestMatrix α v v|}).toReal ≤
        (Fintype.card V : ℝ) * (2 * Real.exp (-2 * (τ : ℝ) * γ ^ 2)) := by
      calc
        ∑ v : V, ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p)).toOuterMeasure
              {s | γ ≤ |G.ustPivotAvg hα τ s v - G.forestMatrix α v v|}).toReal
            ≤ ∑ _v : V, 2 * Real.exp (-2 * (τ : ℝ) * γ ^ 2) :=
              Finset.sum_le_sum fun v _ ↦ G.ustPivotAvg_tail_le hα hτ hγ.le v
        _ = (Fintype.card V : ℝ) * (2 * Real.exp (-2 * (τ : ℝ) * γ ^ 2)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hexp_le : 2 * (Fintype.card V : ℝ) * Real.exp (-2 * (τ : ℝ) * γ ^ 2) ≤ δ := by
      have hden_pos : 0 < 2 * γ ^ 2 := by positivity
      have hmul : Real.log (2 * (Fintype.card V : ℝ) / δ) ≤ 2 * (τ : ℝ) * γ ^ 2 := by
        have := (div_le_iff₀ hden_pos).mp hτ_ge
        linarith
      have hneg : -2 * (τ : ℝ) * γ ^ 2 ≤ -Real.log (2 * (Fintype.card V : ℝ) / δ) := by linarith
      have h1 : Real.exp (-2 * (τ : ℝ) * γ ^ 2) ≤
          Real.exp (-Real.log (2 * (Fintype.card V : ℝ) / δ)) := Real.exp_le_exp.mpr hneg
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (Fintype.card V : ℝ))
      rwa [mul_div_cancel₀ _ (by positivity : 2 * (Fintype.card V : ℝ) ≠ 0)] at h2
    linarith

/-! ### 3. Algorithm 1 & Theorem 1 (`alg:approx-diag-omega`, `thm:time-approx`) -/

/-- Literal output of **Algorithm 1 Line 13** (`main.tex:647`):
`R[v] / τ - x̃(u⋆) + 2 x̃(v)`. -/
noncomputable def alg1LiteralEstimate (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (τ : ℕ)
    (samples : Fin τ → (G.augmentedGraph α hα).SpanningTree) (xTilde : Option V → ℝ) (v : V) : ℝ :=
  G.ustPivotAvg hα τ samples v - xTilde none + 2 * xTilde (some v)

/-- Bias-corrected Algorithm 1 output targeting `diag(Ω_α)`:
`(R[v] / τ - x̃(u⋆) + 2 x̃(v)) + (n + 2) / (n + 1)²`. -/
noncomputable def alg1CorrectedEstimate (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (τ : ℕ)
    (samples : Fin τ → (G.augmentedGraph α hα).SpanningTree) (xTilde : Option V → ℝ) (v : V) : ℝ :=
  G.alg1LiteralEstimate hα τ samples xTilde v +
    ((Fintype.card V : ℝ) + 2) / ((Fintype.card V : ℝ) + 1) ^ 2

/-- **Theorem 1 (literal Line 13 targets `diag(L_⋆†|_V)`)**:
under `0 < κ < 1`, `0 < ε`, `0 < δ`, `τ ≥ log(2n/δ) / (2 (1 - κ)² ε²)` (`τ ≥ 1`), and solver
accuracy `‖x̃ - x‖_∞ ≤ κ ε / 3` (which follows from relative `L_⋆`-error `η` via
`solver_err_infNorm_le_of_augmentedLaplacian`), Algorithm 1 Line 13 approximates
`(L_⋆†)[some v, some v]` within `± ε` simultaneously for all `v ∈ V` with failure probability at
most `δ`. -/
theorem theorem1_alg1_literal_approx_pinv_diag (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {τ : ℕ} (hτ : 0 < τ) {κ ε δ : ℝ} (hκ1 : κ < 1) (hε : 0 < ε) (hδ : 0 < δ)
    (hτ_ge : Real.log (2 * (Fintype.card V : ℝ) / δ) / (2 * ((1 - κ) * ε) ^ 2) ≤ (τ : ℝ))
    {xTilde : Option V → ℝ} (hx : ‖xTilde - G.pivotColumnSolution hα‖ ≤ κ * ε / 3) :
    let p := (G.augmentedGraph α hα).spanningTreePMF (G.augmentedGraph_connected α hα)
    ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p)).toOuterMeasure
      {samples | ∃ v : V, ε < |G.alg1LiteralEstimate hα τ samples xTilde v -
        (G.augmentedGraph α hα).laplacian.pinv (some v) (some v)|}).toReal ≤ δ := by
  intro p
  have hγ_pos : 0 < (1 - κ) * ε := mul_pos (by linarith) hε
  have hsub : {samples : Fin τ → (G.augmentedGraph α hα).SpanningTree |
        ∃ v : V, ε < |G.alg1LiteralEstimate hα τ samples xTilde v -
          (G.augmentedGraph α hα).laplacian.pinv (some v) (some v)|} ⊆
      {samples | ∃ v : V, (1 - κ) * ε ≤ |G.ustPivotAvg hα τ samples v - G.forestMatrix α v v|} := by
    intro samples ⟨v, hv⟩
    refine ⟨v, ?_⟩
    by_contra hlt
    push Not at hlt
    have herr_none : |xTilde none - G.pivotColumnSolution hα none| ≤ κ * ε / 3 :=
      (norm_le_pi_norm (xTilde - G.pivotColumnSolution hα) none).trans hx
    have herr_v : |xTilde (some v) - G.pivotColumnSolution hα (some v)| ≤ κ * ε / 3 :=
      (norm_le_pi_norm (xTilde - G.pivotColumnSolution hα) (some v)).trans hx
    have hid : G.alg1LiteralEstimate hα τ samples xTilde v -
          (G.augmentedGraph α hα).laplacian.pinv (some v) (some v) =
        (G.ustPivotAvg hα τ samples v - G.forestMatrix α v v) -
          (xTilde none - G.pivotColumnSolution hα none) +
          2 * (xTilde (some v) - G.pivotColumnSolution hα (some v)) := by
      unfold alg1LiteralEstimate
      rw [G.augmentedLaplacian_pinv_some_some hα v v, G.pivotColumnSolution_none hα,
        G.pivotColumnSolution_some hα]
      ring
    have htri : |G.alg1LiteralEstimate hα τ samples xTilde v -
          (G.augmentedGraph α hα).laplacian.pinv (some v) (some v)| ≤
        |G.ustPivotAvg hα τ samples v - G.forestMatrix α v v| +
          |xTilde none - G.pivotColumnSolution hα none| +
          2 * |xTilde (some v) - G.pivotColumnSolution hα (some v)| := by
      rw [hid]
      calc
        |(G.ustPivotAvg hα τ samples v - G.forestMatrix α v v) -
            (xTilde none - G.pivotColumnSolution hα none) +
            2 * (xTilde (some v) - G.pivotColumnSolution hα (some v))|
            ≤ |(G.ustPivotAvg hα τ samples v - G.forestMatrix α v v) -
                (xTilde none - G.pivotColumnSolution hα none)| +
              |2 * (xTilde (some v) - G.pivotColumnSolution hα (some v))| := abs_add_le _ _
        _ ≤ |G.ustPivotAvg hα τ samples v - G.forestMatrix α v v| +
              |xTilde none - G.pivotColumnSolution hα none| +
              2 * |xTilde (some v) - G.pivotColumnSolution hα (some v)| := by
              have h1 := abs_sub (G.ustPivotAvg hα τ samples v - G.forestMatrix α v v)
                (xTilde none - G.pivotColumnSolution hα none)
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
    linarith
  have hmono : ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p)).toOuterMeasure
        {samples | ∃ v : V, ε < |G.alg1LiteralEstimate hα τ samples xTilde v -
          (G.augmentedGraph α hα).laplacian.pinv (some v) (some v)|}).toReal ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p)).toOuterMeasure
        {samples | ∃ v : V,
          (1 - κ) * ε ≤ |G.ustPivotAvg hα τ samples v - G.forestMatrix α v v|}).toReal := by
    refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) ?_
    exact MeasureTheory.measure_mono hsub
  exact hmono.trans (G.ustPivotAvg_union_tail_le hα hτ hγ_pos hδ hτ_ge)

/-- **Theorem 1 (bias-corrected Line 13 targets `diag(Ω_α)`)**:
adding `(n + 2) / (n + 1)²` to Algorithm 1 Line 13 yields an `(ε, δ)`-approximation of
`diag(Ω_α)` simultaneously for all `v ∈ V` with failure probability at most `δ`. -/
theorem theorem1_alg1_corrected_approx_forestMatrix_diag (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {τ : ℕ} (hτ : 0 < τ) {κ ε δ : ℝ} (hκ1 : κ < 1) (hε : 0 < ε) (hδ : 0 < δ)
    (hτ_ge : Real.log (2 * (Fintype.card V : ℝ) / δ) / (2 * ((1 - κ) * ε) ^ 2) ≤ (τ : ℝ))
    {xTilde : Option V → ℝ} (hx : ‖xTilde - G.pivotColumnSolution hα‖ ≤ κ * ε / 3) :
    let p := (G.augmentedGraph α hα).spanningTreePMF (G.augmentedGraph_connected α hα)
    ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p)).toOuterMeasure
      {samples | ∃ v : V, ε < |G.alg1CorrectedEstimate hα τ samples xTilde v -
        G.forestMatrix α v v|}).toReal ≤ δ := by
  have heq : ∀ samples v,
      G.alg1CorrectedEstimate hα τ samples xTilde v - G.forestMatrix α v v =
        G.alg1LiteralEstimate hα τ samples xTilde v -
          (G.augmentedGraph α hα).laplacian.pinv (some v) (some v) := by
    intro samples v
    unfold alg1CorrectedEstimate
    rw [G.augmentedLaplacian_pinv_some_some hα v v]
    ring
  simpa only [heq] using G.theorem1_alg1_literal_approx_pinv_diag hα hτ hκ1 hε hδ hτ_ge hx

/-- **Theorem 1 (direct UST estimator for `diag(Ω_α)`, solver-free sharp form)**:
because `r_{G_⋆}(u⋆, v) = Ω_α[v, v]` directly (`augmented_effRes_pivot`), returning `R[v] / τ`
directly with `τ ≥ log(2n/δ) / (2 ε²)` already achieves simultaneous `± ε` accuracy on all
`diag(Ω_α)` with failure probability at most `δ`. -/
theorem theorem1_direct_ust_approx_forestMatrix_diag (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    {τ : ℕ} (hτ : 0 < τ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hτ_ge : Real.log (2 * (Fintype.card V : ℝ) / δ) / (2 * ε ^ 2) ≤ (τ : ℝ)) :
    let p := (G.augmentedGraph α hα).spanningTreePMF (G.augmentedGraph_connected α hα)
    ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p)).toOuterMeasure
      {samples | ∃ v : V, ε ≤ |G.ustPivotAvg hα τ samples v - G.forestMatrix α v v|}).toReal ≤
      δ :=
  G.ustPivotAvg_union_tail_le hα hτ hε hδ hτ_ge

/-- **Theorem 1 expected UST work bound (`main.tex:717-718`)**:
under `n ≤ c * α * vol(G)` (`α ≥ 0`) and `τ = ⌈log(2n/δ) / (2 (1 - κ)² ε²)⌉`, the total expected
Wilson random-walk steps across all `τ` calls is at most
`(log(2n/δ) / (2 (1 - κ)² ε²) + 1) * ((1 + c) * α * vol(G))`. -/
theorem theorem1_expected_ust_work_le (G : WeightedGraph V) {α c κ ε δ : ℝ}
    (hα : 0 ≤ α) (hc : (Fintype.card V : ℝ) ≤ c * α * G.volume)
    {τ : ℕ} (hτ_le : (τ : ℝ) ≤ Real.log (2 * (Fintype.card V : ℝ) / δ) /
      (2 * ((1 - κ) * ε) ^ 2) + 1) :
    (τ : ℝ) * (G.augmentedGraph α hα).wilsonExpectedSteps none ≤
      (Real.log (2 * (Fintype.card V : ℝ) / δ) / (2 * ((1 - κ) * ε) ^ 2) + 1) *
        ((1 + c) * α * G.volume) := by
  have hstep : (G.augmentedGraph α hα).wilsonExpectedSteps none ≤ (1 + c) * α * G.volume := by
    have h1 := G.augmented_wilsonExpectedSteps_le hα
    linarith
  have hstep_nn : 0 ≤ (G.augmentedGraph α hα).wilsonExpectedSteps none := by
    rw [(G.augmentedGraph α hα).wilsonExpectedSteps_eq_sum_weightedDegree_mul_effRes
      (G.augmentedGraph_connected α hα) none]
    exact Finset.sum_nonneg fun v _ ↦
      mul_nonneg ((G.augmentedGraph α hα).weightedDegree_nonneg v)
        ((G.augmentedGraph α hα).effRes_nonneg none v)
  have hbound_nn : 0 ≤ (1 + c) * α * G.volume := hstep_nn.trans hstep
  calc
    (τ : ℝ) * (G.augmentedGraph α hα).wilsonExpectedSteps none
        ≤ (τ : ℝ) * ((1 + c) * α * G.volume) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg τ)
    _ ≤ (Real.log (2 * (Fintype.card V : ℝ) / δ) / (2 * ((1 - κ) * ε) ^ 2) + 1) *
          ((1 + c) * α * G.volume) :=
          mul_le_mul_of_nonneg_right hτ_le hbound_nn

/-! ### 4. Proposition 1 (`effres:time-complexity`, `main.tex:464-472`) -/

/-- Empirical average of `signedPathEstimator` over `τ` independent spanning trees of `G`. -/
noncomputable def signedPathAvg (G : WeightedGraph V) {u v : V} (p : G.supportGraph.Walk u v)
    (τ : ℕ) (samples : Fin τ → G.SpanningTree) : ℝ :=
  (∑ i : Fin τ, G.signedPathEstimator p (samples i)) / (τ : ℝ)

omit [DecidableEq V] in
/-- Exact reconstruction identity for `L†[v, v]` from `r(u, v)` and the `u`-th column `x = L† e_u`
(`main.tex:477-479`): `L†[v, v] = r(u, v) - x(u) + 2 x(v)`. -/
theorem laplacian_pinv_diag_eq_effRes_sub_col (G : WeightedGraph V) (u v : V) :
    G.laplacian.pinv v v =
      G.effRes u v - G.laplacian.pinv u u + 2 * G.laplacian.pinv u v := by
  rw [effRes_eq]
  ring

/-- Per-vertex Hoeffding tail bound for `signedPathAvg` on a connected weighted graph with all
edge weights `≥ 1`. -/
theorem signedPathAvg_tail_le {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    (hw1 : ∀ x y : V, G.supportGraph.Adj x y → 1 ≤ G.weight x y)
    {u v : V} (p : G.supportGraph.Walk u v) (hp_le : p.length ≤ G.eccentricity u)
    {τ : ℕ} (hτ : 0 < τ) {γ : ℝ} (hγ : 0 ≤ γ) :
    let μ := G.spanningTreePMF hconn
    ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ μ)).toOuterMeasure
      {samples | γ ≤ |G.signedPathAvg p τ samples - G.effRes u v|}).toReal ≤
      2 * Real.exp (-(τ : ℝ) * γ ^ 2 / (2 * (G.eccentricity u : ℝ) ^ 2)) := by
  intro μ
  set D : ℝ := (G.eccentricity u : ℝ)
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  set score : Fin τ → G.SpanningTree → ℝ := fun _ T ↦ G.signedPathEstimator p T + D
  have hscore : ∀ i T, T ∈ μ.support → score i T ∈ Set.Icc (0 : ℝ) (2 * D) := by
    intro _ T _
    have habs : |G.signedPathEstimator p T| ≤ D :=
      (G.abs_signedPathEstimator_le_length hw1 p T).trans (Nat.cast_le.mpr hp_le)
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have hhoef := pi_sum_abs_sub_mean_ge (p := fun _ : Fin τ ↦ μ) (score := score)
    (bound := 2 * D) (ε := (τ : ℝ) * γ) (by positivity) hscore (by positivity)
  have hpmf1 : ∑ T : G.SpanningTree, (μ T).toReal = 1 :=
    Cslib.Probability.PMF.sum_toReal μ
  have hmean_single : ∀ i : Fin τ,
      ∑ T : G.SpanningTree, (μ T).toReal * score i T = G.effRes u v + D := by
    intro _
    simp only [score, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpmf1, one_mul]
    congr 1
    exact G.kirchhoff_signedPath_expect hconn p
  have hmean : ∑ i : Fin τ, ∑ T : G.SpanningTree, (μ T).toReal * score i T =
      (τ : ℝ) * (G.effRes u v + D) := by
    simp_rw [hmean_single]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hevent : {samples : Fin τ → G.SpanningTree |
        γ ≤ |G.signedPathAvg p τ samples - G.effRes u v|} =
      {samples | (τ : ℝ) * γ ≤
        |(∑ i : Fin τ, score i (samples i)) -
          ∑ i : Fin τ, ∑ T : G.SpanningTree, (μ T).toReal * score i T|} := by
    ext samples
    simp only [Set.mem_ofPred_eq, hmean]
    have hdiff : (∑ i : Fin τ, score i (samples i)) - (τ : ℝ) * (G.effRes u v + D) =
        (τ : ℝ) * (G.signedPathAvg p τ samples - G.effRes u v) := by
      unfold signedPathAvg
      simp only [score, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hτ_pos.ne']
      ring
    rw [hdiff, abs_mul, abs_of_pos hτ_pos]
    exact (mul_le_mul_iff_right₀ hτ_pos).symm
  rw [hevent]
  refine hhoef.trans_eq ?_
  simp only [Fintype.card_fin]
  congr 2
  by_cases hD0 : D = 0
  · simp [hD0]
  · field_simp [hτ_pos.ne', hD0]

/-- **Proposition 1 (accuracy guarantee)** (`effres:time-complexity`, `main.tex:464-472`):
on any connected weighted graph `G` with all positive edge weights `≥ 1`, pivot `u : V`, shortest
paths `paths v : G.supportGraph.Walk u v` of length `≤ ecc(u)`, solver vector `x̃` approximating
`L† e_u` within `‖x̃ - L† e_u‖_∞ ≤ κ ε / 3`, and
`τ ≥ 2 * ecc(u)² * log(2 n / δ) / ((1 - κ)² * ε²)` (`τ ≥ 1`, `ecc(u) ≥ 1`), the diagonal estimator
`signedPathAvg G (paths v) τ samples - x̃ u + 2 x̃ v` approximates `L†[v, v]` within `± ε`
simultaneously for all `v ∈ V` with failure probability at most `δ`. -/
theorem proposition1_approx_laplacian_pinv_diag {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected)
    (hw1 : ∀ x y : V, G.supportGraph.Adj x y → 1 ≤ G.weight x y)
    (u : V) (hecc : 1 ≤ G.eccentricity u)
    (paths : ∀ v : V, G.supportGraph.Walk u v)
    (hpaths : ∀ v : V, (paths v).length ≤ G.eccentricity u)
    {τ : ℕ} (hτ : 0 < τ) {κ ε δ : ℝ} (hκ1 : κ < 1) (hε : 0 < ε) (hδ : 0 < δ)
    (hτ_ge : 2 * (G.eccentricity u : ℝ) ^ 2 * Real.log (2 * (Fintype.card V : ℝ) / δ) /
      (((1 - κ) * ε) ^ 2) ≤ (τ : ℝ))
    {xTilde : V → ℝ} (hx : ‖xTilde - (G.laplacian.pinv *ᵥ Pi.single u (1 : ℝ))‖ ≤ κ * ε / 3) :
    let μ := G.spanningTreePMF hconn
    ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ μ)).toOuterMeasure
      {samples | ∃ v : V, ε < |(G.signedPathAvg (paths v) τ samples - xTilde u + 2 * xTilde v) -
        G.laplacian.pinv v v|}).toReal ≤ δ := by
  intro μ
  have hγ_pos : 0 < (1 - κ) * ε := mul_pos (by linarith) hε
  have hD_pos : (0 : ℝ) < (G.eccentricity u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr hconn.nonempty)
  have hcol : ∀ w : V, (G.laplacian.pinv *ᵥ Pi.single u (1 : ℝ)) w = G.laplacian.pinv u w := by
    intro w
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      G.isSymm_laplacian_pinv.apply]
  have hsub : {samples : Fin τ → G.SpanningTree |
        ∃ v : V, ε < |(G.signedPathAvg (paths v) τ samples - xTilde u + 2 * xTilde v) -
          G.laplacian.pinv v v|} ⊆
      {samples | ∃ v ∈ (Finset.univ : Finset V),
        samples ∈ {s | (1 - κ) * ε ≤ |G.signedPathAvg (paths v) τ s - G.effRes u v|}} := by
    intro samples ⟨v, hv⟩
    refine ⟨v, Finset.mem_univ v, ?_⟩
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have herr_u : |xTilde u - G.laplacian.pinv u u| ≤ κ * ε / 3 := by
      simpa only [Pi.sub_apply, hcol u, Real.norm_eq_abs] using
        (norm_le_pi_norm (xTilde - (G.laplacian.pinv *ᵥ Pi.single u (1 : ℝ))) u).trans hx
    have herr_v : |xTilde v - G.laplacian.pinv u v| ≤ κ * ε / 3 := by
      simpa only [Pi.sub_apply, hcol v, Real.norm_eq_abs] using
        (norm_le_pi_norm (xTilde - (G.laplacian.pinv *ᵥ Pi.single u (1 : ℝ))) v).trans hx
    have hid : (G.signedPathAvg (paths v) τ samples - xTilde u + 2 * xTilde v) -
          G.laplacian.pinv v v =
        (G.signedPathAvg (paths v) τ samples - G.effRes u v) -
          (xTilde u - G.laplacian.pinv u u) +
          2 * (xTilde v - G.laplacian.pinv u v) := by
      rw [G.laplacian_pinv_diag_eq_effRes_sub_col u v]
      ring
    have htri : |(G.signedPathAvg (paths v) τ samples - xTilde u + 2 * xTilde v) -
          G.laplacian.pinv v v| ≤
        |G.signedPathAvg (paths v) τ samples - G.effRes u v| +
          |xTilde u - G.laplacian.pinv u u| + 2 * |xTilde v - G.laplacian.pinv u v| := by
      rw [hid]
      calc
        |(G.signedPathAvg (paths v) τ samples - G.effRes u v) -
            (xTilde u - G.laplacian.pinv u u) + 2 * (xTilde v - G.laplacian.pinv u v)|
            ≤ |(G.signedPathAvg (paths v) τ samples - G.effRes u v) -
                (xTilde u - G.laplacian.pinv u u)| +
              |2 * (xTilde v - G.laplacian.pinv u v)| := abs_add_le _ _
        _ ≤ |G.signedPathAvg (paths v) τ samples - G.effRes u v| +
              |xTilde u - G.laplacian.pinv u u| + 2 * |xTilde v - G.laplacian.pinv u v| := by
              have h1 := abs_sub (G.signedPathAvg (paths v) τ samples - G.effRes u v)
                (xTilde u - G.laplacian.pinv u u)
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
    linarith
  have hmono : ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ μ)).toOuterMeasure
        {samples | ∃ v : V, ε < |(G.signedPathAvg (paths v) τ samples - xTilde u + 2 * xTilde v) -
          G.laplacian.pinv v v|}).toReal ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ μ)).toOuterMeasure
        {samples | ∃ v ∈ (Finset.univ : Finset V),
          samples ∈ {s | (1 - κ) * ε ≤ |G.signedPathAvg (paths v) τ s - G.effRes u v|}}).toReal :=
    ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  have hunion := toOuterMeasure_union_finset_le (Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ μ))
    Finset.univ (fun v ↦ {s | (1 - κ) * ε ≤ |G.signedPathAvg (paths v) τ s - G.effRes u v|})
  have hsum_le : ∑ v : V, ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ μ)).toOuterMeasure
        {s | (1 - κ) * ε ≤ |G.signedPathAvg (paths v) τ s - G.effRes u v|}).toReal ≤
      (Fintype.card V : ℝ) *
        (2 * Real.exp (-(τ : ℝ) * ((1 - κ) * ε) ^ 2 / (2 * (G.eccentricity u : ℝ) ^ 2))) := by
    calc
      ∑ v : V, ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ μ)).toOuterMeasure
            {s | (1 - κ) * ε ≤ |G.signedPathAvg (paths v) τ s - G.effRes u v|}).toReal
          ≤ ∑ _v : V,
              2 * Real.exp (-(τ : ℝ) * ((1 - κ) * ε) ^ 2 / (2 * (G.eccentricity u : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun v _ ↦ G.signedPathAvg_tail_le hconn hw1 (paths v) (hpaths v)
              hτ hγ_pos.le
      _ = (Fintype.card V : ℝ) *
            (2 * Real.exp (-(τ : ℝ) * ((1 - κ) * ε) ^ 2 / (2 * (G.eccentricity u : ℝ) ^ 2))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hexp_le : 2 * (Fintype.card V : ℝ) *
      Real.exp (-(τ : ℝ) * ((1 - κ) * ε) ^ 2 / (2 * (G.eccentricity u : ℝ) ^ 2)) ≤ δ := by
    have hmul : Real.log (2 * (Fintype.card V : ℝ) / δ) ≤
        (τ : ℝ) * ((1 - κ) * ε) ^ 2 / (2 * (G.eccentricity u : ℝ) ^ 2) := by
      have h1 := (div_le_iff₀ (by positivity : 0 < ((1 - κ) * ε) ^ 2)).mp hτ_ge
      rw [le_div_iff₀ (by positivity : 0 < 2 * (G.eccentricity u : ℝ) ^ 2)]
      linarith
    have hneg : -(τ : ℝ) * ((1 - κ) * ε) ^ 2 / (2 * (G.eccentricity u : ℝ) ^ 2) ≤
        -Real.log (2 * (Fintype.card V : ℝ) / δ) := by
      have : -(τ : ℝ) * ((1 - κ) * ε) ^ 2 / (2 * (G.eccentricity u : ℝ) ^ 2) =
          -((τ : ℝ) * ((1 - κ) * ε) ^ 2 / (2 * (G.eccentricity u : ℝ) ^ 2)) := by ring
      linarith
    have h1 := Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (Fintype.card V : ℝ))
    rwa [mul_div_cancel₀ _ (by positivity : 2 * (Fintype.card V : ℝ) ≠ 0)] at h2
  linarith

omit [DecidableEq V] in
/-- On any connected weighted graph with `|V| ≥ 2` and edge weights `≥ 1`, `n ≤ vol(G)`. -/
theorem card_le_volume_of_connected_one_le_weight {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) (hcard : 2 ≤ Fintype.card V)
    (hw1 : ∀ x y : V, G.supportGraph.Adj x y → 1 ≤ G.weight x y) :
    (Fintype.card V : ℝ) ≤ G.volume := by
  have hdeg : ∀ v : V, 1 ≤ G.weightedDegree v := by
    intro v
    have hex : ∃ w : V, w ≠ v := by
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_ne v
    obtain ⟨w, hwv⟩ := hex
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact False.elim (hwv rfl)
    | @cons _ y _ hvy _ =>
      rw [weightedDegree_eq_sum]
      exact (hw1 v y hvy).trans
        (Finset.single_le_sum (fun z _ ↦ G.weight_nonneg v z) (Finset.mem_univ y))
  rw [volume_eq_sum_weightedDegree]
  calc
    (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    _ ≤ ∑ v : V, G.weightedDegree v := Finset.sum_le_sum fun v _ ↦ hdeg v

/-- **Proposition 1 (expected UST work bound)** (`effres:time-complexity`, `main.tex:469-471`):
for `τ ≤ 2 ecc(u)² log(2 n / δ) / ((1 - κ)² ε²) + 1` on a connected weighted graph with `|V| ≥ 2`
and weights `≥ 1`, total expected Wilson steps satisfy
`τ * wilsonExpectedSteps G u ≤ (2 / (1 - κ)² * log(2 vol(G) / δ) / ε² + 1) * vol(G) * ecc(u)³`
(which is `O(vol(G) * ecc³(u) * ε⁻² * log(vol(G) / δ))`). -/
theorem proposition1_expected_ust_work_le {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) (hcard : 2 ≤ Fintype.card V)
    (hw1 : ∀ x y : V, G.supportGraph.Adj x y → 1 ≤ G.weight x y)
    (u : V) (hecc : 1 ≤ G.eccentricity u)
    {κ ε δ : ℝ} (hκ1 : κ < 1) (hε : 0 < ε) (hδ : 0 < δ) {τ : ℕ}
    (hτ_le : (τ : ℝ) ≤ 2 * (G.eccentricity u : ℝ) ^ 2 * Real.log (2 * (Fintype.card V : ℝ) / δ) /
      (((1 - κ) * ε) ^ 2) + 1) :
    (τ : ℝ) * G.wilsonExpectedSteps u ≤
      (2 / (1 - κ) ^ 2 * Real.log (2 * G.volume / δ) * ε⁻¹ ^ 2 + 1) *
        (G.volume * (G.eccentricity u : ℝ) ^ 3) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hn_le_vol : (Fintype.card V : ℝ) ≤ G.volume :=
    G.card_le_volume_of_connected_one_le_weight hconn hcard hw1
  have hlog_le : Real.log (2 * (Fintype.card V : ℝ) / δ) ≤ Real.log (2 * G.volume / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have h1_le_ecc : (1 : ℝ) ≤ (G.eccentricity u : ℝ) := by exact_mod_cast hecc
  have h1_le_ecc2 : (1 : ℝ) ≤ (G.eccentricity u : ℝ) ^ 2 := by nlinarith
  have hstep := G.wilsonExpectedSteps_le_volume_mul_eccentricity hconn hw1 u
  have hstep_nn : 0 ≤ G.wilsonExpectedSteps u := by
    rw [G.wilsonExpectedSteps_eq_sum_weightedDegree_mul_effRes hconn u]
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.weightedDegree_nonneg v) (G.effRes_nonneg u v)
  have hvol_nn : 0 ≤ G.volume := G.volume_nonneg
  have hτ_le' : (τ : ℝ) ≤
      (2 / (1 - κ) ^ 2 * Real.log (2 * G.volume / δ) * ε⁻¹ ^ 2 + 1) *
        (G.eccentricity u : ℝ) ^ 2 := by
    have hterm : 2 * (G.eccentricity u : ℝ) ^ 2 * Real.log (2 * (Fintype.card V : ℝ) / δ) /
        (((1 - κ) * ε) ^ 2) ≤
        2 / (1 - κ) ^ 2 * Real.log (2 * G.volume / δ) * ε⁻¹ ^ 2 * (G.eccentricity u : ℝ) ^ 2 := by
      have heq : 2 * (G.eccentricity u : ℝ) ^ 2 * Real.log (2 * (Fintype.card V : ℝ) / δ) /
          (((1 - κ) * ε) ^ 2) =
          2 / (1 - κ) ^ 2 * Real.log (2 * (Fintype.card V : ℝ) / δ) * ε⁻¹ ^ 2 *
            (G.eccentricity u : ℝ) ^ 2 := by
        have h1κ : (1 - κ) ≠ 0 := by linarith
        field_simp [h1κ, hε.ne']
      rw [heq]
      have hfac : 0 ≤ 2 / (1 - κ) ^ 2 := by positivity
      have hfac2 : 0 ≤ ε⁻¹ ^ 2 * (G.eccentricity u : ℝ) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlog_le hfac]
    nlinarith
  calc
    (τ : ℝ) * G.wilsonExpectedSteps u
        ≤ (τ : ℝ) * (G.volume * (G.eccentricity u : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg τ)
    _ ≤ ((2 / (1 - κ) ^ 2 * Real.log (2 * G.volume / δ) * ε⁻¹ ^ 2 + 1) *
          (G.eccentricity u : ℝ) ^ 2) * (G.volume * (G.eccentricity u : ℝ)) :=
          mul_le_mul_of_nonneg_right hτ_le' (mul_nonneg hvol_nn (Nat.cast_nonneg _))
    _ = (2 / (1 - κ) ^ 2 * Real.log (2 * G.volume / δ) * ε⁻¹ ^ 2 + 1) *
          (G.volume * (G.eccentricity u : ℝ) ^ 3) := by ring

end WeightedGraph

/-! ### 5. Corollary 2: Unweighted Running-Time Bounds (`main.tex:725-730`) -/

/-- **Corollary 2 (part 1, `main.tex:725-728`)**: for an unweighted graph with `n ≥ 2` vertices,
`m ≥ 1` edges, `δ = 1 / n`, `0 < ε < 1`, constant `α > 0`, `c ≥ 0`, `κ ∈ (0, 1)`, and
`1 ≤ n ≤ c * α * (2 * m)`, both the solver factor `m * √(log n) * log(1 / η)` and the UST work
`(log(2 n / δ) / (2 (1 - κ)² ε²) + 1) * (1 + c) * α * (2 m)` are explicitly bounded by multiples of
`m * (√(log n) * log(n / ε) + ε⁻² * log n)`. -/
theorem corollary2_unweighted_time_bound {n m : ℕ} {α c κ ε : ℝ}
    (hn : 3 ≤ n) (hm : 1 ≤ m) (hm_le : (m : ℝ) ≤ (n : ℝ) ^ 2)
    (hα : 0 < α) (hc : 0 ≤ c) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let δ : ℝ := 1 / (n : ℝ)
    let η : ℝ := κ * ε / (6 * Real.sqrt (α * (c + 2) * (2 * (m : ℝ))))
    let Csol : ℝ := max 1 (Real.log (6 * Real.sqrt (2 * α * (c + 2)) / κ) + 1)
    let Cust : ℝ := (2 * (1 + c) * α) * (2 / (1 - κ) ^ 2 + 1)
    (m : ℝ) * Real.sqrt (Real.log n) * Real.log (1 / η) ≤
        Csol * ((m : ℝ) * (Real.sqrt (Real.log n) * Real.log ((n : ℝ) / ε))) ∧
      (Real.log (2 * (n : ℝ) / δ) / (2 * ((1 - κ) * ε) ^ 2) + 1) *
          ((1 + c) * α * (2 * (m : ℝ))) ≤
        Cust * ((m : ℝ) * (ε⁻¹ ^ 2 * Real.log n)) := by
  intro δ η Csol Cust
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1_le_logn : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have h272 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
  have h1_le_logne : 1 ≤ Real.log ((n : ℝ) / ε) := by
    have hle : (n : ℝ) ≤ (n : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      nlinarith
    exact h1_le_logn.trans (Real.log_le_log hn_pos hle)
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
  constructor
  · have h1_div_η : 1 / η = (6 * Real.sqrt (2 * α * (c + 2)) / κ) * (Real.sqrt m / ε) := by
      dsimp only [η]
      have hsqrt_split : Real.sqrt (α * (c + 2) * (2 * (m : ℝ))) =
          Real.sqrt (2 * α * (c + 2)) * Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
      rw [hsqrt_split]
      field_simp [hκ0.ne', hε0.ne']
    have hsqrtm_le : Real.sqrt (m : ℝ) ≤ (n : ℝ) := by
      calc
        Real.sqrt (m : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hm_le
        _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
    have hlog_η : Real.log (1 / η) ≤ Csol * Real.log ((n : ℝ) / ε) := by
      rw [h1_div_η, Real.log_mul (by positivity) (by positivity)]
      have hlog_m : Real.log (Real.sqrt (m : ℝ) / ε) ≤ Real.log ((n : ℝ) / ε) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hsqrtm_le hε0.le)
      have hC1 : 1 ≤ Csol := le_max_left _ _
      have hC : Real.log (6 * Real.sqrt (2 * α * (c + 2)) / κ) + 1 ≤ Csol := le_max_right _ _
      have hprod : (Csol - 1) * 1 ≤ (Csol - 1) * Real.log ((n : ℝ) / ε) :=
        mul_le_mul_of_nonneg_left h1_le_logne (by linarith)
      linarith
    have hfac_nn : 0 ≤ (m : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by positivity
    calc
      (m : ℝ) * Real.sqrt (Real.log (n : ℝ)) * Real.log (1 / η)
          ≤ (m : ℝ) * Real.sqrt (Real.log (n : ℝ)) * (Csol * Real.log ((n : ℝ) / ε)) :=
            mul_le_mul_of_nonneg_left hlog_η hfac_nn
      _ = Csol * ((m : ℝ) * (Real.sqrt (Real.log (n : ℝ)) * Real.log ((n : ℝ) / ε))) := by ring
  · have hlog_2n2 : Real.log (2 * (n : ℝ) / δ) ≤ 3 * Real.log (n : ℝ) := by
      have harg : 2 * (n : ℝ) / δ = 2 * ((n : ℝ) * (n : ℝ)) := by
        dsimp only [δ]; field_simp [hn_pos.ne']
      rw [harg, Real.log_mul (by norm_num) (by positivity),
        Real.log_mul hn_pos.ne' hn_pos.ne']
      linarith
    have h1_le_inv_eps2 : 1 ≤ ε⁻¹ ^ 2 := by
      have h1_le_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
      nlinarith
    have hinner : Real.log (2 * (n : ℝ) / δ) / (2 * ((1 - κ) * ε) ^ 2) + 1 ≤
        (2 / (1 - κ) ^ 2 + 1) * (ε⁻¹ ^ 2 * Real.log (n : ℝ)) := by
      have h1κ : (1 - κ) ≠ 0 := by linarith
      have hdiv : Real.log (2 * (n : ℝ) / δ) / (2 * ((1 - κ) * ε) ^ 2) ≤
          2 / (1 - κ) ^ 2 * (ε⁻¹ ^ 2 * Real.log (n : ℝ)) := by
        have hstep : Real.log (2 * (n : ℝ) / δ) / (2 * ((1 - κ) * ε) ^ 2) =
            (Real.log (2 * (n : ℝ) / δ) / 2) * ((1 / (1 - κ) ^ 2) * ε⁻¹ ^ 2) := by
          field_simp [h1κ, hε0.ne']
        have hstep2 : 2 / (1 - κ) ^ 2 * (ε⁻¹ ^ 2 * Real.log (n : ℝ)) =
            (2 * Real.log (n : ℝ)) * ((1 / (1 - κ) ^ 2) * ε⁻¹ ^ 2) := by ring
        rw [hstep, hstep2]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h1_le_prod : 1 ≤ ε⁻¹ ^ 2 * Real.log (n : ℝ) := by nlinarith
      nlinarith
    have hmul_nn : 0 ≤ (1 + c) * α * (2 * (m : ℝ)) := by positivity
    calc
      (Real.log (2 * (n : ℝ) / δ) / (2 * ((1 - κ) * ε) ^ 2) + 1) *
          ((1 + c) * α * (2 * (m : ℝ)))
          ≤ ((2 / (1 - κ) ^ 2 + 1) * (ε⁻¹ ^ 2 * Real.log (n : ℝ))) *
              ((1 + c) * α * (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hinner hmul_nn
      _ = Cust * ((m : ℝ) * (ε⁻¹ ^ 2 * Real.log (n : ℝ))) := by
            dsimp only [Cust]; ring

/-- **Corollary 2 (part 2, small-`ε` simplification, `main.tex:729`)**:
when `n ≥ 3`, `0 < ε ≤ 1`, and `log n ≤ 1 / ε`,
`√(log n) * log(n / ε) + ε⁻² * log n ≤ 3 * ε⁻² * (log n)^(3/2)`. -/
theorem corollary2_small_eps_simplification {n : ℕ} {ε : ℝ}
    (hn : 3 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hsmall : Real.log (n : ℝ) ≤ 1 / ε) :
    Real.sqrt (Real.log (n : ℝ)) * Real.log ((n : ℝ) / ε) + ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤
      3 * ε⁻¹ ^ 2 * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1_le_logn : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have h272 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hrpow : (Real.log (n : ℝ)) ^ ((3 : ℝ) / 2) =
      Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hlog_pos.le (by norm_num)]
    norm_num
  have h1_le_sqrt : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1_le_logn
  have h1_le_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hlog_inv : Real.log (ε⁻¹) ≤ ε⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hε0)
    linarith
  have hlog_ne : Real.log ((n : ℝ) / ε) ≤ 2 * ε⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul hn_pos.ne' (inv_pos.mpr hε0).ne']
    have hsmall' : Real.log (n : ℝ) ≤ ε⁻¹ := by simpa only [one_div] using hsmall
    linarith
  have hterm1 : Real.sqrt (Real.log (n : ℝ)) * Real.log ((n : ℝ) / ε) ≤
      2 * ε⁻¹ ^ 2 * (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
    have h1 : Real.sqrt (Real.log (n : ℝ)) * Real.log ((n : ℝ) / ε) ≤
        Real.sqrt (Real.log (n : ℝ)) * (2 * ε⁻¹) :=
      mul_le_mul_of_nonneg_left hlog_ne (Real.sqrt_nonneg _)
    have h2 : ε⁻¹ ≤ ε⁻¹ ^ 2 * Real.log (n : ℝ) := by
      have hsq : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
      nlinarith
    have h3 : Real.sqrt (Real.log (n : ℝ)) * (2 * ε⁻¹) ≤
        Real.sqrt (Real.log (n : ℝ)) * (2 * (ε⁻¹ ^ 2 * Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    linarith
  have hterm2 : ε⁻¹ ^ 2 * Real.log (n : ℝ) ≤
      ε⁻¹ ^ 2 * (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
    have hle : Real.log (n : ℝ) ≤ Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by nlinarith
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  rw [hrpow]
  linarith

/-! ### 6. Explicit Counterexample on `K₂` for Formalization Note 2 (Algorithm 1 Line 13) -/

/-- **Counterexample for Algorithm 1 Line 13 (`main.tex:647`, Theorem 1)**:
on `K₂` (`V = Fin 2`, unit weights, `α = 1`, `ε = 1 / 4`), `Ω[0, 0] = 2 / 3`, while the exact
(zero-variance, zero-solver-error) value of Algorithm 1 Line 13 is
`r_{G_⋆}(u⋆, 0) - x(u⋆) + 2 x(0) = L_⋆†[0, 0] = 2 / 9`. The deterministic shift is
`|(2 / 9) - (2 / 3)| = 4 / 9 > 1 / 4 = ε`, showing that literal Line 13 targets `diag(L_⋆†|_V)`
rather than `diag(Ω)` and requires adding `(n + 2) / (n + 1)²` (or directly returning `R[v] / τ`).
-/
theorem counterexample_alg1_literal_shift :
    let G : WeightedGraph (Fin 2) := WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
    let exactLine13 : ℝ :=
      (G.augmentedGraph 1 zero_le_one).effRes none (some 0) -
        G.pivotColumnSolution zero_le_one none +
        2 * G.pivotColumnSolution zero_le_one (some 0)
    G.forestMatrix 1 0 0 = 2 / 3 ∧
      exactLine13 = 2 / 9 ∧
      (1 / 4 : ℝ) < |exactLine13 - G.forestMatrix 1 0 0| := by
  intro G exactLine13
  let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 / 3 else 1 / 3
  have hΩ_mul : G.shiftedLaplacian 1 * Ω₀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, WeightedGraph.shiftedLaplacian_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.one_apply,
      WeightedGraph.laplacian_apply, G, WeightedGraph.weightedDegree_ofSimpleGraph,
      WeightedGraph.ofSimpleGraph_weight, Ω₀, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl] <;> norm_num
  have hΩ_eq : G.forestMatrix 1 = Ω₀ := by
    have hunit := G.isUnit_shiftedLaplacian zero_le_one
    rw [WeightedGraph.forestMatrix_eq]
    calc
      (G.shiftedLaplacian 1)⁻¹ = (G.shiftedLaplacian 1)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (G.shiftedLaplacian 1)⁻¹ * (G.shiftedLaplacian 1 * Ω₀) := by rw [hΩ_mul]
      _ = ((G.shiftedLaplacian 1)⁻¹ * G.shiftedLaplacian 1) * Ω₀ := (Matrix.mul_assoc _ _ _).symm
      _ = Ω₀ := by
            rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit),
              Matrix.one_mul]
  have hdiag0 : G.forestMatrix 1 0 0 = 2 / 3 := by rw [hΩ_eq]; simp [Ω₀]
  have hline : exactLine13 = 2 / 9 := by
    dsimp only [exactLine13]
    rw [G.augmented_effRes_sub_pivotSolution zero_le_one 0, hdiag0, Fintype.card_fin]
    norm_num
  refine ⟨hdiag0, hline, ?_⟩
  rw [hdiag0, hline]
  norm_num

end Papers.arxiv_2101_06192
