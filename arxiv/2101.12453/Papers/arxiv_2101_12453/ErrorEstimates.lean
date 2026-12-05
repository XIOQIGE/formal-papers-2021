module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Wu, Changbo Chen, "A Companion
   Curve Tracing Method for Rank-deficient Polynomial Systems", arXiv:2101.12453v1,
   https://arxiv.org/abs/2101.12453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2101_12453.Defs
public import Papers.arxiv_2101_12453.Embeddings
public import Papers.arxiv_2101_12453.ErrorEstimatesCounterexample
public import Papers.arxiv_2101_12453.ErrorEstimatesRates
public import Papers.arxiv_2101_12453.ErrorEstimatesResidual

import Papers.arxiv_2101_12453.Preliminaries

/-!
# Error-Estimate Discrepancies and Łojasiewicz Repairs (Section 5)

Counterexamples and repaired Łojasiewicz-exponent theorems for the three error-bound corollaries
in Section 5 of Wenyuan Wu and Changbo Chen,
*"A Companion Curve Tracing Method for Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`).

## Main declarations

- Re-exported from `ErrorEstimatesRates`, `ErrorEstimatesResidual`, and
  `ErrorEstimatesCounterexample`: `lojasiewicz_rate_of_penaltyMu_le`,
  `fderiv_criticalMap_apply`, `injOn_criticalMap_of_symmTracingMatrix_posDef`,
  `corEst3Poly`, `corEst3OpenSet`, `corEst3_counterexample`,
  `corL780Sys`, `corL780OpenSet`, `corL780_counterexample_degree`, `corL780_repaired_lojasiewicz`,
  `corEqResSys`, `corEqResPoint`, `corEqRes_counterexample`, `corEqRes_repaired_lojasiewicz`,
  `corEqRes_repaired_of_lojasiewicz`.
- `corEst3_repaired_lojasiewicz`, `corEst3_repaired_existsUnique_of_strictLocalMin`,
  `corEst3_repaired_witness`, `corEst3_repaired_curve_witness`: repaired local uniqueness under
  positive definiteness of `symmTracingMatrix`, variety-distance Łojasiewicz convergence rates
  `β ^ (-1 / (2α - 1))` and `β ^ (-1 / (2γ(2α - 1)))`, and rank-deficient non-vacuity witnesses
  (isolated zero and positive-dimensional 1D curve).

## Source correspondence

- Corollary 5.3 (Section 5): `corEst3_counterexample`,
  `corEst3_repaired_lojasiewicz`, `corEst3_repaired_existsUnique_of_strictLocalMin`,
  `corEst3_repaired_witness`, `corEst3_repaired_curve_witness`.
- Corollary 5.4 (Section 5): `corL780_counterexample_degree`,
  `corL780_repaired_lojasiewicz`.
- Corollary 5.5 / Eq. (5.3) (Section 5): `corEqRes_counterexample`,
  `corEqRes_repaired_lojasiewicz`, `corEqRes_repaired_of_lojasiewicz`.

## Formalization notes

1. Corollary 5.3: fails both on the degree-index exponent and on global
   uniqueness of near-`p` solutions (`corEst3_counterexample`). Repaired inside a local basin where
   `symmTracingMatrix` is positive definite (`corEst3_repaired_lojasiewicz`,
   `corEst3_repaired_existsUnique_of_strictLocalMin`, witnessed on an isolated zero and on a 1D
   rank-deficient curve).
2. Corollary 5.4: the maximum polynomial degree `d` does not govern the convergence rate;
   on the degree-2 system `![X 0 - X 1 ^ 2, X 1 - X 2 ^ 2, X 0 ^ 2]`, for every `a` in the open
   box `corL780OpenSet` the error satisfies `≳ β ^ (-1 / 15)` (`corL780_counterexample_degree`).
   Repaired using the local Łojasiewicz exponent `α`.
3. Corollary 5.5 / Eq. (5.3): `‖p - a‖² - ‖p' - a‖²` is linear (`O(‖p' - p‖)`), not
   quadratic (`O(‖p' - p‖²)`), so the residual is `O(β ^ (-2α / (2α - 1)))`, not
   `O(β ^ (-(2I+1)/(2I-1)))` (`corEqRes_counterexample`, `corEqRes_repaired_lojasiewicz`).
-/

public section

noncomputable section

open MvPolynomial Set Filter
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2101_12453

variable {n k : ℕ}

section Discrepancy3CorEst3Repaired

/-- **Repaired Corollary 5.3 (local uniqueness + Łojasiewicz rate).** Inside an
open ball `Metric.ball p r` where `symmTracingMatrix f β` is positive definite, any solution
`p' ∈ Metric.ball p r` of `criticalMap f β p' = a` with `penaltyMu f a β p' ≤ penaltyMu f a β p`
satisfying the pointwise Łojasiewicz lower bound
`c * ‖p' - p‖ ^ (2 * α) ≤ ∑ i, evalPoly (f i) p' ^ 2` (`α ≥ 1`) is the unique critical point
in `Metric.ball p r` and satisfies `‖p' - p‖ ≤ C * β ^ (-(1 : ℝ) / (2 * α - 1))`. -/
theorem corEst3_repaired_lojasiewicz (f : Fin k → MvPolynomial (Fin n) ℝ)
    {a p p' : EuclideanSpace ℝ (Fin n)} (hp : p ∈ realVariety f) {r β c α : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hα : 1 ≤ α)
    (hloj : c * ‖p' - p‖ ^ (2 * α) ≤ ∑ i : Fin k, evalPoly (f i) p' ^ 2)
    (hpos : ∀ x ∈ Metric.ball p r, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < ⟪v, WithLp.toLp 2 ((symmTracingMatrix f β x).mulVec v.ofLp)⟫_ℝ)
    (hp'_ball : p' ∈ Metric.ball p r) (hcrit : criticalMap f β p' = a)
    (hmu : penaltyMu f a β p' ≤ penaltyMu f a β p) :
    (∀ x ∈ Metric.ball p r, criticalMap f β x = a → x = p') ∧
      ‖p' - p‖ ≤ (2 * ‖p - a‖ / c) ^ ((1 : ℝ) / (2 * α - 1)) *
        β ^ (-(1 : ℝ) / (2 * α - 1)) := by
  have hinj := injOn_criticalMap_of_symmTracingMatrix_posDef f β (convex_ball p r) hpos
  refine ⟨fun x hx hcx ↦ hinj hx hp'_ball (hcx.trans hcrit.symm),
    lojasiewicz_rate_of_penaltyMu_le f hp hβ hc hα hloj hmu⟩

/-- **Repaired Corollary 5.3 (existence + uniqueness for large `β`).** Given a
strict local minimizer `p` of `distSq a` on `realVariety f`, a variety-distance Łojasiewicz
bound (`α ≥ 1`) and growth (`γ ≥ 1 / 2`) on `ball p r`, and positive-definite `symmTracingMatrix`
on `ball p r` for `β ≥ β₀`, for large `β` there is a unique critical point `p' ∈ ball p r`
(a local minimum of `penaltyMu`) obeying both Łojasiewicz rates. -/
theorem corEst3_repaired_existsUnique_of_strictLocalMin (f : Fin k → MvPolynomial (Fin n) ℝ)
    {a p : EuclideanSpace ℝ (Fin n)}
    (hstrict : Optimization.IsStrictLocalMinOn (distSq a) (realVariety f) p)
    {r c₁ α c₂ γ β₀ : ℝ}
    (hr : 0 < r) (hc₁ : 0 < c₁) (hα : 1 ≤ α) (hc₂ : 0 < c₂) (hγ : 1 / 2 ≤ γ)
    (hloj : ∀ x ∈ Metric.ball p r,
      c₁ * Metric.infDist x (realVariety f) ^ (2 * α) ≤ ∑ i : Fin k, evalPoly (f i) x ^ 2)
    (hgrow : ∀ q ∈ realVariety f ∩ Metric.ball p r,
      c₂ * ‖q - p‖ ^ (2 * γ) ≤ distSq a q - distSq a p)
    (hpos : ∀ β ≥ β₀, ∀ x ∈ Metric.ball p r, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < ⟪v, WithLp.toLp 2 ((symmTracingMatrix f β x).mulVec v.ofLp)⟫_ℝ) :
    ∃ C₁ C₂ β₁ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ β₀ ≤ β₁ ∧ 0 < β₁ ∧ ∀ β ≥ β₁, ∃! p' ∈ Metric.ball p r,
      criticalMap f β p' = a ∧ IsLocalMin (penaltyMu f a β) p' ∧
        Metric.infDist p' (realVariety f) ≤ C₁ * β ^ (-(1 : ℝ) / (2 * α - 1)) ∧
        ‖p' - p‖ ≤ C₂ * β ^ (-(1 : ℝ) / (2 * γ * (2 * α - 1))) := by
  obtain ⟨β_loc, _, hconv⟩ := lemInf_repaired_strictLocalMin f a p hstrict (half_pos hr)
  let R : ℝ := 2 * (‖p - a‖ + r)
  let C₁ : ℝ := (R / c₁) ^ ((1 : ℝ) / (2 * α - 1))
  let C₂ : ℝ := C₁ + ((R / c₂) * C₁) ^ ((1 : ℝ) / (2 * γ))
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (div_pos (by dsimp [R]; positivity) hc₁) _
  have hC₂_pos : 0 < C₂ := add_pos hC₁_pos
    (Real.rpow_pos_of_pos (mul_pos (div_pos (by dsimp [R]; positivity) hc₂) hC₁_pos) _)
  refine ⟨C₁, C₂, max β₀ (max β_loc 1), hC₁_pos, hC₂_pos, le_max_left _ _,
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _)), fun β hβ ↦ ?_⟩
  obtain ⟨p', hloc, hdist_half, hmu⟩ :=
    hconv β (((le_max_left _ _).trans (le_max_right _ _)).trans hβ)
  have hrate := lojasiewicz_variety_rate_of_penaltyMu_le f hstrict.1 hr
    (((le_max_right _ _).trans (le_max_right _ _)).trans hβ) hc₁ hα hc₂ hγ hdist_half hloj
    hgrow hmu
  have hp'_ball : p' ∈ Metric.ball p r := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hcrit : criticalMap f β p' = a := criticalMap_eq_of_isLocalMin f a β hloc
  refine ⟨p', ⟨hp'_ball, hcrit, hloc, hrate.2.2.1, hrate.2.2.2⟩,
    fun x ⟨hx_ball, hx_crit, _, _, _⟩ ↦ injOn_criticalMap_of_symmTracingMatrix_posDef f β
      (convex_ball p r) (hpos β ((le_max_left _ _).trans hβ)) hx_ball hp'_ball
      (hx_crit.trans hcrit.symm)⟩

private lemma symmTracingMatrix_quad_pos (c : ℝ) (hc : 0 ≤ c) :
    let f : Fin 1 → MvPolynomial (Fin 2) ℝ :=
      ![MvPolynomial.X 0 ^ 2 + MvPolynomial.C c * MvPolynomial.X 1 ^ 2]
    ∀ β ≥ (0 : ℝ), ∀ x v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      0 < ⟪v, WithLp.toLp 2 ((symmTracingMatrix f β x).mulVec v.ofLp)⟫_ℝ := by
  intro f β hβ x v hv
  have hf0 : f 0 = MvPolynomial.X 0 ^ 2 + MvPolynomial.C c * MvPolynomial.X 1 ^ 2 := rfl
  have hp0 : MvPolynomial.pderiv (0 : Fin 2) (f 0) = 2 * MvPolynomial.X 0 := by
    rw [hf0]; simp [MvPolynomial.pderiv_X]
  have hp1 : MvPolynomial.pderiv (1 : Fin 2) (f 0) = 2 * MvPolynomial.C c * MvPolynomial.X 1 := by
    rw [hf0]; simp [MvPolynomial.pderiv_X]; ring
  have hC2 : (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
  have h00 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv 0 (f 0)) = 2 := by
    rw [hp0, hC2, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]; simp [← hC2]
  have h01 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.pderiv 0 (f 0)) = 0 := by
    rw [hp0, hC2, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]; simp
  have h10 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv 1 (f 0)) = 0 := by
    rw [hp1, hC2, ← map_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]; simp
  have h11 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.pderiv 1 (f 0)) =
      2 * MvPolynomial.C c := by
    rw [hp1, hC2, ← map_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]; simp [← hC2]
  have hinner :
      ⟪v, WithLp.toLp 2 ((symmTracingMatrix f β x).mulVec v.ofLp)⟫_ℝ =
        (v 0 ^ 2 + v 1 ^ 2) + β * (2 * (x 0 ^ 2 + c * x 1 ^ 2) * (v 0 ^ 2 + c * v 1 ^ 2) +
          4 * (x 0 * v 0 + c * x 1 * v 1) ^ 2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      symmTracingMatrix_apply, Fin.sum_univ_one]
    rw [h00, h01, h10, h11, hp0, hp1, hf0]
    simp only [evalPoly_def, map_add, map_mul, map_pow, map_ofNat, eval_C, eval_X, ite_true]
    norm_num; ring
  have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs] using
      sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hnonneg : 0 ≤ β * (2 * (x 0 ^ 2 + c * x 1 ^ 2) * (v 0 ^ 2 + c * v 1 ^ 2) +
      4 * (x 0 * v 0 + c * x 1 * v 1) ^ 2) := by positivity
  linarith

/-- Non-vacuity witness for `corEst3_repaired_existsUnique_of_strictLocalMin` on the isolated-zero
system `f = ![X 0 ^ 2 + X 1 ^ 2]` (`p = 0`, `a = (1, 0)`, `r = c₁ = c₂ = γ = 1`, `α = 2`). -/
theorem corEst3_repaired_witness :
    let f : Fin 1 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2]
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    p ∈ realVariety f ∧ ¬ IsFullRowRankAt f p ∧
      Optimization.IsStrictLocalMinOn (distSq a) (realVariety f) p ∧
      (∀ x ∈ Metric.ball p 1,
        (1 : ℝ) * Metric.infDist x (realVariety f) ^ (2 * (2 : ℝ)) ≤
          ∑ i : Fin 1, evalPoly (f i) x ^ 2) ∧
      (∀ q ∈ realVariety f ∩ Metric.ball p 1,
        (1 : ℝ) * ‖q - p‖ ^ (2 * (1 : ℝ)) ≤ distSq a q - distSq a p) ∧
      (∀ β ≥ (0 : ℝ), ∀ x ∈ Metric.ball p 1, ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
        0 < ⟪v, WithLp.toLp 2 ((symmTracingMatrix f β x).mulVec v.ofLp)⟫_ℝ) ∧
      ∃ C₁ C₂ β₁ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ (0 : ℝ) ≤ β₁ ∧ 0 < β₁ ∧
        ∀ β ≥ β₁, ∃! p' ∈ Metric.ball p 1,
          criticalMap f β p' = a ∧ IsLocalMin (penaltyMu f a β) p' ∧
            Metric.infDist p' (realVariety f) ≤ C₁ * β ^ (-(1 : ℝ) / (2 * (2 : ℝ) - 1)) ∧
            ‖p' - p‖ ≤ C₂ * β ^ (-(1 : ℝ) / (2 * (1 : ℝ) * (2 * (2 : ℝ) - 1))) := by
  intro f p a
  have hf0 : f 0 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := rfl
  have hp_ofLp : p.ofLp = 0 := rfl
  have hp_mem : p ∈ realVariety f := (mem_realVariety_iff f p).mpr fun i ↦ by
    fin_cases i; change MvPolynomial.eval (0 : Fin 2 → ℝ) (f 0) = 0; simp [hf0]
  have hvar_eq : ∀ q ∈ realVariety f, q = p := fun q hq ↦ by
    have h0 := (mem_realVariety_iff f q).mp hq 0
    rw [hf0, evalPoly_def] at h0; simp only [map_add, map_pow, eval_X] at h0
    ext i; fin_cases i <;> simp [p] <;> nlinarith [sq_nonneg (q.ofLp 0), sq_nonneg (q.ofLp 1)]
  have hnot : ¬ IsFullRowRankAt f p := fun hsurj ↦ by
    obtain ⟨v, hv⟩ := hsurj (fun _ ↦ 1)
    have h0 := congrFun hv 0
    simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, hf0, hp_ofLp,
      map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X] at h0
    simp at h0
  have hstrict : Optimization.IsStrictLocalMinOn (distSq a) (realVariety f) p :=
    ⟨hp_mem, Filter.Eventually.of_forall fun q hq hne ↦ absurd (hvar_eq q hq) hne⟩
  have hloj : ∀ x ∈ Metric.ball p 1,
      (1 : ℝ) * Metric.infDist x (realVariety f) ^ (2 * (2 : ℝ)) ≤
        ∑ i : Fin 1, evalPoly (f i) x ^ 2 := fun x _ ↦ by
    have hpow4 : Metric.infDist x (realVariety f) ^ 4 ≤ (‖x‖ ^ 2) ^ 2 := by
      have hle : Metric.infDist x (realVariety f) ≤ ‖x‖ := by
        simpa [p, dist_zero_right] using Metric.infDist_le_dist_of_mem hp_mem
      exact (pow_le_pow_left₀ Metric.infDist_nonneg hle 4).trans_eq (by ring)
    rw [one_mul, show (2 : ℝ) * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine hpow4.trans_eq ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one, hf0]
    simp only [Real.norm_eq_abs, sq_abs, evalPoly_def, map_add, map_pow, eval_X]
  have hgrow : ∀ q ∈ realVariety f ∩ Metric.ball p 1,
      (1 : ℝ) * ‖q - p‖ ^ (2 * (1 : ℝ)) ≤ distSq a q - distSq a p := fun q hq ↦ by
    rw [hvar_eq q hq.1]; simp
  have hpos : ∀ β ≥ (0 : ℝ), ∀ x ∈ Metric.ball p 1, ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      0 < ⟪v, WithLp.toLp 2 ((symmTracingMatrix f β x).mulVec v.ofLp)⟫_ℝ := fun β hβ x _ v hv ↦ by
    simpa [f] using symmTracingMatrix_quad_pos 1 zero_le_one β hβ x v hv
  exact ⟨hp_mem, hnot, hstrict, hloj, hgrow, hpos,
    corEst3_repaired_existsUnique_of_strictLocalMin f hstrict (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hloj hgrow hpos⟩

/-- Non-vacuity witness for `corEst3_repaired_existsUnique_of_strictLocalMin` on the 1D curve
`f = ![X 0 ^ 2]` in `ℝ²` (`p = 0`, `a = (1, 0)`, `r = c₁ = c₂ = γ = 1`, `α = 2`). -/
theorem corEst3_repaired_curve_witness :
    let f : Fin 1 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0 ^ 2]
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (Set.range fun t : ℝ ↦ WithLp.toLp 2 ![0, t]) = realVariety f ∧
      (∀ x ∈ realVariety f, ¬ IsFullRowRankAt f x ∧ HasNullityGeTwo f x) ∧
      Optimization.IsStrictLocalMinOn (distSq a) (realVariety f) p ∧
      (∀ x ∈ Metric.ball p 1,
        (1 : ℝ) * Metric.infDist x (realVariety f) ^ (2 * (2 : ℝ)) ≤
          ∑ i : Fin 1, evalPoly (f i) x ^ 2) ∧
      (∀ q ∈ realVariety f ∩ Metric.ball p 1,
        (1 : ℝ) * ‖q - p‖ ^ (2 * (1 : ℝ)) ≤ distSq a q - distSq a p) ∧
      (∀ β ≥ (0 : ℝ), ∀ x ∈ Metric.ball p 1, ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
        0 < ⟪v, WithLp.toLp 2 ((symmTracingMatrix f β x).mulVec v.ofLp)⟫_ℝ) ∧
      ∃ C₁ C₂ β₁ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ (0 : ℝ) ≤ β₁ ∧ 0 < β₁ ∧
        ∀ β ≥ β₁, ∃! p' ∈ Metric.ball p 1,
          criticalMap f β p' = a ∧ IsLocalMin (penaltyMu f a β) p' ∧
            Metric.infDist p' (realVariety f) ≤ C₁ * β ^ (-(1 : ℝ) / (2 * (2 : ℝ) - 1)) ∧
            ‖p' - p‖ ≤ C₂ * β ^ (-(1 : ℝ) / (2 * (1 : ℝ) * (2 * (2 : ℝ) - 1))) := by
  intro f p a
  obtain ⟨_, hrange, hrank, _, hstrict, hloj, hgrow, _⟩ := thmEst2_repaired_curve_witness
  have hpos : ∀ β ≥ (0 : ℝ), ∀ x ∈ Metric.ball p 1, ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      0 < ⟪v, WithLp.toLp 2 ((symmTracingMatrix f β x).mulVec v.ofLp)⟫_ℝ := fun β hβ x _ v hv ↦ by
    simpa [f] using symmTracingMatrix_quad_pos 0 le_rfl β hβ x v hv
  exact ⟨hrange, hrank, hstrict, hloj, hgrow, hpos,
    corEst3_repaired_existsUnique_of_strictLocalMin f hstrict (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hloj hgrow hpos⟩

end Discrepancy3CorEst3Repaired

end Papers.arxiv_2101_12453
