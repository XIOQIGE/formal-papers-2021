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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2101_12453.Defs
public import Papers.arxiv_2101_12453.Embeddings
public import Papers.arxiv_2101_12453.ErrorEstimatesRates

/-!
# Backward Residual Error Estimate and Counterexample (Section 5)

Counterexample and sharp Łojasiewicz residual bound for Corollary 5.5 / Eq. (5.3) in
Section 5 of Wenyuan Wu and Changbo Chen, *"A Companion Curve Tracing Method
for Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`).

## Main declarations

- `corEqResSys`, `corEqResPoint`, `corEqRes_variety_eq`, `corEqRes_sysDegreeIndex`,
  `corEqRes_counterexample`, `corEqRes_repaired_lojasiewicz`,
  `corEqRes_repaired_of_lojasiewicz`.
-/

public section

noncomputable section

open MvPolynomial Set Filter
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2101_12453

variable {n k : ℕ}

section Discrepancy5CorEqRes

private lemma sq_sub_sq_norm_le {p a p' : EuclideanSpace ℝ (Fin n)} :
    ‖p - a‖ ^ 2 - ‖p' - a‖ ^ 2 ≤ 2 * ‖p - a‖ * ‖p' - p‖ := by
  have h1 : p' - a = (p' - p) + (p - a) := by abel
  have hsq : ‖p' - a‖ ^ 2 = ‖p' - p‖ ^ 2 + 2 * ⟪p' - p, p - a⟫_ℝ + ‖p - a‖ ^ 2 := by
    rw [h1, norm_add_sq_real]
  have hcs : -⟪p' - p, p - a⟫_ℝ ≤ ‖p' - p‖ * ‖p - a‖ :=
    (neg_le_abs _).trans (by simpa [abs_neg] using abs_real_inner_le_norm (p' - p) (p - a))
  have hsq_nonneg : 0 ≤ ‖p' - p‖ ^ 2 := sq_nonneg _
  linarith

/-- Counterexample system `f₀ = x₀` in 1D for Corollary 5.5 / Eq. (5.3). -/
def corEqResSys : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  ![MvPolynomial.X 0]

/-- Reference point `a = 1` in `EuclideanSpace ℝ (Fin 1)`. -/
def corEqResPoint : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

theorem corEqRes_variety_eq : realVariety corEqResSys = {0} := by
  ext x
  rw [mem_realVariety_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [corEqResSys, Matrix.cons_val_zero, evalPoly_def, eval_X] at h0
    ext i
    fin_cases i
    exact h0
  · rintro rfl i
    fin_cases i
    simp [corEqResSys, evalPoly_def]

theorem corEqRes_sysDegreeIndex : sysDegreeIndex corEqResSys 0 = 1 := by
  have hshift : shiftPoly (corEqResSys 0) (0 : Fin 1 → ℝ) = MvPolynomial.X 0 := by
    rw [shiftPoly_def]
    simp [corEqResSys]
  have hle : degreeIndex (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ≤ 1 :=
    (degreeIndex_le_totalDegree _).trans (by simp)
  have hge : 1 ≤ degreeIndex (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) := by
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hv_ne : v ≠ 0 := fun h ↦ by
      have := congrFun (congrArg WithLp.ofLp h) 0
      simp [v] at this
    have hline : lineRestrictPoly (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) v.ofLp =
        Polynomial.X := by
      rw [lineRestrictPoly_def]
      simp [v]
    have hline_ne : lineRestrictPoly (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) v.ofLp ≠ 0 := by
      rw [hline]
      exact Polynomial.X_ne_zero
    have htr :
        (lineRestrictPoly (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) v.ofLp).natTrailingDegree =
          1 := by
      rw [hline]
      simp
    simpa [htr] using natTrailingDegree_le_degreeIndex hv_ne hline_ne
  rw [sysDegreeIndex_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton]
  change degreeIndex (shiftPoly (corEqResSys 0) (0 : Fin 1 → ℝ)) = 1
  rw [hshift]
  exact le_antisymm hle hge

/-- **Discrepancy 5 counterexample (Corollary 5.5 / Eq. (5.3)).**
On `corEqResSys = ![X 0]`, `p = 0`, `a = 1` (`degreeIndex = 1`, `(2I+1)/(2I-1) = 3`), for every
`β > 0` the unique minimizer `p' = (1 + β)⁻¹` has residual squared `((1 + β)⁻¹)^2`, violating both
the intermediate step in the proof of Corollary 5.5 and the `O(β ^ (-3))` claim in Eq. (5.3) (in
fact `β ^ 3 * z₁² → ∞`). -/
theorem corEqRes_counterexample :
    (∀ {β : ℝ}, 0 < β →
      let p' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 + β)⁻¹]
      IsMinOn (penaltyMu corEqResSys corEqResPoint β) Set.univ p' ∧
      (∀ x, criticalMap corEqResSys β x = corEqResPoint ↔ x = p') ∧
      (-evalPoly (corEqResSys 0) p') ^ 2 = (1 + β)⁻¹ ^ 2 ∧
      ‖(0 : EuclideanSpace ℝ (Fin 1)) - corEqResPoint‖ ^ 2 - ‖p' - corEqResPoint‖ ^ 2 =
        (2 * β + 1) / (1 + β) ^ 2 ∧
      ‖p' - 0‖ ^ 2 = 1 / (1 + β) ^ 2 ∧
      ‖p' - 0‖ ^ 2 <
        ‖(0 : EuclideanSpace ℝ (Fin 1)) - corEqResPoint‖ ^ 2 - ‖p' - corEqResPoint‖ ^ 2) ∧
    Filter.Tendsto (fun β : ℝ ↦ β ^ 3 * (-evalPoly (corEqResSys 0)
      (WithLp.toLp 2 ![(1 + β)⁻¹])) ^ 2) Filter.atTop Filter.atTop := by
  have hs0 : corEqResSys 0 = MvPolynomial.X 0 := rfl
  have ha0 : corEqResPoint.ofLp 0 = 1 := rfl
  constructor
  · intro β hβ p'
    have h1β : 0 < 1 + β := by linarith
    have hp0' : p'.ofLp 0 = (1 + β)⁻¹ := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      change penaltyMu corEqResSys corEqResPoint β p' ≤ penaltyMu corEqResSys corEqResPoint β x
      simp only [penaltyMu_eq, distSq_eq_sum, Fin.sum_univ_one]
      have hfx : evalPoly (corEqResSys 0) x = x.ofLp 0 := by simp [hs0, evalPoly_def]
      have hfp : evalPoly (corEqResSys 0) p' = (1 + β)⁻¹ := by simp [hs0, evalPoly_def, hp0']
      change (β * evalPoly (corEqResSys 0) p' ^ 2 +
          (p'.ofLp 0 - corEqResPoint.ofLp 0) ^ 2) / 2 ≤
        (β * evalPoly (corEqResSys 0) x ^ 2 + (x.ofLp 0 - corEqResPoint.ofLp 0) ^ 2) / 2
      rw [hfx, hfp, hp0', ha0]
      have hdiff : (β * x.ofLp 0 ^ 2 + (x.ofLp 0 - 1) ^ 2) -
          (β * (1 + β)⁻¹ ^ 2 + ((1 + β)⁻¹ - 1) ^ 2) =
          (1 + β) * (x.ofLp 0 - (1 + β)⁻¹) ^ 2 := by
        field_simp [h1β.ne']
        ring
      have hnn : 0 ≤ (1 + β) * (x.ofLp 0 - (1 + β)⁻¹) ^ 2 := by positivity
      linarith
    · intro x
      rw [criticalMap_eq_iff, TauCeti.mem_affineZeroLocus]
      have hp0 : MvPolynomial.pderiv (0 : Fin 1) (corEqResSys 0) = 1 := by
        rw [hs0, MvPolynomial.pderiv_X]
        rfl
      constructor
      · intro hx
        have h0 := hx 0
        rw [criticalSys_def, jacTransposeMulPoly_def, Fin.sum_univ_one, hp0, hs0] at h0
        simp only [map_add, map_sub, map_mul, eval_X, eval_C, map_one, one_mul, ha0] at h0
        have hx0 : x.ofLp 0 = (1 + β)⁻¹ := by
          apply mul_left_cancel₀ h1β.ne'
          calc (1 + β) * x.ofLp 0 = x.ofLp 0 + β * x.ofLp 0 := by ring
            _ = 1 := by linarith
            _ = (1 + β) * (1 + β)⁻¹ := (mul_inv_cancel₀ h1β.ne').symm
        ext i
        fin_cases i
        exact hx0
      · rintro rfl i
        fin_cases i
        change MvPolynomial.eval p'.ofLp (criticalSys corEqResSys β corEqResPoint.ofLp 0) = 0
        rw [criticalSys_def, jacTransposeMulPoly_def, Fin.sum_univ_one, hp0, hs0]
        simp only [map_add, map_sub, map_mul, eval_X, eval_C, map_one, one_mul, hp0', ha0]
        field_simp [h1β.ne']
        ring
    · simp [hs0, evalPoly_def, hp0']
    · simp only [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      change (corEqResPoint.ofLp 0) ^ 2 - (p'.ofLp 0 - corEqResPoint.ofLp 0) ^ 2 = _
      rw [hp0', ha0]
      field_simp [h1β.ne']
      ring
    · simp only [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        sq_abs]
      change (p'.ofLp 0) ^ 2 = 1 / (1 + β) ^ 2
      rw [hp0', inv_pow, one_div]
    · simp only [zero_sub, sub_zero, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      change (p'.ofLp 0) ^ 2 < (corEqResPoint.ofLp 0) ^ 2 - (p'.ofLp 0 - corEqResPoint.ofLp 0) ^ 2
      rw [hp0', ha0]
      have hdiff : (1 ^ 2 - ((1 + β)⁻¹ - 1) ^ 2) - ((1 + β)⁻¹) ^ 2 =
          2 * β / (1 + β) ^ 2 := by
        field_simp [h1β.ne']
        ring
      have hpos : 0 < 2 * β / (1 + β) ^ 2 := by positivity
      linarith
  · have hfn : (fun β : ℝ ↦ β ^ 3 * (-evalPoly (corEqResSys 0)
        (WithLp.toLp 2 ![(1 + β)⁻¹])) ^ 2) = fun β : ℝ ↦ β ^ 3 * (1 + β)⁻¹ ^ 2 := by
      ext β
      simp [hs0, evalPoly_def]
    rw [hfn]
    refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    refine Filter.eventually_atTop.mpr ⟨max 1 (4 * M), fun β hβ ↦ ?_⟩
    have h1 : 1 ≤ β := (le_max_left _ _).trans hβ
    have h4M : 4 * M ≤ β := (le_max_right _ _).trans hβ
    have h1β : 0 < 1 + β := by linarith
    have hle : β / 4 ≤ β ^ 3 * (1 + β)⁻¹ ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos h1β)]
      have : (1 + β) ^ 2 ≤ 4 * β ^ 2 := by nlinarith only [h1]
      nlinarith only [this, h1]
    linarith

/-- **Repaired Corollary 5.5 / Eq. (5.3) (residual error rate).** When `p ∈ realVariety f`,
`penaltyMu f a β p' ≤ penaltyMu f a β p` (`β > 0`), and `‖p' - p‖ ≤ C * β ^ (-1 / (2α - 1))`
(`α ≥ 1`), the squared residual `∑ i, (-evalPoly (f i) p') ^ 2` is bounded by
`(2 * ‖p - a‖ * C) * β ^ (-(2 * α) / (2 * α - 1))`. -/
theorem corEqRes_repaired_lojasiewicz (f : Fin k → MvPolynomial (Fin n) ℝ)
    {a p p' : EuclideanSpace ℝ (Fin n)} (hp : p ∈ realVariety f) {β C α : ℝ}
    (hβ : 0 < β) (hα : 1 ≤ α) (hmu : penaltyMu f a β p' ≤ penaltyMu f a β p)
    (hbound : ‖p' - p‖ ≤ C * β ^ (-(1 : ℝ) / (2 * α - 1))) :
    ∑ i : Fin k, (-evalPoly (f i) p') ^ 2 ≤
      (2 * ‖p - a‖ * C) * β ^ (-(2 * α : ℝ) / (2 * α - 1)) := by
  have hp_zero : ∑ i : Fin k, evalPoly (f i) p ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [(mem_realVariety_iff f p).mp hp i, zero_pow two_ne_zero]
  have hmu' : β * ∑ i : Fin k, (-evalPoly (f i) p') ^ 2 ≤ ‖p - a‖ ^ 2 - ‖p' - a‖ ^ 2 := by
    have hlhs := penaltyMu_eq f a β p'
    have hrhs := penaltyMu_eq f a β p
    rw [distSq_def] at hlhs hrhs
    rw [hp_zero, mul_zero, zero_add] at hrhs
    have hneg : ∑ i : Fin k, (-evalPoly (f i) p') ^ 2 = ∑ i : Fin k, evalPoly (f i) p' ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ neg_sq _
    rw [hneg]
    linarith
  have hβ_mul : β * ∑ i : Fin k, (-evalPoly (f i) p') ^ 2 ≤
      2 * ‖p - a‖ * (C * β ^ (-(1 : ℝ) / (2 * α - 1))) := by
    calc β * ∑ i : Fin k, (-evalPoly (f i) p') ^ 2
        ≤ ‖p - a‖ ^ 2 - ‖p' - a‖ ^ 2 := hmu'
      _ ≤ 2 * ‖p - a‖ * ‖p' - p‖ := sq_sub_sq_norm_le
      _ ≤ 2 * ‖p - a‖ * (C * β ^ (-(1 : ℝ) / (2 * α - 1))) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
  have hdiv : ∑ i : Fin k, (-evalPoly (f i) p') ^ 2 ≤
      (2 * ‖p - a‖ * C) * (β⁻¹ * β ^ (-(1 : ℝ) / (2 * α - 1))) := by
    have h := (le_div_iff₀' hβ).mpr hβ_mul
    calc ∑ i : Fin k, (-evalPoly (f i) p') ^ 2
        ≤ 2 * ‖p - a‖ * (C * β ^ (-(1 : ℝ) / (2 * α - 1))) / β := h
      _ = (2 * ‖p - a‖ * C) * (β⁻¹ * β ^ (-(1 : ℝ) / (2 * α - 1))) := by ring
  have h2α1 : 2 * α - 1 ≠ 0 := by linarith
  have hexp : β⁻¹ * β ^ (-(1 : ℝ) / (2 * α - 1)) = β ^ (-(2 * α : ℝ) / (2 * α - 1)) := by
    rw [← Real.rpow_neg_one β, ← Real.rpow_add hβ]
    congr 1
    field_simp [h2α1]
    ring
  rwa [hexp] at hdiv

/-- Residual error rate derived directly from a local Łojasiewicz inequality (`c > 0`, `α ≥ 1`)
and `penaltyMu f a β p' ≤ penaltyMu f a β p`. -/
theorem corEqRes_repaired_of_lojasiewicz (f : Fin k → MvPolynomial (Fin n) ℝ)
    {a p p' : EuclideanSpace ℝ (Fin n)} (hp : p ∈ realVariety f) {β c α : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hα : 1 ≤ α)
    (hloj : c * ‖p' - p‖ ^ (2 * α) ≤ ∑ i : Fin k, evalPoly (f i) p' ^ 2)
    (hmu : penaltyMu f a β p' ≤ penaltyMu f a β p) :
    ∑ i : Fin k, (-evalPoly (f i) p') ^ 2 ≤
      (2 * ‖p - a‖ * (2 * ‖p - a‖ / c) ^ ((1 : ℝ) / (2 * α - 1))) *
        β ^ (-(2 * α : ℝ) / (2 * α - 1)) :=
  corEqRes_repaired_lojasiewicz f hp hβ hα hmu
    (lojasiewicz_rate_of_penaltyMu_le f hp hβ hc hα hloj hmu)

end Discrepancy5CorEqRes

end Papers.arxiv_2101_12453
