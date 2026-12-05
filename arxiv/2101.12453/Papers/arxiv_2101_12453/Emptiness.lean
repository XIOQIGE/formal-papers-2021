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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2101_12453.Defs
public import Papers.arxiv_2101_12453.Embeddings

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-!
# Emptiness Criterion for Real Varieties via Homogenized Penalty Minimization

Formalization of Section 4 of Wenyuan Wu and Changbo Chen,
*"A Companion Curve Tracing Method for Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`):

- Minimum attainment of `homogenizedMu` (`0 ≤ β`) and sphere-lifting (Proposition 4.1).
- Example 1 (`ex639Poly`): explicit SOS identity, homogenization, `2 < homogenizedMu` everywhere
  for `a = (0.3, 0.2, 0.5)` and `β = 10000`, sample near `28.6 / 2`, and `V_ℝ(ex639Poly) = ∅`.
- Example 2 (`ex652Poly`): empty real variety where `homogenizedMu ![ex652Poly] 0 β q = 1 / 2`
  at `q = (0, 1, 0)` for every `β : ℝ`, showing the criterion is sufficient but not necessary.

## Main declarations

- `exists_isMin_homogenizedMu`, `homogenized_mem_realVariety_of_mem`,
  `homogenizedMu_le_two_of_mem_realVariety`, `prop_empty`, `prop_empty_of_isMin`.
- `ex639Poly`, `ex639Poly_sos`, `ex639Poly_ge`, `ex639_realVariety_empty_of_sos`,
  `homogenizePoly_ex639Poly`, `ex639_homogenizedMu_gt_two`, `ex639_homogenizedMu_sample`,
  `ex639_realVariety_empty`.
- `ex652Poly`, `ex652_realVariety_empty`, `homogenizePoly_ex652Poly`,
  `ex652_homogenizedMu_at_point`, `ex652_homogenizedMu_le_half`, `ex652_not_prop_empty`.

## Source correspondence

Anchored to Section 4: Eq. (4.1), Proposition 4.1, Example 1, and Example 2.

## Formalization notes

None for the formal statements (`prop_empty` uses `2 < \bar{\mu}` as in Eq. (4.1),
while the numerical displays in Examples 1–2 omit the factor `1 / 2`, evaluating `2 * \bar{\mu}`).
-/

public section

noncomputable section

open MvPolynomial Set
open scoped BigOperators

namespace Papers.arxiv_2101_12453

section EmptinessCriterion

variable {n k : ℕ}

private lemma sq_norm_sub_div_two_le_homogenizedMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x - a‖ ^ 2 / 2 ≤ homogenizedMu f a β x := by
  rw [homogenizedMu_eq]
  have hpen : 0 ≤ β * ((∑ i : Fin k, evalPoly (homogenizePoly (f i)) x ^ 2) +
      (∑ j : Fin (n + 1), x j ^ 2 - 1) ^ 2) :=
    mul_nonneg hβ (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
  linarith

/-- For any polynomial system `f`, center `a`, and `β ≥ 0`, the homogenized penalty objective
`homogenizedMu f a β` attains a global minimum on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem exists_isMin_homogenizedMu (f : Fin k → MvPolynomial (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ x : EuclideanSpace ℝ (Fin (n + 1)), IsMinOn (homogenizedMu f a β) Set.univ x := by
  let c₀ : ℝ := homogenizedMu f a β a
  have hc₀ : 0 ≤ c₀ := by simpa [c₀] using sq_norm_sub_div_two_le_homogenizedMu f a hβ a
  let R : ℝ := Real.sqrt (2 * c₀) + 1
  have hcont : Continuous (homogenizedMu f a β) := by
    rw [show homogenizedMu f a β = penaltyMu (homogenizedSys f) a β from
      funext (homogenizedMu_def f a β)]
    exact continuous_penaltyMu (homogenizedSys f) a β
  have ha_mem : a ∈ Metric.closedBall a R := Metric.mem_closedBall_self (by positivity)
  obtain ⟨xmin, _, hxmin⟩ :=
    (isCompact_closedBall a R).exists_isMinOn ⟨a, ha_mem⟩ hcont.continuousOn
  refine ⟨xmin, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall a R
  · exact hxmin hy
  · have hdist : R < ‖y - a‖ :=
      lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
    have hsqrt : Real.sqrt (2 * c₀) < ‖y - a‖ := lt_trans (lt_add_one _) hdist
    have hsq : 2 * c₀ < ‖y - a‖ ^ 2 := by
      have hsq_le : Real.sqrt (2 * c₀) ^ 2 = 2 * c₀ := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (2 * c₀)]
    have hy_lb := sq_norm_sub_div_two_le_homogenizedMu f a hβ y
    exact le_trans (hxmin ha_mem) (by linarith)

/-- Any point `p ∈ V_ℝ(f)` lifts to a unit-sphere point `q ∈ V_ℝ(\bar{f})` with `q₀ = r⁻¹`
and `q_{i+1} = p_i r⁻¹`, where `r = √(1 + ‖p‖²)`. -/
theorem homogenized_mem_realVariety_of_mem {f : Fin k → MvPolynomial (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ realVariety f) :
    let r := Real.sqrt (1 + ‖p‖ ^ 2)
    let q : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.cons r⁻¹ fun i ↦ p i * r⁻¹)
    q ∈ realVariety (homogenizedSys f) ∧ ‖q‖ = 1 := by
  intro r q
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hr_sq : r ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm_p : ‖p‖ ^ 2 = ∑ i : Fin n, p i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hsum_q : ∑ j : Fin (n + 1), q j ^ 2 = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [show q 0 = r⁻¹ from rfl, show ∀ i : Fin n, q i.succ = p i * r⁻¹ from fun _ ↦ rfl,
      mul_pow, ← Finset.sum_mul, ← hnorm_p]
    calc
      (r⁻¹) ^ 2 + (‖p‖ ^ 2) * (r⁻¹) ^ 2 = (1 + ‖p‖ ^ 2) * (r ^ 2)⁻¹ := by rw [inv_pow]; ring
      _ = r ^ 2 * (r ^ 2)⁻¹ := by rw [← hr_sq]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr_ne)
  have hnorm_q : ‖q‖ = 1 := by
    have hsq : ‖q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs] using hsum_q
    nlinarith [norm_nonneg q]
  refine ⟨?_, hnorm_q⟩
  rw [mem_realVariety_iff]
  refine Fin.lastCases ?_ fun i ↦ ?_
  · simp only [homogenizedSys_last, evalPoly_def, map_sub, map_sum, map_pow, eval_X, map_one,
      hsum_q, sub_self]
  · have hq0 : q.ofLp 0 ≠ 0 := inv_ne_zero hr_ne
    rw [homogenizedSys_castSucc, evalPoly_def, eval_homogenizePoly_of_ne_zero (f i) hq0]
    have hdiv : (fun j : Fin n ↦ q.ofLp j.succ / q.ofLp 0) = p.ofLp := by
      ext j; change (p j * r⁻¹) / r⁻¹ = p j; exact mul_div_cancel_right₀ (p j) hq0
    have hfi : MvPolynomial.eval p.ofLp (f i) = 0 := by
      simpa [evalPoly_def] using (mem_realVariety_iff f p).mp hp i
    rw [hdiv, hfi, mul_zero]

/-- If `‖a‖ ≤ 1` and `p ∈ V_ℝ(f)`, then there exists a point `q` at which
`homogenizedMu f a β q ≤ 2` for every `β : ℝ`. -/
theorem homogenizedMu_le_two_of_mem_realVariety {f : Fin k → MvPolynomial (Fin n) ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : ‖a‖ ≤ 1) (β : ℝ)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ realVariety f) :
    ∃ q : EuclideanSpace ℝ (Fin (n + 1)), homogenizedMu f a β q ≤ 2 := by
  obtain ⟨hq_var, hq_norm⟩ := homogenized_mem_realVariety_of_mem hp
  let q : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.cons (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹
      fun i ↦ p i * (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹)
  have heval : evalSys (homogenizedSys f) q = 0 :=
    (mem_realVariety_iff_evalSys (homogenizedSys f) q).mp hq_var
  have hmu : homogenizedMu f a β q = ‖q - a‖ ^ 2 / 2 := by
    rw [homogenizedMu_def, penaltyMu_def, heval, norm_zero]; ring
  have hsq : ‖q - a‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (q - a), norm_sub_le q a]
  exact ⟨q, by rw [hmu]; linarith⟩

/-- Sufficiency criterion for emptiness of `V_ℝ(f)`: if `‖a‖ ≤ 1` and `2 < homogenizedMu f a β x`
for all `x`, then `V_ℝ(f) = ∅`. -/
theorem prop_empty {f : Fin k → MvPolynomial (Fin n) ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : ‖a‖ ≤ 1) {β : ℝ}
    (hgt : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), 2 < homogenizedMu f a β x) :
    realVariety f = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨q, hq⟩ := homogenizedMu_le_two_of_mem_realVariety ha β hp
  linarith [hgt q]

/-- Minimizer form of `prop_empty`: if `‖a‖ ≤ 1` and a global minimum `xmin` of `homogenizedMu`
exceeds `2`, then `V_ℝ(f) = ∅`. -/
theorem prop_empty_of_isMin {f : Fin k → MvPolynomial (Fin n) ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : ‖a‖ ≤ 1) {β : ℝ}
    {xmin : EuclideanSpace ℝ (Fin (n + 1))}
    (hmin : IsMinOn (homogenizedMu f a β) Set.univ xmin)
    (hgt : 2 < homogenizedMu f a β xmin) :
    realVariety f = ∅ :=
  prop_empty ha fun x ↦ lt_of_lt_of_le hgt (hmin (Set.mem_univ x))

end EmptinessCriterion

section Examples

private lemma dehomogenize_zero_X0 :
    TauCeti.dehomogenize (0 : Fin 3) (X 0 : MvPolynomial (Fin 3) ℝ) = 1 := by
  simp [TauCeti.dehomogenize_X]
private lemma dehomogenize_zero_X1 :
    TauCeti.dehomogenize (0 : Fin 3) (X 1 : MvPolynomial (Fin 3) ℝ) = X 0 := by
  simp [TauCeti.dehomogenize_X]
private lemma dehomogenize_zero_X2 :
    TauCeti.dehomogenize (0 : Fin 3) (X 2 : MvPolynomial (Fin 3) ℝ) = X 1 := by
  simp [TauCeti.dehomogenize_X]; rfl

/-- Example 1 polynomial `x₀⁴ + x₁⁴ - 3 x₀ x₁ + 3 / 2` from Section 4. -/
def ex639Poly : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 + X 1 ^ 4 - 3 * X 0 * X 1 + C (3 / 2)

/-- Definitional unfolding of `ex639Poly`. -/
theorem ex639Poly_def : ex639Poly = X 0 ^ 4 + X 1 ^ 4 - 3 * X 0 * X 1 + C (3 / 2) := by
  unfold ex639Poly; rfl

@[simp]
theorem evalPoly_ex639Poly (x : EuclideanSpace ℝ (Fin 2)) :
    evalPoly ex639Poly x = x 0 ^ 4 + x 1 ^ 4 - 3 * x 0 * x 1 + 3 / 2 := by
  simp [ex639Poly_def, evalPoly_def]

/-- Exact sum-of-squares decomposition of `ex639Poly`. -/
theorem ex639Poly_sos (x : EuclideanSpace ℝ (Fin 2)) :
    evalPoly ex639Poly x =
      159 / 784 * x 0 ^ 4 + 15 / 64 * x 1 ^ 4 + 3 / 50 +
        (6 / 5 - 5 / 4 * x 0 * x 1) ^ 2 + (25 / 28 * x 0 ^ 2 - 7 / 8 * x 1 ^ 2) ^ 2 := by
  rw [evalPoly_ex639Poly]; ring

/-- Global lower bound `3 / 50 ≤ evalPoly ex639Poly x` from `ex639Poly_sos`. -/
theorem ex639Poly_ge (x : EuclideanSpace ℝ (Fin 2)) :
    3 / 50 ≤ evalPoly ex639Poly x := by
  rw [ex639Poly_sos]
  linarith [show 0 ≤ x 0 ^ 4 by positivity, show 0 ≤ x 1 ^ 4 by positivity,
    sq_nonneg (6 / 5 - 5 / 4 * x 0 * x 1), sq_nonneg (25 / 28 * x 0 ^ 2 - 7 / 8 * x 1 ^ 2)]

/-- Direct emptiness of `V_ℝ(ex639Poly)` from the sum-of-squares lower bound. -/
theorem ex639_realVariety_empty_of_sos : realVariety ![ex639Poly] = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx0 : evalPoly ex639Poly x = 0 := by
    simpa using (mem_realVariety_iff ![ex639Poly] x).mp hx 0
  linarith [ex639Poly_ge x]

private lemma totalDegree_X0_mul_X1 :
    (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
  have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
  omega

private lemma X0_mul_X1_eq_monomial :
    (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℝ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
  rw [← pow_one (X 0), ← pow_one (X 1), X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, mul_one]

private lemma isHomogeneous_C_mul_X0_sq_X1_X2 (c : ℝ) :
    (C c * X (0 : Fin 3) ^ 2 * X 1 * X 2).IsHomogeneous 4 := by
  rw [show C c * X (0 : Fin 3) ^ 2 * X 1 * X 2 = (C c * X 0 ^ 2) * (X 1 * X 2) from by ring]
  simpa using (isHomogeneous_C_mul_X_pow c (0 : Fin 3) 2).mul
    ((isHomogeneous_X (R := ℝ) (1 : Fin 3)).mul (isHomogeneous_X (R := ℝ) (2 : Fin 3)))

private lemma totalDegree_ex639Poly : ex639Poly.totalDegree = 4 := by
  apply le_antisymm
  · rw [ex639Poly_def, sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_add _ _).trans (max_le
        ((totalDegree_pow _ _).trans (by simp)) ((totalDegree_pow _ _).trans (by simp)))
    · rw [totalDegree_neg, mul_assoc, show (3 : MvPolynomial (Fin 2) ℝ) = C 3 from rfl]
      refine (totalDegree_mul _ _).trans ?_
      linarith [totalDegree_C (σ := Fin 2) (3 : ℝ), totalDegree_X0_mul_X1]
    · simp [totalDegree_C]
  · let m : Fin 2 →₀ ℕ := Finsupp.single 0 4
    have hm_ne : ex639Poly.coeff m ≠ 0 := by
      have hc : ex639Poly.coeff m =
          (X (0 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℝ).coeff m +
            (X (1 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℝ).coeff m -
            (C (3 : ℝ) * (X (0 : Fin 2) * X 1)).coeff m + (C (3 / 2 : ℝ)).coeff m := by
        rw [ex639Poly_def, show (3 * X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
          C 3 * (X 0 * X 1) from by rw [mul_assoc]; rfl]; simp
      rw [hc, coeff_X_pow, coeff_X_pow, coeff_C_mul, X0_mul_X1_eq_monomial, coeff_monomial,
        coeff_C]
      simp [m, Finsupp.ext_iff, Fin.forall_fin_two]
    simpa [m] using le_totalDegree (mem_support_iff.mpr hm_ne)

/-- Explicit homogenization of `ex639Poly` in `ℝ[x₀, x₁, x₂]` (`x₀ = h`). -/
theorem homogenizePoly_ex639Poly :
    homogenizePoly ex639Poly =
      X 1 ^ 4 + X 2 ^ 4 - 3 * X 0 ^ 2 * X 1 * X 2 + C (3 / 2 : ℝ) * X 0 ^ 4 := by
  let q : MvPolynomial (Fin 3) ℝ :=
    X 1 ^ 4 + X 2 ^ 4 - 3 * X 0 ^ 2 * X 1 * X 2 + C (3 / 2 : ℝ) * X 0 ^ 4
  have hhom_p : (homogenizePoly ex639Poly).IsHomogeneous 4 :=
    totalDegree_ex639Poly ▸ isHomogeneous_homogenizePoly ex639Poly
  have hhom_q : q.IsHomogeneous 4 := by
    have h3 : (3 * X (0 : Fin 3) ^ 2 * X 1 * X 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 4 := by
      rw [show (3 : MvPolynomial (Fin 3) ℝ) = C 3 from rfl]
      exact isHomogeneous_C_mul_X0_sq_X1_X2 3
    exact (((isHomogeneous_X_pow 1 4).add (isHomogeneous_X_pow 2 4)).sub h3).add
      (isHomogeneous_C_mul_X_pow (3 / 2 : ℝ) 0 4)
  have hdeh_q : TauCeti.dehomogenize (0 : Fin 3) q = ex639Poly := by
    simp only [q, map_add, map_sub, map_mul, map_pow, map_ofNat, dehomogenize_zero_X0,
      dehomogenize_zero_X1, dehomogenize_zero_X2, ex639Poly_def]; norm_num
  exact TauCeti.dehomogenize_injOn (R := ℝ) 0 4 hhom_p hhom_q
    ((dehomogenize_homogenizePoly ex639Poly).trans hdeh_q.symm)

private lemma ex639_homogenized_lower_bound (x : EuclideanSpace ℝ (Fin 3)) :
    3 / 56 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 ≤ evalPoly (homogenizePoly ex639Poly) x := by
  rw [homogenizePoly_ex639Poly, evalPoly_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C]
  have hid : 56 * (x 1 ^ 4 + x 2 ^ 4 - 3 * x 0 ^ 2 * x 1 * x 2 + 3 / 2 * x 0 ^ 4) -
      3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 =
      (9 * x 0 ^ 2 - (28 * x 1 * x 2 + x 1 ^ 2 + x 2 ^ 2) / 3) ^ 2 + 28 / 9 *
        (16 * (x 1 ^ 2 - x 2 ^ 2) ^ 2 + (x 1 * (x 1 - x 2)) ^ 2 +
          (x 2 * (x 1 - x 2)) ^ 2) := by ring
  linarith [show 0 ≤ 56 * (x 1 ^ 4 + x 2 ^ 4 - 3 * x 0 ^ 2 * x 1 * x 2 + 3 / 2 * x 0 ^ 4) -
    3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 from by rw [hid]; positivity]

/-- For `a = (0.3, 0.2, 0.5)` and `β = 10000`, `homogenizedMu ![ex639Poly] a 10000 x > 2`
for every `x : EuclideanSpace ℝ (Fin 3)`. -/
theorem ex639_homogenizedMu_gt_two (x : EuclideanSpace ℝ (Fin 3)) :
    2 < homogenizedMu ![ex639Poly] (WithLp.toLp 2 ![3 / 10, 1 / 5, 1 / 2]) 10000 x := by
  let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 10, 1 / 5, 1 / 2]
  rw [homogenizedMu_eq, Fin.sum_univ_one, Matrix.cons_val_zero, Fin.sum_univ_three]
  set S : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  by_cases hS : S ≤ 9 / 10
  · have h1 : (1 / 10 : ℝ) ^ 2 ≤ (S - 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖x - a‖, sq_nonneg (evalPoly (homogenizePoly ex639Poly) x)]
  · have hS_gt : 9 / 10 < S := lt_of_not_ge hS
    have hlb := ex639_homogenized_lower_bound x
    have hf_gt : (1 / 25 : ℝ) < evalPoly (homogenizePoly ex639Poly) x := by
      have hS2 : (81 / 100 : ℝ) < S ^ 2 := by nlinarith
      linarith
    have hsq_gt : (1 / 25 : ℝ) ^ 2 < evalPoly (homogenizePoly ex639Poly) x ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖x - a‖, sq_nonneg (S - 1)]

/-- Numerical witness for Example 1: at `q = (0.596, 0.565, 0.565)` (with
`2 * \bar{\mu} ≈ 28.6`), `homogenizedMu` lies in `(14, 15)`. -/
theorem ex639_homogenizedMu_sample :
    14 < homogenizedMu ![ex639Poly] (WithLp.toLp 2 ![3 / 10, 1 / 5, 1 / 2]) 10000
        (WithLp.toLp 2 ![596 / 1000, 565 / 1000, 565 / 1000]) ∧
      homogenizedMu ![ex639Poly] (WithLp.toLp 2 ![3 / 10, 1 / 5, 1 / 2]) 10000
        (WithLp.toLp 2 ![596 / 1000, 565 / 1000, 565 / 1000]) < 15 := by
  let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 10, 1 / 5, 1 / 2]
  let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![596 / 1000, 565 / 1000, 565 / 1000]
  rw [homogenizedMu_eq, Fin.sum_univ_one, Matrix.cons_val_zero, homogenizePoly_ex639Poly,
    Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [evalPoly_def, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, map_add, map_sub,
    map_mul, map_pow, map_ofNat, eval_X, eval_C]
  norm_num [q, a]

/-- Certification via `prop_empty` that `V_ℝ(ex639Poly) = ∅`. -/
theorem ex639_realVariety_empty : realVariety ![ex639Poly] = ∅ := by
  let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 10, 1 / 5, 1 / 2]
  have ha : ‖a‖ ≤ 1 := by
    have hsq : ‖a‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]; norm_num [a]
    nlinarith [norm_nonneg a]
  exact prop_empty ha ex639_homogenizedMu_gt_two

/-- Example 2 polynomial `(x₀ x₁ - 1)² + x₁²` from Section 4. -/
def ex652Poly : MvPolynomial (Fin 2) ℝ :=
  (X 0 * X 1 - 1) ^ 2 + X 1 ^ 2

/-- Definitional unfolding of `ex652Poly`. -/
theorem ex652Poly_def : ex652Poly = (X 0 * X 1 - 1) ^ 2 + X 1 ^ 2 := by
  unfold ex652Poly; rfl

@[simp]
theorem evalPoly_ex652Poly (x : EuclideanSpace ℝ (Fin 2)) :
    evalPoly ex652Poly x = (x 0 * x 1 - 1) ^ 2 + x 1 ^ 2 := by
  simp [ex652Poly_def, evalPoly_def]

/-- The real variety of `ex652Poly` is empty. -/
theorem ex652_realVariety_empty : realVariety ![ex652Poly] = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx0 : evalPoly ex652Poly x = 0 := by
    simpa using (mem_realVariety_iff ![ex652Poly] x).mp hx 0
  rw [evalPoly_ex652Poly] at hx0
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 * x 1 - 1)])
  rw [hx1] at hx0; norm_num at hx0

private lemma totalDegree_ex652Poly : ex652Poly.totalDegree = 4 := by
  apply le_antisymm
  · rw [ex652Poly_def]
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_pow _ _).trans (by simp)))
    refine (totalDegree_pow _ _).trans ?_
    have hsub : (X (0 : Fin 2) * X 1 - 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      rw [sub_eq_add_neg]
      exact (totalDegree_add _ _).trans
        (max_le totalDegree_X0_mul_X1 (by rw [totalDegree_neg]; simp))
    omega
  · let m : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
    have hm_ne : ex652Poly.coeff m ≠ 0 := by
      have hexp : ex652Poly = X 0 ^ 2 * X 1 ^ 2 - 2 * X 0 * X 1 + 1 + X 1 ^ 2 := by
        rw [ex652Poly_def]; ring
      have hx0212 : (X (0 : Fin 2) ^ 2 * X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ) =
          monomial m 1 := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hc : ex652Poly.coeff m =
          (monomial m (1 : ℝ)).coeff m - (C (2 : ℝ) * (X (0 : Fin 2) * X 1)).coeff m +
            (C (1 : ℝ)).coeff m + (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).coeff m := by
        rw [hexp, hx0212, show (2 * X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
          C 2 * (X 0 * X 1) from by rw [mul_assoc]; rfl,
          show (1 : MvPolynomial (Fin 2) ℝ) = C 1 from rfl]; simp
      rw [hc, coeff_monomial, coeff_C_mul, X0_mul_X1_eq_monomial, coeff_monomial, coeff_C,
        coeff_X_pow]
      simp [m, Finsupp.ext_iff, Fin.forall_fin_two]
    have hm_deg : m.degree = 4 := by simp [m, map_add, Finsupp.degree_single]
    exact hm_deg ▸ le_totalDegree (mem_support_iff.mpr hm_ne)

/-- Explicit homogenization of `ex652Poly` in `ℝ[x₀, x₁, x₂]` (`x₀ = h`). -/
theorem homogenizePoly_ex652Poly :
    homogenizePoly ex652Poly =
      X 0 ^ 4 - 2 * X 0 ^ 2 * X 1 * X 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 := by
  let q : MvPolynomial (Fin 3) ℝ :=
    X 0 ^ 4 - 2 * X 0 ^ 2 * X 1 * X 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2
  have hhom_p : (homogenizePoly ex652Poly).IsHomogeneous 4 :=
    totalDegree_ex652Poly ▸ isHomogeneous_homogenizePoly ex652Poly
  have hhom_q : q.IsHomogeneous 4 := by
    have h2 : (2 * X (0 : Fin 3) ^ 2 * X 1 * X 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 4 := by
      rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from rfl]
      exact isHomogeneous_C_mul_X0_sq_X1_X2 2
    have h02 : (X (0 : Fin 3) ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 4 :=
      (isHomogeneous_X_pow 0 2).mul (isHomogeneous_X_pow 2 2)
    have h12 : (X (1 : Fin 3) ^ 2 * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 4 :=
      (isHomogeneous_X_pow 1 2).mul (isHomogeneous_X_pow 2 2)
    exact (((isHomogeneous_X_pow 0 4).sub h2).add h02).add h12
  have hdeh_q : TauCeti.dehomogenize (0 : Fin 3) q = ex652Poly := by
    simp only [q, map_add, map_sub, map_mul, map_pow, map_ofNat, dehomogenize_zero_X0,
      dehomogenize_zero_X1, dehomogenize_zero_X2, ex652Poly_def]; ring
  exact TauCeti.dehomogenize_injOn (R := ℝ) 0 4 hhom_p hhom_q
    ((dehomogenize_homogenizePoly ex652Poly).trans hdeh_q.symm)

/-- For `a = 0` and every `β : ℝ`, `homogenizedMu ![ex652Poly] 0 β` evaluates to `1 / 2` at
`q = (0, 1, 0)`. -/
theorem ex652_homogenizedMu_at_point (β : ℝ) :
    homogenizedMu ![ex652Poly] 0 β (WithLp.toLp 2 ![0, 1, 0]) = 1 / 2 := by
  let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  rw [homogenizedMu_eq, Fin.sum_univ_one, Matrix.cons_val_zero, homogenizePoly_ex652Poly,
    Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [evalPoly_def, sub_zero, Real.norm_eq_abs, sq_abs, map_add, map_sub,
    map_mul, map_pow, map_ofNat, eval_X]
  norm_num [q]

/-- Hence `homogenizedMu ![ex652Poly] 0 β` never stays above `2` for any `β : ℝ`, even though
`V_ℝ(ex652Poly) = ∅`. -/
theorem ex652_homogenizedMu_le_half (β : ℝ) :
    ∃ q : EuclideanSpace ℝ (Fin 3), homogenizedMu ![ex652Poly] 0 β q ≤ 1 / 2 :=
  ⟨WithLp.toLp 2 ![0, 1, 0], (ex652_homogenizedMu_at_point β).le⟩

/-- In particular, `prop_empty` with `a = 0` cannot certify the emptiness of `V_ℝ(ex652Poly)`
for any penalty parameter `β : ℝ`. -/
theorem ex652_not_prop_empty (β : ℝ) :
    ¬ ∀ x : EuclideanSpace ℝ (Fin 3), 2 < homogenizedMu ![ex652Poly] 0 β x := fun h ↦ by
  linarith [ex652_homogenizedMu_at_point β, h (WithLp.toLp 2 ![0, 1, 0])]

end Examples

end Papers.arxiv_2101_12453
