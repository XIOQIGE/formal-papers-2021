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

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Compactness.Compact

/-!
# Counterexample to Uniqueness in Corollary 5.3 (Section 5)

Open-set counterexample refuting global uniqueness of nearby solutions in Corollary 5.3
(Section 5) of Wenyuan Wu and Changbo Chen, *"A Companion Curve Tracing Method for
Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`).

## Main declarations

- `corEst3Poly`, `corEst3OpenSet`, `corEst3OpenSet_isOpen`, `corEst3OpenSet_nonempty`,
  `corEst3_variety_eq`, `corEst3_isMinOn`, `corEst3_sysDegreeIndex`, `corEst3_counterexample`.
-/

public section

noncomputable section

open MvPolynomial Set Filter
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2101_12453

section Discrepancy3CorEst3Counterexample

/-- Counterexample polynomial `f₀ = x₀⁶ + (x₁² - x₀³)²` (Corollary 5.3). -/
def corEst3Poly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 6 + (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3) ^ 2

/-- Open box `(1/2, 2) × (-1/2, 1/2)` in `EuclideanSpace ℝ (Fin 2)` for
`corEst3_counterexample`. -/
def corEst3OpenSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {a | a 0 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ a 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)}

theorem corEst3OpenSet_isOpen : IsOpen corEst3OpenSet := by
  have h0 : Continuous fun a : EuclideanSpace ℝ (Fin 2) ↦ a 0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have h1 : Continuous fun a : EuclideanSpace ℝ (Fin 2) ↦ a 1 :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

theorem corEst3OpenSet_nonempty : corEst3OpenSet.Nonempty :=
  ⟨WithLp.toLp 2 ![1, 0], ⟨by norm_num, by norm_num⟩⟩

theorem corEst3_variety_eq : realVariety ![corEst3Poly] = {0} := by
  ext x
  rw [mem_realVariety_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [Matrix.cons_val_zero, corEst3Poly, evalPoly_def, map_add, map_pow, map_sub,
      eval_X] at h0
    have ha : x.ofLp 0 ^ 6 = 0 := by
      nlinarith only [h0, sq_nonneg (x.ofLp 0 ^ 3), sq_nonneg (x.ofLp 1 ^ 2 - x.ofLp 0 ^ 3)]
    have hb : (x.ofLp 1 ^ 2 - x.ofLp 0 ^ 3) ^ 2 = 0 := by
      nlinarith only [h0, sq_nonneg (x.ofLp 0 ^ 3), sq_nonneg (x.ofLp 1 ^ 2 - x.ofLp 0 ^ 3)]
    have hx0 : x.ofLp 0 = 0 := eq_zero_of_pow_eq_zero ha
    have hx1 : x.ofLp 1 = 0 := by
      have hsq : x.ofLp 1 ^ 2 = 0 := by
        have hsub : x.ofLp 1 ^ 2 - x.ofLp 0 ^ 3 = 0 := eq_zero_of_pow_eq_zero hb
        simpa [hx0] using hsub
      exact eq_zero_of_pow_eq_zero hsq
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  · rintro rfl i
    fin_cases i
    rw [evalPoly_def]
    change MvPolynomial.eval (0 : Fin 2 → ℝ) corEst3Poly = 0
    simp [corEst3Poly]

theorem corEst3_isMinOn (a : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (distSq a) (realVariety ![corEst3Poly]) 0 := by
  intro x hx
  rw [corEst3_variety_eq, Set.mem_singleton_iff] at hx
  subst hx
  exact le_rfl

theorem corEst3_sysDegreeIndex : sysDegreeIndex ![corEst3Poly] 0 = 6 := by
  have hshift : shiftPoly corEst3Poly (0 : Fin 2 → ℝ) = corEst3Poly := by
    rw [shiftPoly_def]; simp [corEst3Poly]
  have hle : degreeIndex corEst3Poly ≤ 6 := by
    refine (degreeIndex_le_totalDegree corEst3Poly).trans ?_
    rw [corEst3Poly]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have hsub : (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 3 := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_smul_le (-1 : ℝ) _).trans (by simp)
    omega
  have hge : 6 ≤ degreeIndex corEst3Poly := by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hv_ne : v ≠ 0 := fun hv ↦ by
      have := congrFun (congrArg WithLp.ofLp hv) 0; simp [v] at this
    have hline : lineRestrictPoly corEst3Poly v.ofLp = 2 * Polynomial.X ^ 6 := by
      rw [lineRestrictPoly_def, corEst3Poly]; simp [v]; ring
    have hline_ne : lineRestrictPoly corEst3Poly v.ofLp ≠ 0 :=
      hline ▸ mul_ne_zero two_ne_zero (pow_ne_zero 6 Polynomial.X_ne_zero)
    have htr : (lineRestrictPoly corEst3Poly v.ofLp).natTrailingDegree = 6 := by
      have hC : (2 : Polynomial ℝ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
      rw [hline, hC, Polynomial.natTrailingDegree_mul_X_pow
        (Polynomial.C_ne_zero.mpr two_ne_zero) 6, Polynomial.natTrailingDegree_C, zero_add]
    simpa [htr] using natTrailingDegree_le_degreeIndex hv_ne hline_ne
  rw [sysDegreeIndex_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton, Matrix.cons_val_zero]
  change degreeIndex (shiftPoly corEst3Poly (0 : Fin 2 → ℝ)) = 6
  rw [hshift, le_antisymm hle hge]

private lemma poly_pow12_ineq (u : ℝ) (hu : 0 ≤ u) : 0 ≤ u ^ 12 - 12 * u + 11 := by
  have h : u ^ 12 - 12 * u + 11 = (u - 1) ^ 2 * (u ^ 10 + 2 * u ^ 9 + 3 * u ^ 8 +
      4 * u ^ 7 + 5 * u ^ 6 + 6 * u ^ 5 + 7 * u ^ 4 + 8 * u ^ 3 + 9 * u ^ 2 + 10 * u + 11) := by
    ring
  rw [h]; positivity

private lemma poly_pow8_ineq (u : ℝ) (hu : 0 ≤ u) : 0 ≤ u ^ 8 - 8 * u + 7 := by
  have h : u ^ 8 - 8 * u + 7 = (u - 1) ^ 2 * (u ^ 6 + 2 * u ^ 5 + 3 * u ^ 4 +
      4 * u ^ 3 + 5 * u ^ 2 + 6 * u + 7) := by
    ring
  rw [h]; positivity

private lemma young_pow12_lower {a0 β x0 : ℝ} (ha0 : 0 < a0) (hβ : 0 < β) (hx0 : 0 ≤ x0) :
    -((11 / 6 : ℝ) * a0 * (a0 / (24 * β)) ^ ((1 : ℝ) / 11)) ≤ 4 * β * x0 ^ 12 - 2 * a0 * x0 := by
  set xs : ℝ := (a0 / (24 * β)) ^ ((1 : ℝ) / 11)
  have hxs_pos : 0 < xs := Real.rpow_pos_of_pos (by positivity) _
  have hxs11 : xs ^ 11 = a0 / (24 * β) := by
    rw [← Real.rpow_natCast xs 11, ← Real.rpow_mul (by positivity)]; norm_num
  have hmul := mul_le_mul_of_nonneg_left (poly_pow12_ineq (x0 / xs) (div_nonneg hx0 hxs_pos.le))
    (show 0 ≤ (a0 / 6) * xs by positivity)
  rw [mul_zero] at hmul
  have hid : (a0 / 6) * xs * ((x0 / xs) ^ 12 - 12 * (x0 / xs) + 11) =
      4 * β * x0 ^ 12 - 2 * a0 * x0 + (11 / 6) * a0 * xs := by
    have h12 : xs ^ 12 = xs ^ 11 * xs := by ring
    have hsub : (a0 / 6) * xs * ((x0 / xs) ^ 12 - 12 * (x0 / xs) + 11) =
        ((a0 / 6) / xs ^ 11) * x0 ^ 12 - 2 * a0 * x0 + (11 / 6) * a0 * xs := by
      rw [div_pow, h12]; field_simp [hxs_pos.ne']; ring
    rw [hsub, hxs11]; field_simp [ha0.ne', hβ.ne']; ring
  linarith

private lemma young_pow8_lower {β x1 : ℝ} (hβ : 0 < β) :
    -((7 / 8 : ℝ) * (8 * β) ^ (-(1 : ℝ) / 7)) ≤ β * x1 ^ 8 - |x1| := by
  set ys : ℝ := (8 * β) ^ (-(1 : ℝ) / 7)
  have hys_pos : 0 < ys := Real.rpow_pos_of_pos (by positivity) _
  have hys7 : ys ^ 7 = (8 * β)⁻¹ := by
    rw [← Real.rpow_natCast ys 7, ← Real.rpow_mul (by positivity)]; norm_num [Real.rpow_neg_one]
  have hmul := mul_le_mul_of_nonneg_left
    (poly_pow8_ineq (|x1| / ys) (div_nonneg (abs_nonneg x1) hys_pos.le))
    (show 0 ≤ (1 / 8 : ℝ) * ys by positivity)
  rw [mul_zero] at hmul
  have hid : (1 / 8 : ℝ) * ys * ((|x1| / ys) ^ 8 - 8 * (|x1| / ys) + 7) =
      β * x1 ^ 8 - |x1| + (7 / 8) * ys := by
    have habs8 : |x1| ^ 8 = x1 ^ 8 := by
      rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, sq_abs, ← pow_mul]
    have h8 : ys ^ 8 = ys ^ 7 * ys := by ring
    have hsub : (1 / 8 : ℝ) * ys * ((|x1| / ys) ^ 8 - 8 * (|x1| / ys) + 7) =
        ((1 / 8 : ℝ) / ys ^ 7) * x1 ^ 8 - |x1| + (7 / 8) * ys := by
      rw [div_pow, habs8, h8]; field_simp [hys_pos.ne']
    rw [hsub, hys7]; field_simp [hβ.ne']
  linarith

private lemma corEst3_two_mul_penalty_eq (a : EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    2 * penaltyMu ![corEst3Poly] a β x - (a 0 ^ 2 + a 1 ^ 2) =
      β * (x 0 ^ 6 + (x 1 ^ 2 - x 0 ^ 3) ^ 2) ^ 2 +
        (x 0 ^ 2 - 2 * a 0 * x 0) + (x 1 ^ 2 - 2 * a 1 * x 1) := by
  rw [penaltyMu_eq, distSq_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, corEst3Poly, evalPoly_def, map_add, map_pow, map_sub,
    eval_X]
  change 2 * ((β * (x 0 ^ 6 + (x 1 ^ 2 - x 0 ^ 3) ^ 2) ^ 2 +
    ((x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2)) / 2) - (a 0 ^ 2 + a 1 ^ 2) = _
  ring

private lemma corEst3_box_norm_bound {a x : EuclideanSpace ℝ (Fin 2)} {β : ℝ}
    (ha : a ∈ corEst3OpenSet) (hβ : 1 ≤ β)
    (hx0 : 0 ≤ x 0 ∧ x 0 ≤ 1 / 4) (hx1 : |x 1| ≤ 1 / 4)
    (hval : 2 * penaltyMu ![corEst3Poly] a β x - (a 0 ^ 2 + a 1 ^ 2) ≤ 0) :
    ‖x - 0‖ ≤ 5 * β ^ (-(1 : ℝ) / 11) := by
  have ha1_abs : |a 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ha.2.1], ha.2.2.le⟩
  rw [corEst3_two_mul_penalty_eq] at hval
  have hpoly_le : β * (x 0 ^ 6 + (x 1 ^ 2 - x 0 ^ 3) ^ 2) ^ 2 ≤ 4 * x 0 + |x 1| := by
    have h2a0 : 2 * a 0 * x 0 ≤ 4 * x 0 := by have := ha.1.2.le; nlinarith [hx0.1]
    have h2a1 : 2 * a 1 * x 1 ≤ |x 1| := by
      have ha12 : |2 * a 1| ≤ 1 := by rw [abs_mul, abs_of_pos two_pos]; linarith
      calc 2 * a 1 * x 1 ≤ |2 * a 1 * x 1| := le_abs_self _
        _ = |2 * a 1| * |x 1| := abs_mul _ _
        _ ≤ 1 * |x 1| := mul_le_mul_of_nonneg_right ha12 (abs_nonneg _)
        _ = |x 1| := one_mul _
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hdiff4 : (x 1 ^ 2 - x 0 ^ 3) ^ 4 ≤ 2 / β := by
    have h1 : (x 1 ^ 2 - x 0 ^ 3) ^ 4 ≤ (x 0 ^ 6 + (x 1 ^ 2 - x 0 ^ 3) ^ 2) ^ 2 := by
      have hsq : (x 1 ^ 2 - x 0 ^ 3) ^ 2 ≤ x 0 ^ 6 + (x 1 ^ 2 - x 0 ^ 3) ^ 2 :=
        le_add_of_nonneg_left (by positivity)
      exact (show (x 1 ^ 2 - x 0 ^ 3) ^ 4 = ((x 1 ^ 2 - x 0 ^ 3) ^ 2) ^ 2 by ring) ▸
        pow_le_pow_left₀ (by positivity) hsq 2
    exact (le_div_iff₀' (by positivity : 0 < β)).mpr
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        (hpoly_le.trans (by linarith [hx0.2, hx1])))
  set ρ : ℝ := β ^ (-(1 : ℝ) / 11)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  have hρ11 : β * ρ ^ 11 = 1 := by
    rw [← Real.rpow_natCast ρ 11, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one, mul_inv_cancel₀ (by positivity : β ≠ 0)]
  have h2_8 : (2 / β) ^ ((1 : ℝ) / 8) ≤ 2 * ρ := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr (by positivity)),
      ← Real.rpow_neg_one β, ← Real.rpow_mul (by positivity)]
    have h2c : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 : ℝ) / 8 ≤ 1)).trans_eq
        (Real.rpow_one 2)
    have heq : (-1 : ℝ) * (1 / 8) = -(1 : ℝ) / 8 := by ring
    rw [heq]
    exact mul_le_mul h2c (Real.rpow_le_rpow_of_exponent_le hβ (by norm_num))
      (by positivity) (by positivity)
  have hx1_sq : x 1 ^ 2 ≤ x 0 ^ 2 + (2 / β) ^ ((1 : ℝ) / 4) := by
    have h4 : |x 1 ^ 2 - x 0 ^ 3| ^ 4 ≤ 2 / β := by
      have : |x 1 ^ 2 - x 0 ^ 3| ^ 4 = (x 1 ^ 2 - x 0 ^ 3) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      linarith
    have hr := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) 4) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (abs_nonneg _)] at hr
    norm_num at hr
    have hx32 : x 0 ^ 3 ≤ x 0 ^ 2 := by nlinarith [hx0.1, hx0.2]
    linarith [(le_abs_self (x 1 ^ 2 - x 0 ^ 3)).trans hr]
  have hx1_abs : |x 1| ≤ x 0 + 2 * ρ := by
    have hsq : ((2 / β) ^ ((1 : ℝ) / 8)) ^ 2 = (2 / β) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    have hsqrt : x 1 ^ 2 ≤ (x 0 + (2 / β) ^ ((1 : ℝ) / 8)) ^ 2 := by
      nlinarith [hx0.1, Real.rpow_nonneg (show 0 ≤ 2 / β by positivity) ((1 : ℝ) / 8)]
    have habs : |x 1| ≤ x 0 + (2 / β) ^ ((1 : ℝ) / 8) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsqrt).trans_eq
        (Real.sqrt_sq (add_nonneg hx0.1 (Real.rpow_nonneg (by positivity) _)))
    linarith
  have hx0_bd : x 0 ≤ 2 * ρ := by
    by_contra hgt; push Not at hgt
    have hx012 : β * x 0 ^ 12 ≤ 5 * x 0 + 2 * ρ := by
      have h12 : β * x 0 ^ 12 ≤ β * (x 0 ^ 6 + (x 1 ^ 2 - x 0 ^ 3) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left ((show x 0 ^ 12 = (x 0 ^ 6) ^ 2 by ring) ▸
          pow_le_pow_left₀ (by positivity)
            (le_add_of_nonneg_right (sq_nonneg _)) 2) (by positivity)
      linarith
    have hbig : 2048 * x 0 < β * x 0 ^ 12 := by
      have hp11 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 11 ≠ 0)
      have hβ11 : 2048 < β * x 0 ^ 11 := by
        calc (2048 : ℝ) = β * (2 * ρ) ^ 11 := by
              rw [mul_pow, ← mul_assoc, mul_comm β (2 ^ 11), mul_assoc, hρ11]; norm_num
          _ < β * x 0 ^ 11 := mul_lt_mul_of_pos_left hp11 (by positivity)
      calc 2048 * x 0 < (β * x 0 ^ 11) * x 0 := mul_lt_mul_of_pos_right hβ11 (by linarith)
        _ = β * x 0 ^ 12 := by ring
    linarith
  have hx1_bd : |x 1| ≤ 4 * ρ := by linarith
  have hnorm_sq : ‖x - 0‖ ^ 2 ≤ (5 * ρ) ^ 2 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hx0_sq : x 0 ^ 2 ≤ (2 * ρ) ^ 2 := by nlinarith [hx0.1]
    have hx1_sq' : x 1 ^ 2 ≤ (4 * ρ) ^ 2 :=
      sq_abs (x 1) ▸ (by nlinarith [abs_nonneg (x 1)])
    nlinarith [sq_nonneg ρ]
  nlinarith [norm_nonneg (x - 0), show 0 ≤ 5 * ρ by positivity]

private lemma corEst3_edge1_gap {a0 β : ℝ} (ha0 : 1 / 2 < a0) (hβ : (500 : ℝ) ^ 11 ≤ β) :
    (7 / 8 : ℝ) * (8 * β) ^ (-(1 : ℝ) / 7) <
      (109 / 132 : ℝ) * (a0 / (6 * β)) ^ ((1 : ℝ) / 11) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hr_lb : (1 / (12 * β)) ^ ((1 : ℝ) / 11) < (a0 / (6 * β)) ^ ((1 : ℝ) / 11) := by
    refine Real.rpow_lt_rpow (by positivity) ?_ (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [ha0, hβ_pos]
  have h77 : (2 * (12 * β) ^ ((1 : ℝ) / 11)) ^ 77 < ((8 * β) ^ ((1 : ℝ) / 7)) ^ 77 := by
    have hL : (2 * (12 * β) ^ ((1 : ℝ) / 11)) ^ 77 = 2 ^ 77 * (12 * β) ^ 7 := by
      rw [mul_pow, ← Real.rpow_natCast ((12 * β) ^ ((1 : ℝ) / 11)) 77,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hR : ((8 * β) ^ ((1 : ℝ) / 7)) ^ 77 = (8 * β) ^ 11 := by
      rw [← Real.rpow_natCast _ 77, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hL, hR]
    have hβ4 : (500 : ℝ) ^ 44 ≤ β ^ 4 := by
      simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) hβ 4
    have hpow4 : (2 ^ 77 * 12 ^ 7 : ℝ) < 8 ^ 11 * β ^ 4 :=
      lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left hβ4 (by positivity))
    calc 2 ^ 77 * (12 * β) ^ 7 = (2 ^ 77 * 12 ^ 7) * β ^ 7 := by ring
      _ < (8 ^ 11 * β ^ 4) * β ^ 7 := mul_lt_mul_of_pos_right hpow4 (pow_pos hβ_pos 7)
      _ = (8 * β) ^ 11 := by ring
  have hlt77 := lt_of_pow_lt_pow_left₀ 77 (by positivity) h77
  have hinv := inv_strictAnti₀ (by positivity) hlt77
  rw [mul_inv, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)] at hinv
  have h12inv : ((12 * β) ^ ((1 : ℝ) / 11))⁻¹ = (1 / (12 * β)) ^ ((1 : ℝ) / 11) := by
    rw [← Real.inv_rpow (by positivity), ← one_div]
  rw [h12inv] at hinv
  have hcmp : (8 * β) ^ (-(1 : ℝ) / 7) < (1 / 2 : ℝ) * (1 / (12 * β)) ^ ((1 : ℝ) / 11) := by
    simpa [one_div, neg_div] using hinv
  have h78 : (7 / 8 : ℝ) * (8 * β) ^ (-(1 : ℝ) / 7) <
      (7 / 16 : ℝ) * (1 / (12 * β)) ^ ((1 : ℝ) / 11) := by linarith only [hcmp]
  have h1 := mul_lt_mul_of_pos_left hr_lb (by norm_num : (0 : ℝ) < 7 / 16)
  have hrp : 0 < (a0 / (6 * β)) ^ ((1 : ℝ) / 11) := Real.rpow_pos_of_pos (by positivity) _
  exact h78.trans (h1.trans (mul_lt_mul_of_pos_right (by norm_num) hrp))

private lemma corEst3_edge2_gap {a0 β : ℝ} (ha0 : 1 / 2 < a0) (hβ : 0 < β) :
    (11 / 6 : ℝ) * a0 * (a0 / (24 * β)) ^ ((1 : ℝ) / 11) <
      (11 / 6 : ℝ) * a0 * (a0 / (6 * β)) ^ ((1 : ℝ) / 11) -
        (1 / 11 : ℝ) * (a0 / (6 * β)) ^ ((1 : ℝ) / 11) := by
  have ha0_pos : 0 < a0 := by linarith only [ha0]
  set r : ℝ := (a0 / (6 * β)) ^ ((1 : ℝ) / 11)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have h14_lt : (1 / 4 : ℝ) ^ ((1 : ℝ) / 11) < 9 / 10 := by
    refine lt_of_pow_lt_pow_left₀ 11 (by positivity) ?_
    rw [← Real.rpow_natCast _ 11, ← Real.rpow_mul (by positivity)]; norm_num
  have hr_ratio : (a0 / (24 * β)) ^ ((1 : ℝ) / 11) = (1 / 4 : ℝ) ^ ((1 : ℝ) / 11) * r := by
    dsimp [r]; rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  rw [hr_ratio]
  have h1 : (11 / 6 : ℝ) * a0 * ((1 / 4 : ℝ) ^ ((1 : ℝ) / 11) * r) <
      (11 / 6 : ℝ) * a0 * ((9 / 10 : ℝ) * r) := by
    calc (11 / 6 : ℝ) * a0 * ((1 / 4 : ℝ) ^ ((1 : ℝ) / 11) * r)
        = ((11 / 6 : ℝ) * a0 * r) * (1 / 4 : ℝ) ^ ((1 : ℝ) / 11) := by ring
      _ < ((11 / 6 : ℝ) * a0 * r) * (9 / 10 : ℝ) := mul_lt_mul_of_pos_left h14_lt (by positivity)
      _ = (11 / 6 : ℝ) * a0 * ((9 / 10 : ℝ) * r) := by ring
  have h2 : (11 / 6 : ℝ) * a0 * ((9 / 10 : ℝ) * r) <
      (11 / 6 : ℝ) * a0 * r - (1 / 11 : ℝ) * r := by
    have hcoef : (0 : ℝ) < (11 / 60 : ℝ) * a0 - 1 / 11 := by linarith only [ha0]
    have hdiff : ((11 / 6 : ℝ) * a0 * r - (1 / 11 : ℝ) * r) -
        (11 / 6 : ℝ) * a0 * ((9 / 10 : ℝ) * r) = ((11 / 60 : ℝ) * a0 - 1 / 11) * r := by ring
    linarith only [hdiff, mul_pos hcoef hr_pos]
  exact h1.trans h2

private lemma corEst3_quad_lower {a1 y : ℝ} (ha1 : |a1| < 1 / 2) (hy : |y| ≤ 1 / 4) :
    -(1 / 4 : ℝ) ≤ y ^ 2 - 2 * a1 * y := by
  have h2a1 : 2 * a1 * y ≤ 1 / 4 := by
    calc 2 * a1 * y ≤ |2 * a1 * y| := le_abs_self _
      _ = 2 * |a1| * |y| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (1 / 2) * (1 / 4) := by gcongr
      _ = 1 / 4 := by norm_num
  linarith only [h2a1, sq_nonneg y]

private lemma corEst3_interior_branch (a : EuclideanSpace ℝ (Fin 2)) (β : ℝ) (s : ℝ)
    (ha : a ∈ corEst3OpenSet) (hβ : (500 : ℝ) ^ 11 ≤ β) (hs : s = 1 ∨ s = -1) :
    ∃ p' : EuclideanSpace ℝ (Fin 2),
      0 < p' 0 ∧ p' 0 < 1 / 4 ∧ 0 < s * p' 1 ∧ s * p' 1 < 1 / 4 ∧
      IsLocalMin (penaltyMu ![corEst3Poly] a β) p' ∧
      criticalMap ![corEst3Poly] β p' = a ∧
      ‖p' - 0‖ ≤ 5 * β ^ (-(1 : ℝ) / 11) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hβ_ge1 : 1 ≤ β := le_trans (by norm_num) hβ
  have ha0_pos : 0 < a 0 := by linarith [ha.1.1]
  have ha0_gt : 1 / 2 < a 0 := ha.1.1
  have ha0_lt : a 0 < 2 := ha.1.2
  have ha1_abs : |a 1| < 1 / 2 := abs_lt.mpr ⟨by linarith [ha.2.1], ha.2.2⟩
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ s * x 1 :=
    continuous_const.mul ((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous)
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 ≤ x 0 ∧ x 0 ≤ 1 / 4 ∧ 0 ≤ s * x 1 ∧ s * x 1 ≤ 1 / 4}
  have hB_closed : IsClosed B := by
    have hB_eq : B = {x | (0 : ℝ) ≤ x 0} ∩ {x | x 0 ≤ (1 / 4 : ℝ)} ∩
        ({x | (0 : ℝ) ≤ s * x 1} ∩ {x | s * x 1 ≤ (1 / 4 : ℝ)}) := by
      ext x; simp [B, and_assoc]
    rw [hB_eq]
    exact ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const))
  have hB_sub : B ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx1_abs : |x 1| ≤ 1 / 4 := by
      have : |s * x 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hx.2.2.1], hx.2.2.2⟩
      rwa [abs_mul, hs_abs, one_mul] at this
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hx0_sq : x 0 ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith only [hx.1, hx.2.1]
      have hx1_sq : x 1 ^ 2 ≤ (1 / 4) ^ 2 :=
        sq_abs (x 1) ▸ (by nlinarith only [abs_nonneg (x 1), hx1_abs])
      linarith only [hx0_sq, hx1_sq]
    nlinarith only [norm_nonneg x, hsq]
  have hB_compact : IsCompact B := (isCompact_closedBall 0 1).of_isClosed_subset hB_closed hB_sub
  let r : ℝ := (a 0 / (6 * β)) ^ ((1 : ℝ) / 11)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr11 : r ^ 11 = a 0 / (6 * β) := by
    rw [← Real.rpow_natCast r 11, ← Real.rpow_mul (by positivity)]; norm_num
  have hr_lt : r < 1 / 500 := by
    have hsub : a 0 / (6 * β) < (1 / 500 : ℝ) ^ 11 := by
      have h2 : (2 : ℝ) / (6 * 500 ^ 11) < (1 / 500 : ℝ) ^ 11 := by norm_num
      have h3 : a 0 / (6 * β) < 2 / (6 * β) := div_lt_div_of_pos_right ha0_lt (by positivity)
      have h4 : 2 / (6 * β) ≤ 2 / (6 * 500 ^ 11) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hβ])
      linarith only [h2, h3, h4]
    exact lt_of_pow_lt_pow_left₀ 11 (by positivity) (hr11.symm ▸ hsub)
  have hr_eq_sq : r = (r ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; norm_num
  have hr_half_lt : r ^ ((1 : ℝ) / 2) < 1 / 22 := by
    have hlt : (r ^ ((1 : ℝ) / 2)) ^ 2 < (1 / 22 : ℝ) ^ 2 := by linarith only [hr_eq_sq, hr_lt]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt
  let r32 : ℝ := r ^ ((3 : ℝ) / 2)
  have hr32_pos : 0 < r32 := Real.rpow_pos_of_pos hr_pos _
  have hr32_eq : r32 = r * r ^ ((1 : ℝ) / 2) := by
    dsimp [r32]; rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hr_pos, Real.rpow_one]
  have hr32_sq : r32 ^ 2 = r ^ 3 := by
    dsimp [r32]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]; norm_num
  have hr32_lt : r32 < 1 / 4 := by rw [hr32_eq]; nlinarith only [hr_lt, hr_half_lt, hr_pos]
  let testPt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, s * r32]
  have ht0 : testPt 0 = r := rfl
  have ht1 : testPt 1 = s * r32 := rfl
  have hs_r32 : s * (s * r32) = r32 := by rw [← mul_assoc, ← sq, hs2, one_mul]
  have htest_mem : testPt ∈ B :=
    ⟨by rw [ht0]; exact hr_pos.le, by rw [ht0]; linarith only [hr_lt],
      by rw [ht1, hs_r32]; exact hr32_pos.le, by rw [ht1, hs_r32]; exact hr32_lt.le⟩
  have htest_val :
      2 * penaltyMu ![corEst3Poly] a β testPt - (a 0 ^ 2 + a 1 ^ 2) ≤
        -(11 / 6 : ℝ) * a 0 * r + (1 / 11 : ℝ) * r := by
    rw [corEst3_two_mul_penalty_eq, ht0, ht1]
    have hvan : (s * r32) ^ 2 - r ^ 3 = 0 := by rw [mul_pow, hs2, one_mul, hr32_sq, sub_self]
    have hβr : β * (r ^ 6 + 0 ^ 2) ^ 2 = (a 0 / 6) * r := by
      have : β * (r ^ 6 + 0 ^ 2) ^ 2 = β * r ^ 11 * r := by ring
      rw [this, hr11]; field_simp [hβ_pos.ne']
    have ha1_term : -(2 * a 1 * (s * r32)) ≤ r32 := by
      have h1 : |2 * a 1 * s| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, hs_abs, mul_one]; linarith only [ha1_abs]
      calc -(2 * a 1 * (s * r32)) = -(2 * a 1 * s) * r32 := by ring
        _ ≤ |2 * a 1 * s| * r32 := mul_le_mul_of_nonneg_right (neg_le_abs _) hr32_pos.le
        _ ≤ 1 * r32 := mul_le_mul_of_nonneg_right h1 hr32_pos.le
        _ = r32 := one_mul _
    have hpoly_rem : r ^ 2 + (r32 ^ 2 - 2 * a 1 * (s * r32)) ≤ (1 / 11 : ℝ) * r := by
      have hr2_le : r ^ 2 ≤ (1 / 2 : ℝ) * r32 := by
        have hsq_eq : r ^ 2 = r32 * r ^ ((1 : ℝ) / 2) := by
          rw [hr32_eq, mul_assoc, ← sq, ← hr_eq_sq, sq]
        rw [hsq_eq]
        nlinarith only [hr_half_lt, hr32_pos]
      have hr32_sq_le : r32 ^ 2 ≤ (1 / 2 : ℝ) * r32 := by nlinarith only [hr32_lt, hr32_pos]
      have h2r32 : 2 * r32 ≤ (1 / 11 : ℝ) * r := by
        rw [hr32_eq]; nlinarith only [hr_half_lt, hr_pos]
      linarith only [ha1_term, hr2_le, hr32_sq_le, h2r32]
    have hr32_s : (s * r32) ^ 2 = r32 ^ 2 := by rw [mul_pow, hs2, one_mul]
    rw [hvan, hβr]
    linarith only [hpoly_rem, hr32_s]
  have htest_neg : 2 * penaltyMu ![corEst3Poly] a β testPt - (a 0 ^ 2 + a 1 ^ 2) <
      -(109 / 132 : ℝ) * r :=
    lt_of_le_of_lt htest_val (by nlinarith only [ha0_gt, hr_pos])
  obtain ⟨p', hp'_mem, hp'_min⟩ := hB_compact.exists_isMinOn ⟨testPt, htest_mem⟩
    (continuous_penaltyMu ![corEst3Poly] a β).continuousOn
  have hp'_le_test : penaltyMu ![corEst3Poly] a β p' ≤ penaltyMu ![corEst3Poly] a β testPt :=
    hp'_min htest_mem
  have hp'_neg : 2 * penaltyMu ![corEst3Poly] a β p' - (a 0 ^ 2 + a 1 ^ 2) < 0 := by
    have : -(109 / 132 : ℝ) * r < 0 := by nlinarith only [hr_pos]
    linarith only [hp'_le_test, htest_neg, this]
  have hp'0_ne0 : p' 0 ≠ 0 := by
    intro h0
    have hlow := young_pow8_lower (β := β) (x1 := p' 1) hβ_pos
    have hval0 : 2 * penaltyMu ![corEst3Poly] a β p' - (a 0 ^ 2 + a 1 ^ 2) =
        β * p' 1 ^ 8 + p' 1 ^ 2 - 2 * a 1 * p' 1 := by
      rw [corEst3_two_mul_penalty_eq, h0]; ring
    have h2a1 : -(2 * a 1 * p' 1) ≥ -|p' 1| := by
      have h1 : |2 * a 1| ≤ 1 := by
        rw [abs_mul, abs_of_pos two_pos]; linarith only [ha1_abs]
      have : |2 * a 1 * p' 1| ≤ |p' 1| := by
        rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (p' 1))
      linarith only [this, le_abs_self (2 * a 1 * p' 1)]
    have hEdge1 : -((7 / 8 : ℝ) * (8 * β) ^ (-(1 : ℝ) / 7)) ≤
        2 * penaltyMu ![corEst3Poly] a β p' - (a 0 ^ 2 + a 1 ^ 2) := by
      nlinarith only [hlow, hval0, h2a1, sq_nonneg (p' 1)]
    linarith only [hp'_le_test, htest_neg, hEdge1, corEst3_edge1_gap ha0_gt hβ]
  have hp'1_ne0 : p' 1 ≠ 0 := by
    intro h1
    have hlow := young_pow12_lower ha0_pos hβ_pos hp'_mem.1
    have hval1 : 2 * penaltyMu ![corEst3Poly] a β p' - (a 0 ^ 2 + a 1 ^ 2) =
        4 * β * p' 0 ^ 12 + p' 0 ^ 2 - 2 * a 0 * p' 0 := by
      rw [corEst3_two_mul_penalty_eq, h1]; ring
    have hEdge2 : -((11 / 6 : ℝ) * a 0 * (a 0 / (24 * β)) ^ ((1 : ℝ) / 11)) ≤
        2 * penaltyMu ![corEst3Poly] a β p' - (a 0 ^ 2 + a 1 ^ 2) := by
      nlinarith only [hlow, hval1, sq_nonneg (p' 0)]
    linarith only [hp'_le_test, htest_val, hEdge2, corEst3_edge2_gap ha0_gt hβ_pos]
  have hp'1_abs : |p' 1| ≤ 1 / 4 := by
    have : |s * p' 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hp'_mem.2.2.1], hp'_mem.2.2.2⟩
    rwa [abs_mul, hs_abs, one_mul] at this
  have hlin2 : -(1 / 4 : ℝ) ≤ p' 1 ^ 2 - 2 * a 1 * p' 1 := corEst3_quad_lower ha1_abs hp'1_abs
  have hp'0_lt : p' 0 < 1 / 4 := by
    by_contra hge
    have heq : p' 0 = 1 / 4 := le_antisymm hp'_mem.2.1 (not_lt.mp hge)
    have hpoly : (1 / 4 : ℝ) ^ 12 ≤ ((1 / 4 : ℝ) ^ 6 + (p' 1 ^ 2 - (1 / 4 : ℝ) ^ 3) ^ 2) ^ 2 := by
      have h : (1 / 4 : ℝ) ^ 6 ≤ (1 / 4 : ℝ) ^ 6 + (p' 1 ^ 2 - (1 / 4 : ℝ) ^ 3) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      exact (show (1 / 4 : ℝ) ^ 12 = ((1 / 4 : ℝ) ^ 6) ^ 2 by ring) ▸
        pow_le_pow_left₀ (by positivity) h 2
    have hβ3 : (5 / 4 : ℝ) ≤ β * (1 / 4 : ℝ) ^ 12 := by
      have hmul := mul_le_mul_of_nonneg_right hβ (show (0 : ℝ) ≤ (1 / 4) ^ 12 by positivity)
      linarith only [hmul, show (5 / 4 : ℝ) ≤ (500 : ℝ) ^ 11 * (1 / 4) ^ 12 by norm_num]
    have hβpoly : (5 / 4 : ℝ) ≤ β * ((1 / 4 : ℝ) ^ 6 + (p' 1 ^ 2 - (1 / 4 : ℝ) ^ 3) ^ 2) ^ 2 :=
      hβ3.trans (mul_le_mul_of_nonneg_left hpoly hβ_pos.le)
    have hval3 : 0 ≤ 2 * penaltyMu ![corEst3Poly] a β p' - (a 0 ^ 2 + a 1 ^ 2) := by
      rw [corEst3_two_mul_penalty_eq, heq]
      linarith only [hβpoly, hlin2,
        show -1 ≤ (1 / 4 : ℝ) ^ 2 - 2 * a 0 * (1 / 4) by linarith only [ha0_lt]]
    linarith only [hp'_neg, hval3]
  have hp'1_lt : s * p' 1 < 1 / 4 := by
    by_contra hge
    have heq : s * p' 1 = 1 / 4 := le_antisymm hp'_mem.2.2.2 (not_lt.mp hge)
    have hp1_sq : p' 1 ^ 2 = 1 / 16 := by
      have : (s * p' 1) ^ 2 = (1 / 4) ^ 2 := by rw [heq]
      rw [mul_pow, hs2, one_mul] at this; linarith only [this]
    have hdiff : (3 / 64 : ℝ) ≤ p' 1 ^ 2 - p' 0 ^ 3 := by
      have hx03 : p' 0 ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ hp'_mem.1 hp'_mem.2.1 3
      linarith only [hp1_sq, hx03]
    have hpoly : (3 / 64 : ℝ) ^ 4 ≤ (p' 0 ^ 6 + (p' 1 ^ 2 - p' 0 ^ 3) ^ 2) ^ 2 := by
      have h : (3 / 64 : ℝ) ^ 2 ≤ p' 0 ^ 6 + (p' 1 ^ 2 - p' 0 ^ 3) ^ 2 :=
        (pow_le_pow_left₀ (by norm_num) hdiff 2).trans
          (le_add_of_nonneg_left (pow_nonneg hp'_mem.1 6))
      exact (show (3 / 64 : ℝ) ^ 4 = ((3 / 64 : ℝ) ^ 2) ^ 2 by ring) ▸
        pow_le_pow_left₀ (by positivity) h 2
    have hβ4 : (5 / 4 : ℝ) ≤ β * (3 / 64 : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hβ (show (0 : ℝ) ≤ (3 / 64) ^ 4 by positivity)
      linarith only [hmul, show (5 / 4 : ℝ) ≤ (500 : ℝ) ^ 11 * (3 / 64) ^ 4 by norm_num]
    have hβpoly : (5 / 4 : ℝ) ≤ β * (p' 0 ^ 6 + (p' 1 ^ 2 - p' 0 ^ 3) ^ 2) ^ 2 :=
      hβ4.trans (mul_le_mul_of_nonneg_left hpoly hβ_pos.le)
    have hval4 : 0 ≤ 2 * penaltyMu ![corEst3Poly] a β p' - (a 0 ^ 2 + a 1 ^ 2) := by
      rw [corEst3_two_mul_penalty_eq]
      linarith only [hβpoly, hlin2, show -1 ≤ p' 0 ^ 2 - 2 * a 0 * p' 0 by
        nlinarith only [ha0_lt, hp'_mem.1, hp'_mem.2.1]]
    linarith only [hp'_neg, hval4]
  have hp'0_pos : 0 < p' 0 := lt_of_le_of_ne hp'_mem.1 (Ne.symm hp'0_ne0)
  have hsp'1_pos : 0 < s * p' 1 := lt_of_le_of_ne hp'_mem.2.2.1 (fun h ↦ hp'1_ne0 (by
    have := congrArg (fun t ↦ s * t) h
    simpa only [← mul_assoc, ← sq, hs2, one_mul, mul_zero] using this.symm))
  have hInt : B ∈ 𝓝 p' := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 0 < x 0 ∧ x 0 < 1 / 4 ∧ 0 < s * x 1 ∧ s * x 1 < 1 / 4}
    have hU_open : IsOpen U := by
      have hU_eq : U = {x | (0 : ℝ) < x 0} ∩ {x | x 0 < (1 / 4 : ℝ)} ∩
          ({x | (0 : ℝ) < s * x 1} ∩ {x | s * x 1 < (1 / 4 : ℝ)}) := by
        ext x; simp [U, and_assoc]
      rw [hU_eq]
      exact ((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).inter
        ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const))
    exact Filter.mem_of_superset (hU_open.mem_nhds ⟨hp'0_pos, hp'0_lt, hsp'1_pos, hp'1_lt⟩)
      (fun x hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩)
  have hloc : IsLocalMin (penaltyMu ![corEst3Poly] a β) p' :=
    Filter.eventually_of_mem hInt fun x hx ↦ hp'_min hx
  exact ⟨p', hp'0_pos, hp'0_lt, hsp'1_pos, hp'1_lt, hloc,
    criticalMap_eq_of_isLocalMin ![corEst3Poly] a β hloc,
    corEst3_box_norm_bound ha hβ_ge1 ⟨hp'_mem.1, hp'_mem.2.1⟩ hp'1_abs hp'_neg.le⟩

/-- **Discrepancy 3 counterexample (Corollary 5.3).** For `f₀ = x₀⁶ + (x₁² - x₀³)²`,
`p = 0` is the global minimizer of `distSq a` on `realVariety ![f₀]` (`sysDegreeIndex = 6`), yet
for EVERY `a` in the nonempty open set `corEst3OpenSet` and EVERY `β ≥ 500 ^ 11`, there exist at
least two distinct local minima `p'₊, p'₋` of `penaltyMu` solving `criticalMap ![f₀] β p' = a`
and satisfying `‖p' - 0‖ ≤ 5 * β ^ (-(1 : ℝ) / 11)`. -/
theorem corEst3_counterexample :
    ∃ (C : ℝ) (β₀ : ℝ), 0 < C ∧ 0 < β₀ ∧
      ∀ a ∈ corEst3OpenSet, ∀ β ≥ β₀,
        ∃ pPos pNeg : EuclideanSpace ℝ (Fin 2),
          pPos ≠ pNeg ∧ 0 < pPos 1 ∧ pNeg 1 < 0 ∧
          IsLocalMin (penaltyMu ![corEst3Poly] a β) pPos ∧
          IsLocalMin (penaltyMu ![corEst3Poly] a β) pNeg ∧
          criticalMap ![corEst3Poly] β pPos = a ∧
          criticalMap ![corEst3Poly] β pNeg = a ∧
          ‖pPos - 0‖ ≤ C * β ^ (-(1 : ℝ) / 11) ∧
          ‖pNeg - 0‖ ≤ C * β ^ (-(1 : ℝ) / 11) := by
  refine ⟨5, 500 ^ 11, by norm_num, by positivity, fun a ha β hβ ↦ ?_⟩
  obtain ⟨pPos, _, _, hpos1, _, hloc1, hcrit1, hbd1⟩ :=
    corEst3_interior_branch a β 1 ha hβ (Or.inl rfl)
  obtain ⟨pNeg, _, _, hneg1, _, hloc2, hcrit2, hbd2⟩ :=
    corEst3_interior_branch a β (-1) ha hβ (Or.inr rfl)
  have hpos1' : 0 < pPos 1 := by simpa using hpos1
  have hneg1' : pNeg 1 < 0 := by linarith
  have hne : pPos ≠ pNeg := fun h ↦ by rw [h] at hpos1'; linarith
  exact ⟨pPos, pNeg, hne, hpos1', hneg1', hloc1, hloc2, hcrit1, hcrit2, hbd1, hbd2⟩

end Discrepancy3CorEst3Counterexample

end Papers.arxiv_2101_12453
