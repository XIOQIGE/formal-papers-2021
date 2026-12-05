module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daebeom Choi and Seewoo Lee,
   "Non-archimedean Sendov's Conjecture", arXiv:2106.11155 (v2),
   https://arxiv.org/abs/2106.11155 (DOI: 10.1134/S2070046622010058). Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SendovConjecture
public import Mathlib.NumberTheory.Padics.Complex

/-!
# The Non-Archimedean Sendov Conjecture and Extremal Examples

This module formalizes the non-archimedean Sendov bound, concentric critical-disk collapse,
tame radius-`1` specialization, wild `p`-adic counterexamples to the naive unit-radius Sendov
bound, and valuation-ring root-locus characterizations under standard Lean axioms:

1. **Non-archimedean Sendov bound (`Papers.arxiv_2106_11155.Polynomial.nonarchSendovBound`)**:
   the critical-point radius bound `r_n = ‖(n : K)‖ ^ (-1 / (n - 1))`, its positivity and exact
   `(n - 1)`-st power identity `‖(n : K)‖ * r_n ^ (n - 1) = 1` in characteristic zero for `2 ≤ n`,
   and the ultrametric lower bound `1 ≤ r_n` with strictness and equality criteria.
2. **Non-archimedean Sendov theorem
   (`Papers.arxiv_2106_11155.Polynomial.exists_isRoot_derivative_mem_closedBall`,
   `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_nonarchSendovBound`,
   `Papers.arxiv_2106_11155.Polynomial.sendovRadius_le_nonarchSendovBound`)**:
   over any algebraically closed ultrametric normed field `K` of characteristic zero, every
   polynomial `f : K[X]` of degree `n ≥ 2` with all roots in the closed unit disk has a critical
   point in `Metric.closedBall z (nonarchSendovBound K n)` around each root `z` of `f`.
3. **Concentric ball collapse
   (`Papers.arxiv_2106_11155.Polynomial.closedBall_eq_closedBall_zero_of_norm_le_one`,
   `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_nonarchSendovBound_iff_exists_norm_le`,
   `Papers.arxiv_2106_11155.Polynomial.exists_isRoot_derivative_norm_le_nonarchSendovBound`)**:
   because `‖z‖ ≤ 1 ≤ r_n` in an ultrametric field, every root-centered closed ball of radius
   `r_n` coincides with `Metric.closedBall 0 r_n`, reducing the Sendov bound at `r_n` to the
   existence of a single critical point `w` with `‖w‖ ≤ r_n`.
4. **Direct unit-radius Sendov corollary when `‖(n : K)‖ = 1`
   (`Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_one_of_norm_natDegree_eq_one`,
   `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_one_padicAlgCl_of_not_dvd`)**:
   whenever `‖(f.natDegree : K)‖ = 1` (without even assuming `CharZero K`, and in particular over
   `PadicAlgCl p` whenever `¬ p ∣ f.natDegree`), `f` satisfies the classical Sendov bound of
   radius `1`.
5. **Wild `p`-adic counterexamples
   (`Papers.arxiv_2106_11155.Polynomial.hasUnitDiskRoots_X_pow_sub_X`,
   `Papers.arxiv_2106_11155.Polynomial.norm_sub_eq_nonarchSendovBound_of_X_pow_sub_X`,
   `Papers.arxiv_2106_11155.Polynomial.sendovRadius_X_pow_sub_X`,
   `Papers.arxiv_2106_11155.Polynomial.not_exists_isRoot_derivative_mem_closedBall_one_X_pow_sub_X`,
   `Papers.arxiv_2106_11155.Polynomial.not_satisfiesSendovBound_one_X_pow_sub_X_padicAlgCl`)**:
   for `X ^ n - X` with `2 ≤ n` and `‖(n : K)‖ < 1`, every root-to-critical-point distance equals
   `r_n > 1`, so over `PadicAlgCl p` with `p ∣ n` the closed unit ball around any root of
   `X ^ n - X` contains no critical point.
6. **Valuation-ring root criteria and optimality predicate
   (`Papers.arxiv_2106_11155.Polynomial.Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one`,
   `Polynomial.Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring`,
   `Papers.arxiv_2106_11155.Polynomial.Monic.forall_isRoot_norm_eq_one_iff`,
   `Papers.arxiv_2106_11155.Polynomial.AchievesNonarchSendovBound`)**:
   coefficient characterizations of unit-disk and unit-sphere root loci for monic polynomials over
   algebraically closed ultrametric fields, together with the optimality predicate
   `f.sendovRadius = nonarchSendovBound K f.natDegree` and its attainment on `X ^ n - X`.

## Main declarations

* `Papers.arxiv_2106_11155.Polynomial.sendovConjecture_iff_prod_X_sub_C_recall`,
  `Papers.arxiv_2106_11155.Polynomial.sendovConjectureAt_two_recall`.
* `Papers.arxiv_2106_11155.Polynomial.nonarchSendovBound`,
  `Papers.arxiv_2106_11155.Polynomial.nonarchSendovBound_def`,
  `Papers.arxiv_2106_11155.Polynomial.nonarchSendovBound_pos`,
  `Papers.arxiv_2106_11155.Polynomial.nonarchSendovBound_pow_sub_one`,
  `Papers.arxiv_2106_11155.Polynomial.mul_nonarchSendovBound_pow_sub_one`,
  `Papers.arxiv_2106_11155.Polynomial.one_le_nonarchSendovBound`,
  `Papers.arxiv_2106_11155.Polynomial.one_lt_nonarchSendovBound_iff`,
  `Papers.arxiv_2106_11155.Polynomial.nonarchSendovBound_eq_one_iff`.
* `Papers.arxiv_2106_11155.Polynomial.exists_isRoot_derivative_mem_closedBall`,
  `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_nonarchSendovBound`,
  `Papers.arxiv_2106_11155.Polynomial.sendovRadius_le_nonarchSendovBound`,
  `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_of_natDegree_eq_zero`,
  `Papers.arxiv_2106_11155.Polynomial.not_satisfiesSendovBound_X`.
* `Papers.arxiv_2106_11155.Polynomial.closedBall_eq_closedBall_zero_of_norm_le_one`,
  `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_nonarchSendovBound_iff_exists_norm_le`,
  `Papers.arxiv_2106_11155.Polynomial.exists_isRoot_derivative_norm_le_nonarchSendovBound`.
* `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_one_of_norm_natDegree_eq_one`,
  `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_one_padicAlgCl_of_not_dvd`.
* `Papers.arxiv_2106_11155.Polynomial.hasUnitDiskRoots_X_pow_sub_X`,
  `Papers.arxiv_2106_11155.Polynomial.norm_sub_eq_nonarchSendovBound_of_X_pow_sub_X`,
  `Papers.arxiv_2106_11155.Polynomial.sendovRadius_X_pow_sub_X`,
  `Papers.arxiv_2106_11155.Polynomial.not_exists_isRoot_derivative_mem_closedBall_one_X_pow_sub_X`,
  `Papers.arxiv_2106_11155.Polynomial.not_satisfiesSendovBound_one_X_pow_sub_X_padicAlgCl`,
  `Papers.arxiv_2106_11155.Polynomial.X_sq_sub_X_padicAlgCl_two_witness`.
* `Papers.arxiv_2106_11155.Polynomial.Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one`,
  `Papers.arxiv_2106_11155.Polynomial.Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring`,
  `Papers.arxiv_2106_11155.Polynomial.Monic.forall_isRoot_norm_eq_one_iff`,
  `Papers.arxiv_2106_11155.Polynomial.AchievesNonarchSendovBound`,
  `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_def`,
  `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_X_pow_sub_X`.

## Paper correspondence

* `main.tex` (`arXiv:2106.11155v2`):
  - Section 1, Conjecture 1 (lines 54–56):
    `Papers.arxiv_2106_11155.Polynomial.sendovConjecture_iff_prod_X_sub_C_recall`,
    `Papers.arxiv_2106_11155.Polynomial.sendovConjectureAt_two_recall` (from
    `PaperLib.Analysis.Complex.SendovConjecture`).
  - Section 2, Theorem 1 (lines 70–93):
    `Papers.arxiv_2106_11155.Polynomial.nonarchSendovBound`,
    `Papers.arxiv_2106_11155.Polynomial.exists_isRoot_derivative_mem_closedBall`,
    `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_nonarchSendovBound`,
    `Papers.arxiv_2106_11155.Polynomial.sendovRadius_le_nonarchSendovBound`.
  - Section 2, Remark (lines 94–96):
    `Papers.arxiv_2106_11155.Polynomial.closedBall_eq_closedBall_zero_of_norm_le_one`,
    `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_nonarchSendovBound_iff_exists_norm_le`,
    `Papers.arxiv_2106_11155.Polynomial.exists_isRoot_derivative_norm_le_nonarchSendovBound`.
  - Section 1 & Section 2 tame specialization (lines 61, 97–98):
    `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_one_of_norm_natDegree_eq_one`,
    `Papers.arxiv_2106_11155.Polynomial.satisfiesSendovBound_one_padicAlgCl_of_not_dvd`.
  - Section 2, Proposition 1 & Section 3 opening paragraph (lines 104–139):
    `Papers.arxiv_2106_11155.Polynomial.hasUnitDiskRoots_X_pow_sub_X`,
    `Papers.arxiv_2106_11155.Polynomial.norm_sub_eq_nonarchSendovBound_of_X_pow_sub_X`,
    `Papers.arxiv_2106_11155.Polynomial.sendovRadius_X_pow_sub_X`,
    `Polynomial.not_exists_isRoot_derivative_mem_closedBall_one_X_pow_sub_X`,
    `Papers.arxiv_2106_11155.Polynomial.not_satisfiesSendovBound_one_X_pow_sub_X_padicAlgCl`.
  - Section 3 setup and Proof 2 unit-sphere root criterion (lines 141–147, 220):
    `Papers.arxiv_2106_11155.Polynomial.Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one`,
    `Polynomial.Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring`,
    `Papers.arxiv_2106_11155.Polynomial.Monic.forall_isRoot_norm_eq_one_iff`,
    `Papers.arxiv_2106_11155.Polynomial.AchievesNonarchSendovBound`,
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_X_pow_sub_X`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_11155

open _root_.Polynomial

namespace Polynomial

/-! ### 1. Non-Archimedean Sendov Radius Bound -/

section NonarchSendovBound

/-- The non-archimedean Sendov radius bound `r_n = ‖(n : K)‖ ^ (-1 / (n - 1))` associated to a
normed field `K` and degree `n : ℕ`. -/
@[expose] noncomputable def nonarchSendovBound (K : Type*) [NormedField K] (n : ℕ) : ℝ :=
  ‖(n : K)‖ ^ (-(1 : ℝ) / ((n : ℝ) - 1))

/-- Definitional unfolding equation for
`Papers.arxiv_2106_11155.Polynomial.nonarchSendovBound`. -/
theorem nonarchSendovBound_def (K : Type*) [NormedField K] (n : ℕ) :
    nonarchSendovBound K n = ‖(n : K)‖ ^ (-(1 : ℝ) / ((n : ℝ) - 1)) :=
  rfl

private lemma nonarchSendovBound_nonneg {K : Type*} [NormedField K] (n : ℕ) :
    0 ≤ nonarchSendovBound K n :=
  Real.rpow_nonneg (norm_nonneg (n : K)) _

private lemma mul_nonarchSendovBound_pow_sub_one_of_cast_ne_zero {K : Type*} [NormedField K]
    {n : ℕ} (hn : 2 ≤ n) (hn0 : (n : K) ≠ 0) :
    ‖(n : K)‖ * (nonarchSendovBound K n) ^ (n - 1) = 1 := by
  have hnorm_pos : 0 < ‖(n : K)‖ := norm_pos_iff.mpr hn0
  have hsub_ne : (n : ℝ) - 1 ≠ 0 := by
    have hn_real : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hexp : -(1 : ℝ) / ((n : ℝ) - 1) * ((n - 1 : ℕ) : ℝ) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact div_mul_cancel₀ (-1) hsub_ne
  rw [nonarchSendovBound_def, ← Real.rpow_natCast, ← Real.rpow_mul hnorm_pos.le, hexp,
    Real.rpow_neg_one, mul_inv_cancel₀ hnorm_pos.ne']

end NonarchSendovBound

section NonarchSendovBoundCharZero

variable {K : Type*} [NormedField K] [CharZero K]

/-- Over a normed field `K` of characteristic zero, `nonarchSendovBound K n` is strictly positive
for every `n ≥ 2`. -/
theorem nonarchSendovBound_pos {n : ℕ} (hn : 2 ≤ n) : 0 < nonarchSendovBound K n := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hn0) _

/-- Over a normed field `K` of characteristic zero and for `n ≥ 2`, the `(n - 1)`-st power of
`nonarchSendovBound K n` equals `‖(n : K)‖⁻¹`. -/
theorem nonarchSendovBound_pow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (nonarchSendovBound K n) ^ (n - 1) = ‖(n : K)‖⁻¹ := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm_ne : ‖(n : K)‖ ≠ 0 := norm_ne_zero_iff.mpr hn0
  exact mul_left_cancel₀ hnorm_ne
    ((mul_nonarchSendovBound_pow_sub_one_of_cast_ne_zero hn hn0).trans
      (mul_inv_cancel₀ hnorm_ne).symm)

/-- Over a normed field `K` of characteristic zero and for `n ≥ 2`,
`‖(n : K)‖ * (nonarchSendovBound K n) ^ (n - 1) = 1`. -/
theorem mul_nonarchSendovBound_pow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ‖(n : K)‖ * (nonarchSendovBound K n) ^ (n - 1) = 1 :=
  mul_nonarchSendovBound_pow_sub_one_of_cast_ne_zero hn (Nat.cast_ne_zero.mpr (by omega))

end NonarchSendovBoundCharZero

section NonarchSendovBoundUltra

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

/-- Over an ultrametric normed field `K` of characteristic zero, `1 ≤ nonarchSendovBound K n` for
every `n ≥ 2`. -/
theorem one_le_nonarchSendovBound {n : ℕ} (hn : 2 ≤ n) : 1 ≤ nonarchSendovBound K n := by
  have hn0 : 0 < ‖(n : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hn_le : ‖(n : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K n
  have hexp : -(1 : ℝ) / ((n : ℝ) - 1) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg (by norm_num)
    have hn_real : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn0 hn_le hexp

/-- Over an ultrametric normed field `K` of characteristic zero and for `n ≥ 2`,
`1 < nonarchSendovBound K n` if and only if `‖(n : K)‖ < 1`. -/
theorem one_lt_nonarchSendovBound_iff {n : ℕ} (hn : 2 ≤ n) :
    1 < nonarchSendovBound K n ↔ ‖(n : K)‖ < 1 := by
  have hn0 : 0 < ‖(n : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hn_le : ‖(n : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K n
  have hexp : -(1 : ℝ) / ((n : ℝ) - 1) < 0 := by
    apply div_neg_of_neg_of_pos (by norm_num)
    have hn_real : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  constructor
  · intro hlt
    rcases hn_le.lt_or_eq with h | h
    · exact h
    · rw [nonarchSendovBound_def, h, Real.one_rpow] at hlt
      exact False.elim (lt_irrefl 1 hlt)
  · intro hlt
    exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hn0 hlt hexp

/-- Over an ultrametric normed field `K` of characteristic zero and for `n ≥ 2`,
`nonarchSendovBound K n = 1` if and only if `‖(n : K)‖ = 1`. -/
theorem nonarchSendovBound_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    nonarchSendovBound K n = 1 ↔ ‖(n : K)‖ = 1 := by
  have hle : ‖(n : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K n
  constructor
  · intro h
    by_contra hne
    exact ((one_lt_nonarchSendovBound_iff hn).mpr (lt_of_le_of_ne hle hne)).ne' h
  · intro h
    rw [nonarchSendovBound_def, h, Real.one_rpow]

end NonarchSendovBoundUltra

private lemma norm_multiset_prod_eq {K : Type*} [NormedField K] (s : Multiset K) :
    ‖s.prod‖ = (s.map fun x ↦ ‖x‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma multiset_prod_le_one {s : Multiset ℝ} (h0 : ∀ x ∈ s, 0 ≤ x)
    (h1 : ∀ x ∈ s, x ≤ 1) : s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons]
    have ha0 : 0 ≤ a := h0 a (Multiset.mem_cons_self a t)
    have ha1 : a ≤ 1 := h1 a (Multiset.mem_cons_self a t)
    have ht1 : t.prod ≤ 1 := ih (fun x hx ↦ h0 x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ h1 x (Multiset.mem_cons_of_mem hx))
    exact (mul_le_of_le_one_right ha0 ht1).trans ha1

/-! ### 2. The Non-Archimedean Sendov Theorem -/

section NonArchimedeanSendovTheorem

private lemma pow_card_lt_multiset_prod {s : Multiset ℝ} {r : ℝ} (hr : 0 ≤ r) (hs : s ≠ 0)
    (h : ∀ x ∈ s, r < x) : r ^ s.card < s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact False.elim (hs rfl)
  | cons a t ih =>
    rcases eq_or_ne t 0 with rfl | ht
    · rw [Multiset.card_cons, Multiset.card_zero, zero_add, pow_one, Multiset.prod_cons,
        Multiset.prod_zero, mul_one]
      exact h a (Multiset.mem_cons_self a 0)
    · rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
      exact mul_lt_mul'' (h a (Multiset.mem_cons_self a t))
        (ih ht fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)) hr (pow_nonneg hr _)

private lemma exists_isRoot_derivative_mem_closedBall_of_natDegree_cast_ne_zero
    {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] {f : K[X]}
    (hf : 2 ≤ f.natDegree) (hn0 : (f.natDegree : K) ≠ 0)
    (hroots : ∀ z : K, f.IsRoot z → ‖z‖ ≤ 1) {z : K} (hz : f.IsRoot z) :
    ∃ w : K, f.derivative.IsRoot w ∧
      w ∈ Metric.closedBall z (nonarchSendovBound K f.natDegree) := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  set n := f.natDegree
  set r := nonarchSendovBound K n
  -- Upper bound `‖f.derivative.eval z‖ ≤ ‖f.leadingCoeff‖` from `f = (X - C z) * g`.
  obtain ⟨g, hg_eq⟩ := dvd_iff_isRoot.mpr hz
  have hg_ne : g ≠ 0 := fun h0 ↦ hf_ne (by simp [hg_eq, h0])
  have hg_lc : g.leadingCoeff = f.leadingCoeff := by
    rw [hg_eq, leadingCoeff_mul, (monic_X_sub_C z).leadingCoeff, one_mul]
  have hderiv_eval : f.derivative.eval z = g.eval z := by
    rw [hg_eq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  have hg_prod_le : ‖(g.roots.map fun a ↦ z - a).prod‖ ≤ 1 := by
    rw [norm_multiset_prod_eq, Multiset.map_map]
    refine multiset_prod_le_one (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_nonneg (z - a)
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      have ha_root : f.IsRoot a := by
        rw [IsRoot.def, hg_eq, eval_mul, ((mem_roots hg_ne).mp ha).eq_zero, mul_zero]
      dsimp only [Function.comp_apply]
      rw [sub_eq_add_neg z a]
      exact (IsUltrametricDist.norm_add_le_max z (-a)).trans
        (max_le (hroots z hz) ((norm_neg a).le.trans (hroots a ha_root)))
  have hupper : ‖f.derivative.eval z‖ ≤ ‖f.leadingCoeff‖ := by
    have hg_split := (IsAlgClosed.splits g).eq_prod_roots
    have hg_eval : g.eval z = g.leadingCoeff * (g.roots.map fun a ↦ z - a).prod := by
      conv_lhs => rw [hg_split]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
      simp only [Function.comp_def, eval_sub, eval_X, eval_C]
    rw [hderiv_eval, hg_eval, hg_lc, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg f.leadingCoeff) hg_prod_le
  -- Degree and leading coefficient of `f.derivative`.
  have hd_coeff : f.derivative.coeff (n - 1) = f.leadingCoeff * (n : K) := by
    rw [coeff_derivative, show n - 1 + 1 = n by omega, coeff_natDegree]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
  have hd_coeff_ne : f.derivative.coeff (n - 1) ≠ 0 := hd_coeff ▸ mul_ne_zero hlc_ne hn0
  have hd_deg : f.derivative.natDegree = n - 1 :=
    le_antisymm f.natDegree_derivative_le (le_natDegree_of_ne_zero hd_coeff_ne)
  have hd_ne : f.derivative ≠ 0 := fun h0 ↦ hd_coeff_ne (by simp [h0])
  have hd_lc : f.derivative.leadingCoeff = f.leadingCoeff * (n : K) := by
    rw [leadingCoeff, hd_deg, hd_coeff]
  -- Compare with the linear factorization of `f.derivative`.
  by_contra! hno
  have hlt_all : ∀ x ∈ f.derivative.roots.map (fun w ↦ ‖z - w‖), r < x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    have hw_root : f.derivative.IsRoot w := (mem_roots hd_ne).mp hw
    have hw_not_mem := hno w hw_root
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hw_not_mem
    exact hw_not_mem
  have hcard : f.derivative.roots.card = n - 1 :=
    (IsAlgClosed.splits f.derivative).natDegree_eq_card_roots.symm.trans hd_deg
  have hmap_ne : (f.derivative.roots.map fun w ↦ ‖z - w‖) ≠ 0 := by
    intro h0
    have hc : (f.derivative.roots.map fun w ↦ ‖z - w‖).card = 0 := by simp [h0]
    rw [Multiset.card_map, hcard] at hc
    omega
  have hprod_gt : r ^ (n - 1) < (f.derivative.roots.map fun w ↦ ‖z - w‖).prod := by
    have hcard_map : (f.derivative.roots.map fun w ↦ ‖z - w‖).card = n - 1 := by
      rw [Multiset.card_map, hcard]
    rw [← hcard_map]
    exact pow_card_lt_multiset_prod (nonarchSendovBound_nonneg n) hmap_ne hlt_all
  have hd_eval_norm : ‖f.derivative.eval z‖ =
      ‖f.leadingCoeff‖ * (‖(n : K)‖ * (f.derivative.roots.map fun w ↦ ‖z - w‖).prod) := by
    have hd_split := (IsAlgClosed.splits f.derivative).eq_prod_roots
    have hd_eval : f.derivative.eval z =
        f.derivative.leadingCoeff * (f.derivative.roots.map fun w ↦ z - w).prod := by
      conv_lhs => rw [hd_split]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
      simp only [Function.comp_def, eval_sub, eval_X, eval_C]
    rw [hd_eval, hd_lc, norm_mul, norm_mul, norm_multiset_prod_eq, Multiset.map_map, mul_assoc]
    rfl
  have hlower : ‖f.leadingCoeff‖ < ‖f.derivative.eval z‖ := by
    rw [hd_eval_norm]
    have hmul_gt : 1 < ‖(n : K)‖ * (f.derivative.roots.map fun w ↦ ‖z - w‖).prod := by
      rw [← mul_nonarchSendovBound_pow_sub_one_of_cast_ne_zero hf hn0]
      exact mul_lt_mul_of_pos_left hprod_gt (norm_pos_iff.mpr hn0)
    exact lt_mul_of_one_lt_right (norm_pos_iff.mpr hlc_ne) hmul_gt
  exact hlower.not_ge hupper

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]

/-- Over an algebraically closed ultrametric normed field `K` of characteristic zero, if
`f : K[X]` has degree at least `2` and all roots of `f` satisfy `‖z‖ ≤ 1`, then for every root `z`
of `f` the closed ball `Metric.closedBall z (nonarchSendovBound K f.natDegree)` contains at least
one root of `f.derivative`. -/
theorem exists_isRoot_derivative_mem_closedBall {f : K[X]} (hf : 2 ≤ f.natDegree)
    (hroots : ∀ z : K, f.IsRoot z → ‖z‖ ≤ 1) {z : K} (hz : f.IsRoot z) :
    ∃ w : K, f.derivative.IsRoot w ∧
      w ∈ Metric.closedBall z (nonarchSendovBound K f.natDegree) :=
  exists_isRoot_derivative_mem_closedBall_of_natDegree_cast_ne_zero hf
    (Nat.cast_ne_zero.mpr (by omega)) hroots hz

/-- Over an algebraically closed ultrametric normed field `K` of characteristic zero, every
polynomial `f : K[X]` of degree at least `2` with unit-disk roots satisfies the Sendov bound at
radius `nonarchSendovBound K f.natDegree`. -/
theorem satisfiesSendovBound_nonarchSendovBound {f : K[X]} (hf : 2 ≤ f.natDegree)
    (hroots : f.HasUnitDiskRoots) :
    f.SatisfiesSendovBound (nonarchSendovBound K f.natDegree) := by
  rw [satisfiesSendovBound_iff_mem_closedBall]
  rw [hasUnitDiskRoots_def] at hroots
  exact fun z hz ↦ exists_isRoot_derivative_mem_closedBall hf hroots hz

/-- Over an algebraically closed ultrametric normed field `K` of characteristic zero, every
polynomial `f : K[X]` of degree at least `2` with unit-disk roots satisfies
`f.sendovRadius ≤ nonarchSendovBound K f.natDegree`. -/
theorem sendovRadius_le_nonarchSendovBound {f : K[X]} (hf : 2 ≤ f.natDegree)
    (hroots : f.HasUnitDiskRoots) :
    f.sendovRadius ≤ nonarchSendovBound K f.natDegree :=
  (sendovRadius_le_iff hf).mpr (satisfiesSendovBound_nonarchSendovBound hf hroots)

end NonArchimedeanSendovTheorem

section DegreeZeroOne

/-- Any polynomial `f : K[X]` of `natDegree = 0` trivially satisfies `SatisfiesSendovBound r`
for every `r ≥ 0` (vacuously if `f ≠ 0`, and with `w = z` if `f = 0`). -/
theorem satisfiesSendovBound_of_natDegree_eq_zero {K : Type*} [NormedField K] {f : K[X]}
    (hf : f.natDegree = 0) {r : ℝ} (hr : 0 ≤ r) :
    f.SatisfiesSendovBound r := by
  rw [satisfiesSendovBound_def]
  intro z hz
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨z, by simp [IsRoot.def], by simpa using hr⟩
  · rw [eq_C_of_natDegree_eq_zero hf, IsRoot.def, eval_C] at hz
    exact False.elim (hf0 (by rw [eq_C_of_natDegree_eq_zero hf, hz, map_zero]))

/-- In degree `1`, the monic polynomial `X : K[X]` has unit-disk roots (`z = 0`) yet fails
`SatisfiesSendovBound r` for every `r : ℝ` because `X.derivative = 1` has no roots, explaining the
standing degree bound `2 ≤ f.natDegree`. -/
theorem not_satisfiesSendovBound_X (K : Type*) [NormedField K] (r : ℝ) :
    ¬ (X : K[X]).SatisfiesSendovBound r := by
  rw [satisfiesSendovBound_def]
  intro h
  obtain ⟨w, hw, -⟩ := h 0 (by simp [IsRoot.def])
  simp [IsRoot.def] at hw

end DegreeZeroOne

/-! ### 3. Concentric Ultrametric Ball Collapse -/

section ConcentricCollapse

/-- Over an ultrametric normed field `K` of characteristic zero, for `n ≥ 2` and any `z : K` with
`‖z‖ ≤ 1`, the closed ball of radius `nonarchSendovBound K n` centered at `z` coincides with the
closed ball of the same radius centered at `0`. -/
theorem closedBall_eq_closedBall_zero_of_norm_le_one {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) {z : K} (hz : ‖z‖ ≤ 1) :
    Metric.closedBall z (nonarchSendovBound K n) =
      Metric.closedBall (0 : K) (nonarchSendovBound K n) := by
  apply IsUltrametricDist.closedBall_eq_of_mem
  rw [Metric.mem_closedBall, dist_zero_left]
  exact hz.trans (one_le_nonarchSendovBound hn)

section AlgClosedCharZero

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]

/-- Over an algebraically closed ultrametric normed field `K` of characteristic zero, for
`2 ≤ f.natDegree` with unit-disk roots, `f.SatisfiesSendovBound (nonarchSendovBound K f.natDegree)`
is equivalent to the existence of a single critical point `w` with
`‖w‖ ≤ nonarchSendovBound K f.natDegree`. -/
theorem satisfiesSendovBound_nonarchSendovBound_iff_exists_norm_le {f : K[X]}
    (hf : 2 ≤ f.natDegree) (hroots : f.HasUnitDiskRoots) :
    f.SatisfiesSendovBound (nonarchSendovBound K f.natDegree) ↔
      ∃ w : K, f.derivative.IsRoot w ∧ ‖w‖ ≤ nonarchSendovBound K f.natDegree := by
  rw [satisfiesSendovBound_iff_mem_closedBall]
  have hroots' : ∀ z : K, f.IsRoot z → ‖z‖ ≤ 1 := (hasUnitDiskRoots_def f).mp hroots
  constructor
  · intro h
    have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
    obtain ⟨z₀, hz₀_mem⟩ := rootSet_nonempty (K := K) (f := f) (by omega)
    have hz₀ : f.IsRoot z₀ := by
      rwa [mem_rootSet_of_ne hf_ne, coe_aeval_eq_eval, ← IsRoot.def] at hz₀_mem
    obtain ⟨w, hw, hw_mem⟩ := h z₀ hz₀
    rw [closedBall_eq_closedBall_zero_of_norm_le_one hf (hroots' z₀ hz₀),
      Metric.mem_closedBall, dist_zero_right] at hw_mem
    exact ⟨w, hw, hw_mem⟩
  · rintro ⟨w, hw, hw_le⟩ z hz
    refine ⟨w, hw, ?_⟩
    rw [closedBall_eq_closedBall_zero_of_norm_le_one hf (hroots' z hz),
      Metric.mem_closedBall, dist_zero_right]
    exact hw_le

/-- Over an algebraically closed ultrametric normed field `K` of characteristic zero, every
polynomial `f : K[X]` of degree at least `2` with unit-disk roots admits a critical point `w` with
`‖w‖ ≤ nonarchSendovBound K f.natDegree`. -/
theorem exists_isRoot_derivative_norm_le_nonarchSendovBound {f : K[X]} (hf : 2 ≤ f.natDegree)
    (hroots : f.HasUnitDiskRoots) :
    ∃ w : K, f.derivative.IsRoot w ∧ ‖w‖ ≤ nonarchSendovBound K f.natDegree :=
  (satisfiesSendovBound_nonarchSendovBound_iff_exists_norm_le hf hroots).mp
    (satisfiesSendovBound_nonarchSendovBound hf hroots)

end AlgClosedCharZero

end ConcentricCollapse

/-! ### 4. Direct Unit-Radius Sendov Corollary in the Tame Case -/

section TameSendov

/-- Over an algebraically closed ultrametric normed field `K` (of arbitrary characteristic), every
polynomial `f : K[X]` of degree at least `2` with unit-disk roots and `‖(f.natDegree : K)‖ = 1`
satisfies the classical Sendov bound of radius `1`. -/
theorem satisfiesSendovBound_one_of_norm_natDegree_eq_one {K : Type*} [NormedField K]
    [IsUltrametricDist K] [IsAlgClosed K] {f : K[X]} (hf : 2 ≤ f.natDegree)
    (hroots : f.HasUnitDiskRoots) (hn : ‖(f.natDegree : K)‖ = 1) :
    f.SatisfiesSendovBound 1 := by
  have hn0 : (f.natDegree : K) ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have hr1 : nonarchSendovBound K f.natDegree = 1 := by
    rw [nonarchSendovBound_def, hn, Real.one_rpow]
  rw [satisfiesSendovBound_iff_mem_closedBall, ← hr1]
  rw [hasUnitDiskRoots_def] at hroots
  exact fun z hz ↦
    exists_isRoot_derivative_mem_closedBall_of_natDegree_cast_ne_zero hf hn0 hroots hz

/-- Over `PadicAlgCl p`, every polynomial `f` of degree at least `2` with unit-disk roots whose
degree is not divisible by `p` satisfies the classical Sendov bound of radius `1`. -/
theorem satisfiesSendovBound_one_padicAlgCl_of_not_dvd (p : ℕ) [Fact p.Prime]
    {f : (PadicAlgCl p)[X]} (hf : 2 ≤ f.natDegree) (hroots : f.HasUnitDiskRoots)
    (hndvd : ¬ p ∣ f.natDegree) :
    f.SatisfiesSendovBound 1 := by
  apply satisfiesSendovBound_one_of_norm_natDegree_eq_one hf hroots
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) f.natDegree, norm_algebraMap',
    Padic.norm_natCast_eq_one_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd

end TameSendov

/-! ### 5. Wild `p`-Adic Counterexample `X ^ n - X` -/

section WildCounterexample

private lemma monic_X_pow_sub_X {K : Type*} [NormedField K] {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n - X : K[X]).Monic := by
  apply monic_X_pow_sub
  rw [degree_X]
  exact Nat.one_lt_cast.mpr (by omega)

/-- Over any normed field `K` and for every `n ≥ 2`, all roots of `X ^ n - X : K[X]` lie in the
closed unit disk. -/
theorem hasUnitDiskRoots_X_pow_sub_X {K : Type*} [NormedField K] {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n - X : K[X]).HasUnitDiskRoots := by
  rw [hasUnitDiskRoots_def]
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hzn : z ^ n = z := sub_eq_zero.mp (by simpa [IsRoot.def] using hz)
    have hz_pow : z ^ (n - 1) = 1 := by
      apply mul_right_cancel₀ hz0
      rw [← pow_succ, show n - 1 + 1 = n by omega, one_mul, hzn]
    have hnorm_pow : ‖z‖ ^ (n - 1) = 1 := by
      rw [← norm_pow, hz_pow, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega : n - 1 ≠ 0)).mp hnorm_pow).le

/-- Over an ultrametric normed field `K` of characteristic zero, when `n ≥ 2` and `‖(n : K)‖ < 1`,
every root `z` of `X ^ n - X` and every root `w` of `(X ^ n - X).derivative` satisfy
`‖w - z‖ = nonarchSendovBound K n`. -/
theorem norm_sub_eq_nonarchSendovBound_of_X_pow_sub_X {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) (hn_lt : ‖(n : K)‖ < 1)
    {z w : K} (hz : (X ^ n - X : K[X]).IsRoot z)
    (hw : (X ^ n - X : K[X]).derivative.IsRoot w) :
    ‖w - z‖ = nonarchSendovBound K n := by
  have hz_le : ‖z‖ ≤ 1 := (hasUnitDiskRoots_def _).mp (hasUnitDiskRoots_X_pow_sub_X hn) z hz
  have hw_eq : (n : K) * w ^ (n - 1) = 1 := by
    have hev : ((X ^ n - X : K[X]).derivative).eval w = 0 := hw
    rw [derivative_sub, derivative_X_pow, derivative_X, eval_sub, eval_mul, eval_C, eval_pow,
      eval_X, eval_one, sub_eq_zero] at hev
    exact hev
  have hn_pos : 0 < ‖(n : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hw_pow : ‖w‖ ^ (n - 1) = (nonarchSendovBound K n) ^ (n - 1) := by
    have hmul : ‖(n : K)‖ * ‖w‖ ^ (n - 1) = 1 := by
      rw [← norm_pow, ← norm_mul, hw_eq, norm_one]
    exact mul_left_cancel₀ hn_pos.ne'
      (hmul.trans (mul_nonarchSendovBound_pow_sub_one hn).symm)
  have hw_norm : ‖w‖ = nonarchSendovBound K n :=
    (pow_left_inj₀ (norm_nonneg w) (nonarchSendovBound_nonneg n) (by omega : n - 1 ≠ 0)).mp hw_pow
  have hr_gt : 1 < nonarchSendovBound K n := (one_lt_nonarchSendovBound_iff hn).mpr hn_lt
  have hlt : ‖-z‖ < ‖w‖ := by
    rw [norm_neg, hw_norm]
    exact hz_le.trans_lt hr_gt
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, hw_norm]

/-- Over an algebraically closed ultrametric normed field `K` of characteristic zero, for every
`n ≥ 2` with `‖(n : K)‖ < 1`, the Sendov radius of `X ^ n - X : K[X]` equals
`nonarchSendovBound K n`. -/
theorem sendovRadius_X_pow_sub_X {K : Type*} [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) (hn_lt : ‖(n : K)‖ < 1) :
    (X ^ n - X : K[X]).sendovRadius = nonarchSendovBound K n := by
  have hdeg_eq : (X ^ n - X : K[X]).natDegree = n := natDegree_X_pow_sub_X (by omega)
  have hdeg : 2 ≤ (X ^ n - X : K[X]).natDegree := by rw [hdeg_eq]; exact hn
  rw [sendovRadius_eq_iff hdeg]
  refine ⟨?_, 0, ?_, fun w hw ↦ ?_⟩
  · have hbound := satisfiesSendovBound_nonarchSendovBound hdeg (hasUnitDiskRoots_X_pow_sub_X hn)
    rwa [hdeg_eq] at hbound
  · rw [IsRoot.def, eval_sub, eval_pow, eval_X, zero_pow (by omega : n ≠ 0), sub_self]
  · have hz0 : (X ^ n - X : K[X]).IsRoot 0 := by
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, zero_pow (by omega : n ≠ 0), sub_self]
    exact (norm_sub_eq_nonarchSendovBound_of_X_pow_sub_X hn hn_lt hz0 hw).ge

/-- Over `PadicAlgCl p`, when `p ∣ n`, for every root `z` of `X ^ n - X` the closed unit ball
`Metric.closedBall z 1` contains no root of `(X ^ n - X).derivative`. -/
theorem not_exists_isRoot_derivative_mem_closedBall_one_X_pow_sub_X (p : ℕ) [Fact p.Prime]
    {n : ℕ} (hn : p ∣ n) {z : PadicAlgCl p} (hz : (X ^ n - X : (PadicAlgCl p)[X]).IsRoot z) :
    ¬ ∃ w : PadicAlgCl p,
        (X ^ n - X : (PadicAlgCl p)[X]).derivative.IsRoot w ∧ w ∈ Metric.closedBall z 1 := by
  rintro ⟨w, hw, hw_mem⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [IsRoot.def] at hw
  · have hp_prime : p.Prime := Fact.out
    have hn2 : 2 ≤ n := hp_prime.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hn)
    have hn_lt : ‖(n : PadicAlgCl p)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) n, norm_algebraMap',
        Padic.norm_natCast_lt_one_iff]
      exact hn
    have hdist : ‖w - z‖ = nonarchSendovBound (PadicAlgCl p) n :=
      norm_sub_eq_nonarchSendovBound_of_X_pow_sub_X hn2 hn_lt hz hw
    have hr_gt : 1 < nonarchSendovBound (PadicAlgCl p) n :=
      (one_lt_nonarchSendovBound_iff hn2).mpr hn_lt
    rw [Metric.mem_closedBall, dist_eq_norm, hdist] at hw_mem
    exact hr_gt.not_ge hw_mem

/-- Over `PadicAlgCl p`, for every positive multiple `n` of `p`, the polynomial `X ^ n - X` is a
monic counterexample of degree at least `2` with unit-disk roots to the naive radius-`1` Sendov
bound. -/
theorem not_satisfiesSendovBound_one_X_pow_sub_X_padicAlgCl (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn0 : 0 < n) (hn : p ∣ n) :
    (X ^ n - X : (PadicAlgCl p)[X]).Monic ∧
      2 ≤ (X ^ n - X : (PadicAlgCl p)[X]).natDegree ∧
      (X ^ n - X : (PadicAlgCl p)[X]).HasUnitDiskRoots ∧
      ¬ (X ^ n - X : (PadicAlgCl p)[X]).SatisfiesSendovBound 1 := by
  have hp_prime : p.Prime := Fact.out
  have hn2 : 2 ≤ n := hp_prime.two_le.trans (Nat.le_of_dvd hn0 hn)
  have hdeg_eq : (X ^ n - X : (PadicAlgCl p)[X]).natDegree = n :=
    natDegree_X_pow_sub_X (by omega)
  refine ⟨monic_X_pow_sub_X hn2, by rw [hdeg_eq]; exact hn2,
    hasUnitDiskRoots_X_pow_sub_X hn2, ?_⟩
  rw [satisfiesSendovBound_iff_mem_closedBall]
  intro h
  have hz0 : (X ^ n - X : (PadicAlgCl p)[X]).IsRoot 0 := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, zero_pow (by omega : n ≠ 0), sub_self]
  exact not_exists_isRoot_derivative_mem_closedBall_one_X_pow_sub_X p hn hz0 (h 0 hz0)

end WildCounterexample

/-! ### 6. Valuation-Ring Root Criteria and Optimality Predicate -/

section OptimalitySetup

private lemma norm_coeff_multiset_prod_X_sub_C_le_one {K : Type*} [NormedField K]
    [IsUltrametricDist K] (s : Multiset K) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) (i : ℕ) :
    ‖(s.map fun z ↦ X - C z).prod.coeff i‖ ≤ 1 := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a t ih =>
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ j : ℕ, ‖(t.map fun z ↦ X - C z).prod.coeff j‖ ≤ 1 :=
      ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, norm_neg, coeff_C_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (ht 0)
    | succ k =>
      rw [coeff_X_mul, coeff_C_mul, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ht k) ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (ht (k + 1))

private lemma Monic.norm_coeff_le_one_of_lt {K : Type*} [NormedField K] {f : K[X]} (hf : f.Monic)
    (hcoeff : ∀ i < f.natDegree, ‖f.coeff i‖ ≤ 1) (i : ℕ) :
    ‖f.coeff i‖ ≤ 1 := by
  rcases lt_trichotomy i f.natDegree with hlt | rfl | hgt
  · exact hcoeff i hlt
  · rw [hf.coeff_natDegree, norm_one]
  · rw [coeff_eq_zero_of_natDegree_lt hgt, norm_zero]
    exact zero_le_one

section AlgClosedUltra

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

/-- Over an algebraically closed ultrametric normed field `K`, a monic polynomial `f : K[X]` has
all roots in the closed unit disk if and only if `‖f.coeff i‖ ≤ 1` for every `i < f.natDegree`. -/
theorem Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one {f : K[X]} (hf : f.Monic) :
    f.HasUnitDiskRoots ↔ ∀ i < f.natDegree, ‖f.coeff i‖ ≤ 1 := by
  rw [hasUnitDiskRoots_def]
  constructor
  · intro hroots i _
    have hsplit := (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
    have hs : ∀ z ∈ f.roots, ‖z‖ ≤ 1 :=
      fun z hz ↦ hroots z ((mem_roots hf.ne_zero).mp hz)
    conv_lhs => rw [hsplit]
    exact norm_coeff_multiset_prod_X_sub_C_le_one f.roots hs i
  · intro hcoeff z hz
    by_contra! hgt
    have hn_pos : 1 ≤ f.natDegree := by
      rcases eq_or_ne f.natDegree 0 with h0 | hpos
      · have hf1 : f = 1 := by
          rw [eq_C_of_natDegree_eq_zero h0, ← h0, hf.coeff_natDegree, map_one]
        rw [hf1] at hz
        simp [IsRoot.def] at hz
      · omega
    have hall : ∀ i : ℕ, ‖f.coeff i‖ ≤ 1 := Monic.norm_coeff_le_one_of_lt hf hcoeff
    have hev : z ^ f.natDegree = -∑ i ∈ Finset.range f.natDegree, f.coeff i * z ^ i := by
      have hz0 : f.eval z = 0 := hz
      rw [eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul,
        add_comm, add_eq_zero_iff_eq_neg] at hz0
      exact hz0
    have hsum_le : ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * z ^ i‖ ≤
        ‖z‖ ^ (f.natDegree - 1) := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (pow_nonneg (norm_nonneg z) _) fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow]
      calc
        ‖f.coeff i‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ i :=
          mul_le_mul_of_nonneg_right (hall i) (pow_nonneg (norm_nonneg z) i)
        _ = ‖z‖ ^ i := one_mul _
        _ ≤ ‖z‖ ^ (f.natDegree - 1) := pow_le_pow_right₀ hgt.le (by omega)
    have hpow_le : ‖z‖ ^ f.natDegree ≤ ‖z‖ ^ (f.natDegree - 1) := by
      calc
        ‖z‖ ^ f.natDegree = ‖z ^ f.natDegree‖ := (norm_pow z f.natDegree).symm
        _ = ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * z ^ i‖ := by rw [hev, norm_neg]
        _ ≤ ‖z‖ ^ (f.natDegree - 1) := hsum_le
    exact (pow_lt_pow_right₀ hgt (by omega : f.natDegree - 1 < f.natDegree)).not_ge hpow_le

/-- Over an algebraically closed ultrametric normed field `K`, a monic polynomial `f : K[X]` has
all roots in the closed unit disk if and only if every coefficient of `f` belongs to the valuation
subring of `NormedField.valuation`. -/
theorem Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring {f : K[X]} (hf : f.Monic) :
    f.HasUnitDiskRoots ↔
      ∀ i : ℕ, f.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring := by
  have hmem : ∀ x : K,
      x ∈ (NormedField.valuation (K := K)).valuationSubring ↔ ‖x‖ ≤ 1 := fun x ↦ by
    rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
      coe_nnNorm, NNReal.coe_one]
  simp_rw [hmem, Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one hf]
  exact ⟨fun h i ↦ Monic.norm_coeff_le_one_of_lt hf h i, fun h i _ ↦ h i⟩

/-- Over an algebraically closed ultrametric normed field `K`, every root of a monic polynomial
`h : K[X]` has norm `1` if and only if `‖h.coeff i‖ ≤ 1` for all `i < h.natDegree` and
`‖h.coeff 0‖ = 1`. -/
theorem Monic.forall_isRoot_norm_eq_one_iff {h : K[X]} (hh : h.Monic) :
    (∀ w : K, h.IsRoot w → ‖w‖ = 1) ↔
      (∀ i < h.natDegree, ‖h.coeff i‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 := by
  have h0_prod : ‖h.coeff 0‖ = (h.roots.map fun w ↦ ‖w‖).prod := by
    have hsplit := (IsAlgClosed.splits h).eq_prod_roots_of_monic hh
    rw [coeff_zero_eq_eval_zero]
    conv_lhs => rw [hsplit]
    rw [eval_multiset_prod, norm_multiset_prod_eq, Multiset.map_map, Multiset.map_map]
    congr 1
    ext w
    simp
  constructor
  · intro hall
    have hunit : h.HasUnitDiskRoots :=
      (hasUnitDiskRoots_def h).mpr fun w hw ↦ (hall w hw).le
    refine ⟨(Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one hh).mp hunit, ?_⟩
    rw [h0_prod]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    exact hall w ((mem_roots hh.ne_zero).mp hw)
  · rintro ⟨hcoeff, h0⟩ w hw
    have hunit : ∀ u : K, h.IsRoot u → ‖u‖ ≤ 1 :=
      (hasUnitDiskRoots_def h).mp
        ((Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one hh).mpr hcoeff)
    have hw_le : ‖w‖ ≤ 1 := hunit w hw
    obtain ⟨t, ht_eq⟩ := Multiset.exists_cons_of_mem ((mem_roots hh.ne_zero).mpr hw)
    have ht_prod_le : (t.map fun u ↦ ‖u‖).prod ≤ 1 := by
      refine multiset_prod_le_one (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · obtain ⟨u, -, rfl⟩ := Multiset.mem_map.mp hx
        exact norm_nonneg u
      · obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hx
        have hu_mem : u ∈ h.roots := ht_eq ▸ Multiset.mem_cons_of_mem hu
        exact hunit u ((mem_roots hh.ne_zero).mp hu_mem)
    have hmul_eq : ‖w‖ * (t.map fun u ↦ ‖u‖).prod = 1 := by
      rw [← h0, h0_prod, ht_eq, Multiset.map_cons, Multiset.prod_cons]
    by_contra hne
    have hw_lt : ‖w‖ < 1 := lt_of_le_of_ne hw_le hne
    have hlt_one : ‖w‖ * (t.map fun u ↦ ‖u‖).prod < 1 :=
      (mul_le_of_le_one_right (norm_nonneg w) ht_prod_le).trans_lt hw_lt
    exact hlt_one.ne hmul_eq

end AlgClosedUltra

/-- A polynomial `f : K[X]` achieves the optimal non-archimedean Sendov bound if its Sendov radius
`f.sendovRadius` equals `nonarchSendovBound K f.natDegree`. -/
@[expose] def AchievesNonarchSendovBound {K : Type*} [NormedField K] (f : K[X]) : Prop :=
  f.sendovRadius = nonarchSendovBound K f.natDegree

/-- Unfolding characterization of
`Papers.arxiv_2106_11155.Polynomial.AchievesNonarchSendovBound`. -/
@[grind =]
theorem achievesNonarchSendovBound_def {K : Type*} [NormedField K] (f : K[X]) :
    AchievesNonarchSendovBound f ↔ f.sendovRadius = nonarchSendovBound K f.natDegree :=
  Iff.rfl

/-- Over an algebraically closed ultrametric normed field `K` of characteristic zero, for every
`n ≥ 2` with `‖(n : K)‖ < 1`, the polynomial `X ^ n - X : K[X]` achieves the optimal
non-archimedean Sendov bound. -/
@[simp, grind ←]
theorem achievesNonarchSendovBound_X_pow_sub_X {K : Type*} [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) (hn_lt : ‖(n : K)‖ < 1) :
    AchievesNonarchSendovBound (X ^ n - X : K[X]) := by
  rw [achievesNonarchSendovBound_def, natDegree_X_pow_sub_X (by omega),
    sendovRadius_X_pow_sub_X hn hn_lt]

end OptimalitySetup

section ConjectureAndWitness

/-- Recall of the classical complex Sendov conjecture (`_root_.Polynomial.SendovConjecture`,
Conjecture 1 of `arXiv:2106.11155v2`) in its linear-factor product formulation. -/
theorem sendovConjecture_iff_prod_X_sub_C_recall :
    _root_.Polynomial.SendovConjecture ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ ≤ 1) →
        ∀ k : Fin n, ∃ w : ℂ,
          (∏ i : Fin n, (X - C (z i))).derivative.IsRoot w ∧ ‖w - z k‖ ≤ 1 :=
  _root_.Polynomial.sendovConjecture_iff_prod_X_sub_C

/-- Recall of the unconditional degree-`2` complex Sendov theorem
(`_root_.Polynomial.SendovConjectureAt 2`). -/
theorem sendovConjectureAt_two_recall : _root_.Polynomial.SendovConjectureAt 2 :=
  _root_.Polynomial.sendovConjectureAt_two

/-- Concrete `0`-hypothesis intended-domain witness over `PadicAlgCl 2`: `X ^ 2 - X` is monic of
degree `2`, has unit-disk roots, fails the unit-radius Sendov bound, and achieves the
non-archimedean Sendov radius `2`. -/
theorem X_sq_sub_X_padicAlgCl_two_witness :
    (X ^ 2 - X : (PadicAlgCl 2)[X]).Monic ∧
      (X ^ 2 - X : (PadicAlgCl 2)[X]).natDegree = 2 ∧
      (X ^ 2 - X : (PadicAlgCl 2)[X]).HasUnitDiskRoots ∧
      ¬ (X ^ 2 - X : (PadicAlgCl 2)[X]).SatisfiesSendovBound 1 ∧
      AchievesNonarchSendovBound (X ^ 2 - X : (PadicAlgCl 2)[X]) ∧
      nonarchSendovBound (PadicAlgCl 2) 2 = 2 := by
  have hnot := not_satisfiesSendovBound_one_X_pow_sub_X_padicAlgCl 2 (by decide) dvd_rfl
  have hnorm2 : ‖(2 : PadicAlgCl 2)‖ = (2 : ℝ)⁻¹ := by
    have hcast : ((2 : ℕ) : PadicAlgCl 2) = 2 := Nat.cast_two
    rw [← hcast, ← map_natCast (algebraMap ℚ_[2] (PadicAlgCl 2)) 2, norm_algebraMap',
      Padic.norm_p]
    norm_num
  have hlt2 : ‖((2 : ℕ) : PadicAlgCl 2)‖ < 1 := by
    rw [Nat.cast_two, hnorm2]
    norm_num
  have hbound : nonarchSendovBound (PadicAlgCl 2) 2 = 2 := by
    rw [nonarchSendovBound_def, Nat.cast_two, hnorm2]
    norm_num
  exact ⟨hnot.1, natDegree_X_pow_sub_X (by decide), hnot.2.2.1, hnot.2.2.2,
    achievesNonarchSendovBound_X_pow_sub_X le_rfl hlt2, hbound⟩

end ConjectureAndWitness

end Polynomial

end Papers.arxiv_2106_11155
