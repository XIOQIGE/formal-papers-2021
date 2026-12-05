module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacov Satin, Rostislav Razumchik, Alexander
   Zeifman, Ivan Kovalev, "Upper bound on the rate of convergence and truncation bound for
   nonhomogeneous birth and death processes on $\mathbb{Z}$", arXiv:2110.02191,
   https://arxiv.org/abs/2110.02191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2110_02191.Convergence
public import Papers.arxiv_2110_02191.Truncation

import Mathlib.Basic.Real.Basic

/-!
# Section 4, Example 1: Symmetric $M/M/S/\infty$-Type Random Walk on $\mathbb{Z}$

Formalizes Example 1 from Section 4 of Satin, Razumchik, Zeifman, and Kovalev, *Upper bound on
the rate of convergence and truncation bound for non-homogeneous birth and death processes on
$\mathbb{Z}$* (`srzk_2021_10_15.tex:1304-1380`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_02191.ex1GeneralBDP`, `Papers.arxiv_2110_02191.ex1Weights`:
  general symmetric $S$-server randomized walk on $\mathbb{Z}$ (`\lambda_i(t) = \lambda(t)` for
  $i \ge 0$, `\mu_i(t) = \min(i, S)\mu(t)` for $i \ge 1$, symmetric on negative states,
  `\mu_0(t) = \lambda(t)`) and geometric weights `d_k = d^{|k|-1}`.
* `Papers.arxiv_2110_02191.ex1GeneralBDP_betaStarStarTerm_neg`,
  `Papers.arxiv_2110_02191.ex1GeneralBDP_betaStarStarTerm_one`,
  `Papers.arxiv_2110_02191.ex1GeneralBDP_betaStarStarTerm_le_S`,
  `Papers.arxiv_2110_02191.ex1GeneralBDP_betaStarStarTerm_gt_S`,
  `Papers.arxiv_2110_02191.ex1GeneralBDP_betaStarStar_eq`,
  `Papers.arxiv_2110_02191.ex1GeneralBDP_le_betaStarStar`:
  piecewise formula `\eqref{2112}` for `\beta^{**}_k(t)` and infimum formula for `\beta^{**}(t)`.
* `Papers.arxiv_2110_02191.ex1BDP`, `Papers.arxiv_2110_02191.ex1_betaStarStar_ge`,
  `Papers.arxiv_2110_02191.ex1_weakErgodicity`, `Papers.arxiv_2110_02191.ex1_convergence`,
  `Papers.arxiv_2110_02191.ex1_corollary1_tail`:
  concrete Example 1 ($S = 2$, $\lambda(t) = 1 + \sin(2\pi t)$, $\mu(t) = 3$) with $d = 8/7$,
  giving $\beta^{**} = 13/28$, $M = 1$, weak ergodicity, Theorem 1 convergence bound, and
  Corollary 1 tail concentration bound.
* `Papers.arxiv_2110_02191.ex1_trunc_betaStar_ge`,
  `Papers.arxiv_2110_02191.ex1_trunc_weighted_diff_le`,
  `Papers.arxiv_2110_02191.ex1_trunc_prob_bound`,
  `Papers.arxiv_2110_02191.ex1_trunc_mean_bound`:
  truncation at $N = 150$ with $d^* = 4/3$ ($\beta^* = 1/3$, $M^* = 1$), yielding the
  `2e-8` bounds on `‖D(z - z*)‖₁`, `‖p(t) - p*(t)‖₁`, and `∑' k ≠ 0, |k| |p_k(t) - p*_k(t)|`.
* `Papers.arxiv_2110_02191.ex1_loose_theor2_gt_two_e_neg_eight`:
  verification that the unsimplified L1176 / `\eqref{teor2}` formulas evaluate to `> 2e-8` at
  $N = 150$, confirming that the `2e-8` probability bound relies on exact $D^*$ cancellation.

## Source correspondence

* Section 4, Example 1 (`srzk_2021_10_15.tex:1304-1380`):
  - General symmetric walk and `\eqref{2112}`: `ex1GeneralBDP`, `ex1Weights`,
    `ex1GeneralBDP_betaStarStarTerm_*`, `ex1GeneralBDP_betaStarStar_eq`.
  - Concrete choice $S = 2, d = 8/7, \beta^{**} = 13/28, M = 1$: `ex1BDP`,
    `ex1_betaStarStar_ge`, `ex1_weakErgodicity`, `ex1_convergence`, `ex1_corollary1_tail`.
  - Truncation at $N = 150, d^* = 4/3, \beta^* = 1/3, M^* = 1$: `ex1_trunc_betaStar_ge`,
    `ex1_trunc_weighted_diff_le`, `ex1_trunc_prob_bound`, `ex1_trunc_mean_bound`,
    `ex1_loose_theor2_gt_two_e_neg_eight`.
-/

public section

namespace Papers.arxiv_2110_02191

open Filter Function MeasureTheory Set Topology

/-! ### Section 1: General Example 1 construction and `\eqref{2112}` -/

section GeneralExampleOne

/-- General symmetric bilateral birth-and-death process of Example 1
(`srzk_2021_10_15.tex:1304-1342`): on `i ≥ 0` the rightward rate is `lam t`, on `i ≥ 1` the
leftward rate is `min i S * mu t`, on `i ≤ -1` the rates mirror symmetrically (`lam t i =
min (-i) S * mu t`, `mu t i = lam t`), and `mu t 0 = lam t 0 = lam t`. -/
noncomputable def ex1GeneralBDP (S : ℕ) (lam mu : ℝ → ℝ) (lamBar muBar : ℝ)
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t)
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (hlam_le : ∀ t ≥ 0, lam t ≤ lamBar)
    (hmu_le : ∀ t ≥ 0, mu t ≤ muBar)
    (hlam_meas : AEStronglyMeasurable lam (volume.restrict (Ici 0)))
    (hmu_meas : AEStronglyMeasurable mu (volume.restrict (Ici 0))) :
    BilateralBDP where
  lam t i := if i < 0 then min (-i : ℝ) (S : ℝ) * mu t else lam t
  mu t i := if 0 < i then min (i : ℝ) (S : ℝ) * mu t else lam t
  lamBar i := if i < 0 then min (-i : ℝ) (S : ℝ) * muBar else lamBar
  muBar i := if 0 < i then min (i : ℝ) (S : ℝ) * muBar else lamBar
  delta := max lamBar ((S : ℝ) * muBar)
  nonneg_lam t ht i := by
    split_ifs with hi
    · have hi_nn : (0 : ℝ) ≤ -i := by exact_mod_cast (by omega : (0 : ℤ) ≤ -i)
      exact mul_nonneg (le_min hi_nn (Nat.cast_nonneg S)) (hmu_nn t ht)
    · exact hlam_nn t ht
  nonneg_mu t ht i := by
    split_ifs with hi
    · have hi_nn : (0 : ℝ) ≤ i := by exact_mod_cast hi.le
      exact mul_nonneg (le_min hi_nn (Nat.cast_nonneg S)) (hmu_nn t ht)
    · exact hlam_nn t ht
  lam_le_bar t ht i := by
    split_ifs with hi
    · have hi_nn : (0 : ℝ) ≤ -i := by exact_mod_cast (by omega : (0 : ℤ) ≤ -i)
      exact mul_le_mul_of_nonneg_left (hmu_le t ht) (le_min hi_nn (Nat.cast_nonneg S))
    · exact hlam_le t ht
  mu_le_bar t ht i := by
    split_ifs with hi
    · have hi_nn : (0 : ℝ) ≤ i := by exact_mod_cast hi.le
      exact mul_le_mul_of_nonneg_left (hmu_le t ht) (le_min hi_nn (Nat.cast_nonneg S))
    · exact hlam_le t ht
  lamBar_le_delta i := by
    have hmuBar_nn : 0 ≤ muBar := (hmu_nn 0 le_rfl).trans (hmu_le 0 le_rfl)
    split_ifs
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmuBar_nn).trans (le_max_right _ _)
    · exact le_max_left _ _
  muBar_le_delta i := by
    have hmuBar_nn : 0 ≤ muBar := (hmu_nn 0 le_rfl).trans (hmu_le 0 le_rfl)
    split_ifs
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmuBar_nn).trans (le_max_right _ _)
    · exact le_max_left _ _
  delta_nonneg := ((hlam_nn 0 le_rfl).trans (hlam_le 0 le_rfl)).trans (le_max_left _ _)
  aestronglyMeasurable_lam i := by
    by_cases hi : i < 0
    · simp only [ite_eq_left hi]; exact hmu_meas.const_mul _
    · simp only [ite_eq_right hi]; exact hlam_meas
  aestronglyMeasurable_mu i := by
    by_cases hi : 0 < i
    · simp only [ite_eq_left hi]; exact hmu_meas.const_mul _
    · simp only [ite_eq_right hi]; exact hlam_meas

/-- Evaluation of `(ex1GeneralBDP ...).lam`. -/
@[simp, grind =]
theorem ex1GeneralBDP_lam (S : ℕ) (lam mu : ℝ → ℝ) (lamBar muBar : ℝ)
    (h1 h2 h3 h4 h5 h6) (t : ℝ) (i : ℤ) :
    (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6).lam t i =
      if i < 0 then min (-i : ℝ) (S : ℝ) * mu t else lam t := by rfl

/-- Evaluation of `(ex1GeneralBDP ...).mu`. -/
@[simp, grind =]
theorem ex1GeneralBDP_mu (S : ℕ) (lam mu : ℝ → ℝ) (lamBar muBar : ℝ)
    (h1 h2 h3 h4 h5 h6) (t : ℝ) (i : ℤ) :
    (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6).mu t i =
      if 0 < i then min (i : ℝ) (S : ℝ) * mu t else lam t := by rfl

/-- Evaluation of `(ex1GeneralBDP ...).lamBar`. -/
@[simp, grind =]
theorem ex1GeneralBDP_lamBar (S : ℕ) (lam mu : ℝ → ℝ) (lamBar muBar : ℝ)
    (h1 h2 h3 h4 h5 h6) (i : ℤ) :
    (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6).lamBar i =
      if i < 0 then min (-i : ℝ) (S : ℝ) * muBar else lamBar := by rfl

/-- Evaluation of `(ex1GeneralBDP ...).muBar`. -/
@[simp, grind =]
theorem ex1GeneralBDP_muBar (S : ℕ) (lam mu : ℝ → ℝ) (lamBar muBar : ℝ)
    (h1 h2 h3 h4 h5 h6) (i : ℤ) :
    (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6).muBar i =
      if 0 < i then min (i : ℝ) (S : ℝ) * muBar else lamBar := by rfl

/-- Evaluation of `(ex1GeneralBDP ...).delta`. -/
@[simp, grind =]
theorem ex1GeneralBDP_delta (S : ℕ) (lam mu : ℝ → ℝ) (lamBar muBar : ℝ)
    (h1 h2 h3 h4 h5 h6) :
    (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6).delta =
      max lamBar ((S : ℝ) * muBar) := by rfl

/-- Symmetric geometric weight sequence `d_k = d ^ (|k| - 1)` for `k ∈ ℤ \ {0}`
(`srzk_2021_10_15.tex:1348`). -/
def ex1Weights (d : ℝ) (k : IntNonzero) : ℝ := d ^ (k.1.natAbs - 1)

/-- Function-level unfolding of `ex1Weights`. -/
theorem ex1Weights_def (d : ℝ) :
    ex1Weights d = fun k : IntNonzero ↦ d ^ (k.1.natAbs - 1) := by rfl

/-- Coordinate evaluation of `ex1Weights`. -/
@[simp, grind =]
theorem ex1Weights_apply (d : ℝ) (k : IntNonzero) :
    ex1Weights d k = d ^ (k.1.natAbs - 1) := by rfl

/-- `ex1Weights d posOne = 1`. -/
theorem ex1Weights_posOne (d : ℝ) : ex1Weights d posOne = 1 := by
  rw [ex1Weights_apply, posOne_val]; norm_num

/-- `ex1Weights d negOne = 1`. -/
theorem ex1Weights_negOne (d : ℝ) : ex1Weights d negOne = 1 := by
  rw [ex1Weights_apply, negOne_val]; norm_num

/-- Symmetry of `ex1Weights` under negation. -/
theorem ex1Weights_neg (d : ℝ) (k : IntNonzero) :
    ex1Weights d ⟨-k.1, Int.neg_ne_zero.mpr k.2⟩ = ex1Weights d k := by
  rw [ex1Weights_apply, ex1Weights_apply, Int.natAbs_neg]

/-- Strict positivity of `ex1Weights d` when `0 < d`. -/
theorem ex1Weights_pos {d : ℝ} (hd : 0 < d) (k : IntNonzero) : 0 < ex1Weights d k := by
  rw [ex1Weights_apply]; exact pow_pos hd _

/-- Unit lower bound `1 ≤ ex1Weights d k` when `1 ≤ d`. -/
theorem ex1Weights_ge_one {d : ℝ} (hd : 1 ≤ d) (k : IntNonzero) : 1 ≤ ex1Weights d k := by
  rw [ex1Weights_apply]; exact one_le_pow₀ hd

/-- Infimum `⨅ k, ex1Weights d k = 1` when `1 ≤ d`. -/
theorem iInf_ex1Weights {d : ℝ} (hd : 1 ≤ d) : ⨅ k : IntNonzero, ex1Weights d k = 1 := by
  have : Nonempty IntNonzero := nonempty_intNonzero
  have hbdd : BddBelow (Set.range (ex1Weights d)) :=
    ⟨1, Set.forall_mem_range.2 (ex1Weights_ge_one hd)⟩
  exact le_antisymm ((ciInf_le hbdd posOne).trans_eq (ex1Weights_posOne d))
    (le_ciInf (ex1Weights_ge_one hd))

private lemma ex1Weights_ratio_pos_up {d : ℝ} (hd : d ≠ 0) {k : IntNonzero} (hk : 0 < k.1) :
    ex1Weights d ⟨k.1 + 1, by omega⟩ / ex1Weights d k = d := by
  rw [ex1Weights_apply, ex1Weights_apply]
  have hnat : ((⟨k.1 + 1, by omega⟩ : IntNonzero).1.natAbs - 1) = k.1.natAbs - 1 + 1 := by
    dsimp; omega
  rw [hnat, pow_succ]
  field_simp [hd]

private lemma ex1Weights_ratio_pos_down {d : ℝ} (hd : d ≠ 0) {k : IntNonzero} (hk : 1 < k.1) :
    ex1Weights d ⟨k.1 - 1, by omega⟩ / ex1Weights d k = d⁻¹ := by
  rw [ex1Weights_apply, ex1Weights_apply]
  have hnat : k.1.natAbs - 1 = ((⟨k.1 - 1, by omega⟩ : IntNonzero).1.natAbs - 1) + 1 := by
    dsimp; omega
  rw [hnat, pow_succ]
  field_simp [hd]

/-- Geometric sum evaluation of `∑_{j=1}^N ex1Weights d j` for `d ≠ 1`. -/
theorem sum_Icc_pos_ex1Weights {d : ℝ} (hd : d ≠ 1) (N : ℕ) :
    (∑ j ∈ Finset.Icc (1 : ℤ) N, if hj : j = 0 then 0 else ex1Weights d ⟨j, hj⟩) =
      (d ^ N - 1) / (d - 1) := by
  have hbij : (∑ j ∈ Finset.Icc (1 : ℤ) N, if hj : j = 0 then 0 else ex1Weights d ⟨j, hj⟩) =
      ∑ m ∈ Finset.range N, d ^ m := by
    refine (Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ) + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨(j - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun m _ ↦ by
        rw [dite_eq_right (by omega : (m : ℤ) + 1 ≠ 0), ex1Weights_apply]
        congr 1)).symm
  rw [hbij, geom_sum_eq hd]

/-- Geometric sum evaluation of `∑_{j=-N}^{-1} ex1Weights d j` for `d ≠ 1`. -/
theorem sum_Icc_neg_ex1Weights {d : ℝ} (hd : d ≠ 1) (N : ℕ) :
    (∑ j ∈ Finset.Icc (-(N : ℤ)) (-1), if hj : j = 0 then 0 else ex1Weights d ⟨j, hj⟩) =
      (d ^ N - 1) / (d - 1) := by
  have hbij : (∑ j ∈ Finset.Icc (-(N : ℤ)) (-1),
        if hj : j = 0 then 0 else ex1Weights d ⟨j, hj⟩) =
      ∑ m ∈ Finset.range N, d ^ m := by
    refine (Finset.sum_bij (fun (m : ℕ) _ ↦ -((m : ℤ) + 1))
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hm; omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨(-j - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun m _ ↦ by
        rw [dite_eq_right (by omega : -((m : ℤ) + 1) ≠ 0), ex1Weights_apply]
        congr 1)).symm
  rw [hbij, geom_sum_eq hd]

/-- Symmetry of `betaStarStarTerm` for `ex1GeneralBDP` with `ex1Weights d`:
`betaStarStarTerm P (ex1Weights d) t (-k) = betaStarStarTerm P (ex1Weights d) t k`. -/
theorem ex1GeneralBDP_betaStarStarTerm_neg (S : ℕ) (lam mu : ℝ → ℝ) (lamBar muBar : ℝ)
    (h1 h2 h3 h4 h5 h6) (d t : ℝ) (k : IntNonzero) :
    betaStarStarTerm (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6)
        (ex1Weights d) t ⟨-k.1, Int.neg_ne_zero.mpr k.2⟩ =
      betaStarStarTerm (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6)
        (ex1Weights d) t k := by
  let P := ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6
  let mk : IntNonzero := ⟨-k.1, Int.neg_ne_zero.mpr k.2⟩
  suffices hpos_sym : ∀ j : IntNonzero, 0 < j.1 →
      betaStarStarTerm P (ex1Weights d) t ⟨-j.1, Int.neg_ne_zero.mpr j.2⟩ =
        betaStarStarTerm P (ex1Weights d) t j by
    rcases lt_or_gt_of_ne k.2 with hkneg | hkpos
    · have hk_eq : k = ⟨-mk.1, Int.neg_ne_zero.mpr mk.2⟩ := Subtype.ext (by dsimp [mk]; omega)
      conv_rhs => rw [hk_eq]
      exact (hpos_sym mk (by dsimp [mk]; omega)).symm
    · exact hpos_sym k hkpos
  intro j hj
  rcases eq_or_lt_of_le (show 1 ≤ j.1 by omega) with hj1 | hjgt
  · have hjeq : j = posOne := Subtype.ext (hj1.symm.trans posOne_val.symm)
    subst hjeq
    have hmeq : (⟨-posOne.1, Int.neg_ne_zero.mpr posOne.2⟩ : IntNonzero) = negOne :=
      Subtype.ext (by dsimp; rw [posOne_val, negOne_val])
    rw [hmeq, betaStarStarTerm_negOne, betaStarStarTerm_posOne]
    simp only [P, ex1GeneralBDP_lam, ex1GeneralBDP_mu, ex1Weights_posOne, ex1Weights_negOne]
    rw [show (⟨-2, by decide⟩ : IntNonzero) = ⟨-(2 : ℤ), by decide⟩ from rfl,
      ex1Weights_neg d ⟨2, by decide⟩]
    norm_num
    ring
  · rw [betaStarStarTerm_lt_negOne P (ex1Weights d) t (by dsimp; omega),
      betaStarStarTerm_gt_posOne P (ex1Weights d) t hjgt]
    dsimp only [P]
    rw [ex1GeneralBDP_lam, ex1GeneralBDP_mu, ex1GeneralBDP_lam, ex1GeneralBDP_mu,
      ex1GeneralBDP_lam, ex1GeneralBDP_mu, ex1GeneralBDP_lam, ex1GeneralBDP_mu,
      ite_eq_left (by omega : -j.1 < 0), ite_eq_right (by omega : ¬ 0 < -j.1 + 1),
      ite_eq_left (by omega : -j.1 + 1 < 0), ite_eq_right (by omega : ¬ 0 < -j.1),
      ite_eq_right (by omega : ¬ j.1 - 1 < 0), ite_eq_left (by omega : 0 < j.1),
      ite_eq_right (by omega : ¬ j.1 < 0), ite_eq_left (by omega : 0 < j.1 - 1)]
    have hw1 : ex1Weights d ⟨-j.1 + 1, by omega⟩ = ex1Weights d ⟨j.1 - 1, by omega⟩ := by
      have heq : (⟨-j.1 + 1, by omega⟩ : IntNonzero) =
          ⟨-(j.1 - 1), Int.neg_ne_zero.mpr (by omega)⟩ := Subtype.ext (by dsimp; ring)
      rw [heq]; exact ex1Weights_neg d ⟨j.1 - 1, by omega⟩
    have hw2 : ex1Weights d ⟨-j.1, Int.neg_ne_zero.mpr j.2⟩ = ex1Weights d j :=
      ex1Weights_neg d j
    have hw3 : ex1Weights d ⟨-j.1 - 1, by omega⟩ = ex1Weights d ⟨j.1 + 1, by omega⟩ := by
      have heq : (⟨-j.1 - 1, by omega⟩ : IntNonzero) =
          ⟨-(j.1 + 1), Int.neg_ne_zero.mpr (by omega)⟩ := Subtype.ext (by dsimp; ring)
      rw [heq]; exact ex1Weights_neg d ⟨j.1 + 1, by omega⟩
    rw [hw1, hw2, hw3]
    push_cast
    rw [show -(-(j.1 : ℝ)) = (j.1 : ℝ) by ring, show -(-(j.1 : ℝ) + 1) = (j.1 : ℝ) - 1 by ring]
    ring

/-- Case `k = 1` of `\eqref{2112}` (`srzk_2021_10_15.tex:1353`). -/
theorem ex1GeneralBDP_betaStarStarTerm_one {S : ℕ} (hS : 1 ≤ S) (lam mu : ℝ → ℝ)
    (lamBar muBar : ℝ) (h1 h2 h3 h4 h5 h6) (d t : ℝ) :
    betaStarStarTerm (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6)
        (ex1Weights d) t posOne =
      mu t - d * lam t := by
  rw [betaStarStarTerm_posOne, ex1GeneralBDP_lam, ex1GeneralBDP_mu,
    ex1GeneralBDP_lam, ex1GeneralBDP_mu,
    ite_eq_right (by decide : ¬ (0 : ℤ) < 0), ite_eq_left (by decide : (0 : ℤ) < 1),
    ite_eq_right (by decide : ¬ (1 : ℤ) < 0), ite_eq_right (by decide : ¬ (0 : ℤ) < 0),
    ex1Weights_posOne, ex1Weights_negOne, ex1Weights_apply]
  have hmin : min ((1 : ℤ) : ℝ) (S : ℝ) = 1 := by
    rw [Int.cast_one]; exact min_eq_left (by exact_mod_cast hS)
  rw [hmin]
  norm_num
  ring

/-- Case `2 ≤ k ≤ S` of `\eqref{2112}` (`srzk_2021_10_15.tex:1354`). -/
theorem ex1GeneralBDP_betaStarStarTerm_le_S (S : ℕ) (lam mu : ℝ → ℝ) (lamBar muBar : ℝ)
    (h1 h2 h3 h4 h5 h6) {d : ℝ} (hd : d ≠ 0) (t : ℝ) {k : IntNonzero}
    (hk2 : 2 ≤ k.1) (hkS : k.1 ≤ S) :
    betaStarStarTerm (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6)
        (ex1Weights d) t k =
      mu t - (d - 1) * lam t + (((k.1 : ℝ) - 1) * (d - 1) / d) * mu t := by
  rw [betaStarStarTerm_gt_posOne _ _ _ (by omega : 1 < k.1),
    ex1GeneralBDP_lam, ex1GeneralBDP_mu, ex1GeneralBDP_lam, ex1GeneralBDP_mu,
    ite_eq_right (by omega : ¬ k.1 - 1 < 0), ite_eq_left (by omega : 0 < k.1),
    ite_eq_right (by omega : ¬ k.1 < 0), ite_eq_left (by omega : 0 < k.1 - 1),
    ex1Weights_ratio_pos_up hd (by omega), ex1Weights_ratio_pos_down hd (by omega)]
  have hmin1 : min (k.1 : ℝ) (S : ℝ) = k.1 := min_eq_left (by exact_mod_cast hkS)
  have hmin2 : min ((k.1 - 1 : ℤ) : ℝ) (S : ℝ) = (k.1 : ℝ) - 1 := by
    push_cast; exact min_eq_left (by exact_mod_cast (by omega : k.1 - 1 ≤ S))
  rw [hmin1, hmin2]
  field_simp [hd]
  ring

/-- Case `k > S` of `\eqref{2112}` (`srzk_2021_10_15.tex:1355`). -/
theorem ex1GeneralBDP_betaStarStarTerm_gt_S {S : ℕ} (hS : 1 ≤ S) (lam mu : ℝ → ℝ)
    (lamBar muBar : ℝ) (h1 h2 h3 h4 h5 h6) {d : ℝ} (hd : d ≠ 0) (t : ℝ) {k : IntNonzero}
    (hkS : (S : ℤ) < k.1) :
    betaStarStarTerm (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6)
        (ex1Weights d) t k =
      (1 - 1 / d) * ((S : ℝ) * mu t - d * lam t) := by
  rw [betaStarStarTerm_gt_posOne _ _ _ (by omega : 1 < k.1),
    ex1GeneralBDP_lam, ex1GeneralBDP_mu, ex1GeneralBDP_lam, ex1GeneralBDP_mu,
    ite_eq_right (by omega : ¬ k.1 - 1 < 0), ite_eq_left (by omega : 0 < k.1),
    ite_eq_right (by omega : ¬ k.1 < 0), ite_eq_left (by omega : 0 < k.1 - 1),
    ex1Weights_ratio_pos_up hd (by omega), ex1Weights_ratio_pos_down hd (by omega)]
  have hmin1 : min (k.1 : ℝ) (S : ℝ) = S := min_eq_right (by exact_mod_cast hkS.le)
  have hmin2 : min ((k.1 - 1 : ℤ) : ℝ) (S : ℝ) = S := by
    push_cast; exact min_eq_right (by exact_mod_cast (by omega : (S : ℤ) ≤ k.1 - 1))
  rw [hmin1, hmin2]
  field_simp [hd]
  ring

private lemma ex1GeneralBDP_betaStarStarTerm_ge_min {S : ℕ} (hS : 1 ≤ S) (lam mu : ℝ → ℝ)
    (lamBar muBar : ℝ) (h1 h2 h3 h4 h5 h6) {d : ℝ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t)
    (k : IntNonzero) :
    min (mu t - d * lam t) ((1 - 1 / d) * ((S : ℝ) * mu t - d * lam t)) ≤
      betaStarStarTerm (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6)
        (ex1Weights d) t k := by
  let P := ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6
  have hd0 : d ≠ 0 := (zero_lt_one.trans_le hd).ne'
  suffices hpos : ∀ j : IntNonzero, 0 < j.1 →
      min (mu t - d * lam t) ((1 - 1 / d) * ((S : ℝ) * mu t - d * lam t)) ≤
        betaStarStarTerm P (ex1Weights d) t j by
    rcases lt_or_gt_of_ne k.2 with hkneg | hkpos
    · rw [← ex1GeneralBDP_betaStarStarTerm_neg S lam mu lamBar muBar h1 h2 h3 h4 h5 h6 d t k]
      exact hpos ⟨-k.1, Int.neg_ne_zero.mpr k.2⟩ (by dsimp; omega)
    · exact hpos k hkpos
  intro j hj
  rcases eq_or_lt_of_le (show 1 ≤ j.1 by omega) with hj1 | hjgt
  · have hjeq : j = posOne := Subtype.ext (hj1.symm.trans posOne_val.symm)
    subst hjeq
    rw [ex1GeneralBDP_betaStarStarTerm_one hS lam mu lamBar muBar h1 h2 h3 h4 h5 h6 d t]
    exact min_le_left _ _
  · by_cases hjS : j.1 ≤ S
    · rw [ex1GeneralBDP_betaStarStarTerm_le_S S lam mu lamBar muBar h1 h2 h3 h4 h5 h6 hd0 t
        (by omega) hjS]
      refine (min_le_left _ _).trans ?_
      have hlam : 0 ≤ lam t := h1 t ht
      have hmu : 0 ≤ mu t := h2 t ht
      have hk1 : (0 : ℝ) ≤ (j.1 : ℝ) - 1 := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ j.1 - 1)
      have hterm : 0 ≤ ((j.1 : ℝ) - 1) * (d - 1) / d * mu t :=
        mul_nonneg (div_nonneg (mul_nonneg hk1 (sub_nonneg.mpr hd))
          (zero_lt_one.trans_le hd).le) hmu
      linarith
    · rw [ex1GeneralBDP_betaStarStarTerm_gt_S hS lam mu lamBar muBar h1 h2 h3 h4 h5 h6 hd0 t
        (by omega)]
      exact min_le_right _ _

/-- Boundedness below of `betaStarStarTerm` for `ex1GeneralBDP` (`1 ≤ S`, `1 ≤ d`, `0 ≤ t`). -/
theorem ex1GeneralBDP_betaStarStarTerm_bddBelow {S : ℕ} (hS : 1 ≤ S) (lam mu : ℝ → ℝ)
    (lamBar muBar : ℝ) (h1 h2 h3 h4 h5 h6) {d : ℝ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow (Set.range (betaStarStarTerm
      (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6) (ex1Weights d) t)) :=
  ⟨_, Set.forall_mem_range.2
    (ex1GeneralBDP_betaStarStarTerm_ge_min hS lam mu lamBar muBar h1 h2 h3 h4 h5 h6 hd ht)⟩

/-- Exact formula for `betaStarStar` on `ex1GeneralBDP` (`srzk_2021_10_15.tex:1360-1362`):
for `1 ≤ S`, `1 ≤ d`, and `0 ≤ t`,
`betaStarStar P (ex1Weights d) t = min (mu t - d * lam t) ((1 - 1 / d) * (S * mu t - d * lam t))`.
-/
theorem ex1GeneralBDP_betaStarStar_eq {S : ℕ} (hS : 1 ≤ S) (lam mu : ℝ → ℝ) (lamBar muBar : ℝ)
    (h1 h2 h3 h4 h5 h6) {d : ℝ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    betaStarStar (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6) (ex1Weights d) t =
      min (mu t - d * lam t) ((1 - 1 / d) * ((S : ℝ) * mu t - d * lam t)) := by
  let P := ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6
  have hd0 : d ≠ 0 := (zero_lt_one.trans_le hd).ne'
  have hbdd :=
    ex1GeneralBDP_betaStarStarTerm_bddBelow hS lam mu lamBar muBar h1 h2 h3 h4 h5 h6 hd ht
  refine le_antisymm ?_ (le_betaStarStar P (ex1Weights d) t
    (ex1GeneralBDP_betaStarStarTerm_ge_min hS lam mu lamBar muBar h1 h2 h3 h4 h5 h6 hd ht))
  refine le_min ?_ ?_
  · exact (betaStarStar_le P (ex1Weights d) t hbdd posOne).trans_eq
      (ex1GeneralBDP_betaStarStarTerm_one hS lam mu lamBar muBar h1 h2 h3 h4 h5 h6 d t)
  · exact (betaStarStar_le P (ex1Weights d) t hbdd ⟨(S : ℤ) + 1, by omega⟩).trans_eq
      (ex1GeneralBDP_betaStarStarTerm_gt_S hS lam mu lamBar muBar h1 h2 h3 h4 h5 h6 hd0 t
        (by dsimp; omega))

/-- Lower bound matching `srzk_2021_10_15.tex:1360-1362`: whenever
`θ t ≤ S * mu t - d * lam t`, `min (mu t - d * lam t) ((1 - 1 / d) * θ t) ≤ betaStarStar`. -/
theorem ex1GeneralBDP_le_betaStarStar {S : ℕ} (hS : 1 ≤ S) (lam mu : ℝ → ℝ) (lamBar muBar : ℝ)
    (h1 h2 h3 h4 h5 h6) {d : ℝ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) {θ : ℝ → ℝ}
    (hθ : θ t ≤ (S : ℝ) * mu t - d * lam t) :
    min (mu t - d * lam t) ((1 - 1 / d) * θ t) ≤
      betaStarStar (ex1GeneralBDP S lam mu lamBar muBar h1 h2 h3 h4 h5 h6) (ex1Weights d) t := by
  rw [ex1GeneralBDP_betaStarStar_eq hS lam mu lamBar muBar h1 h2 h3 h4 h5 h6 hd ht]
  have h1d : 0 ≤ 1 - 1 / d := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hd)).mpr hd)
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hθ h1d)

end GeneralExampleOne

/-! ### Section 2: Concrete Example 1 (`S = 2`, `λ(t) = 1 + sin(2πt)`, `μ(t) = 3`) -/

section ConcreteExampleOne

/-- Concrete bilateral birth-and-death process of Example 1 (`srzk_2021_10_15.tex:1364`):
`S = 2`, `λ(t) = 1 + sin(2π t)`, `μ(t) = 3`, `lamBar 0 = muBar 0 = 2`, `delta = 6`. -/
noncomputable def ex1BDP : BilateralBDP :=
  ex1GeneralBDP 2 (fun t ↦ 1 + Real.sin (2 * Real.pi * t)) (fun _ ↦ 3) 2 3
    (fun t _ ↦ by linarith [Real.neg_one_le_sin (2 * Real.pi * t)])
    (fun _ _ ↦ by norm_num)
    (fun t _ ↦ by linarith [Real.sin_le_one (2 * Real.pi * t)])
    (fun _ _ ↦ le_rfl)
    ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ici)
    (continuousOn_const.aestronglyMeasurable measurableSet_Ici)

/-- Definitional unfolding of `ex1BDP`. -/
theorem ex1BDP_def :
    ex1BDP = ex1GeneralBDP 2 (fun t ↦ 1 + Real.sin (2 * Real.pi * t)) (fun _ ↦ 3) 2 3
      (fun t _ ↦ by linarith [Real.neg_one_le_sin (2 * Real.pi * t)])
      (fun _ _ ↦ by norm_num)
      (fun t _ ↦ by linarith [Real.sin_le_one (2 * Real.pi * t)])
      (fun _ _ ↦ le_rfl)
      ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ici)
      (continuousOn_const.aestronglyMeasurable measurableSet_Ici) := by rfl

/-- Evaluation of `ex1BDP.lam`. -/
@[simp, grind =]
theorem ex1BDP_lam (t : ℝ) (i : ℤ) :
    ex1BDP.lam t i =
      if i < 0 then min (-i : ℝ) 2 * 3 else 1 + Real.sin (2 * Real.pi * t) := by
  rw [ex1BDP_def, ex1GeneralBDP_lam]; norm_num

/-- Evaluation of `ex1BDP.mu`. -/
@[simp, grind =]
theorem ex1BDP_mu (t : ℝ) (i : ℤ) :
    ex1BDP.mu t i =
      if 0 < i then min (i : ℝ) 2 * 3 else 1 + Real.sin (2 * Real.pi * t) := by
  rw [ex1BDP_def, ex1GeneralBDP_mu]; norm_num

/-- Evaluation of `ex1BDP.lamBar`. -/
@[simp, grind =]
theorem ex1BDP_lamBar (i : ℤ) :
    ex1BDP.lamBar i = if i < 0 then min (-i : ℝ) 2 * 3 else 2 := by
  rw [ex1BDP_def, ex1GeneralBDP_lamBar]; norm_num

/-- Evaluation of `ex1BDP.muBar`. -/
@[simp, grind =]
theorem ex1BDP_muBar (i : ℤ) :
    ex1BDP.muBar i = if 0 < i then min (i : ℝ) 2 * 3 else 2 := by
  rw [ex1BDP_def, ex1GeneralBDP_muBar]; norm_num

/-- `ex1BDP.delta = 6`. -/
@[simp, grind =]
theorem ex1BDP_delta : ex1BDP.delta = 6 := by
  rw [ex1BDP_def, ex1GeneralBDP_delta]; norm_num

/-- Closed form of `betaStarStar ex1BDP (ex1Weights (8 / 7)) t` for `t ≥ 0`. -/
theorem ex1_betaStarStar_eq {t : ℝ} (ht : 0 ≤ t) :
    betaStarStar ex1BDP (ex1Weights (8 / 7)) t =
      min (3 - (8 / 7) * (1 + Real.sin (2 * Real.pi * t)))
        ((1 / 8) * (6 - (8 / 7) * (1 + Real.sin (2 * Real.pi * t)))) := by
  rw [ex1BDP_def, ex1GeneralBDP_betaStarStar_eq (by decide) _ _ _ _ _ _ _ _ _ _
    (by norm_num : (1 : ℝ) ≤ 8 / 7) ht]
  norm_num

/-- **Theorem 1 / Corollary 1 exponent bound (`srzk_2021_10_15.tex:1366`)**: for `d = 8/7`,
`13 / 28 ≤ betaStarStar ex1BDP (ex1Weights (8 / 7)) t` for all `t ≥ 0` (`β** = 13/28`, `M = 1`).
-/
theorem ex1_betaStarStar_ge {t : ℝ} (ht : 0 ≤ t) :
    13 / 28 ≤ betaStarStar ex1BDP (ex1Weights (8 / 7)) t := by
  rw [ex1_betaStarStar_eq ht]
  have hsin : Real.sin (2 * Real.pi * t) ≤ 1 := Real.sin_le_one _
  exact le_min (by linarith) (by linarith)

/-- Boundedness below of `betaStarStarTerm ex1BDP (ex1Weights (8 / 7)) t` for `t ≥ 0`. -/
theorem ex1_betaStarStar_bddBelow :
    ∀ t ≥ 0, BddBelow (Set.range fun k ↦ betaStarStarTerm ex1BDP (ex1Weights (8 / 7)) t k) :=
  fun t ht ↦ ex1GeneralBDP_betaStarStarTerm_bddBelow (by decide) _ _ _ _ _ _ _ _ _ _
    (by norm_num : (1 : ℝ) ≤ 8 / 7) ht

/-- Interval integrability of `betaStarStar ex1BDP (ex1Weights (8 / 7))` on `[0, T]`. -/
theorem ex1_betaStarStar_intervalIntegrable :
    ∀ T ≥ 0, IntervalIntegrable (betaStarStar ex1BDP (ex1Weights (8 / 7))) volume 0 T := by
  intro T hT
  let g : ℝ → ℝ := fun t ↦
    min (3 - (8 / 7) * (1 + Real.sin (2 * Real.pi * t)))
      ((1 / 8) * (6 - (8 / 7) * (1 + Real.sin (2 * Real.pi * t))))
  have hg_cont : Continuous g := by fun_prop
  refine (hg_cont.intervalIntegrable 0 T).congr (fun t ht ↦ ?_)
  rw [uIoc_of_le hT] at ht
  exact (ex1_betaStarStar_eq ht.1.le).symm

private lemma ex1_betaStarStar_intervalIntegrable_on {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (betaStarStar ex1BDP (ex1Weights (8 / 7))) volume s t :=
  (ex1_betaStarStar_intervalIntegrable t (hs.trans hst)).mono_set
    (by rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]; exact Icc_subset_Icc_left hs)

/-- Exponential propagator bound (`M = 1, β** = 13 / 28`) for `ex1BDP` with `d = 8 / 7`. -/
theorem ex1_betaStarStar_exp_le :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStarStar ex1BDP (ex1Weights (8 / 7)) τ) ≤
        1 * Real.exp (-(13 / 28) * (t - s)) := by
  intro s t hs hst
  rw [one_mul, Real.exp_le_exp,
    show -(13 / 28 : ℝ) * (t - s) = -((13 / 28 : ℝ) * (t - s)) by ring, neg_le_neg_iff]
  have hint : ∫ τ in s..t, (13 / 28 : ℝ) ≤
      ∫ τ in s..t, betaStarStar ex1BDP (ex1Weights (8 / 7)) τ :=
    intervalIntegral.integral_mono_on hst (intervalIntegrable_const)
      (ex1_betaStarStar_intervalIntegrable_on hs hst)
      fun τ hτ ↦ ex1_betaStarStar_ge (hs.trans hτ.1)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] using hint

private lemma ex1_betaStarStar_integral_tendsto :
    Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, betaStarStar ex1BDP (ex1Weights (8 / 7)) u)
      atTop atTop := by
  refine tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 13 / 28) tendsto_id)
  have h := intervalIntegral.integral_mono_on ht intervalIntegrable_const
    (ex1_betaStarStar_intervalIntegrable t ht) fun τ hτ ↦ ex1_betaStarStar_ge hτ.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h
  exact h

/-- **Weak ergodicity of Example 1 (`srzk_2021_10_15.tex:1362-1366`)**: for all initial
probability distributions `p₁, p₂ ∈ ℓ¹(ℤ)`, `‖p₁(t) - p₂(t)‖₁ → 0` as `t → ∞`. -/
theorem ex1_weakErgodicity (p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1)
    (hp₁ : IsProbVec p₁) (hp₂ : IsProbVec p₂) :
    Tendsto (fun t ↦ ‖bdpProb ex1BDP p₁ t - bdpProb ex1BDP p₂ t‖) atTop (𝓝 0) :=
  theorem1_weakErgodicity ex1BDP (ex1Weights (8 / 7))
    (ex1Weights_pos (by norm_num)) (iInf_ex1Weights (by norm_num))
    ex1_betaStarStar_bddBelow ex1_betaStarStar_intervalIntegrable
    ex1_betaStarStar_integral_tendsto p₁ p₂ hp₁ hp₂

/-- **Theorem 1 convergence bound for Example 1 (`srzk_2021_10_15.tex:1362-1366`)**:
with `d = 8/7`, `M = 1`, and `β** = 13/28`, `ex1BDP` satisfies `theorem1` (weak ergodicity
and the repaired `\eqref{the1}` rate bound with `exp (-(13 / 28) * t)`). -/
theorem ex1_convergence :
    (∀ p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1, IsProbVec p₁ → IsProbVec p₂ →
      Tendsto (fun t ↦ ‖bdpProb ex1BDP p₁ t - bdpProb ex1BDP p₂ t‖) atTop (𝓝 0)) ∧
    (∀ p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1, IsProbVec p₁ → IsProbVec p₂ →
      Summable (fun k : IntNonzero ↦
        |p₁ k.1 - p₂ k.1| * weightPrefixSum (ex1Weights (8 / 7)) k) →
      ∀ t ≥ 0,
        ‖bdpProb ex1BDP p₁ t - bdpProb ex1BDP p₂ t‖ ≤
          2 * Real.exp (-(13 / 28) * t) *
            ∑' k : IntNonzero,
              |p₁ k.1 - p₂ k.1| * weightPrefixSum (ex1Weights (8 / 7)) k) := by
  have ht1 := theorem1 ex1BDP (ex1Weights (8 / 7))
    (ex1Weights_pos (by norm_num)) (iInf_ex1Weights (by norm_num))
    ex1_betaStarStar_bddBelow ex1_betaStarStar_intervalIntegrable
    ex1_betaStarStar_integral_tendsto
  refine ⟨ht1.1, fun p₁ p₂ hp₁ hp₂ hinit t ht ↦ ?_⟩
  have hbd := ht1.2 p₁ p₂ hp₁ hp₂ hinit t ht
  have hexp := ex1_betaStarStar_exp_le 0 t le_rfl ht
  rw [sub_zero, one_mul] at hexp
  have hsum_nn : 0 ≤ ∑' k : IntNonzero,
      |p₁ k.1 - p₂ k.1| * weightPrefixSum (ex1Weights (8 / 7)) k :=
    tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _)
      (weightPrefixSum_nonneg _ (fun j ↦ (ex1Weights_pos (by norm_num) j).le) k)
  exact hbd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (by norm_num)) hsum_nn)

/-- **Corollary 1 tail concentration bound for Example 1 (`srzk_2021_10_15.tex:1365-1366`)**:
starting from `X(0) = 0`, with `d = 8/7`, `M = 1`, and `β** = 13/28`, for all `N > 0` and
`t ≥ 0`, `Pr(|X(t)| ≥ N) ≤ (32 / 13) / ((8 / 7) ^ N - 1)`. -/
theorem ex1_corollary1_tail (N : ℕ) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : {k : ℤ // (N : ℤ) ≤ |k|}, bdpProb ex1BDP (lp.single 1 (0 : ℤ) 1) t k.1 ≤
      (32 / 13 : ℝ) / ((8 / 7 : ℝ) ^ N - 1) := by
  have hcor := (corollary1_zero_initial ex1BDP (ex1Weights (8 / 7))
    (ex1Weights_pos (by norm_num)) ⟨1, zero_lt_one, ex1Weights_ge_one (by norm_num)⟩
    ex1_betaStarStar_bddBelow ex1_betaStarStar_intervalIntegrable
    1 (13 / 28) one_pos (by norm_num) ex1_betaStarStar_exp_le).2.2 N hN ht
  refine hcor.trans_eq ?_
  rw [sum_Icc_neg_ex1Weights (d := (8 / 7 : ℝ)) (by norm_num) N,
    sum_Icc_pos_ex1Weights (d := (8 / 7 : ℝ)) (by norm_num) N,
    ex1Weights_negOne, ex1Weights_posOne, ex1BDP_muBar, ex1BDP_lamBar]
  simp only [ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
  have hpow : (8 / 7 : ℝ) ^ N - 1 ≠ 0 := by
    have : (1 : ℝ) < (8 / 7 : ℝ) ^ N := one_lt_pow₀ (by norm_num) hN.ne'
    linarith
  field_simp [hpow]
  ring

private lemma ex1BDP_trunc_betaStarTerm_neg (d : ℝ) (N : ℕ) (t : ℝ) (k : IntNonzero) :
    betaStarTerm ex1BDP (ex1Weights d) (-(N : ℤ)) (N : ℤ) t
        ⟨-k.1, Int.neg_ne_zero.mpr k.2⟩ =
      betaStarTerm ex1BDP (ex1Weights d) (-(N : ℤ)) (N : ℤ) t k := by
  let PStar := truncBDP ex1BDP (-(N : ℤ)) (N : ℤ)
  have hsym_lam : ∀ i : ℤ, PStar.lam t (-i) = PStar.mu t i := fun i ↦ by
    dsimp only [PStar]
    rw [truncBDP_lam, truncBDP_mu, ex1BDP_lam, ex1BDP_mu]
    by_cases hi : -(N : ℤ) ≤ -i ∧ -i < N
    · rw [ite_eq_left hi, ite_eq_left (by omega : -(N : ℤ) < i ∧ i ≤ N)]
      rcases lt_trichotomy i 0 with hneg | rfl | hpos
      · rw [ite_eq_right (by omega : ¬ -i < 0), ite_eq_right (by omega : ¬ 0 < i)]
      · rw [ite_eq_right (by decide : ¬ -(0 : ℤ) < 0), ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
      · rw [ite_eq_left (by omega : -i < 0), ite_eq_left hpos]; simp
    · rw [ite_eq_right hi, ite_eq_right (by omega : ¬ (-(N : ℤ) < i ∧ i ≤ N))]
  have hsym_mu : ∀ i : ℤ, PStar.mu t (-i) = PStar.lam t i := fun i ↦ by
    simpa [neg_neg] using (hsym_lam (-i)).symm
  let mk : IntNonzero := ⟨-k.1, Int.neg_ne_zero.mpr k.2⟩
  suffices hpos_sym : ∀ j : IntNonzero, 0 < j.1 →
      betaStarTerm ex1BDP (ex1Weights d) (-(N : ℤ)) (N : ℤ) t
          ⟨-j.1, Int.neg_ne_zero.mpr j.2⟩ =
        betaStarTerm ex1BDP (ex1Weights d) (-(N : ℤ)) (N : ℤ) t j by
    rcases lt_or_gt_of_ne k.2 with hkneg | hkpos
    · have hk_eq : k = ⟨-mk.1, Int.neg_ne_zero.mpr mk.2⟩ := Subtype.ext (by dsimp [mk]; omega)
      conv_rhs => rw [hk_eq]
      exact (hpos_sym mk (by dsimp [mk]; omega)).symm
    · exact hpos_sym k hkpos
  intro j hj
  rcases eq_or_lt_of_le (show 1 ≤ j.1 by omega) with hj1 | hjgt
  · have hjeq : j = posOne := Subtype.ext (hj1.symm.trans posOne_val.symm)
    subst hjeq
    have hmeq : (⟨-posOne.1, Int.neg_ne_zero.mpr posOne.2⟩ : IntNonzero) = negOne :=
      Subtype.ext (by dsimp; rw [posOne_val, negOne_val])
    rw [betaStarTerm_apply, betaStarTerm_apply, hmeq,
      betaStarStarTerm_negOne, betaStarStarTerm_posOne]
    change PStar.lam t (-1) + PStar.mu t 0 -
        (ex1Weights d posOne / ex1Weights d negOne) * PStar.lam t 0 -
        (ex1Weights d ⟨-2, by decide⟩ / ex1Weights d negOne) * PStar.mu t (-1) =
      PStar.lam t 0 + PStar.mu t 1 -
        (ex1Weights d ⟨2, by decide⟩ / ex1Weights d posOne) * PStar.lam t 1 -
        (ex1Weights d negOne / ex1Weights d posOne) * PStar.mu t 0
    have hl1 : PStar.lam t (-1) = PStar.mu t 1 := hsym_lam 1
    have hm0 : PStar.mu t 0 = PStar.lam t 0 := by simpa using hsym_mu 0
    have hm1 : PStar.mu t (-1) = PStar.lam t 1 := hsym_mu 1
    rw [hl1, hm0, hm1, ex1Weights_posOne, ex1Weights_negOne,
      show (⟨-2, by decide⟩ : IntNonzero) = ⟨-(2 : ℤ), by decide⟩ from rfl,
      ex1Weights_neg d ⟨2, by decide⟩]
    ring
  · rw [betaStarTerm_apply, betaStarTerm_apply,
      betaStarStarTerm_lt_negOne PStar (ex1Weights d) t (by dsimp; omega),
      betaStarStarTerm_gt_posOne PStar (ex1Weights d) t hjgt]
    change PStar.lam t (-j.1) + PStar.mu t (-j.1 + 1) -
        (ex1Weights d ⟨-j.1 + 1, by omega⟩ / ex1Weights d ⟨-j.1, by omega⟩) *
          PStar.lam t (-j.1 + 1) -
        (ex1Weights d ⟨-j.1 - 1, by omega⟩ / ex1Weights d ⟨-j.1, by omega⟩) *
          PStar.mu t (-j.1) =
      PStar.lam t (j.1 - 1) + PStar.mu t j.1 -
        (ex1Weights d ⟨j.1 + 1, by omega⟩ / ex1Weights d j) * PStar.lam t j.1 -
        (ex1Weights d ⟨j.1 - 1, by omega⟩ / ex1Weights d j) * PStar.mu t (j.1 - 1)
    have hl1 : PStar.lam t (-j.1) = PStar.mu t j.1 := hsym_lam j.1
    have hm1 : PStar.mu t (-j.1 + 1) = PStar.lam t (j.1 - 1) := by
      have heq : -j.1 + 1 = -(j.1 - 1) := by ring
      rw [heq]; exact hsym_mu (j.1 - 1)
    have hl2 : PStar.lam t (-j.1 + 1) = PStar.mu t (j.1 - 1) := by
      have heq : -j.1 + 1 = -(j.1 - 1) := by ring
      rw [heq]; exact hsym_lam (j.1 - 1)
    have hm2 : PStar.mu t (-j.1) = PStar.lam t j.1 := hsym_mu j.1
    have hw1 : ex1Weights d ⟨-j.1 + 1, by omega⟩ = ex1Weights d ⟨j.1 - 1, by omega⟩ := by
      have heq : (⟨-j.1 + 1, by omega⟩ : IntNonzero) =
          ⟨-(j.1 - 1), Int.neg_ne_zero.mpr (by omega)⟩ := Subtype.ext (by dsimp; ring)
      rw [heq]; exact ex1Weights_neg d ⟨j.1 - 1, by omega⟩
    have hw2 : ex1Weights d ⟨-j.1, by omega⟩ = ex1Weights d j :=
      ex1Weights_neg d j
    have hw3 : ex1Weights d ⟨-j.1 - 1, by omega⟩ = ex1Weights d ⟨j.1 + 1, by omega⟩ := by
      have heq : (⟨-j.1 - 1, by omega⟩ : IntNonzero) =
          ⟨-(j.1 + 1), Int.neg_ne_zero.mpr (by omega)⟩ := Subtype.ext (by dsimp; ring)
      rw [heq]; exact ex1Weights_neg d ⟨j.1 + 1, by omega⟩
    rw [hl1, hm1, hl2, hm2, hw1, hw2, hw3]
    ring

/-- **Truncated exponent bound (`srzk_2021_10_15.tex:1369`)**: for `N = 150` (`N₁ = -150`,
`N₂ = 150`) and `d* = 4/3`, `1 / 3 ≤ betaStar ex1BDP (ex1Weights (4 / 3)) (-150) 150 t` for all
`t ≥ 0` (`β* = 1/3`, `M* = 1`). -/
theorem ex1_trunc_betaStar_ge {t : ℝ} (_ht : 0 ≤ t) :
    1 / 3 ≤ betaStar ex1BDP (ex1Weights (4 / 3)) (-150) 150 t := by
  refine le_betaStar ex1BDP (ex1Weights (4 / 3)) (by decide) (by decide) t fun k ↦ ?_
  have hsin_lo : -1 ≤ Real.sin (2 * Real.pi * t) := Real.neg_one_le_sin _
  have hsin_hi : Real.sin (2 * Real.pi * t) ≤ 1 := Real.sin_le_one _
  have hd0 : (4 / 3 : ℝ) ≠ 0 := by norm_num
  suffices hpos : ∀ j : TruncIndex (-150) 150, 0 < j.1.1 →
      1 / 3 ≤ betaStarTerm ex1BDP (ex1Weights (4 / 3)) (-150) 150 t j.1 by
    rcases lt_or_gt_of_ne k.1.2 with hkneg | hkpos
    · have hk_icc := k.2
      rw [Set.mem_Icc] at hk_icc
      let mk : TruncIndex (-150) 150 :=
        ⟨⟨-k.1.1, Int.neg_ne_zero.mpr k.1.2⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
      have hsym := ex1BDP_trunc_betaStarTerm_neg (4 / 3) 150 t mk.1
      have hkeq : (⟨-mk.1.1, Int.neg_ne_zero.mpr mk.1.2⟩ : IntNonzero) = k.1 :=
        Subtype.ext (by dsimp [mk]; omega)
      rw [hkeq] at hsym
      exact (hpos mk (by dsimp [mk]; omega)).trans_eq hsym.symm
    · exact hpos k hkpos
  intro j hj
  have hj_icc := j.2
  rw [Set.mem_Icc] at hj_icc
  rw [betaStarTerm_apply]
  rcases eq_or_lt_of_le (show 1 ≤ j.1.1 by omega) with hj1 | hjgt
  · have hjeq : j.1 = posOne := Subtype.ext (hj1.symm.trans posOne_val.symm)
    rw [hjeq, betaStarStarTerm_posOne, truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
      ite_eq_left (by decide : (-150 : ℤ) ≤ 0 ∧ (0 : ℤ) < 150),
      ite_eq_left (by decide : (-150 : ℤ) < 1 ∧ (1 : ℤ) ≤ 150),
      ite_eq_left (by decide : (-150 : ℤ) ≤ 1 ∧ (1 : ℤ) < 150),
      ite_eq_left (by decide : (-150 : ℤ) < 0 ∧ (0 : ℤ) ≤ 150),
      ex1BDP_lam, ex1BDP_mu, ex1BDP_lam, ex1BDP_mu,
      ex1Weights_posOne, ex1Weights_negOne, ex1Weights_apply]
    norm_num
    linarith
  · rw [betaStarStarTerm_gt_posOne _ _ _ hjgt,
      ex1Weights_ratio_pos_up hd0 hj, ex1Weights_ratio_pos_down hd0 hjgt,
      truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
      ite_eq_left (by omega : (-150 : ℤ) ≤ j.1.1 - 1 ∧ j.1.1 - 1 < 150),
      ite_eq_left (by omega : (-150 : ℤ) < j.1.1 ∧ j.1.1 ≤ 150),
      ex1BDP_lam, ite_eq_right (by omega : ¬ j.1.1 - 1 < 0),
      ex1BDP_mu, ite_eq_left hj]
    have hmin1 : min (j.1.1 : ℝ) 2 = 2 := by
      have : (2 : ℝ) ≤ (j.1.1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ j.1.1)
      exact min_eq_right this
    have hmin2_ge : (1 : ℝ) ≤ min (((j.1.1 - 1 : ℤ) : ℝ)) 2 := by
      have : (1 : ℝ) ≤ ((j.1.1 - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.1.1 - 1)
      exact le_min this (by norm_num)
    have hmin2_le : min (((j.1.1 - 1 : ℤ) : ℝ)) 2 ≤ 2 := min_le_right _ 2
    by_cases hright : j.1.1 < 150
    · rw [ite_eq_left (by omega : (-150 : ℤ) ≤ j.1.1 ∧ j.1.1 < 150),
        ite_eq_left (by omega : (-150 : ℤ) < j.1.1 - 1 ∧ j.1.1 - 1 ≤ 150),
        ex1BDP_lam, ite_eq_right (by omega : ¬ j.1.1 < 0),
        ex1BDP_mu, ite_eq_left (by omega : 0 < j.1.1 - 1), hmin1]
      linarith
    · rw [ite_eq_right (by omega : ¬ ((-150 : ℤ) ≤ j.1.1 ∧ j.1.1 < 150)),
        ite_eq_left (by omega : (-150 : ℤ) < j.1.1 - 1 ∧ j.1.1 - 1 ≤ 150),
        ex1BDP_mu, ite_eq_left (by omega : 0 < j.1.1 - 1), hmin1]
      linarith

private lemma ex1_trunc_betaStar_continuous :
    Continuous (betaStar ex1BDP (ex1Weights (4 / 3)) (-150) 150) := by
  let S : Finset IntNonzero := (Finset.Icc (-150 : ℤ) 150).subtype (· ≠ 0)
  have hS : S.Nonempty :=
    ⟨posOne, Finset.mem_subtype.mpr (Finset.mem_Icc.mpr (by rw [posOne_val]; decide))⟩
  have hbeta_eq : ∀ τ : ℝ, betaStar ex1BDP (ex1Weights (4 / 3)) (-150) 150 τ =
      S.inf' hS (fun k ↦ betaStarTerm ex1BDP (ex1Weights (4 / 3)) (-150) 150 τ k) := fun τ ↦ by
    refine le_antisymm ?_ (le_betaStar ex1BDP (ex1Weights (4 / 3)) (by decide) (by decide) τ
      fun k ↦ Finset.inf'_le _ (Finset.mem_subtype.mpr (Finset.mem_Icc.mpr k.2)))
    refine Finset.le_inf' hS _ fun k hk ↦ ?_
    exact betaStar_le ex1BDP (ex1Weights (4 / 3)) (-150) 150 τ
      ⟨k, Finset.mem_Icc.mp (Finset.mem_subtype.mp hk)⟩
  have hterm_cont : ∀ k : IntNonzero,
      Continuous (fun τ ↦ betaStarTerm ex1BDP (ex1Weights (4 / 3)) (-150) 150 τ k) := by
    have hlam_c : ∀ i : ℤ, Continuous (fun τ ↦ (truncBDP ex1BDP (-150) 150).lam τ i) :=
      fun i ↦ by
        simp_rw [truncBDP_lam]
        by_cases hi : (-150 : ℤ) ≤ i ∧ i < 150
        · simp only [ite_eq_left hi, ex1BDP_lam]
          by_cases hneg : i < 0
          · simp only [ite_eq_left hneg]; exact continuous_const
          · simp only [ite_eq_right hneg]; fun_prop
        · simp only [ite_eq_right hi]; exact continuous_const
    have hmu_c : ∀ i : ℤ, Continuous (fun τ ↦ (truncBDP ex1BDP (-150) 150).mu τ i) :=
      fun i ↦ by
        simp_rw [truncBDP_mu]
        by_cases hi : (-150 : ℤ) < i ∧ i ≤ 150
        · simp only [ite_eq_left hi, ex1BDP_mu]
          by_cases hpos : 0 < i
          · simp only [ite_eq_left hpos]; exact continuous_const
          · simp only [ite_eq_right hpos]; fun_prop
        · simp only [ite_eq_right hi]; exact continuous_const
    intro k
    simp only [betaStarTerm_def, betaStarStarTerm_def]
    by_cases hk : k.1 < 0
    · simp only [ite_eq_left hk]
      exact (((hlam_c k.1).add (hmu_c (k.1 + 1))).sub
        (continuous_const.mul (hlam_c (k.1 + 1)))).sub
        (continuous_const.mul (hmu_c k.1))
    · simp only [ite_eq_right hk]
      exact (((hlam_c (k.1 - 1)).add (hmu_c k.1)).sub
        (continuous_const.mul (hlam_c k.1))).sub
        (continuous_const.mul (hmu_c (k.1 - 1)))
  have hinf_cont : ∀ (T : Finset IntNonzero) (hT : T.Nonempty),
      Continuous (fun τ ↦ T.inf' hT
        (fun k ↦ betaStarTerm ex1BDP (ex1Weights (4 / 3)) (-150) 150 τ k)) := by
    intro T hT
    refine Finset.Nonempty.cons_induction (fun k ↦ ?_) (fun k T hkT hT ih ↦ ?_) hT
    · simpa only [Finset.inf'_singleton] using hterm_cont k
    · have heq : (fun τ ↦ (Finset.cons k T hkT).inf' ⟨k, Finset.mem_cons_self _ _⟩
          (fun j ↦ betaStarTerm ex1BDP (ex1Weights (4 / 3)) (-150) 150 τ j)) =
          (fun τ ↦ min (betaStarTerm ex1BDP (ex1Weights (4 / 3)) (-150) 150 τ k)
            (T.inf' hT (fun j ↦ betaStarTerm ex1BDP (ex1Weights (4 / 3)) (-150) 150 τ j))) := by
        funext τ; exact Finset.inf'_cons hT _
      rw [heq]
      exact (hterm_cont k).min ih
  exact (hinf_cont S hS).congr fun τ ↦ (hbeta_eq τ).symm

/-- Exponential propagator bound (`M* = 1, β* = 1 / 3`) for `truncBDP ex1BDP (-150) 150`
with `d* = 4 / 3`. -/
theorem ex1_trunc_betaStar_exp_le :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      Real.exp (-∫ τ in s..t, betaStar ex1BDP (ex1Weights (4 / 3)) (-150) 150 τ) ≤
        1 * Real.exp (-(1 / 3) * (t - s)) := by
  intro s t hs hst
  rw [one_mul, Real.exp_le_exp,
    show -(1 / 3 : ℝ) * (t - s) = -((1 / 3 : ℝ) * (t - s)) by ring, neg_le_neg_iff]
  have hint : ∫ τ in s..t, (1 / 3 : ℝ) ≤
      ∫ τ in s..t, betaStar ex1BDP (ex1Weights (4 / 3)) (-150) 150 τ :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const
      (ex1_trunc_betaStar_continuous.intervalIntegrable s t)
      fun τ hτ ↦ ex1_trunc_betaStar_ge (hs.trans hτ.1)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] using hint

private lemma ex1_dStar_sum_neg :
    (∑ j ∈ Finset.Icc (-150 : ℤ) (-1),
      if hj : j = 0 then 0 else ex1Weights (4 / 3) ⟨j, hj⟩) =
      3 * ((4 / 3 : ℝ) ^ 150 - 1) := by
  have h := sum_Icc_neg_ex1Weights (d := (4 / 3 : ℝ)) (by norm_num) 150
  push_cast at h
  rw [h]
  ring

private lemma ex1_dStar_sum_pos :
    (∑ j ∈ Finset.Icc (1 : ℤ) 150,
      if hj : j = 0 then 0 else ex1Weights (4 / 3) ⟨j, hj⟩) =
      3 * ((4 / 3 : ℝ) ^ 150 - 1) := by
  have h := sum_Icc_pos_ex1Weights (d := (4 / 3 : ℝ)) (by norm_num) 150
  push_cast at h
  rw [h]
  ring

private lemma ex1_dStar_sum_ge :
    (299 / 100 : ℝ) * (4 / 3 : ℝ) ^ 150 ≤ 3 * ((4 / 3 : ℝ) ^ 150 - 1) := by
  have h20 : (300 : ℝ) ≤ (4 / 3 : ℝ) ^ 20 := by norm_num
  have h130 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ 130 := one_le_pow₀ (by norm_num)
  have h150 : (300 : ℝ) ≤ (4 / 3 : ℝ) ^ 150 := by
    calc (300 : ℝ) = 300 * 1 := by ring
      _ ≤ (4 / 3 : ℝ) ^ 20 * (4 / 3 : ℝ) ^ 130 := mul_le_mul h20 h130 zero_le_one (by positivity)
      _ = (4 / 3 : ℝ) ^ 150 := by rw [← pow_add]
  linarith

private lemma ex1_six_sevenths_pow_150_le :
    ((8 / 7 : ℝ) ^ 150) / ((4 / 3 : ℝ) ^ 150) ≤ (981 / 100000 : ℝ) ^ 5 := by
  have h30 : (6 / 7 : ℝ) ^ 30 ≤ 981 / 100000 := by norm_num
  have h150 : (6 / 7 : ℝ) ^ 150 ≤ (981 / 100000 : ℝ) ^ 5 := by
    rw [show (150 : ℕ) = 30 * 5 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h30 5
  calc ((8 / 7 : ℝ) ^ 150) / ((4 / 3 : ℝ) ^ 150)
      = ((8 / 7 : ℝ) / (4 / 3 : ℝ)) ^ 150 := (div_pow _ _ _).symm
    _ = (6 / 7 : ℝ) ^ 150 := by norm_num
    _ ≤ (981 / 100000 : ℝ) ^ 5 := h150

private lemma ex1_sharp_bracket_le :
    (ex1Weights (8 / 7) ⟨-150 - 1, by omega⟩ * ex1BDP.muBar (-150) /
        (∑ j ∈ Finset.Icc (-150 : ℤ) (-1),
          if hj : j = 0 then 0 else ex1Weights (4 / 3) ⟨j, hj⟩) +
      ex1Weights (8 / 7) ⟨150 + 1, by omega⟩ * ex1BDP.lamBar 150 /
        (∑ j ∈ Finset.Icc (1 : ℤ) 150,
          if hj : j = 0 then 0 else ex1Weights (4 / 3) ⟨j, hj⟩)) ≤
      (400 / 299 : ℝ) * (981 / 100000 : ℝ) ^ 5 := by
  rw [ex1_dStar_sum_neg, ex1_dStar_sum_pos, ex1BDP_muBar, ex1BDP_lamBar,
    ite_eq_right (by decide : ¬ (0 : ℤ) < -150),
    ite_eq_right (by decide : ¬ (150 : ℤ) < 0),
    ex1Weights_apply, ex1Weights_apply,
    show ((-150 - 1 : ℤ).natAbs - 1) = 150 by decide,
    show ((150 + 1 : ℤ).natAbs - 1) = 150 by decide]
  have hden_pos : 0 < (299 / 100 : ℝ) * (4 / 3 : ℝ) ^ 150 := by positivity
  have hdiv : ((8 / 7 : ℝ) ^ 150 * 2) / (3 * ((4 / 3 : ℝ) ^ 150 - 1)) ≤
      ((8 / 7 : ℝ) ^ 150 * 2) / ((299 / 100 : ℝ) * (4 / 3 : ℝ) ^ 150) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos ex1_dStar_sum_ge
  have hsum : ((8 / 7 : ℝ) ^ 150 * 2) / (3 * ((4 / 3 : ℝ) ^ 150 - 1)) +
      ((8 / 7 : ℝ) ^ 150 * 2) / (3 * ((4 / 3 : ℝ) ^ 150 - 1)) ≤
      (400 / 299 : ℝ) * (((8 / 7 : ℝ) ^ 150) / ((4 / 3 : ℝ) ^ 150)) := by
    calc ((8 / 7 : ℝ) ^ 150 * 2) / (3 * ((4 / 3 : ℝ) ^ 150 - 1)) +
          ((8 / 7 : ℝ) ^ 150 * 2) / (3 * ((4 / 3 : ℝ) ^ 150 - 1))
        ≤ ((8 / 7 : ℝ) ^ 150 * 2) / ((299 / 100 : ℝ) * (4 / 3 : ℝ) ^ 150) +
          ((8 / 7 : ℝ) ^ 150 * 2) / ((299 / 100 : ℝ) * (4 / 3 : ℝ) ^ 150) :=
            add_le_add hdiv hdiv
      _ = (400 / 299 : ℝ) * (((8 / 7 : ℝ) ^ 150) / ((4 / 3 : ℝ) ^ 150)) := by ring
  exact hsum.trans (mul_le_mul_of_nonneg_left ex1_six_sevenths_pow_150_le (by norm_num))

private lemma ex1_sharp_prefactor_eq :
    (1 : ℝ) * 1 * (ex1Weights (4 / 3) negOne * ex1BDP.muBar 0 +
        ex1Weights (4 / 3) posOne * ex1BDP.lamBar 0) / ((1 / 3 : ℝ) * (13 / 28)) =
      336 / 13 := by
  rw [ex1Weights_negOne, ex1Weights_posOne, ex1BDP_muBar, ex1BDP_lamBar,
    ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
  norm_num

/-- **Weighted difference bound (`srzk_2021_10_15.tex:1370`)**: for `N = 150`, `d = 8/7`, and
`d* = 4/3`, `‖D(z(t) - z*(t))‖₁ ≤ 2e-8` for all `t ≥ 0`. -/
theorem ex1_trunc_weighted_diff_le {t : ℝ} (ht : 0 ≤ t) :
    let p := bdpProb ex1BDP (lp.single 1 0 1) t
    let pStar := bdpProb (truncBDP ex1BDP (-150) 150) (lp.single 1 0 1) t
    ∑' k : IntNonzero, |weightedTailSum (ex1Weights (8 / 7)) (reducedVecCLM (p - pStar)) k| ≤
      2e-8 := by
  have hbd := weighted_trunc_diff_norm_le ex1BDP (N₁ := -150) (N₂ := 150) (by decide) (by decide)
    (ex1Weights (8 / 7)) (ex1Weights_pos (by norm_num))
    ⟨1, zero_lt_one, ex1Weights_ge_one (by norm_num)⟩
    ex1_betaStarStar_bddBelow ex1_betaStarStar_intervalIntegrable
    one_pos (by norm_num : (0 : ℝ) < 13 / 28) ex1_betaStarStar_exp_le
    (ex1Weights (4 / 3)) (ex1Weights_pos (by norm_num))
    one_pos (by norm_num : (0 : ℝ) < 1 / 3) ex1_trunc_betaStar_exp_le ht
  rw [weightPrefixSum_neg (ex1Weights (4 / 3)) (k := ⟨-150, by decide⟩) (by decide),
    weightPrefixSum_pos (ex1Weights (4 / 3)) (k := ⟨150, by decide⟩) (by decide)] at hbd
  dsimp only at hbd ⊢
  rw [ex1_sharp_prefactor_eq] at hbd
  refine hbd.trans ?_
  calc (336 / 13 : ℝ) * _
      ≤ (336 / 13 : ℝ) * ((400 / 299 : ℝ) * (981 / 100000 : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left ex1_sharp_bracket_le (by norm_num)
    _ ≤ 2e-8 := by norm_num

/-- **Probability truncation bound (`srzk_2021_10_15.tex:1373`)**: for `N = 150`, `d = 8/7`, and
`d* = 4/3`, `‖p(t) - p*(t)‖₁ ≤ 2e-8` for all `t ≥ 0` via `theorem2_sharp`. -/
theorem ex1_trunc_prob_bound {t : ℝ} (ht : 0 ≤ t) :
    ‖bdpProb ex1BDP (lp.single 1 0 1) t -
        bdpProb (truncBDP ex1BDP (-150) 150) (lp.single 1 0 1) t‖ ≤
      2e-8 := by
  have hbd := theorem2_sharp ex1BDP (N₁ := -150) (N₂ := 150) (by decide) (by decide)
    (ex1Weights (8 / 7)) (ex1Weights_pos (by norm_num)) zero_lt_one
    (ex1Weights_ge_one (by norm_num))
    ex1_betaStarStar_bddBelow ex1_betaStarStar_intervalIntegrable
    one_pos (by norm_num : (0 : ℝ) < 13 / 28) ex1_betaStarStar_exp_le
    (ex1Weights (4 / 3)) (ex1Weights_pos (by norm_num))
    one_pos (by norm_num : (0 : ℝ) < 1 / 3) ex1_trunc_betaStar_exp_le ht
  have hpref : 2 * 1 * 1 * (ex1Weights (4 / 3) negOne * ex1BDP.muBar 0 +
        ex1Weights (4 / 3) posOne * ex1BDP.lamBar 0) /
      (1 * (1 / 3 : ℝ) * (13 / 28)) = 672 / 13 := by
    rw [ex1Weights_negOne, ex1Weights_posOne, ex1BDP_muBar, ex1BDP_lamBar,
      ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
    norm_num
  dsimp only at hbd ⊢
  rw [hpref] at hbd
  refine hbd.trans ?_
  calc (672 / 13 : ℝ) * _
      ≤ (672 / 13 : ℝ) * ((400 / 299 : ℝ) * (981 / 100000 : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left ex1_sharp_bracket_le (by norm_num)
    _ ≤ 2e-8 := by norm_num

private lemma ex1_mean_weight_ratio_le_six :
    ∀ j : IntNonzero, (2 * |(j.1 : ℝ)| - 1) / ex1Weights (8 / 7) j ≤ 6 := by
  have hge8_le : ∀ n : ℕ, 8 ≤ n →
      (2 * (n : ℝ) - 1) / (8 / 7 : ℝ) ^ (n - 1) ≤
        (2 * ((8 : ℕ) : ℝ) - 1) / (8 / 7 : ℝ) ^ (8 - 1) := by
    intro n hn8
    induction n, hn8 using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine le_trans ?_ ih
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
      have hpow : (0 : ℝ) < (8 / 7 : ℝ) ^ (m - 1) := pow_pos (by norm_num) _
      have hm8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hrat : (2 * ((m + 1 : ℕ) : ℝ) - 1) / (8 / 7 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
        push_cast
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8 / 7)]
        linarith
      rw [← div_div]
      exact div_le_div_of_nonneg_right hrat hpow.le
  have hnat : ∀ n : ℕ, 1 ≤ n → (2 * (n : ℝ) - 1) / (8 / 7 : ℝ) ^ (n - 1) ≤ 6 := by
    intro n hn
    by_cases hn8 : n ≤ 8
    · interval_cases n <;> norm_num
    · have h8 : (2 * ((8 : ℕ) : ℝ) - 1) / (8 / 7 : ℝ) ^ (8 - 1) ≤ 6 := by norm_num
      exact (hge8_le n (by omega)).trans h8
  intro j
  have habs : |(j.1 : ℝ)| = (j.1.natAbs : ℝ) := by
    rcases Int.natAbs_eq j.1 with hj | hj
    · conv_lhs => rw [hj]
      simp
    · conv_lhs => rw [hj]
      simp
  rw [ex1Weights_apply, habs]
  exact hnat j.1.natAbs (Int.natAbs_pos.mpr j.2)

/-- **Mean truncation bound (`srzk_2021_10_15.tex:1378`)**: for `N = 150`, `d = 8/7`, and
`d* = 4/3`, the mean truncation error series converges and satisfies
`∑' k ≠ 0, |k| |p_k(t) - p*_k(t)| ≤ 2e-8` for all `t ≥ 0` (via `mean_truncation_bound` with
uniform weight constant `C = 6`). -/
theorem ex1_trunc_mean_bound {t : ℝ} (ht : 0 ≤ t) :
    let p := bdpProb ex1BDP (lp.single 1 0 1) t
    let pStar := bdpProb (truncBDP ex1BDP (-150) 150) (lp.single 1 0 1) t
    Summable (fun k : IntNonzero ↦ |(k.1 : ℝ)| * |p k.1 - pStar k.1|) ∧
      ∑' k : IntNonzero, |(k.1 : ℝ)| * |p k.1 - pStar k.1| ≤ 2e-8 := by
  have hbd := mean_truncation_bound ex1BDP (N₁ := -150) (N₂ := 150) (by decide) (by decide)
    (ex1Weights (8 / 7)) (ex1Weights_pos (by norm_num)) (C := 6) ex1_mean_weight_ratio_le_six
    ex1_betaStarStar_bddBelow ex1_betaStarStar_intervalIntegrable
    one_pos (by norm_num : (0 : ℝ) < 13 / 28) ex1_betaStarStar_exp_le
    (ex1Weights (4 / 3)) (ex1Weights_pos (by norm_num))
    one_pos (by norm_num : (0 : ℝ) < 1 / 3) ex1_trunc_betaStar_exp_le ht
  refine ⟨hbd.1, hbd.2.trans ?_⟩
  rw [ex1_sharp_prefactor_eq]
  calc 6 * (336 / 13 : ℝ) * _
      ≤ 6 * (336 / 13 : ℝ) * ((400 / 299 : ℝ) * (981 / 100000 : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left ex1_sharp_bracket_le (by norm_num)
    _ ≤ 2e-8 := by norm_num

/-- **Discrepancy check (`srzk_2021_10_15.tex:1025-1030, 1176, 1370-1373`)**: without the exact
$D^*$ cancellation of `theorem2_sharp`, both the unsimplified L1176 bound (with factor `2`) and
the unsimplified `\eqref{teor2}` bound (with factor `4 / d₀`) on `ex1BDP` at `N = 150`,
`d = 8/7`, `d* = 4/3`, `M = M* = 1`, `β** = 13/28`, `β* = 1/3` evaluate strictly above `2e-8`.
-/
theorem ex1_loose_theor2_gt_two_e_neg_eight :
    let d := ex1Weights (8 / 7)
    let dStar := ex1Weights (4 / 3)
    let d₀ := min (d negOne) (d posOne)
    let bracket :=
      (∑ j ∈ Finset.Icc (-150 - 1 : ℤ) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩) *
          ex1BDP.muBar (-150) /
        (∑ j ∈ Finset.Icc (-150 : ℤ) (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩) +
      (∑ j ∈ Finset.Icc (1 : ℤ) (150 + 1), if hj : j = 0 then 0 else d ⟨j, hj⟩) *
          ex1BDP.lamBar 150 /
        (∑ j ∈ Finset.Icc (1 : ℤ) 150, if hj : j = 0 then 0 else dStar ⟨j, hj⟩)
    let rhsL1176 :=
      (2 * 1 * 1 * (dStar negOne * ex1BDP.muBar 0 + dStar posOne * ex1BDP.lamBar 0) /
        ((1 / 3 : ℝ) * (13 / 28))) * bracket
    let rhsTeor2 :=
      (4 * 1 * 1 * (dStar negOne * ex1BDP.muBar 0 + dStar posOne * ex1BDP.lamBar 0) /
        (d₀ * (1 / 3 : ℝ) * (13 / 28))) * bracket
    2e-8 < rhsL1176 ∧ 2e-8 < rhsTeor2 := by
  intro d dStar d₀ bracket rhsL1176 rhsTeor2
  have hd₀ : d₀ = 1 := by
    dsimp only [d₀, d]
    rw [ex1Weights_negOne, ex1Weights_posOne, min_self]
  have hsum_d_neg :
      (∑ j ∈ Finset.Icc (-150 - 1 : ℤ) (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩) =
        8 * (8 / 7 : ℝ) ^ 150 - 7 := by
    have h := sum_Icc_neg_ex1Weights (d := (8 / 7 : ℝ)) (by norm_num) 151
    push_cast at h
    rw [show (-150 - 1 : ℤ) = -(151 : ℤ) by decide, h, pow_succ]
    ring
  have hsum_d_pos :
      (∑ j ∈ Finset.Icc (1 : ℤ) (150 + 1), if hj : j = 0 then 0 else d ⟨j, hj⟩) =
        8 * (8 / 7 : ℝ) ^ 150 - 7 := by
    have h := sum_Icc_pos_ex1Weights (d := (8 / 7 : ℝ)) (by norm_num) 151
    push_cast at h
    rw [show (150 + 1 : ℤ) = (151 : ℤ) by decide, h, pow_succ]
    ring
  have h87_150 : (7 : ℝ) ≤ (8 / 7 : ℝ) ^ 150 := by
    have h15 : (7 : ℝ) ≤ (8 / 7 : ℝ) ^ 15 := by norm_num
    have h135 : (1 : ℝ) ≤ (8 / 7 : ℝ) ^ 135 := one_le_pow₀ (by norm_num)
    calc (7 : ℝ) = 7 * 1 := by ring
      _ ≤ (8 / 7 : ℝ) ^ 15 * (8 / 7 : ℝ) ^ 135 := mul_le_mul h15 h135 zero_le_one (by positivity)
      _ = (8 / 7 : ℝ) ^ 150 := by rw [← pow_add]
  have hsum_d_ge : 7 * (8 / 7 : ℝ) ^ 150 ≤ 8 * (8 / 7 : ℝ) ^ 150 - 7 := by linarith
  have hds_lt : 3 * ((4 / 3 : ℝ) ^ 150 - 1) ≤ 3 * (4 / 3 : ℝ) ^ 150 := by linarith
  have hds_pos : 0 < 3 * ((4 / 3 : ℝ) ^ 150 - 1) := by
    have : (1 : ℝ) < (4 / 3 : ℝ) ^ 150 := one_lt_pow₀ (by norm_num) (by decide)
    linarith
  have hbracket_ge : (28 / 3 : ℝ) * (((8 / 7 : ℝ) ^ 150) / ((4 / 3 : ℝ) ^ 150)) ≤ bracket := by
    dsimp only [bracket, dStar]
    rw [hsum_d_neg, hsum_d_pos, ex1_dStar_sum_neg, ex1_dStar_sum_pos,
      ex1BDP_muBar, ex1BDP_lamBar,
      ite_eq_right (by decide : ¬ (0 : ℤ) < -150),
      ite_eq_right (by decide : ¬ (150 : ℤ) < 0)]
    have hnum_le : 7 * (8 / 7 : ℝ) ^ 150 * 2 ≤ (8 * (8 / 7 : ℝ) ^ 150 - 7) * 2 := by linarith
    have hq : 7 * (8 / 7 : ℝ) ^ 150 * 2 / (3 * (4 / 3 : ℝ) ^ 150) ≤
        (8 * (8 / 7 : ℝ) ^ 150 - 7) * 2 / (3 * ((4 / 3 : ℝ) ^ 150 - 1)) :=
      div_le_div₀ (by positivity) hnum_le hds_pos hds_lt
    calc (28 / 3 : ℝ) * (((8 / 7 : ℝ) ^ 150) / ((4 / 3 : ℝ) ^ 150))
        = 7 * (8 / 7 : ℝ) ^ 150 * 2 / (3 * (4 / 3 : ℝ) ^ 150) +
          7 * (8 / 7 : ℝ) ^ 150 * 2 / (3 * (4 / 3 : ℝ) ^ 150) := by ring
      _ ≤ _ := add_le_add hq hq
  have h67_150 : (1 / 50 : ℝ) ^ 6 ≤ ((8 / 7 : ℝ) ^ 150) / ((4 / 3 : ℝ) ^ 150) := by
    have h25 : (1 / 50 : ℝ) ≤ (6 / 7 : ℝ) ^ 25 := by norm_num
    calc (1 / 50 : ℝ) ^ 6 ≤ ((6 / 7 : ℝ) ^ 25) ^ 6 := pow_le_pow_left₀ (by positivity) h25 6
      _ = (6 / 7 : ℝ) ^ 150 := by rw [← pow_mul]
      _ = ((8 / 7 : ℝ) ^ 150) / ((4 / 3 : ℝ) ^ 150) := by rw [← div_pow]; norm_num
  have hpref1 : 2 * 1 * 1 * (dStar negOne * ex1BDP.muBar 0 +
        dStar posOne * ex1BDP.lamBar 0) / ((1 / 3 : ℝ) * (13 / 28)) = 672 / 13 := by
    dsimp only [dStar]
    rw [ex1Weights_negOne, ex1Weights_posOne, ex1BDP_muBar, ex1BDP_lamBar,
      ite_eq_right (by decide : ¬ (0 : ℤ) < 0)]
    norm_num
  have h1176 : 2e-8 < rhsL1176 := by
    dsimp only [rhsL1176]
    rw [hpref1]
    have hnum : (2e-8 : ℝ) < (672 / 13 : ℝ) * ((28 / 3 : ℝ) * (1 / 50 : ℝ) ^ 6) := by norm_num
    refine hnum.trans_le (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (mul_le_mul_of_nonneg_left h67_150 (by norm_num)).trans hbracket_ge
  have hteor2 : rhsTeor2 = 2 * rhsL1176 := by
    dsimp only [rhsTeor2, rhsL1176]
    rw [hd₀]
    ring
  refine ⟨h1176, ?_⟩
  rw [hteor2]
  linarith

end ConcreteExampleOne

end Papers.arxiv_2110_02191
