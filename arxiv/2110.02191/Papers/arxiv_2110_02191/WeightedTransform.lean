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

public import Papers.arxiv_2110_02191.SemigroupTransform

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Diagonal Weighting Transform, Logarithmic-Norm Exponent $\beta^{**}(t)$, and Weighted Duhamel

Formalizes the diagonal similarity transform $(D^{**}, (D^{**})^{-1}, B^{**}(t))$, weight
exponents $\beta^{**}_k(t)$ and $\beta^{**}(t)$, Cauchy propagator $V(t, s)$, weighted Duhamel
representation and bounds, and weighted tail-sum map $D\mathbf{z}$ from Section 3 of Satin,
Razumchik, Zeifman, and Kovalev, *Upper bound on the rate of convergence and truncation bound for
non-homogeneous birth and death processes on $\mathbb{Z}$*, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_02191.diagInvOp`, `norm_diagInvOp_le`, `diagInvOp_injective`:
  bounded diagonal inverse operator $(D^{**})^{-1}$ on $\ell^1(\mathbb{Z} \setminus \{0\})$.
* `Papers.arxiv_2110_02191.betaStarStarTerm`, `betaStarStar`, `betaStarStar_le_two_delta`:
  column-sum damping exponents $\beta^{**}_k(t)$ (`\eqref{211}`) and infimum $\beta^{**}(t)$.
* `Papers.arxiv_2110_02191.weightedEntry`, `weightedOp`, `norm_weightedOp_le`,
  `logNorm_weightedOp_le`, `isStronglyIntegrableLinearOn_weightedOp`,
  `diagInvOp_comp_weightedOp`, `fullInvOp`, `fullInvOp_comp_weightedOp`, `weightedForcingVec`:
  weighted Metzler operator $B^{**}(t) = D^{**} B^*(t) (D^{**})^{-1}$, operator-norm and
  logarithmic-norm bounds, intertwining with $B^*(t)$ and $B(t)$, and weighted forcing.
* `Papers.arxiv_2110_02191.weightedProp`, `norm_weightedProp_le_exp_integral`,
  `eq_fullInvOp_weighted_duhamel`, `norm_weighted_duhamel_le`, `eq_fullInvOp_weightedProp`,
  `norm_weighted_homog_le`: Cauchy propagator $V(t, s)$, bound `\eqref{220}`, and weighted Duhamel
  bridges.
* `Papers.arxiv_2110_02191.weightPrefixSum`, `weightedTailSum`,
  `summable_weightedTailSum_of_summable_mul_prefixSum`, `memLp_weightedTailSum`,
  `norm_diff_le_two_norm_of_fullInvOp`: weighted tail-sum map $D\mathbf{z}$ and $\ell^1$
  difference bounds.

## Source correspondence

* Section 3 (`srzk_2021_10_15.tex:717-842`):
  - Diagonal inverse $(D^{**})^{-1}$: `diagInvOp`, `norm_diagInvOp_le`, `diagInvOp_injective`.
  - Exponents $\beta^{**}_k(t), \beta^{**}(t)$: `betaStarStarTerm`, `betaStarStar`,
    `betaStarStarTerm_lt_negOne`, `betaStarStarTerm_negOne`, `betaStarStarTerm_posOne`,
    `betaStarStarTerm_gt_posOne`.
  - Weighted operator $B^{**}(t)$ and intertwining: `weightedOp`, `norm_weightedOp_le`,
    `logNorm_weightedOp_le`, `diagInvOp_comp_weightedOp`, `fullInvOp_comp_weightedOp`.
  - Cauchy operator $V(t, s)$ and weighted Duhamel estimates: `weightedProp`,
    `norm_weightedProp_le_exp_integral`, `eq_fullInvOp_weighted_duhamel`,
    `norm_weighted_duhamel_le`.
  - Weighted tail sums $D\mathbf{z}$ and $\ell^1$ bridges: `weightPrefixSum`, `weightedTailSum`,
    `summable_weightedTailSum_of_summable_mul_prefixSum`, `memLp_weightedTailSum`,
    `norm_diff_le_two_norm_of_fullInvOp`.
-/

public section

namespace Papers.arxiv_2110_02191

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Diagonal inverse operator $(D^{**})^{-1}$ -/

section DiagonalInverse

private lemma diagInvEntry_summable_abs (d : IntNonzero → ℝ) (j : IntNonzero) :
    Summable fun i : IntNonzero ↦ |if i = j then (d j)⁻¹ else 0| := by
  refine summable_of_ne_finset_zero (s := ({j} : Finset IntNonzero)) fun i hi ↦ ?_
  rw [Finset.mem_singleton] at hi
  rw [ite_eq_right hi, abs_zero]

private lemma diagInvEntry_bdd (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : IntNonzero,
      ∑' i : IntNonzero, |if i = j then (d j)⁻¹ else 0| ≤ C := by
  obtain ⟨c, hc0, hc⟩ := hlo
  refine ⟨c⁻¹, inv_nonneg.mpr hc0.le, fun j ↦ ?_⟩
  rw [tsum_eq_single j (fun i hij ↦ by rw [ite_eq_right hij, abs_zero])]
  rw [ite_eq_left rfl, abs_of_pos (inv_pos.mpr (hpos j))]
  exact inv_anti₀ hc0 (hc j)

/-- Bounded diagonal inverse operator $(D^{**})^{-1}$ on $\ell^1(\mathbb{Z} \setminus \{0\})$
mapping $u_k \mapsto d_k^{-1} u_k$ for positive weights bounded away from zero. -/
noncomputable def diagInvOp (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) :
    lp (fun _ : IntNonzero ↦ ℝ) 1 →L[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  SequenceSpace.lpOneMatrixCLM (fun i j ↦ if i = j then (d j)⁻¹ else 0)
    (diagInvEntry_summable_abs d) (diagInvEntry_bdd d hpos hlo)

/-- Coordinate evaluation of `diagInvOp`. -/
@[simp, grind =]
theorem diagInvOp_apply (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k) (hlo : ∃ c > 0, ∀ k, c ≤ d k)
    (u : lp (fun _ : IntNonzero ↦ ℝ) 1) (i : IntNonzero) :
    diagInvOp d hpos hlo u i = (d i)⁻¹ * u i := by
  change SequenceSpace.lpOneMatrixCLM (fun i j ↦ if i = j then (d j)⁻¹ else 0)
    (diagInvEntry_summable_abs d) (diagInvEntry_bdd d hpos hlo) u i = _
  rw [SequenceSpace.lpOneMatrixCLM_apply, tsum_eq_single i]
  · simp
  · intro j hji; rw [ite_eq_right hji.symm, zero_mul]

/-- Function-level unfolding of `diagInvOp`. -/
theorem diagInvOp_def (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k) (hlo : ∃ c > 0, ∀ k, c ≤ d k)
    (u : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    ⇑(diagInvOp d hpos hlo u) = fun i : IntNonzero ↦ (d i)⁻¹ * u i :=
  funext (diagInvOp_apply d hpos hlo u)

/-- Action of `diagInvOp` on a standard basis vector `lp.single 1 j c`. -/
theorem diagInvOp_single (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k) (hlo : ∃ c > 0, ∀ k, c ≤ d k)
    (j : IntNonzero) (c : ℝ) :
    diagInvOp d hpos hlo (lp.single 1 j c) = lp.single 1 j ((d j)⁻¹ * c) := by
  ext i
  rw [diagInvOp_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; rfl
  · rw [mul_zero]

/-- Operator-norm bound `‖diagInvOp d hpos hlo‖ ≤ c⁻¹` whenever `0 < c ≤ d k` for all `k`. -/
theorem norm_diagInvOp_le (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k) (hlo : ∃ c > 0, ∀ k, c ≤ d k)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ k, c ≤ d k) :
    ‖diagInvOp d hpos hlo‖ ≤ c⁻¹ := by
  refine SequenceSpace.norm_lpOneMatrixCLM_le _ _ _ (inv_nonneg.mpr hc0.le) fun j ↦ ?_
  rw [tsum_eq_single j (fun i hij ↦ by rw [ite_eq_right hij, abs_zero]),
    ite_eq_left rfl, abs_of_pos (inv_pos.mpr (hpos j))]
  exact inv_anti₀ hc0 (hc j)

/-- `diagInvOp` is injective. -/
theorem diagInvOp_injective (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) :
    Function.Injective (diagInvOp d hpos hlo) := by
  intro u v huv
  ext i
  have hi := congrArg (fun w : lp (fun _ : IntNonzero ↦ ℝ) 1 ↦ w i) huv
  rw [diagInvOp_apply, diagInvOp_apply] at hi
  exact mul_left_cancel₀ (inv_ne_zero (hpos i).ne') hi

/-- Coordinate cancellation `d k * diagInvOp d hpos hlo u k = u k`. -/
theorem mul_diagInvOp_apply (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) (u : lp (fun _ : IntNonzero ↦ ℝ) 1) (k : IntNonzero) :
    d k * diagInvOp d hpos hlo u k = u k := by
  rw [diagInvOp_apply, mul_inv_cancel_left₀ (hpos k).ne']

end DiagonalInverse

/-! ### Section 2: Weight exponents $\beta^{**}_k(t)$ and $\beta^{**}(t)$ -/

section BetaStarStar

/-- Statewise weighted damping exponent $\beta^{**}_k(t)$ (`\eqref{211}`) on `IntNonzero`. -/
noncomputable def betaStarStarTerm (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ)
    (k : IntNonzero) : ℝ :=
  if k.1 < 0 then
    P.lam t k.1 + P.mu t (k.1 + 1) -
      (d (nextUp k) / d k) * P.lam t (k.1 + 1) - (d (nextDown k) / d k) * P.mu t k.1
  else
    P.lam t (k.1 - 1) + P.mu t k.1 -
      (d (nextUp k) / d k) * P.lam t k.1 - (d (nextDown k) / d k) * P.mu t (k.1 - 1)

/-- Function-level unfolding of `betaStarStarTerm`. -/
theorem betaStarStarTerm_def (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) :
    betaStarStarTerm P d t = fun k : IntNonzero ↦
      if k.1 < 0 then
        P.lam t k.1 + P.mu t (k.1 + 1) -
          (d (nextUp k) / d k) * P.lam t (k.1 + 1) - (d (nextDown k) / d k) * P.mu t k.1
      else
        P.lam t (k.1 - 1) + P.mu t k.1 -
          (d (nextUp k) / d k) * P.lam t k.1 - (d (nextDown k) / d k) * P.mu t (k.1 - 1) := by
  rfl

/-- Coordinate evaluation of `betaStarStarTerm`. -/
@[simp, grind =]
theorem betaStarStarTerm_apply (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) (k : IntNonzero) :
    betaStarStarTerm P d t k =
      if k.1 < 0 then
        P.lam t k.1 + P.mu t (k.1 + 1) -
          (d (nextUp k) / d k) * P.lam t (k.1 + 1) - (d (nextDown k) / d k) * P.mu t k.1
      else
        P.lam t (k.1 - 1) + P.mu t k.1 -
          (d (nextUp k) / d k) * P.lam t k.1 - (d (nextDown k) / d k) * P.mu t (k.1 - 1) := by
  rfl

/-- Case `k < -1` of `betaStarStarTerm` matching `\eqref{211}`. -/
theorem betaStarStarTerm_lt_negOne (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ)
    {k : IntNonzero} (hk : k.1 < -1) :
    betaStarStarTerm P d t k =
      P.lam t k.1 + P.mu t (k.1 + 1) -
        (d ⟨k.1 + 1, by omega⟩ / d k) * P.lam t (k.1 + 1) -
        (d ⟨k.1 - 1, by omega⟩ / d k) * P.mu t k.1 := by
  have hnu : nextUp k = ⟨k.1 + 1, by omega⟩ := Subtype.ext (nextUp_val_of_lt_negOne hk)
  have hnd : nextDown k = ⟨k.1 - 1, by omega⟩ := Subtype.ext (nextDown_val_of_neg (by omega))
  rw [betaStarStarTerm_apply, ite_eq_left (by omega : k.1 < 0), hnu, hnd]

/-- Case `k = -1` of `betaStarStarTerm` matching `\eqref{211}`. -/
theorem betaStarStarTerm_negOne (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) :
    betaStarStarTerm P d t negOne =
      P.lam t (-1) + P.mu t 0 -
        (d posOne / d negOne) * P.lam t 0 -
        (d ⟨-2, by decide⟩ / d negOne) * P.mu t (-1) := by
  have hlt : negOne.1 < 0 := by rw [negOne_val]; decide
  have hnd : nextDown negOne = ⟨-2, by decide⟩ :=
    Subtype.ext (by rw [nextDown_val_of_neg hlt, negOne_val]; decide)
  rw [betaStarStarTerm_apply, ite_eq_left hlt, nextUp_negOne, hnd, negOne_val]
  norm_num

/-- Case `k = 1` of `betaStarStarTerm` matching `\eqref{211}`. -/
theorem betaStarStarTerm_posOne (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) :
    betaStarStarTerm P d t posOne =
      P.lam t 0 + P.mu t 1 -
        (d ⟨2, by decide⟩ / d posOne) * P.lam t 1 -
        (d negOne / d posOne) * P.mu t 0 := by
  have hge : ¬ posOne.1 < 0 := by rw [posOne_val]; decide
  have hnu : nextUp posOne = ⟨2, by decide⟩ :=
    Subtype.ext (by rw [nextUp_val_of_pos (by rw [posOne_val]; decide), posOne_val]; decide)
  rw [betaStarStarTerm_apply, ite_eq_right hge, hnu, nextDown_posOne, posOne_val]
  norm_num

/-- Case `k > 1` of `betaStarStarTerm` matching `\eqref{211}`. -/
theorem betaStarStarTerm_gt_posOne (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ)
    {k : IntNonzero} (hk : 1 < k.1) :
    betaStarStarTerm P d t k =
      P.lam t (k.1 - 1) + P.mu t k.1 -
        (d ⟨k.1 + 1, by omega⟩ / d k) * P.lam t k.1 -
        (d ⟨k.1 - 1, by omega⟩ / d k) * P.mu t (k.1 - 1) := by
  have hnu : nextUp k = ⟨k.1 + 1, by omega⟩ := Subtype.ext (nextUp_val_of_pos (by omega))
  have hnd : nextDown k = ⟨k.1 - 1, by omega⟩ := Subtype.ext (nextDown_val_of_gt_posOne hk)
  rw [betaStarStarTerm_apply, ite_eq_right (by omega : ¬ k.1 < 0), hnu, hnd]

/-- Infimum exponent $\beta^{**}(t) = \inf_{k \in \mathbb{Z} \setminus \{0\}} \beta^{**}_k(t)$.
-/
noncomputable def betaStarStar (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) : ℝ :=
  ⨅ k : IntNonzero, betaStarStarTerm P d t k

/-- Definitional unfolding of `betaStarStar`. -/
theorem betaStarStar_def (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) :
    betaStarStar P d t = ⨅ k : IntNonzero, betaStarStarTerm P d t k := by rfl

/-- `betaStarStar P d t ≤ betaStarStarTerm P d t k` under `BddBelow`. -/
theorem betaStarStar_le (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ)
    (hbdd : BddBelow (Set.range (betaStarStarTerm P d t))) (k : IntNonzero) :
    betaStarStar P d t ≤ betaStarStarTerm P d t k :=
  ciInf_le hbdd k

/-- Lower bound on `betaStarStar P d t` from a uniform lower bound on `betaStarStarTerm`. -/
theorem le_betaStarStar (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) {c : ℝ}
    (hc : ∀ k : IntNonzero, c ≤ betaStarStarTerm P d t k) :
    c ≤ betaStarStar P d t := by
  have : Nonempty IntNonzero := nonempty_intNonzero
  exact le_ciInf hc

/-- Upper bound `betaStarStar P d t ≤ 2 * P.delta` for `0 ≤ t` and positive weights `d`. -/
theorem betaStarStar_le_two_delta (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) :
    betaStarStar P d t ≤ 2 * P.delta := by
  by_cases hbdd : BddBelow (Set.range (betaStarStarTerm P d t))
  · refine (betaStarStar_le P d t hbdd posOne).trans ?_
    rw [betaStarStarTerm_posOne]
    have h1 : 0 ≤ (d ⟨2, by decide⟩ / d posOne) * P.lam t 1 :=
      mul_nonneg (div_nonneg (hpos _).le (hpos _).le) (P.lam_nonneg ht 1)
    have h2 : 0 ≤ (d negOne / d posOne) * P.mu t 0 :=
      mul_nonneg (div_nonneg (hpos _).le (hpos _).le) (P.mu_nonneg ht 0)
    linarith [P.lam_le_delta ht 0, P.mu_le_delta ht 1]
  · rw [betaStarStar_def, Real.iInf_of_not_bddBelow hbdd]
    linarith [P.delta_nonneg]

end BetaStarStar

/-! ### Section 3: Weighted operator $B^{**}(t) = D^{**} B^*(t) (D^{**})^{-1}$ -/

section WeightedOperator

/-- Matrix entry `(d_i / d_j) * b^*_{ij}(t)` of $B^{**}(t)$ on `IntNonzero`. -/
noncomputable def weightedEntry (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ)
    (i j : IntNonzero) : ℝ :=
  (d i / d j) * transformedEntry P t i j

/-- Function-level unfolding of `weightedEntry`. -/
theorem weightedEntry_def (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) :
    weightedEntry P d t = fun i j : IntNonzero ↦ (d i / d j) * transformedEntry P t i j := by rfl

/-- Coordinate evaluation of `weightedEntry`. -/
@[simp, grind =]
theorem weightedEntry_apply (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) (i j : IntNonzero) :
    weightedEntry P d t i j = (d i / d j) * transformedEntry P t i j := by rfl

/-- **Metzler property**: off-diagonal entries of $B^{**}(t)$ are nonnegative for `0 ≤ t` and
positive `d`. -/
theorem weightedEntry_nonneg_of_ne (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) {i j : IntNonzero} (hij : i ≠ j) :
    0 ≤ weightedEntry P d t i j :=
  mul_nonneg (div_nonneg (hpos i).le (hpos j).le) (transformedEntry_nonneg_of_ne P ht hij)

/-- Every column of `weightedEntry P d t` is absolutely summable. -/
theorem weightedEntry_summable_abs (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ)
    (j : IntNonzero) :
    Summable fun i : IntNonzero ↦ |weightedEntry P d t i j| := by
  refine summable_of_ne_finset_zero
    (s := ({j, nextDown j, nextUp j} : Finset IntNonzero)) fun i hi ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  rw [weightedEntry_apply, transformedEntry_apply]
  simp [hi.1, hi.2.1, hi.2.2]

private lemma weightedEntry_self (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ)
    (hpos : ∀ k, 0 < d k) (j : IntNonzero) :
    weightedEntry P d t j j =
      if j.1 < 0 then -(P.lam t j.1 + P.mu t (j.1 + 1))
      else -(P.lam t (j.1 - 1) + P.mu t j.1) := by
  rw [weightedEntry_apply, div_self (hpos j).ne', one_mul, transformedEntry_apply]
  by_cases hj : j.1 < 0 <;> simp [hj]

private lemma weightedEntry_nextDown (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ)
    (j : IntNonzero) :
    weightedEntry P d t (nextDown j) j =
      if j.1 < 0 then (d (nextDown j) / d j) * P.mu t j.1
      else (d (nextDown j) / d j) * P.mu t (j.1 - 1) := by
  rw [weightedEntry_apply, transformedEntry_apply]
  by_cases hj : j.1 < 0 <;> simp [hj, nextDown_ne]

private lemma weightedEntry_nextUp (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ)
    (j : IntNonzero) :
    weightedEntry P d t (nextUp j) j =
      if j.1 < 0 then (d (nextUp j) / d j) * P.lam t (j.1 + 1)
      else (d (nextUp j) / d j) * P.lam t j.1 := by
  rw [weightedEntry_apply, transformedEntry_apply]
  by_cases hj : j.1 < 0 <;> simp [hj, nextUp_ne, nextUp_ne_nextDown]

/-- Column sum of `weightedEntry P d t` equals `-betaStarStarTerm P d t j`. -/
theorem tsum_weightedEntry_col (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ)
    (hpos : ∀ k, 0 < d k) (j : IntNonzero) :
    ∑' i : IntNonzero, weightedEntry P d t i j = -betaStarStarTerm P d t j := by
  rw [tsum_eq_sum (s := ({j, nextDown j, nextUp j} : Finset IntNonzero)) fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [weightedEntry_apply, transformedEntry_apply]; simp [hi.1, hi.2.1, hi.2.2]]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    weightedEntry_self P d t hpos j, weightedEntry_nextDown P d t j,
    weightedEntry_nextUp P d t j, betaStarStarTerm_apply]
  by_cases hj : j.1 < 0 <;> simp only [hj, ↓reduceIte] <;> ring

/-- Column $\ell^1$-norm bound:
`∑' i, |weightedEntry P d t i j| ≤ 4 * P.delta - betaStarStar P d t`. -/
theorem tsum_abs_weightedEntry_col (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) (hbdd : BddBelow (Set.range (betaStarStarTerm P d t)))
    (j : IntNonzero) :
    ∑' i : IntNonzero, |weightedEntry P d t i j| ≤ 4 * P.delta - betaStarStar P d t := by
  rw [tsum_eq_sum (s := ({j, nextDown j, nextUp j} : Finset IntNonzero)) fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [weightedEntry_apply, transformedEntry_apply]; simp [hi.1, hi.2.1, hi.2.2]]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  have hd_abs : |weightedEntry P d t j j| = -weightedEntry P d t j j := by
    rw [weightedEntry_self P d t hpos j]
    by_cases hj : j.1 < 0 <;> simp only [hj, ↓reduceIte, abs_neg, neg_neg]
    · exact abs_of_nonneg (add_nonneg (P.lam_nonneg ht _) (P.mu_nonneg ht _))
    · exact abs_of_nonneg (add_nonneg (P.lam_nonneg ht _) (P.mu_nonneg ht _))
  have h1_abs : |weightedEntry P d t (nextDown j) j| = weightedEntry P d t (nextDown j) j :=
    abs_of_nonneg (weightedEntry_nonneg_of_ne P d ht hpos (nextDown_ne j))
  have h2_abs : |weightedEntry P d t (nextUp j) j| = weightedEntry P d t (nextUp j) j :=
    abs_of_nonneg (weightedEntry_nonneg_of_ne P d ht hpos (nextUp_ne j))
  have hcol_sum : weightedEntry P d t j j +
      (weightedEntry P d t (nextDown j) j + weightedEntry P d t (nextUp j) j) =
      -betaStarStarTerm P d t j := by
    rw [weightedEntry_self P d t hpos j, weightedEntry_nextDown P d t j,
      weightedEntry_nextUp P d t j, betaStarStarTerm_apply]
    by_cases hj : j.1 < 0 <;> simp only [hj, ↓reduceIte] <;> ring
  have hneg_diag : -weightedEntry P d t j j ≤ 2 * P.delta := by
    rw [weightedEntry_self P d t hpos j]
    by_cases hj : j.1 < 0 <;> simp only [hj, ↓reduceIte, neg_neg]
    · linarith [P.lam_le_delta ht j.1, P.mu_le_delta ht (j.1 + 1)]
    · linarith [P.lam_le_delta ht (j.1 - 1), P.mu_le_delta ht j.1]
  have hbeta := betaStarStar_le P d t hbdd j
  rw [hd_abs, h1_abs, h2_abs]
  linarith

/-- Weighted operator $B^{**}(t) = D^{**} B^*(t) (D^{**})^{-1}$ on
$\ell^1(\mathbb{Z} \setminus \{0\})$ for `0 ≤ t`, positive `d`, and bounded-below
`betaStarStarTerm P d t` (extended by `0` otherwise). -/
noncomputable def weightedOp (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) :
    lp (fun _ : IntNonzero ↦ ℝ) 1 →L[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 := by
  classical
  exact if h : 0 ≤ t ∧ (∀ k, 0 < d k) ∧ BddBelow (Set.range (betaStarStarTerm P d t)) then
    SequenceSpace.lpOneMatrixCLM (weightedEntry P d t)
      (weightedEntry_summable_abs P d t)
      ⟨4 * P.delta - betaStarStar P d t,
        by linarith [P.delta_nonneg, betaStarStar_le_two_delta P d h.1 h.2.1],
        tsum_abs_weightedEntry_col P d h.1 h.2.1 h.2.2⟩
  else 0

private lemma weightedOp_eq_matrix (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) (hbdd : BddBelow (Set.range (betaStarStarTerm P d t))) :
    weightedOp P d t =
      SequenceSpace.lpOneMatrixCLM (weightedEntry P d t)
        (weightedEntry_summable_abs P d t)
        ⟨4 * P.delta - betaStarStar P d t,
          by linarith [P.delta_nonneg, betaStarStar_le_two_delta P d ht hpos],
          tsum_abs_weightedEntry_col P d ht hpos hbdd⟩ := by
  classical
  dsimp only [weightedOp]
  exact dite_eq_left ⟨ht, hpos, hbdd⟩

/-- `weightedOp P d t = 0` when the admissibility condition fails. -/
theorem weightedOp_eq_zero_of_not (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ}
    (hnot : ¬ (0 ≤ t ∧ (∀ k, 0 < d k) ∧ BddBelow (Set.range (betaStarStarTerm P d t)))) :
    weightedOp P d t = 0 := by
  classical
  dsimp only [weightedOp]
  exact dite_eq_right hnot

/-- `weightedOp P d t = 0` for `t < 0`. -/
@[simp]
theorem weightedOp_of_neg (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : t < 0) :
    weightedOp P d t = 0 :=
  weightedOp_eq_zero_of_not P d fun h ↦ (not_le.mpr ht) h.1

/-- Series action of `weightedOp P d t` under `0 ≤ t`, positive `d`, and `BddBelow`. -/
theorem weightedOp_apply (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) (hbdd : BddBelow (Set.range (betaStarStarTerm P d t)))
    (u : lp (fun _ : IntNonzero ↦ ℝ) 1) (i : IntNonzero) :
    weightedOp P d t u i = ∑' j : IntNonzero, weightedEntry P d t i j * u j := by
  rw [weightedOp_eq_matrix P d ht hpos hbdd, SequenceSpace.lpOneMatrixCLM_apply]

/-- Action of `weightedOp P d t` on a single-coordinate vector. -/
theorem weightedOp_single (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) (hbdd : BddBelow (Set.range (betaStarStarTerm P d t)))
    (j : IntNonzero) (c : ℝ) (i : IntNonzero) :
    weightedOp P d t (lp.single 1 j c) i = c * weightedEntry P d t i j := by
  rw [weightedOp_eq_matrix P d ht hpos hbdd]
  exact SequenceSpace.lpOneMatrixCLM_single _ _ _ j c i

/-- Vector formula for `weightedOp P d t (lp.single 1 j 1)`. -/
theorem weightedOp_single_one_eq (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) (hbdd : BddBelow (Set.range (betaStarStarTerm P d t)))
    (j : IntNonzero) :
    weightedOp P d t (lp.single 1 j 1) =
      if j.1 < 0 then
        (-(P.lam t j.1 + P.mu t (j.1 + 1))) • lp.single 1 j 1 +
          ((d (nextDown j) / d j) * P.mu t j.1) • lp.single 1 (nextDown j) 1 +
          ((d (nextUp j) / d j) * P.lam t (j.1 + 1)) • lp.single 1 (nextUp j) 1
      else
        (-(P.lam t (j.1 - 1) + P.mu t j.1)) • lp.single 1 j 1 +
          ((d (nextDown j) / d j) * P.mu t (j.1 - 1)) • lp.single 1 (nextDown j) 1 +
          ((d (nextUp j) / d j) * P.lam t j.1) • lp.single 1 (nextUp j) 1 := by
  ext i
  rw [weightedOp_single P d ht hpos hbdd j 1 i, one_mul, weightedEntry_apply,
    transformedEntry_apply]
  by_cases hj : j.1 < 0 <;>
    simp only [hj, ↓reduceIte, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  all_goals
    rcases eq_or_ne i j with rfl | hij
    · simp [div_self (hpos _).ne', ne_nextDown, ne_nextUp]
    · rcases eq_or_ne i (nextDown j) with rfl | hid
      · simp [hij, nextDown_ne_nextUp j]
      · rcases eq_or_ne i (nextUp j) with rfl | hiu
        · simp [hij, (nextDown_ne_nextUp j).symm]
        · simp [hij, hid, hiu]

/-- Operator-norm bound `‖weightedOp P d t‖ ≤ 4 * P.delta - betaStarStar P d t` (`L812`). -/
theorem norm_weightedOp_le (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) (hbdd : BddBelow (Set.range (betaStarStarTerm P d t))) :
    ‖weightedOp P d t‖ ≤ 4 * P.delta - betaStarStar P d t := by
  rw [weightedOp_eq_matrix P d ht hpos hbdd]
  exact SequenceSpace.norm_lpOneMatrixCLM_le _ _ _
    (by linarith [P.delta_nonneg, betaStarStar_le_two_delta P d ht hpos])
    (tsum_abs_weightedEntry_col P d ht hpos hbdd)

/-- Exact $\ell^1$ logarithmic norm `(weightedOp P d t).logNorm = -betaStarStar P d t`
(`L805`). -/
theorem logNorm_weightedOp_eq (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) (hbdd : BddBelow (Set.range (betaStarStarTerm P d t))) :
    (weightedOp P d t).logNorm = -betaStarStar P d t := by
  have : Nonempty IntNonzero := nonempty_intNonzero
  rw [weightedOp_eq_matrix P d ht hpos hbdd,
    SequenceSpace.lpOneMatrixCLM_logNorm_eq_ciSup_of_nonneg_offDiag _ _ _
      fun _ _ hij ↦ weightedEntry_nonneg_of_ne P d ht hpos hij]
  simp_rw [tsum_weightedEntry_col P d t hpos]
  have hbdd_neg : BddAbove (Set.range fun j : IntNonzero ↦ -betaStarStarTerm P d t j) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨-m, Set.forall_mem_range.2 fun j ↦ neg_le_neg (hm ⟨j, rfl⟩)⟩
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun j ↦ neg_le_neg (betaStarStar_le P d t hbdd j)
  · exact neg_le.mp (le_betaStarStar P d t fun j ↦ neg_le.mp (le_ciSup hbdd_neg j))

/-- Logarithmic-norm bound `(weightedOp P d t).logNorm ≤ -betaStarStar P d t` (`L805-L806`). -/
theorem logNorm_weightedOp_le (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) (hbdd : BddBelow (Set.range (betaStarStarTerm P d t))) :
    (weightedOp P d t).logNorm ≤ -betaStarStar P d t :=
  (logNorm_weightedOp_eq P d ht hpos hbdd).le

/-- Strong integrability of `weightedOp P d` on `[a, b]` (`0 ≤ a ≤ b`) with weight
`4 * P.delta - betaStarStar P d t`. -/
theorem isStronglyIntegrableLinearOn_weightedOp (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hpos : ∀ k, 0 < d k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbdd : ∀ t ∈ Icc a b, BddBelow (Set.range (betaStarStarTerm P d t)))
    (hbeta : IntervalIntegrable (betaStarStar P d) volume a b) :
    ODE.IsStronglyIntegrableLinearOn (weightedOp P d) a b
      (fun t ↦ 4 * P.delta - betaStarStar P d t) := by
  refine isStronglyIntegrableLinearOn_of_single_aestronglyMeasurable hab
    ((integrableOn_const (C := 4 * P.delta) (hs := measure_Icc_lt_top.ne)).sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hbeta))
    ?_ ?_ fun j ↦ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    linarith [P.delta_nonneg, betaStarStar_le_two_delta P d (ha.trans ht.1) hpos]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact norm_weightedOp_le P d (ha.trans ht.1) hpos (hbdd t ht)
  · have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
    let e : IntNonzero → lp (fun _ : IntNonzero ↦ ℝ) 1 := fun k ↦ lp.single 1 k 1
    by_cases hj : j.1 < 0
    · refine (((((P.aestronglyMeasurable_lam j.1).mono_set hsub).add
          ((P.aestronglyMeasurable_mu (j.1 + 1)).mono_set hsub)).neg.smul_const (e j)).add
        ((((P.aestronglyMeasurable_mu j.1).mono_set hsub).const_mul
          (d (nextDown j) / d j)).smul_const (e (nextDown j)))).add
        ((((P.aestronglyMeasurable_lam (j.1 + 1)).mono_set hsub).const_mul
          (d (nextUp j) / d j)).smul_const (e (nextUp j))) |>.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [Pi.add_apply, Pi.neg_apply, e]
      rw [weightedOp_single_one_eq P d (ha.trans ht.1) hpos (hbdd t ht) j, ite_eq_left hj]
    · refine (((((P.aestronglyMeasurable_lam (j.1 - 1)).mono_set hsub).add
          ((P.aestronglyMeasurable_mu j.1).mono_set hsub)).neg.smul_const (e j)).add
        ((((P.aestronglyMeasurable_mu (j.1 - 1)).mono_set hsub).const_mul
          (d (nextDown j) / d j)).smul_const (e (nextDown j)))).add
        ((((P.aestronglyMeasurable_lam j.1).mono_set hsub).const_mul
          (d (nextUp j) / d j)).smul_const (e (nextUp j))) |>.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [Pi.add_apply, Pi.neg_apply, e]
      rw [weightedOp_single_one_eq P d (ha.trans ht.1) hpos (hbdd t ht) j, ite_eq_right hj]

/-- **Diagonal intertwining**: `(D^{**})^{-1} ∘ B^{**}(t) = B^*(t) ∘ (D^{**})^{-1}` for
`0 ≤ t` and bounded-below `betaStarStarTerm P d t`. -/
theorem diagInvOp_comp_weightedOp (P : BilateralBDP) (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) {t : ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (Set.range (betaStarStarTerm P d t))) :
    diagInvOp d hpos hlo ∘L weightedOp P d t = transformedOp P t ∘L diagInvOp d hpos hlo := by
  refine lpOne_clm_ext_single fun j ↦ ?_
  ext i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    diagInvOp_apply, weightedOp_single P d ht hpos hbdd j 1 i, one_mul, weightedEntry_apply,
    diagInvOp_single, mul_one, transformedOp_single P ht j (d j)⁻¹ i]
  field_simp [(hpos i).ne', (hpos j).ne']

/-- Composite inverse operator $D^{-1} = (D^*)^{-1} (D^{**})^{-1}$ on
$\ell^1(\mathbb{Z} \setminus \{0\})$. -/
noncomputable def fullInvOp (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) :
    lp (fun _ : IntNonzero ↦ ℝ) 1 →L[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  semicirculantInvOp ∘L diagInvOp d hpos hlo

/-- Definitional unfolding of `fullInvOp`. -/
theorem fullInvOp_def (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k) (hlo : ∃ c > 0, ∀ k, c ≤ d k) :
    fullInvOp d hpos hlo = semicirculantInvOp ∘L diagInvOp d hpos hlo := by rfl

/-- Evaluation of `fullInvOp` as `semicirculantInvOp (diagInvOp d hpos hlo u)`. -/
@[simp, grind =]
theorem fullInvOp_apply (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k) (hlo : ∃ c > 0, ∀ k, c ≤ d k)
    (u : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    fullInvOp d hpos hlo u = semicirculantInvOp (diagInvOp d hpos hlo u) := by rfl

/-- `fullInvOp` is injective. -/
theorem fullInvOp_injective (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) :
    Function.Injective (fullInvOp d hpos hlo) :=
  semicirculantInvOp_injective.comp (diagInvOp_injective d hpos hlo)

/-- **Full similarity intertwining**: `D^{-1} ∘ B^{**}(t) = B(t) ∘ D^{-1}` for `0 ≤ t` and
bounded-below `betaStarStarTerm P d t`. -/
theorem fullInvOp_comp_weightedOp (P : BilateralBDP) (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) {t : ℝ} (ht : 0 ≤ t)
    (hbdd : BddBelow (Set.range (betaStarStarTerm P d t))) :
    fullInvOp d hpos hlo ∘L weightedOp P d t = reducedOp P t ∘L fullInvOp d hpos hlo := by
  rw [fullInvOp_def, ContinuousLinearMap.comp_assoc,
    diagInvOp_comp_weightedOp P d hpos hlo ht hbdd, ← ContinuousLinearMap.comp_assoc,
    semicirculantInvOp_comp_transformedOp P ht, ContinuousLinearMap.comp_assoc]

/-- Weighted forcing vector $D \mathbf{f}(t) = -d_{-1}\mu_0(t) e_{-1} + d_1\lambda_0(t) e_1$
for `0 ≤ t` (extended by `0` for `t < 0`). -/
noncomputable def weightedForcingVec (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) :
    lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  if 0 ≤ t then
    (-(d negOne * P.mu t 0)) • lp.single 1 negOne 1 +
      (d posOne * P.lam t 0) • lp.single 1 posOne 1
  else 0

/-- Definitional unfolding of `weightedForcingVec`. -/
theorem weightedForcingVec_def (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) :
    weightedForcingVec P d t = if 0 ≤ t then
      (-(d negOne * P.mu t 0)) • lp.single 1 negOne 1 +
        (d posOne * P.lam t 0) • lp.single 1 posOne 1
    else 0 := by rfl

/-- `weightedForcingVec P d t = 0` for `t < 0`. -/
@[simp]
theorem weightedForcingVec_of_neg (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : t < 0) :
    weightedForcingVec P d t = 0 := by
  rw [weightedForcingVec_def, ite_eq_right (not_le.mpr ht)]

/-- Explicit formula for `weightedForcingVec P d t` when `0 ≤ t`. -/
theorem weightedForcingVec_of_nonneg (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    weightedForcingVec P d t =
      (-(d negOne * P.mu t 0)) • lp.single 1 negOne 1 +
        (d posOne * P.lam t 0) • lp.single 1 posOne 1 := by
  rw [weightedForcingVec_def, ite_eq_left ht]

/-- `diagInvOp d hpos hlo (weightedForcingVec P d t) = transformedForcingVec P t` for all `t`. -/
@[simp]
theorem diagInvOp_weightedForcingVec (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hpos : ∀ k, 0 < d k) (hlo : ∃ c > 0, ∀ k, c ≤ d k) (t : ℝ) :
    diagInvOp d hpos hlo (weightedForcingVec P d t) = transformedForcingVec P t := by
  by_cases ht : 0 ≤ t
  · rw [weightedForcingVec_of_nonneg P d ht, transformedForcingVec_of_nonneg P ht, map_add,
      map_smul, map_smul, diagInvOp_single, diagInvOp_single, mul_one, mul_one]
    ext i
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      lp.single_apply, Pi.single_apply]
    rcases eq_or_ne i negOne with rfl | hin
    · simp; field_simp [(hpos negOne).ne']
    · rcases eq_or_ne i posOne with rfl | hip
      · simp; field_simp [(hpos posOne).ne']
      · simp [hin, hip]
  · have hlt : t < 0 := not_le.mp ht
    rw [weightedForcingVec_of_neg P d hlt, transformedForcingVec_of_neg P hlt, map_zero]

/-- `fullInvOp d hpos hlo (weightedForcingVec P d t) = forcingVec P t` for all `t`. -/
theorem fullInvOp_weightedForcingVec (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hpos : ∀ k, 0 < d k) (hlo : ∃ c > 0, ∀ k, c ≤ d k) (t : ℝ) :
    fullInvOp d hpos hlo (weightedForcingVec P d t) = forcingVec P t := by
  rw [fullInvOp_apply, diagInvOp_weightedForcingVec, semicirculantInvOp_transformedForcingVec]

/-- Norm formula `‖weightedForcingVec P d t‖ = d_{-1} μ_0(t) + d_1 λ_0(t)` for `0 ≤ t` and
positive `d` (`L925`). -/
theorem norm_weightedForcingVec_eq (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) :
    ‖weightedForcingVec P d t‖ = d negOne * P.mu t 0 + d posOne * P.lam t 0 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, div_one]
  rw [tsum_eq_sum (s := ({negOne, posOne} : Finset IntNonzero)) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [weightedForcingVec_of_nonneg P d ht, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 negOne 1 hk.1,
      lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1 hk.2,
      mul_zero, mul_zero, add_zero, abs_zero]]
  rw [Finset.sum_pair negOne_ne_posOne, weightedForcingVec_of_nonneg P d ht]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    lp.single_apply_self, lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1
      negOne_ne_posOne,
    lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 negOne 1 posOne_ne_negOne,
    mul_one, mul_zero, add_zero, zero_add, abs_neg]
  rw [abs_of_nonneg (mul_nonneg (hpos negOne).le (P.mu_nonneg ht 0)),
    abs_of_nonneg (mul_nonneg (hpos posOne).le (P.lam_nonneg ht 0))]

/-- Uniform norm bound `‖weightedForcingVec P d t‖ ≤ d_{-1} μ̄_0 + d_1 λ̄_0` (`L925`). -/
theorem norm_weightedForcingVec_le (P : BilateralBDP) (d : IntNonzero → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ k, 0 < d k) :
    ‖weightedForcingVec P d t‖ ≤ d negOne * P.muBar 0 + d posOne * P.lamBar 0 := by
  rw [norm_weightedForcingVec_eq P d ht hpos]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (P.mu_le_bar t ht 0) (hpos negOne).le)
    (mul_le_mul_of_nonneg_left (P.lam_le_bar t ht 0) (hpos posOne).le)

/-- `weightedForcingVec P d` is Bochner integrable on every `[a, b]` with `0 ≤ a ≤ b`. -/
theorem integrableOn_weightedForcingVec (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hpos : ∀ k, 0 < d k) {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) :
    IntegrableOn (weightedForcingVec P d) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
  have hmeas : AEStronglyMeasurable (weightedForcingVec P d) (volume.restrict (Icc a b)) :=
    (((((P.aestronglyMeasurable_mu 0).mono_set hsub).const_mul (d negOne)).neg.smul_const
        (lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 negOne 1)).add
      ((((P.aestronglyMeasurable_lam 0).mono_set hsub).const_mul (d posOne)).smul_const
        (lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1))).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (weightedForcingVec_of_nonneg P d (ha.trans ht.1)).symm)
  refine (integrableOn_const (C := d negOne * P.muBar 0 + d posOne * P.lamBar 0)
    (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact norm_weightedForcingVec_le P d (ha.trans ht.1) hpos

end WeightedOperator

/-! ### Section 4: Cauchy operator $V(t, s)$ and weighted Duhamel bridge -/

section WeightedPropagatorAndDuhamel

/-- Cauchy propagator $V(t, s)$ for the weighted differential equation
$\frac{d}{dt} \mathbf{u}(t) = B^{**}(t) \mathbf{u}(t)$ on $\ell^1(\mathbb{Z} \setminus \{0\})$.
-/
noncomputable def weightedProp (P : BilateralBDP) (d : IntNonzero → ℝ) (t s : ℝ) :
    lp (fun _ : IntNonzero ↦ ℝ) 1 →L[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  ODE.strongLinearPropagator (weightedOp P d) t s

/-- Definitional unfolding of `weightedProp`. -/
theorem weightedProp_def (P : BilateralBDP) (d : IntNonzero → ℝ) (t s : ℝ) :
    weightedProp P d t s = ODE.strongLinearPropagator (weightedOp P d) t s := by rfl

/-- `weightedProp P d t t = 1`. -/
@[simp]
theorem weightedProp_self (P : BilateralBDP) (d : IntNonzero → ℝ) (t : ℝ) :
    weightedProp P d t t = 1 :=
  ODE.strongLinearPropagator_self (weightedOp P d) t

/-- Cocycle identity `weightedProp P d t s ∘L weightedProp P d s r = weightedProp P d t r`. -/
theorem weightedProp_comp (P : BilateralBDP) (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    {a b r s t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbdd : ∀ τ ∈ Icc a b, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : IntervalIntegrable (betaStarStar P d) volume a b)
    (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    weightedProp P d t s ∘L weightedProp P d s r = weightedProp P d t r :=
  ODE.strongLinearPropagator_comp
    (isStronglyIntegrableLinearOn_weightedOp P d hpos ha hab hbdd hbeta) hr hs ht

/-- **Weighted Cauchy propagator norm bound `\eqref{220}`**:
`‖V(t, s)‖ ≤ exp (-∫ s..t, β**(τ) dτ)` for `0 ≤ s ≤ t`. -/
theorem norm_weightedProp_le_exp_integral (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hpos : ∀ k, 0 < d k) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hbdd : ∀ τ ∈ Icc s t, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : IntervalIntegrable (betaStarStar P d) volume s t) :
    ‖weightedProp P d t s‖ ≤ Real.exp (-∫ τ in s..t, betaStarStar P d τ) := by
  have hW := isStronglyIntegrableLinearOn_weightedOp P d hpos hs hst hbdd hbeta
  have hlog : ∀ᵐ τ ∂volume.restrict (Icc s t),
      (weightedOp P d τ).logNorm ≤ -betaStarStar P d τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact logNorm_weightedOp_le P d (hs.trans hτ.1) hpos (hbdd τ hτ)
  have hbd := ODE.norm_strongLinearPropagator_le_exp_integral hW hbeta.neg hlog
  have hneg : (∫ τ in s..t, (-betaStarStar P d) τ) = -∫ τ in s..t, betaStarStar P d τ :=
    intervalIntegral.integral_neg
  rwa [← weightedProp_def, hneg] at hbd

/-- Vectorwise propagator norm bound `‖V(t, s) u₀‖ ≤ ‖u₀‖ * exp (-∫ s..t, β**(τ) dτ)`. -/
theorem norm_weightedProp_apply_le (P : BilateralBDP) (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hbdd : ∀ τ ∈ Icc s t, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : IntervalIntegrable (betaStarStar P d) volume s t)
    (u₀ : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    ‖weightedProp P d t s u₀‖ ≤ ‖u₀‖ * Real.exp (-∫ τ in s..t, betaStarStar P d τ) :=
  ((weightedProp P d t s).le_opNorm u₀).trans
    ((mul_le_mul_of_nonneg_right
      (norm_weightedProp_le_exp_integral P d hpos hs hst hbdd hbeta)
      (norm_nonneg u₀)).trans_eq (mul_comm _ _))

/-- **Weighted Duhamel representation**: if `y` solves the inhomogeneous reduced integral
equation with initial datum `fullInvOp d hpos hlo u₀` and forcing `fullInvOp d hpos hlo (h τ)` on
`[a, b]` (`0 ≤ a ≤ b`), then `y t = fullInvOp d hpos hlo (V(t, a) u₀ + ∫ a..t, V(t, τ) h(τ))`.
-/
theorem eq_fullInvOp_weighted_duhamel (P : BilateralBDP) (d : IntNonzero → ℝ)
    (hpos : ∀ k, 0 < d k) (hlo : ∃ c > 0, ∀ k, c ≤ d k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbdd : ∀ τ ∈ Icc a b, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : IntervalIntegrable (betaStarStar P d) volume a b)
    (u₀ : lp (fun _ : IntNonzero ↦ ℝ) 1)
    {h y : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1} (hh : IntegrableOn h (Icc a b))
    (hy_cont : ContinuousOn y (Icc a b))
    (hy_int : ∀ r ∈ Icc a b,
      y r = fullInvOp d hpos hlo u₀ +
        ∫ τ in a..r, (reducedOp P τ (y τ) + fullInvOp d hpos hlo (h τ))) :
    ∀ t ∈ Icc a b,
      y t = fullInvOp d hpos hlo
        (weightedProp P d t a u₀ + ∫ τ in a..t, weightedProp P d t τ (h τ)) := by
  let L := fullInvOp d hpos hlo
  have hW := isStronglyIntegrableLinearOn_weightedOp P d hpos ha hab hbdd hbeta
  have hfW := hW.isCaratheodoryLipschitzOn_apply hh
  let u := hfW.forwardSol u₀
  have hu_a : u a = u₀ := hfW.forwardSol_initial u₀
  have hu_cont : ContinuousOn u (Icc a b) := hfW.continuousOn_forwardSol u₀
  have hu_int : ∀ r ∈ Icc a b, u r = u a + ∫ τ in a..r, (weightedOp P d τ (u τ) + h τ) := by
    intro r hr; rw [hu_a]; exact hfW.forwardSol_eq_add_intervalIntegral u₀ r hr
  have hu_duhamel := ODE.eq_strongLinearPropagator_add_intervalIntegral hW hh
    (left_mem_Icc.mpr hab) hu_cont hu_int
  have hu_rhs_int : IntegrableOn (fun τ ↦ weightedOp P d τ (u τ) + h τ) (Icc a b) :=
    hfW.integrableOn_comp hu_cont
  let yTilde : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1 := fun r ↦ L (u r)
  have hyTilde_cont : ContinuousOn yTilde (Icc a b) := L.continuous.comp_continuousOn hu_cont
  have hyTilde_int : ∀ r ∈ Icc a b,
      yTilde r = L u₀ + ∫ τ in a..r, (reducedOp P τ (yTilde τ) + L (h τ)) := fun r hr ↦ by
    have hiv : IntervalIntegrable (fun τ ↦ weightedOp P d τ (u τ) + h τ) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hu_rhs_int.mono_set (Icc_subset_Icc_right hr.2))
    dsimp only [yTilde, u]
    rw [hfW.forwardSol_eq_add_intervalIntegral u₀ r hr, map_add,
      ← L.intervalIntegral_comp_comm hiv]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le hr.1] at hτ
    have hτ_icc : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.trans hr.2⟩
    have hcomp := congrArg (fun T : _ →L[ℝ] _ ↦ T (u τ))
      (fullInvOp_comp_weightedOp P d hpos hlo (ha.trans hτ_icc.1) (hbdd τ hτ_icc))
    dsimp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [map_add, hcomp]
  have hR := (isStronglyIntegrableLinearOn_reducedOp P ha hab).isCaratheodoryLipschitzOn_apply
    (L.integrable_comp hh)
  intro t ht
  have h1 := hR.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont hy_int ht
  have h2 := hR.eqOn_forwardSol_of_eq_add_intervalIntegral hyTilde_cont hyTilde_int ht
  rw [h1, ← h2]
  dsimp only [yTilde]
  rw [hu_duhamel t ht, hu_a]
  rfl

/-- **Weighted Duhamel representation and Coppel--Lozinskii norm bound**: under the same
hypotheses as `eq_fullInvOp_weighted_duhamel`, setting
`u t := weightedProp P d t a u₀ + ∫ τ in a..t, weightedProp P d t τ (h τ)`, we have
`y t = fullInvOp d hpos hlo (u t)` and
`‖u t‖ ≤ ‖u₀‖ * exp (-∫ a..t, β**) + ∫ τ in a..t, exp (-∫ τ..t, β**) * ‖h τ‖`. -/
theorem norm_weighted_duhamel_le (P : BilateralBDP) (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbdd : ∀ τ ∈ Icc a b, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : IntervalIntegrable (betaStarStar P d) volume a b)
    (u₀ : lp (fun _ : IntNonzero ↦ ℝ) 1)
    {h y : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1} (hh : IntegrableOn h (Icc a b))
    (hy_cont : ContinuousOn y (Icc a b))
    (hy_int : ∀ r ∈ Icc a b,
      y r = fullInvOp d hpos hlo u₀ +
        ∫ τ in a..r, (reducedOp P τ (y τ) + fullInvOp d hpos hlo (h τ))) :
    let u : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1 :=
      fun t ↦ weightedProp P d t a u₀ + ∫ τ in a..t, weightedProp P d t τ (h τ)
    ∀ t ∈ Icc a b,
      y t = fullInvOp d hpos hlo (u t) ∧
        ‖u t‖ ≤ ‖u₀‖ * Real.exp (-∫ τ in a..t, betaStarStar P d τ) +
          ∫ τ in a..t, Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) * ‖h τ‖ := by
  intro u t ht
  refine ⟨eq_fullInvOp_weighted_duhamel P d hpos hlo ha hab hbdd hbeta u₀ hh hy_cont hy_int t ht,
    ?_⟩
  have hW := isStronglyIntegrableLinearOn_weightedOp P d hpos ha hab hbdd hbeta
  have hfW := hW.isCaratheodoryLipschitzOn_apply hh
  let w := hfW.forwardSol u₀
  have hw_a : w a = u₀ := hfW.forwardSol_initial u₀
  have hw_cont : ContinuousOn w (Icc a b) := hfW.continuousOn_forwardSol u₀
  have hw_int : ∀ r ∈ Icc a b, w r = w a + ∫ τ in a..r, (weightedOp P d τ (w τ) + h τ) := by
    intro r hr; rw [hw_a]; exact hfW.forwardSol_eq_add_intervalIntegral u₀ r hr
  have hw_duhamel := ODE.eq_strongLinearPropagator_add_intervalIntegral hW hh
    (left_mem_Icc.mpr hab) hw_cont hw_int t ht
  have hlog : ∀ᵐ τ ∂volume.restrict (Icc a b),
      (weightedOp P d τ).logNorm ≤ -betaStarStar P d τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact logNorm_weightedOp_le P d (ha.trans hτ.1) hpos (hbdd τ hτ)
  have hbd := ODE.norm_strongLinearPropagator_duhamel_le hW hh hbeta.neg hlog hw_cont hw_int
    (left_mem_Icc.mpr hab) ht ht.1
  rw [hw_a] at hw_duhamel hbd
  change w t = u t at hw_duhamel
  rw [hw_duhamel] at hbd
  have hneg1 : (∫ τ in a..t, (-betaStarStar P d) τ) = -∫ τ in a..t, betaStarStar P d τ :=
    intervalIntegral.integral_neg
  have hneg2 : (∫ τ in a..t, Real.exp (∫ ξ in τ..t, (-betaStarStar P d) ξ) * ‖h τ‖) =
      ∫ τ in a..t, Real.exp (-∫ ξ in τ..t, betaStarStar P d ξ) * ‖h τ‖ :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦ by
      rw [show (∫ ξ in τ..t, (-betaStarStar P d) ξ) = -∫ ξ in τ..t, betaStarStar P d ξ from
        intervalIntegral.integral_neg])
  rwa [hneg1, hneg2] at hbd

/-- **Homogeneous weighted propagator representation** (`h = 0` specialization of
`eq_fullInvOp_weighted_duhamel`). -/
theorem eq_fullInvOp_weightedProp (P : BilateralBDP) (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbdd : ∀ τ ∈ Icc a b, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : IntervalIntegrable (betaStarStar P d) volume a b)
    (u₀ : lp (fun _ : IntNonzero ↦ ℝ) 1)
    {y : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1} (hy_cont : ContinuousOn y (Icc a b))
    (hy_int : ∀ r ∈ Icc a b, y r = fullInvOp d hpos hlo u₀ + ∫ τ in a..r, reducedOp P τ (y τ)) :
    ∀ t ∈ Icc a b, y t = fullInvOp d hpos hlo (weightedProp P d t a u₀) := by
  have hy_int0 : ∀ r ∈ Icc a b,
      y r = fullInvOp d hpos hlo u₀ +
        ∫ τ in a..r, (reducedOp P τ (y τ) + fullInvOp d hpos hlo (0 : _)) := fun r hr ↦ by
    simpa only [map_zero, add_zero] using hy_int r hr
  have hres := eq_fullInvOp_weighted_duhamel P d hpos hlo ha hab hbdd hbeta u₀
    (integrableOn_zero (μ := volume)) hy_cont hy_int0
  intro t ht
  simpa only [map_zero, intervalIntegral.integral_zero, add_zero] using hres t ht

/-- **Homogeneous weighted propagator estimate** (`h = 0` specialization of
`norm_weighted_duhamel_le`). -/
theorem norm_weighted_homog_le (P : BilateralBDP) (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbdd : ∀ τ ∈ Icc a b, BddBelow (Set.range (betaStarStarTerm P d τ)))
    (hbeta : IntervalIntegrable (betaStarStar P d) volume a b)
    (u₀ : lp (fun _ : IntNonzero ↦ ℝ) 1)
    {y : ℝ → lp (fun _ : IntNonzero ↦ ℝ) 1} (hy_cont : ContinuousOn y (Icc a b))
    (hy_int : ∀ r ∈ Icc a b, y r = fullInvOp d hpos hlo u₀ + ∫ τ in a..r, reducedOp P τ (y τ)) :
    ∀ t ∈ Icc a b,
      y t = fullInvOp d hpos hlo (weightedProp P d t a u₀) ∧
        ‖weightedProp P d t a u₀‖ ≤ ‖u₀‖ * Real.exp (-∫ τ in a..t, betaStarStar P d τ) := by
  intro t ht
  refine ⟨eq_fullInvOp_weightedProp P d hpos hlo ha hab hbdd hbeta u₀ hy_cont hy_int t ht, ?_⟩
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  exact norm_weightedProp_apply_le P d hpos ha ht.1 (fun τ hτ ↦ hbdd τ (hsub hτ))
    (hbeta.mono_set (by rwa [uIcc_of_le ht.1, uIcc_of_le hab])) u₀

end WeightedPropagatorAndDuhamel

/-! ### Section 5: Weighted tail-sum map $D\mathbf{z}$ and $\ell^1$ difference bridges -/

section WeightedTailSum

/-- Prefix weight sum $\sum_{j=\min(1,k)}^{\max(-1,k)} d_j$ appearing in `\eqref{the1}` and
`\eqref{corol1}`. -/
def weightPrefixSum (d : IntNonzero → ℝ) (k : IntNonzero) : ℝ :=
  ∑ j ∈ Finset.Icc (min 1 k.1) (max (-1) k.1), if hj : j = 0 then 0 else d ⟨j, hj⟩

/-- Definitional unfolding of `weightPrefixSum`. -/
theorem weightPrefixSum_def (d : IntNonzero → ℝ) (k : IntNonzero) :
    weightPrefixSum d k =
      ∑ j ∈ Finset.Icc (min 1 k.1) (max (-1) k.1), if hj : j = 0 then 0 else d ⟨j, hj⟩ := by
  rfl

/-- For positive `k`, `weightPrefixSum d k` sums `d_j` over `1 ≤ j ≤ k`. -/
@[simp]
theorem weightPrefixSum_pos (d : IntNonzero → ℝ) {k : IntNonzero} (hk : 1 ≤ k.1) :
    weightPrefixSum d k = ∑ j ∈ Finset.Icc 1 k.1, if hj : j = 0 then 0 else d ⟨j, hj⟩ := by
  rw [weightPrefixSum_def, min_eq_left hk, max_eq_right (by omega)]

/-- For negative `k`, `weightPrefixSum d k` sums `d_j` over `k ≤ j ≤ -1`. -/
@[simp]
theorem weightPrefixSum_neg (d : IntNonzero → ℝ) {k : IntNonzero} (hk : k.1 < 0) :
    weightPrefixSum d k = ∑ j ∈ Finset.Icc k.1 (-1), if hj : j = 0 then 0 else d ⟨j, hj⟩ := by
  rw [weightPrefixSum_def, min_eq_right (by omega), max_eq_left (by omega)]

/-- `weightPrefixSum d posOne = d posOne`. -/
theorem weightPrefixSum_posOne (d : IntNonzero → ℝ) :
    weightPrefixSum d posOne = d posOne := by
  have hk : 1 ≤ posOne.1 := by rw [posOne_val]
  rw [weightPrefixSum_pos d hk, posOne_val, Finset.Icc_self, Finset.sum_singleton,
    dite_eq_right (by decide)]
  exact congrArg d (Subtype.ext posOne_val.symm)

/-- `weightPrefixSum d negOne = d negOne`. -/
theorem weightPrefixSum_negOne (d : IntNonzero → ℝ) :
    weightPrefixSum d negOne = d negOne := by
  have hk : negOne.1 < 0 := by rw [negOne_val]; decide
  rw [weightPrefixSum_neg d hk, negOne_val, Finset.Icc_self, Finset.sum_singleton,
    dite_eq_right (by decide)]
  exact congrArg d (Subtype.ext negOne_val.symm)

/-- Nonnegativity of `weightPrefixSum d k` for nonnegative weights `d`. -/
@[simp]
theorem weightPrefixSum_nonneg (d : IntNonzero → ℝ) (hnn : ∀ j, 0 ≤ d j) (k : IntNonzero) :
    0 ≤ weightPrefixSum d k := by
  rw [weightPrefixSum_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hnn _

/-- Lower bound `d k ≤ weightPrefixSum d m` when `1 ≤ k.1 ≤ m.1` and `0 ≤ d`. -/
theorem le_weightPrefixSum_of_pos_le {d : IntNonzero → ℝ} (hnn : ∀ j, 0 ≤ d j)
    {k m : IntNonzero} (hk : 1 ≤ k.1) (hkm : k.1 ≤ m.1) :
    d k ≤ weightPrefixSum d m := by
  rw [weightPrefixSum_pos d (hk.trans hkm)]
  have hk_mem : k.1 ∈ Finset.Icc 1 m.1 := Finset.mem_Icc.mpr ⟨hk, hkm⟩
  have hle := Finset.single_le_sum (f := fun j : ℤ ↦ if hj : j = 0 then 0 else d ⟨j, hj⟩)
    (fun j _ ↦ by split_ifs; exacts [le_rfl, hnn _]) hk_mem
  rwa [dite_eq_right k.2] at hle

/-- Lower bound `d k ≤ weightPrefixSum d m` when `m.1 ≤ k.1 < 0` and `0 ≤ d`. -/
theorem le_weightPrefixSum_of_le_neg {d : IntNonzero → ℝ} (hnn : ∀ j, 0 ≤ d j)
    {k m : IntNonzero} (hk : k.1 < 0) (hmk : m.1 ≤ k.1) :
    d k ≤ weightPrefixSum d m := by
  rw [weightPrefixSum_neg d (hmk.trans_lt hk)]
  have hk_mem : k.1 ∈ Finset.Icc m.1 (-1) := Finset.mem_Icc.mpr ⟨hmk, by omega⟩
  have hle := Finset.single_le_sum (f := fun j : ℤ ↦ if hj : j = 0 then 0 else d ⟨j, hj⟩)
    (fun j _ ↦ by split_ifs; exacts [le_rfl, hnn _]) hk_mem
  rwa [dite_eq_right k.2] at hle

/-- Pointwise weighted tail-sum entry `(D z)_k = d_k (D^* z)_k`. -/
noncomputable def weightedTailSum (d : IntNonzero → ℝ) (z : IntNonzero → ℝ) (k : IntNonzero) :
    ℝ :=
  d k * tailSumEntry z k

/-- Definitional unfolding of `weightedTailSum`. -/
theorem weightedTailSum_def (d : IntNonzero → ℝ) (z : IntNonzero → ℝ) :
    weightedTailSum d z = fun k : IntNonzero ↦ d k * tailSumEntry z k := by rfl

/-- Coordinate evaluation of `weightedTailSum`. -/
@[simp, grind =]
theorem weightedTailSum_apply (d : IntNonzero → ℝ) (z : IntNonzero → ℝ) (k : IntNonzero) :
    weightedTailSum d z k = d k * tailSumEntry z k := by rfl

private def tailKernel (d : IntNonzero → ℝ) (z : IntNonzero → ℝ) (k m : IntNonzero) : ℝ :=
  if (1 ≤ k.1 ∧ k.1 ≤ m.1) ∨ (k.1 < 0 ∧ m.1 ≤ k.1) then d k * |z m| else 0

private lemma tailKernel_nonneg {d : IntNonzero → ℝ} (hpos : ∀ k, 0 < d k) (z : IntNonzero → ℝ)
    (k m : IntNonzero) : 0 ≤ tailKernel d z k m := by
  dsimp only [tailKernel]
  split_ifs
  · exact mul_nonneg (hpos k).le (abs_nonneg _)
  · exact le_rfl

private lemma tsum_tailKernel_fst (d : IntNonzero → ℝ) (z : IntNonzero → ℝ) (m : IntNonzero) :
    Summable (fun k : IntNonzero ↦ tailKernel d z k m) ∧
      ∑' k : IntNonzero, tailKernel d z k m = |z m| * weightPrefixSum d m := by
  let S_int : Finset ℤ := Finset.Icc (min 1 m.1) (max (-1) m.1)
  let S : Finset IntNonzero := S_int.subtype (· ≠ 0)
  have hmem : ∀ k : IntNonzero,
      k ∈ S ↔ (1 ≤ k.1 ∧ k.1 ≤ m.1) ∨ (k.1 < 0 ∧ m.1 ≤ k.1) := by
    intro k
    have hm := m.2
    rw [Finset.mem_subtype, Finset.mem_Icc]
    by_cases hpos_m : 1 ≤ m.1
    · rw [min_eq_left hpos_m, max_eq_right (by omega)]
      exact ⟨fun h ↦ Or.inl h, fun h ↦ by
        rcases h with h | ⟨_, hmk⟩
        · exact h
        · exact absurd (hpos_m.trans hmk) (by omega)⟩
    · rw [min_eq_right (by omega), max_eq_left (by omega)]
      exact ⟨fun h ↦ Or.inr ⟨by omega, h.1⟩, fun h ↦ by
        rcases h with ⟨h1, hkm⟩ | ⟨_, hmk⟩
        · exact absurd (h1.trans hkm) hpos_m
        · exact ⟨hmk, by omega⟩⟩
  have hsum : Summable fun k : IntNonzero ↦ tailKernel d z k m :=
    summable_of_ne_finset_zero (s := S) fun k hk ↦ by
      rw [tailKernel, ite_eq_right (mt (hmem k).mpr hk)]
  refine ⟨hsum, ?_⟩
  rw [tsum_eq_sum (s := S) fun k hk ↦ by rw [tailKernel, ite_eq_right (mt (hmem k).mpr hk)]]
  calc ∑ k ∈ S, tailKernel d z k m
      = ∑ k ∈ S, d k * |z m| := Finset.sum_congr rfl fun k hk ↦ by
          rw [tailKernel, ite_eq_left ((hmem k).mp hk)]
    _ = (∑ k ∈ S, d k) * |z m| := (Finset.sum_mul S d |z m|).symm
    _ = weightPrefixSum d m * |z m| := by
        congr 1
        dsimp only [S]
        rw [weightPrefixSum_def]
        refine Finset.sum_bij (fun k _ ↦ k.1) (fun _ hk ↦ Finset.mem_subtype.mp hk)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ?_)
          (fun k _ ↦ by rw [dite_eq_right k.2])
        have hm := m.2
        have hj' := Finset.mem_Icc.mp hj
        have hj0 : j ≠ 0 := by
          by_cases hpos_m : 1 ≤ m.1
          · rw [min_eq_left hpos_m] at hj'; omega
          · rw [max_eq_left (by omega)] at hj'; omega
        exact ⟨⟨j, hj0⟩, Finset.mem_subtype.mpr hj, rfl⟩
    _ = |z m| * weightPrefixSum d m := mul_comm _ _

private lemma summable_tailKernel_prod {d : IntNonzero → ℝ} (hpos : ∀ k, 0 < d k)
    (z : IntNonzero → ℝ) (hz : Summable fun m : IntNonzero ↦ |z m| * weightPrefixSum d m) :
    Summable fun p : IntNonzero × IntNonzero ↦ tailKernel d z p.1 p.2 := by
  have hrow : ∀ m : IntNonzero, Summable fun k : IntNonzero ↦ tailKernel d z k m :=
    fun m ↦ (tsum_tailKernel_fst d z m).1
  have hcol : Summable fun m : IntNonzero ↦ ∑' k : IntNonzero, tailKernel d z k m :=
    hz.congr fun m ↦ (tsum_tailKernel_fst d z m).2.symm
  have hprod : Summable fun p : IntNonzero × IntNonzero ↦ tailKernel d z p.2 p.1 :=
    (summable_prod_of_nonneg (f := fun p : IntNonzero × IntNonzero ↦ tailKernel d z p.2 p.1)
      fun p ↦ tailKernel_nonneg hpos z p.2 p.1).2 ⟨hrow, hcol⟩
  exact (Equiv.prodComm IntNonzero IntNonzero).summable_iff.mp hprod

private lemma tsum_tailKernel_snd_pos {d : IntNonzero → ℝ} (hpos : ∀ k, 0 < d k)
    (z : IntNonzero → ℝ) (hz : Summable fun m : IntNonzero ↦ |z m| * weightPrefixSum d m)
    {k : IntNonzero} (hk : 1 ≤ k.1) :
    (Summable fun n : ℕ ↦ |z ⟨k.1 + n, by omega⟩|) ∧
      ∑' m : IntNonzero, tailKernel d z k m = d k * ∑' n : ℕ, |z ⟨k.1 + n, by omega⟩| := by
  have hm_sum : Summable fun m : IntNonzero ↦ tailKernel d z k m :=
    (summable_tailKernel_prod hpos z hz).prod_factor k
  let f : ℕ → IntNonzero := fun n ↦ ⟨k.1 + n, by omega⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ by
    have hv := congrArg Subtype.val h; dsimp [f] at hv; omega
  have hf_eq : ∀ n : ℕ, tailKernel d z k (f n) = d k * |z (f n)| := fun n ↦ by
    rw [tailKernel, ite_eq_left (Or.inl ⟨hk, by dsimp [f]; omega⟩)]
  have hf_zero : Function.support (fun m ↦ tailKernel d z k m) ⊆ Set.range f := by
    refine Function.support_subset_iff'.mpr fun m hm ↦ ?_
    rw [tailKernel, ite_eq_right]
    rintro (⟨_, hkm⟩ | ⟨hk0, _⟩)
    · exact hm ⟨(m.1 - k.1).toNat, Subtype.ext (by dsimp [f]; omega)⟩
    · omega
  have hsub_sum : Summable fun n : ℕ ↦ d k * |z (f n)| :=
    (hm_sum.comp_injective hf_inj).congr hf_eq
  have hzn : Summable fun n : ℕ ↦ |z (f n)| :=
    (hsub_sum.mul_left (d k)⁻¹).congr fun n ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (hpos k).ne', one_mul]
  refine ⟨hzn, ?_⟩
  rw [← hf_inj.tsum_eq hf_zero]
  simp_rw [hf_eq, tsum_mul_left]; rfl

private lemma tsum_tailKernel_snd_neg {d : IntNonzero → ℝ} (hpos : ∀ k, 0 < d k)
    (z : IntNonzero → ℝ) (hz : Summable fun m : IntNonzero ↦ |z m| * weightPrefixSum d m)
    {k : IntNonzero} (hk : k.1 < 0) :
    (Summable fun n : ℕ ↦ |z ⟨k.1 - n, by omega⟩|) ∧
      ∑' m : IntNonzero, tailKernel d z k m = d k * ∑' n : ℕ, |z ⟨k.1 - n, by omega⟩| := by
  have hm_sum : Summable fun m : IntNonzero ↦ tailKernel d z k m :=
    (summable_tailKernel_prod hpos z hz).prod_factor k
  let f : ℕ → IntNonzero := fun n ↦ ⟨k.1 - n, by omega⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ by
    have hv := congrArg Subtype.val h; dsimp [f] at hv; omega
  have hf_eq : ∀ n : ℕ, tailKernel d z k (f n) = d k * |z (f n)| := fun n ↦ by
    rw [tailKernel, ite_eq_left (Or.inr ⟨hk, by dsimp [f]; omega⟩)]
  have hf_zero : Function.support (fun m ↦ tailKernel d z k m) ⊆ Set.range f := by
    refine Function.support_subset_iff'.mpr fun m hm ↦ ?_
    rw [tailKernel, ite_eq_right]
    rintro (⟨hk1, _⟩ | ⟨_, hmk⟩)
    · omega
    · exact hm ⟨(k.1 - m.1).toNat, Subtype.ext (by dsimp [f]; omega)⟩
  have hsub_sum : Summable fun n : ℕ ↦ d k * |z (f n)| :=
    (hm_sum.comp_injective hf_inj).congr hf_eq
  have hzn : Summable fun n : ℕ ↦ |z (f n)| :=
    (hsub_sum.mul_left (d k)⁻¹).congr fun n ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ (hpos k).ne', one_mul]
  refine ⟨hzn, ?_⟩
  rw [← hf_inj.tsum_eq hf_zero]
  simp_rw [hf_eq, tsum_mul_left]; rfl

/-- **Weighted tail-sum summability and $\ell^1$ bound**: if `0 < d k` for all `k` and
`∑' k, |z k| * weightPrefixSum d k` converges, then `weightedTailSum d z` is in $\ell^1$ with
`∑' k, |weightedTailSum d z k| ≤ ∑' k, |z k| * weightPrefixSum d k`. -/
theorem summable_weightedTailSum_of_summable_mul_prefixSum {d : IntNonzero → ℝ}
    (hpos : ∀ k, 0 < d k) (z : IntNonzero → ℝ)
    (hz : Summable fun k : IntNonzero ↦ |z k| * weightPrefixSum d k) :
    Summable (fun k : IntNonzero ↦ |weightedTailSum d z k|) ∧
      ∑' k : IntNonzero, |weightedTailSum d z k| ≤
        ∑' k : IntNonzero, |z k| * weightPrefixSum d k := by
  have hprod := summable_tailKernel_prod hpos z hz
  have houter : Summable fun k : IntNonzero ↦ ∑' m : IntNonzero, tailKernel d z k m :=
    hprod.prod
  have hpt : ∀ k : IntNonzero,
      |weightedTailSum d z k| ≤ ∑' m : IntNonzero, tailKernel d z k m := fun k ↦ by
    rw [weightedTailSum_apply, abs_mul, abs_of_pos (hpos k)]
    by_cases hk : 1 ≤ k.1
    · obtain ⟨hzn, htsum⟩ := tsum_tailKernel_snd_pos hpos z hz hk
      rw [tailSumEntry_of_pos z hk, htsum]
      refine mul_le_mul_of_nonneg_left ?_ (hpos k).le
      have hzn_norm : Summable fun n : ℕ ↦ ‖z ⟨k.1 + n, by omega⟩‖ := by
        simpa only [Real.norm_eq_abs] using hzn
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hzn_norm
    · have hkneg : k.1 < 0 := by have := k.2; omega
      obtain ⟨hzn, htsum⟩ := tsum_tailKernel_snd_neg hpos z hz hkneg
      rw [tailSumEntry_of_neg z hkneg, abs_neg, htsum]
      refine mul_le_mul_of_nonneg_left ?_ (hpos k).le
      have hzn_norm : Summable fun n : ℕ ↦ ‖z ⟨k.1 - n, by omega⟩‖ := by
        simpa only [Real.norm_eq_abs] using hzn
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hzn_norm
  have hsum_w : Summable fun k : IntNonzero ↦ |weightedTailSum d z k| :=
    houter.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
  have hcomm : (∑' k : IntNonzero, ∑' m : IntNonzero, tailKernel d z k m) =
      ∑' m : IntNonzero, ∑' k : IntNonzero, tailKernel d z k m :=
    (Summable.tsum_comm (f := fun k m ↦ tailKernel d z k m) hprod).symm
  refine ⟨hsum_w, (hsum_w.tsum_le_tsum hpt houter).trans_eq ?_⟩
  rw [hcomm]
  exact tsum_congr fun m ↦ (tsum_tailKernel_fst d z m).2

/-- Exact equality `∑' k, |weightedTailSum d z k| = ∑' k, |z k| * weightPrefixSum d k` when
`0 ≤ z k` for all `k`. -/
theorem tsum_abs_weightedTailSum_eq_of_nonneg {d : IntNonzero → ℝ} (hpos : ∀ k, 0 < d k)
    {z : IntNonzero → ℝ} (hz_nn : ∀ k, 0 ≤ z k)
    (hz : Summable fun k : IntNonzero ↦ |z k| * weightPrefixSum d k) :
    ∑' k : IntNonzero, |weightedTailSum d z k| =
      ∑' k : IntNonzero, |z k| * weightPrefixSum d k := by
  have hprod := summable_tailKernel_prod hpos z hz
  have hpt : ∀ k : IntNonzero,
      |weightedTailSum d z k| = ∑' m : IntNonzero, tailKernel d z k m := fun k ↦ by
    rw [weightedTailSum_apply, abs_mul, abs_of_pos (hpos k)]
    by_cases hk : 1 ≤ k.1
    · obtain ⟨_, htsum⟩ := tsum_tailKernel_snd_pos hpos z hz hk
      rw [tailSumEntry_of_pos z hk, htsum]
      congr 1
      rw [abs_of_nonneg (tsum_nonneg fun n ↦ hz_nn _)]
      exact tsum_congr fun n ↦ (abs_of_nonneg (hz_nn _)).symm
    · have hkneg : k.1 < 0 := by have := k.2; omega
      obtain ⟨_, htsum⟩ := tsum_tailKernel_snd_neg hpos z hz hkneg
      rw [tailSumEntry_of_neg z hkneg, abs_neg, htsum]
      congr 1
      rw [abs_of_nonneg (tsum_nonneg fun n ↦ hz_nn _)]
      exact tsum_congr fun n ↦ (abs_of_nonneg (hz_nn _)).symm
  have hcomm : (∑' k : IntNonzero, ∑' m : IntNonzero, tailKernel d z k m) =
      ∑' m : IntNonzero, ∑' k : IntNonzero, tailKernel d z k m :=
    (Summable.tsum_comm (f := fun k m ↦ tailKernel d z k m) hprod).symm
  rw [tsum_congr hpt, hcomm]
  exact tsum_congr fun m ↦ (tsum_tailKernel_fst d z m).2

/-- Finitely supported sequences satisfy `Summable (fun k ↦ |z k| * weightPrefixSum d k)`. -/
theorem summable_mul_prefixSum_of_finite_support (d : IntNonzero → ℝ) (z : IntNonzero → ℝ)
    {S : Finset IntNonzero} (hsupp : ∀ k ∉ S, z k = 0) :
    Summable fun k : IntNonzero ↦ |z k| * weightPrefixSum d k :=
  summable_of_ne_finset_zero (s := S) fun k hk ↦ by rw [hsupp k hk, abs_zero, zero_mul]

/-- Packages `u : lp (fun _ : IntNonzero ↦ ℝ) 1` with `u k = weightedTailSum d z k` and
`fullInvOp d hpos hlo u = z`. -/
theorem memLp_weightedTailSum (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) (z : lp (fun _ : IntNonzero ↦ ℝ) 1)
    (hz : Summable fun k : IntNonzero ↦ |z k| * weightPrefixSum d k) :
    ∃ u : lp (fun _ : IntNonzero ↦ ℝ) 1,
      (∀ k : IntNonzero, u k = weightedTailSum d z k) ∧ fullInvOp d hpos hlo u = z := by
  have hsum := (summable_weightedTailSum_of_summable_mul_prefixSum hpos z hz).1
  have hmem : Memℓp (weightedTailSum d z) 1 := by
    refine memℓp_gen ?_
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hsum
  let u : lp (fun _ : IntNonzero ↦ ℝ) 1 := ⟨weightedTailSum d z, hmem⟩
  refine ⟨u, fun _ ↦ rfl, ?_⟩
  rw [fullInvOp_apply]
  refine (eq_semicirculantInvOp_of_eq_tailSumEntry fun k ↦ ?_).symm
  rw [diagInvOp_apply]
  change (d k)⁻¹ * weightedTailSum d z k = tailSumEntry z k
  rw [weightedTailSum_apply, inv_mul_cancel_left₀ (hpos k).ne']

/-- $\ell^1$ difference bound via `(D^{**})^{-1}`: if `∑' i, p i = ∑' i, q i` and
`reducedVecCLM (p - q) = fullInvOp d hpos hlo u`, then
`‖p - q‖ ≤ 2 * ‖diagInvOp d hpos hlo u‖`. -/
theorem norm_diff_le_two_norm_diagInvOp_of_fullInvOp (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) {p q : lp (fun _ : ℤ ↦ ℝ) 1}
    (hpq : ∑' i : ℤ, p i = ∑' i : ℤ, q i) {u : lp (fun _ : IntNonzero ↦ ℝ) 1}
    (hrec : reducedVecCLM (p - q) = fullInvOp d hpos hlo u) :
    ‖p - q‖ ≤ 2 * ‖diagInvOp d hpos hlo u‖ := by
  conv_lhs => rw [sub_eq_diffOfReducedVecCLM_reducedVec hpq, hrec, fullInvOp_apply]
  exact norm_diffOfReducedVec_semicirculantInvOp_le (diagInvOp d hpos hlo u)

/-- **Weighted $\ell^1$ difference bound**: if `∑' i, p i = ∑' i, q i`,
`reducedVecCLM (p - q) = fullInvOp d hpos hlo u`, and `1 ≤ d k` for all `k`, then
`‖p - q‖ ≤ 2 * ‖u‖`. -/
theorem norm_diff_le_two_norm_of_fullInvOp (d : IntNonzero → ℝ) (hpos : ∀ k, 0 < d k)
    (hlo : ∃ c > 0, ∀ k, c ≤ d k) (h1 : ∀ k, 1 ≤ d k) {p q : lp (fun _ : ℤ ↦ ℝ) 1}
    (hpq : ∑' i : ℤ, p i = ∑' i : ℤ, q i) {u : lp (fun _ : IntNonzero ↦ ℝ) 1}
    (hrec : reducedVecCLM (p - q) = fullInvOp d hpos hlo u) :
    ‖p - q‖ ≤ 2 * ‖u‖ := by
  refine (norm_diff_le_two_norm_diagInvOp_of_fullInvOp d hpos hlo hpq hrec).trans ?_
  have hdiag : ‖diagInvOp d hpos hlo u‖ ≤ ‖u‖ :=
    ((diagInvOp d hpos hlo).le_opNorm u).trans
      ((mul_le_mul_of_nonneg_right (norm_diagInvOp_le d hpos hlo zero_lt_one h1)
        (norm_nonneg u)).trans_eq (by norm_num))
  linarith

end WeightedTailSum

/-! ### Section 6: Non-vacuity witness -/

section Witness

/-- Inward-drifting bilateral birth-and-death process (`λ_i = 2` for `i < 0`, `μ_i = 2` for
`i > 0`, and `0` otherwise). -/
def inwardDriftBDP : BilateralBDP :=
  BilateralBDP.ofContinuous
    (fun _ i ↦ if i < 0 then 2 else 0)
    (fun _ i ↦ if 0 < i then 2 else 0)
    (fun _ ↦ 2) (fun _ ↦ 2) 2
    (fun _ _ i ↦ by split_ifs <;> norm_num)
    (fun _ _ i ↦ by split_ifs <;> norm_num)
    (fun _ _ i ↦ by split_ifs <;> norm_num)
    (fun _ _ i ↦ by split_ifs <;> norm_num)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (by norm_num)
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)

/-- Exponentially growing weight sequence `d_k = 2 ^ (|k| - 1)`. -/
def expWeightSeq (k : IntNonzero) : ℝ := (2 : ℝ) ^ (k.1.natAbs - 1)

/-- Lower bound `1 ≤ expWeightSeq k`. -/
theorem expWeightSeq_ge_one (k : IntNonzero) : 1 ≤ expWeightSeq k := by
  simpa [expWeightSeq] using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

/-- Strict positivity `0 < expWeightSeq k`. -/
theorem expWeightSeq_pos (k : IntNonzero) : 0 < expWeightSeq k :=
  zero_lt_one.trans_le (expWeightSeq_ge_one k)

private lemma inwardDriftBDP_betaStarStarTerm (τ : ℝ) (k : IntNonzero) :
    betaStarStarTerm inwardDriftBDP expWeightSeq τ k = if |k.1| = 1 then 2 else 1 := by
  have hk := k.2
  rcases lt_or_gt_of_ne hk with hkneg | hkpos
  · rcases eq_or_lt_of_le (show k.1 ≤ -1 by omega) with hk1 | hklt
    · have hkeq : k = negOne := Subtype.ext (hk1.trans negOne_val.symm)
      subst hkeq; rw [betaStarStarTerm_negOne, negOne_val]
      simp [inwardDriftBDP]
    · rw [betaStarStarTerm_lt_negOne _ _ _ hklt, ite_eq_right (by rw [abs_of_neg hkneg]; omega)]
      simp only [inwardDriftBDP, BilateralBDP.ofContinuous_lam, BilateralBDP.ofContinuous_mu]
      rw [ite_eq_left hkneg, ite_eq_left (by omega : k.1 + 1 < 0),
        ite_eq_right (by omega : ¬ 0 < k.1 + 1), ite_eq_right (by omega : ¬ 0 < k.1)]
      have hexp : expWeightSeq ⟨k.1 + 1, by omega⟩ / expWeightSeq k = 1 / 2 := by
        dsimp only [expWeightSeq]
        have hnat : k.1.natAbs - 1 = (k.1 + 1).natAbs - 1 + 1 := by omega
        rw [hnat, pow_succ]
        field_simp
      rw [hexp]; norm_num
  · rcases eq_or_lt_of_le (show 1 ≤ k.1 by omega) with hk1 | hkgt
    · have hkeq : k = posOne := Subtype.ext (hk1.symm.trans posOne_val.symm)
      subst hkeq; rw [betaStarStarTerm_posOne, posOne_val]
      simp [inwardDriftBDP]
    · rw [betaStarStarTerm_gt_posOne _ _ _ hkgt, ite_eq_right (by rw [abs_of_pos hkpos]; omega)]
      simp only [inwardDriftBDP, BilateralBDP.ofContinuous_lam, BilateralBDP.ofContinuous_mu]
      rw [ite_eq_right (by omega : ¬ k.1 - 1 < 0), ite_eq_left hkpos,
        ite_eq_right (by omega : ¬ k.1 < 0), ite_eq_left (by omega : 0 < k.1 - 1)]
      have hexp : expWeightSeq ⟨k.1 - 1, by omega⟩ / expWeightSeq k = 1 / 2 := by
        dsimp only [expWeightSeq]
        have hnat : k.1.natAbs - 1 = (k.1 - 1).natAbs - 1 + 1 := by omega
        rw [hnat, pow_succ]
        field_simp
      rw [hexp]; norm_num

/-- **Non-vacuity sanity witness**: for `inwardDriftBDP` with exponentially growing weights
`expWeightSeq`, `betaStarStar = 1 > 0`, `(weightedOp P d t).logNorm = -1`, and
`‖weightedProp P d t 0‖ ≤ exp (-t)` for all `t ≥ 0`. -/
theorem weightedTransform_nonvacuity_witness {t : ℝ} (ht : 0 ≤ t) :
    let hlo : ∃ c > 0, ∀ k, c ≤ expWeightSeq k := ⟨1, zero_lt_one, expWeightSeq_ge_one⟩
    betaStarStar inwardDriftBDP expWeightSeq t = 1 ∧
      (weightedOp inwardDriftBDP expWeightSeq t).logNorm = -1 ∧
      ‖weightedProp inwardDriftBDP expWeightSeq t 0‖ ≤ Real.exp (-t) ∧
      ‖diagInvOp expWeightSeq expWeightSeq_pos hlo‖ ≤ 1 := by
  intro hlo
  have hbdd : ∀ τ : ℝ, BddBelow (Set.range (betaStarStarTerm inwardDriftBDP expWeightSeq τ)) :=
    fun τ ↦ ⟨1, Set.forall_mem_range.2 fun k ↦ by
      rw [inwardDriftBDP_betaStarStarTerm]; split_ifs <;> norm_num⟩
  have hbeta_eq : ∀ τ : ℝ, betaStarStar inwardDriftBDP expWeightSeq τ = 1 := fun τ ↦ by
    refine le_antisymm ?_ (le_betaStarStar _ _ _ fun k ↦ by
      rw [inwardDriftBDP_betaStarStarTerm]; split_ifs <;> norm_num)
    have h2 := betaStarStar_le inwardDriftBDP expWeightSeq τ (hbdd τ) ⟨2, by decide⟩
    rwa [inwardDriftBDP_betaStarStarTerm, ite_eq_right (by decide)] at h2
  have hlog : (weightedOp inwardDriftBDP expWeightSeq t).logNorm = -1 := by
    rw [logNorm_weightedOp_eq inwardDriftBDP expWeightSeq ht expWeightSeq_pos (hbdd t),
      hbeta_eq t]
  have hprop : ‖weightedProp inwardDriftBDP expWeightSeq t 0‖ ≤ Real.exp (-t) := by
    have hint : IntervalIntegrable (betaStarStar inwardDriftBDP expWeightSeq) volume 0 t :=
      (intervalIntegrable_const (c := (1 : ℝ))).congr fun τ _ ↦ (hbeta_eq τ).symm
    have hbd := norm_weightedProp_le_exp_integral inwardDriftBDP expWeightSeq expWeightSeq_pos
      le_rfl ht (fun τ _ ↦ hbdd τ) hint
    simpa [hbeta_eq, intervalIntegral.integral_const] using hbd
  exact ⟨hbeta_eq t, hlog, hprop,
    (norm_diagInvOp_le expWeightSeq expWeightSeq_pos hlo zero_lt_one expWeightSeq_ge_one).trans_eq
      inv_one⟩

end Witness

end Papers.arxiv_2110_02191
