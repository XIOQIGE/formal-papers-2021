module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit N. Kumar, "Bounds on Negative Binomial
   Approximation to Call Function", arXiv:2105.07191, https://arxiv.org/abs/2105.07191. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07191.AppendixInequalities
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Stein's Method for Negative Binomial Approximation to the Call Function

This module formalizes the core Stein method framework from Section 2 of Amit N. Kumar,
*Bounds on Negative Binomial Approximation to Call Function*: the negative binomial Stein operator,
the explicit solution `g_z` to the Stein equation for `f_z(k) = (k - z)⁺`, the main Stein
error identity, Lemma 2.1 uniform bounds on `|g_z|` and `|Δ g_z|`, and non-positivity of
`Δ g_z`. Non-uniform bounds (Lemma 2.2 and Remark 2.1) live in
`Papers.arxiv_2105_07191.SteinNonuniformBounds`.

## Main definitions

* `Papers.arxiv_2105_07191.nbSteinOp`: the negative binomial Stein operator
  `(𝒜 g)(k) = (1 - p)(r + k) g(k + 1) - k g(k)`.
* `Papers.arxiv_2105_07191.fwdDiff`: the first forward difference `(Δ g)(k) = g(k + 1) - g(k)`.
* `Papers.arxiv_2105_07191.nbSteinSol`: the explicit solution `g_z` to the Stein equation for
  `f_z(k) = (k - z)⁺`.

## Main results

* `Papers.arxiv_2105_07191.nbSteinOp_nbSteinSol`: verifies
  `𝒜 g_z(k) = (k - z)⁺ - 𝔼[(N_{r,p} - z)⁺]`.
* `Papers.arxiv_2105_07191.abs_integral_nbSteinOp_nbSteinSol_eq`: expresses the call-function
  approximation error as `|𝔼[𝒜 g_z(V)]|`.
* `Papers.arxiv_2105_07191.abs_nbSteinSol_le` and
  `Papers.arxiv_2105_07191.abs_fwdDiff_nbSteinSol_le`: uniform Stein bounds (Lemma 2.1).
* `Papers.arxiv_2105_07191.fwdDiff_nbSteinSol_nonpos`: proves `Δ g_z(k) ≤ 0` for all `k : ℕ`.

## References

* Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*, Section 2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_07191

private lemma rpow_eq_hpow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

/-! ### Stein operator, forward difference, and Stein equation solution -/

/-- The Stein operator `(𝒜 g)(k) = (1 - p)(r + k) g(k + 1) - k g(k)` of the negative binomial
distribution `N_{r,p}`. -/
@[expose]
def nbSteinOp (r p : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 - p) * (r + (k : ℝ)) * g (k + 1) - (k : ℝ) * g k

/-- Unfolding lemma for `nbSteinOp`. -/
theorem nbSteinOp_def (r p : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    nbSteinOp r p g k = (1 - p) * (r + (k : ℝ)) * g (k + 1) - (k : ℝ) * g k :=
  rfl

/-- Evaluation of `nbSteinOp` at `k = 0`. -/
@[simp]
theorem nbSteinOp_zero (r p : ℝ) (g : ℕ → ℝ) :
    nbSteinOp r p g 0 = (1 - p) * r * g 1 := by
  simp [nbSteinOp_def]

/-- The first forward difference operator `(Δ g)(k) = g(k + 1) - g(k)`. -/
@[expose]
def fwdDiff (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  g (k + 1) - g k

/-- Unfolding lemma for `fwdDiff`. -/
theorem fwdDiff_def (g : ℕ → ℝ) (k : ℕ) :
    fwdDiff g k = g (k + 1) - g k :=
  rfl

/-- Explicit solution `g_z` to the negative binomial Stein equation for the call function
`f_z(k) = (k - z)⁺`. -/
def nbSteinSol (r p z : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else
    -∑' m : ℕ,
      (ascPoch (r + (k : ℝ)) m / ascPoch ((k + 1 : ℕ) : ℝ) m) *
        (1 / (k : ℝ)) * (1 - p) ^ m *
        (ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) - nbCallExpectation r p z)

/-- Value of `nbSteinSol` at `0`. -/
@[simp]
theorem nbSteinSol_zero (r p z : ℝ) : nbSteinSol r p z 0 = 0 := by
  simp [nbSteinSol]

/-- Explicit series formula for `nbSteinSol` at positive arguments `k ≥ 1`. -/
theorem nbSteinSol_of_pos {r p z : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    nbSteinSol r p z k =
      -∑' m : ℕ,
        (ascPoch (r + (k : ℝ)) m / ascPoch ((k + 1 : ℕ) : ℝ) m) *
          (1 / (k : ℝ)) * (1 - p) ^ m *
          (ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) - nbCallExpectation r p z) := by
  rw [nbSteinSol, ite_eq_right_iff.mpr (by omega)]

/-! ### Shared Pochhammer algebraic identities and series decomposition -/

/-- Ratio of ascending Pochhammer symbols `ascPoch a m / ascPoch b m`. -/
def pochRatio (a b : ℝ) (m : ℕ) : ℝ :=
  ascPoch a m / ascPoch b m

/-- Unfolding lemma for `pochRatio`. -/
theorem pochRatio_def (a b : ℝ) (m : ℕ) :
    pochRatio a b m = ascPoch a m / ascPoch b m := by rfl

/-- Evaluation of `pochRatio` at `m = 0`. -/
@[simp]
theorem pochRatio_zero (a b : ℝ) : pochRatio a b 0 = 1 := by
  simp [pochRatio]

/-- Series weight `((r + k)_m / (k + 1)_m) * (1 / k) * (1 - p)^m` for the Stein solution. -/
def steinTermWeight (r p : ℝ) (k m : ℕ) : ℝ :=
  pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) m * (1 / (k : ℝ)) * (1 - p) ^ m

/-- Unfolding lemma for `steinTermWeight`. -/
theorem steinTermWeight_def (r p : ℝ) (k m : ℕ) :
    steinTermWeight r p k m =
      pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) m * (1 / (k : ℝ)) * (1 - p) ^ m := by rfl

/-- Evaluation of `steinTermWeight` at `m = 0`. -/
@[simp]
theorem steinTermWeight_zero (r p : ℝ) (k : ℕ) :
    steinTermWeight r p k 0 = 1 / (k : ℝ) := by
  simp [steinTermWeight]

/-- Non-negativity of `pochRatio` for positive base parameters. -/
theorem pochRatio_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    0 ≤ pochRatio a b m :=
  div_nonneg (ascPoch_pos ha m).le (ascPoch_pos hb m).le

/-- Non-negativity of `steinTermWeight` for `0 < r`, `p < 1`, and `k ≥ 1`. -/
theorem steinTermWeight_nonneg {r p : ℝ} (hr : 0 < r) (hp1 : p < 1) {k : ℕ}
    (hk : 1 ≤ k) (m : ℕ) :
    0 ≤ steinTermWeight r p k m :=
  mul_nonneg (mul_nonneg (pochRatio_nonneg (by positivity) (by positivity) m) (by positivity))
    (pow_nonneg (sub_pos.mpr hp1).le m)

private lemma callPayoff_le_natCast {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    ProbabilityTheory.callPayoff z (n : ℝ) ≤ (n : ℝ) := by
  rw [ProbabilityTheory.callPayoff_apply]
  apply max_le <;> [linarith; positivity]

/-- Expresses `ascPoch 2 m` as `(m + 1)!`. -/
theorem ascPoch_two_eq_factorial (m : ℕ) : ascPoch (2 : ℝ) m = ((m + 1).factorial : ℝ) := by
  have h1 : ascPoch (1 : ℝ) (m + 1) = 1 * ascPoch (2 : ℝ) m := by
    rw [ascPoch_succ_left]; norm_num
  rw [← one_mul (ascPoch (2 : ℝ) m), ← h1, ascPoch_one_eq_factorial]

/-- Shifts the numerator parameter in `ascPoch (r + k) (j + 1)`. -/
theorem ascPoch_succ_shift_num (r : ℝ) (k j : ℕ) :
    ascPoch (r + (k : ℝ)) (j + 1) = (r + (k : ℝ)) * ascPoch (r + ((k + 1 : ℕ) : ℝ)) j := by
  rw [ascPoch_succ_left]; congr 2; push_cast; ring

/-- Shifts the denominator parameter in `ascPoch (k + 1) (j + 1)`. -/
theorem ascPoch_succ_shift_den (k j : ℕ) :
    ascPoch ((k + 1 : ℕ) : ℝ) (j + 1) = ((k + 1 : ℕ) : ℝ) * ascPoch ((k + 1 + 1 : ℕ) : ℝ) j := by
  rw [ascPoch_succ_left]; congr 2; push_cast; ring

private lemma ascPoch_nat_denom_cancel (n j : ℕ) :
    (n : ℝ) * ascPoch ((n + 1 : ℕ) : ℝ) (j + 1) =
      ascPoch (n : ℝ) (j + 1) * ((n + j + 1 : ℕ) : ℝ) := by
  have h1 : ascPoch (n : ℝ) (j + 2) = (n : ℝ) * ascPoch ((n + 1 : ℕ) : ℝ) (j + 1) := by
    rw [ascPoch_succ_left]; push_cast; ring
  have h2 : ascPoch (n : ℝ) (j + 2) = ascPoch (n : ℝ) (j + 1) * ((n + j + 1 : ℕ) : ℝ) := by
    rw [ascPoch_succ_right]; push_cast; ring
  rw [← h1, h2]

/-- Simplification of `steinTermWeight r p n (j + 1) * (n + j + 1)`. -/
theorem steinTerm1_mul_id (r p : ℝ) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    steinTermWeight r p n (j + 1) * ((n + j + 1 : ℕ) : ℝ) =
      pochRatio (r + (n : ℝ)) (n : ℝ) (j + 1) * (1 - p) ^ (j + 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd1_ne : ascPoch ((n + 1 : ℕ) : ℝ) (j + 1) ≠ 0 := (ascPoch_pos (by positivity) (j + 1)).ne'
  have hd2_ne : ascPoch (n : ℝ) (j + 1) ≠ 0 :=
    (ascPoch_pos (by exact_mod_cast (by omega : 0 < n)) (j + 1)).ne'
  have hnlast : ((n + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [steinTermWeight_def, pochRatio_def, pochRatio_def]
  calc
    (ascPoch (r + (n : ℝ)) (j + 1) / ascPoch ((n + 1 : ℕ) : ℝ) (j + 1)) * (1 / (n : ℝ)) *
        (1 - p) ^ (j + 1) * ((n + j + 1 : ℕ) : ℝ) =
      (ascPoch (r + (n : ℝ)) (j + 1) * (1 - p) ^ (j + 1) * ((n + j + 1 : ℕ) : ℝ)) /
        ((n : ℝ) * ascPoch ((n + 1 : ℕ) : ℝ) (j + 1)) := by field_simp
    _ = (ascPoch (r + (n : ℝ)) (j + 1) * (1 - p) ^ (j + 1) * ((n + j + 1 : ℕ) : ℝ)) /
        (ascPoch (n : ℝ) (j + 1) * ((n + j + 1 : ℕ) : ℝ)) := by rw [ascPoch_nat_denom_cancel]
    _ = (ascPoch (r + (n : ℝ)) (j + 1) / ascPoch (n : ℝ) (j + 1)) * (1 - p) ^ (j + 1) := by
      field_simp

/-- Denominator cancellation identity for `k * ascPoch (k + 1) (j + 2)`. -/
theorem ascPoch_nat_denom_cancel2 (k j : ℕ) :
    (k : ℝ) * ascPoch ((k + 1 : ℕ) : ℝ) (j + 2) =
      ascPoch (k : ℝ) (j + 1) * ((k + (j + 1) : ℕ) : ℝ) * ((k + (j + 1) + 1 : ℕ) : ℝ) := by
  have h1 : ascPoch (k : ℝ) (j + 3) = (k : ℝ) * ascPoch ((k + 1 : ℕ) : ℝ) (j + 2) := by
    rw [ascPoch_succ_left (k : ℝ) (j + 2)]; congr 2; push_cast; ring
  have h2 : ascPoch (k : ℝ) (j + 3) = ascPoch (k : ℝ) (j + 2) * ((k + (j + 1) + 1 : ℕ) : ℝ) := by
    rw [ascPoch_succ_right (k : ℝ) (j + 2)]; congr 1; push_cast; ring
  have h3 : ascPoch (k : ℝ) (j + 2) = ascPoch (k : ℝ) (j + 1) * ((k + (j + 1) : ℕ) : ℝ) := by
    rw [ascPoch_succ_right (k : ℝ) (j + 1)]; congr 1; push_cast; ring
  rw [← h1, h2, h3]

/-- Numerator shift cancellation identity for `ascPoch (r + k) (j + 1) * (r + k + j + 1)`. -/
theorem ascPoch_shift_num_cancel (r : ℝ) (k j : ℕ) :
    ascPoch (r + (k : ℝ)) (j + 1) * (r + ((k + (j + 1) : ℕ) : ℝ)) =
      (r + (k : ℝ)) * ascPoch (r + (k : ℝ) + 1) (j + 1) := by
  have h1 : ascPoch (r + (k : ℝ)) (j + 2) =
      ascPoch (r + (k : ℝ)) (j + 1) * (r + ((k + (j + 1) : ℕ) : ℝ)) := by
    rw [ascPoch_succ_right]; push_cast; ring
  have h2 : ascPoch (r + (k : ℝ)) (j + 2) = (r + (k : ℝ)) * ascPoch (r + (k : ℝ) + 1) (j + 1) := by
    rw [ascPoch_succ_left]
  rw [← h1, h2]

/-- Stepwise monotonicity of `pochRatio (r + k) (k + 1) m` in `k ≥ 1` for `r > 1`. -/
theorem ascPoch_shift_ratio_step {r : ℝ} (hr : 1 < r) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 + 1 : ℕ) : ℝ) m ≤
      pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) m := by
  rw [pochRatio_def, pochRatio_def]
  have hstep := ascPoch_shift_ratio_le (a := r - 1) (by linarith) (m := k + 1) (by omega) m
  have harg1 : r - 1 + ((k + 1 + 1 : ℕ) : ℝ) = r + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have harg2 : r - 1 + ((k + 1 : ℕ) : ℝ) = r + (k : ℝ) := by push_cast; ring
  rwa [harg1, harg2] at hstep

/-- Upper bound comparing `pochRatio (r + k) (k + 1) j` with the `k = 1` value. -/
theorem ascPoch_shift_ratio_le_one {r : ℝ} (hr : 1 < r) (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) j ≤
      pochRatio (r + ((1 : ℕ) : ℝ)) ((1 + 1 : ℕ) : ℝ) j := by
  rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := ascPoch_shift_ratio_step hr (by omega : 1 ≤ 1 + d) j
    have harg : 1 + (d + 1) = 1 + d + 1 := by omega
    rw [harg]; exact hstep.trans (ih (by omega))

/-- Sum of the Stein solution weights `∑' m, steinTermWeight r p k m`. -/
def steinWeightSum (r p : ℝ) (k : ℕ) : ℝ := ∑' m : ℕ, steinTermWeight r p k m

/-- Unfolding lemma for `steinWeightSum`. -/
theorem steinWeightSum_def (r p : ℝ) (k : ℕ) :
    steinWeightSum r p k = ∑' m : ℕ, steinTermWeight r p k m := by rfl

/-- Tail series `∑' j, pochRatio (r + k) k (j + 1) * (1 - p)^(j + 1)`. -/
def steinTail1 (r p : ℝ) (k : ℕ) : ℝ :=
  ∑' j : ℕ, pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1)

/-- Unfolding lemma for `steinTail1`. -/
theorem steinTail1_def (r p : ℝ) (k : ℕ) :
    steinTail1 r p k =
      ∑' j : ℕ, pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1) := by rfl

/-- Payoff contribution series in the decomposition of `nbSteinSol`. -/
def steinTerm1 (r p z : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, steinTermWeight r p k m * ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ)

/-- Unfolding lemma for `steinTerm1`. -/
theorem steinTerm1_def (r p z : ℝ) (k : ℕ) :
    steinTerm1 r p z k =
      ∑' m : ℕ, steinTermWeight r p k m * ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) := by
  rfl

/-- Constant-expectation contribution series in the decomposition of `nbSteinSol`. -/
def steinTerm2 (r p z : ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, steinTermWeight r p k m * nbCallExpectation r p z

/-- Unfolding lemma for `steinTerm2`. -/
theorem steinTerm2_def (r p z : ℝ) (k : ℕ) :
    steinTerm2 r p z k = ∑' m : ℕ, steinTermWeight r p k m * nbCallExpectation r p z := by rfl

/-- Summability of `steinTermWeight r p k` for `r > 1`, `0 < p < 1`, and `k ≥ 1`. -/
theorem summable_steinWeight {r p : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 1 ≤ k) : Summable (fun m : ℕ ↦ steinTermWeight r p k m) := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : (1 : ℕ) ≤ k + 1)
  exact ((summable_ascPoch_ratio_mul_pow (a := r + (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
    (by positivity) hk1 hq_pos.le (by linarith) 0 0).mul_right (1 / (k : ℝ))).congr fun m ↦ by
    simp only [add_zero, steinTermWeight_def, pochRatio_def]; ring

/-- Summability of the series defining `steinTerm2`. -/
theorem summable_steinTerm2 {r p : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 1 ≤ k) (z : ℝ) :
    Summable (fun m : ℕ ↦ steinTermWeight r p k m * nbCallExpectation r p z) :=
  (summable_steinWeight hr hp0 hp1 hk).mul_right (nbCallExpectation r p z)

/-- Summability of the series defining `steinTerm1`. -/
theorem summable_steinTerm1 {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) (hk : 1 ≤ k) :
    Summable (fun m : ℕ ↦
      steinTermWeight r p k m * ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ)) := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  rw [← summable_nat_add_iff 1]
  have hmaj := (summable_ascPoch_ratio_mul_pow (a := r + (k : ℝ)) (b := (k : ℝ))
    (by positivity) (by exact_mod_cast hk) hq_pos.le (by linarith) 1 1).mul_right (1 - p)
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hmaj
  · exact mul_nonneg (steinTermWeight_nonneg (by linarith) hp1 hk (j + 1))
      (ProbabilityTheory.callPayoff_nonneg z ((k + (j + 1) : ℕ) : ℝ))
  · have hcall : ProbabilityTheory.callPayoff z ((k + (j + 1) : ℕ) : ℝ) ≤
        ((k + j + 1 : ℕ) : ℝ) := by
      have hidx : k + (j + 1) = k + j + 1 := by omega
      rw [hidx]; exact callPayoff_le_natCast hz (k + j + 1)
    calc
      steinTermWeight r p k (j + 1) * ProbabilityTheory.callPayoff z ((k + (j + 1) : ℕ) : ℝ) ≤
        steinTermWeight r p k (j + 1) * ((k + j + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hcall (steinTermWeight_nonneg (by linarith) hp1 hk (j + 1))
      _ = pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1) :=
        steinTerm1_mul_id r p hk j
      _ = (ascPoch (r + (k : ℝ)) (j + 1) / ascPoch (k : ℝ) (j + 1)) * (1 - p) ^ j * (1 - p) := by
        rw [pochRatio_def, pow_succ]; ring

private lemma nbSteinSol_eq_sub {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) (hk : 1 ≤ k) : nbSteinSol r p z k = steinTerm2 r p z k - steinTerm1 r p z k := by
  rw [nbSteinSol_of_pos hk, steinTerm1_def, steinTerm2_def]
  have hs1 := summable_steinTerm1 hr hp0 hp1 hz hk
  have hs2 := summable_steinTerm2 hr hp0 hp1 hk z
  have hsub :
      (fun m : ℕ ↦
        (ascPoch (r + (k : ℝ)) m / ascPoch ((k + 1 : ℕ) : ℝ) m) * (1 / (k : ℝ)) * (1 - p) ^ m *
          (ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) - nbCallExpectation r p z)) =
      (fun m : ℕ ↦ steinTermWeight r p k m * ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) -
        steinTermWeight r p k m * nbCallExpectation r p z) := by
    funext m; rw [steinTermWeight_def, pochRatio_def]; ring
  rw [hsub, hs1.tsum_sub hs2]; ring

/-- Decomposition of `fwdDiff (nbSteinSol r p z) k` into differences of `steinTerm1` and
`steinTerm2` for `k ≥ 1`. -/
theorem fwdDiff_nbSteinSol_eq {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) (hk : 1 ≤ k) :
    fwdDiff (nbSteinSol r p z) k =
      (steinTerm1 r p z k - steinTerm1 r p z (k + 1)) +
        (steinTerm2 r p z (k + 1) - steinTerm2 r p z k) := by
  rw [fwdDiff_def, nbSteinSol_eq_sub hr hp0 hp1 hz hk,
    nbSteinSol_eq_sub hr hp0 hp1 hz (by omega)]; ring

private lemma summable_natAdd_mul_steinTermWeight {r p : ℝ} {n : ℕ} (hr : 1 < r) (hp0 : 0 < p)
    (hp1 : p < 1) (hn : 1 ≤ n) :
    Summable (fun m : ℕ ↦ steinTermWeight r p n m * ((n + m : ℕ) : ℝ)) := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  rw [← summable_nat_add_iff 1]
  have hmaj := (summable_ascPoch_ratio_mul_pow (a := r + (n : ℝ)) (b := (n : ℝ))
    (by positivity) (by exact_mod_cast hn) hq_pos.le (by linarith) 1 1).mul_right (1 - p)
  refine hmaj.congr fun j ↦ ?_
  have hidx : n + (j + 1) = n + j + 1 := by omega
  rw [hidx, steinTerm1_mul_id r p hn j, pochRatio_def, mul_assoc, ← pow_succ]

/-- Explicit closed form for `steinTerm1 r p z n` when `n ≥ 1` and `z ≤ n`. -/
theorem steinTerm1_of_ge {r p z : ℝ} {n : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hn : 1 ≤ n) (hzn : z ≤ (n : ℝ)) :
    steinTerm1 r p z n = (1 + steinTail1 r p n) - z * steinWeightSum r p n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsplit :
      (fun m : ℕ ↦ steinTermWeight r p n m * ProbabilityTheory.callPayoff z ((n + m : ℕ) : ℝ)) =
      (fun m : ℕ ↦ steinTermWeight r p n m * ((n + m : ℕ) : ℝ) - z * steinTermWeight r p n m) := by
    funext m
    have hge : z ≤ ((n + m : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [ProbabilityTheory.callPayoff_of_ge hge]; ring
  have hs_first := summable_natAdd_mul_steinTermWeight hr hp0 hp1 hn
  rw [steinTerm1_def, steinTail1_def, steinWeightSum_def, hsplit,
    hs_first.tsum_sub ((summable_steinWeight hr hp0 hp1 hn).mul_left z),
    tsum_mul_left, hs_first.tsum_eq_zero_add]
  congr 1; congr 1
  · simp only [steinTermWeight_zero, add_zero, one_div]; exact inv_mul_cancel₀ hn_pos.ne'
  · refine tsum_congr fun j ↦ ?_
    have hidx : n + (j + 1) = n + j + 1 := by omega
    rw [hidx, steinTerm1_mul_id r p hn j]

/-! ### Stein equation verification and main error identity -/

private lemma tsum_negativeBinomialWeightReal {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' n : ℕ, TauCeti.Probability.negativeBinomialWeightReal r p n = 1 := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hgeo := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := r) (x := 1 - p)
    (by rw [abs_of_pos hq_pos]; linarith)
  have h1 : 1 - (1 - p) = p := by ring
  rw [h1] at hgeo
  have hcongr :
      HasSum (fun n : ℕ ↦ TauCeti.Probability.negativeBinomialWeightReal r p n)
        (Real.rpow p r * (1 / Real.rpow p r)) := by
    refine HasSum.congr_fun (hgeo.mul_left (Real.rpow p r)) fun n ↦ ?_
    rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr.le n]; ring
  rw [hcongr.tsum_eq, rpow_eq_hpow p r]
  have hpr : p ^ r ≠ 0 := (Real.rpow_pos_of_pos hp0 r).ne'
  field_simp

/-- **Stein Equation (`10:sess`)**: `nbSteinSol r p z` solves the negative binomial Stein equation
for `f_z(k) = (k - z)⁺` at every `k : ℕ`. -/
theorem nbSteinOp_nbSteinSol {r p z : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) (k : ℕ) :
    nbSteinOp r p (nbSteinSol r p z) k =
      ProbabilityTheory.callPayoff z (k : ℝ) - nbCallExpectation r p z := by
  have hr_pos : 0 < r := by linarith
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  cases k with
  | zero =>
    rw [nbSteinOp_zero, nbSteinSol_of_pos le_rfl]
    have hpr_pos : 0 < Real.rpow p r := Real.rpow_pos_of_pos hp0 r
    have hs_call :
        Summable (fun n : ℕ ↦
          ProbabilityTheory.callPayoff z (n : ℝ) *
            TauCeti.Probability.negativeBinomialWeightReal r p n) := by
      have hgeo := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := r + 1) (x := 1 - p)
        (by rw [abs_of_pos hq_pos]; linarith)).summable.mul_left (r * Real.rpow p r)
      have hmc_nn (n : ℕ) : 0 ≤ Ring.multichoose r n := by
        rw [multichoose_eq_ascPoch_div_factorial]
        exact div_nonneg (ascPoch_pos hr_pos n).le (by positivity)
      refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeo
      · rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le n]
        exact mul_nonneg (ProbabilityTheory.callPayoff_nonneg z (n : ℝ))
          (mul_nonneg (mul_nonneg (hmc_nn n) hpr_pos.le) (pow_nonneg hq_pos.le n))
      · rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le n]
        have hcall : ProbabilityTheory.callPayoff z (n : ℝ) ≤ r + (n : ℝ) := by
          linarith [callPayoff_le_natCast hz n]
        have hmc_rel : (r + (n : ℝ)) * Ring.multichoose r n = r * Ring.multichoose (r + 1) n := by
          rw [multichoose_eq_ascPoch_div_factorial, multichoose_eq_ascPoch_div_factorial]
          have hnum : ascPoch r n * (r + (n : ℝ)) = r * ascPoch (r + 1) n := by
            rw [← ascPoch_succ_right, ascPoch_succ_left]
          calc
            (r + (n : ℝ)) * (ascPoch r n / (n.factorial : ℝ)) =
              (ascPoch r n * (r + (n : ℝ))) / (n.factorial : ℝ) := by ring
            _ = (r * ascPoch (r + 1) n) / (n.factorial : ℝ) := by rw [hnum]
            _ = r * (ascPoch (r + 1) n / (n.factorial : ℝ)) := by ring
        calc
          ProbabilityTheory.callPayoff z (n : ℝ) *
              (Ring.multichoose r n * Real.rpow p r * (1 - p) ^ n) ≤
            (r + (n : ℝ)) * (Ring.multichoose r n * Real.rpow p r * (1 - p) ^ n) :=
            mul_le_mul_of_nonneg_right hcall
              (mul_nonneg (mul_nonneg (hmc_nn n) hpr_pos.le) (pow_nonneg hq_pos.le n))
          _ = Real.rpow p r * ((r + (n : ℝ)) * Ring.multichoose r n) * (1 - p) ^ n := by ring
          _ = r * Real.rpow p r * (Ring.multichoose (r + 1) n * (1 - p) ^ n) := by
            rw [hmc_rel]; ring
    have hs_const :
        Summable (fun n : ℕ ↦
          nbCallExpectation r p z * TauCeti.Probability.negativeBinomialWeightReal r p n) := by
      have hgeo := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := r) (x := 1 - p)
        (by rw [abs_of_pos hq_pos]; linarith)).summable.mul_left
        (nbCallExpectation r p z * Real.rpow p r)
      refine hgeo.congr fun n ↦ ?_
      rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le n]; ring
    have hsum_all :
        Summable (fun n : ℕ ↦
          (ProbabilityTheory.callPayoff z (n : ℝ) - nbCallExpectation r p z) *
            TauCeti.Probability.negativeBinomialWeightReal r p n) :=
      (hs_call.sub hs_const).congr fun n ↦ by ring
    have htsum_zero :
        ∑' n : ℕ,
          (ProbabilityTheory.callPayoff z (n : ℝ) - nbCallExpectation r p z) *
            TauCeti.Probability.negativeBinomialWeightReal r p n = 0 := by
      have hcongr :
          (∑' n : ℕ,
            (ProbabilityTheory.callPayoff z (n : ℝ) - nbCallExpectation r p z) *
              TauCeti.Probability.negativeBinomialWeightReal r p n) =
          (∑' n : ℕ, ProbabilityTheory.callPayoff z (n : ℝ) *
            TauCeti.Probability.negativeBinomialWeightReal r p n) -
          (∑' n : ℕ, nbCallExpectation r p z *
            TauCeti.Probability.negativeBinomialWeightReal r p n) := by
        rw [← hs_call.tsum_sub hs_const]; exact tsum_congr fun n ↦ by ring
      rw [hcongr, ← nbCallExpectation_eq_tsum hr_pos.le hp0 hp1.le z, tsum_mul_left,
        tsum_negativeBinomialWeightReal hr_pos hp0 hp1, mul_one, sub_self]
    rw [hsum_all.tsum_eq_zero_add] at htsum_zero
    have h0_weight : TauCeti.Probability.negativeBinomialWeightReal r p 0 = Real.rpow p r := by
      rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le 0]; simp
    have hshift_term (m : ℕ) :
        (ProbabilityTheory.callPayoff z ((m + 1 : ℕ) : ℝ) - nbCallExpectation r p z) *
          TauCeti.Probability.negativeBinomialWeightReal r p (m + 1) =
        (Real.rpow p r * ((1 - p) * r)) *
          (steinTermWeight r p 1 m *
            (ProbabilityTheory.callPayoff z ((1 + m : ℕ) : ℝ) - nbCallExpectation r p z)) := by
      rw [steinTermWeight_def, pochRatio_def]
      rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr_pos.le (m + 1),
        multichoose_eq_ascPoch_div_factorial]
      have hnum : r * ascPoch (r + ((1 : ℕ) : ℝ)) m = ascPoch r (m + 1) := by
        rw [Nat.cast_one, ← ascPoch_succ_left]
      have hidx : (1 + m : ℕ) = m + 1 := Nat.add_comm 1 m
      have htwo : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hidx, htwo, ascPoch_two_eq_factorial m, ← hnum, pow_succ']; norm_num; ring
    rw [h0_weight, tsum_congr hshift_term, tsum_mul_left, mul_assoc] at htsum_zero
    set S0 := ∑' m : ℕ, steinTermWeight r p 1 m *
      (ProbabilityTheory.callPayoff z ((1 + m : ℕ) : ℝ) - nbCallExpectation r p z)
    have hcancel : Real.rpow p r *
        ((ProbabilityTheory.callPayoff z ((0 : ℕ) : ℝ) - nbCallExpectation r p z) +
          (1 - p) * r * S0) = 0 := by linarith [htsum_zero]
    have hdiff_zero := (mul_eq_zero.mp hcancel).resolve_left hpr_pos.ne'
    have hmul_neg : (1 - p) * r * -S0 = -((1 - p) * r * S0) := by ring
    have hS0_eq :
        (∑' m : ℕ, (ascPoch (r + (1 : ℝ)) m / ascPoch ((1 + 1 : ℕ) : ℝ) m) *
          (1 / (1 : ℝ)) * (1 - p) ^ m *
          (ProbabilityTheory.callPayoff z ((1 + m : ℕ) : ℝ) - nbCallExpectation r p z)) = S0 := by
      refine tsum_congr fun m ↦ ?_; rw [steinTermWeight_def, pochRatio_def]; norm_num
    rw [Nat.cast_one, hS0_eq, hmul_neg]; linarith [hdiff_zero]
  | succ k =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    rw [nbSteinOp_def, nbSteinSol_of_pos hk1, nbSteinSol_of_pos (by omega)]
    have hs1 := summable_steinTerm1 hr hp0 hp1 hz hk1
    have hs2 := summable_steinTerm2 hr hp0 hp1 hk1 z
    have hsum_k :
        Summable (fun m : ℕ ↦ steinTermWeight r p (k + 1) m *
          (ProbabilityTheory.callPayoff z ((k + 1 + m : ℕ) : ℝ) - nbCallExpectation r p z)) :=
      (hs1.sub hs2).congr fun m ↦ by ring
    have hsum_k' :
        Summable (fun m : ℕ ↦
          (ascPoch (r + ((k + 1 : ℕ) : ℝ)) m / ascPoch ((k + 1 + 1 : ℕ) : ℝ) m) *
            (1 / ((k + 1 : ℕ) : ℝ)) * (1 - p) ^ m *
            (ProbabilityTheory.callPayoff z ((k + 1 + m : ℕ) : ℝ) - nbCallExpectation r p z)) :=
      hsum_k.congr fun m ↦ by rw [steinTermWeight_def, pochRatio_def]
    rw [hsum_k'.tsum_eq_zero_add]
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h0_term :
        ((k + 1 : ℕ) : ℝ) *
          ((ascPoch (r + ((k + 1 : ℕ) : ℝ)) 0 / ascPoch ((k + 1 + 1 : ℕ) : ℝ) 0) *
            (1 / ((k + 1 : ℕ) : ℝ)) * (1 - p) ^ 0 *
            (ProbabilityTheory.callPayoff z ((k + 1 + 0 : ℕ) : ℝ) - nbCallExpectation r p z)) =
        ProbabilityTheory.callPayoff z ((k + 1 : ℕ) : ℝ) - nbCallExpectation r p z := by
      simp only [ascPoch_zero, div_one, pow_zero, mul_one, add_zero]; field_simp
    set S1 := ∑' m : ℕ,
      (ascPoch (r + ((k + 1 : ℕ) : ℝ)) (m + 1) / ascPoch ((k + 1 + 1 : ℕ) : ℝ) (m + 1)) *
        (1 / ((k + 1 : ℕ) : ℝ)) * (1 - p) ^ (m + 1) *
        (ProbabilityTheory.callPayoff z ((k + 1 + (m + 1) : ℕ) : ℝ) - nbCallExpectation r p z)
    set S2 := ∑' m : ℕ,
      (ascPoch (r + ((k + 1 + 1 : ℕ) : ℝ)) m / ascPoch ((k + 1 + 1 + 1 : ℕ) : ℝ) m) *
        (1 / ((k + 1 + 1 : ℕ) : ℝ)) * (1 - p) ^ m *
        (ProbabilityTheory.callPayoff z ((k + 1 + 1 + m : ℕ) : ℝ) - nbCallExpectation r p z)
    have htail_term : ((k + 1 : ℕ) : ℝ) * S1 = (1 - p) * (r + ((k + 1 : ℕ) : ℝ)) * S2 := by
      dsimp [S1, S2]; rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hk2_ne : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hidx : k + 1 + (m + 1) = k + 1 + 1 + m := by omega
      rw [ascPoch_succ_shift_num r (k + 1) m, ascPoch_succ_shift_den (k + 1) m, hidx, pow_succ']
      field_simp
    calc
      (1 - p) * (r + ((k + 1 : ℕ) : ℝ)) * -S2 -
          ((k + 1 : ℕ) : ℝ) * -((ascPoch (r + ((k + 1 : ℕ) : ℝ)) 0 /
            ascPoch ((k + 1 + 1 : ℕ) : ℝ) 0) * (1 / ((k + 1 : ℕ) : ℝ)) * (1 - p) ^ 0 *
            (ProbabilityTheory.callPayoff z ((k + 1 + 0 : ℕ) : ℝ) - nbCallExpectation r p z) +
            S1) =
        ((k + 1 : ℕ) : ℝ) * ((ascPoch (r + ((k + 1 : ℕ) : ℝ)) 0 /
          ascPoch ((k + 1 + 1 : ℕ) : ℝ) 0) * (1 / ((k + 1 : ℕ) : ℝ)) * (1 - p) ^ 0 *
          (ProbabilityTheory.callPayoff z ((k + 1 + 0 : ℕ) : ℝ) - nbCallExpectation r p z)) +
          (((k + 1 : ℕ) : ℝ) * S1 - (1 - p) * (r + ((k + 1 : ℕ) : ℝ)) * S2) := by ring
      _ = ProbabilityTheory.callPayoff z ((k + 1 : ℕ) : ℝ) - nbCallExpectation r p z := by
        rw [h0_term, htail_term, sub_self, add_zero]

/-- **Main Stein Identity (`10:mb`)**: For any integrable `ℕ`-valued random variable `V`,
`|𝔼[𝒜 g_z(V)]| = |𝔼[(V - z)⁺] - 𝔼[(N_{r,p} - z)⁺]|`. -/
theorem abs_integral_nbSteinOp_nbSteinSol_eq {r p z : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → ℕ} (hV_meas : Measurable V) (hV_int : Integrable (fun ω ↦ (V ω : ℝ)) P) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (V ω) ∂P| =
      |∫ ω, ProbabilityTheory.callPayoff z (V ω : ℝ) ∂P - nbCallExpectation r p z| := by
  have hint_call : Integrable (fun ω ↦ ProbabilityTheory.callPayoff z (V ω : ℝ)) P := by
    refine (hV_int.add (integrable_const |z|)).mono'
      ((measurable_of_countable fun k : ℕ ↦ ProbabilityTheory.callPayoff z (k : ℝ)).comp
        hV_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (ProbabilityTheory.callPayoff_nonneg z (V ω : ℝ)),
      ProbabilityTheory.callPayoff_apply]
    dsimp only [Pi.add_apply]
    have hV_nonneg : (0 : ℝ) ≤ (V ω : ℝ) := Nat.cast_nonneg _
    have hz_nonneg : 0 ≤ |z| := abs_nonneg z
    apply max_le <;> linarith [neg_abs_le z]
  have heq :
      (fun ω ↦ nbSteinOp r p (nbSteinSol r p z) (V ω)) =
        (fun ω ↦ ProbabilityTheory.callPayoff z (V ω : ℝ) - nbCallExpectation r p z) := by
    funext ω; exact nbSteinOp_nbSteinSol hr hp0 hp1 hz (V ω)
  rw [heq, integral_sub hint_call (integrable_const _), integral_const, probReal_univ, one_smul]

/-! ### Lemma 2.1: Uniform bounds on `|g_z|` and `|Δ g_z|` -/

private lemma steinTerm1_nonneg {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp1 : p < 1) (hk : 1 ≤ k) :
    0 ≤ steinTerm1 r p z k :=
  tsum_nonneg fun m ↦ mul_nonneg (steinTermWeight_nonneg (by linarith) hp1 hk m)
    (ProbabilityTheory.callPayoff_nonneg z ((k + m : ℕ) : ℝ))

private lemma steinTerm1_le {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) (hk : 1 ≤ k) : steinTerm1 r p z k ≤ Real.rpow p (-(r + 1)) := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [steinTerm1_def, (summable_steinTerm1 hr hp0 hp1 hz hk).tsum_eq_zero_add]
  have h0 : steinTermWeight r p k 0 * ProbabilityTheory.callPayoff z ((k + 0 : ℕ) : ℝ) ≤ 1 := by
    simp only [steinTermWeight_zero, add_zero, one_div]
    calc
      (k : ℝ)⁻¹ * ProbabilityTheory.callPayoff z (k : ℝ) ≤ (k : ℝ)⁻¹ * (k : ℝ) :=
        mul_le_mul_of_nonneg_left (callPayoff_le_natCast hz k) (by positivity)
      _ = 1 := inv_mul_cancel₀ hk_pos.ne'
  have htail_le :
      (∑' j : ℕ, steinTermWeight r p k (j + 1) *
          ProbabilityTheory.callPayoff z ((k + (j + 1) : ℕ) : ℝ)) ≤
        ∑' j : ℕ, pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1) := by
    have hs_lhs := (summable_nat_add_iff 1).mpr (summable_steinTerm1 hr hp0 hp1 hz hk)
    have hs_rhs :
        Summable (fun j : ℕ ↦ pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1)) :=
      ((summable_ascPoch_ratio_mul_pow (a := r + (k : ℝ)) (b := (k : ℝ))
        (by positivity) (by exact_mod_cast hk) hq_pos.le (by linarith) 1 1).mul_right
        (1 - p)).congr fun j ↦ by rw [pochRatio_def, mul_assoc, ← pow_succ]
    refine hs_lhs.tsum_le_tsum (fun j ↦ ?_) hs_rhs
    have hcall : ProbabilityTheory.callPayoff z ((k + (j + 1) : ℕ) : ℝ) ≤
        ((k + j + 1 : ℕ) : ℝ) := by
      have hidx : k + (j + 1) = k + j + 1 := by omega
      rw [hidx]; exact callPayoff_le_natCast hz (k + j + 1)
    calc
      steinTermWeight r p k (j + 1) * ProbabilityTheory.callPayoff z ((k + (j + 1) : ℕ) : ℝ) ≤
        steinTermWeight r p k (j + 1) * ((k + j + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hcall (steinTermWeight_nonneg (by linarith) hp1 hk (j + 1))
      _ = pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1) :=
        steinTerm1_mul_id r p hk j
  have hpoc := pochhammerTailBound_one hr hp0 hp1 hk
  have hpoc' :
      (∑' j : ℕ, pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1)) ≤
        Real.rpow p (-(r + 1)) - 1 := by
    refine hpoc.trans_eq' ?_; exact tsum_congr fun j ↦ by rw [pochRatio_def]
  linarith

/-- Non-negativity of `steinTerm2 r p z k` for `r > 1`, `p < 1`, and `k ≥ 1`. -/
theorem steinTerm2_nonneg {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp1 : p < 1) (hk : 1 ≤ k) :
    0 ≤ steinTerm2 r p z k :=
  tsum_nonneg fun m ↦ mul_nonneg (steinTermWeight_nonneg (by linarith) hp1 hk m)
    (nbCallExpectation_nonneg r p z)

/-- Algebraic identity `((p^{-r} - 1) / (r (1 - p))) * (r (1 - p) / p) = p^{-(r+1)} - p⁻¹`. -/
theorem rpow_neg_r_sub_one_div {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1) :
    ((Real.rpow p (-r) - 1) / (r * (1 - p))) * (r * (1 - p) / p) =
      Real.rpow p (-(r + 1)) - p⁻¹ := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hq_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hp_ne : p ≠ 0 := hp0.ne'
  have hpow_rel : Real.rpow p (-(r + 1)) = Real.rpow p (-r) / p := by
    rw [rpow_eq_hpow p (-(r + 1)), rpow_eq_hpow p (-r)]
    have harg : -(r + 1) = (-r) + (-1) := by ring
    rw [harg, Real.rpow_add hp0 (-r) (-1), Real.rpow_neg_one p, div_eq_mul_inv]
  rw [hpow_rel]; field_simp

/-- Uniform upper bound on `steinWeightSum r p k` for `k ≥ 1`. -/
theorem steinWeightSum_le_of_one_le {r p : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 1 ≤ k) : steinWeightSum r p k ≤ (Real.rpow p (-r) - 1) / (r * (1 - p)) := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [steinWeightSum_def, (summable_steinWeight hr hp0 hp1 hk).tsum_eq_zero_add]
  have h0 : steinTermWeight r p k 0 ≤ 1 := by
    simp only [steinTermWeight_zero, one_div]; exact inv_le_one_of_one_le₀ hk1_ge
  have htail :
      (∑' j : ℕ, steinTermWeight r p k (j + 1)) ≤
        ∑' j : ℕ, pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) * (1 - p) ^ (j + 1) := by
    have hs_lhs := (summable_nat_add_iff 1).mpr (summable_steinWeight hr hp0 hp1 hk)
    have hs_rhs :
        Summable (fun j : ℕ ↦
          pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) * (1 - p) ^ (j + 1)) :=
      ((summable_ascPoch_ratio_mul_pow (a := r + (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
        (by positivity) (by exact_mod_cast (by omega : (1 : ℕ) ≤ k + 1))
        hq_pos.le (by linarith) 1 1).mul_right (1 - p)).congr fun j ↦ by
        rw [pochRatio_def, mul_assoc, ← pow_succ]
    refine hs_lhs.tsum_le_tsum (fun j ↦ ?_) hs_rhs
    have hcoeff : steinTermWeight r p k (j + 1) =
        (1 / (k : ℝ)) *
          (pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) * (1 - p) ^ (j + 1)) := by
      rw [steinTermWeight_def]; ring
    rw [hcoeff]
    exact mul_le_of_le_one_left
      (mul_nonneg (pochRatio_nonneg (by positivity) (by positivity) (j + 1))
        (pow_nonneg hq_pos.le (j + 1))) (by rw [one_div]; exact inv_le_one_of_one_le₀ hk1_ge)
  have hpoc := pochhammerTailBound_two hr hp0 hp1 hk
  have hpoc' :
      (∑' j : ℕ, pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) * (1 - p) ^ (j + 1)) ≤
        (Real.rpow p (-r) - 1) / (r * (1 - p)) - 1 := by
    refine hpoc.trans_eq' ?_; exact tsum_congr fun j ↦ by rw [pochRatio_def]
  linarith

private lemma steinTerm2_le_uniform {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) (hk : 1 ≤ k) : steinTerm2 r p z k ≤ Real.rpow p (-(r + 1)) - p⁻¹ := by
  have hpr_sub1 : 0 ≤ Real.rpow p (-r) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp0 hp1.le (by linarith))
  rw [steinTerm2_def, tsum_mul_right]
  calc
    steinWeightSum r p k * nbCallExpectation r p z ≤
      ((Real.rpow p (-r) - 1) / (r * (1 - p))) * (r * (1 - p) / p) :=
      mul_le_mul (steinWeightSum_le_of_one_le hr hp0 hp1 hk)
        (nbCallExpectation_le_uniform hr hp0 hp1 hz) (nbCallExpectation_nonneg r p z)
        (by positivity)
    _ = Real.rpow p (-(r + 1)) - p⁻¹ := rpow_neg_r_sub_one_div (by linarith) hp0 hp1

private lemma steinWeightSum_antitone_step {r p : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p)
    (hp1 : p < 1) (hk : 1 ≤ k) : steinWeightSum r p (k + 1) ≤ steinWeightSum r p k := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  rw [steinWeightSum_def, steinWeightSum_def]
  refine (summable_steinWeight hr hp0 hp1 (by omega)).tsum_le_tsum (fun m ↦ ?_)
    (summable_steinWeight hr hp0 hp1 hk)
  rw [steinTermWeight_def, steinTermWeight_def]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le m)
  have hk_inv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
    refine one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < k)) ?_; push_cast; linarith
  exact mul_le_mul (ascPoch_shift_ratio_step hr hk m) hk_inv (by positivity)
    (pochRatio_nonneg (by positivity) (by positivity) m)

/-- Antitonicity of `steinTerm2 r p z` in `k ≥ 1`. -/
theorem steinTerm2_antitone_step {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 1 ≤ k) : steinTerm2 r p z (k + 1) ≤ steinTerm2 r p z k := by
  rw [steinTerm2_def, steinTerm2_def, tsum_mul_right, tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (steinWeightSum_antitone_step hr hp0 hp1 hk)
    (nbCallExpectation_nonneg r p z)

/-- **Lemma 2.1 (i)**: Uniform upper bound `|g_z(k)| ≤ p^{-(r+1)}` for all `k ≥ 0` and `z ≥ 0`. -/
theorem abs_nbSteinSol_le {r p z : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hz : 0 ≤ z)
    (k : ℕ) : |nbSteinSol r p z k| ≤ Real.rpow p (-(r + 1)) := by
  have hp_rpow_pos : 0 < Real.rpow p (-(r + 1)) := Real.rpow_pos_of_pos hp0 (-(r + 1))
  cases k with
  | zero => rw [nbSteinSol_zero, abs_zero]; exact hp_rpow_pos.le
  | succ k =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    rw [nbSteinSol_eq_sub hr hp0 hp1 hz hk1, abs_le]
    have h1_nonneg := steinTerm1_nonneg (z := z) hr hp1 hk1
    have h1_le := steinTerm1_le hr hp0 hp1 hz hk1
    have h2_nonneg := steinTerm2_nonneg (z := z) hr hp1 hk1
    have h2_le := steinTerm2_le_uniform hr hp0 hp1 hz hk1
    have hpinv_pos : 0 < p⁻¹ := inv_pos.mpr hp0
    constructor <;> linarith

/-- **Lemma 2.1 (ii)**: Uniform upper bound `|Δ g_z(k)| ≤ 2 p^{-(r+1)} - p^{-1}` for all `k ≥ 0`
and `z ≥ 0`. -/
theorem abs_fwdDiff_nbSteinSol_le {r p z : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) (k : ℕ) : |fwdDiff (nbSteinSol r p z) k| ≤ 2 * Real.rpow p (-(r + 1)) - p⁻¹ := by
  cases k with
  | zero =>
    rw [fwdDiff_def, zero_add, nbSteinSol_zero, sub_zero]
    have h1 := abs_nbSteinSol_le hr hp0 hp1 hz 1
    have hpinv_le : p⁻¹ ≤ Real.rpow p (-(r + 1)) := by
      rw [← Real.rpow_neg_one p]; exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
    linarith
  | succ k =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    rw [fwdDiff_nbSteinSol_eq hr hp0 hp1 hz hk1]
    have h1a := steinTerm1_nonneg (z := z) hr hp1 hk1
    have h1b := steinTerm1_le hr hp0 hp1 hz hk1
    have h1c := steinTerm1_nonneg (z := z) hr hp1 (by omega : 1 ≤ k + 2)
    have h1d := steinTerm1_le hr hp0 hp1 hz (by omega : 1 ≤ k + 2)
    have h2a := steinTerm2_nonneg (z := z) hr hp1 hk1
    have h2b := steinTerm2_le_uniform hr hp0 hp1 hz hk1
    have h2c := steinTerm2_nonneg (z := z) hr hp1 (by omega : 1 ≤ k + 2)
    have h2d := steinTerm2_antitone_step (z := z) hr hp0 hp1 hk1
    have habs1 : |steinTerm1 r p z (k + 1) - steinTerm1 r p z (k + 1 + 1)| ≤
        Real.rpow p (-(r + 1)) := by rw [abs_le]; constructor <;> linarith
    have habs2 : |steinTerm2 r p z (k + 1 + 1) - steinTerm2 r p z (k + 1)| ≤
        Real.rpow p (-(r + 1)) - p⁻¹ := by rw [abs_of_nonpos (by linarith)]; linarith
    calc
      |(steinTerm1 r p z (k + 1) - steinTerm1 r p z (k + 1 + 1)) +
          (steinTerm2 r p z (k + 1 + 1) - steinTerm2 r p z (k + 1))| ≤
        |steinTerm1 r p z (k + 1) - steinTerm1 r p z (k + 1 + 1)| +
          |steinTerm2 r p z (k + 1 + 1) - steinTerm2 r p z (k + 1)| := abs_add_le _ _
      _ ≤ Real.rpow p (-(r + 1)) + (Real.rpow p (-(r + 1)) - p⁻¹) := add_le_add habs1 habs2
      _ = 2 * Real.rpow p (-(r + 1)) - p⁻¹ := by ring

/-! ### Non-positivity of `Δ g_z` -/

private lemma steinTermWeight_succ_step (r p : ℝ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((n + m + 1 : ℕ) : ℝ) * steinTermWeight r p n (m + 1) =
      (1 - p) * (r + ((n + m : ℕ) : ℝ)) * steinTermWeight r p n m := by
  rw [steinTermWeight_def, steinTermWeight_def, pochRatio_def, pochRatio_def,
    ascPoch_succ_right (r + (n : ℝ)) m, ascPoch_succ_right ((n + 1 : ℕ) : ℝ) m, pow_succ]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hden_ne : ascPoch ((n + 1 : ℕ) : ℝ) m ≠ 0 := (ascPoch_pos (by positivity) m).ne'
  have hsum_ne : ((n + 1 : ℕ) : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hidx1 : ((n + 1 : ℕ) : ℝ) + (m : ℝ) = ((n + m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hidx2 : r + (n : ℝ) + (m : ℝ) = r + ((n + m : ℕ) : ℝ) := by push_cast; ring
  rw [hidx1, hidx2]
  field_simp

private lemma p_mul_one_add_steinTail1_eq {r p : ℝ} {n : ℕ} (hr : 1 < r) (hp0 : 0 < p)
    (hp1 : p < 1) (hn : 1 ≤ n) :
    p * (1 + steinTail1 r p n) = 1 + r * (1 - p) * steinWeightSum r p n := by
  have hs_u := summable_natAdd_mul_steinTermWeight hr hp0 hp1 hn
  have hs_u_shift :
      Summable (fun m : ℕ ↦ steinTermWeight r p n (m + 1) * ((n + (m + 1) : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hs_u
  have hs_w := summable_steinWeight hr hp0 hp1 hn
  have hs_q : Summable (fun m : ℕ ↦ r * (1 - p) * steinTermWeight r p n m) :=
    hs_w.mul_left (r * (1 - p))
  have hpt (m : ℕ) :
      p * (steinTermWeight r p n m * ((n + m : ℕ) : ℝ)) =
        (steinTermWeight r p n m * ((n + m : ℕ) : ℝ) -
          steinTermWeight r p n (m + 1) * ((n + (m + 1) : ℕ) : ℝ)) +
          r * (1 - p) * steinTermWeight r p n m := by
    have hidx : n + (m + 1) = n + m + 1 := by omega
    rw [hidx]
    have hstep := steinTermWeight_succ_step r p hn m
    have hstep' : steinTermWeight r p n (m + 1) * ((n + m + 1 : ℕ) : ℝ) =
        (1 - p) * (r + ((n + m : ℕ) : ℝ)) * steinTermWeight r p n m := by
      linarith [hstep]
    linarith [hstep']
  have htsum_eq :
      p * ∑' m : ℕ, steinTermWeight r p n m * ((n + m : ℕ) : ℝ) =
        ∑' m : ℕ,
          ((steinTermWeight r p n m * ((n + m : ℕ) : ℝ) -
            steinTermWeight r p n (m + 1) * ((n + (m + 1) : ℕ) : ℝ)) +
            r * (1 - p) * steinTermWeight r p n m) := by
    rw [← tsum_mul_left]; exact tsum_congr hpt
  have htele :
      (∑' m : ℕ,
        (steinTermWeight r p n m * ((n + m : ℕ) : ℝ) -
          steinTermWeight r p n (m + 1) * ((n + (m + 1) : ℕ) : ℝ))) = 1 := by
    rw [hs_u.tsum_sub hs_u_shift, hs_u.tsum_eq_zero_add, add_sub_cancel_right]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [steinTermWeight_zero, add_zero, one_div]; exact inv_mul_cancel₀ hn_ne
  have hlhs :
      (∑' m : ℕ, steinTermWeight r p n m * ((n + m : ℕ) : ℝ)) = 1 + steinTail1 r p n := by
    rw [hs_u.tsum_eq_zero_add, steinTail1_def]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    congr 1
    · simp only [steinTermWeight_zero, add_zero, one_div]; exact inv_mul_cancel₀ hn_ne
    · refine tsum_congr fun j ↦ ?_
      have hidx : n + (j + 1) = n + j + 1 := by omega
      rw [hidx, steinTerm1_mul_id r p hn j]
  rw [hlhs, (hs_u.sub hs_u_shift).tsum_add hs_q, htele, tsum_mul_left,
    ← steinWeightSum_def] at htsum_eq
  exact htsum_eq

private lemma nbMean_le_nbCallExpectation_add {r p z : ℝ} (hr : 1 < r) (hp0 : 0 < p)
    (hp1 : p < 1) : r * (1 - p) / p ≤ nbCallExpectation r p z + z := by
  let μ := TauCeti.Probability.negativeBinomialMeasure r p
  have hr_pos : 0 < r := by linarith
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr_pos.le hp0 hp1.le
  have hint_cast := integrable_natCast_negativeBinomialMeasure hr_pos.le hp0 hp1.le
  have hint_call := integrable_callPayoff_negativeBinomialMeasure r p z
  have hmean : (∫ k : ℕ, (k : ℝ) ∂μ) = r * (1 - p) / p := by
    have hmap :=
      integral_map (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
        continuous_id.aestronglyMeasurable (μ := μ)
    simpa only [id_eq] using
      hmap.symm.trans (TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure
        hr_pos.le hp0 hp1.le)
  have hmono :
      (∫ k : ℕ, (k : ℝ) ∂μ) ≤ ∫ k : ℕ, (ProbabilityTheory.callPayoff z (k : ℝ) + z) ∂μ := by
    refine integral_mono hint_cast (hint_call.add (integrable_const z)) fun k ↦ ?_
    rw [ProbabilityTheory.callPayoff_apply]
    linarith [le_max_left ((k : ℝ) - z) 0]
  rw [hmean, integral_add hint_call (integrable_const z), integral_const, probReal_univ,
    smul_eq_mul, one_mul, ← nbCallExpectation_def] at hmono
  exact hmono

private lemma negativeBinomialWeightReal_step {r : ℝ} (p : ℝ) (hr : 0 < r) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * TauCeti.Probability.negativeBinomialWeightReal r p (j + 1) =
      (1 - p) * (r + (j : ℝ)) * TauCeti.Probability.negativeBinomialWeightReal r p j := by
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr.le (j + 1),
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr.le j,
    multichoose_eq_ascPoch_div_factorial, multichoose_eq_ascPoch_div_factorial,
    ascPoch_succ_right, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Monotonicity of the Stein Solution**: The first forward difference
`(Δ g_z)(k) = g_z(k + 1) - g_z(k)` of `nbSteinSol r p z` is non-positive for all `k : ℕ` when
`1 < r`, `0 < p < 1`, and `z ≥ 0`. -/
theorem fwdDiff_nbSteinSol_nonpos {r p z : ℝ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz : 0 ≤ z) (k : ℕ) : fwdDiff (nbSteinSol r p z) k ≤ 0 := by
  have hr_pos : 0 < r := by linarith
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  cases k with
  | zero =>
    rw [fwdDiff_def, zero_add, nbSteinSol_zero, sub_zero]
    have hste := nbSteinOp_nbSteinSol hr hp0 hp1 hz 0
    rw [nbSteinOp_zero, ProbabilityTheory.callPayoff_of_le (by simpa using hz), zero_sub] at hste
    have h_le : (1 - p) * r * nbSteinSol r p z 1 ≤ 0 := by
      linarith [nbCallExpectation_nonneg r p z]
    exact nonpos_of_mul_nonpos_right h_le (mul_pos hq_pos hr_pos)
  | succ k =>
    by_cases hkz : z ≤ ((k + 1 : ℕ) : ℝ)
    · have hsol_eq (n : ℕ) (hn : 1 ≤ n) (hzn : z ≤ (n : ℝ)) :
          nbSteinSol r p z n =
            (nbCallExpectation r p z + z - r * (1 - p) / p) * steinWeightSum r p n - 1 / p := by
        rw [nbSteinSol_eq_sub hr hp0 hp1 hz hn, steinTerm2_def, tsum_mul_right,
          ← steinWeightSum_def, steinTerm1_of_ge hr hp0 hp1 hn hzn]
        have htail := p_mul_one_add_steinTail1_eq (n := n) hr hp0 hp1 hn
        have hp_ne : p ≠ 0 := hp0.ne'
        have hone_add : 1 + steinTail1 r p n =
            1 / p + (r * (1 - p) / p) * steinWeightSum r p n := by
          field_simp; linarith [htail]
        rw [hone_add]; ring
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      have hzk1 : z ≤ ((k + 1 + 1 : ℕ) : ℝ) := by push_cast at hkz ⊢; linarith
      rw [fwdDiff_def, hsol_eq (k + 1) hk1 hkz, hsol_eq (k + 1 + 1) (by omega) hzk1]
      have hdiff_eq :
          ((nbCallExpectation r p z + z - r * (1 - p) / p) * steinWeightSum r p (k + 1 + 1) -
              1 / p) -
            ((nbCallExpectation r p z + z - r * (1 - p) / p) * steinWeightSum r p (k + 1) -
              1 / p) =
          (nbCallExpectation r p z + z - r * (1 - p) / p) *
            (steinWeightSum r p (k + 1 + 1) - steinWeightSum r p (k + 1)) := by ring
      rw [hdiff_eq]
      have hcoeff_nn : 0 ≤ nbCallExpectation r p z + z - r * (1 - p) / p :=
        sub_nonneg.mpr (nbMean_le_nbCallExpectation_add hr hp0 hp1)
      have hsum_np : steinWeightSum r p (k + 1 + 1) - steinWeightSum r p (k + 1) ≤ 0 :=
        sub_nonpos.mpr (steinWeightSum_antitone_step hr hp0 hp1 hk1)
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hsum_np
    · push Not at hkz
      let g := nbSteinSol r p z
      let w : ℕ → ℝ := TauCeti.Probability.negativeBinomialWeightReal r p
      have hw_pos (j : ℕ) : 0 < w j :=
        (TauCeti.Probability.negativeBinomialWeightReal_pos_iff hr_pos.le hp0 hp1.le j).mpr
          (Or.inr ⟨hr_pos, hp1⟩)
      have htel (n : ℕ) (hn : n ≤ k + 2) :
          (n : ℝ) * w n * g n = -nbCallExpectation r p z * ∑ j ∈ Finset.range n, w j := by
        have hstep (j : ℕ) (hj : j ∈ Finset.range n) :
            ((j + 1 : ℕ) : ℝ) * w (j + 1) * g (j + 1) - (j : ℝ) * w j * g j =
              -nbCallExpectation r p z * w j := by
          have hj_le : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
            have := Finset.mem_range.mp hj
            exact_mod_cast (by omega : j ≤ k + 1)
          have hcall0 : ProbabilityTheory.callPayoff z (j : ℝ) = 0 :=
            ProbabilityTheory.callPayoff_of_le (hj_le.trans hkz.le)
          have hop := nbSteinOp_nbSteinSol hr hp0 hp1 hz j
          rw [nbSteinOp_def, hcall0, zero_sub] at hop
          have hmul : w j * ((1 - p) * (r + (j : ℝ)) * g (j + 1) - (j : ℝ) * g j) =
              w j * -nbCallExpectation r p z := congrArg (w j * ·) hop
          have hstep_w := negativeBinomialWeightReal_step p hr_pos j
          change ((j + 1 : ℕ) : ℝ) * w (j + 1) = (1 - p) * (r + (j : ℝ)) * w j at hstep_w
          calc
            ((j + 1 : ℕ) : ℝ) * w (j + 1) * g (j + 1) - (j : ℝ) * w j * g j =
              ((1 - p) * (r + (j : ℝ)) * w j) * g (j + 1) - (j : ℝ) * w j * g j := by
              rw [hstep_w]
            _ = w j * ((1 - p) * (r + (j : ℝ)) * g (j + 1) - (j : ℝ) * g j) := by ring
            _ = -nbCallExpectation r p z * w j := by rw [hmul]; ring
        have hsum := Finset.sum_range_sub (fun j ↦ (j : ℝ) * w j * g j) n
        have hsub0 : (n : ℝ) * w n * g n - (0 : ℝ) * w 0 * g 0 = (n : ℝ) * w n * g n := by ring
        rw [← hsub0, ← Nat.cast_zero, ← hsum, Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      have h1 := htel (k + 1) (by omega)
      have h2 := htel (k + 2) (by omega)
      let S : ℝ := ∑ j ∈ Finset.range (k + 1), w j
      have hS_pos : 0 < S :=
        lt_of_lt_of_le (hw_pos 0)
          (Finset.single_le_sum (fun j _ ↦ (hw_pos j).le) (Finset.mem_range.mpr (by omega)))
      have hS_succ : ∑ j ∈ Finset.range (k + 2), w j = S + w (k + 1) := by
        rw [Finset.sum_range_succ]
      have h_ineq_raw : ((1 - p) * r - p * ((k + 1 : ℕ) : ℝ)) * S ≤
          ((k + 1 : ℕ) : ℝ) * w (k + 1) := by
        have hsum_w :
            ∑ j ∈ Finset.range (k + 1), ((1 - p) * r - p * (j : ℝ)) * w j =
              ((k + 1 : ℕ) : ℝ) * w (k + 1) := by
          have hpt (j : ℕ) :
              ((1 - p) * r - p * (j : ℝ)) * w j =
                ((j + 1 : ℕ) : ℝ) * w (j + 1) - (j : ℝ) * w j := by
            have hstep_w := negativeBinomialWeightReal_step p hr_pos j
            change ((j + 1 : ℕ) : ℝ) * w (j + 1) = (1 - p) * (r + (j : ℝ)) * w j at hstep_w
            linarith
          rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_range_sub (fun j ↦ (j : ℝ) * w j)]
          simp
        rw [← hsum_w, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hj).le
        exact mul_le_mul_of_nonneg_right (by nlinarith) (hw_pos j).le
      have hkey :
          S * ((1 - p) * (r + ((k + 1 : ℕ) : ℝ))) ≤ (S + w (k + 1)) * ((k + 1 : ℕ) : ℝ) := by
        linarith
      have hstep_k := negativeBinomialWeightReal_step p hr_pos (k + 1)
      change ((k + 2 : ℕ) : ℝ) * w (k + 2) =
          (1 - p) * (r + ((k + 1 : ℕ) : ℝ)) * w (k + 1) at hstep_k
      let A : ℝ := ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * w (k + 1) * w (k + 2)
      have hA_pos : 0 < A := by
        dsimp [A]; positivity [hw_pos (k + 1), hw_pos (k + 2)]
      have hA_diff :
          A * fwdDiff g (k + 1) =
            -nbCallExpectation r p z * w (k + 1) *
              ((S + w (k + 1)) * ((k + 1 : ℕ) : ℝ) - S * ((1 - p) * (r + ((k + 1 : ℕ) : ℝ)))) := by
        rw [fwdDiff_def]
        have h1' : ((k + 1 : ℕ) : ℝ) * w (k + 1) * g (k + 1) = -nbCallExpectation r p z * S := h1
        have h2' : ((k + 2 : ℕ) : ℝ) * w (k + 2) * g (k + 2) =
            -nbCallExpectation r p z * (S + w (k + 1)) := by rwa [hS_succ] at h2
        calc
          A * (g (k + 1 + 1) - g (k + 1)) =
            ((k + 1 : ℕ) : ℝ) * w (k + 1) * (((k + 2 : ℕ) : ℝ) * w (k + 2) * g (k + 2)) -
              ((k + 2 : ℕ) : ℝ) * w (k + 2) * (((k + 1 : ℕ) : ℝ) * w (k + 1) * g (k + 1)) := by
            dsimp [A]; ring
          _ = ((k + 1 : ℕ) : ℝ) * w (k + 1) * (-nbCallExpectation r p z * (S + w (k + 1))) -
              ((1 - p) * (r + ((k + 1 : ℕ) : ℝ)) * w (k + 1)) * (-nbCallExpectation r p z * S) := by
            rw [h2', h1', hstep_k]
          _ = -nbCallExpectation r p z * w (k + 1) *
              ((S + w (k + 1)) * ((k + 1 : ℕ) : ℝ) - S * ((1 - p) * (r + ((k + 1 : ℕ) : ℝ)))) := by
            ring
      have hprod_np : A * fwdDiff g (k + 1) ≤ 0 := by
        rw [hA_diff]
        have hE_nn : 0 ≤ nbCallExpectation r p z := nbCallExpectation_nonneg r p z
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hE_nn) (hw_pos (k + 1)).le)
          (sub_nonneg.mpr hkey)
      exact nonpos_of_mul_nonpos_right hprod_np hA_pos

end Papers.arxiv_2105_07191
end
