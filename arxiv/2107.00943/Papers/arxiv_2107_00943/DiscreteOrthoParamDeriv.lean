module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semyon Yakubovich, "Discrete orthogonal
   polynomials associated with Macdonald function", arXiv:2107.00943,
   https://arxiv.org/abs/2107.00943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_00943.DiscreteOrthoRecurrence
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parameter Differentiability of Discrete Orthonormal Polynomials

This module establishes parameter differentiability with respect to a real parameter $s$ for
parameter-dependent families of admissible discrete weights $s \mapsto w(s, \cdot)$ whose algebraic
power moments are differentiable at $s_0$.

We prove differentiability at $s_0$ of:
* every coefficient of the monic Gram–Schmidt polynomials `discreteMonicOrthoPoly (w s) n`;
* the monic squared norms;
* every coefficient of the normalized discrete orthonormal polynomials `discreteOrthoPoly (w s) n`;
* the top three coefficients $a_n(s), b_n(s), c_n(s)$ and recurrence coefficients $A_n(s), B_n(s)$;
* the pointwise evaluations $s \mapsto P_n(x; s)$ together with their explicit derivative formula.

Finally, we supply concrete positive, negative, and parameter-differentiability non-vacuity
witnesses on exponential/Poisson and geometric discrete weights.

## Main declarations

* `Papers.«arxiv-2107.00943».differentiableAt_coeff_discreteMonicOrthoPoly`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteInner_discreteMonicOrthoPoly_self`:
  parameter differentiability of monic orthogonal polynomial coefficients and squared norms.
* `Papers.«arxiv-2107.00943».differentiableAt_coeff_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteLeadCoeff`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteSubleadCoeff`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteSubsubleadCoeff`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteRecA`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteRecB`: parameter differentiability of
  normalized orthonormal polynomial coefficients and three-term recurrence coefficients.
* `Papers.«arxiv-2107.00943».hasDerivAt_eval_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».differentiableAt_eval_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».deriv_eval_discreteOrthoPoly`: parameter derivative of pointwise
  evaluations $s \mapsto P_n(x; s)$.
* `Papers.«arxiv-2107.00943».isAdmissibleDiscreteWeight_half_pow_div_factorial`,
  `Papers.«arxiv-2107.00943».isAdmissibleDiscreteWeight_pow`,
  `Papers.«arxiv-2107.00943».not_isAdmissibleDiscreteWeight_zero`,
  `Papers.«arxiv-2107.00943».differentiableAt_coeff_discreteOrthoPoly_pow_half`: non-vacuity
  witnesses for weight admissibility and parameter differentiability.

## Source correspondence

`main.tex` (`arXiv:2107.00943`):
* Parameter regularity used in Eqs. `(2.19)`--`(2.41)`:
  `Papers.«arxiv-2107.00943».differentiableAt_coeff_discreteMonicOrthoPoly`,
  `Papers.«arxiv-2107.00943».differentiableAt_coeff_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteLeadCoeff`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteSubleadCoeff`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteSubsubleadCoeff`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteRecA`,
  `Papers.«arxiv-2107.00943».differentiableAt_discreteRecB`,
  `Papers.«arxiv-2107.00943».hasDerivAt_eval_discreteOrthoPoly`,
  `Papers.«arxiv-2107.00943».deriv_eval_discreteOrthoPoly`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Filter Polynomial
open scoped Polynomial Topology

namespace Papers.arxiv_2107_00943

/-! ### Section 4: Parameter differentiability of `discreteOrthoPoly` coefficients -/

section ParamDeriv

variable {w : ℝ → ℕ → ℝ} {s₀ : ℝ}
  (hw : ∀ᶠ s in 𝓝 s₀, IsAdmissibleDiscreteWeight (w s))
  (hmom : ∀ m : ℕ, DifferentiableAt ℝ (fun s ↦ ∑' k : ℕ, (k : ℝ) ^ m * w s k) s₀)

include hw hmom

private lemma differentiableAt_discreteInner_of_coeff {P Q : ℝ → ℝ[X]} {d e : ℕ}
    (hP_deg : ∀ᶠ s in 𝓝 s₀, (P s).natDegree ≤ d)
    (hQ_deg : ∀ᶠ s in 𝓝 s₀, (Q s).natDegree ≤ e)
    (hP_diff : ∀ i ≤ d, DifferentiableAt ℝ (fun s ↦ (P s).coeff i) s₀)
    (hQ_diff : ∀ j ≤ e, DifferentiableAt ℝ (fun s ↦ (Q s).coeff j) s₀) :
    DifferentiableAt ℝ (fun s ↦ discreteInner (w s) (P s) (Q s)) s₀ := by
  have hev : (fun s ↦ discreteInner (w s) (P s) (Q s)) =ᶠ[𝓝 s₀]
      fun s ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (P s).coeff i * (Q s).coeff j * ∑' k : ℕ, (k : ℝ) ^ (i + j) * w s k := by
    filter_upwards [hw, hP_deg, hQ_deg] with s hws hPd hQe
    exact discreteInner_eq_sum_moments_of_natDegree_le hws hPd hQe
  have hsum : DifferentiableAt ℝ
      (fun s ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (P s).coeff i * (Q s).coeff j * ∑' k : ℕ, (k : ℝ) ^ (i + j) * w s k) s₀ := by
    refine DifferentiableAt.fun_sum fun i hi ↦ DifferentiableAt.fun_sum fun j hj ↦ ?_
    exact ((hP_diff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).mul
      (hQ_diff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).mul (hmom (i + j))
  exact hsum.congr_of_eventuallyEq hev

/-- Parameter differentiability of each coefficient of `discreteMonicOrthoPoly (w s) n` at `s₀`. -/
theorem differentiableAt_coeff_discreteMonicOrthoPoly (n j : ℕ) :
    DifferentiableAt ℝ (fun s ↦ (discreteMonicOrthoPoly (w s) n).coeff j) s₀ := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    have hw0 : IsAdmissibleDiscreteWeight (w s₀) := hw.self_of_nhds
    have heq : (fun s ↦ (discreteMonicOrthoPoly (w s) n).coeff j) =
        fun s ↦ (X ^ n : ℝ[X]).coeff j -
          ∑ r ∈ (Finset.range n).attach,
            (discreteInner (w s) (X ^ n) (discreteMonicOrthoPoly (w s) r.1) /
              discreteInner (w s) (discreteMonicOrthoPoly (w s) r.1)
                (discreteMonicOrthoPoly (w s) r.1)) *
            (discreteMonicOrthoPoly (w s) r.1).coeff j := by
      ext s
      rw [discreteMonicOrthoPoly_def, coeff_sub, ← Finset.sum_attach (Finset.range n)]
      simp_rw [← lcoeff_apply, map_sum, lcoeff_apply, coeff_C_mul]
    rw [heq]
    refine (differentiableAt_const _).sub (DifferentiableAt.fun_sum fun r _ ↦ ?_)
    have hr : r.1 < n := Finset.mem_range.mp r.2
    have hnum : DifferentiableAt ℝ
        (fun s ↦ discreteInner (w s) (X ^ n) (discreteMonicOrthoPoly (w s) r.1)) s₀ :=
      differentiableAt_discreteInner_of_coeff (d := n) (e := r.1) hw hmom
        (Eventually.of_forall fun _ ↦ by simp)
        (Eventually.of_forall fun s ↦ le_of_eq (natDegree_discreteMonicOrthoPoly (w s) r.1))
        (fun _ _ ↦ differentiableAt_const _) (fun k _ ↦ ih r.1 hr k)
    have hden : DifferentiableAt ℝ
        (fun s ↦ discreteInner (w s) (discreteMonicOrthoPoly (w s) r.1)
          (discreteMonicOrthoPoly (w s) r.1)) s₀ :=
      differentiableAt_discreteInner_of_coeff (d := r.1) (e := r.1) hw hmom
        (Eventually.of_forall fun s ↦ le_of_eq (natDegree_discreteMonicOrthoPoly (w s) r.1))
        (Eventually.of_forall fun s ↦ le_of_eq (natDegree_discreteMonicOrthoPoly (w s) r.1))
        (fun k _ ↦ ih r.1 hr k) (fun k _ ↦ ih r.1 hr k)
    have hden_ne : discreteInner (w s₀) (discreteMonicOrthoPoly (w s₀) r.1)
        (discreteMonicOrthoPoly (w s₀) r.1) ≠ 0 :=
      (discreteInner_discreteMonicOrthoPoly_self_pos hw0 r.1).ne'
    exact (hnum.div hden hden_ne).mul (ih r.1 hr j)

/-- Parameter differentiability of the monic squared norm
`discreteInner (w s) (discreteMonicOrthoPoly (w s) n) (discreteMonicOrthoPoly (w s) n)` at `s₀`. -/
theorem differentiableAt_discreteInner_discreteMonicOrthoPoly_self (n : ℕ) :
    DifferentiableAt ℝ
      (fun s ↦ discreteInner (w s) (discreteMonicOrthoPoly (w s) n)
        (discreteMonicOrthoPoly (w s) n)) s₀ :=
  differentiableAt_discreteInner_of_coeff (d := n) (e := n) hw hmom
    (Eventually.of_forall fun s ↦ le_of_eq (natDegree_discreteMonicOrthoPoly (w s) n))
    (Eventually.of_forall fun s ↦ le_of_eq (natDegree_discreteMonicOrthoPoly (w s) n))
    (fun i _ ↦ differentiableAt_coeff_discreteMonicOrthoPoly hw hmom n i)
    (fun j _ ↦ differentiableAt_coeff_discreteMonicOrthoPoly hw hmom n j)

/-- Parameter differentiability of each coefficient of `discreteOrthoPoly (w s) n` at `s₀`. -/
theorem differentiableAt_coeff_discreteOrthoPoly (n j : ℕ) :
    DifferentiableAt ℝ (fun s ↦ (discreteOrthoPoly (w s) n).coeff j) s₀ := by
  have hw0 : IsAdmissibleDiscreteWeight (w s₀) := hw.self_of_nhds
  have hpos0 := discreteInner_discreteMonicOrthoPoly_self_pos hw0 n
  have heq : (fun s ↦ (discreteOrthoPoly (w s) n).coeff j) =
      fun s ↦ (1 / √(discreteInner (w s) (discreteMonicOrthoPoly (w s) n)
        (discreteMonicOrthoPoly (w s) n))) * (discreteMonicOrthoPoly (w s) n).coeff j := by
    ext s; rw [discreteOrthoPoly_def, coeff_C_mul]
  rw [heq]
  have hsqrt : DifferentiableAt ℝ
      (fun s ↦ √(discreteInner (w s) (discreteMonicOrthoPoly (w s) n)
        (discreteMonicOrthoPoly (w s) n))) s₀ :=
    (differentiableAt_discreteInner_discreteMonicOrthoPoly_self hw hmom n).sqrt hpos0.ne'
  exact ((differentiableAt_const (1 : ℝ)).div hsqrt (Real.sqrt_pos.mpr hpos0).ne').mul
    (differentiableAt_coeff_discreteMonicOrthoPoly hw hmom n j)

/-- Parameter differentiability of `discreteLeadCoeff (w s) n` at `s₀`. -/
theorem differentiableAt_discreteLeadCoeff (n : ℕ) :
    DifferentiableAt ℝ (fun s ↦ discreteLeadCoeff (w s) n) s₀ :=
  differentiableAt_coeff_discreteOrthoPoly hw hmom n n

/-- Parameter differentiability of `discreteSubleadCoeff (w s) n` at `s₀`. -/
theorem differentiableAt_discreteSubleadCoeff (n : ℕ) :
    DifferentiableAt ℝ (fun s ↦ discreteSubleadCoeff (w s) n) s₀ := by
  cases n with
  | zero => simp_rw [discreteSubleadCoeff_zero]; exact differentiableAt_const 0
  | succ m =>
    simp_rw [discreteSubleadCoeff_succ]
    exact differentiableAt_coeff_discreteOrthoPoly hw hmom (m + 1) m

/-- Parameter differentiability of `discreteSubsubleadCoeff (w s) n` at `s₀`. -/
theorem differentiableAt_discreteSubsubleadCoeff (n : ℕ) :
    DifferentiableAt ℝ (fun s ↦ discreteSubsubleadCoeff (w s) n) s₀ := by
  rcases n with _ | _ | m
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · simp_rw [discreteSubsubleadCoeff_add_two]
    exact differentiableAt_coeff_discreteOrthoPoly hw hmom (m + 2) m

/-- Parameter differentiability of `discreteRecA (w s) n` at `s₀`. -/
theorem differentiableAt_discreteRecA (n : ℕ) :
    DifferentiableAt ℝ (fun s ↦ discreteRecA (w s) n) s₀ := by
  cases n with
  | zero => simp_rw [discreteRecA_zero]; exact differentiableAt_const 0
  | succ m =>
    simp_rw [discreteRecA_succ]
    exact (differentiableAt_discreteLeadCoeff hw hmom m).div
      (differentiableAt_discreteLeadCoeff hw hmom (m + 1))
      (discreteLeadCoeff_ne_zero hw.self_of_nhds (m + 1))

/-- Parameter differentiability of `discreteRecB (w s) n` at `s₀`. -/
theorem differentiableAt_discreteRecB (n : ℕ) :
    DifferentiableAt ℝ (fun s ↦ discreteRecB (w s) n) s₀ := by
  have hw0 : IsAdmissibleDiscreteWeight (w s₀) := hw.self_of_nhds
  simp_rw [discreteRecB_def]
  exact ((differentiableAt_discreteSubleadCoeff hw hmom n).div
      (differentiableAt_discreteLeadCoeff hw hmom n)
      (discreteLeadCoeff_ne_zero hw0 n)).sub
    ((differentiableAt_discreteSubleadCoeff hw hmom (n + 1)).div
      (differentiableAt_discreteLeadCoeff hw hmom (n + 1))
      (discreteLeadCoeff_ne_zero hw0 (n + 1)))

/-- Parameter derivative of the pointwise evaluation `s ↦ (discreteOrthoPoly (w s) n).eval x` at
`s₀`. -/
theorem hasDerivAt_eval_discreteOrthoPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (fun s ↦ (discreteOrthoPoly (w s) n).eval x)
      (∑ j ∈ Finset.range (n + 1),
        deriv (fun s ↦ (discreteOrthoPoly (w s) n).coeff j) s₀ * x ^ j) s₀ := by
  have heq : (fun s ↦ (discreteOrthoPoly (w s) n).eval x) =
      fun s ↦ ∑ j ∈ Finset.range (n + 1), (discreteOrthoPoly (w s) n).coeff j * x ^ j := by
    ext s
    exact (discreteOrthoPoly (w s) n).eval_eq_sum_range'
      (Nat.lt_succ_of_le (natDegree_discreteOrthoPoly_le (w s) n)) x
  rw [heq]
  exact HasDerivAt.fun_sum fun j _ ↦
    ((differentiableAt_coeff_discreteOrthoPoly hw hmom n j).hasDerivAt).mul_const (x ^ j)

/-- Parameter differentiability of `s ↦ (discreteOrthoPoly (w s) n).eval x` at `s₀`. -/
theorem differentiableAt_eval_discreteOrthoPoly (n : ℕ) (x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ (discreteOrthoPoly (w s) n).eval x) s₀ :=
  (hasDerivAt_eval_discreteOrthoPoly hw hmom n x).differentiableAt

/-- Explicit `deriv` formula for `s ↦ (discreteOrthoPoly (w s) n).eval x` at `s₀`. -/
theorem deriv_eval_discreteOrthoPoly (n : ℕ) (x : ℝ) :
    deriv (fun s ↦ (discreteOrthoPoly (w s) n).eval x) s₀ =
      ∑ j ∈ Finset.range (n + 1),
        deriv (fun s ↦ (discreteOrthoPoly (w s) n).coeff j) s₀ * x ^ j :=
  (hasDerivAt_eval_discreteOrthoPoly hw hmom n x).deriv

end ParamDeriv

/-! ### Section 5: Concrete non-vacuity witnesses -/

/-- Positive non-vacuity witness: the unnormalized Poisson discrete weight
`k ↦ (1 / 2 : ℝ) ^ k / (k.factorial : ℝ)` is admissible. -/
theorem isAdmissibleDiscreteWeight_half_pow_div_factorial :
    IsAdmissibleDiscreteWeight (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) := by
  refine ⟨fun k ↦ by positivity, fun m ↦ ?_⟩
  have hgeom : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * (1 / 2 : ℝ) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by norm_num)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr k.factorial_pos
  exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hfac) (by positivity)

/-- Positive non-vacuity witness: every geometric weight `k ↦ r ^ k` with `0 < r < 1` is
admissible. -/
theorem isAdmissibleDiscreteWeight_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsAdmissibleDiscreteWeight (fun k : ℕ ↦ r ^ k) := by
  refine ⟨fun k ↦ pow_pos hr0 k, fun m ↦ ?_⟩
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  exact summable_pow_mul_geometric_of_norm_lt_one m hnorm

/-- Negative non-vacuity witness: the identically zero weight is not admissible. -/
theorem not_isAdmissibleDiscreteWeight_zero :
    ¬ IsAdmissibleDiscreteWeight (fun _ : ℕ ↦ (0 : ℝ)) :=
  fun hw ↦ lt_irrefl (0 : ℝ) (hw.pos 0)

/-- Concrete parameter-differentiability witness: for the geometric family `w s k = s ^ k` at
`s₀ = 1 / 2`, every orthonormal polynomial coefficient
`s ↦ (discreteOrthoPoly (fun k ↦ s ^ k) n).coeff j` is differentiable at `1 / 2`. -/
theorem differentiableAt_coeff_discreteOrthoPoly_pow_half (n j : ℕ) :
    DifferentiableAt ℝ (fun s ↦ (discreteOrthoPoly (fun k ↦ s ^ k) n).coeff j) (1 / 2) := by
  have hnhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hw_ev : ∀ᶠ s in 𝓝 (1 / 2 : ℝ), IsAdmissibleDiscreteWeight (fun k ↦ s ^ k) := by
    filter_upwards [hnhds] with s hs using isAdmissibleDiscreteWeight_pow hs.1 hs.2
  have hmom_diff : ∀ m : ℕ,
      DifferentiableAt ℝ (fun s ↦ ∑' k : ℕ, (k : ℝ) ^ m * s ^ k) (1 / 2 : ℝ) := by
    intro m
    have hev : (fun s ↦ ∑' k : ℕ, (k : ℝ) ^ m * s ^ k) =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun s ↦ ∑ r ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m r : ℝ) * (r.factorial : ℝ) * s ^ r / (1 - s) ^ (r + 1) := by
      filter_upwards [hnhds] with s hs
      have hnorm : ‖s‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
      exact tsum_pow_mul_geometric_of_norm_lt_one m hnorm
    have hrat : DifferentiableAt ℝ
        (fun s : ℝ ↦ ∑ r ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m r : ℝ) * (r.factorial : ℝ) * s ^ r / (1 - s) ^ (r + 1))
        (1 / 2 : ℝ) := by
      refine DifferentiableAt.fun_sum fun r _ ↦ ?_
      have hnum : DifferentiableAt ℝ
          (fun s : ℝ ↦ (Nat.stirlingSecond m r : ℝ) * (r.factorial : ℝ) * s ^ r) (1 / 2 : ℝ) :=
        (differentiableAt_const _).mul (differentiableAt_id.pow r)
      have hden : DifferentiableAt ℝ (fun s : ℝ ↦ (1 - s) ^ (r + 1)) (1 / 2 : ℝ) :=
        ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).pow (r + 1)
      exact hnum.div hden (pow_ne_zero (r + 1) (by norm_num))
    exact hrat.congr_of_eventuallyEq hev
  exact differentiableAt_coeff_discreteOrthoPoly hw_ev hmom_diff n j

end Papers.arxiv_2107_00943

end
