module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail T. Huseynov, Nazim I. Mahmudov,
   "Perturbation theory and linear partial differential equations with delay", arXiv:2110.12515,
   https://arxiv.org/abs/2110.12515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12515.Defs
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Delay Evolution Equations with Bounded Linear Operators (Section 4)

This module formalizes Section 4 of Huseynov and Mahmudov (`arXiv:2110.12515`) under standard
Lean axioms:
- Definition 18 (``) and recursive sequence `\eqref{seq}` for bounded generators
  `A₀, A₁ ∈ L(X)` using `TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded`.
- Theorem 21 (``, ``), Remark 22 (``), special cases
  `A₁ = 0` and `A₀ = 0`, and operator-norm bounds for the non-commutative kernel `qOp`.
- Theorem 19 (``): power-series representation of the delayed
  Dyson–Phillips iterates and fundamental solution via `qOp`.
- Definition 24 (`\eqref{defn0}`), rearrangement `\eqref{shifting}`, Lemma 25 (``),
  Corollary 26, Definition 28 (``), and Remark 30 (`τ = 0`) via left-multiplication
  and shift operators `leftMulOp` and `shiftOp`.
- Theorem 31 (``) and Corollary 35 for permutable bounded operators `A₀, A₁`.
- Uniform continuity estimate `\eqref{b}` at `t → 0⁺` and the 2-dimensional counterexample to
  the semigroup property (including the sharp erratum at `t = s = 1 / 2`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2110_12515

/-! ## Algebraic Properties of $\mathcal{Q}_k(l\tau)$ (Theorem 21 & Remark 22) -/

section QOpAlgebra

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Boundary case `l = 0` of the operator recurrence: for every `k : ℕ`,
`qOp A₀ A₁ (k + 2) 0 = A₀ * qOp A₀ A₁ (k + 1) 0`. -/
theorem theorem21_i_qOp_recurrence_zero (A₀ A₁ : X →L[𝕜] X) (k : ℕ) :
    qOp A₀ A₁ (k + 2) 0 = A₀ * qOp A₀ A₁ (k + 1) 0 := by
  simp [pow_succ']

/-- For any (not necessarily commuting) bounded linear operators `A₀, A₁ ∈ L(X)` and all `k, l:
ℕ`, `qOp A₀ A₁ (k + 2) (l + 1) = A₀ * qOp A₀ A₁ (k + 1) (l + 1) + A₁ * qOp A₀ A₁ (k + 1) l`. -/
theorem theorem21_i_qOp_recurrence (A₀ A₁ : X →L[𝕜] X) (k l : ℕ) :
    qOp A₀ A₁ (k + 2) (l + 1) =
      A₀ * qOp A₀ A₁ (k + 1) (l + 1) + A₁ * qOp A₀ A₁ (k + 1) l := by
  by_cases hlk : l ≤ k
  · rw [qOp_succ_succ, qOp_succ_succ]
    have htop : l + 1 ≤ k + 1 := Nat.succ_le_succ hlk
    rw [Finset.sum_Icc_succ_top htop]
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
    have hsub : k + 1 - m = (k - m) + 1 := by omega
    simp only [hsub, pow_succ', mul_assoc]
  · push Not at hlk
    rw [qOp_succ_of_lt A₀ A₁ (by omega : k + 1 < l + 1),
      qOp_succ_of_lt A₀ A₁ (by omega : k < l + 1),
      qOp_succ_of_lt A₀ A₁ hlk, mul_zero, mul_zero, add_zero]

/-- Counterexample to the unguarded `(k, l) = (0, 0)` recurrence: at `k = 0, l = 0`, the
unguarded recurrence $\mathcal{Q}_1(0) = A_0 \mathcal{Q}_0(0) + A_1 \mathcal{Q}_0(-\tau)$ fails
on every nontrivial space because $\mathcal{Q}_1(0) = I \ne \Theta$. -/
theorem erratum_theorem21_i_zero_zero [Nontrivial X] (A₀ A₁ : X →L[𝕜] X) :
    qOp A₀ A₁ 1 0 ≠ A₀ * qOp A₀ A₁ 0 0 + A₁ * 0 := by
  simp only [qOp_succ_zero, pow_zero, qOp_zero_left, mul_zero, add_zero]
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h1 : (1 : X →L[𝕜] X) x = (0 : X →L[𝕜] X) x := congrArg (fun f => f x) h
  exact hx (by simpa using h1)

/-- When `A₀` and `A₁` commute, `qOp A₀ A₁ (k + 1) l = (Nat.choose k l: 𝕜) • (A₀ ^ (k - l) * A₁
^ l)` for all `k, l: ℕ`. -/
theorem theorem21_ii_qOp_commute {A₀ A₁ : X →L[𝕜] X} (hcomm : Commute A₀ A₁) :
    ∀ k l : ℕ, qOp A₀ A₁ (k + 1) l = (Nat.choose k l : 𝕜) • (A₀ ^ (k - l) * A₁ ^ l)
  | 0, 0 => by simp
  | 0, l + 1 => by simp [qOp_succ_of_lt A₀ A₁ (Nat.zero_lt_succ l)]
  | k + 1, 0 => by simp
  | k + 1, l + 1 => by
    rw [theorem21_i_qOp_recurrence, theorem21_ii_qOp_commute hcomm k (l + 1),
      theorem21_ii_qOp_commute hcomm k l]
    rcases lt_trichotomy l k with hlt | rfl | hgt
    · have hsub : k - l = (k - (l + 1)) + 1 := by omega
      have hsub' : k + 1 - (l + 1) = k - l := by omega
      rw [hsub', mul_smul_comm, mul_smul_comm, ← mul_assoc, ← pow_succ', ← hsub,
        ← mul_assoc, ← (hcomm.pow_left (k - l)).eq, mul_assoc, ← pow_succ',
        ← add_smul, ← Nat.cast_add, add_comm (Nat.choose k (l + 1)), ← Nat.choose_succ_succ]
    · simp [pow_succ']
    · have h1 : Nat.choose k (l + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : Nat.choose k l = 0 := Nat.choose_eq_zero_of_lt hgt
      have h3 : Nat.choose (k + 1) (l + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2, h3]

/-- Pascal's rule for commuting bounded linear operators. -/
theorem remark22_operator_pascal {A₀ A₁ : X →L[𝕜] X} (hcomm : Commute A₀ A₁) (k l : ℕ) :
    (Nat.choose (k + 1) (l + 1) : 𝕜) • (A₀ ^ (k - l) * A₁ ^ (l + 1)) =
      A₀ * ((Nat.choose k (l + 1) : 𝕜) • (A₀ ^ (k - (l + 1)) * A₁ ^ (l + 1))) +
        A₁ * ((Nat.choose k l : 𝕜) • (A₀ ^ (k - l) * A₁ ^ l)) := by
  have h1 := theorem21_ii_qOp_commute hcomm (k + 1) (l + 1)
  have h2 := theorem21_ii_qOp_commute hcomm k (l + 1)
  have h3 := theorem21_ii_qOp_commute hcomm k l
  rw [Nat.succ_sub_succ_eq_sub] at h1
  rw [← h1, ← h2, ← h3, theorem21_i_qOp_recurrence]

/-- Special case `A₁ = 0` from the kernel table: `qOp A₀ 0 (k + 1) l = A₀ ^ k` for `l = 0`,
and `0` for `l ≥ 1`. -/
theorem qOp_of_A1_zero (A₀ : X →L[𝕜] X) (k l : ℕ) :
    qOp A₀ 0 (k + 1) l = if l = 0 then A₀ ^ k else 0 := by
  cases l with
  | zero => simp
  | succ l => simp [qOp_succ_succ]

/-- Special case `A₀ = 0` from the kernel table: `qOp 0 A₁ (k + 1) l = A₁ ^ l` for `k = l`,
and `0` for `k ≠ l`. -/
theorem qOp_of_A0_zero (A₁ : X →L[𝕜] X) :
    ∀ k l : ℕ, qOp 0 A₁ (k + 1) l = if k = l then A₁ ^ l else 0
  | 0, 0 => by simp
  | 0, l + 1 => by simp [qOp_succ_of_lt 0 A₁ (Nat.zero_lt_succ l)]
  | k + 1, 0 => by simp [zero_pow (Nat.succ_ne_zero k)]
  | k + 1, l + 1 => by
    rw [theorem21_i_qOp_recurrence, zero_mul, zero_add, qOp_of_A0_zero A₁ k l]
    by_cases h : k = l
    · subst h; simp [pow_succ']
    · simp [h]

private theorem norm_pow_clm_le (A : X →L[𝕜] X) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := X)
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le A (A ^ n)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

/-- Operator-norm bound for `qOp`: `‖qOp A₀ A₁ (k + 1) l‖ ≤ Nat.choose k l * ‖A₀‖ ^ (k - l) *
‖A₁‖ ^ l`. -/
theorem norm_qOp_le (A₀ A₁ : X →L[𝕜] X) :
    ∀ k l : ℕ, ‖qOp A₀ A₁ (k + 1) l‖ ≤ (Nat.choose k l : ℝ) * ‖A₀‖ ^ (k - l) * ‖A₁‖ ^ l
  | 0, 0 => by
    simp only [qOp_succ_zero, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, mul_one]
    exact ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := X)
  | 0, l + 1 => by
    rw [qOp_succ_of_lt A₀ A₁ (Nat.zero_lt_succ l), norm_zero]
    positivity
  | k + 1, 0 => by
    simpa using norm_pow_clm_le A₀ (k + 1)
  | k + 1, l + 1 => by
    rcases lt_trichotomy l k with hlt | rfl | hgt
    · rw [theorem21_i_qOp_recurrence]
      have h1 := norm_qOp_le A₀ A₁ k (l + 1)
      have h2 := norm_qOp_le A₀ A₁ k l
      have hsub : k - l = (k - (l + 1)) + 1 := by omega
      have hsub' : k + 1 - (l + 1) = k - l := by omega
      calc ‖A₀ * qOp A₀ A₁ (k + 1) (l + 1) + A₁ * qOp A₀ A₁ (k + 1) l‖
          ≤ ‖A₀ * qOp A₀ A₁ (k + 1) (l + 1)‖ + ‖A₁ * qOp A₀ A₁ (k + 1) l‖ := norm_add_le _ _
        _ ≤ ‖A₀‖ * ‖qOp A₀ A₁ (k + 1) (l + 1)‖ + ‖A₁‖ * ‖qOp A₀ A₁ (k + 1) l‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ ‖A₀‖ * ((Nat.choose k (l + 1) : ℝ) * ‖A₀‖ ^ (k - (l + 1)) * ‖A₁‖ ^ (l + 1)) +
              ‖A₁‖ * ((Nat.choose k l : ℝ) * ‖A₀‖ ^ (k - l) * ‖A₁‖ ^ l) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = (Nat.choose (k + 1) (l + 1) : ℝ) * ‖A₀‖ ^ (k + 1 - (l + 1)) * ‖A₁‖ ^ (l + 1) := by
            rw [hsub', Nat.choose_succ_succ, Nat.cast_add, hsub, pow_succ', pow_succ']
            ring
    · rw [theorem21_i_qOp_recurrence, qOp_succ_of_lt A₀ A₁ (Nat.lt_succ_self l), mul_zero,
        zero_add]
      have h2 := norm_qOp_le A₀ A₁ l l
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero] at h2 ⊢
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    · rw [qOp_succ_of_lt A₀ A₁ (by omega : k + 1 < l + 1), norm_zero]
      positivity

end QOpAlgebra

/-! ## Left Multiplication, Shift Operators, and Delayed Binomial Theorem (Lemma 25 & Cor. 26) -/

section ShiftOperators

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Left multiplication by `A : X →L[𝕜] X` on operator-valued functions `ℝ → X →L[𝕜] X`. -/
def leftMulOp (A : X →L[𝕜] X) : Module.End 𝕜 (ℝ → X →L[𝕜] X) where
  toFun f t := A * f t
  map_add' f g := by ext t x; simp [mul_add]
  map_smul' c f := by ext t x; simp

/-- Pointwise evaluation of `leftMulOp`. -/
@[simp]
theorem leftMulOp_apply (A : X →L[𝕜] X) (f : ℝ → X →L[𝕜] X) (t : ℝ) :
    leftMulOp A f t = A * f t := by rfl

/-- Backward time-shift operator `(shiftOp τ f) t = f (t - τ)` on `ℝ → X →L[𝕜] X`,
corresponding to $\exp(-\tau \frac{\mathrm{d}}{\mathrm{d}t})$ in operational notation. -/
def shiftOp (τ : ℝ) : Module.End 𝕜 (ℝ → X →L[𝕜] X) where
  toFun f t := f (t - τ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `shiftOp`. -/
@[simp]
theorem shiftOp_apply (τ : ℝ) (f : ℝ → X →L[𝕜] X) (t : ℝ) :
    shiftOp τ f t = f (t - τ) := by rfl

private theorem leftMulOp_one : leftMulOp (1 : X →L[𝕜] X) = 1 := by
  ext f t x; simp

private theorem leftMulOp_zero : leftMulOp (0 : X →L[𝕜] X) = 0 := by
  ext f t x; simp

private theorem leftMulOp_add (A B : X →L[𝕜] X) :
    leftMulOp (A + B) = leftMulOp A + leftMulOp B := by
  ext f t x; simp [add_mul]

private theorem leftMulOp_mul (A B : X →L[𝕜] X) :
    leftMulOp (A * B) = leftMulOp A * leftMulOp B := by
  ext f t x; simp [mul_assoc]

private theorem leftMulOp_smul (c : 𝕜) (A : X →L[𝕜] X) :
    leftMulOp (c • A) = c • leftMulOp A := by
  ext f t x; simp

private theorem leftMulOp_pow (A : X →L[𝕜] X) (k : ℕ) :
    leftMulOp (A ^ k) = (leftMulOp A) ^ k := by
  induction k with
  | zero => simp [leftMulOp_one]
  | succ k ih => rw [pow_succ', pow_succ', leftMulOp_mul, ih]

private theorem shiftOp_zero : shiftOp (𝕜 := 𝕜) (X := X) (0 : ℝ) = 1 := by
  ext f t x; simp

private theorem shiftOp_add (τ₁ τ₂ : ℝ) :
    shiftOp (𝕜 := 𝕜) (X := X) (τ₁ + τ₂) = shiftOp τ₁ * shiftOp τ₂ := by
  ext f t x; simp [sub_sub]

private theorem commute_leftMulOp_shiftOp (A : X →L[𝕜] X) (τ : ℝ) :
    Commute (leftMulOp A) (shiftOp τ) := by
  ext f t x; rfl

/-- Delayed non-commutative binomial identity in `Module.End 𝕜`. -/
theorem lemma25_delayed_binomial_noncomm (A₀ A₁ : X →L[𝕜] X) (τ : ℝ) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1),
        leftMulOp (qOp A₀ A₁ (k + 1) l) * shiftOp ((l : ℝ) * τ) =
      (leftMulOp A₀ + leftMulOp A₁ * shiftOp τ) ^ k := by
  induction k with
  | zero =>
    simp [leftMulOp_one, shiftOp_zero]
  | succ k ih =>
    rw [pow_succ', ← ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hT1 :
        ∑ l ∈ Finset.range (k + 1),
            leftMulOp A₀ * (leftMulOp (qOp A₀ A₁ (k + 1) l) * shiftOp ((l : ℝ) * τ)) =
          ∑ l ∈ Finset.range (k + 2),
            leftMulOp (A₀ * qOp A₀ A₁ (k + 1) l) * shiftOp ((l : ℝ) * τ) := by
      symm
      rw [Finset.sum_range_succ, qOp_succ_of_lt A₀ A₁ (Nat.lt_succ_self k), mul_zero,
        leftMulOp_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [leftMulOp_mul, mul_assoc]
    have hT2 :
        ∑ l ∈ Finset.range (k + 1),
            leftMulOp A₁ * shiftOp τ *
              (leftMulOp (qOp A₀ A₁ (k + 1) l) * shiftOp ((l : ℝ) * τ)) =
          ∑ l ∈ Finset.range (k + 1),
            leftMulOp (A₁ * qOp A₀ A₁ (k + 1) l) * shiftOp (((l + 1 : ℕ) : ℝ) * τ) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have hadd : ((l + 1 : ℕ) : ℝ) * τ = τ + (l : ℝ) * τ := by push_cast; ring
      calc leftMulOp A₁ * shiftOp τ *
              (leftMulOp (qOp A₀ A₁ (k + 1) l) * shiftOp ((l : ℝ) * τ))
          = leftMulOp A₁ * (shiftOp τ * leftMulOp (qOp A₀ A₁ (k + 1) l)) *
              shiftOp ((l : ℝ) * τ) := by simp only [mul_assoc]
        _ = leftMulOp A₁ * (leftMulOp (qOp A₀ A₁ (k + 1) l) * shiftOp τ) *
              shiftOp ((l : ℝ) * τ) := by rw [(commute_leftMulOp_shiftOp _ _).eq]
        _ = (leftMulOp A₁ * leftMulOp (qOp A₀ A₁ (k + 1) l)) *
              (shiftOp τ * shiftOp ((l : ℝ) * τ)) := by simp only [mul_assoc]
        _ = leftMulOp (A₁ * qOp A₀ A₁ (k + 1) l) * shiftOp (((l + 1 : ℕ) : ℝ) * τ) := by
            rw [← leftMulOp_mul, ← shiftOp_add, hadd]
    rw [hT1, hT2, Finset.sum_range_succ', Finset.sum_range_succ' (n := k + 1)]
    rw [← theorem21_i_qOp_recurrence_zero A₀ A₁ k]
    have hsum :
        (∑ l ∈ Finset.range (k + 1),
            leftMulOp (A₀ * qOp A₀ A₁ (k + 1) (l + 1)) * shiftOp (((l + 1 : ℕ) : ℝ) * τ)) +
          ∑ l ∈ Finset.range (k + 1),
            leftMulOp (A₁ * qOp A₀ A₁ (k + 1) l) * shiftOp (((l + 1 : ℕ) : ℝ) * τ) =
          ∑ l ∈ Finset.range (k + 1),
            leftMulOp (qOp A₀ A₁ (k + 2) (l + 1)) * shiftOp (((l + 1 : ℕ) : ℝ) * τ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← add_mul, ← leftMulOp_add, ← theorem21_i_qOp_recurrence]
    conv_rhs => rw [add_right_comm, hsum]

/-- Delayed binomial theorem for permutable bounded linear operators. -/
theorem corollary26_delayed_binomial_comm {A₀ A₁ : X →L[𝕜] X} (hcomm : Commute A₀ A₁)
    (τ : ℝ) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1),
        (Nat.choose k l : 𝕜) • (leftMulOp (A₀ ^ (k - l) * A₁ ^ l) * shiftOp ((l : ℝ) * τ)) =
      (leftMulOp A₀ + leftMulOp A₁ * shiftOp τ) ^ k := by
  rw [← lemma25_delayed_binomial_noncomm A₀ A₁ τ k]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [theorem21_ii_qOp_commute hcomm k l, leftMulOp_smul, smul_mul_assoc]

end ShiftOperators

/-! ## Bounded Generator Iterates, Theorem 19, Shift Series, Theorem 31, and Uniform Continuity -/

section BoundedSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

open TauCeti.Semigroups

/-- Base bounded-generator iterate: for `0 < τ` and `0 ≤ t`, `dysonTerm (ofBounded A₀) A₁ τ 0 t
= NormedSpace.exp (t • A₀)`. -/
theorem dysonTerm_ofBounded_zero (A₀ A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ 0 t =
      NormedSpace.exp (t • A₀) := by
  rw [dysonTerm_zero_of_nonneg _ _ hτ ht,
    StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A₀ ht]

/-- Simultaneous operator-norm continuity on `[n * τ, ∞)` and operator-valued Bochner integral
recurrence for `dysonTerm (ofBounded A₀) A₁ τ n`. -/
private theorem dysonTerm_ofBounded_cont_and_succ (A₀ A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) :
    ∀ n : ℕ,
      ContinuousOn (fun t => dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ n t)
        (Set.Ici ((n : ℝ) * τ)) ∧
      (∀ t, ((n + 1 : ℕ) : ℝ) * τ ≤ t →
        dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ (n + 1) t =
          ∫ s in (((n + 1 : ℕ) : ℝ) * τ)..t,
            NormedSpace.exp ((t - s) • A₀) * A₁ *
              dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ n (s - τ)) := by
  intro n
  have hexp_cont : Continuous (fun s : ℝ => NormedSpace.exp (s • A₀)) := by
    have : NormedAlgebra ℚ (X →L[ℝ] X) := NormedAlgebra.restrictScalars ℚ ℝ (X →L[ℝ] X)
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hstep : ∀ m : ℕ,
      ContinuousOn (fun t => dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m t)
        (Set.Ici ((m : ℝ) * τ)) →
      (∀ t, ((m + 1 : ℕ) : ℝ) * τ ≤ t →
        dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ (m + 1) t =
          ∫ s in (((m + 1 : ℕ) : ℝ) * τ)..t,
            NormedSpace.exp ((t - s) • A₀) * A₁ *
              dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ)) ∧
      ContinuousOn (fun t => dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ (m + 1) t)
        (Set.Ici (((m + 1 : ℕ) : ℝ) * τ)) := by
    intro m hm_cont
    set a := ((m + 1 : ℕ) : ℝ) * τ
    have hg_cont : ContinuousOn
        (fun s => NormedSpace.exp ((-s) • A₀) * A₁ *
          dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ))
        (Set.Ici a) := by
      have h1 : ContinuousOn (fun s : ℝ => NormedSpace.exp ((-s) • A₀)) (Set.Ici a) :=
        (hexp_cont.comp continuous_neg).continuousOn
      have h2 : ContinuousOn
          (fun s => dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ))
          (Set.Ici a) := by
        refine hm_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs => ?_
        have hs1 : ((m + 1 : ℕ) : ℝ) * τ ≤ s := hs
        change (m : ℝ) * τ ≤ s - τ
        push_cast at hs1; linarith
      exact (h1.mul continuousOn_const).mul h2
    have hsucc : ∀ t, a ≤ t →
        dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ (m + 1) t =
          ∫ s in a..t,
            NormedSpace.exp ((t - s) • A₀) * A₁ *
              dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ) := by
      intro t ht
      have hf_cont : ContinuousOn
          (fun s => NormedSpace.exp ((t - s) • A₀) * A₁ *
            dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ))
          (Set.Icc a t) := by
        have h1 : ContinuousOn (fun s : ℝ => NormedSpace.exp ((t - s) • A₀)) (Set.Icc a t) :=
          (hexp_cont.comp (continuous_const.sub continuous_id)).continuousOn
        have h2 : ContinuousOn
            (fun s => dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ))
            (Set.Icc a t) := by
          refine hm_cont.comp (continuousOn_id.sub continuousOn_const) fun s hs => ?_
          have hs1 : ((m + 1 : ℕ) : ℝ) * τ ≤ s := hs.1
          change (m : ℝ) * τ ≤ s - τ
          push_cast at hs1; linarith
        exact (h1.mul continuousOn_const).mul h2
      have hf_int : IntervalIntegrable
          (fun s => NormedSpace.exp ((t - s) • A₀) * A₁ *
            dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ))
          volume a t :=
        hf_cont.intervalIntegrable_of_Icc ht
      ext x
      rw [dysonTerm_succ_apply _ _ hτ m ht x]
      have happ := (ContinuousLinearMap.apply ℝ X x).intervalIntegral_comp_comm hf_int
      rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) x, ← happ]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht] at hs
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A₀ hts]
      rfl
    refine ⟨hsucc, ?_⟩
    have hprim_cont : ContinuousOn
        (fun t => ∫ s in a..t,
          NormedSpace.exp ((-s) • A₀) * A₁ *
            dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ))
        (Set.Ici a) := by
      intro t₀ ht₀
      have hle : a ≤ t₀ + 1 := by linarith [ht₀.out]
      have hcont_Icc : ContinuousOn
          (fun t => ∫ s in a..t,
            NormedSpace.exp ((-s) • A₀) * A₁ *
              dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ))
          (Set.Icc a (t₀ + 1)) := by
        rw [← Set.uIcc_of_le hle]
        refine intervalIntegral.continuousOn_primitive_interval' ?_ ?_
        · exact (hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hle
        · exact Set.left_mem_uIcc
      have hnhds : Set.Icc a (t₀ + 1) ∈ 𝓝[Set.Ici a] t₀ := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio (t₀ + 1), isOpen_Iio, Set.mem_Iio.mpr (lt_add_one t₀),
          fun t ht => ⟨ht.2, ht.1.le⟩⟩
      exact (hcont_Icc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds
    have hprod_cont : ContinuousOn
        (fun t => NormedSpace.exp (t • A₀) *
          ∫ s in a..t,
            NormedSpace.exp ((-s) • A₀) * A₁ *
              dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ))
        (Set.Ici a) :=
      hexp_cont.continuousOn.mul hprim_cont
    refine hprod_cont.congr fun t ht => ?_
    dsimp only
    rw [hsucc t ht]
    have hg_int : IntervalIntegrable
        (fun s => NormedSpace.exp ((-s) • A₀) * A₁ *
          dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m (s - τ))
        volume a t :=
      (hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hmul :=
      (ContinuousLinearMap.mul ℝ (X →L[ℝ] X) (NormedSpace.exp (t • A₀))).intervalIntegral_comp_comm
        hg_int
    rw [← ContinuousLinearMap.mul_apply' ℝ (X →L[ℝ] X) (NormedSpace.exp (t • A₀)), ← hmul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ContinuousLinearMap.mul_apply', sub_eq_add_neg, NormedSpace.exp_add_smul, mul_assoc]
  have hcont : ∀ m : ℕ,
      ContinuousOn (fun t => dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ m t)
        (Set.Ici ((m : ℝ) * τ)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact hexp_cont.continuousOn.congr fun t ht => dysonTerm_ofBounded_zero A₀ A₁ hτ ht
    | succ m ih => exact (hstep m ih).2
  exact ⟨hcont n, (hstep n (hcont n)).1⟩

/-- Recursive integral formula in operator form for bounded `A₀, A₁ ∈ L(X)`. -/
theorem dysonTerm_ofBounded_succ (A₀ A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ) (n : ℕ)
    (ht : ((n + 1 : ℕ) : ℝ) * τ ≤ t) :
    dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ (n + 1) t =
      ∫ s in (((n + 1 : ℕ) : ℝ) * τ)..t,
        NormedSpace.exp ((t - s) • A₀) * A₁ *
          dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ n (s - τ) :=
  (dysonTerm_ofBounded_cont_and_succ A₀ A₁ hτ n).2 t ht

/-- Piecewise finite-sum representation of `dysonSeries` on `n * τ < t ≤ (n + 1) * τ`. -/
theorem dysonSeries_ofBounded_eq_sum_of_Ioc (A₀ A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ)
    {n : ℕ} (hlo : (n : ℝ) * τ < t) (hhi : t ≤ ((n + 1 : ℕ) : ℝ) * τ) :
    dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ t =
      ∑ k ∈ Finset.range (n + 1),
        dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ k t :=
  dysonSeries_eq_sum _ _ hτ (le_trans (by positivity) hlo.le) hhi

/-- Beta convolution integral: $\int_a^t \frac{(t-s)^r}{r!} \frac{(s-a)^j}{j!} \, \mathrm{d}s =
\frac{(t-a)^{r+j+1}}{(r+j+1)!}$. -/
private theorem intervalIntegral_beta_factorial (r j : ℕ) (a t : ℝ) :
    ∫ s in a..t, ((t - s) ^ r / (r.factorial : ℝ)) * ((s - a) ^ j / (j.factorial : ℝ)) =
      (t - a) ^ (r + j + 1) / ((r + j + 1).factorial : ℝ) := by
  induction r generalizing j with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u => u ^ j) a,
      sub_self, integral_pow, zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  | succ r ih =>
    let u : ℝ → ℝ := fun s => (t - s) ^ (r + 1) / ((r + 1).factorial : ℝ)
    let u' : ℝ → ℝ := fun s => -((t - s) ^ r / (r.factorial : ℝ))
    let v : ℝ → ℝ := fun s => (s - a) ^ (j + 1) / ((j + 1).factorial : ℝ)
    let v' : ℝ → ℝ := fun s => (s - a) ^ j / (j.factorial : ℝ)
    have hu : ∀ s ∈ Set.uIcc a t, HasDerivAt u (u' s) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => t - s) (-1) s := (hasDerivAt_id s).const_sub t
      have h2 : HasDerivAt (fun s : ℝ => (t - s) ^ (r + 1))
          (((r + 1 : ℕ) : ℝ) * (t - s) ^ r * (-1)) s := h1.pow (r + 1)
      have h3 := h2.div_const ((r + 1).factorial : ℝ)
      convert h3 using 1
      simp only [u', Nat.factorial_succ, Nat.cast_mul]
      have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      field_simp [hne]
    have hv : ∀ s ∈ Set.uIcc a t, HasDerivAt v (v' s) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => s - a) 1 s := (hasDerivAt_id s).sub_const a
      have h2 : HasDerivAt (fun s : ℝ => (s - a) ^ (j + 1))
          (((j + 1 : ℕ) : ℝ) * (s - a) ^ j * 1) s := h1.pow (j + 1)
      have h3 := h2.div_const ((j + 1).factorial : ℝ)
      convert h3 using 1
      simp only [v', Nat.factorial_succ, Nat.cast_mul]
      have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      field_simp [hne]
    have hu'_int : IntervalIntegrable u' volume a t :=
      ((((continuous_const.sub continuous_id).pow r).div_const _).neg).intervalIntegrable a t
    have hv'_int : IntervalIntegrable v' volume a t :=
      (((continuous_id.sub continuous_const).pow j).div_const _).intervalIntegrable a t
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hbd : u t * v t - u a * v a = 0 := by
      simp [u, v, zero_pow (Nat.succ_ne_zero r), zero_pow (Nat.succ_ne_zero j)]
    have hneg : ∫ s in a..t, u' s * v s =
        -(∫ s in a..t, ((t - s) ^ r / (r.factorial : ℝ)) *
          ((s - a) ^ (j + 1) / ((j + 1).factorial : ℝ))) := by
      simp only [u', v, neg_mul, intervalIntegral.integral_neg]
    calc ∫ s in a..t, u s * v' s
        = u t * v t - u a * v a - ∫ s in a..t, u' s * v s := hparts
      _ = ∫ s in a..t, ((t - s) ^ r / (r.factorial : ℝ)) *
            ((s - a) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by rw [hbd, hneg]; ring
      _ = (t - a) ^ (r + (j + 1) + 1) / ((r + (j + 1) + 1).factorial : ℝ) := ih (j + 1)
      _ = (t - a) ^ (r + 1 + j + 1) / ((r + 1 + j + 1).factorial : ℝ) := by
          have : r + (j + 1) + 1 = r + 1 + j + 1 := by omega
          rw [this]

private theorem hasSum_exp_smul_clm (A : X →L[ℝ] X) (t : ℝ) :
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • (A ^ k)) (NormedSpace.exp (t • A)) := by
  have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • A)
  refine h.congr_fun fun k => ?_
  rw [NormedSpace.expSeries_apply_eq, smul_pow, smul_smul, div_eq_inv_mul]

/-- Per-iterate power series expansion: for `0 < τ`, `l: ℕ`, and `l * τ ≤ t`, `dysonTerm
(ofBounded A₀) A₁ τ l t` is the sum of `((t - l * τ) ^ k / k!) • qOp A₀ A₁ (k + 1) l`. -/
theorem dysonTerm_ofBounded_hasSum_qOp (A₀ A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) :
    ∀ (l : ℕ) {t : ℝ}, (l : ℝ) * τ ≤ t →
      HasSum (fun k : ℕ => ((t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l)
        (dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ l t) := by
  intro l
  induction l with
  | zero =>
    intro t ht
    simp only [Nat.cast_zero, zero_mul, sub_zero, qOp_succ_zero] at ht ⊢
    rw [dysonTerm_ofBounded_zero A₀ A₁ hτ ht]
    exact hasSum_exp_smul_clm A₀ t
  | succ l ih =>
    intro t ht
    set a := ((l + 1 : ℕ) : ℝ) * τ
    have ha_le : a ≤ t := ht
    have hta : 0 ≤ t - a := sub_nonneg.mpr ha_le
    rw [dysonTerm_ofBounded_succ A₀ A₁ hτ l ht]
    let f : ℕ → ℝ → X →L[ℝ] X := fun m s =>
      ∑ p ∈ Finset.antidiagonal m,
        (((t - s) ^ p.1 / (p.1.factorial : ℝ)) • (A₀ ^ p.1 * A₁)) *
          (((s - a) ^ p.2 / (p.2.factorial : ℝ)) • qOp A₀ A₁ (p.2 + 1) l)
    let u₁ : ℕ → ℝ := fun r => ((t - a) ^ r / (r.factorial : ℝ)) * (‖A₀‖ ^ r * ‖A₁‖)
    let u₂ : ℕ → ℝ := fun j =>
      ((t - a) ^ j / (j.factorial : ℝ)) * ((‖A₀‖ + ‖A₁‖) ^ j)
    have hu₁_sum : Summable u₁ := by
      have h := (Real.summable_pow_div_factorial ((t - a) * ‖A₀‖)).mul_right ‖A₁‖
      refine h.congr fun r => ?_
      simp only [u₁, mul_pow]; ring
    have hu₂_sum : Summable u₂ := by
      have h := Real.summable_pow_div_factorial ((t - a) * (‖A₀‖ + ‖A₁‖))
      refine h.congr fun j => ?_
      simp only [u₂, mul_pow]; ring
    let M : ℕ → ℝ := fun m => ∑ p ∈ Finset.antidiagonal m, u₁ p.1 * u₂ p.2
    have hM_sum : Summable M :=
      summable_sum_mul_antidiagonal_of_summable_norm'
        (hu₁_sum.congr fun r => (Real.norm_of_nonneg (by positivity : 0 ≤ u₁ r)).symm)
        hu₁_sum
        (hu₂_sum.congr fun j => (Real.norm_of_nonneg (by positivity : 0 ≤ u₂ j)).symm)
        hu₂_sum
    have hnorm_qOp_le_add : ∀ j : ℕ, ‖qOp A₀ A₁ (j + 1) l‖ ≤ (‖A₀‖ + ‖A₁‖) ^ j := by
      intro j
      by_cases hlj : l ≤ j
      · have hterm := Finset.single_le_sum
          (f := fun i => ‖A₀‖ ^ (j - i) * ‖A₁‖ ^ i * (Nat.choose j i : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hlj))
        calc ‖qOp A₀ A₁ (j + 1) l‖
            ≤ (Nat.choose j l : ℝ) * ‖A₀‖ ^ (j - l) * ‖A₁‖ ^ l := norm_qOp_le A₀ A₁ j l
          _ = ‖A₀‖ ^ (j - l) * ‖A₁‖ ^ l * (Nat.choose j l : ℝ) := by ring
          _ ≤ ∑ i ∈ Finset.range (j + 1),
                ‖A₀‖ ^ (j - i) * ‖A₁‖ ^ i * (Nat.choose j i : ℝ) := hterm
          _ = (‖A₀‖ + ‖A₁‖) ^ j := by
              rw [add_comm ‖A₀‖ ‖A₁‖, add_pow]
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
      · push Not at hlj
        rw [qOp_succ_of_lt A₀ A₁ hlj, norm_zero]
        positivity
    have hf_bound : ∀ m : ℕ, ∀ s ∈ Set.Icc a t, ‖f m s‖ ≤ M m := by
      intro m s hs
      have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hts_le : t - s ≤ t - a := by linarith [hs.1]
      have hsa_nn : 0 ≤ s - a := sub_nonneg.mpr hs.1
      have hsa_le : s - a ≤ t - a := by linarith [hs.2]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      have h1 : ‖((t - s) ^ p.1 / (p.1.factorial : ℝ)) • (A₀ ^ p.1 * A₁)‖ ≤ u₁ p.1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hpow : (t - s) ^ p.1 ≤ (t - a) ^ p.1 := pow_le_pow_left₀ hts_nn hts_le p.1
        have hop : ‖A₀ ^ p.1 * A₁‖ ≤ ‖A₀‖ ^ p.1 * ‖A₁‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_pow_clm_le A₀ p.1) (norm_nonneg _))
        exact mul_le_mul (div_le_div_of_nonneg_right hpow (by positivity)) hop (norm_nonneg _)
          (by positivity)
      have h2 : ‖((s - a) ^ p.2 / (p.2.factorial : ℝ)) • qOp A₀ A₁ (p.2 + 1) l‖ ≤ u₂ p.2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hpow : (s - a) ^ p.2 ≤ (t - a) ^ p.2 := pow_le_pow_left₀ hsa_nn hsa_le p.2
        exact mul_le_mul (div_le_div_of_nonneg_right hpow (by positivity))
          (hnorm_qOp_le_add p.2) (norm_nonneg _) (by positivity)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    have hf_hasSum : ∀ s ∈ Set.Icc a t,
        HasSum (fun m => f m s)
          (NormedSpace.exp ((t - s) • A₀) * A₁ *
            dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ l (s - τ)) := by
      intro s hs
      have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hsa_nn : 0 ≤ s - a := sub_nonneg.mpr hs.1
      have hsn : (l : ℝ) * τ ≤ s - τ := by
        have hs1 : a ≤ s := hs.1
        simp only [a, Nat.cast_add, Nat.cast_one] at hs1; linarith
      have hsa_eq : s - τ - (l : ℝ) * τ = s - a := by
        simp only [a, Nat.cast_add, Nat.cast_one]; ring
      let g₁ : ℕ → X →L[ℝ] X := fun r => ((t - s) ^ r / (r.factorial : ℝ)) • (A₀ ^ r * A₁)
      let g₂ : ℕ → X →L[ℝ] X := fun j =>
        ((s - a) ^ j / (j.factorial : ℝ)) • qOp A₀ A₁ (j + 1) l
      have hhs1 : HasSum g₁ (NormedSpace.exp ((t - s) • A₀) * A₁) := by
        have h := ((ContinuousLinearMap.mul ℝ (X →L[ℝ] X)).flip A₁).hasSum
          (hasSum_exp_smul_clm A₀ (t - s))
        simpa only [g₁, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
          smul_mul_assoc] using h
      have hhs2 : HasSum g₂
          (dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ l (s - τ)) := by
        simpa only [g₂, hsa_eq] using ih hsn
      have hsn1 : Summable (fun r : ℕ => ‖g₁ r‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hu₁_sum
        simp only [g₁, norm_smul, Real.norm_of_nonneg
          (by positivity : 0 ≤ (t - s) ^ r / (r.factorial : ℝ))]
        have hpow : (t - s) ^ r ≤ (t - a) ^ r :=
          pow_le_pow_left₀ hts_nn (by linarith [hs.1]) r
        have hop : ‖A₀ ^ r * A₁‖ ≤ ‖A₀‖ ^ r * ‖A₁‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_pow_clm_le A₀ r) (norm_nonneg _))
        exact mul_le_mul (div_le_div_of_nonneg_right hpow (by positivity)) hop (norm_nonneg _)
          (by positivity)
      have hsn2 : Summable (fun j : ℕ => ‖g₂ j‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hu₂_sum
        simp only [g₂, norm_smul, Real.norm_of_nonneg
          (by positivity : 0 ≤ (s - a) ^ j / (j.factorial : ℝ))]
        have hpow : (s - a) ^ j ≤ (t - a) ^ j :=
          pow_le_pow_left₀ hsa_nn (by linarith [hs.2]) j
        exact mul_le_mul (div_le_div_of_nonneg_right hpow (by positivity))
          (hnorm_qOp_le_add j) (norm_nonneg _) (by positivity)
      have hsum_f : Summable (fun m => ∑ p ∈ Finset.antidiagonal m, g₁ p.1 * g₂ p.2) :=
        summable_sum_mul_antidiagonal_of_summable_norm' hsn1 hhs1.summable hsn2 hhs2.summable
      have htsum_eq :
          (∑' m, ∑ p ∈ Finset.antidiagonal m, g₁ p.1 * g₂ p.2) =
            NormedSpace.exp ((t - s) • A₀) * A₁ *
              dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ l (s - τ) := by
        rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn1 hsn2,
          hhs1.tsum_eq, hhs2.tsum_eq]
      rw [← htsum_eq]
      exact hsum_f.hasSum
    have hf_cont : ∀ m : ℕ, Continuous (f m) := by
      intro m
      change Continuous fun s => ∑ p ∈ Finset.antidiagonal m,
        (((t - s) ^ p.1 / (p.1.factorial : ℝ)) • (A₀ ^ p.1 * A₁)) *
          (((s - a) ^ p.2 / (p.2.factorial : ℝ)) • qOp A₀ A₁ (p.2 + 1) l)
      induction Finset.antidiagonal m using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert p s hp ihs =>
        simp only [Finset.sum_insert hp]
        exact ((((continuous_const.sub continuous_id).pow p.1).div_const _).smul
          continuous_const |>.mul
          ((((continuous_id.sub continuous_const).pow p.2).div_const _).smul
            continuous_const)).add ihs
    have hint_hasSum : HasSum (fun m => ∫ s in a..t, f m s)
        (∫ s in a..t,
          NormedSpace.exp ((t - s) • A₀) * A₁ *
            dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ l (s - τ)) := by
      rw [intervalIntegral.integral_of_le ha_le]
      simp_rw [intervalIntegral.integral_of_le ha_le]
      have htsum_int :
          (∫ s in Set.Ioc a t, ∑' m : ℕ, f m s) =
            ∫ s in Set.Ioc a t,
              NormedSpace.exp ((t - s) • A₀) * A₁ *
                dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ l (s - τ) :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs =>
          (hf_hasSum s ⟨hs.1.le, hs.2⟩).tsum_eq
      rw [← htsum_int]
      refine MeasureTheory.hasSum_integral_of_summable_integral_norm
        (fun m => (hf_cont m).integrableOn_Ioc) ?_
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun m => ?_) (hM_sum.mul_left (t - a))
      calc ∫ s in Set.Ioc a t, ‖f m s‖
          ≤ ∫ _ in Set.Ioc a t, M m := by
            refine setIntegral_mono_on ((hf_cont m).norm.integrableOn_Ioc)
              (integrableOn_const (by simp)) measurableSet_Ioc fun s hs =>
              hf_bound m s ⟨hs.1.le, hs.2⟩
        _ = (t - a) * M m := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ha_le]
    have hf_int_eval : ∀ m : ℕ,
        ∫ s in a..t, f m s =
          ((t - a) ^ (m + 1) / ((m + 1).factorial : ℝ)) • qOp A₀ A₁ (m + 2) (l + 1) := by
      intro m
      have hterm_int : ∀ p : ℕ × ℕ, IntervalIntegrable
          (fun s => (((t - s) ^ p.1 / (p.1.factorial : ℝ)) • (A₀ ^ p.1 * A₁)) *
            (((s - a) ^ p.2 / (p.2.factorial : ℝ)) • qOp A₀ A₁ (p.2 + 1) l)) volume a t := by
        intro p
        exact ((((continuous_const.sub continuous_id).pow p.1).div_const _).smul
          continuous_const |>.mul
          ((((continuous_id.sub continuous_const).pow p.2).div_const _).smul
            continuous_const)).intervalIntegrable a t
      have hint_sum : ∀ (S : Finset (ℕ × ℕ)),
          IntervalIntegrable
              (fun s => ∑ p ∈ S,
                (((t - s) ^ p.1 / (p.1.factorial : ℝ)) • (A₀ ^ p.1 * A₁)) *
                  (((s - a) ^ p.2 / (p.2.factorial : ℝ)) • qOp A₀ A₁ (p.2 + 1) l))
              volume a t ∧
            ∫ s in a..t, ∑ p ∈ S,
                (((t - s) ^ p.1 / (p.1.factorial : ℝ)) • (A₀ ^ p.1 * A₁)) *
                  (((s - a) ^ p.2 / (p.2.factorial : ℝ)) • qOp A₀ A₁ (p.2 + 1) l) =
              ∑ p ∈ S, ∫ s in a..t,
                (((t - s) ^ p.1 / (p.1.factorial : ℝ)) • (A₀ ^ p.1 * A₁)) *
                  (((s - a) ^ p.2 / (p.2.factorial : ℝ)) • qOp A₀ A₁ (p.2 + 1) l) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          refine ⟨by simp, by simp⟩
        | @insert p S hp ihS =>
          simp only [Finset.sum_insert hp]
          exact ⟨(hterm_int p).add ihS.1,
            by rw [intervalIntegral.integral_add (hterm_int p) ihS.1, ihS.2]⟩
      calc ∫ s in a..t, f m s
          = ∑ p ∈ Finset.antidiagonal m, ∫ s in a..t,
              (((t - s) ^ p.1 / (p.1.factorial : ℝ)) * ((s - a) ^ p.2 / (p.2.factorial : ℝ))) •
                (A₀ ^ p.1 * A₁ * qOp A₀ A₁ (p.2 + 1) l) := by
            rw [(hint_sum (Finset.antidiagonal m)).2]
            refine Finset.sum_congr rfl fun p _ => intervalIntegral.integral_congr fun s _ => ?_
            rw [smul_mul_smul_comm]
        _ = ∑ p ∈ Finset.antidiagonal m,
              ((t - a) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
                (A₀ ^ p.1 * A₁ * qOp A₀ A₁ (p.2 + 1) l) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [intervalIntegral.integral_smul_const, intervalIntegral_beta_factorial,
              Finset.mem_antidiagonal.mp hp]
        _ = ((t - a) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
              ∑ p ∈ Finset.antidiagonal m, A₀ ^ p.1 * A₁ * qOp A₀ A₁ (p.2 + 1) l := by
            rw [Finset.smul_sum]
        _ = ((t - a) ^ (m + 1) / ((m + 1).factorial : ℝ)) • qOp A₀ A₁ (m + 2) (l + 1) := by
            congr 1
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => A₀ ^ i * A₁ * qOp A₀ A₁ (j + 1) l)]
            rw [qOp_succ_succ]
            have hreindex :
                ∑ i ∈ Finset.range (m + 1), A₀ ^ i * A₁ * qOp A₀ A₁ (m - i + 1) l =
                  ∑ j ∈ Finset.range (m + 1), A₀ ^ (m - j) * A₁ * qOp A₀ A₁ (j + 1) l := by
              rw [← Finset.sum_range_reflect (fun j => A₀ ^ (m - j) * A₁ * qOp A₀ A₁ (j + 1) l)]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hsub : m - (m - i) = i := Nat.sub_sub_self hi'
              simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hsub]
            rw [hreindex]
            have hshift :
                ∑ j ∈ Finset.range (m + 1), A₀ ^ (m - j) * A₁ * qOp A₀ A₁ (j + 1) l =
                  ∑ i ∈ Finset.Icc 1 (m + 1), A₀ ^ (m + 1 - i) * A₁ * qOp A₀ A₁ i l := by
              refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
              · intro j hj
                rw [Finset.mem_range] at hj
                rw [Finset.mem_Icc]; omega
              · intro j₁ _ j₂ _ h; omega
              · intro i hi
                rw [Finset.mem_Icc] at hi
                exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro j _; simp
            rw [hshift]
            symm
            refine Finset.sum_subset (fun i hi => ?_) (fun i hi hnot => ?_)
            · rw [Finset.mem_Icc] at hi ⊢; omega
            · rw [Finset.mem_Icc] at hi hnot
              have hilt : i - 1 < l := by omega
              have hi1 : i = (i - 1) + 1 := by omega
              rw [hi1, qOp_succ_of_lt A₀ A₁ hilt, mul_zero]
    have hshift_hasSum :
        HasSum (fun m : ℕ =>
            ((t - a) ^ (m + 1) / ((m + 1).factorial : ℝ)) • qOp A₀ A₁ (m + 2) (l + 1))
          (∫ s in a..t,
            NormedSpace.exp ((t - s) • A₀) * A₁ *
              dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ l (s - τ)) :=
      hint_hasSum.congr_fun fun m => (hf_int_eval m).symm
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      qOp_succ_of_lt A₀ A₁ (Nat.zero_lt_succ l), smul_zero, sub_zero]
    exact hshift_hasSum

/-- Fundamental solution representation for (possibly non-permutable) bounded linear operators
`A₀, A₁ ∈ L(X)` on `n * τ < t ≤ (n + 1) * τ`. -/
theorem theorem19_nonpermutable_fundamental_solution (A₀ A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ)
    {n : ℕ} (hlo : (n : ℝ) * τ < t) (hhi : t ≤ ((n + 1 : ℕ) : ℝ) * τ) :
    dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ t =
      ∑ l ∈ Finset.range (n + 1),
        ∑' k : ℕ, ((t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l := by
  rw [dysonSeries_ofBounded_eq_sum_of_Ioc A₀ A₁ hτ hlo hhi]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hle : (l : ℝ) * τ ≤ t := by
    calc (l : ℝ) * τ ≤ (n : ℝ) * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hl))
            hτ.le
      _ ≤ t := hlo.le
  exact (dysonTerm_ofBounded_hasSum_qOp A₀ A₁ hτ l hle).tsum_eq.symm

private lemma exists_nat_le_succ_mul {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∃ N : ℕ, t ≤ ((N + 1 : ℕ) : ℝ) * τ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t / τ)
  refine ⟨N, ?_⟩
  have h1 : t < (N : ℝ) * τ := (div_lt_iff₀ hτ).mp hN
  have h2 : (N : ℝ) * τ ≤ ((N + 1 : ℕ) : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hτ.le
  linarith

/-- Rearranged positive-part series representation of `dysonSeries` for all `0 ≤ t`. -/
theorem dysonSeries_ofBounded_eq_tsum_posPart (A₀ A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ)
    (ht : 0 ≤ t) :
    dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ t =
      ∑' k : ℕ, ∑ l ∈ Finset.range (k + 1),
        (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l := by
  obtain ⟨N, hleN⟩ := exists_nat_le_succ_mul hτ t
  have hterm : ∀ l : ℕ,
      HasSum (fun k : ℕ =>
          (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l)
        (dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ l t) := by
    intro l
    by_cases hle : (l : ℝ) * τ ≤ t
    · simpa only [posPart_of_nonneg (sub_nonneg.mpr hle)] using
        dysonTerm_ofBounded_hasSum_qOp A₀ A₁ hτ l hle
    · push Not at hle
      rw [dysonTerm_of_lt _ _ hτ l hle]
      have hzero : ∀ k : ℕ,
          (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l = 0 := by
        intro k
        rw [posPart_of_nonpos (sub_nonpos.mpr hle.le)]
        cases k with
        | zero =>
          have hl0 : 0 < l := by
            by_contra hl
            have hlz : l = 0 := by omega
            subst hlz
            simp only [Nat.cast_zero, zero_mul] at hle
            linarith
          rw [qOp_succ_of_lt A₀ A₁ hl0, smul_zero]
        | succ k =>
          rw [zero_pow (Nat.succ_ne_zero k), zero_div, zero_smul]
      simp_rw [hzero]
      exact hasSum_zero
  have hsumN : HasSum
      (fun k : ℕ => ∑ l ∈ Finset.range (N + 1),
        (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l)
      (dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ t) := by
    rw [dysonSeries_eq_sum _ _ hτ ht hleN]
    exact hasSum_sum fun l _ => hterm l
  have hcongr : ∀ k : ℕ,
      ∑ l ∈ Finset.range (N + 1),
          (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l =
        ∑ l ∈ Finset.range (k + 1),
          (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l := by
    intro k
    let M := max N k
    have h1 :
        ∑ l ∈ Finset.range (N + 1),
            (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l =
          ∑ l ∈ Finset.range (M + 1),
            (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl => ?_
      rw [Finset.mem_range, not_lt] at hl
      have hle' : t ≤ (l : ℝ) * τ := by
        calc t ≤ ((N + 1 : ℕ) : ℝ) * τ := hleN
          _ ≤ (l : ℝ) * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hτ.le
      rw [posPart_of_nonpos (sub_nonpos.mpr hle')]
      cases k with
      | zero => rw [qOp_succ_of_lt A₀ A₁ (by omega : 0 < l), smul_zero]
      | succ k => rw [zero_pow (Nat.succ_ne_zero k), zero_div, zero_smul]
    have h2 :
        ∑ l ∈ Finset.range (k + 1),
            (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l =
          ∑ l ∈ Finset.range (M + 1),
            (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl => ?_
      rw [Finset.mem_range, not_lt] at hl
      rw [qOp_succ_of_lt A₀ A₁ (by omega : k < l), smul_zero]
    exact h1.trans h2.symm
  exact (hsumN.congr_fun fun k => (hcongr k).symm).tsum_eq.symm

/-- Operational shift-series representation of `dysonSeries`. -/
theorem definition28_shift_series (A₀ A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ t =
      ∑' k : ℕ,
        (((leftMulOp A₀ + leftMulOp A₁ * shiftOp τ) ^ k : Module.End ℝ (ℝ → X →L[ℝ] X))
          (fun s => (posPart s ^ k / (k.factorial : ℝ)) • (1 : X →L[ℝ] X))) t := by
  rw [dysonSeries_ofBounded_eq_tsum_posPart A₀ A₁ hτ ht]
  congr 1
  funext k
  rw [← lemma25_delayed_binomial_noncomm A₀ A₁ τ k, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  change (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l =
    qOp A₀ A₁ (k + 1) l * ((posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • (1 : X →L[ℝ] X))
  rw [mul_smul_comm, mul_one]

/-- At `τ = 0` and `0 ≤ t`, the operational shift series collapses to the classical perturbed
exponential `NormedSpace.exp (t • (A₀ + A₁))`. -/
theorem remark30_tau_zero (A₀ A₁ : X →L[ℝ] X) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : ℕ,
        (((leftMulOp A₀ + leftMulOp A₁ * shiftOp (0 : ℝ)) ^ k : Module.End ℝ (ℝ → X →L[ℝ] X))
          (fun s => (posPart s ^ k / (k.factorial : ℝ)) • (1 : X →L[ℝ] X))) t =
      NormedSpace.exp (t • (A₀ + A₁)) := by
  have hterm : ∀ k : ℕ,
      (((leftMulOp A₀ + leftMulOp A₁ * shiftOp (0 : ℝ)) ^ k : Module.End ℝ (ℝ → X →L[ℝ] X))
        (fun s => (posPart s ^ k / (k.factorial : ℝ)) • (1 : X →L[ℝ] X))) t =
        (t ^ k / (k.factorial : ℝ)) • ((A₀ + A₁) ^ k) := by
    intro k
    rw [shiftOp_zero, mul_one, ← leftMulOp_add, ← leftMulOp_pow, leftMulOp_apply,
      posPart_of_nonneg ht, mul_smul_comm, mul_one]
  simp_rw [hterm]
  exact (hasSum_exp_smul_clm (A₀ + A₁) t).tsum_eq

omit [CompleteSpace X] in
private theorem commute_exp_smul_left {A₀ A₁ : X →L[ℝ] X} (hcomm : Commute A₀ A₁) (c : ℝ) :
    Commute (NormedSpace.exp (c • A₀)) A₁ :=
  (hcomm.smul_left c).exp_left

private theorem dysonTerm_ofBounded_commute {A₀ A₁ : X →L[ℝ] X} (hcomm : Commute A₀ A₁)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ (l : ℕ) {t : ℝ}, (l : ℝ) * τ ≤ t →
      dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ l t =
        ((t - (l : ℝ) * τ) ^ l / (l.factorial : ℝ)) •
          (NormedSpace.exp ((t - (l : ℝ) * τ) • A₀) * A₁ ^ l) := by
  intro l
  induction l with
  | zero =>
    intro t ht
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul, mul_one] at ht ⊢
    exact dysonTerm_ofBounded_zero A₀ A₁ hτ ht
  | succ l ih =>
    intro t ht
    set a := ((l + 1 : ℕ) : ℝ) * τ
    rw [dysonTerm_ofBounded_succ A₀ A₁ hτ l ht]
    have hcongr : ∀ s ∈ Set.uIcc a t,
        NormedSpace.exp ((t - s) • A₀) * A₁ *
            dysonTerm (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ l (s - τ) =
          ((s - a) ^ l / (l.factorial : ℝ)) •
            (NormedSpace.exp ((t - a) • A₀) * A₁ ^ (l + 1)) := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have hsn : (l : ℝ) * τ ≤ s - τ := by
        have hs1 : a ≤ s := hs.1
        simp only [a, Nat.cast_add, Nat.cast_one] at hs1; linarith
      have hsa_eq : s - τ - (l : ℝ) * τ = s - a := by
        simp only [a, Nat.cast_add, Nat.cast_one]; ring
      rw [ih hsn, hsa_eq, mul_smul_comm]
      congr 1
      calc NormedSpace.exp ((t - s) • A₀) * A₁ * (NormedSpace.exp ((s - a) • A₀) * A₁ ^ l)
          = NormedSpace.exp ((t - s) • A₀) * (A₁ * NormedSpace.exp ((s - a) • A₀)) * A₁ ^ l := by
            simp only [mul_assoc]
        _ = NormedSpace.exp ((t - s) • A₀) * (NormedSpace.exp ((s - a) • A₀) * A₁) * A₁ ^ l := by
            rw [(commute_exp_smul_left hcomm (s - a)).eq]
        _ = (NormedSpace.exp ((t - s) • A₀) * NormedSpace.exp ((s - a) • A₀)) *
              (A₁ * A₁ ^ l) := by simp only [mul_assoc]
        _ = NormedSpace.exp ((t - a) • A₀) * A₁ ^ (l + 1) := by
            rw [← NormedSpace.exp_add_smul, pow_succ', show t - s + (s - a) = t - a by ring]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun u => u ^ l) a, sub_self, integral_pow,
      zero_pow (Nat.succ_ne_zero l), sub_zero]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

/-- For permutable bounded linear operators `A₀, A₁ ∈ L(X)`, `0 < τ`, and `0 ≤ t`, letting `A₂ =
A₁ * exp ((-τ) • A₀)`, the fundamental solution factors commutatively as `exp (t • A₀) *
pureDelayedExpOp τ A₂ t = pureDelayedExpOp τ A₂ t * exp (t • A₀)`. -/
theorem theorem31_permutable_bounded {A₀ A₁ : X →L[ℝ] X} (hcomm : Commute A₀ A₁)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    let A₂ : X →L[ℝ] X := A₁ * NormedSpace.exp ((-τ) • A₀)
    dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ t =
        NormedSpace.exp (t • A₀) * pureDelayedExpOp τ A₂ t ∧
      dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ t =
        pureDelayedExpOp τ A₂ t * NormedSpace.exp (t • A₀) := by
  intro A₂
  have hA₂_pow : ∀ l : ℕ, A₂ ^ l = NormedSpace.exp ((-((l : ℝ) * τ)) • A₀) * A₁ ^ l := by
    intro l
    have hc : Commute A₁ (NormedSpace.exp ((-τ) • A₀)) := (commute_exp_smul_left hcomm (-τ)).symm
    rw [show A₂ = A₁ * NormedSpace.exp ((-τ) • A₀) from rfl, hc.mul_pow]
    have hexp_pow :
        (NormedSpace.exp ((-τ) • A₀)) ^ l = NormedSpace.exp ((-((l : ℝ) * τ)) • A₀) := by
      induction l with
      | zero => simp [NormedSpace.exp_zero]
      | succ l ihl =>
        rw [pow_succ', ihl, ← NormedSpace.exp_add_smul]
        congr 2; push_cast; ring
    rw [hexp_pow, (commute_exp_smul_left hcomm (-((l : ℝ) * τ))).pow_right l]
  have hcomm_A₂ : Commute (NormedSpace.exp (t • A₀)) A₂ := by
    refine Commute.mul_right (commute_exp_smul_left hcomm t) ?_
    change NormedSpace.exp (t • A₀) * NormedSpace.exp ((-τ) • A₀) =
      NormedSpace.exp ((-τ) • A₀) * NormedSpace.exp (t • A₀)
    rw [← NormedSpace.exp_add_smul, ← NormedSpace.exp_add_smul, add_comm]
  obtain ⟨N, hleN⟩ := exists_nat_le_succ_mul hτ t
  have hleft : dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ t =
      NormedSpace.exp (t • A₀) * pureDelayedExpOp τ A₂ t := by
    rw [dysonSeries_eq_sum _ _ hτ ht hleN, pureDelayedExpOp_eq_sum A₂ hτ ht hleN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hle : (l : ℝ) * τ ≤ t
    · rw [dysonTerm_ofBounded_commute hcomm hτ l hle, delayIndicator_of_le hle, mul_one]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_smul_comm]
      congr 1
      rw [hA₂_pow l, ← mul_assoc, ← NormedSpace.exp_add_smul, sub_eq_add_neg]
    · push Not at hle
      rw [dysonTerm_of_lt _ _ hτ l hle, delayIndicator_of_lt hle, mul_zero, map_zero,
        zero_smul, mul_zero]
  refine ⟨hleft, hleft.trans ?_⟩
  rw [pureDelayedExpOp_eq_sum A₂ hτ ht hleN, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, (hcomm_A₂.pow_right l).eq]

/-- Pure-delay case (`A₀ = 0`). -/
theorem corollary35_pure_delay (A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    dysonSeries (StronglyContinuousSemigroup.ofBounded (0 : X →L[ℝ] X)) A₁ τ t =
      pureDelayedExpOp τ A₁ t := by
  have h := (theorem31_permutable_bounded (Commute.zero_left A₁) hτ ht).1
  simpa [NormedSpace.exp_zero] using h

/-- Delay-free case (`A₁ = 0`). -/
theorem corollary35_delay_free (A₀ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) 0 τ t =
      NormedSpace.exp (t • A₀) := by
  have h := (theorem31_permutable_bounded (Commute.zero_right A₀) hτ ht).1
  simp only [zero_mul] at h
  obtain ⟨N, hleN⟩ := exists_nat_le_succ_mul hτ t
  have hpure : pureDelayedExpOp τ (0 : X →L[ℝ] X) t = 1 := by
    rw [pureDelayedExpOp_eq_sum 0 hτ ht hleN, Finset.sum_range_succ']
    simp [ht]
  rw [h, hpure, mul_one]

/-- Uniform continuity norm bound at `0⁺`: `‖dysonSeries (ofBounded A₀) A₁ τ t - 1‖ ≤ Real.exp
((‖A₀‖ + ‖A₁‖) * t) - 1` for `0 ≤ t`. -/
theorem norm_dysonSeries_ofBounded_sub_one_le (A₀ A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ)
    (ht : 0 ≤ t) :
    ‖dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ t - 1‖ ≤
      Real.exp ((‖A₀‖ + ‖A₁‖) * t) - 1 := by
  let u : ℕ → X →L[ℝ] X := fun k =>
    ∑ l ∈ Finset.range (k + 1),
      (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) • qOp A₀ A₁ (k + 1) l
  have hu0 : u 0 = 1 := by simp [u]
  have hu_bound : ∀ k : ℕ, ‖u k‖ ≤ ((‖A₀‖ + ‖A₁‖) * t) ^ k / (k.factorial : ℝ) := by
    intro k
    have h1 : ‖u k‖ ≤ ∑ l ∈ Finset.range (k + 1),
        (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) * ‖qOp A₀ A₁ (k + 1) l‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg
        (div_nonneg (pow_nonneg (posPart_nonneg _) k) (Nat.cast_nonneg _))]
    have h2 : ∑ l ∈ Finset.range (k + 1),
          (posPart (t - (l : ℝ) * τ) ^ k / (k.factorial : ℝ)) * ‖qOp A₀ A₁ (k + 1) l‖ ≤
        ∑ l ∈ Finset.range (k + 1),
          (t ^ k / (k.factorial : ℝ)) *
            ((Nat.choose k l : ℝ) * ‖A₀‖ ^ (k - l) * ‖A₁‖ ^ l) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have hpos_le : posPart (t - (l : ℝ) * τ) ≤ t := by
        rw [posPart_def]
        exact max_le (by linarith [mul_nonneg (Nat.cast_nonneg l) hτ.le]) ht
      have hpow : posPart (t - (l : ℝ) * τ) ^ k ≤ t ^ k :=
        pow_le_pow_left₀ (posPart_nonneg _) hpos_le k
      exact mul_le_mul (div_le_div_of_nonneg_right hpow (by positivity))
        (norm_qOp_le A₀ A₁ k l) (norm_nonneg _) (by positivity)
    calc ‖u k‖
        ≤ ∑ l ∈ Finset.range (k + 1),
            (t ^ k / (k.factorial : ℝ)) *
              ((Nat.choose k l : ℝ) * ‖A₀‖ ^ (k - l) * ‖A₁‖ ^ l) := h1.trans h2
      _ = (t ^ k / (k.factorial : ℝ)) *
            ∑ l ∈ Finset.range (k + 1), ‖A₀‖ ^ (k - l) * ‖A₁‖ ^ l * (Nat.choose k l : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = (t ^ k / (k.factorial : ℝ)) * (‖A₀‖ + ‖A₁‖) ^ k := by
          rw [add_comm ‖A₀‖ ‖A₁‖, add_pow]
          congr 1
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ((‖A₀‖ + ‖A₁‖) * t) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
  have hexp_sum : Summable (fun k : ℕ => ((‖A₀‖ + ‖A₁‖) * t) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial ((‖A₀‖ + ‖A₁‖) * t)
  have hu_norm_sum : Summable (fun k => ‖u k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu_bound hexp_sum
  have hu_sum : Summable u := hu_norm_sum.of_norm
  have hsub : dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ t - 1 =
      ∑' k : ℕ, u (k + 1) := by
    rw [dysonSeries_ofBounded_eq_tsum_posPart A₀ A₁ hτ ht]
    change (∑' k : ℕ, u k) - 1 = ∑' k : ℕ, u (k + 1)
    rw [hu_sum.tsum_eq_zero_add, hu0, add_sub_cancel_left]
  rw [hsub]
  have hshift_norm : Summable (fun k => ‖u (k + 1)‖) :=
    hu_norm_sum.comp_injective Nat.succ_injective
  have hshift_exp : Summable (fun k => ((‖A₀‖ + ‖A₁‖) * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    hexp_sum.comp_injective Nat.succ_injective
  calc ‖∑' k : ℕ, u (k + 1)‖
      ≤ ∑' k : ℕ, ‖u (k + 1)‖ := norm_tsum_le_tsum_norm hshift_norm
    _ ≤ ∑' k : ℕ, ((‖A₀‖ + ‖A₁‖) * t) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
        hshift_norm.tsum_le_tsum (fun k => hu_bound (k + 1)) hshift_exp
    _ = Real.exp ((‖A₀‖ + ‖A₁‖) * t) - 1 := by
        have hsplit := hexp_sum.tsum_eq_zero_add
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
        have hexp_eq : Real.exp ((‖A₀‖ + ‖A₁‖) * t) =
            ∑' k : ℕ, ((‖A₀‖ + ‖A₁‖) * t) ^ k / (k.factorial : ℝ) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        linarith

/-- Uniform continuity at `t = 0⁺`: `dysonSeries (ofBounded A₀) A₁ τ t → 1` in operator norm
as `t → 0⁺`. -/
theorem tendsto_dysonSeries_ofBounded_zero (A₀ A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (dysonSeries (StronglyContinuousSemigroup.ofBounded A₀) A₁ τ) (𝓝[≥] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => Real.exp ((‖A₀‖ + ‖A₁‖) * t) - 1) (𝓝[≥] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => Real.exp ((‖A₀‖ + ‖A₁‖) * t) - 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact norm_dysonSeries_ofBounded_sub_one_le A₀ A₁ hτ ht

end BoundedSemigroup

/-! ## Counterexample to the Semigroup Property (Section 4, End) -/

section SemigroupCounterexample

open TauCeti.Semigroups

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private theorem counterexample_eval_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dysonSeries (StronglyContinuousSemigroup.ofBounded (1 : R2 →L[ℝ] R2)) (-1) 1 t =
      Real.exp t • (1 : R2 →L[ℝ] R2) := by
  have h := (theorem31_permutable_bounded (Commute.one_left (-1 : R2 →L[ℝ] R2))
    zero_lt_one h0).1
  rw [h, pureDelayedExpOp_of_Icc _ zero_lt_one h0 h1, mul_one, NormedSpace.exp_real_smul_one]

private theorem counterexample_eval_two :
    dysonSeries (StronglyContinuousSemigroup.ofBounded (1 : R2 →L[ℝ] R2)) (-1) 1 2 =
      (Real.exp 2 * (1 - Real.exp (-1))) • (1 : R2 →L[ℝ] R2) := by
  have h := (theorem31_permutable_bounded (Commute.one_left (-1 : R2 →L[ℝ] R2))
    zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)).1
  rw [h, NormedSpace.exp_real_smul_one, NormedSpace.exp_real_smul_one]
  have hpure := pureDelayedExpOp_eq_sum_of_Ioc (t := 2)
    ((-1 : R2 →L[ℝ] R2) * (Real.exp (-1) • (1 : R2 →L[ℝ] R2)))
    zero_lt_one (n := 1) (by norm_num) (by norm_num)
  rw [hpure]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Algebra.algebraMap_self, RingHom.id_apply, one_smul, one_mul, pow_one,
    Nat.factorial_one, neg_mul, mul_one, smul_neg]
  rw [show (2 - 1 : ℝ) = 1 by norm_num, one_smul, ← sub_eq_add_neg,
    show (1 : R2 →L[ℝ] R2) - Real.exp (-1) • (1 : R2 →L[ℝ] R2) =
      (1 - Real.exp (-1)) • (1 : R2 →L[ℝ] R2) by rw [sub_smul, one_smul],
    smul_mul_smul_comm, mul_one]

/-- Counterexample to the semigroup property: on `X = EuclideanSpace ℝ (Fin 2)` with `τ = 1`,
`A₀ = I`, `A₁ = -I`, the delayed fundamental solution fails the semigroup property: `S 1 * S 1 ≠
S (1 + 1)`. -/
theorem counterexample_semigroup_failure :
    let S := dysonSeries
      (StronglyContinuousSemigroup.ofBounded (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (-1) 1
    S 1 * S 1 ≠ S (1 + 1) ∧ ¬ ∀ t s, 0 ≤ t → 0 ≤ s → S t * S s = S (t + s) := by
  intro S
  have hne : S 1 * S 1 ≠ S (1 + 1) := by
    intro heq
    have h1 := counterexample_eval_Icc zero_le_one le_rfl
    have h2 := counterexample_eval_two
    change dysonSeries (StronglyContinuousSemigroup.ofBounded (1 : R2 →L[ℝ] R2)) (-1) 1 1 *
        dysonSeries (StronglyContinuousSemigroup.ofBounded (1 : R2 →L[ℝ] R2)) (-1) 1 1 =
      dysonSeries (StronglyContinuousSemigroup.ofBounded (1 : R2 →L[ℝ] R2)) (-1) 1 (1 + 1) at heq
    rw [show (1 + 1 : ℝ) = 2 by norm_num, h1, h2, smul_mul_smul_comm, mul_one,
      ← Real.exp_add, show (1 + 1 : ℝ) = 2 by norm_num] at heq
    let v : R2 := EuclideanSpace.single 0 1
    have hv : v ≠ 0 := by
      intro hv0
      have h0 : v 0 = (0 : R2) 0 := congrArg (fun w => w 0) hv0
      simp [v] at h0
    have happ : (Real.exp 2 • (1 : R2 →L[ℝ] R2)) v =
        ((Real.exp 2 * (1 - Real.exp (-1))) • (1 : R2 →L[ℝ] R2)) v :=
      congrArg (fun f => f v) heq
    simp only [smul_apply, one_apply_eq_self] at happ
    have hsc : Real.exp 2 = Real.exp 2 * (1 - Real.exp (-1)) := smul_left_injective ℝ hv happ
    have hpos : 0 < Real.exp 2 * Real.exp (-1) := mul_pos (Real.exp_pos 2) (Real.exp_pos (-1))
    linarith
  exact ⟨hne, fun hall => hne (hall 1 1 zero_le_one zero_le_one)⟩

/-- Counterexample showing that the semigroup property can hold on `[0, 2]` (at `t = s = 1/2`):
the literal statement `S t * S s ≠ S (t + s)` for *all* `t, s ∈ [0, 2]` is false at `t = s = 1 /
2`, where `S (1 / 2) * S (1 / 2) = S (1 / 2 + 1 / 2)` holds. -/
theorem erratum_counterexample_equality_half :
    let S := dysonSeries
      (StronglyContinuousSemigroup.ofBounded (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (-1) 1
    S (1 / 2) * S (1 / 2) = S (1 / 2 + 1 / 2) := by
  intro S
  change dysonSeries (StronglyContinuousSemigroup.ofBounded (1 : R2 →L[ℝ] R2)) (-1) 1 (1 / 2) *
      dysonSeries (StronglyContinuousSemigroup.ofBounded (1 : R2 →L[ℝ] R2)) (-1) 1 (1 / 2) =
    dysonSeries (StronglyContinuousSemigroup.ofBounded (1 : R2 →L[ℝ] R2)) (-1) 1 (1 / 2 + 1 / 2)
  rw [counterexample_eval_Icc (by norm_num) (by norm_num),
    show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num,
    counterexample_eval_Icc zero_le_one le_rfl,
    smul_mul_smul_comm, mul_one, ← Real.exp_add, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]

end SemigroupCounterexample

end Papers.arxiv_2110_12515

end
