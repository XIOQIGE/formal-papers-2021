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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Admissible Discrete Weights and Gram–Schmidt Orthogonal Polynomials

This module establishes the foundational definitions and basic algebraic properties for discrete
orthogonal polynomials on $\mathbb{N}$ associated with an admissible strictly positive discrete
weight $w : \mathbb{N} \to \mathbb{R}$ possessing finite algebraic power moments of all orders.

Starting from the discrete weighted inner product
$$\langle P, Q \rangle_w = \sum_{k=0}^{\infty} P(k)\, Q(k)\, w(k),$$
we prove summability, finite moment expansion, bilinearity, symmetry, and positive definiteness on
$\mathbb{R}[X]$, define the Gram–Schmidt monic orthogonal sequence $\{M_n\}_{n \ge 0}$ and the
normalized sequence $\{P_n\}_{n \ge 0}$, and introduce the leading, subleading, sub-subleading,
and three-term recurrence coefficient sequences $a_n, b_n, c_n, A_n, B_n$.

## Main declarations

* `Papers.«arxiv-2107.00943».IsAdmissibleDiscreteWeight`,
  `Papers.«arxiv-2107.00943».discreteInner`: admissible discrete weights on $\mathbb{N}$ and the
  discrete weighted inner product on $\mathbb{R}[X]$.
* `Papers.«arxiv-2107.00943».discreteInner_eq_sum_moments`,
  `Papers.«arxiv-2107.00943».discreteInner_self_pos`: moment expansion and positive definiteness
  of the discrete inner product.
* `Papers.«arxiv-2107.00943».discreteMonicOrthoPoly`,
  `Papers.«arxiv-2107.00943».discreteOrthoPoly`: Gram–Schmidt monic orthogonal and normalized
  orthonormal polynomial sequences.
* `Papers.«arxiv-2107.00943».discreteLeadCoeff`, `Papers.«arxiv-2107.00943».discreteSubleadCoeff`,
  `Papers.«arxiv-2107.00943».discreteSubsubleadCoeff`, `Papers.«arxiv-2107.00943».discreteRecA`,
  `Papers.«arxiv-2107.00943».discreteRecB`: top three polynomial coefficients $a_n, b_n, c_n$ and
  three-term recurrence coefficients $A_n, B_n$.
* `Papers.«arxiv-2107.00943».exists_sum_repr_of_natDegree`: finite basis expansion of a polynomial
  in terms of any degree-graded polynomial sequence.

## Source correspondence

`main.tex` (`arXiv:2107.00943`):
* Eq. `(1.1)`: `Papers.«arxiv-2107.00943».discreteInner`,
  `Papers.«arxiv-2107.00943».discreteOrthoPoly`.
* Eqs. `(1.14)`--`(1.15)`: `Papers.«arxiv-2107.00943».discreteRecA`,
  `Papers.«arxiv-2107.00943».discreteRecB`.
* Eq. `(2.39)`: `Papers.«arxiv-2107.00943».discreteLeadCoeff`,
  `Papers.«arxiv-2107.00943».discreteSubleadCoeff`,
  `Papers.«arxiv-2107.00943».discreteSubsubleadCoeff`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Filter Polynomial
open scoped Polynomial Topology

namespace Papers.arxiv_2107_00943

/-! ### Section 1: Admissible discrete weights and inner product on `ℕ` -/

/-- A discrete weight `w : ℕ → ℝ` on `ℕ` is *admissible* if `w k > 0` for every `k : ℕ` and
all algebraic power moments `∑' k : ℕ, (k : ℝ) ^ m * w k` are summable. -/
def IsAdmissibleDiscreteWeight (w : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < w k) ∧ ∀ m : ℕ, Summable (fun k : ℕ ↦ (k : ℝ) ^ m * w k)

theorem isAdmissibleDiscreteWeight_def (w : ℕ → ℝ) :
    IsAdmissibleDiscreteWeight w =
      ((∀ k : ℕ, 0 < w k) ∧ ∀ m : ℕ, Summable (fun k : ℕ ↦ (k : ℝ) ^ m * w k)) := rfl

@[simp, grind =]
theorem isAdmissibleDiscreteWeight_iff {w : ℕ → ℝ} :
    IsAdmissibleDiscreteWeight w ↔
      (∀ k : ℕ, 0 < w k) ∧ ∀ m : ℕ, Summable (fun k : ℕ ↦ (k : ℝ) ^ m * w k) := Iff.rfl

/-- Every value `w k` of an admissible discrete weight is strictly positive. -/
theorem IsAdmissibleDiscreteWeight.pos {w : ℕ → ℝ} (hw : IsAdmissibleDiscreteWeight w) (k : ℕ) :
    0 < w k := hw.1 k

/-- Every value `w k` of an admissible discrete weight is nonnegative. -/
theorem IsAdmissibleDiscreteWeight.nonneg {w : ℕ → ℝ} (hw : IsAdmissibleDiscreteWeight w) (k : ℕ) :
    0 ≤ w k := (hw.1 k).le

/-- Every monomial moment series `∑' k : ℕ, (k : ℝ) ^ m * w k` of an admissible discrete weight is
summable. -/
theorem IsAdmissibleDiscreteWeight.summable_pow_mul {w : ℕ → ℝ}
    (hw : IsAdmissibleDiscreteWeight w) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * w k) := hw.2 m

/-- An admissible discrete weight is itself summable on `ℕ`. -/
theorem IsAdmissibleDiscreteWeight.summable {w : ℕ → ℝ} (hw : IsAdmissibleDiscreteWeight w) :
    Summable w := by simpa using hw.2 0

/-- Discrete weighted inner product `∑' k : ℕ, P(k) * Q(k) * w(k)` of two real polynomials on `ℕ`.
-/
noncomputable def discreteInner (w : ℕ → ℝ) (P Q : ℝ[X]) : ℝ :=
  ∑' k : ℕ, P.eval (k : ℝ) * Q.eval (k : ℝ) * w k

theorem discreteInner_def (w : ℕ → ℝ) (P Q : ℝ[X]) :
    discreteInner w P Q = ∑' k : ℕ, P.eval (k : ℝ) * Q.eval (k : ℝ) * w k := rfl

@[simp, grind =]
theorem discreteInner_zero_left (w : ℕ → ℝ) (Q : ℝ[X]) : discreteInner w 0 Q = 0 := by
  simp [discreteInner_def]

@[simp, grind =]
theorem discreteInner_zero_right (w : ℕ → ℝ) (P : ℝ[X]) : discreteInner w P 0 = 0 := by
  simp [discreteInner_def]

/-- The discrete inner product is symmetric in its polynomial arguments. -/
theorem discreteInner_comm (w : ℕ → ℝ) (P Q : ℝ[X]) :
    discreteInner w P Q = discreteInner w Q P :=
  tsum_congr fun _ ↦ by ring

/-- Scalar homogeneity of `discreteInner` in the left polynomial argument. -/
theorem discreteInner_C_mul_left (w : ℕ → ℝ) (c : ℝ) (P Q : ℝ[X]) :
    discreteInner w (C c * P) Q = c * discreteInner w P Q := by
  rw [discreteInner_def, discreteInner_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp [mul_assoc]

/-- Scalar homogeneity of `discreteInner` in the right polynomial argument. -/
theorem discreteInner_C_mul_right (w : ℕ → ℝ) (c : ℝ) (P Q : ℝ[X]) :
    discreteInner w P (C c * Q) = c * discreteInner w P Q := by
  rw [discreteInner_comm, discreteInner_C_mul_left, discreteInner_comm]

@[simp, grind =]
theorem discreteInner_neg_left (w : ℕ → ℝ) (P Q : ℝ[X]) :
    discreteInner w (-P) Q = -discreteInner w P Q := by
  simpa using discreteInner_C_mul_left w (-1) P Q

@[simp, grind =]
theorem discreteInner_neg_right (w : ℕ → ℝ) (P Q : ℝ[X]) :
    discreteInner w P (-Q) = -discreteInner w P Q := by
  simpa using discreteInner_C_mul_right w (-1) P Q

section AdmissibleInner

variable {w : ℕ → ℝ} (hw : IsAdmissibleDiscreteWeight w)
include hw

/-- Under an admissible discrete weight `w`, `k ↦ P.eval (k : ℝ) * w k` is summable for every
real polynomial `P`. -/
theorem summable_eval_mul_weight (P : ℝ[X]) :
    Summable (fun k : ℕ ↦ P.eval (k : ℝ) * w k) := by
  have hfun : (fun k : ℕ ↦ P.eval (k : ℝ) * w k) =
      fun k : ℕ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((k : ℝ) ^ i * w k) := by
    ext k
    rw [P.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]
  exact summable_sum fun i _ ↦ (hw.summable_pow_mul i).mul_left (P.coeff i)

/-- Under an admissible discrete weight `w`, `k ↦ P.eval (k : ℝ) * Q.eval (k : ℝ) * w k` is
summable for all real polynomials `P, Q`. -/
theorem summable_eval_mul_eval_mul_weight (P Q : ℝ[X]) :
    Summable (fun k : ℕ ↦ P.eval (k : ℝ) * Q.eval (k : ℝ) * w k) := by
  have hfun : (fun k : ℕ ↦ P.eval (k : ℝ) * Q.eval (k : ℝ) * w k) =
      fun k : ℕ ↦ (P * Q).eval (k : ℝ) * w k := by ext k; simp [eval_mul]
  rw [hfun]
  exact summable_eval_mul_weight hw (P * Q)

/-- Expansion of `discreteInner w P Q` in terms of algebraic power moments up to prescribed degree
bounds `P.natDegree ≤ d` and `Q.natDegree ≤ e`. -/
theorem discreteInner_eq_sum_moments_of_natDegree_le {P Q : ℝ[X]} {d e : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ e) :
    discreteInner w P Q =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        P.coeff i * Q.coeff j * ∑' k : ℕ, (k : ℝ) ^ (i + j) * w k := by
  have hP_eval := P.eval_eq_sum_range' (Nat.lt_succ_of_le hP)
  have hQ_eval := Q.eval_eq_sum_range' (Nat.lt_succ_of_le hQ)
  have hfun : (fun k : ℕ ↦ P.eval (k : ℝ) * Q.eval (k : ℝ) * w k) =
      fun k : ℕ ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (P.coeff i * Q.coeff j) * ((k : ℝ) ^ (i + j) * w k) := by
    ext k
    rw [hP_eval (k : ℝ), hQ_eval (k : ℝ), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  rw [discreteInner_def, hfun, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Summable.tsum_finsetSum]
    · exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_left
    · exact fun j _ ↦ (hw.summable_pow_mul (i + j)).mul_left (P.coeff i * Q.coeff j)
  · exact fun i _ ↦ summable_sum fun j _ ↦
      (hw.summable_pow_mul (i + j)).mul_left (P.coeff i * Q.coeff j)

/-- Expansion of `discreteInner w P Q` as a finite bilinear combination of algebraic power moments
`∑' k : ℕ, (k : ℝ) ^ (i + j) * w k`. -/
theorem discreteInner_eq_sum_moments (P Q : ℝ[X]) :
    discreteInner w P Q =
      ∑ i ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (Q.natDegree + 1),
        P.coeff i * Q.coeff j * ∑' k : ℕ, (k : ℝ) ^ (i + j) * w k :=
  discreteInner_eq_sum_moments_of_natDegree_le hw le_rfl le_rfl

/-- Additivity of `discreteInner` in the left polynomial argument. -/
theorem discreteInner_add_left (P₁ P₂ Q : ℝ[X]) :
    discreteInner w (P₁ + P₂) Q = discreteInner w P₁ Q + discreteInner w P₂ Q := by
  have hfun : (fun k : ℕ ↦ (P₁ + P₂).eval (k : ℝ) * Q.eval (k : ℝ) * w k) =
      fun k : ℕ ↦ P₁.eval (k : ℝ) * Q.eval (k : ℝ) * w k +
        P₂.eval (k : ℝ) * Q.eval (k : ℝ) * w k := by ext k; simp only [eval_add]; ring
  rw [discreteInner_def, hfun,
    (summable_eval_mul_eval_mul_weight hw P₁ Q).tsum_add
      (summable_eval_mul_eval_mul_weight hw P₂ Q)]
  rfl

/-- Additivity of `discreteInner` in the right polynomial argument. -/
theorem discreteInner_add_right (P Q₁ Q₂ : ℝ[X]) :
    discreteInner w P (Q₁ + Q₂) = discreteInner w P Q₁ + discreteInner w P Q₂ := by
  rw [discreteInner_comm, discreteInner_add_left hw, discreteInner_comm w Q₁,
    discreteInner_comm w Q₂]

/-- Subtraction law for `discreteInner` in the left polynomial argument. -/
theorem discreteInner_sub_left (P₁ P₂ Q : ℝ[X]) :
    discreteInner w (P₁ - P₂) Q = discreteInner w P₁ Q - discreteInner w P₂ Q := by
  rw [sub_eq_add_neg, discreteInner_add_left hw, discreteInner_neg_left, sub_eq_add_neg]

/-- Subtraction law for `discreteInner` in the right polynomial argument. -/
theorem discreteInner_sub_right (P Q₁ Q₂ : ℝ[X]) :
    discreteInner w P (Q₁ - Q₂) = discreteInner w P Q₁ - discreteInner w P Q₂ := by
  rw [sub_eq_add_neg, discreteInner_add_right hw, discreteInner_neg_right, sub_eq_add_neg]

/-- Finite-sum linearity of `discreteInner` in the left polynomial argument. -/
theorem discreteInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (Q : ℝ[X]) :
    discreteInner w (∑ i ∈ s, f i) Q = ∑ i ∈ s, discreteInner w (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, discreteInner_add_left hw, ih, Finset.sum_insert ha]

/-- Finite-sum linearity of `discreteInner` in the right polynomial argument. -/
theorem discreteInner_sum_right {ι : Type*} (P : ℝ[X]) (s : Finset ι) (f : ι → ℝ[X]) :
    discreteInner w P (∑ i ∈ s, f i) = ∑ i ∈ s, discreteInner w P (f i) := by
  rw [discreteInner_comm, discreteInner_sum_left hw]
  exact Finset.sum_congr rfl fun i _ ↦ discreteInner_comm w (f i) P

/-- Nonnegativity of the discrete squared norm `discreteInner w P P`. -/
theorem discreteInner_self_nonneg (P : ℝ[X]) : 0 ≤ discreteInner w P P :=
  tsum_nonneg fun k ↦ mul_nonneg (mul_self_nonneg (P.eval (k : ℝ))) (hw.nonneg k)

end AdmissibleInner

/-- Every nonzero real polynomial `P ≠ 0` takes a nonzero value at some integer `k ≥ k₀`. -/
theorem exists_nat_ge_eval_ne_zero {P : ℝ[X]} (hP : P ≠ 0) (k₀ : ℕ) :
    ∃ k ≥ k₀, P.eval (k : ℝ) ≠ 0 := by
  by_contra hall
  push Not at hall
  let f : ℕ → ℝ := fun m ↦ ((k₀ + m : ℕ) : ℝ)
  have hf_inj : Function.Injective f := fun _ _ hm ↦ Nat.add_left_cancel (Nat.cast_injective hm)
  let S : Finset ℝ := (Finset.range (P.natDegree + 1)).image f
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    exact hall (k₀ + m) (Nat.le_add_right k₀ m)
  have hcard_S : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hle1 : P.natDegree + 1 ≤ P.roots.toFinset.card := hcard_S ▸ Finset.card_le_card hS_sub
  have hle2 : P.roots.toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le P.roots).trans (card_roots' P)
  omega

/-- Positive definiteness of `discreteInner`: for any admissible discrete weight `w` and nonzero
polynomial `P ≠ 0`, `0 < discreteInner w P P`. -/
theorem discreteInner_self_pos {w : ℕ → ℝ} (hw : IsAdmissibleDiscreteWeight w)
    {P : ℝ[X]} (hP : P ≠ 0) :
    0 < discreteInner w P P := by
  obtain ⟨k₀, _, hk₀⟩ := exists_nat_ge_eval_ne_zero hP 0
  have hpos : 0 < P.eval (k₀ : ℝ) * P.eval (k₀ : ℝ) * w k₀ :=
    mul_pos (mul_self_pos.mpr hk₀) (hw.pos k₀)
  exact lt_of_lt_of_le hpos ((summable_eval_mul_eval_mul_weight hw P P).le_tsum k₀ fun j _ ↦
    mul_nonneg (mul_self_nonneg (P.eval (j : ℝ))) (hw.nonneg j))

/-- Under an admissible discrete weight `w`, `discreteInner w P P = 0` if and only if `P = 0`. -/
theorem discreteInner_self_eq_zero_iff {w : ℕ → ℝ} (hw : IsAdmissibleDiscreteWeight w)
    {P : ℝ[X]} :
    discreteInner w P P = 0 ↔ P = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hP ↦ by simp [hP]⟩
  by_contra hne
  exact (discreteInner_self_pos hw hne).ne' h0

/-! ### Section 2: Constructive Gram–Schmidt orthonormal sequence and coefficients -/

/-- The `n`-th monic discrete orthogonal polynomial constructed by Gram--Schmidt orthogonalization
of the monomial sequence `{X^n}_{n ≥ 0}` with respect to `discreteInner w`. -/
noncomputable def discreteMonicOrthoPoly (w : ℕ → ℝ) : ℕ → ℝ[X] :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
    X ^ n - ∑ j ∈ (Finset.range n).attach,
      C (discreteInner w (X ^ n) (rec j.1 (Finset.mem_range.mp j.2)) /
        discreteInner w (rec j.1 (Finset.mem_range.mp j.2))
          (rec j.1 (Finset.mem_range.mp j.2))) *
      rec j.1 (Finset.mem_range.mp j.2)

/-- Unfolding recurrence for `discreteMonicOrthoPoly`. -/
theorem discreteMonicOrthoPoly_def (w : ℕ → ℝ) (n : ℕ) :
    discreteMonicOrthoPoly w n =
      X ^ n - ∑ j ∈ Finset.range n,
        C (discreteInner w (X ^ n) (discreteMonicOrthoPoly w j) /
          discreteInner w (discreteMonicOrthoPoly w j) (discreteMonicOrthoPoly w j)) *
        discreteMonicOrthoPoly w j := by
  conv_lhs => rw [discreteMonicOrthoPoly, WellFounded.fix_eq]
  congr 1
  rw [← Finset.sum_attach (Finset.range n)]
  rfl

@[simp, grind =]
theorem discreteMonicOrthoPoly_zero (w : ℕ → ℝ) : discreteMonicOrthoPoly w 0 = 1 := by
  rw [discreteMonicOrthoPoly_def]; simp

/-- The `n`-th normalized discrete orthonormal polynomial with positive leading coefficient
associated with `w : ℕ → ℝ`. -/
noncomputable def discreteOrthoPoly (w : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  C (1 / √(discreteInner w (discreteMonicOrthoPoly w n) (discreteMonicOrthoPoly w n))) *
    discreteMonicOrthoPoly w n

theorem discreteOrthoPoly_def (w : ℕ → ℝ) (n : ℕ) :
    discreteOrthoPoly w n =
      C (1 / √(discreteInner w (discreteMonicOrthoPoly w n) (discreteMonicOrthoPoly w n))) *
        discreteMonicOrthoPoly w n := rfl

/-- Leading coefficient `a_n = [X^n] P_n` of `discreteOrthoPoly w n`. -/
noncomputable def discreteLeadCoeff (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  (discreteOrthoPoly w n).coeff n

theorem discreteLeadCoeff_def (w : ℕ → ℝ) (n : ℕ) :
    discreteLeadCoeff w n = (discreteOrthoPoly w n).coeff n := rfl

/-- Subleading coefficient `b_n = [X^{n-1}] P_n` of `discreteOrthoPoly w n` (`0` for `n = 0`). -/
noncomputable def discreteSubleadCoeff (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (discreteOrthoPoly w n).coeff (n - 1)

theorem discreteSubleadCoeff_def (w : ℕ → ℝ) (n : ℕ) :
    discreteSubleadCoeff w n = if n = 0 then 0 else (discreteOrthoPoly w n).coeff (n - 1) := rfl

@[simp, grind =]
theorem discreteSubleadCoeff_zero (w : ℕ → ℝ) : discreteSubleadCoeff w 0 = 0 := rfl

@[simp, grind =]
theorem discreteSubleadCoeff_succ (w : ℕ → ℝ) (n : ℕ) :
    discreteSubleadCoeff w (n + 1) = (discreteOrthoPoly w (n + 1)).coeff n := by
  simp [discreteSubleadCoeff_def]

/-- Sub-subleading coefficient `c_n = [X^{n-2}] P_n` of `discreteOrthoPoly w n`
(`0` for `n < 2`). -/
noncomputable def discreteSubsubleadCoeff (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < 2 then 0 else (discreteOrthoPoly w n).coeff (n - 2)

theorem discreteSubsubleadCoeff_def (w : ℕ → ℝ) (n : ℕ) :
    discreteSubsubleadCoeff w n = if n < 2 then 0 else (discreteOrthoPoly w n).coeff (n - 2) := rfl

@[simp, grind =]
theorem discreteSubsubleadCoeff_zero (w : ℕ → ℝ) : discreteSubsubleadCoeff w 0 = 0 := rfl

@[simp, grind =]
theorem discreteSubsubleadCoeff_one (w : ℕ → ℝ) : discreteSubsubleadCoeff w 1 = 0 := rfl

@[simp, grind =]
theorem discreteSubsubleadCoeff_add_two (w : ℕ → ℝ) (n : ℕ) :
    discreteSubsubleadCoeff w (n + 2) = (discreteOrthoPoly w (n + 2)).coeff n := by
  simp [discreteSubsubleadCoeff_def]

/-- Off-diagonal three-term recurrence coefficient `A_n = a_{n-1} / a_n` (`0` for `n = 0`). -/
noncomputable def discreteRecA (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else discreteLeadCoeff w (n - 1) / discreteLeadCoeff w n

theorem discreteRecA_def (w : ℕ → ℝ) (n : ℕ) :
    discreteRecA w n =
      if n = 0 then 0 else discreteLeadCoeff w (n - 1) / discreteLeadCoeff w n := rfl

@[simp, grind =]
theorem discreteRecA_zero (w : ℕ → ℝ) : discreteRecA w 0 = 0 := rfl

@[simp, grind =]
theorem discreteRecA_succ (w : ℕ → ℝ) (n : ℕ) :
    discreteRecA w (n + 1) = discreteLeadCoeff w n / discreteLeadCoeff w (n + 1) := by
  simp [discreteRecA_def]

/-- Diagonal three-term recurrence coefficient `B_n = b_n / a_n - b_{n+1} / a_{n+1}`. -/
noncomputable def discreteRecB (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  discreteSubleadCoeff w n / discreteLeadCoeff w n -
    discreteSubleadCoeff w (n + 1) / discreteLeadCoeff w (n + 1)

theorem discreteRecB_def (w : ℕ → ℝ) (n : ℕ) :
    discreteRecB w n =
      discreteSubleadCoeff w n / discreteLeadCoeff w n -
        discreteSubleadCoeff w (n + 1) / discreteLeadCoeff w (n + 1) := rfl

private lemma discreteMonicOrthoPoly_monic_and_natDegree (w : ℕ → ℝ) (n : ℕ) :
    (discreteMonicOrthoPoly w n).Monic ∧ (discreteMonicOrthoPoly w n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [discreteMonicOrthoPoly_def]
    set S : ℝ[X] := ∑ j ∈ Finset.range n,
      C (discreteInner w (X ^ n) (discreteMonicOrthoPoly w j) /
        discreteInner w (discreteMonicOrthoPoly w j) (discreteMonicOrthoPoly w j)) *
      discreteMonicOrthoPoly w j
    have hdeg_lt : S.degree < (X ^ n : ℝ[X]).degree := by
      refine Finset.sum_induction _ (fun q : ℝ[X] ↦ q.degree < (X ^ n : ℝ[X]).degree)
        (fun _ _ ha hb ↦ lt_of_le_of_lt (degree_add_le _ _) (max_lt ha hb))
        (by rw [degree_zero, degree_X_pow]; exact WithBot.bot_lt_coe n) fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      have hd : (discreteMonicOrthoPoly w j).natDegree = j := (ih j hjn).2
      rw [degree_X_pow]
      calc (C _ * discreteMonicOrthoPoly w j).degree
          ≤ (C _).degree + (discreteMonicOrthoPoly w j).degree := degree_mul_le _ _
        _ ≤ 0 + (discreteMonicOrthoPoly w j).degree := by gcongr; exact degree_C_le
        _ = (discreteMonicOrthoPoly w j).degree := zero_add _
        _ ≤ ((discreteMonicOrthoPoly w j).natDegree : WithBot ℕ) := degree_le_natDegree
        _ = (j : WithBot ℕ) := by rw [hd]
        _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr hjn
    refine ⟨(monic_X_pow n).sub_of_left hdeg_lt, ?_⟩
    have hdeg_eq : (X ^ n - S).degree = (X ^ n : ℝ[X]).degree :=
      degree_sub_eq_left_of_degree_lt hdeg_lt
    rw [degree_X_pow] at hdeg_eq
    exact natDegree_eq_of_degree_eq_some hdeg_eq

/-- Every Gram--Schmidt polynomial `discreteMonicOrthoPoly w n` is monic. -/
theorem discreteMonicOrthoPoly_monic (w : ℕ → ℝ) (n : ℕ) :
    (discreteMonicOrthoPoly w n).Monic := (discreteMonicOrthoPoly_monic_and_natDegree w n).1

/-- Every Gram--Schmidt polynomial `discreteMonicOrthoPoly w n` has degree `n`. -/
@[simp, grind =]
theorem natDegree_discreteMonicOrthoPoly (w : ℕ → ℝ) (n : ℕ) :
    (discreteMonicOrthoPoly w n).natDegree = n :=
  (discreteMonicOrthoPoly_monic_and_natDegree w n).2

/-- Every Gram--Schmidt polynomial `discreteMonicOrthoPoly w n` is nonzero. -/
theorem discreteMonicOrthoPoly_ne_zero (w : ℕ → ℝ) (n : ℕ) :
    discreteMonicOrthoPoly w n ≠ 0 := (discreteMonicOrthoPoly_monic w n).ne_zero

/-- The degree of `discreteOrthoPoly w n` never exceeds `n`. -/
theorem natDegree_discreteOrthoPoly_le (w : ℕ → ℝ) (n : ℕ) :
    (discreteOrthoPoly w n).natDegree ≤ n := by
  rw [discreteOrthoPoly_def]
  exact (natDegree_C_mul_le _ _).trans_eq (natDegree_discreteMonicOrthoPoly w n)

/-- Expresses `discreteLeadCoeff w n` as the reciprocal square root of the `n`-th monic squared
norm. -/
theorem discreteLeadCoeff_eq_one_div_sqrt (w : ℕ → ℝ) (n : ℕ) :
    discreteLeadCoeff w n =
      1 / √(discreteInner w (discreteMonicOrthoPoly w n) (discreteMonicOrthoPoly w n)) := by
  rw [discreteLeadCoeff_def, discreteOrthoPoly_def, coeff_C_mul]
  have h1 : (discreteMonicOrthoPoly w n).coeff n = 1 := by
    have h := (discreteMonicOrthoPoly_monic w n).coeff_natDegree
    rwa [natDegree_discreteMonicOrthoPoly] at h
  rw [h1, mul_one]

/-- Expresses `discreteOrthoPoly w n` as `C (discreteLeadCoeff w n) * discreteMonicOrthoPoly w n`.
-/
theorem discreteOrthoPoly_eq_C_leadCoeff_mul (w : ℕ → ℝ) (n : ℕ) :
    discreteOrthoPoly w n = C (discreteLeadCoeff w n) * discreteMonicOrthoPoly w n := by
  rw [discreteOrthoPoly_def, discreteLeadCoeff_eq_one_div_sqrt]

/-- Any polynomial `Q` of degree at most `n` is a finite linear combination of a degree-graded
polynomial family `P : ℕ → ℝ[X]` with `(P k).natDegree = k` and `P k ≠ 0` for `k ≤ n`. -/
theorem exists_sum_repr_of_natDegree {P : ℕ → ℝ[X]} {n : ℕ}
    (hdeg : ∀ k ≤ n, (P k).natDegree = k) (hne : ∀ k ≤ n, P k ≠ 0)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ n) :
    ∃ c : ℕ → ℝ, Q = ∑ j ∈ Finset.range (n + 1), C (c j) * P j := by
  induction n generalizing Q with
  | zero =>
    let c0 : ℝ := (P 0).coeff 0
    have hP0_eq : P 0 = C c0 := eq_C_of_natDegree_eq_zero (hdeg 0 le_rfl)
    have hP0_c : c0 ≠ 0 := fun hc ↦ hne 0 le_rfl (by rw [hP0_eq, hc, map_zero])
    refine ⟨fun _ ↦ Q.coeff 0 / c0, ?_⟩
    rw [Finset.sum_range_one]
    dsimp only
    rw [hP0_eq, ← C_mul, div_mul_cancel₀ _ hP0_c]
    exact eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ)
  | succ m ih =>
    have hPm_deg : (P (m + 1)).natDegree = m + 1 := hdeg (m + 1) le_rfl
    have hlc_eq : (P (m + 1)).leadingCoeff = (P (m + 1)).coeff (m + 1) := by
      rw [leadingCoeff, hPm_deg]
    have hPm_c : (P (m + 1)).coeff (m + 1) ≠ 0 :=
      hlc_eq ▸ leadingCoeff_ne_zero.mpr (hne (m + 1) le_rfl)
    let a : ℝ := Q.coeff (m + 1) / (P (m + 1)).coeff (m + 1)
    let R : ℝ[X] := Q - C a * P (m + 1)
    have hR : R.natDegree ≤ m := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [R, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · dsimp only [a]; rw [div_mul_cancel₀ _ hPm_c, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hlt),
          coeff_eq_zero_of_natDegree_lt (by rw [hPm_deg]; exact hlt), mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := ih (fun k hk ↦ hdeg k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hne k (Nat.le_succ_of_le hk)) hR
    refine ⟨fun j ↦ if j = m + 1 then a else c' j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ Finset.range (m + 1), C (if j = m + 1 then a else c' j) * P j = R := by
      rw [hc']
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_range.mp hj).ne]
    rw [hsum]; simp [R]

end Papers.arxiv_2107_00943

end
