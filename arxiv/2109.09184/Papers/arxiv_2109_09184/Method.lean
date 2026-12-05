module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridha Moussa, James Tipton, "A Unified
   Approach to Computing the Zeros of Classical Orthogonal Polynomials", arXiv:2109.09184 (v1),
   https://arxiv.org/abs/2109.09184. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.NodalDerivative

import Mathlib.Topology.Algebra.Polynomial

/-!
# Section 2: General Sturm–Liouville Equilibrium Equations for Polynomial Roots

Formalizes Section 2 (`Method`) of Moussa and Tipton (arXiv:2109.09184v1):

1. **Logarithmic derivative identities** for a real polynomial
   `y = C c_n * ∏ i : Fin n, (X - C (x i))` with `c_n ≠ 0` and distinct real zeros `x : Fin n → ℝ`,
   matching Equations `(1)`, `(2)`, and `(3)` of `body.tex`.
2. **Lemma 1** (`linear_mul_deriv_div_eval`, `quadratic_mul_secondDeriv_div_eval`): long-division
   and partial-fraction expansions of `(μ * t + ν) * (y'(t) / y(t))` and
   `(a * t^2 + b * t + c) * (y''(t) / y(t))`.
3. **Proposition 1** (`sturmLiouville_zeros_eq`, `sturmLiouville_zeros_eq_of_roots`): for any
   degree-`n` polynomial solution `y` to `(a X^2 + b X + c) y'' + (μ X + ν) y' + κ y = 0` with `n`
   distinct real zeros `x₀, ..., x_{n-1}`, the zeros satisfy the equilibrium equations
   `2 * ∑ j ∈ Finset.univ.erase k, (a * x k ^ 2 + b * x k + c) / (x k - x j) + ν + μ * x k = 0`,
   proved via Lemma 1 and the limiting partial-fraction residue calculation of the paper.

## Source correspondence

* `body.tex`, Section 2 (`Method`, lines 20–69):
  - Eq. `(1)` (line 25): `eval_deriv_div_eval_eq_sum`.
  - Eq. `(2)` (line 26): `eval_secondDeriv_div_eval_eq_double_sum`,
    `eval_secondDeriv_div_eval_eq_two_mul_sum_lt`.
  - Eq. `(3)` (line 27): `quadratic_div_linear_mul_linear_eq_partial_fraction`.
  - `Lemma 1` (lines 31–50): `linear_mul_deriv_div_eval`, `quadratic_mul_secondDeriv_div_eval`.
  - `Proposition 1` (lines 52–69): `tendsto_sturmLiouville_residue`, `sturmLiouville_zeros_eq`,
    `sturmLiouville_zeros_eq_of_roots`.

## Formalization Notes

None (minor typographical slip `b_j` for `b x_j` in Equation `(3)`, `body.tex:27`, is corrected in
the formalized identity).
-/

public section

open Finset Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2109_09184

section LogDerivIdentities

/-- The factored polynomial `C cₙ * ∏ i : Fin n, (X - C (x i))` over `ℝ`. -/
noncomputable def factoredRealPoly {n : ℕ} (cₙ : ℝ) (x : Fin n → ℝ) : ℝ[X] :=
  C cₙ * Lagrange.nodal univ x

/-- Definitional expansion of `factoredRealPoly`. -/
theorem factoredRealPoly_def {n : ℕ} (cₙ : ℝ) (x : Fin n → ℝ) :
    factoredRealPoly cₙ x = C cₙ * ∏ i : Fin n, (X - C (x i)) := by
  rw [factoredRealPoly, Lagrange.nodal]

/-- `factoredRealPoly` equals `C cₙ * Lagrange.nodal Finset.univ x`. -/
theorem factoredRealPoly_eq_C_mul_nodal {n : ℕ} (cₙ : ℝ) (x : Fin n → ℝ) :
    factoredRealPoly cₙ x = C cₙ * Lagrange.nodal univ x := by
  rw [factoredRealPoly]

/-- Evaluation of `factoredRealPoly cₙ x` at `t : ℝ`. -/
@[simp, grind =]
theorem eval_factoredRealPoly {n : ℕ} (cₙ : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    (factoredRealPoly cₙ x).eval t = cₙ * ∏ i : Fin n, (t - x i) := by
  rw [factoredRealPoly_eq_C_mul_nodal, eval_mul, eval_C, Lagrange.eval_nodal]

/-- Nonvanishing of `factoredRealPoly cₙ x` away from its roots when `cₙ ≠ 0`. -/
theorem eval_factoredRealPoly_ne_zero {n : ℕ} {cₙ : ℝ} (hc : cₙ ≠ 0) (x : Fin n → ℝ) {t : ℝ}
    (ht : ∀ i, t ≠ x i) : (factoredRealPoly cₙ x).eval t ≠ 0 := by
  rw [eval_factoredRealPoly]
  exact mul_ne_zero hc (prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (ht i))

/-- Logarithmic first derivative of `y = factoredRealPoly cₙ x` (`cₙ ≠ 0`):
`y'(t) / y(t) = ∑ i, 1 / (t - xᵢ)` whenever `∀ i, t ≠ xᵢ`. -/
theorem eval_deriv_div_eval_eq_sum {n : ℕ} {cₙ : ℝ} (hc : cₙ ≠ 0) (x : Fin n → ℝ) {t : ℝ}
    (ht : ∀ i, t ≠ x i) :
    (factoredRealPoly cₙ x).derivative.eval t / (factoredRealPoly cₙ x).eval t =
      ∑ i : Fin n, 1 / (t - x i) :=
  eval_derivative_C_mul_nodal_div_eval hc univ x fun i _ ↦ ht i

/-- Double-sum logarithmic second derivative identity for `y = factoredRealPoly cₙ x` (`cₙ ≠ 0`,
`∀ i, t ≠ x i`):
`y''(t) / y(t) = ∑ i, ∑ j ∈ Finset.univ.erase i, 1 / ((t - xᵢ) * (t - xⱼ))`. -/
theorem eval_secondDeriv_div_eval_eq_double_sum {n : ℕ} {cₙ : ℝ} (hc : cₙ ≠ 0) (x : Fin n → ℝ)
    {t : ℝ} (ht : ∀ i, t ≠ x i) :
    (factoredRealPoly cₙ x).derivative.derivative.eval t / (factoredRealPoly cₙ x).eval t =
      ∑ i : Fin n, ∑ j ∈ univ.erase i, 1 / ((t - x i) * (t - x j)) := by
  have hsub := eval_second_derivative_C_mul_nodal_div_eval_sub_sq hc univ x fun i _ ↦ ht i
  rw [eval_derivative_C_mul_nodal_div_eval hc univ x fun i _ ↦ ht i] at hsub
  have h1 : (derivative^[2] (C cₙ * Lagrange.nodal univ x)) =
      (C cₙ * Lagrange.nodal univ x).derivative.derivative := rfl
  rw [h1] at hsub
  rw [factoredRealPoly_eq_C_mul_nodal]
  have hsq : (∑ i : Fin n, 1 / (t - x i)) ^ 2 - ∑ i : Fin n, 1 / (t - x i) ^ 2 =
      ∑ i : Fin n, ∑ j ∈ univ.erase i, 1 / ((t - x i) * (t - x j)) := by
    rw [sq, sum_mul]
    have hsplit : ∀ i : Fin n,
        (1 / (t - x i) * ∑ j : Fin n, 1 / (t - x j)) - 1 / (t - x i) ^ 2 =
          ∑ j ∈ univ.erase i, 1 / ((t - x i) * (t - x j)) := fun i ↦ by
      rw [← add_sum_erase (univ : Finset (Fin n)) (fun j ↦ 1 / (t - x j)) (mem_univ i),
        mul_add, one_div_mul_one_div, ← sq, add_sub_cancel_left, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [one_div_mul_one_div]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ hsplit i
  linarith

/-- Ordered-pair logarithmic second derivative identity for `y = factoredRealPoly cₙ x` (`cₙ ≠ 0`,
`∀ i, t ≠ x i`):
`y''(t) / y(t) = 2 * ∑ i, ∑ j ∈ univ.filter (i < ·), 1 / ((t - xᵢ) * (t - xⱼ))`. -/
theorem eval_secondDeriv_div_eval_eq_two_mul_sum_lt {n : ℕ} {cₙ : ℝ} (hc : cₙ ≠ 0) (x : Fin n → ℝ)
    {t : ℝ} (ht : ∀ i, t ≠ x i) :
    (factoredRealPoly cₙ x).derivative.derivative.eval t / (factoredRealPoly cₙ x).eval t =
      2 * ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), 1 / ((t - x i) * (t - x j)) := by
  have hsub := eval_second_derivative_C_mul_nodal_div_eval_sub_sq hc univ x fun i _ ↦ ht i
  rw [eval_derivative_C_mul_nodal_div_eval hc univ x fun i _ ↦ ht i] at hsub
  have hpair := Lagrange.two_mul_sum_lt_sub_sq (univ : Finset (Fin n)) fun i ↦ 1 / (t - x i)
  have h1 : (derivative^[2] (C cₙ * Lagrange.nodal univ x)) =
      (C cₙ * Lagrange.nodal univ x).derivative.derivative := rfl
  rw [h1] at hsub
  rw [factoredRealPoly_eq_C_mul_nodal]
  have hsq : ∀ i : Fin n, (1 / (t - x i)) ^ 2 = 1 / (t - x i) ^ 2 := fun i ↦ by
    rw [one_div, one_div, inv_pow]
  have hprod : (∑ j : Fin n, ∑ k ∈ univ.filter (j < ·), (1 / (t - x j)) * (1 / (t - x k))) =
      ∑ j : Fin n, ∑ k ∈ univ.filter (j < ·), 1 / ((t - x j) * (t - x k)) := by
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ one_div_mul_one_div _ _
  simp_rw [hsq] at hpair
  rw [hprod] at hpair
  linarith

/-- Partial fraction decomposition for `xᵢ ≠ xⱼ`, `t ≠ xᵢ`, and `t ≠ xⱼ`:
`(a * t^2 + b * t + c) / ((t - xᵢ) * (t - xⱼ)) =`
`a + (a * xᵢ^2 + b * xᵢ + c) / ((xᵢ - xⱼ) * (t - xᵢ)) +`
`(a * xⱼ^2 + b * xⱼ + c) / ((xⱼ - xᵢ) * (t - xⱼ))`. -/
theorem quadratic_div_linear_mul_linear_eq_partial_fraction (a b c xi xj t : ℝ)
    (hij : xi ≠ xj) (hti : t ≠ xi) (htj : t ≠ xj) :
    (a * t ^ 2 + b * t + c) / ((t - xi) * (t - xj)) =
      a + (a * xi ^ 2 + b * xi + c) / ((xi - xj) * (t - xi)) +
        (a * xj ^ 2 + b * xj + c) / ((xj - xi) * (t - xj)) := by
  have h1 : xi - xj ≠ 0 := sub_ne_zero.mpr hij
  have h2 : xj - xi ≠ 0 := sub_ne_zero.mpr hij.symm
  have h3 : t - xi ≠ 0 := sub_ne_zero.mpr hti
  have h4 : t - xj ≠ 0 := sub_ne_zero.mpr htj
  field_simp [h1, h2, h3, h4]
  ring

end LogDerivIdentities

section Lemma1AndProp1

/-- Long-division partial-fraction identity for `y = factoredRealPoly cₙ x` (`cₙ ≠ 0`,
`∀ i, t ≠ x i`): `(μ * t + ν) * (y'(t) / y(t)) = μ * n + ∑ i, (ν + μ * xᵢ) / (t - xᵢ)`. -/
theorem linear_mul_deriv_div_eval {n : ℕ} {cₙ : ℝ} (hc : cₙ ≠ 0) (x : Fin n → ℝ) (μ ν t : ℝ)
    (ht : ∀ i, t ≠ x i) :
    (μ * t + ν) *
        ((factoredRealPoly cₙ x).derivative.eval t / (factoredRealPoly cₙ x).eval t) =
      μ * n + ∑ i : Fin n, (ν + μ * x i) / (t - x i) := by
  rw [eval_deriv_div_eval_eq_sum hc x ht, mul_sum]
  have hterm : ∀ i : Fin n, (μ * t + ν) * (1 / (t - x i)) = μ + (ν + μ * x i) / (t - x i) := by
    intro i
    have hti : t - x i ≠ 0 := sub_ne_zero.mpr (ht i)
    field_simp [hti]
    ring
  simp_rw [hterm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Partial-fraction expansion of `(a * t^2 + b * t + c) * (y''(t) / y(t))` for
`y = factoredRealPoly cₙ x` (`cₙ ≠ 0`, `x` injective, `∀ i, t ≠ x i`), equal to
`a * (n^2 - n) + 2 * ∑ i, ∑ j ∈ Finset.univ.erase i,`
`(a * xᵢ^2 + b * xᵢ + c) / ((xᵢ - xⱼ) * (t - xᵢ))`. -/
theorem quadratic_mul_secondDeriv_div_eval {n : ℕ} {cₙ : ℝ} (hc : cₙ ≠ 0) {x : Fin n → ℝ}
    (hx : Function.Injective x) (a b c t : ℝ) (ht : ∀ i, t ≠ x i) :
    (a * t ^ 2 + b * t + c) *
        ((factoredRealPoly cₙ x).derivative.derivative.eval t / (factoredRealPoly cₙ x).eval t) =
      a * ((n : ℝ) ^ 2 - n) +
        2 * ∑ i : Fin n, ∑ j ∈ univ.erase i,
          (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i)) := by
  rw [eval_secondDeriv_div_eval_eq_two_mul_sum_lt hc x ht]
  have hpf : ∀ i : Fin n,
      ∑ j ∈ univ.filter (i < ·),
        (a * t ^ 2 + b * t + c) * (1 / ((t - x i) * (t - x j))) =
      ∑ j ∈ univ.filter (i < ·),
        (a + (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i)) +
          (a * x j ^ 2 + b * x j + c) / ((x j - x i) * (t - x j))) := by
    intro i
    refine sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := (mem_filter.mp hj).2
    rw [mul_one_div,
      quadratic_div_linear_mul_linear_eq_partial_fraction a b c (x i) (x j) t
        (hx.ne hij.ne) (ht i) (ht j)]
  have hcount : 2 * ∑ _i : Fin n, ∑ _j ∈ univ.filter (_i < ·), a = a * ((n : ℝ) ^ 2 - n) := by
    have hcard : 2 * ∑ i : Fin n, (univ.filter (i < ·)).card = n * (n - 1) := by
      have hsum : ∀ i : Fin n, (univ.filter (i < ·)).card = n - 1 - i.val := fun i ↦ by
        have hbij : (univ.filter (i < ·)).card = (Finset.Ioo i.val n).card := by
          refine card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
          · exact Finset.mem_Ioo.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩
          · intro m hm
            obtain ⟨him, hmn⟩ := Finset.mem_Ioo.mp hm
            exact ⟨⟨m, hmn⟩, mem_filter.mpr ⟨mem_univ _, him⟩, rfl⟩
        rw [hbij, Nat.card_Ioo]
        omega
      simp_rw [hsum]
      clear hsum
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, Fin.sum_univ_eq_sum_range (fun k ↦ m - k) (m + 1),
          show (∑ k ∈ range (m + 1), (m - k)) = ∑ k ∈ range (m + 1), (m + 1 - 1 - k) from rfl,
          Finset.sum_range_reflect (fun k ↦ k) (m + 1), mul_comm 2,
          Finset.sum_range_id_mul_two]
        simp only [Nat.add_sub_cancel]
    have hcardR : 2 * ((∑ i : Fin n, (univ.filter (i < ·)).card : ℕ) : ℝ) = (n : ℝ) ^ 2 - n := by
      have hcast :
          ((2 * ∑ i : Fin n, (univ.filter (i < ·)).card : ℕ) : ℝ) =
            ((n * (n - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hcard
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel] at hcast
        push_cast at hcast ⊢
        linarith
    have hconst : ∑ i : Fin n, ∑ _j ∈ univ.filter (i < ·), a =
        ((∑ i : Fin n, (univ.filter (i < ·)).card : ℕ) : ℝ) * a := by
      simp [sum_const, nsmul_eq_mul, sum_mul]
    rw [hconst, ← mul_assoc, hcardR, mul_comm]
  let g : Fin n → Fin n → ℝ := fun i j ↦
    (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i))
  have hswap : (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), (g i j + g j i)) =
      ∑ i : Fin n, ∑ j ∈ univ.erase i, g i j := by
    have h1 : ∀ i : Fin n,
        ∑ j ∈ univ.filter (i < ·), g i j + ∑ j ∈ univ.filter (· < i), g i j =
          ∑ j ∈ univ.erase i, g i j := fun i ↦ by
      have hdisj : Disjoint (univ.filter (i < ·)) (univ.filter (· < i)) :=
        Finset.disjoint_filter.mpr fun j _ hij hji ↦ lt_asymm hij hji
      have hunion : univ.filter (i < ·) ∪ univ.filter (· < i) = univ.erase i := by
        ext j
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase]
        exact ⟨fun h ↦ ⟨h.elim LT.lt.ne' LT.lt.ne, trivial⟩,
          fun hne ↦ (lt_or_gt_of_ne hne.1).symm⟩
      rw [← sum_union hdisj, hunion]
    have h2 : (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), g j i) =
        ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), g i j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    calc
      ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), (g i j + g j i)
          = (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), g i j) +
              ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), g j i := by
            simp_rw [sum_add_distrib]
      _ = (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), g i j) +
            ∑ i : Fin n, ∑ j ∈ univ.filter (· < i), g i j := by rw [h2]
      _ = ∑ i : Fin n, (∑ j ∈ univ.filter (i < ·), g i j +
            ∑ j ∈ univ.filter (· < i), g i j) := by rw [← sum_add_distrib]
      _ = ∑ i : Fin n, ∑ j ∈ univ.erase i, g i j := sum_congr rfl fun i _ ↦ h1 i
  calc
    (a * t ^ 2 + b * t + c) *
        (2 * ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), 1 / ((t - x i) * (t - x j)))
        = 2 * ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·),
            (a * t ^ 2 + b * t + c) * (1 / ((t - x i) * (t - x j))) := by
          rw [mul_left_comm, mul_sum]
          refine congrArg (2 * ·) (sum_congr rfl fun i _ ↦ ?_)
          rw [mul_sum]
    _ = 2 * ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·),
          (a + (g i j + g j i)) := by
        refine congrArg (2 * ·) (sum_congr rfl fun i _ ↦ ?_)
        rw [hpf i]
        exact sum_congr rfl fun j _ ↦ by dsimp [g]; ring
    _ = (2 * ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), a) +
          2 * ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), (g i j + g j i) := by
        simp_rw [sum_add_distrib, mul_add]
    _ = a * ((n : ℝ) ^ 2 - n) + 2 * ∑ i : Fin n, ∑ j ∈ univ.erase i, g i j := by
        rw [hcount, hswap]

/-- Punctured limit extracting the `k`-th equilibrium residue as `t → x k` (for injective `x`)
after multiplying the partial-fraction Sturm–Liouville expansion by `t - x k`. -/
theorem tendsto_sturmLiouville_residue {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (a b c μ ν κ : ℝ) (k : Fin n) :
    Tendsto (fun t : ℝ ↦
      2 * (t - x k) * ∑ i : Fin n, ∑ j ∈ univ.erase i,
        (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i)) +
      (t - x k) * ∑ i : Fin n, (ν + μ * x i) / (t - x i) +
      (t - x k) * (κ + a * ((n : ℝ) ^ 2 - n) + μ * n))
      (𝓝[≠] x k)
      (𝓝 (2 * ∑ j ∈ univ.erase k, (a * x k ^ 2 + b * x k + c) / (x k - x j) + ν + μ * x k)) := by
  let L : ℝ → ℝ := fun t ↦
    2 * ∑ j ∈ univ.erase k, (a * x k ^ 2 + b * x k + c) / (x k - x j) +
    2 * ∑ i ∈ univ.erase k, (t - x k) * ∑ j ∈ univ.erase i,
      (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i)) +
    (ν + μ * x k) +
    ∑ i ∈ univ.erase k, (t - x k) * ((ν + μ * x i) / (t - x i)) +
    (t - x k) * (κ + a * ((n : ℝ) ^ 2 - n) + μ * n)
  have hcont : ContinuousAt L (x k) := by
    have h1 : ContinuousAt (fun t : ℝ ↦ 2 * ∑ i ∈ univ.erase k,
        (t - x k) * ∑ j ∈ univ.erase i,
          (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i))) (x k) := by
      refine continuousAt_const.mul (tendsto_finsetSum _ fun i hi ↦ ?_)
      have hki : x k - x i ≠ 0 := sub_ne_zero.mpr (hx.ne (mem_erase.mp hi).1.symm)
      refine (continuousAt_id.sub continuousAt_const).mul
        (tendsto_finsetSum _ fun j hj ↦ ?_)
      have hij : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm)
      exact continuousAt_const.div
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
        (mul_ne_zero hij hki)
    have h2 : ContinuousAt (fun t : ℝ ↦ ∑ i ∈ univ.erase k,
        (t - x k) * ((ν + μ * x i) / (t - x i))) (x k) := by
      refine tendsto_finsetSum _ fun i hi ↦ ?_
      have hki : x k - x i ≠ 0 := sub_ne_zero.mpr (hx.ne (mem_erase.mp hi).1.symm)
      refine (continuousAt_id.sub continuousAt_const).mul ?_
      exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) hki
    have h3 : ContinuousAt (fun t : ℝ ↦ (t - x k) * (κ + a * ((n : ℝ) ^ 2 - n) + μ * n))
        (x k) :=
      (continuousAt_id.sub continuousAt_const).mul continuousAt_const
    exact (((continuousAt_const.add h1).add continuousAt_const).add h2).add h3
  have hval : L (x k) =
      2 * ∑ j ∈ univ.erase k, (a * x k ^ 2 + b * x k + c) / (x k - x j) + ν + μ * x k := by
    simp only [L, sub_self, zero_mul, sum_const_zero, mul_zero, add_zero]
    ring
  have hlimL : Tendsto L (𝓝[≠] x k)
      (𝓝 (2 * ∑ j ∈ univ.erase k, (a * x k ^ 2 + b * x k + c) / (x k - x j) + ν + μ * x k)) := by
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlimL.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have htk : t - x k ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht)
  have hsplit1 : (∑ i : Fin n, ∑ j ∈ univ.erase i,
      (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i))) =
      (∑ j ∈ univ.erase k, (a * x k ^ 2 + b * x k + c) / ((x k - x j) * (t - x k))) +
        ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase i,
          (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i)) :=
    (add_sum_erase univ _ (mem_univ k)).symm
  have hk1 : 2 * (t - x k) *
      ∑ j ∈ univ.erase k, (a * x k ^ 2 + b * x k + c) / ((x k - x j) * (t - x k)) =
      2 * ∑ j ∈ univ.erase k, (a * x k ^ 2 + b * x k + c) / (x k - x j) := by
    rw [mul_assoc, mul_sum]
    refine congrArg (2 * ·) (sum_congr rfl fun j hj ↦ ?_)
    have hkj : x k - x j ≠ 0 := sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm)
    field_simp [htk, hkj]
  have hsplit2 : (∑ i : Fin n, (ν + μ * x i) / (t - x i)) =
      (ν + μ * x k) / (t - x k) + ∑ i ∈ univ.erase k, (ν + μ * x i) / (t - x i) :=
    (add_sum_erase univ _ (mem_univ k)).symm
  have hk2 : (t - x k) * ((ν + μ * x k) / (t - x k)) = ν + μ * x k :=
    mul_div_cancel₀ _ htk
  have hkA : 2 * (t - x k) * ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase i,
      (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i)) =
      2 * ∑ i ∈ univ.erase k, (t - x k) * ∑ j ∈ univ.erase i,
        (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i)) := by
    rw [mul_assoc, mul_sum]
  have hkB : (t - x k) * ∑ i ∈ univ.erase k, (ν + μ * x i) / (t - x i) =
      ∑ i ∈ univ.erase k, (t - x k) * ((ν + μ * x i) / (t - x i)) :=
    mul_sum _ _ _
  have hk2B : (t - x k) * ((ν + μ * x k) / (t - x k) +
      ∑ i ∈ univ.erase k, (ν + μ * x i) / (t - x i)) =
      (ν + μ * x k) + ∑ i ∈ univ.erase k, (t - x k) * ((ν + μ * x i) / (t - x i)) := by
    rw [mul_add, hk2, hkB]
  dsimp only [L]
  rw [hsplit1, mul_add (2 * (t - x k)), hk1, hkA, hsplit2, hk2B]
  ring

/-- Equilibrium identity for a factored polynomial `factoredRealPoly cₙ x` (`cₙ ≠ 0`, `x`
injective) solving `(a X^2 + b X + c) y'' + (μ X + ν) y' + κ y = 0`: for every `k : Fin n`,
`2 * ∑ j ∈ Finset.univ.erase k, (a * x k ^ 2 + b * x k + c) / (x k - x j) + ν + μ * x k = 0`. -/
theorem sturmLiouville_zeros_eq {n : ℕ} {cₙ : ℝ} (hc : cₙ ≠ 0) {x : Fin n → ℝ}
    (hx : Function.Injective x) (a b c μ ν κ : ℝ)
    (hode : (C a * X ^ 2 + C b * X + C c) * (factoredRealPoly cₙ x).derivative.derivative +
      (C μ * X + C ν) * (factoredRealPoly cₙ x).derivative +
      C κ * factoredRealPoly cₙ x = 0) (k : Fin n) :
    2 * ∑ j ∈ univ.erase k, (a * x k ^ 2 + b * x k + c) / (x k - x j) + ν + μ * x k = 0 := by
  have hev_ne : ∀ᶠ t : ℝ in 𝓝[≠] x k, ∀ i : Fin n, t ≠ x i := by
    rw [eventually_all]
    intro i
    rcases eq_or_ne i k with rfl | hik
    · exact eventually_mem_nhdsWithin
    · exact nhdsWithin_le_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds (hx.ne hik.symm))
  have hev_zero : (fun t : ℝ ↦
      2 * (t - x k) * ∑ i : Fin n, ∑ j ∈ univ.erase i,
        (a * x i ^ 2 + b * x i + c) / ((x i - x j) * (t - x i)) +
      (t - x k) * ∑ i : Fin n, (ν + μ * x i) / (t - x i) +
      (t - x k) * (κ + a * ((n : ℝ) ^ 2 - n) + μ * n)) =ᶠ[𝓝[≠] x k] fun _ ↦ 0 := by
    filter_upwards [hev_ne] with t ht
    have hy0 : (factoredRealPoly cₙ x).eval t ≠ 0 := eval_factoredRealPoly_ne_zero hc x ht
    have hev := congrArg (eval t) hode
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev
    have hdiv := congrArg (· / (factoredRealPoly cₙ x).eval t) hev
    simp only [zero_div, add_div, mul_div_assoc, div_self hy0, mul_one] at hdiv
    rw [quadratic_mul_secondDeriv_div_eval hc hx a b c t ht,
      linear_mul_deriv_div_eval hc x μ ν t ht] at hdiv
    have hmul := congrArg ((t - x k) * ·) hdiv
    simp only [mul_zero] at hmul
    linear_combination hmul
  exact tendsto_nhds_unique (tendsto_sturmLiouville_residue hx a b c μ ν κ k)
    (tendsto_const_nhds.congr' hev_zero.symm)

/-- Equilibrium identity for an arbitrary degree-`n` real polynomial `y` with `n` distinct real
roots `x₀, ..., x_{n-1}` solving `(a X^2 + b X + c) y'' + (μ X + ν) y' + κ y = 0`:
`2 * ∑ j ∈ Finset.univ.erase k, (a * x k ^ 2 + b * x k + c) / (x k - x j) + ν + μ * x k = 0`. -/
theorem sturmLiouville_zeros_eq_of_roots {n : ℕ} {y : ℝ[X]} (hy_deg : y.natDegree = n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hroot : ∀ i, y.eval (x i) = 0)
    (a b c μ ν κ : ℝ)
    (hode : (C a * X ^ 2 + C b * X + C c) * y.derivative.derivative +
      (C μ * X + C ν) * y.derivative + C κ * y = 0) (k : Fin n) :
    2 * ∑ j ∈ univ.erase k, (a * x k ^ 2 + b * x k + c) / (x k - x j) + ν + μ * x k = 0 := by
  have hy_ne : y ≠ 0 := by
    intro h0
    have hn : 0 < n := Fin.pos k
    simp [h0] at hy_deg
    omega
  have hsub : univ.image x ⊆ y.roots.toFinset := fun r hr ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hr
    rw [Multiset.mem_toFinset, mem_roots hy_ne, IsRoot.def]
    exact hroot i
  have hcard_img : (univ.image x).card = n := by rw [card_image_of_injective _ hx, card_fin]
  have hle1 : n ≤ y.roots.toFinset.card := hcard_img.symm.trans_le (card_le_card hsub)
  have hle2 : y.roots.toFinset.card ≤ y.roots.card := Multiset.toFinset_card_le _
  have hle3 : y.roots.card ≤ n := by simpa [hy_deg] using card_roots' y
  have hcard_fin : y.roots.toFinset.card = n := le_antisymm (hle2.trans hle3) hle1
  have hcard_roots : y.roots.card = n := le_antisymm hle3 (hle1.trans hle2)
  have hy_splits : y.Splits := splits_iff_card_roots.mpr (by rw [hcard_roots, hy_deg])
  have hnodup : y.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard_fin.trans hcard_roots.symm)
  have hy_eq : y = factoredRealPoly y.leadingCoeff x := by
    rw [factoredRealPoly_eq_C_mul_nodal]
    have hval : y.roots.toFinset.val = y.roots := Multiset.dedup_eq_self.mpr hnodup
    conv_lhs => rw [hy_splits.eq_prod_roots, ← hval]
    congr 1
    rw [(eq_of_subset_of_card_le hsub (by rw [hcard_fin, hcard_img])).symm, Lagrange.nodal]
    exact prod_image fun i _ j _ hij ↦ hx hij
  rw [hy_eq] at hode
  exact sturmLiouville_zeros_eq (leadingCoeff_ne_zero.mpr hy_ne) hx a b c μ ν κ hode k

end Lemma1AndProp1

end Papers.arxiv_2109_09184

end
