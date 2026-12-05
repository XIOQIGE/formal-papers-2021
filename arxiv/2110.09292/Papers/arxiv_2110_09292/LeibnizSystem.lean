module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Xenophontos, "A formula for the
   $n^{th}$ derivative of the quotient of two functions", arXiv:2110.09292 (v1),
   https://arxiv.org/abs/2110.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Leibniz Expansion and Lower Triangular Linear System for Quotient Derivatives

This module formalizes the setup and linear-system derivation in Christos Xenophontos,
*A formula for the $n^{th}$ derivative of the quotient of two functions* (`arXiv:2110.09292v1`).
Writing `y = u / v` near a point `x` where `v x ≠ 0`, applying Leibniz's rule to `u = y * v`,
and normalizing by factorials yields a lower triangular Toeplitz system of `n + 1` linear
equations for the normalized derivatives `y^{(j)}(x) / j!`.

## Main declarations

* `Papers.arxiv_2110_09292.taylorCoeff`: the `k`-th normalized derivative `f^{(k)}(x) / k!`.
* `Papers.arxiv_2110_09292.taylorVec`: the vector `(f^{(r)}(x) / r!)_{r = 0}^n`.
* `Papers.arxiv_2110_09292.quotientDerivMatrix`: the `(n + 1) × (n + 1)` lower triangular
  Toeplitz matrix with `(r, j)`-entry `v^{(r - j)}(x) / (r - j)!` for `j ≤ r` and `0` for `r < j`.
* `Papers.arxiv_2110_09292.iteratedDeriv_eq_sum_factorial`: Leibniz expansion of `u^{(r)}(x)` in
  terms of `(u / v)^{(j)}(x)` and `v^{(r - j)}(x)`.
* `Papers.arxiv_2110_09292.taylorCoeff_eq_sum`: normalized expansion of `u^{(r)}(x) / r!` as
  the Cauchy product of `(u / v)^{(j)}(x) / j!` and `v^{(r - j)}(x) / (r - j)!`.
* `Papers.arxiv_2110_09292.quotientDerivMatrix_mulVec_taylorVec`: the lower triangular matrix
  system `L *ᵥ Y = U` of `n + 1` equations.

## Source correspondence

* `iteratedDeriv_eq_sum_factorial` formalizes the first unnumbered display equation in
  `main.tex` (lines 88–91).
* `taylorCoeff_eq_sum` formalizes the second unnumbered display equation in
  `main.tex` (lines 94–97).
* `quotientDerivMatrix` and `quotientDerivMatrix_mulVec_taylorVec` formalize the `(n + 1) × (n + 1)`
  lower triangular linear system in `main.tex` (lines 101–128).

## Formalization Notes

None.
-/

public section

open scoped Topology Nat
open Filter Finset Matrix

namespace Papers.arxiv_2110_09292

section NormalizedDerivatives

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The `k`-th normalized derivative `f^{(k)}(x) / k!` of a function `f : 𝕜 → 𝕜` at `x`. -/
@[expose] noncomputable def taylorCoeff (k : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  iteratedDeriv k f x / (k.factorial : 𝕜)

/-- Definitional unfolding lemma for `taylorCoeff`. -/
theorem taylorCoeff_def (k : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    taylorCoeff k f x = iteratedDeriv k f x / (k.factorial : 𝕜) :=
  rfl

@[simp]
theorem taylorCoeff_zero (f : 𝕜 → 𝕜) (x : 𝕜) :
    taylorCoeff 0 f x = f x := by
  simp [taylorCoeff_def]

/-- Multiplying `taylorCoeff k f x` by `k!` recovers `iteratedDeriv k f x`
in characteristic zero. -/
theorem taylorCoeff_mul_factorial [CharZero 𝕜] (k : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    taylorCoeff k f x * (k.factorial : 𝕜) = iteratedDeriv k f x := by
  rw [taylorCoeff_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- The vector `(f^{(r)}(x) / r!)_{r = 0}^n` of normalized derivatives up to order `n`. -/
@[expose] noncomputable def taylorVec (n : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) : Fin (n + 1) → 𝕜 :=
  fun r : Fin (n + 1) ↦ taylorCoeff r f x

/-- Definitional unfolding lemma for `taylorVec`. -/
theorem taylorVec_def (n : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) :
    taylorVec n f x = fun r : Fin (n + 1) ↦ taylorCoeff r f x :=
  rfl

@[simp]
theorem taylorVec_apply (n : ℕ) (f : 𝕜 → 𝕜) (x : 𝕜) (r : Fin (n + 1)) :
    taylorVec n f x r = taylorCoeff r f x :=
  rfl

/-- The `(n + 1) × (n + 1)` lower triangular Toeplitz matrix of normalized derivatives of `v` at
`x`, whose `(r, j)`-entry is `v^{(r - j)}(x) / (r - j)!` for `j ≤ r` and `0` for `r < j`. -/
@[expose] noncomputable def quotientDerivMatrix (n : ℕ) (v : 𝕜 → 𝕜) (x : 𝕜) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  Matrix.of fun r j : Fin (n + 1) ↦ if (j : ℕ) ≤ r then taylorCoeff ((r : ℕ) - j) v x else 0

/-- Definitional unfolding lemma for `quotientDerivMatrix`. -/
theorem quotientDerivMatrix_def (n : ℕ) (v : 𝕜 → 𝕜) (x : 𝕜) :
    quotientDerivMatrix n v x =
      Matrix.of fun r j : Fin (n + 1) ↦ if (j : ℕ) ≤ r then taylorCoeff ((r : ℕ) - j) v x else 0 :=
  rfl

@[simp]
theorem quotientDerivMatrix_apply_of_le (n : ℕ) (v : 𝕜 → 𝕜) (x : 𝕜)
    {r j : Fin (n + 1)} (hjr : (j : ℕ) ≤ r) :
    quotientDerivMatrix n v x r j = taylorCoeff ((r : ℕ) - j) v x := by
  simp only [quotientDerivMatrix_def, Matrix.of_apply, hjr, ↓reduceIte]

@[simp]
theorem quotientDerivMatrix_apply_of_lt (n : ℕ) (v : 𝕜 → 𝕜) (x : 𝕜)
    {r j : Fin (n + 1)} (hrj : (r : ℕ) < j) :
    quotientDerivMatrix n v x r j = 0 := by
  simp only [quotientDerivMatrix_def, Matrix.of_apply, Nat.not_le_of_lt hrj, ↓reduceIte]

/-- Each diagonal entry of `quotientDerivMatrix n v x` equals `v x`. -/
theorem quotientDerivMatrix_diag (n : ℕ) (v : 𝕜 → 𝕜) (x : 𝕜) (r : Fin (n + 1)) :
    quotientDerivMatrix n v x r r = v x := by
  simp

/-- The coefficient matrix `quotientDerivMatrix n v x` is lower triangular. -/
theorem quotientDerivMatrix_isLowerTriangular (n : ℕ) (v : 𝕜 → 𝕜) (x : 𝕜) :
    (quotientDerivMatrix n v x).IsLowerTriangular := by
  intro r j hrj
  exact quotientDerivMatrix_apply_of_lt n v x hrj

/-- The determinant of `quotientDerivMatrix n v x` equals `v(x)^{n + 1}`. -/
theorem quotientDerivMatrix_det (n : ℕ) (v : 𝕜 → 𝕜) (x : 𝕜) :
    (quotientDerivMatrix n v x).det = v x ^ (n + 1) := by
  rw [Matrix.det_of_isLowerTriangular _ (quotientDerivMatrix_isLowerTriangular n v x)]
  simp

/-- When `v x ≠ 0`, the lower triangular system matrix `quotientDerivMatrix n v x` is invertible. -/
theorem isUnit_quotientDerivMatrix_det (n : ℕ) {v : 𝕜 → 𝕜} {x : 𝕜} (hv0 : v x ≠ 0) :
    IsUnit (quotientDerivMatrix n v x).det := by
  rw [quotientDerivMatrix_det]
  exact (Ne.isUnit hv0).pow (n + 1)

end NormalizedDerivatives

section LeibnizExpansion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private theorem div_mul_eventuallyEq {u v : 𝕜 → 𝕜} {x : 𝕜}
    (hv : ContinuousAt v x) (hv0 : v x ≠ 0) :
    (u / v) * v =ᶠ[𝓝 x] u := by
  filter_upwards [hv.eventually_ne hv0] with z hz
  exact div_mul_cancel₀ (u z) hz

/-- Because `(u / v) * v` agrees with `u` in a neighborhood of `x` whenever `v` is continuous
and nonzero at `x`, all iterated derivatives of `(u / v) * v` at `x` agree with those of `u`. -/
theorem iteratedDeriv_div_mul_eq (r : ℕ) {u v : 𝕜 → 𝕜} {x : 𝕜}
    (hv : ContinuousAt v x) (hv0 : v x ≠ 0) :
    iteratedDeriv r ((u / v) * v) x = iteratedDeriv r u x :=
  (div_mul_eventuallyEq hv hv0).iteratedDeriv_eq r

/-- Binomial Leibniz expansion of `u^{(r)}(x)` applied to `u = (u / v) * v` near `x`. -/
theorem iteratedDeriv_eq_sum_choose {n r : ℕ} (hr : r ≤ n) {u v : 𝕜 → 𝕜} {x : 𝕜}
    (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) (hv0 : v x ≠ 0) :
    iteratedDeriv r u x = ∑ j ∈ Finset.range (r + 1),
      (r.choose j : 𝕜) * iteratedDeriv j (u / v) x * iteratedDeriv (r - j) v x := by
  have hur : ContDiffAt 𝕜 r u x := hu.of_le (Nat.cast_le.mpr hr)
  have hvr : ContDiffAt 𝕜 r v x := hv.of_le (Nat.cast_le.mpr hr)
  have hyr : ContDiffAt 𝕜 r (u / v) x := hur.div hvr hv0
  rw [← iteratedDeriv_div_mul_eq r hv.continuousAt hv0, iteratedDeriv_mul hyr hvr]

/-- Factorial Leibniz expansion of `u^{(r)}(x)` in terms of `(u / v)^{(j)}(x)` and
`v^{(r - j)}(x)` (`arXiv:2110.09292v1`, lines 88–91). -/
theorem iteratedDeriv_eq_sum_factorial [CharZero 𝕜] {n r : ℕ} (hr : r ≤ n)
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) (hv0 : v x ≠ 0) :
    iteratedDeriv r u x = ∑ j ∈ Finset.range (r + 1),
      ((r.factorial : 𝕜) / (((r - j).factorial : 𝕜) * (j.factorial : 𝕜))) *
        iteratedDeriv j (u / v) x * iteratedDeriv (r - j) v x := by
  rw [iteratedDeriv_eq_sum_choose hr hu hv hv0]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmul : (r.choose j : 𝕜) * ((r - j).factorial : 𝕜) * (j.factorial : 𝕜) =
      (r.factorial : 𝕜) := by
    rw [mul_right_comm]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
  have hden : ((r - j).factorial : 𝕜) * (j.factorial : 𝕜) ≠ 0 := by
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hchoose : (r.choose j : 𝕜) =
      (r.factorial : 𝕜) / (((r - j).factorial : 𝕜) * (j.factorial : 𝕜)) := by
    rw [eq_div_iff hden, ← mul_assoc, hmul]
  rw [hchoose]

/-- Normalized Leibniz relation for `r ≤ n` (`arXiv:2110.09292v1`, lines 94–97):
`u^{(r)}(x) / r! = ∑_{j = 0}^r ((u / v)^{(j)}(x) / j!) * (v^{(r - j)}(x) / (r - j)!)`. -/
theorem taylorCoeff_eq_sum [CharZero 𝕜] {n r : ℕ} (hr : r ≤ n)
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) (hv0 : v x ≠ 0) :
    taylorCoeff r u x = ∑ j ∈ Finset.range (r + 1),
      taylorCoeff j (u / v) x * taylorCoeff (r - j) v x := by
  rw [taylorCoeff_def, iteratedDeriv_eq_sum_factorial hr hu hv hv0, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hr_ne : (r.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  simp only [taylorCoeff_def]
  field_simp [hr_ne]

/-- The `(n + 1) × (n + 1)` lower triangular linear system (`arXiv:2110.09292v1`, lines 101–128):
`quotientDerivMatrix n v x *ᵥ taylorVec n (u / v) x = taylorVec n u x`. -/
theorem quotientDerivMatrix_mulVec_taylorVec [CharZero 𝕜] (n : ℕ)
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) (hv0 : v x ≠ 0) :
    (quotientDerivMatrix n v x).mulVec (taylorVec n (u / v) x) = taylorVec n u x := by
  ext r
  rw [Matrix.mulVec, dotProduct, taylorVec_apply,
    taylorCoeff_eq_sum (Nat.le_of_lt_succ r.2) hu hv hv0,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (n + 1) ↦ (j : ℕ) ≤ r)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬((j : ℕ) ≤ r)),
      quotientDerivMatrix n v x r j * taylorVec n (u / v) x j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hrj : (r : ℕ) < j := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
    simp [quotientDerivMatrix_apply_of_lt n v x hrj]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun j _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ?_)
    (fun j hj ↦ ?_)
  · have hmn : m < n + 1 := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) r.2
    refine ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  · have hjr : (j : ℕ) ≤ r := (Finset.mem_filter.mp hj).2
    rw [quotientDerivMatrix_apply_of_le n v x hjr, taylorVec_apply, mul_comm]

end LeibnizExpansion

end Papers.arxiv_2110_09292
