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

public import Papers.arxiv_2110_09292.LeibnizSystem

/-!
# Back-Substitution and Closed-Form Recursive Formula for the $n$-th Quotient Derivative

This module completes the formalization of Christos Xenophontos, *A formula for the $n^{th}$
derivative of the quotient of two functions* (`arXiv:2110.09292v1`). Solving the `(n + 1) × (n + 1)`
lower triangular linear system from `Papers.arxiv_2110_09292.LeibnizSystem` by back-substitution
yields the recursive formula for `(u / v)^{(n)}(x) / n!` and the main formula for
`(u / v)^{(n)}(x)`, followed by specializations to `1 / v` and low orders `n = 0, 1, 2`.

## Main declarations

* `Papers.arxiv_2110_09292.lowerTriangular_backSub_row`: back-substitution identity for any
  solution of `quotientDerivMatrix n v x *ᵥ w = b` when `v x ≠ 0`.
* `Papers.arxiv_2110_09292.lowerTriangular_mulVec_unique`: uniqueness of solutions to the lower
  triangular linear system `quotientDerivMatrix n v x *ᵥ w = b` when `v x ≠ 0`.
* `Papers.arxiv_2110_09292.taylorCoeff_div_eq_backSub`: back-substitution formula for the
  normalized `n`-th derivative `(u / v)^{(n)}(x) / n!`.
* `Papers.arxiv_2110_09292.iteratedDeriv_div_div_factorial_eq`: explicit factorial-ratio
  back-substitution identity for `(u / v)^{(n)}(x) / n!`.
* `Papers.arxiv_2110_09292.iteratedDeriv_div_eq`: Xenophontos's recursive formula for the `n`-th
  derivative `(u / v)^{(n)}(x)`.
* `Papers.arxiv_2110_09292.iteratedDeriv_div_eq_range`: zero-indexed `Finset.range n` form of the
  quotient derivative formula.
* `Papers.arxiv_2110_09292.iteratedDeriv_div_eq_choose`: binomial-coefficient form valid over any
  nontrivially normed field regardless of characteristic.
* `Papers.arxiv_2110_09292.iteratedDeriv_one_div_eq`: specialization to the `n`-th derivative of
  the reciprocal `1 / v`.
* `Papers.arxiv_2110_09292.iteratedDeriv_div_one` and
  `Papers.arxiv_2110_09292.iteratedDeriv_div_two`: explicit first- and second-order quotient
  derivative formulas.

## Source correspondence

* `lowerTriangular_backSub_row`, `taylorCoeff_div_eq_backSub`, and
  `iteratedDeriv_div_div_factorial_eq` formalize the back-substitution display equation in
  `main.tex` (lines 133–137).
* `iteratedDeriv_div_eq` formalizes the main display formula for `(u / v)^{(n)}` in
  `main.tex` (lines 139–143).

## Formalization Notes

None.
-/

public section

open scoped Nat
open Finset Matrix

namespace Papers.arxiv_2110_09292

section BackSubstitution

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private theorem sum_range_eq_sum_Icc (m : ℕ) (g : ℕ → 𝕜) :
    ∑ k ∈ Finset.range m, g k = ∑ j ∈ Finset.Icc 1 m, g (j - 1) := by
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le k),
      Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun j hj ↦ ?_)
    (fun _ _ ↦ rfl)
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
  refine ⟨j - 1, Finset.mem_range.mpr ?_, Nat.sub_add_cancel hj1⟩
  omega

/-- Row-wise back-substitution identity for the lower triangular system
`quotientDerivMatrix n v x *ᵥ w = b`: when `v x ≠ 0`, each entry `w r` is determined recursively
from `b r` and `w 0, ..., w (r - 1)` (`arXiv:2110.09292v1`, lines 130–137). -/
theorem lowerTriangular_backSub_row {n : ℕ} {v : 𝕜 → 𝕜} {x : 𝕜} (hv0 : v x ≠ 0)
    {w b : Fin (n + 1) → 𝕜} (hw : (quotientDerivMatrix n v x).mulVec w = b)
    (r : Fin (n + 1)) :
    w r = (v x)⁻¹ * (b r - ∑ j ∈ Finset.Icc 1 (r : ℕ),
      taylorCoeff ((r : ℕ) + 1 - j) v x * w (Fin.ofNat (n + 1) (j - 1))) := by
  have hrow : ∑ j : Fin (n + 1), quotientDerivMatrix n v x r j * w j = b r := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hw r
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (n + 1) ↦ (j : ℕ) ≤ r)] at hrow
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬((j : ℕ) ≤ r)),
      quotientDerivMatrix n v x r j * w j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hrj : (r : ℕ) < j := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
    simp [quotientDerivMatrix_apply_of_lt n v x hrj]
  rw [hzero, add_zero] at hrow
  have hlower : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) ≤ r),
      quotientDerivMatrix n v x r j * w j =
      ∑ k ∈ Finset.range ((r : ℕ) + 1),
        taylorCoeff ((r : ℕ) - k) v x * w (Fin.ofNat (n + 1) k) := by
    refine Finset.sum_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
      (fun j hj ↦ ?_)
    · have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkn : k < n + 1 := Nat.lt_of_le_of_lt hkr r.2
      refine ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
    · have hjr : (j : ℕ) ≤ r := (Finset.mem_filter.mp hj).2
      have hof : Fin.ofNat (n + 1) (j : ℕ) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
      rw [quotientDerivMatrix_apply_of_le n v x hjr, hof]
  have hof_r : Fin.ofNat (n + 1) (r : ℕ) = r := Fin.ext (Nat.mod_eq_of_lt r.2)
  rw [hlower, Finset.sum_range_succ, Nat.sub_self, taylorCoeff_zero, hof_r] at hrow
  have hsub : v x * w r = b r - ∑ k ∈ Finset.range (r : ℕ),
      taylorCoeff ((r : ℕ) - k) v x * w (Fin.ofNat (n + 1) k) := by
    linear_combination hrow
  have hreindex : ∑ k ∈ Finset.range (r : ℕ),
      taylorCoeff ((r : ℕ) - k) v x * w (Fin.ofNat (n + 1) k) =
      ∑ j ∈ Finset.Icc 1 (r : ℕ),
        taylorCoeff ((r : ℕ) + 1 - j) v x * w (Fin.ofNat (n + 1) (j - 1)) := by
    rw [sum_range_eq_sum_Icc]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
    have hsub_idx : (r : ℕ) - (j - 1) = (r : ℕ) + 1 - j := by omega
    rw [hsub_idx]
  rw [hreindex] at hsub
  calc
    w r = (v x)⁻¹ * (v x * w r) := by rw [inv_mul_cancel_left₀ hv0]
    _ = (v x)⁻¹ * (b r - ∑ j ∈ Finset.Icc 1 (r : ℕ),
          taylorCoeff ((r : ℕ) + 1 - j) v x * w (Fin.ofNat (n + 1) (j - 1))) := by rw [hsub]

/-- Uniqueness of solutions to `quotientDerivMatrix n v x *ᵥ w = b` when `v x ≠ 0`. -/
theorem lowerTriangular_mulVec_unique {n : ℕ} {v : 𝕜 → 𝕜} {x : 𝕜} (hv0 : v x ≠ 0)
    {w₁ w₂ b : Fin (n + 1) → 𝕜}
    (hw₁ : (quotientDerivMatrix n v x).mulVec w₁ = b)
    (hw₂ : (quotientDerivMatrix n v x).mulVec w₂ = b) :
    w₁ = w₂ := by
  ext ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [lowerTriangular_backSub_row hv0 hw₁ ⟨m, hm⟩,
      lowerTriangular_backSub_row hv0 hw₂ ⟨m, hm⟩]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hlt : j - 1 < m := by omega
    have hkn : j - 1 < n + 1 := Nat.lt_trans hlt hm
    have hcast : Fin.ofNat (n + 1) (j - 1) = ⟨j - 1, hkn⟩ := Fin.ext (Nat.mod_eq_of_lt hkn)
    rw [hcast, ih (j - 1) hlt hkn]

/-- Back-substitution formula for the normalized `n`-th derivative of `u / v`
(`arXiv:2110.09292v1`, lines 133–137):
`(u / v)^{(n)}(x) / n! = (1 / v(x)) * (u^{(n)}(x) / n! - ∑_{j = 1}^n (v^{(n + 1 - j)}(x) /
(n + 1 - j)!) * ((u / v)^{(j - 1)}(x) / (j - 1)!))`. -/
theorem taylorCoeff_div_eq_backSub [CharZero 𝕜] (n : ℕ)
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) (hv0 : v x ≠ 0) :
    taylorCoeff n (u / v) x = (1 / v x) * (taylorCoeff n u x -
      ∑ j ∈ Finset.Icc 1 n,
        taylorCoeff (n + 1 - j) v x * taylorCoeff (j - 1) (u / v) x) := by
  have hsys := quotientDerivMatrix_mulVec_taylorVec n hu hv hv0
  have hrow := lowerTriangular_backSub_row hv0 hsys ⟨n, Nat.lt_succ_self n⟩
  simp only [taylorVec_apply, one_div] at hrow ⊢
  rw [hrow]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hkn : j - 1 < n + 1 := by omega
  have hval : (Fin.ofNat (n + 1) (j - 1) : ℕ) = j - 1 := Nat.mod_eq_of_lt hkn
  rw [hval]

/-- Explicit factorial-ratio back-substitution formula for `(u / v)^{(n)}(x) / n!`
(`arXiv:2110.09292v1`, lines 133–137). -/
theorem iteratedDeriv_div_div_factorial_eq [CharZero 𝕜] (n : ℕ)
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) (hv0 : v x ≠ 0) :
    iteratedDeriv n (u / v) x / (n.factorial : 𝕜) =
      (1 / v x) * (iteratedDeriv n u x / (n.factorial : 𝕜) -
        ∑ j ∈ Finset.Icc 1 n,
          (iteratedDeriv (n + 1 - j) v x / ((n + 1 - j).factorial : 𝕜)) *
            (iteratedDeriv (j - 1) (u / v) x / ((j - 1).factorial : 𝕜))) := by
  simpa only [taylorCoeff_def] using taylorCoeff_div_eq_backSub n hu hv hv0

end BackSubstitution

section MainFormula

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **Xenophontos's formula for the `n`-th derivative of a quotient** (`arXiv:2110.09292v1`,
lines 139–143):
`(u / v)^{(n)}(x) = (1 / v(x)) * (u^{(n)}(x) - n! * ∑_{j = 1}^n (v^{(n + 1 - j)}(x) /
(n + 1 - j)!) * ((u / v)^{(j - 1)}(x) / (j - 1)!))`. -/
theorem iteratedDeriv_div_eq [CharZero 𝕜] (n : ℕ)
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) (hv0 : v x ≠ 0) :
    iteratedDeriv n (u / v) x =
      (1 / v x) * (iteratedDeriv n u x -
        (n.factorial : 𝕜) * ∑ j ∈ Finset.Icc 1 n,
          (iteratedDeriv (n + 1 - j) v x / ((n + 1 - j).factorial : 𝕜)) *
            (iteratedDeriv (j - 1) (u / v) x / ((j - 1).factorial : 𝕜))) := by
  have hback := iteratedDeriv_div_div_factorial_eq n hu hv hv0
  have hn_ne : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    iteratedDeriv n (u / v) x
      = (iteratedDeriv n (u / v) x / (n.factorial : 𝕜)) * (n.factorial : 𝕜) := by
          rw [div_mul_cancel₀ _ hn_ne]
    _ = ((1 / v x) * (iteratedDeriv n u x / (n.factorial : 𝕜) -
          ∑ j ∈ Finset.Icc 1 n,
            (iteratedDeriv (n + 1 - j) v x / ((n + 1 - j).factorial : 𝕜)) *
              (iteratedDeriv (j - 1) (u / v) x / ((j - 1).factorial : 𝕜)))) *
          (n.factorial : 𝕜) := by
          rw [hback]
    _ = (1 / v x) * (iteratedDeriv n u x -
          (n.factorial : 𝕜) * ∑ j ∈ Finset.Icc 1 n,
            (iteratedDeriv (n + 1 - j) v x / ((n + 1 - j).factorial : 𝕜)) *
              (iteratedDeriv (j - 1) (u / v) x / ((j - 1).factorial : 𝕜))) := by
          field_simp [hn_ne]

/-- Zero-indexed `Finset.range n` version of Xenophontos's quotient derivative formula. -/
theorem iteratedDeriv_div_eq_range [CharZero 𝕜] (n : ℕ)
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) (hv0 : v x ≠ 0) :
    iteratedDeriv n (u / v) x =
      (1 / v x) * (iteratedDeriv n u x -
        (n.factorial : 𝕜) * ∑ k ∈ Finset.range n,
          (iteratedDeriv (n - k) v x / ((n - k).factorial : 𝕜)) *
            (iteratedDeriv k (u / v) x / (k.factorial : 𝕜))) := by
  rw [iteratedDeriv_div_eq n hu hv hv0]
  congr 3
  rw [sum_range_eq_sum_Icc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hsub : n - (j - 1) = n + 1 - j := by omega
  rw [hsub]

/-- Binomial-coefficient version of the recursive quotient derivative formula, valid over an
arbitrary nontrivially normed field without characteristic-zero assumptions. -/
theorem iteratedDeriv_div_eq_choose (n : ℕ)
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 n u x) (hv : ContDiffAt 𝕜 n v x) (hv0 : v x ≠ 0) :
    iteratedDeriv n (u / v) x =
      (1 / v x) * (iteratedDeriv n u x -
        ∑ k ∈ Finset.range n,
          (n.choose k : 𝕜) * iteratedDeriv (n - k) v x * iteratedDeriv k (u / v) x) := by
  have hleib := iteratedDeriv_eq_sum_choose (le_rfl : n ≤ n) hu hv hv0
  rw [Finset.sum_range_succ, Nat.sub_self, iteratedDeriv_zero, Nat.choose_self, Nat.cast_one,
    one_mul] at hleib
  have hsub : iteratedDeriv n (u / v) x * v x =
      iteratedDeriv n u x - ∑ k ∈ Finset.range n,
        (n.choose k : 𝕜) * iteratedDeriv k (u / v) x * iteratedDeriv (n - k) v x := by
    linear_combination -hleib
  have hcomm : ∑ k ∈ Finset.range n,
      (n.choose k : 𝕜) * iteratedDeriv k (u / v) x * iteratedDeriv (n - k) v x =
      ∑ k ∈ Finset.range n,
      (n.choose k : 𝕜) * iteratedDeriv (n - k) v x * iteratedDeriv k (u / v) x := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcomm] at hsub
  calc
    iteratedDeriv n (u / v) x
      = (1 / v x) * (iteratedDeriv n (u / v) x * v x) := by
          field_simp [hv0]
    _ = (1 / v x) * (iteratedDeriv n u x -
          ∑ k ∈ Finset.range n,
            (n.choose k : 𝕜) * iteratedDeriv (n - k) v x * iteratedDeriv k (u / v) x) := by
          rw [hsub]

end MainFormula

section SpecializationsAndChecks

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Specialization to the `n`-th derivative of the reciprocal `1 / v` for `1 ≤ n`
(cf. Shieh–Verghese, cited in `arXiv:2110.09292v1`, lines 75–77). -/
theorem iteratedDeriv_one_div_eq [CharZero 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {v : 𝕜 → 𝕜} {x : 𝕜} (hv : ContDiffAt 𝕜 n v x) (hv0 : v x ≠ 0) :
    iteratedDeriv n ((1 : 𝕜 → 𝕜) / v) x =
      -((n.factorial : 𝕜) / v x) * ∑ j ∈ Finset.Icc 1 n,
        (iteratedDeriv (n + 1 - j) v x / ((n + 1 - j).factorial : 𝕜)) *
          (iteratedDeriv (j - 1) ((1 : 𝕜 → 𝕜) / v) x / ((j - 1).factorial : 𝕜)) := by
  have h1 : (1 : 𝕜 → 𝕜) = fun _ ↦ (1 : 𝕜) := rfl
  rw [h1, iteratedDeriv_div_eq n contDiffAt_const hv hv0]
  simp only [iteratedDeriv_const, show n ≠ 0 by omega, ↓reduceIte]
  ring

/-- Order-`0` evaluation of Xenophontos's formula: `(u / v)^{(0)}(x) = u(x) / v(x)`. -/
theorem iteratedDeriv_div_zero [CharZero 𝕜]
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 0 u x) (hv : ContDiffAt 𝕜 0 v x) (hv0 : v x ≠ 0) :
    iteratedDeriv 0 (u / v) x = u x / v x := by
  rw [iteratedDeriv_div_eq 0 hu hv hv0]
  simp [div_eq_inv_mul]

/-- Order-`1` specialization of Xenophontos's formula recovering the classical quotient rule:
`(u / v)'(x) = (u'(x) v(x) - u(x) v'(x)) / v(x)^2`. -/
theorem iteratedDeriv_div_one [CharZero 𝕜]
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 1 u x) (hv : ContDiffAt 𝕜 1 v x) (hv0 : v x ≠ 0) :
    iteratedDeriv 1 (u / v) x = (deriv u x * v x - u x * deriv v x) / (v x ^ 2) := by
  rw [iteratedDeriv_div_eq 1 hu hv hv0]
  have hIcc : Finset.Icc 1 1 = {1} := rfl
  rw [hIcc]
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, Finset.sum_singleton,
    Nat.add_sub_cancel, Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_one, div_one, one_mul,
    Pi.div_apply]
  field_simp [hv0]

/-- Order-`2` specialization of Xenophontos's formula confirming the recursive expansion at `n = 2`:
`(u / v)''(x) = (u''(x) v(x)^2 - 2 u'(x) v'(x) v(x) - u(x) v''(x) v(x) + 2 u(x) v'(x)^2) /
v(x)^3`. -/
theorem iteratedDeriv_div_two [CharZero 𝕜]
    {u v : 𝕜 → 𝕜} {x : 𝕜} (hu : ContDiffAt 𝕜 2 u x) (hv : ContDiffAt 𝕜 2 v x) (hv0 : v x ≠ 0) :
    iteratedDeriv 2 (u / v) x =
      (iteratedDeriv 2 u x * v x ^ 2 - 2 * deriv u x * deriv v x * v x -
        u x * iteratedDeriv 2 v x * v x + 2 * u x * deriv v x ^ 2) / (v x ^ 3) := by
  have h1 : iteratedDeriv 1 (u / v) x = (deriv u x * v x - u x * deriv v x) / (v x ^ 2) :=
    iteratedDeriv_div_one (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) hv0
  rw [iteratedDeriv_div_eq 2 hu hv hv0]
  have hIcc : Finset.Icc 1 2 = {1, 2} := rfl
  rw [hIcc, Finset.sum_pair (by decide)]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.factorial_two, Nat.factorial_one,
    Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one,
    div_one, Pi.div_apply, h1]
  field_simp [hv0]
  ring

end SpecializationsAndChecks

end Papers.arxiv_2110_09292
