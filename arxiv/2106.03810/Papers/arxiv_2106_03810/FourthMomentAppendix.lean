module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. A. Issa, B. Mourad, H. Abbass, "New
   applications to combinatorics and invariant matrix norms of an integral representation of
   natural powers of the numerical values", arXiv:2106.03810 (v1),
   https://arxiv.org/abs/2106.03810.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Appendix Multinomial Matrix Identities for Polarized Fourth Moments

Multinomial matrix expansions for the linear pencil `P(x, y, z) = A + x B + y C + z D` over
`MvPolynomial (Fin 3) ℂ`, exact `xyz`-monomial coefficient extractions for `P^4`,
`tr(P^4)`, `tr(P^3) tr(P)`, `tr(P^2)^2`, `tr(P^2) tr(P)^2`, and `tr(P)^4`, and the combined
fourth-moment trace polynomial identity under standard Lean axioms for `arXiv:2106.03810v1`.

## Main declarations

- Multinomial carriers: `xyzMonomial`, `xyMonomial`, `xzMonomial`, `yzMonomial`, `polyMatrixP`,
  `xyzMatrixCoeff`.
- Multinomial trace identities: `polyMatrixP_sq`, `map_coeff_xyzMonomial_polyMatrixP_pow_four`,
  `coeff_xyzMonomial_trace_polyMatrixP_pow_four`, `coeff_xyzMonomial_trace_polyMatrixP_cube`,
  `coeff_xyMonomial_trace_polyMatrixP_cube`, `coeff_yzMonomial_trace_polyMatrixP_cube`,
  `coeff_xzMonomial_trace_polyMatrixP_cube`,
  `coeff_xyzMonomial_trace_polyMatrixP_cube_mul_trace`,
  `coeff_xyzMonomial_trace_polyMatrixP_sq_sq`,
  `coeff_xyzMonomial_trace_polyMatrixP_sq_mul_trace_sq`,
  `coeff_xyzMonomial_linear_pow_four`,
  `coeff_xyzMonomial_trace_polyMatrixP_pow_four_scalar`,
  `coeff_xyzMonomial_fourthMomentTracePoly`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.03810v1`,
Appendix `\label{a1}`, Lemma A.1 `\label{laa}`, Propositions A.1–A.3,
`\label{aa001}`–`\label{cvt}`).

## Formalization Notes

None in these results; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_03810

/-! ### Multinomial Indices and Polynomial Matrix `P(x, y, z)` -/

/-- Multi-index `(1, 1, 1)` representing the `xyz`-monomial in `MvPolynomial (Fin 3) ℂ`. -/
def xyzMonomial : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1, 1]

/-- Definitional expansion of `xyzMonomial`. -/
theorem xyzMonomial_def : xyzMonomial = Finsupp.equivFunOnFinite.symm ![1, 1, 1] := by rfl

/-- Coordinate evaluation of `xyzMonomial`. -/
@[simp, grind =]
theorem xyzMonomial_apply (i : Fin 3) : xyzMonomial i = 1 := by fin_cases i <;> rfl

/-- Multi-index `(1, 1, 0)` representing the `xy`-monomial in `MvPolynomial (Fin 3) ℂ`. -/
def xyMonomial : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1, 0]

/-- Definitional expansion of `xyMonomial`. -/
theorem xyMonomial_def : xyMonomial = Finsupp.equivFunOnFinite.symm ![1, 1, 0] := by rfl

/-- Coordinate evaluation of `xyMonomial`. -/
@[simp, grind =]
theorem xyMonomial_apply (i : Fin 3) : xyMonomial i = (![1, 1, 0] : Fin 3 → ℕ) i := by rfl

/-- Multi-index `(1, 0, 1)` representing the `xz`-monomial in `MvPolynomial (Fin 3) ℂ`. -/
def xzMonomial : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 1]

/-- Definitional expansion of `xzMonomial`. -/
theorem xzMonomial_def : xzMonomial = Finsupp.equivFunOnFinite.symm ![1, 0, 1] := by rfl

/-- Coordinate evaluation of `xzMonomial`. -/
@[simp, grind =]
theorem xzMonomial_apply (i : Fin 3) : xzMonomial i = (![1, 0, 1] : Fin 3 → ℕ) i := by rfl

/-- Multi-index `(0, 1, 1)` representing the `yz`-monomial in `MvPolynomial (Fin 3) ℂ`. -/
def yzMonomial : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 1, 1]

/-- Definitional expansion of `yzMonomial`. -/
theorem yzMonomial_def : yzMonomial = Finsupp.equivFunOnFinite.symm ![0, 1, 1] := by rfl

/-- Coordinate evaluation of `yzMonomial`. -/
@[simp, grind =]
theorem yzMonomial_apply (i : Fin 3) : yzMonomial i = (![0, 1, 1] : Fin 3 → ℕ) i := by rfl

/-- Linear matrix pencil `P(x, y, z) = A + x B + y C + z D` over `MvPolynomial (Fin 3) ℂ`. -/
def polyMatrixP {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ) :=
  A.map MvPolynomial.C +
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) • B.map MvPolynomial.C +
    (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) • C.map MvPolynomial.C +
    (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) • D.map MvPolynomial.C

/-- Definitional expansion of `polyMatrixP`. -/
theorem polyMatrixP_def {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    polyMatrixP A B C D =
      A.map MvPolynomial.C +
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) • B.map MvPolynomial.C +
        (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) • C.map MvPolynomial.C +
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) • D.map MvPolynomial.C := by
  rfl

/-- Entrywise evaluation of `polyMatrixP`. -/
@[simp, grind =]
theorem polyMatrixP_apply {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    polyMatrixP A B C D i j =
      MvPolynomial.C (A i j) +
        MvPolynomial.X 0 * MvPolynomial.C (B i j) +
        MvPolynomial.X 1 * MvPolynomial.C (C i j) +
        MvPolynomial.X 2 * MvPolynomial.C (D i j) := by
  simp [polyMatrixP_def]

/-- Entrywise `xyz`-coefficient extraction on polynomial matrices. -/
def xyzMatrixCoeff {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  M.map (·.coeff xyzMonomial)

/-- Definitional expansion of `xyzMatrixCoeff`. -/
theorem xyzMatrixCoeff_def {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ)) :
    xyzMatrixCoeff M = M.map (·.coeff xyzMonomial) := by rfl

/-- Entrywise evaluation of `xyzMatrixCoeff`. -/
@[simp, grind =]
theorem xyzMatrixCoeff_apply {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ)) (i j : Fin n) :
    xyzMatrixCoeff M i j = (M i j).coeff xyzMonomial := by rfl

/-! ### Private Degree-`≤ 4` Multinomial & Trace Helpers -/

private def xMonomial : Fin 3 →₀ ℕ := Finsupp.single 0 1
private def yMonomial : Fin 3 →₀ ℕ := Finsupp.single 1 1
private def zMonomial : Fin 3 →₀ ℕ := Finsupp.single 2 1

private lemma finsupp_fin3_eq_iff {d m : Fin 3 →₀ ℕ} :
    (d = m) ↔ (d 0 = m 0 ∧ d 1 = m 1 ∧ d 2 = m 2) :=
  ⟨fun h ↦ ⟨congr($h 0), congr($h 1), congr($h 2)⟩,
    fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma coeff_add_apply (p q : MvPolynomial (Fin 3) ℂ) (m : Fin 3 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by simp

private lemma antidiagonal_xyzMonomial :
    Finset.antidiagonal xyzMonomial =
      {(0, xyzMonomial), (xMonomial, yzMonomial), (yMonomial, xzMonomial),
        (zMonomial, xyMonomial), (xyMonomial, zMonomial), (xzMonomial, yMonomial),
        (yzMonomial, xMonomial), (xyzMonomial, 0)} := by
  ext ⟨u, v⟩
  simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    finsupp_fin3_eq_iff, xMonomial, yMonomial, zMonomial, xyMonomial_apply, xzMonomial_apply,
    yzMonomial_apply, xyzMonomial_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply,
    Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have c0 : (u 0 = 0 ∧ v 0 = 1) ∨ (u 0 = 1 ∧ v 0 = 0) := by omega
    have c1 : (u 1 = 0 ∧ v 1 = 1) ∨ (u 1 = 1 ∧ v 1 = 0) := by omega
    have c2 : (u 2 = 0 ∧ v 2 = 1) ∨ (u 2 = 1 ∧ v 2 = 0) := by omega
    rcases c0 with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ <;>
      rcases c1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
      rcases c2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;>
      simp [hu0, hv0, hu1, hv1, hu2, hv2]
  · rintro (h | h | h | h | h | h | h | h) <;>
      rcases h with ⟨⟨hu0, hu1, hu2⟩, ⟨hv0, hv1, hv2⟩⟩ <;>
      simp [hu0, hu1, hu2, hv0, hv1, hv2]

private lemma coeff_xyzMonomial_mul (p q : MvPolynomial (Fin 3) ℂ) :
    (p * q).coeff xyzMonomial =
      p.coeff 0 * q.coeff xyzMonomial + p.coeff xMonomial * q.coeff yzMonomial +
        p.coeff yMonomial * q.coeff xzMonomial + p.coeff zMonomial * q.coeff xyMonomial +
        p.coeff xyMonomial * q.coeff zMonomial + p.coeff xzMonomial * q.coeff yMonomial +
        p.coeff yzMonomial * q.coeff xMonomial + p.coeff xyzMonomial * q.coeff 0 := by
  rw [MvPolynomial.coeff_mul, antidiagonal_xyzMonomial]
  repeat rw [Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, finsupp_fin3_eq_iff,
      xMonomial, yMonomial, zMonomial, xyMonomial_apply, xzMonomial_apply, yzMonomial_apply,
      xyzMonomial_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    decide)]
  rw [Finset.sum_singleton]
  ring

private lemma map_coeff_xyzMonomial_mul {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ)) :
    (M * N).map (·.coeff xyzMonomial) =
      M.map (·.coeff 0) * N.map (·.coeff xyzMonomial) +
        M.map (·.coeff xMonomial) * N.map (·.coeff yzMonomial) +
        M.map (·.coeff yMonomial) * N.map (·.coeff xzMonomial) +
        M.map (·.coeff zMonomial) * N.map (·.coeff xyMonomial) +
        M.map (·.coeff xyMonomial) * N.map (·.coeff zMonomial) +
        M.map (·.coeff xzMonomial) * N.map (·.coeff yMonomial) +
        M.map (·.coeff yzMonomial) * N.map (·.coeff xMonomial) +
        M.map (·.coeff xyzMonomial) * N.map (·.coeff 0) := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, MvPolynomial.coeff_sum,
    coeff_xyzMonomial_mul, Finset.sum_add_distrib]

private lemma trace_map_coeff {n : ℕ} (m : Fin 3 →₀ ℕ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ)) :
    (M.map (·.coeff m)).trace = M.trace.coeff m := by simp [Matrix.trace]

private lemma map_C_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    A.map (MvPolynomial.C (σ := Fin 3)) * B.map MvPolynomial.C = (A * B).map MvPolynomial.C := by
  ext i k; simp [Matrix.mul_apply]

private lemma map_C_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A + B).map (MvPolynomial.C (σ := Fin 3)) = A.map MvPolynomial.C + B.map MvPolynomial.C := by
  ext i j; simp

private lemma trace_map_C {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.map (MvPolynomial.C (σ := Fin 3))).trace = MvPolynomial.C A.trace := by
  simp [Matrix.trace]

private lemma trace_smul_map_C {n : ℕ} (p : MvPolynomial (Fin 3) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (p • A.map MvPolynomial.C).trace = p * MvPolynomial.C A.trace := by
  simp [Matrix.trace, Finset.mul_sum]

private lemma map_coeff_add {n : ℕ} (m : Fin 3 →₀ ℕ)
    (M N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ)) :
    (M + N).map (·.coeff m) = M.map (·.coeff m) + N.map (·.coeff m) := by ext i j; simp

private lemma map_coeff_map_C {n : ℕ} (m : Fin 3 →₀ ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.map (MvPolynomial.C (σ := Fin 3))).map (·.coeff m) =
      ((1 : MvPolynomial (Fin 3) ℂ).coeff m) • A := by
  ext i j
  have h1 : MvPolynomial.C (A i j) = A i j • (1 : MvPolynomial (Fin 3) ℂ) := by
    simp [Algebra.smul_def]
  rw [Matrix.map_apply, Matrix.map_apply, h1, MvPolynomial.coeff_smul, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_comm]

private lemma map_coeff_smul_map_C {n : ℕ} (m : Fin 3 →₀ ℕ)
    (p : MvPolynomial (Fin 3) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (p • A.map MvPolynomial.C).map (·.coeff m) = (p.coeff m) • A := by
  ext i j
  have h1 : p * MvPolynomial.C (A i j) = MvPolynomial.C (A i j) * p := mul_comm _ _
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, h1,
    MvPolynomial.coeff_C_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]

private lemma coeff_X_eval (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ).coeff m =
      if Finsupp.single i 1 = m then 1 else 0 :=
  MvPolynomial.coeff_X i m

private lemma coeff_X_mul_X (i j : Fin 3) (m : Fin 3 →₀ ℕ) :
    ((MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X j).coeff m =
      if Finsupp.single i 1 + Finsupp.single j 1 = m then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]

private lemma coeff_X_sq (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    ((MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) ^ 2).coeff m =
      if Finsupp.single i 1 + Finsupp.single i 1 = m then 1 else 0 := by
  rw [sq, coeff_X_mul_X]

private lemma trace_mul_three_cycle {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    (X * Y * Z).trace = (Y * Z * X).trace := by
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm X (Y * Z)

private lemma trace_mul_four_cycle {n : ℕ} (W X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    (W * X * Y * Z).trace = (X * Y * Z * W).trace := by
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm W (X * Y * Z)

/-! ### Appendix Multinomial Coefficient Propositions -/

/-- Explicit expansion of `P(x, y, z)^2` in
`Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ)`. -/
theorem polyMatrixP_sq {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    polyMatrixP A B C D ^ 2 =
      (A ^ 2).map MvPolynomial.C +
        (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) • (A * B + B * A).map MvPolynomial.C +
        (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) • (A * C + C * A).map MvPolynomial.C +
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) • (A * D + D * A).map MvPolynomial.C +
        ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 1) •
          (B * C + C * B).map MvPolynomial.C +
        ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 2) •
          (B * D + D * B).map MvPolynomial.C +
        ((MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 2) •
          (C * D + D * C).map MvPolynomial.C +
        ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) ^ 2) • (B ^ 2).map MvPolynomial.C +
        ((MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) ^ 2) • (C ^ 2).map MvPolynomial.C +
        ((MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ 2) • (D ^ 2).map MvPolynomial.C := by
  rw [sq, polyMatrixP_def]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_C_mul,
    map_C_add, smul_add, sq]
  rw [show MvPolynomial.X 1 * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) =
      MvPolynomial.X 0 * MvPolynomial.X 1 from mul_comm _ _,
    show MvPolynomial.X 2 * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ) =
      MvPolynomial.X 0 * MvPolynomial.X 2 from mul_comm _ _,
    show MvPolynomial.X 2 * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) =
      MvPolynomial.X 1 * MvPolynomial.X 2 from mul_comm _ _]
  abel

private lemma polyMatrixP_sq_coeff_eval {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ)
    (m : Fin 3 →₀ ℕ) :
    (polyMatrixP A B C D ^ 2).map (·.coeff m) =
      (if (0 : Fin 3 →₀ ℕ) = m then (1 : ℂ) else 0) • A ^ 2 +
        (if Finsupp.single 0 1 = m then (1 : ℂ) else 0) • (A * B + B * A) +
        (if Finsupp.single 1 1 = m then (1 : ℂ) else 0) • (A * C + C * A) +
        (if Finsupp.single 2 1 = m then (1 : ℂ) else 0) • (A * D + D * A) +
        (if Finsupp.single 0 1 + Finsupp.single 1 1 = m then (1 : ℂ) else 0) • (B * C + C * B) +
        (if Finsupp.single 0 1 + Finsupp.single 2 1 = m then (1 : ℂ) else 0) • (B * D + D * B) +
        (if Finsupp.single 1 1 + Finsupp.single 2 1 = m then (1 : ℂ) else 0) • (C * D + D * C) +
        (if Finsupp.single 0 1 + Finsupp.single 0 1 = m then (1 : ℂ) else 0) • B ^ 2 +
        (if Finsupp.single 1 1 + Finsupp.single 1 1 = m then (1 : ℂ) else 0) • C ^ 2 +
        (if Finsupp.single 2 1 + Finsupp.single 2 1 = m then (1 : ℂ) else 0) • D ^ 2 := by
  rw [polyMatrixP_sq]
  simp only [map_coeff_add, map_coeff_map_C, map_coeff_smul_map_C, MvPolynomial.coeff_one,
    coeff_X_eval, coeff_X_mul_X, coeff_X_sq]

/-- Exact `xyz`-coefficient matrix of `P(x, y, z)^4`. -/
theorem map_coeff_xyzMonomial_polyMatrixP_pow_four {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (polyMatrixP A B C D ^ 4).map (·.coeff xyzMonomial) =
      (A * B + B * A) * (C * D + D * C) + (A * C + C * A) * (B * D + D * B) +
        (A * D + D * A) * (B * C + C * B) + (B * C + C * B) * (A * D + D * A) +
        (B * D + D * B) * (A * C + C * A) + (C * D + D * C) * (A * B + B * A) := by
  rw [pow_add (polyMatrixP A B C D) 2 2, map_coeff_xyzMonomial_mul]
  simp only [polyMatrixP_sq_coeff_eval, finsupp_fin3_eq_iff, xMonomial, yMonomial, zMonomial,
    xyMonomial_apply, xzMonomial_apply, yzMonomial_apply, xyzMonomial_apply, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-- Exact `xyz`-coefficient of `tr(P(x, y, z)^4)`. -/
theorem coeff_xyzMonomial_trace_polyMatrixP_pow_four {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (polyMatrixP A B C D ^ 4).trace.coeff xyzMonomial =
      4 * (A * B * C * D + A * B * D * C + A * C * B * D +
        A * C * D * B + A * D * B * C + A * D * C * B).trace := by
  rw [← trace_map_coeff, map_coeff_xyzMonomial_polyMatrixP_pow_four]
  simp only [Matrix.trace_add]
  rw [Matrix.trace_mul_comm (C * D + D * C) (A * B + B * A),
    Matrix.trace_mul_comm (B * D + D * B) (A * C + C * A),
    Matrix.trace_mul_comm (B * C + C * B) (A * D + D * A)]
  simp only [add_mul, mul_add, Matrix.trace_add, ← Matrix.mul_assoc]
  rw [trace_mul_four_cycle B A C D, trace_mul_four_cycle B A D C,
    trace_mul_four_cycle C A B D, trace_mul_four_cycle C A D B,
    trace_mul_four_cycle D A B C, trace_mul_four_cycle D A C B]
  ring

private lemma trace_anticommutator_three {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    ((X * Y + Y * X) * Z + (X * Z + Z * X) * Y + (Y * Z + Z * Y) * X).trace =
      3 * (X * Y * Z + X * Z * Y).trace := by
  simp only [add_mul, Matrix.trace_add]
  rw [trace_mul_three_cycle Y X Z, trace_mul_three_cycle Z X Y,
    (trace_mul_three_cycle Y Z X).trans (trace_mul_three_cycle Z X Y),
    (trace_mul_three_cycle Z Y X).trans (trace_mul_three_cycle Y X Z)]
  ring

private lemma map_coeff_mul_map_C {n : ℕ} (m : Fin 3 →₀ ℕ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ)) (N : Matrix (Fin n) (Fin n) ℂ) :
    (M * N.map MvPolynomial.C).map (·.coeff m) = M.map (·.coeff m) * N := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private lemma map_coeff_mul_X_smul_map_C {n : ℕ} (s : Fin 3) (m : Fin 3 →₀ ℕ)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ)) (N : Matrix (Fin n) (Fin n) ℂ) :
    (M * ((MvPolynomial.X s : MvPolynomial (Fin 3) ℂ) • N.map MvPolynomial.C)).map (·.coeff m) =
      if m s = 0 then 0 else M.map (·.coeff (m - Finsupp.single s 1)) * N := by
  split_ifs with hs
  · ext i k
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      MvPolynomial.coeff_sum, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show M i j * (MvPolynomial.X s * MvPolynomial.C (N j k)) =
      MvPolynomial.C (N j k) * (M i j * MvPolynomial.X s) by ring, MvPolynomial.coeff_C_mul]
    have h0 : (M i j * MvPolynomial.X s).coeff m = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_X]
      split_ifs with hsingle
      · have hxs := congr($hx s)
        rw [← hsingle, Finsupp.add_apply, Finsupp.single_eq_same, hs] at hxs
        omega
      · simp
    rw [h0, mul_zero]
  · have hm_eq : m = (m - Finsupp.single s 1) + Finsupp.single s 1 := by
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hsi <;> subst_vars <;> omega
    ext i k
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show M i j * (MvPolynomial.X s * MvPolynomial.C (N j k)) =
      MvPolynomial.C (N j k) * (M i j * MvPolynomial.X s) by ring, MvPolynomial.coeff_C_mul]
    conv_lhs => rw [hm_eq]
    rw [MvPolynomial.coeff_mul_X, mul_comm]

private lemma map_coeff_polyMatrixP_cube {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) (m : Fin 3 →₀ ℕ) :
    (polyMatrixP A B C D ^ 3).map (·.coeff m) =
      (polyMatrixP A B C D ^ 2).map (·.coeff m) * A +
        (if m 0 = 0 then 0 else
          (polyMatrixP A B C D ^ 2).map (·.coeff (m - Finsupp.single 0 1)) * B) +
        (if m 1 = 0 then 0 else
          (polyMatrixP A B C D ^ 2).map (·.coeff (m - Finsupp.single 1 1)) * C) +
        (if m 2 = 0 then 0 else
          (polyMatrixP A B C D ^ 2).map (·.coeff (m - Finsupp.single 2 1)) * D) := by
  rw [pow_succ (polyMatrixP A B C D) 2, polyMatrixP_def]
  simp only [mul_add, map_coeff_add, map_coeff_mul_map_C, map_coeff_mul_X_smul_map_C]

private lemma polyMatrixP_coeff_eval {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ)
    (m : Fin 3 →₀ ℕ) :
    (polyMatrixP A B C D).map (·.coeff m) =
      (if (0 : Fin 3 →₀ ℕ) = m then (1 : ℂ) else 0) • A +
        (if Finsupp.single 0 1 = m then (1 : ℂ) else 0) • B +
        (if Finsupp.single 1 1 = m then (1 : ℂ) else 0) • C +
        (if Finsupp.single 2 1 = m then (1 : ℂ) else 0) • D := by
  rw [polyMatrixP_def]
  simp only [map_coeff_add, map_coeff_map_C, map_coeff_smul_map_C, MvPolynomial.coeff_one,
    coeff_X_eval]

/-- Trace of the `xyz`-coefficient of `P(x, y, z)^3`. -/
theorem coeff_xyzMonomial_trace_polyMatrixP_cube {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (polyMatrixP A B C D ^ 3).trace.coeff xyzMonomial = 3 * (B * C * D + B * D * C).trace := by
  rw [← trace_map_coeff, map_coeff_polyMatrixP_cube]
  simp only [polyMatrixP_sq_coeff_eval, finsupp_fin3_eq_iff, xyzMonomial_apply, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
    one_ne_zero, ↓reduceIte]
  norm_num
  have heq : (C * D + D * C) * B + (B * D + D * B) * C + (B * C + C * B) * D =
      (B * C + C * B) * D + (B * D + D * B) * C + (C * D + D * C) * B := by abel
  rw [← Matrix.trace_add, ← Matrix.trace_add, heq, trace_anticommutator_three B C D,
    Matrix.trace_add]

/-- Trace of the `xy`-coefficient of `P(x, y, z)^3`. -/
theorem coeff_xyMonomial_trace_polyMatrixP_cube {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (polyMatrixP A B C D ^ 3).trace.coeff xyMonomial = 3 * (A * B * C + A * C * B).trace := by
  rw [← trace_map_coeff, map_coeff_polyMatrixP_cube]
  simp only [polyMatrixP_sq_coeff_eval, finsupp_fin3_eq_iff, xyMonomial_apply, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  have heq : (B * C + C * B) * A + (A * C + C * A) * B + (A * B + B * A) * C =
      (A * B + B * A) * C + (A * C + C * A) * B + (B * C + C * B) * A := by abel
  rw [← Matrix.trace_add, ← Matrix.trace_add, heq, trace_anticommutator_three A B C,
    Matrix.trace_add]

/-- Trace of the `yz`-coefficient of `P(x, y, z)^3`. -/
theorem coeff_yzMonomial_trace_polyMatrixP_cube {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (polyMatrixP A B C D ^ 3).trace.coeff yzMonomial = 3 * (A * C * D + A * D * C).trace := by
  rw [← trace_map_coeff, map_coeff_polyMatrixP_cube]
  simp only [polyMatrixP_sq_coeff_eval, finsupp_fin3_eq_iff, yzMonomial_apply, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  have heq : (C * D + D * C) * A + (A * D + D * A) * C + (A * C + C * A) * D =
      (A * C + C * A) * D + (A * D + D * A) * C + (C * D + D * C) * A := by abel
  rw [← Matrix.trace_add, ← Matrix.trace_add, heq, trace_anticommutator_three A C D,
    Matrix.trace_add]

/-- Trace of the `xz`-coefficient of `P(x, y, z)^3`. -/
theorem coeff_xzMonomial_trace_polyMatrixP_cube {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (polyMatrixP A B C D ^ 3).trace.coeff xzMonomial = 3 * (A * B * D + A * D * B).trace := by
  rw [← trace_map_coeff, map_coeff_polyMatrixP_cube]
  simp only [polyMatrixP_sq_coeff_eval, finsupp_fin3_eq_iff, xzMonomial_apply, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  have heq : (B * D + D * B) * A + (A * D + D * A) * B + (A * B + B * A) * D =
      (A * B + B * A) * D + (A * D + D * A) * B + (B * D + D * B) * A := by abel
  rw [← Matrix.trace_add, ← Matrix.trace_add, heq, trace_anticommutator_three A B D,
    Matrix.trace_add]

/-- Exact `xyz`-coefficient of `tr(P(x, y, z)^3) * tr(P(x, y, z))`. -/
theorem coeff_xyzMonomial_trace_polyMatrixP_cube_mul_trace {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    ((polyMatrixP A B C D ^ 3).trace * (polyMatrixP A B C D).trace).coeff xyzMonomial =
      3 * (A.trace * (B * C * D + B * D * C).trace +
        B.trace * (A * C * D + A * D * C).trace +
        C.trace * (A * B * D + A * D * B).trace +
        D.trace * (A * B * C + A * C * B).trace) := by
  rw [coeff_xyzMonomial_mul, coeff_xyzMonomial_trace_polyMatrixP_cube,
    coeff_xyMonomial_trace_polyMatrixP_cube, coeff_xzMonomial_trace_polyMatrixP_cube,
    coeff_yzMonomial_trace_polyMatrixP_cube]
  simp only [← trace_map_coeff, polyMatrixP_coeff_eval, finsupp_fin3_eq_iff, xMonomial, yMonomial,
    zMonomial, xyMonomial_apply, xzMonomial_apply, yzMonomial_apply, xyzMonomial_apply,
    Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

private lemma trace_polyMatrixP_sq_coeff_eval {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ)
    (m : Fin 3 →₀ ℕ) :
    (polyMatrixP A B C D ^ 2).trace.coeff m =
      (if (0 : Fin 3 →₀ ℕ) = m then (1 : ℂ) else 0) * (A ^ 2).trace +
        2 * (if Finsupp.single 0 1 = m then (1 : ℂ) else 0) * (A * B).trace +
        2 * (if Finsupp.single 1 1 = m then (1 : ℂ) else 0) * (A * C).trace +
        2 * (if Finsupp.single 2 1 = m then (1 : ℂ) else 0) * (A * D).trace +
        2 * (if Finsupp.single 0 1 + Finsupp.single 1 1 = m then (1 : ℂ) else 0) * (B * C).trace +
        2 * (if Finsupp.single 0 1 + Finsupp.single 2 1 = m then (1 : ℂ) else 0) * (B * D).trace +
        2 * (if Finsupp.single 1 1 + Finsupp.single 2 1 = m then (1 : ℂ) else 0) * (C * D).trace +
        (if Finsupp.single 0 1 + Finsupp.single 0 1 = m then (1 : ℂ) else 0) * (B ^ 2).trace +
        (if Finsupp.single 1 1 + Finsupp.single 1 1 = m then (1 : ℂ) else 0) * (C ^ 2).trace +
        (if Finsupp.single 2 1 + Finsupp.single 2 1 = m then (1 : ℂ) else 0) * (D ^ 2).trace := by
  rw [← trace_map_coeff, polyMatrixP_sq_coeff_eval]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm B A, Matrix.trace_mul_comm C A, Matrix.trace_mul_comm D A,
    Matrix.trace_mul_comm C B, Matrix.trace_mul_comm D B, Matrix.trace_mul_comm D C]
  ring

private lemma linear_poly_sq_coeff_eval (a b c d : ℂ) (m : Fin 3 →₀ ℕ) :
    ((MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
        MvPolynomial.C c * MvPolynomial.X 1 +
        MvPolynomial.C d * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ 2).coeff m =
      (if (0 : Fin 3 →₀ ℕ) = m then (1 : ℂ) else 0) * a ^ 2 +
        2 * (if Finsupp.single 0 1 = m then (1 : ℂ) else 0) * (a * b) +
        2 * (if Finsupp.single 1 1 = m then (1 : ℂ) else 0) * (a * c) +
        2 * (if Finsupp.single 2 1 = m then (1 : ℂ) else 0) * (a * d) +
        2 * (if Finsupp.single 0 1 + Finsupp.single 1 1 = m then (1 : ℂ) else 0) * (b * c) +
        2 * (if Finsupp.single 0 1 + Finsupp.single 2 1 = m then (1 : ℂ) else 0) * (b * d) +
        2 * (if Finsupp.single 1 1 + Finsupp.single 2 1 = m then (1 : ℂ) else 0) * (c * d) +
        (if Finsupp.single 0 1 + Finsupp.single 0 1 = m then (1 : ℂ) else 0) * b ^ 2 +
        (if Finsupp.single 1 1 + Finsupp.single 1 1 = m then (1 : ℂ) else 0) * c ^ 2 +
        (if Finsupp.single 2 1 + Finsupp.single 2 1 = m then (1 : ℂ) else 0) * d ^ 2 := by
  have hexp :
      (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
          MvPolynomial.C c * MvPolynomial.X 1 +
          MvPolynomial.C d * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ 2 =
        MvPolynomial.C (a ^ 2) * 1 +
          MvPolynomial.C (2 * (a * b)) * MvPolynomial.X 0 +
          MvPolynomial.C (2 * (a * c)) * MvPolynomial.X 1 +
          MvPolynomial.C (2 * (a * d)) * MvPolynomial.X 2 +
          MvPolynomial.C (2 * (b * c)) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (2 * (b * d)) * (MvPolynomial.X 0 * MvPolynomial.X 2) +
          MvPolynomial.C (2 * (c * d)) * (MvPolynomial.X 1 * MvPolynomial.X 2) +
          MvPolynomial.C (b ^ 2) * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C (c ^ 2) * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C (d ^ 2) * MvPolynomial.X 2 ^ 2 := by
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rw [hexp]
  simp only [coeff_add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_one, coeff_X_eval,
    coeff_X_mul_X, coeff_X_sq]
  ring

private lemma trace_polyMatrixP_eq {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (polyMatrixP A B C D).trace =
      MvPolynomial.C A.trace + MvPolynomial.C B.trace * MvPolynomial.X 0 +
        MvPolynomial.C C.trace * MvPolynomial.X 1 +
        MvPolynomial.C D.trace * MvPolynomial.X 2 := by
  rw [polyMatrixP_def]
  simp only [Matrix.trace_add, trace_map_C, trace_smul_map_C]
  ring

/-- Exact `xyz`-coefficient of `(tr(P(x, y, z)^2))^2`. -/
theorem coeff_xyzMonomial_trace_polyMatrixP_sq_sq {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    ((polyMatrixP A B C D ^ 2).trace ^ 2).coeff xyzMonomial =
      8 * ((A * B).trace * (C * D).trace + (A * C).trace * (B * D).trace +
        (A * D).trace * (B * C).trace) := by
  rw [sq, coeff_xyzMonomial_mul]
  simp only [trace_polyMatrixP_sq_coeff_eval, finsupp_fin3_eq_iff, xMonomial, yMonomial,
    zMonomial, xyMonomial_apply, xzMonomial_apply, yzMonomial_apply, xyzMonomial_apply,
    Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

/-- Exact `xyz`-coefficient of `tr(P(x, y, z)^2) * (tr(P(x, y, z)))^2`. -/
theorem coeff_xyzMonomial_trace_polyMatrixP_sq_mul_trace_sq {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    ((polyMatrixP A B C D ^ 2).trace * (polyMatrixP A B C D).trace ^ 2).coeff xyzMonomial =
      4 * ((A * B).trace * C.trace * D.trace + (A * C).trace * B.trace * D.trace +
        (A * D).trace * B.trace * C.trace + (C * D).trace * A.trace * B.trace +
        (B * D).trace * A.trace * C.trace + (B * C).trace * A.trace * D.trace) := by
  rw [coeff_xyzMonomial_mul, trace_polyMatrixP_eq]
  simp only [trace_polyMatrixP_sq_coeff_eval, linear_poly_sq_coeff_eval, finsupp_fin3_eq_iff,
    xMonomial, yMonomial, zMonomial, xyMonomial_apply, xzMonomial_apply, yzMonomial_apply,
    xyzMonomial_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.single_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

/-- Exact `xyz`-coefficient of `(a + b x + c y + d z)^4` in `MvPolynomial (Fin 3) ℂ`. -/
theorem coeff_xyzMonomial_linear_pow_four (a b c d : ℂ) :
    ((MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
        MvPolynomial.C c * MvPolynomial.X 1 +
        MvPolynomial.C d * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ^ 4).coeff xyzMonomial =
      24 * a * b * c * d := by
  set L : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
      MvPolynomial.C c * MvPolynomial.X 1 + MvPolynomial.C d * MvPolynomial.X 2
  have hpow : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  rw [hpow, coeff_xyzMonomial_mul]
  simp only [L, linear_poly_sq_coeff_eval, finsupp_fin3_eq_iff, xMonomial, yMonomial, zMonomial,
    xyMonomial_apply, xzMonomial_apply, yzMonomial_apply, xyzMonomial_apply, Finsupp.coe_zero,
    Pi.zero_apply, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num
  ring

/-- Exact `xyz`-coefficient of `(tr(P(x, y, z)))^4`. -/
theorem coeff_xyzMonomial_trace_polyMatrixP_pow_four_scalar {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    ((polyMatrixP A B C D).trace ^ 4).coeff xyzMonomial =
      24 * A.trace * B.trace * C.trace * D.trace := by
  rw [trace_polyMatrixP_eq]
  exact coeff_xyzMonomial_linear_pow_four A.trace B.trace C.trace D.trace

/-- Exact `xyz`-coefficient of the combined fourth-moment symmetric-power trace polynomial
`6 tr(P^4) + 8 tr(P^3) tr(P) + 3 tr(P^2)^2 + 6 tr(P^2) tr(P)^2 + tr(P)^4`. -/
theorem coeff_xyzMonomial_fourthMomentTracePoly {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (6 * (polyMatrixP A B C D ^ 4).trace +
        8 * (polyMatrixP A B C D ^ 3).trace * (polyMatrixP A B C D).trace +
        3 * (polyMatrixP A B C D ^ 2).trace ^ 2 +
        6 * (polyMatrixP A B C D ^ 2).trace * (polyMatrixP A B C D).trace ^ 2 +
        (polyMatrixP A B C D).trace ^ 4).coeff xyzMonomial =
      24 *
        ((A * B * C * D + A * B * D * C + A * C * B * D +
            A * C * D * B + A * D * B * C + A * D * C * B).trace +
          A.trace * (B * C * D + B * D * C).trace +
          B.trace * (A * C * D + A * D * C).trace +
          C.trace * (A * B * D + A * D * B).trace +
          D.trace * (A * B * C + A * C * B).trace +
          (A * B).trace * ((C * D).trace + C.trace * D.trace) +
          (A * C).trace * ((B * D).trace + B.trace * D.trace) +
          (A * D).trace * ((B * C).trace + B.trace * C.trace) +
          A.trace * (B.trace * (C * D).trace + C.trace * (B * D).trace +
            D.trace * (B * C).trace) +
          A.trace * B.trace * C.trace * D.trace) := by
  have hc6 : (6 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C 6 := (map_ofNat MvPolynomial.C 6).symm
  have hc8 : (8 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C 8 := (map_ofNat MvPolynomial.C 8).symm
  have hc3 : (3 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C 3 := (map_ofNat MvPolynomial.C 3).symm
  rw [hc6, hc8, hc3, mul_assoc (MvPolynomial.C 8), mul_assoc (MvPolynomial.C 6)]
  simp only [coeff_add_apply, MvPolynomial.coeff_C_mul,
    coeff_xyzMonomial_trace_polyMatrixP_pow_four,
    coeff_xyzMonomial_trace_polyMatrixP_cube_mul_trace,
    coeff_xyzMonomial_trace_polyMatrixP_sq_sq,
    coeff_xyzMonomial_trace_polyMatrixP_sq_mul_trace_sq,
    coeff_xyzMonomial_trace_polyMatrixP_pow_four_scalar, Matrix.trace_add]
  ring

end Papers.arxiv_2106_03810

end
