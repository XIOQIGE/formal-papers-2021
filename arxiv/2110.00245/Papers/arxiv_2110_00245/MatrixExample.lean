module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
"Integration in semirings", arXiv:2110.00245 (v1), https://arxiv.org/abs/2110.00245.
Original paper copyright (c) 2021 Ivan Chajda and Helmut Länger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2110_00245.IntegralSemiring

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2110_00245.IntegrationRules

/-!
# Upper-Triangular Toeplitz Matrix Semirings and Derivations

This module formalizes the $2 \times 2$ upper-triangular Toeplitz matrix semiring construction and
its canonical derivation from Ivan Chajda and Helmut Länger, *Integration in semirings*
(arXiv:2110.00245v1).

For an arbitrary (not necessarily commutative or cancellative) unital semiring `R`, the subset of
$2 \times 2$ matrices
$$S = \left\{ \begin{pmatrix} x & y \\ 0 & x \end{pmatrix} \;\middle|\; x, y \in R \right\}$$
forms a subsemiring `SemiringDerivation.upperTriToeplitzSubsemiring R` of `Matrix (Fin 2) (Fin 2) R`
on which the off-diagonal projection
$$d\begin{pmatrix} x & y \\ 0 & x \end{pmatrix} = \begin{pmatrix} 0 & y \\ 0 & 0 \end{pmatrix}$$
defines a semiring derivation `SemiringDerivation.upperTriToeplitzDeriv R`. We establish:
- explicit descriptions of $\mathrm{Int}_d(S)$, $I_d\begin{pmatrix} 0 & y \\ 0 & 0 \end{pmatrix}$,
  $\mathrm{Const}_d(S)$, and $\mathrm{Int}_d(S) \cap \mathrm{Const}_d(S) = \{0\}$;
- failure of additive closure $c + a \notin \mathrm{Int}_d(S)$ for nonzero constants
  $c \in \mathrm{Const}_d(S) \setminus \{0\}$ and integrable elements $a \in \mathrm{Int}_d(S)$,
  showing $\mathrm{Const}_d(S) + \mathrm{Int}_d(S) \not\subseteq \mathrm{Int}_d(S)$ whenever `R` is
  nontrivial;
- vanishing of products of derivatives $d(a) \cdot d(b) = 0$, multiplicative closure
  $\mathrm{Int}_d(S) \cdot \mathrm{Int}_d(S) \subseteq \mathrm{Int}_d(S)$, the induced
  `NonUnitalSemiring` structure on `(upperTriToeplitzDeriv R).IntegralFamily`, and absence of a
  two-sided multiplicative identity in `(upperTriToeplitzDeriv R).IntegralFamily` whenever `R` is
  nontrivial;
- concrete non-commutative matrix specializations over `Matrix (Fin 2) (Fin 2) ℕ` (a genuine
  non-commutative non-ring semiring) and `Matrix (Fin 2) (Fin 2) ℤ` (a genuine non-commutative
  ring on which `SemiringDerivation.integralSet_add_eq` applies).

## Main declarations

- `SemiringDerivation.upperTriToeplitz`: the $2 \times 2$ matrix
  $\begin{pmatrix} x & y \\ 0 & x \end{pmatrix}$ over a type `R` with `Zero R`.
- `SemiringDerivation.upperTriToeplitzSubsemiring`,
  `SemiringDerivation.mem_upperTriToeplitzSubsemiring_iff`,
  `SemiringDerivation.upperTriToeplitzElem`,
  `SemiringDerivation.exists_eq_upperTriToeplitzElem`: the subsemiring $S$ of $2 \times 2$
  upper-triangular Toeplitz matrices over a semiring `R` and its bundled constructor.
- `SemiringDerivation.upperTriToeplitzDeriv`: the derivation on
  `upperTriToeplitzSubsemiring R` mapping $\begin{pmatrix} x & y \\ 0 & x \end{pmatrix}$ to
  $\begin{pmatrix} 0 & y \\ 0 & 0 \end{pmatrix}$.
- `SemiringDerivation.upperTriToeplitzDeriv_integrableSet`,
  `SemiringDerivation.upperTriToeplitzDeriv_integralSet`,
  `SemiringDerivation.upperTriToeplitzDeriv_constSet`,
  `SemiringDerivation.upperTriToeplitzDeriv_integrableSet_inter_constSet`: explicit descriptions of
  $\mathrm{Int}_d(S)$, $I_d\begin{pmatrix} 0 & y \\ 0 & 0 \end{pmatrix}$, $\mathrm{Const}_d(S)$,
  and $\mathrm{Int}_d(S) \cap \mathrm{Const}_d(S)$.
- `SemiringDerivation.add_notMem_upperTriToeplitzDeriv_integrableSet`,
  `SemiringDerivation.not_constSet_add_integrableSet_subset_upperTriToeplitzDeriv`: failure of
  additive closure for nonzero constants plus integrable elements.
- `SemiringDerivation.upperTriToeplitz_zero_mul_zero`,
  `SemiringDerivation.upperTriToeplitzDeriv_mul_apply_eq_zero`,
  `SemiringDerivation.upperTriToeplitzDeriv_integrableSet_mul_subset`,
  `SemiringDerivation.upperTriToeplitzIntegralSemiring`,
  `SemiringDerivation.not_exists_mul_one_upperTriToeplitzIntegralFamily`: multiplicative closure of
  $\mathrm{Int}_d(S)$, the induced `NonUnitalSemiring` on $I_d(S)$, and absence of a multiplicative
  identity when `R` is nontrivial.
- `SemiringDerivation.upperTriToeplitzDeriv_integralSet_add_eq`,
  `SemiringDerivation.upperTriToeplitz_matrix_nat_nonUnital_benchmark`,
  `SemiringDerivation.exists_noncomm_integralSet_add_eq_matrix_int`: exact additivity of integral
  sets over arbitrary rings and non-commutative matrix specializations over
  `Matrix (Fin 2) (Fin 2) ℕ` and `Matrix (Fin 2) (Fin 2) ℤ`.

## Source correspondence

- Example 3 (`main.tex`, lines 114–184):
  `SemiringDerivation.upperTriToeplitz`, `SemiringDerivation.upperTriToeplitzSubsemiring`,
  `SemiringDerivation.mem_upperTriToeplitzSubsemiring_iff`,
  `SemiringDerivation.upperTriToeplitzElem`, `SemiringDerivation.upperTriToeplitzDeriv`,
  `SemiringDerivation.upperTriToeplitzDeriv_integrableSet`,
  `SemiringDerivation.upperTriToeplitzDeriv_integralSet`,
  `SemiringDerivation.upperTriToeplitzDeriv_constSet`,
  `SemiringDerivation.upperTriToeplitzDeriv_integrableSet_inter_constSet`.
- Failure of additive closure $c + a \notin \mathrm{Int}_d(S)$ (`main.tex`, lines 286–287):
  `SemiringDerivation.add_notMem_upperTriToeplitzDeriv_integrableSet`,
  `SemiringDerivation.not_singleton_one_add_integrableSet_subset_upperTriToeplitzDeriv`,
  `SemiringDerivation.not_constSet_add_integrableSet_subset_upperTriToeplitzDeriv`.
- Multiplicative closure $\mathrm{Int}_d(S) \cdot \mathrm{Int}_d(S) \subseteq \mathrm{Int}_d(S)$
  and the integral-set semiring $I_d(S)$ (`main.tex`, Theorem 16 and Example 18, lines 434–453,
  517–534): `SemiringDerivation.upperTriToeplitz_zero_mul_zero`,
  `SemiringDerivation.upperTriToeplitzDeriv_mul_apply_eq_zero`,
  `SemiringDerivation.upperTriToeplitzDeriv_integrableSet_mul_subset`,
  `SemiringDerivation.upperTriToeplitzIntegralSemiring`,
  `SemiringDerivation.not_exists_mul_one_upperTriToeplitzIntegralFamily`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2110_00245

namespace SemiringDerivation

section MatrixConstructor

private theorem matrix_fin2_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases i with _ | _ | i
  · rcases j with _ | _ | j
    · exact h00
    · exact h01
    · omega
  · rcases j with _ | _ | j
    · exact h10
    · exact h11
    · omega
  · omega

/-- The $2 \times 2$ upper-triangular Toeplitz matrix
$\begin{pmatrix} x & y \\ 0 & x \end{pmatrix}$ with diagonal entry `x` and superdiagonal entry
`y`. -/
def upperTriToeplitz {R : Type*} [Zero R] (x y : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![x, y], ![0, x]]

/-- Explicit definition of `SemiringDerivation.upperTriToeplitz`. -/
theorem upperTriToeplitz_def {R : Type*} [Zero R] (x y : R) :
    upperTriToeplitz x y = Matrix.of ![![x, y], ![0, x]] :=
  rfl

/-- The `(0, 0)`-entry of `upperTriToeplitz x y` is `x`. -/
@[simp, grind =]
theorem upperTriToeplitz_apply_zero_zero {R : Type*} [Zero R] (x y : R) :
    upperTriToeplitz x y 0 0 = x :=
  rfl

/-- The `(0, 1)`-entry of `upperTriToeplitz x y` is `y`. -/
@[simp, grind =]
theorem upperTriToeplitz_apply_zero_one {R : Type*} [Zero R] (x y : R) :
    upperTriToeplitz x y 0 1 = y :=
  rfl

/-- The `(1, 0)`-entry of `upperTriToeplitz x y` is `0`. -/
@[simp, grind =]
theorem upperTriToeplitz_apply_one_zero {R : Type*} [Zero R] (x y : R) :
    upperTriToeplitz x y 1 0 = 0 :=
  rfl

/-- The `(1, 1)`-entry of `upperTriToeplitz x y` is `x`. -/
@[simp, grind =]
theorem upperTriToeplitz_apply_one_one {R : Type*} [Zero R] (x y : R) :
    upperTriToeplitz x y 1 1 = x :=
  rfl

/-- Two $2 \times 2$ upper-triangular Toeplitz matrices are equal if and only if both their
diagonal and superdiagonal entries agree. -/
@[simp, grind =]
theorem upperTriToeplitz_eq_iff {R : Type*} [Zero R] {x₁ y₁ x₂ y₂ : R} :
    upperTriToeplitz x₁ y₁ = upperTriToeplitz x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  · simpa only [upperTriToeplitz_apply_zero_zero] using congr_fun (congr_fun h 0) 0
  · simpa only [upperTriToeplitz_apply_zero_one] using congr_fun (congr_fun h 0) 1

/-- The upper-triangular Toeplitz matrix with both parameters `0` is the zero $2 \times 2$
matrix. -/
@[simp, grind =]
theorem upperTriToeplitz_zero_zero {R : Type*} [Zero R] :
    upperTriToeplitz (0 : R) 0 = 0 :=
  matrix_fin2_ext rfl rfl rfl rfl

/-- An upper-triangular Toeplitz matrix `upperTriToeplitz x y` equals `0` if and only if `x = 0`
and `y = 0`. -/
theorem upperTriToeplitz_eq_zero_iff {R : Type*} [Zero R] {x y : R} :
    upperTriToeplitz x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← upperTriToeplitz_zero_zero, upperTriToeplitz_eq_iff]

/-- The upper-triangular Toeplitz matrix `upperTriToeplitz 1 0` is the $2 \times 2$ identity
matrix. -/
@[simp, grind =]
theorem upperTriToeplitz_one_zero {R : Type*} [Zero R] [One R] :
    upperTriToeplitz (1 : R) 0 = 1 :=
  matrix_fin2_ext rfl rfl rfl rfl

/-- Addition of $2 \times 2$ upper-triangular Toeplitz matrices adds the diagonal and superdiagonal
entries componentwise. -/
@[simp, grind =]
theorem upperTriToeplitz_add {R : Type*} [AddZeroClass R] (x₁ y₁ x₂ y₂ : R) :
    upperTriToeplitz x₁ y₁ + upperTriToeplitz x₂ y₂ =
      upperTriToeplitz (x₁ + x₂) (y₁ + y₂) :=
  matrix_fin2_ext rfl rfl (add_zero 0) rfl

/-- Multiplication of $2 \times 2$ upper-triangular Toeplitz matrices over an arbitrary semiring `R`
follows the rule
$\begin{pmatrix} x_1 & y_1 \\ 0 & x_1 \end{pmatrix}
 \begin{pmatrix} x_2 & y_2 \\ 0 & x_2 \end{pmatrix}
 = \begin{pmatrix} x_1 x_2 & x_1 y_2 + y_1 x_2 \\ 0 & x_1 x_2 \end{pmatrix}$. -/
@[simp, grind =]
theorem upperTriToeplitz_mul {R : Type*} [Semiring R] (x₁ y₁ x₂ y₂ : R) :
    upperTriToeplitz x₁ y₁ * upperTriToeplitz x₂ y₂ =
      upperTriToeplitz (x₁ * x₂) (x₁ * y₂ + y₁ * x₂) := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Strictly upper-triangular $2 \times 2$ matrices have square zero:
$\begin{pmatrix} 0 & x \\ 0 & 0 \end{pmatrix}
 \begin{pmatrix} 0 & y \\ 0 & 0 \end{pmatrix} = 0$ for all `x, y : R`. -/
theorem upperTriToeplitz_zero_mul_zero {R : Type*} [Semiring R] (x y : R) :
    upperTriToeplitz 0 x * upperTriToeplitz 0 y = 0 := by
  simp

end MatrixConstructor

section SubsemiringAndDerivation

/-- The subsemiring $S = \left\{\begin{pmatrix} x & y \\ 0 & x \end{pmatrix}
\;\middle|\; x, y \in R\right\}$ of $2 \times 2$ upper-triangular Toeplitz matrices over a semiring
`R`, defined by equality of the diagonal entries and vanishing of the `(1, 0)`-entry. -/
def upperTriToeplitzSubsemiring (R : Type*) [Semiring R] :
    Subsemiring (Matrix (Fin 2) (Fin 2) R) where
  carrier := {M : Matrix (Fin 2) (Fin 2) R | M 0 0 = M 1 1 ∧ M 1 0 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  one_mem' := ⟨rfl, rfl⟩
  add_mem' {M N} hM hN := by
    refine ⟨?_, ?_⟩
    · simp [hM.1, hN.1]
    · simp [hM.2, hN.2]
  mul_mem' {M N} hM hN := by
    refine ⟨?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2, hN.1, hN.2]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM.2, hN.2]

/-- Explicit definition of `SemiringDerivation.upperTriToeplitzSubsemiring`. -/
theorem upperTriToeplitzSubsemiring_def (R : Type*) [Semiring R] :
    upperTriToeplitzSubsemiring R =
      { carrier := {M : Matrix (Fin 2) (Fin 2) R | M 0 0 = M 1 1 ∧ M 1 0 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        one_mem' := ⟨rfl, rfl⟩
        add_mem' := fun {M N} hM hN ↦
          ⟨by simp [hM.1, hN.1], by simp [hM.2, hN.2]⟩
        mul_mem' := fun {M N} hM hN ↦
          ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2, hN.1, hN.2],
           by simp [Matrix.mul_apply, Fin.sum_univ_two, hM.2, hN.2]⟩ } :=
  rfl

/-- Entrywise characterization of membership in `upperTriToeplitzSubsemiring R`: a $2 \times 2$
matrix `M` belongs to `upperTriToeplitzSubsemiring R` if and only if `M 0 0 = M 1 1` and
`M 1 0 = 0`. -/
theorem mem_upperTriToeplitzSubsemiring_entries_iff {R : Type*} [Semiring R]
    {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ upperTriToeplitzSubsemiring R ↔ M 0 0 = M 1 1 ∧ M 1 0 = 0 :=
  Iff.rfl

/-- Every matrix of the form `upperTriToeplitz x y` belongs to `upperTriToeplitzSubsemiring R`. -/
@[simp]
theorem upperTriToeplitz_mem_upperTriToeplitzSubsemiring {R : Type*} [Semiring R] (x y : R) :
    upperTriToeplitz x y ∈ upperTriToeplitzSubsemiring R :=
  ⟨rfl, rfl⟩

/-- Parametric characterization of `upperTriToeplitzSubsemiring R`: a $2 \times 2$ matrix `M`
belongs to `upperTriToeplitzSubsemiring R` if and only if `M = upperTriToeplitz x y` for some
`x, y : R`. -/
theorem mem_upperTriToeplitzSubsemiring_iff {R : Type*} [Semiring R]
    {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ upperTriToeplitzSubsemiring R ↔ ∃ x y : R, M = upperTriToeplitz x y := by
  refine ⟨fun hM ↦ ⟨M 0 0, M 0 1, ?_⟩, ?_⟩
  · exact matrix_fin2_ext rfl rfl hM.2 hM.1.symm
  · rintro ⟨x, y, rfl⟩
    exact upperTriToeplitz_mem_upperTriToeplitzSubsemiring x y

/-- Bundled element $\begin{pmatrix} x & y \\ 0 & x \end{pmatrix}$ of
`upperTriToeplitzSubsemiring R`. -/
def upperTriToeplitzElem {R : Type*} [Semiring R] (x y : R) : upperTriToeplitzSubsemiring R :=
  ⟨upperTriToeplitz x y, upperTriToeplitz_mem_upperTriToeplitzSubsemiring x y⟩

/-- Explicit definition of `SemiringDerivation.upperTriToeplitzElem`. -/
theorem upperTriToeplitzElem_def {R : Type*} [Semiring R] (x y : R) :
    upperTriToeplitzElem x y =
      ⟨upperTriToeplitz x y, upperTriToeplitz_mem_upperTriToeplitzSubsemiring x y⟩ :=
  rfl

/-- Coercing `upperTriToeplitzElem x y` to `Matrix (Fin 2) (Fin 2) R` yields
`upperTriToeplitz x y`. -/
@[simp, norm_cast, grind =]
theorem coe_upperTriToeplitzElem {R : Type*} [Semiring R] (x y : R) :
    ((upperTriToeplitzElem x y : upperTriToeplitzSubsemiring R) : Matrix (Fin 2) (Fin 2) R) =
      upperTriToeplitz x y :=
  rfl

/-- `upperTriToeplitzElem 0 0` is the zero element of `upperTriToeplitzSubsemiring R`. -/
@[simp, grind =]
theorem upperTriToeplitzElem_zero_zero {R : Type*} [Semiring R] :
    upperTriToeplitzElem (0 : R) 0 = 0 := by
  ext : 1
  exact upperTriToeplitz_zero_zero

/-- `upperTriToeplitzElem 1 0` is the multiplicative identity of `upperTriToeplitzSubsemiring R`. -/
@[simp, grind =]
theorem upperTriToeplitzElem_one_zero {R : Type*} [Semiring R] :
    upperTriToeplitzElem (1 : R) 0 = 1 := by
  ext : 1
  exact upperTriToeplitz_one_zero

/-- Addition in `upperTriToeplitzSubsemiring R` acts componentwise on `upperTriToeplitzElem`. -/
@[simp, grind =]
theorem upperTriToeplitzElem_add {R : Type*} [Semiring R] (x₁ y₁ x₂ y₂ : R) :
    upperTriToeplitzElem x₁ y₁ + upperTriToeplitzElem x₂ y₂ =
      upperTriToeplitzElem (x₁ + x₂) (y₁ + y₂) := by
  ext : 1
  exact upperTriToeplitz_add x₁ y₁ x₂ y₂

/-- Multiplication in `upperTriToeplitzSubsemiring R` satisfies
`upperTriToeplitzElem x₁ y₁ * upperTriToeplitzElem x₂ y₂ =
upperTriToeplitzElem (x₁ * x₂) (x₁ * y₂ + y₁ * x₂)`. -/
@[simp, grind =]
theorem upperTriToeplitzElem_mul {R : Type*} [Semiring R] (x₁ y₁ x₂ y₂ : R) :
    upperTriToeplitzElem x₁ y₁ * upperTriToeplitzElem x₂ y₂ =
      upperTriToeplitzElem (x₁ * x₂) (x₁ * y₂ + y₁ * x₂) := by
  ext : 1
  exact upperTriToeplitz_mul x₁ y₁ x₂ y₂

/-- `upperTriToeplitzElem` is injective in both arguments. -/
@[simp, grind =]
theorem upperTriToeplitzElem_eq_iff {R : Type*} [Semiring R] {x₁ y₁ x₂ y₂ : R} :
    upperTriToeplitzElem x₁ y₁ = upperTriToeplitzElem x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [Subtype.ext_iff, coe_upperTriToeplitzElem, coe_upperTriToeplitzElem, upperTriToeplitz_eq_iff]

/-- `upperTriToeplitzElem x y` equals `0` if and only if `x = 0` and `y = 0`. -/
theorem upperTriToeplitzElem_eq_zero_iff {R : Type*} [Semiring R] {x y : R} :
    upperTriToeplitzElem x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← upperTriToeplitzElem_zero_zero, upperTriToeplitzElem_eq_iff]

/-- Every element `a : upperTriToeplitzSubsemiring R` is recovered from its `(0, 0)`- and
`(0, 1)`-entries as `upperTriToeplitzElem (a.1 0 0) (a.1 0 1)`. -/
theorem eq_upperTriToeplitzElem {R : Type*} [Semiring R] (a : upperTriToeplitzSubsemiring R) :
    a = upperTriToeplitzElem (a.1 0 0) (a.1 0 1) := by
  ext : 1
  exact matrix_fin2_ext rfl rfl a.2.2 a.2.1.symm

/-- Surjectivity of `upperTriToeplitzElem`: every element of `upperTriToeplitzSubsemiring R` is of
the form `upperTriToeplitzElem x y` for some `x, y : R`. -/
theorem exists_eq_upperTriToeplitzElem {R : Type*} [Semiring R]
    (a : upperTriToeplitzSubsemiring R) :
    ∃ x y : R, a = upperTriToeplitzElem x y :=
  ⟨a.1 0 0, a.1 0 1, eq_upperTriToeplitzElem a⟩

/-- The semiring derivation on `upperTriToeplitzSubsemiring R` mapping
$\begin{pmatrix} x & y \\ 0 & x \end{pmatrix}$ to $\begin{pmatrix} 0 & y \\ 0 & 0 \end{pmatrix}$ for
all `x, y : R`. -/
def upperTriToeplitzDeriv (R : Type*) [Semiring R] :
    SemiringDerivation (upperTriToeplitzSubsemiring R) :=
  ofMapAdd (fun a ↦ upperTriToeplitzElem 0 (a.1 0 1))
    (fun a b ↦ by
      obtain ⟨x₁, y₁, rfl⟩ := exists_eq_upperTriToeplitzElem a
      obtain ⟨x₂, y₂, rfl⟩ := exists_eq_upperTriToeplitzElem b
      simp)
    (fun a b ↦ by
      obtain ⟨x₁, y₁, rfl⟩ := exists_eq_upperTriToeplitzElem a
      obtain ⟨x₂, y₂, rfl⟩ := exists_eq_upperTriToeplitzElem b
      simp [add_comm])

/-- Explicit definition of `SemiringDerivation.upperTriToeplitzDeriv`. -/
theorem upperTriToeplitzDeriv_def (R : Type*) [Semiring R] :
    upperTriToeplitzDeriv R =
      ofMapAdd (fun a ↦ upperTriToeplitzElem 0 (a.1 0 1))
        (fun a b ↦ by
          obtain ⟨x₁, y₁, rfl⟩ := exists_eq_upperTriToeplitzElem a
          obtain ⟨x₂, y₂, rfl⟩ := exists_eq_upperTriToeplitzElem b
          simp)
        (fun a b ↦ by
          obtain ⟨x₁, y₁, rfl⟩ := exists_eq_upperTriToeplitzElem a
          obtain ⟨x₂, y₂, rfl⟩ := exists_eq_upperTriToeplitzElem b
          simp [add_comm]) :=
  rfl

/-- Evaluation of `upperTriToeplitzDeriv R` on `upperTriToeplitzElem x y` projects onto the
superdiagonal entry: `d (upperTriToeplitzElem x y) = upperTriToeplitzElem 0 y`. -/
@[simp, grind =]
theorem upperTriToeplitzDeriv_apply {R : Type*} [Semiring R] (x y : R) :
    upperTriToeplitzDeriv R (upperTriToeplitzElem x y) = upperTriToeplitzElem 0 y :=
  rfl

/-- The set $\mathrm{Int}_d(S)$ of `upperTriToeplitzDeriv R`-integrable elements consists precisely
of the matrices $\begin{pmatrix} 0 & y \\ 0 & 0 \end{pmatrix}$ for `y : R`. -/
theorem upperTriToeplitzDeriv_integrableSet (R : Type*) [Semiring R] :
    (upperTriToeplitzDeriv R).integrableSet = {a | ∃ y : R, a = upperTriToeplitzElem 0 y} := by
  ext a
  rw [mem_integrableSet_iff_exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨x, y, rfl⟩ := exists_eq_upperTriToeplitzElem b
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨upperTriToeplitzElem 0 y, rfl⟩

/-- For every `y : R`, the `d`-integral set of $\begin{pmatrix} 0 & y \\ 0 & 0 \end{pmatrix}$ under
`upperTriToeplitzDeriv R` is
$I_d\begin{pmatrix} 0 & y \\ 0 & 0 \end{pmatrix} =
\left\{\begin{pmatrix} x & y \\ 0 & x \end{pmatrix} \;\middle|\; x \in R\right\}$. -/
theorem upperTriToeplitzDeriv_integralSet (R : Type*) [Semiring R] (y : R) :
    (upperTriToeplitzDeriv R).integralSet (upperTriToeplitzElem 0 y) =
      {a | ∃ x : R, a = upperTriToeplitzElem x y} := by
  ext a
  obtain ⟨x, y', rfl⟩ := exists_eq_upperTriToeplitzElem a
  simp only [mem_integralSet_iff, upperTriToeplitzDeriv_apply, upperTriToeplitzElem_eq_iff,
    true_and, Set.mem_ofPred_eq]
  exact ⟨fun hy ↦ ⟨x, rfl, hy⟩, fun ⟨_, _, hy⟩ ↦ hy⟩

/-- The set $\mathrm{Const}_d(S)$ of `d`-constants of `upperTriToeplitzDeriv R` consists precisely
of the scalar-diagonal matrices $\begin{pmatrix} x & 0 \\ 0 & x \end{pmatrix}$ for `x : R`. -/
theorem upperTriToeplitzDeriv_constSet (R : Type*) [Semiring R] :
    (upperTriToeplitzDeriv R).constSet = {a | ∃ x : R, a = upperTriToeplitzElem x 0} := by
  rw [constSet_def, ← upperTriToeplitzElem_zero_zero, upperTriToeplitzDeriv_integralSet]

/-- The intersection $\mathrm{Int}_d(S) \cap \mathrm{Const}_d(S)$ for `upperTriToeplitzDeriv R`
is the singleton `{0}`. -/
theorem upperTriToeplitzDeriv_integrableSet_inter_constSet (R : Type*) [Semiring R] :
    (upperTriToeplitzDeriv R).integrableSet ∩ (upperTriToeplitzDeriv R).constSet = {0} := by
  rw [upperTriToeplitzDeriv_integrableSet, upperTriToeplitzDeriv_constSet]
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨y, rfl⟩, ⟨x, hx⟩⟩
    obtain ⟨_, rfl⟩ := upperTriToeplitzElem_eq_iff.mp hx
    exact upperTriToeplitzElem_zero_zero
  · rintro rfl
    exact ⟨⟨0, upperTriToeplitzElem_zero_zero.symm⟩, ⟨0, upperTriToeplitzElem_zero_zero.symm⟩⟩

/-- `upperTriToeplitzElem x y` is `upperTriToeplitzDeriv R`-integrable if and only if `x = 0`. -/
theorem upperTriToeplitzElem_mem_integrableSet_iff {R : Type*} [Semiring R] {x y : R} :
    upperTriToeplitzElem x y ∈ (upperTriToeplitzDeriv R).integrableSet ↔ x = 0 := by
  rw [upperTriToeplitzDeriv_integrableSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y', h⟩ ↦ (upperTriToeplitzElem_eq_iff.mp h).1, fun hx ↦ ⟨y, by rw [hx]⟩⟩

/-- `upperTriToeplitzElem x y` is a `d`-constant of `upperTriToeplitzDeriv R` if and only if
`y = 0`. -/
theorem upperTriToeplitzElem_mem_constSet_iff {R : Type*} [Semiring R] {x y : R} :
    upperTriToeplitzElem x y ∈ (upperTriToeplitzDeriv R).constSet ↔ y = 0 := by
  simp [upperTriToeplitzElem_eq_zero_iff]

/-- When `x ≠ 0`, `upperTriToeplitzElem x y` has empty `d`-integral set under
`upperTriToeplitzDeriv R`. -/
theorem upperTriToeplitzDeriv_integralSet_of_ne_zero {R : Type*} [Semiring R] {x : R}
    (hx : x ≠ 0) (y : R) :
    (upperTriToeplitzDeriv R).integralSet (upperTriToeplitzElem x y) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨x', y', rfl⟩ := exists_eq_upperTriToeplitzElem a
  rw [mem_integralSet_iff, upperTriToeplitzDeriv_apply, upperTriToeplitzElem_eq_iff] at ha
  exact hx ha.1.symm

end SubsemiringAndDerivation

section AdditiveClosureCounterexample

/-- Adding any nonzero `d`-constant `c ∈ Const_d(S) \ {0}` to any `d`-integrable element
`a ∈ Int_d(S)` in `upperTriToeplitzSubsemiring R` produces an element outside `Int_d(S)`. -/
theorem add_notMem_upperTriToeplitzDeriv_integrableSet {R : Type*} [Semiring R]
    {c a : upperTriToeplitzSubsemiring R}
    (hc : c ∈ (upperTriToeplitzDeriv R).constSet \ {0})
    (ha : a ∈ (upperTriToeplitzDeriv R).integrableSet) :
    c + a ∉ (upperTriToeplitzDeriv R).integrableSet := by
  rcases hc with ⟨hc_const, hc_ne⟩
  rw [upperTriToeplitzDeriv_constSet, Set.mem_ofPred_eq] at hc_const
  obtain ⟨x, rfl⟩ := hc_const
  rw [Set.mem_singleton_iff, upperTriToeplitzElem_eq_zero_iff] at hc_ne
  have hx : x ≠ 0 := fun hx0 ↦ hc_ne ⟨hx0, rfl⟩
  rw [upperTriToeplitzDeriv_integrableSet, Set.mem_ofPred_eq] at ha
  obtain ⟨y, rfl⟩ := ha
  rw [upperTriToeplitzElem_add, add_zero, zero_add, upperTriToeplitzElem_mem_integrableSet_iff]
  exact hx

/-- Over a nontrivial semiring `R`, the multiplicative identity `1` of
`upperTriToeplitzSubsemiring R` is a nonzero `d`-constant. -/
theorem one_mem_upperTriToeplitzDeriv_constSet_diff_zero (R : Type*) [Semiring R] [Nontrivial R] :
    (1 : upperTriToeplitzSubsemiring R) ∈ (upperTriToeplitzDeriv R).constSet \ {0} := by
  refine ⟨?_, ?_⟩
  · rw [← upperTriToeplitzElem_one_zero, upperTriToeplitzElem_mem_constSet_iff]
  · rw [Set.mem_singleton_iff]
    exact one_ne_zero

/-- Over a nontrivial semiring `R`, translating `Int_d(S)` on the left by the `d`-constant `1` does
not map into `Int_d(S)`, contrasting with the multiplicative rule
`{c} * d.integrableSet ⊆ d.integrableSet`. -/
theorem not_singleton_one_add_integrableSet_subset_upperTriToeplitzDeriv (R : Type*) [Semiring R]
    [Nontrivial R] :
    ¬ ({(1 : upperTriToeplitzSubsemiring R)} + (upperTriToeplitzDeriv R).integrableSet ⊆
      (upperTriToeplitzDeriv R).integrableSet) := by
  intro hsub
  have hmem :
      (1 : upperTriToeplitzSubsemiring R) + 0 ∈
        {(1 : upperTriToeplitzSubsemiring R)} + (upperTriToeplitzDeriv R).integrableSet :=
    Set.add_mem_add (Set.mem_singleton 1) (upperTriToeplitzDeriv R).zero_mem_integrableSet
  exact add_notMem_upperTriToeplitzDeriv_integrableSet
    (one_mem_upperTriToeplitzDeriv_constSet_diff_zero R)
    (upperTriToeplitzDeriv R).zero_mem_integrableSet (hsub hmem)

/-- Over a nontrivial semiring `R`, $\mathrm{Const}_d(S) + \mathrm{Int}_d(S)$ is not contained in
$\mathrm{Int}_d(S)$ for `d = upperTriToeplitzDeriv R`. -/
theorem not_constSet_add_integrableSet_subset_upperTriToeplitzDeriv (R : Type*) [Semiring R]
    [Nontrivial R] :
    ¬ ((upperTriToeplitzDeriv R).constSet + (upperTriToeplitzDeriv R).integrableSet ⊆
      (upperTriToeplitzDeriv R).integrableSet) := by
  intro hsub
  apply not_singleton_one_add_integrableSet_subset_upperTriToeplitzDeriv R
  refine Set.Subset.trans (Set.add_subset_add ?_ Set.Subset.rfl) hsub
  rw [Set.singleton_subset_iff]
  exact (one_mem_upperTriToeplitzDeriv_constSet_diff_zero R).1

end AdditiveClosureCounterexample

section IntegralSemiringAndNonUnitality

/-- The product of any two values of `upperTriToeplitzDeriv R` is `0`. -/
theorem upperTriToeplitzDeriv_mul_apply_eq_zero {R : Type*} [Semiring R]
    (a b : upperTriToeplitzSubsemiring R) :
    upperTriToeplitzDeriv R a * upperTriToeplitzDeriv R b = 0 := by
  obtain ⟨x₁, y₁, rfl⟩ := exists_eq_upperTriToeplitzElem a
  obtain ⟨x₂, y₂, rfl⟩ := exists_eq_upperTriToeplitzElem b
  rw [upperTriToeplitzDeriv_apply, upperTriToeplitzDeriv_apply]
  ext : 1
  exact upperTriToeplitz_zero_mul_zero y₁ y₂

/-- For `upperTriToeplitzDeriv R`, the set $\mathrm{Int}_d(S)$ of `d`-integrable elements is closed
under multiplication: $\mathrm{Int}_d(S) \cdot \mathrm{Int}_d(S) \subseteq \mathrm{Int}_d(S)$. -/
theorem upperTriToeplitzDeriv_integrableSet_mul_subset (R : Type*) [Semiring R] :
    (upperTriToeplitzDeriv R).integrableSet * (upperTriToeplitzDeriv R).integrableSet ⊆
      (upperTriToeplitzDeriv R).integrableSet :=
  (upperTriToeplitzDeriv R).integrableSet_mul_subset_of_map_mul_map_eq_zero
    upperTriToeplitzDeriv_mul_apply_eq_zero

/-- The (not necessarily unital) semiring structure on `(upperTriToeplitzDeriv R).IntegralFamily`
induced by multiplicative closure of `(upperTriToeplitzDeriv R).integrableSet`. -/
@[instance_reducible]
noncomputable def upperTriToeplitzIntegralSemiring (R : Type*) [Semiring R] :
    NonUnitalSemiring (upperTriToeplitzDeriv R).IntegralFamily :=
  (upperTriToeplitzDeriv R).integralFamilyNonUnitalSemiring
    (upperTriToeplitzDeriv_integrableSet_mul_subset R)

/-- Explicit definition of `SemiringDerivation.upperTriToeplitzIntegralSemiring`. -/
theorem upperTriToeplitzIntegralSemiring_def (R : Type*) [Semiring R] :
    upperTriToeplitzIntegralSemiring R =
      (upperTriToeplitzDeriv R).integralFamilyNonUnitalSemiring
        (upperTriToeplitzDeriv_integrableSet_mul_subset R) :=
  rfl

/-- Every product $z_1 \odot z_2$ in `(upperTriToeplitzDeriv R).IntegralFamily` is either `0`
($\emptyset$) or the constant class $I_d(0)$ (`mkIntegralSet 0`). -/
theorem mul_eq_zero_or_mkIntegralSet_zero_upperTriToeplitz {R : Type*} [Semiring R]
    (z₁ z₂ : (upperTriToeplitzDeriv R).IntegralFamily) :
    z₁ * z₂ = 0 ∨ z₁ * z₂ = (upperTriToeplitzDeriv R).mkIntegralSet 0 := by
  rcases (upperTriToeplitzDeriv R).eq_zero_or_exists_mkIntegralSet z₁ with rfl | ⟨a, ha, rfl⟩
  · exact Or.inl (zero_mul z₂)
  · rcases (upperTriToeplitzDeriv R).eq_zero_or_exists_mkIntegralSet z₂ with rfl | ⟨b, hb, rfl⟩
    · exact Or.inl (mul_zero _)
    · right
      rw [(upperTriToeplitzDeriv R).mkIntegralSet_mul_mkIntegralSet ha hb]
      have ha_int : a ∈ (upperTriToeplitzDeriv R).integrableSet := mem_integrableSet_iff.mpr ha
      have hb_int : b ∈ (upperTriToeplitzDeriv R).integrableSet := mem_integrableSet_iff.mpr hb
      rw [upperTriToeplitzDeriv_integrableSet, Set.mem_ofPred_eq] at ha_int hb_int
      obtain ⟨y₁, rfl⟩ := ha_int
      obtain ⟨y₂, rfl⟩ := hb_int
      have hprod :
          upperTriToeplitzElem (0 : R) y₁ * upperTriToeplitzElem 0 y₂ = 0 := by
        simp
      rw [hprod]

/-- Sharpness of non-unitality for the integral-set semiring: over any nontrivial semiring `R`,
`(upperTriToeplitzDeriv R).IntegralFamily` admits no two-sided multiplicative identity element. -/
theorem not_exists_mul_one_upperTriToeplitzIntegralFamily (R : Type*) [Semiring R]
    [Nontrivial R] :
    ¬ ∃ e : (upperTriToeplitzDeriv R).IntegralFamily,
      ∀ z : (upperTriToeplitzDeriv R).IntegralFamily, e * z = z ∧ z * e = z := by
  rintro ⟨e, he⟩
  let a : upperTriToeplitzSubsemiring R := upperTriToeplitzElem 0 1
  have ha_mem : a ∈ (upperTriToeplitzDeriv R).integralSet a := by
    rw [mem_integralSet_iff]
    exact upperTriToeplitzDeriv_apply 0 1
  have ha_ne : ((upperTriToeplitzDeriv R).integralSet a).Nonempty := ⟨a, ha_mem⟩
  let z : (upperTriToeplitzDeriv R).IntegralFamily :=
    (upperTriToeplitzDeriv R).mkIntegralSet a
  have hez : e * z = z := (he z).1
  rcases mul_eq_zero_or_mkIntegralSet_zero_upperTriToeplitz e z with h0 | hmk0
  · rw [hez] at h0
    exact mkIntegralSet_ne_zero_iff.mpr ha_ne h0
  · rw [hez] at hmk0
    have ha_eq_zero : a = 0 :=
      ((upperTriToeplitzDeriv R).mkIntegralSet_eq_mkIntegralSet_iff_of_nonempty ha_ne).mp hmk0
    have h10 : (1 : R) = 0 := (upperTriToeplitzElem_eq_zero_iff.mp ha_eq_zero).2
    exact one_ne_zero h10

end IntegralSemiringAndNonUnitality

section RingAdditivity

/-- Over any ring `R`, every `upperTriToeplitzElem x y` is additively invertible in
`upperTriToeplitzSubsemiring R` with additive inverse `upperTriToeplitzElem (-x) (-y)`. -/
theorem isAddUnit_upperTriToeplitzElem {R : Type*} [Ring R] (x y : R) :
    IsAddUnit (upperTriToeplitzElem x y) :=
  ⟨⟨upperTriToeplitzElem x y, upperTriToeplitzElem (-x) (-y), by simp, by simp⟩, rfl⟩

/-- Over any ring `R`, every element of `upperTriToeplitzSubsemiring R` is additively
invertible. -/
theorem isAddUnit_of_mem_upperTriToeplitzSubsemiring {R : Type*} [Ring R]
    (a : upperTriToeplitzSubsemiring R) : IsAddUnit a := by
  obtain ⟨x, y, rfl⟩ := exists_eq_upperTriToeplitzElem a
  exact isAddUnit_upperTriToeplitzElem x y

/-- Over any (not necessarily commutative) ring `R`, if `a` is `upperTriToeplitzDeriv R`-integrable
and `b : upperTriToeplitzSubsemiring R` is arbitrary, then exact additivity of `d`-integral sets
$I_d(a + b) = I_d(a) + I_d(b)$ holds via `SemiringDerivation.integralSet_add_eq`. -/
theorem upperTriToeplitzDeriv_integralSet_add_eq {R : Type*} [Ring R]
    {a : upperTriToeplitzSubsemiring R} (ha : a ∈ (upperTriToeplitzDeriv R).integrableSet)
    (b : upperTriToeplitzSubsemiring R) :
    (upperTriToeplitzDeriv R).integralSet (a + b) =
      (upperTriToeplitzDeriv R).integralSet a + (upperTriToeplitzDeriv R).integralSet b := by
  obtain ⟨e, he⟩ := mem_integrableSet_iff.mp ha
  exact (upperTriToeplitzDeriv R).integralSet_add_eq a b
    ⟨e, he, isAddUnit_of_mem_upperTriToeplitzSubsemiring e⟩

end RingAdditivity

section NonCommutativeMatrixBenchmarks

private theorem exists_mul_ne_mul_matrix_fin2 {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ x y : Matrix (Fin 2) (Fin 2) R, x * y ≠ y * x := by
  refine ⟨Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]], fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Intended-domain non-commutativity check:
`upperTriToeplitzSubsemiring (Matrix (Fin 2) (Fin 2) ℕ)` is a genuinely non-commutative
semiring. -/
theorem exists_mul_ne_mul_upperTriToeplitz_matrix_nat :
    ∃ a b : upperTriToeplitzSubsemiring (Matrix (Fin 2) (Fin 2) ℕ), a * b ≠ b * a := by
  obtain ⟨x, y, hxy⟩ := exists_mul_ne_mul_matrix_fin2 (R := ℕ)
  refine ⟨upperTriToeplitzElem x 0, upperTriToeplitzElem y 0, fun h ↦ hxy ?_⟩
  simpa only [upperTriToeplitzElem_mul, mul_zero, zero_mul, add_zero,
    upperTriToeplitzElem_eq_iff, and_true] using h

/-- `upperTriToeplitzSubsemiring (Matrix (Fin 2) (Fin 2) ℕ)` is genuinely not a ring: its
multiplicative identity `1` has no additive inverse. -/
theorem not_isAddUnit_one_upperTriToeplitz_matrix_nat :
    ¬ IsAddUnit (1 : upperTriToeplitzSubsemiring (Matrix (Fin 2) (Fin 2) ℕ)) := by
  rintro ⟨⟨u, v, huv, _⟩, hu⟩
  have hu1 : u = 1 := hu
  subst hu1
  have hmat : ((1 + v : upperTriToeplitzSubsemiring (Matrix (Fin 2) (Fin 2) ℕ)) :
      Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℕ)) 0 0 0 0 = 0 := by
    rw [huv]
    rfl
  change 1 + v.1 0 0 0 0 = 0 at hmat
  omega

/-- Non-commutative, non-ring semiring benchmark on `R = Matrix (Fin 2) (Fin 2) ℕ`:
`(upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℕ)).integrableSet` is closed under multiplication,
fails additive closure under translation by `d`-constants, and induces a nontrivial
`NonUnitalSemiring` on `IntegralFamily` with no two-sided multiplicative identity. -/
theorem upperTriToeplitz_matrix_nat_nonUnital_benchmark :
    ((upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℕ)).integrableSet *
        (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℕ)).integrableSet ⊆
      (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℕ)).integrableSet) ∧
      ¬ ((upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℕ)).constSet +
          (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℕ)).integrableSet ⊆
        (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℕ)).integrableSet) ∧
      ¬ ∃ e : (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℕ)).IntegralFamily,
        ∀ z : (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℕ)).IntegralFamily,
          e * z = z ∧ z * e = z :=
  ⟨upperTriToeplitzDeriv_integrableSet_mul_subset (Matrix (Fin 2) (Fin 2) ℕ),
   not_constSet_add_integrableSet_subset_upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℕ),
   not_exists_mul_one_upperTriToeplitzIntegralFamily (Matrix (Fin 2) (Fin 2) ℕ)⟩

/-- `upperTriToeplitzSubsemiring (Matrix (Fin 2) (Fin 2) ℤ)` is a genuinely non-commutative ring
carrier. -/
theorem exists_mul_ne_mul_upperTriToeplitz_matrix_int :
    ∃ a b : upperTriToeplitzSubsemiring (Matrix (Fin 2) (Fin 2) ℤ), a * b ≠ b * a := by
  obtain ⟨x, y, hxy⟩ := exists_mul_ne_mul_matrix_fin2 (R := ℤ)
  refine ⟨upperTriToeplitzElem x 0, upperTriToeplitzElem y 0, fun h ↦ hxy ?_⟩
  simpa only [upperTriToeplitzElem_mul, mul_zero, zero_mul, add_zero,
    upperTriToeplitzElem_eq_iff, and_true] using h

/-- Over the non-commutative ring `R = Matrix (Fin 2) (Fin 2) ℤ`, `d`-integral sets under
`upperTriToeplitzDeriv` satisfy exact additivity $I_d(a + b) = I_d(a) + I_d(b)$ for every
integrable element `a = upperTriToeplitzElem 0 y` and every `b`. -/
theorem upperTriToeplitzDeriv_matrix_int_integralSet_add_eq
    (y : Matrix (Fin 2) (Fin 2) ℤ)
    (b : upperTriToeplitzSubsemiring (Matrix (Fin 2) (Fin 2) ℤ)) :
    (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℤ)).integralSet
        (upperTriToeplitzElem 0 y + b) =
      (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℤ)).integralSet (upperTriToeplitzElem 0 y) +
        (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℤ)).integralSet b :=
  upperTriToeplitzDeriv_integralSet_add_eq
    (upperTriToeplitzElem_mem_integrableSet_iff.mpr rfl) b

/-- Non-vacuity witness for exact additivity of `d`-integral sets over the non-commutative ring
`Matrix (Fin 2) (Fin 2) ℤ`: there exist non-commuting matrices `y₁, y₂` whose corresponding
integrable elements have nonempty `d`-integral sets satisfying
$I_d(a_1 + a_2) = I_d(a_1) + I_d(a_2)$. -/
theorem exists_noncomm_integralSet_add_eq_matrix_int :
    ∃ y₁ y₂ : Matrix (Fin 2) (Fin 2) ℤ,
      y₁ * y₂ ≠ y₂ * y₁ ∧
      ((upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℤ)).integralSet
        (upperTriToeplitzElem 0 y₁ + upperTriToeplitzElem 0 y₂)).Nonempty ∧
      (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℤ)).integralSet
          (upperTriToeplitzElem 0 y₁ + upperTriToeplitzElem 0 y₂) =
        (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℤ)).integralSet
            (upperTriToeplitzElem 0 y₁) +
          (upperTriToeplitzDeriv (Matrix (Fin 2) (Fin 2) ℤ)).integralSet
            (upperTriToeplitzElem 0 y₂) := by
  obtain ⟨y₁, y₂, hne⟩ := exists_mul_ne_mul_matrix_fin2 (R := ℤ)
  refine ⟨y₁, y₂, hne, ?_,
    upperTriToeplitzDeriv_matrix_int_integralSet_add_eq y₁ (upperTriToeplitzElem 0 y₂)⟩
  refine ⟨upperTriToeplitzElem 0 (y₁ + y₂), ?_⟩
  rw [upperTriToeplitzElem_add, add_zero, mem_integralSet_iff, upperTriToeplitzDeriv_apply]

end NonCommutativeMatrixBenchmarks

end SemiringDerivation

end Papers.arxiv_2110_00245
