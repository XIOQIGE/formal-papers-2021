module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On the Jacobian Conjecture
   and ideal membership for degree $d$-linear maps", arXiv:2111.03771,
   https://arxiv.org/abs/2111.03771. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent
public import PaperLib.RingTheory.MvPowerSeries.InverseFunction
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2111_03771.PlaneTrees

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Degree $d$-Linear Polynomial Maps, Formal Power Series, and Jacobian Ideals

This module formalizes the foundational polynomial, power-series, and Jacobian definitions from
Sections 1 and 3 of Mario DeFranco, *"On the Jacobian Conjecture and ideal membership for degree
$d$-linear maps"* (`arXiv:2111.03771`):

1. **Degree $d$-linear maps**: polynomial tuple `degLinearPolyMap A d`, coordinate evaluation map
   `degLinearEvalMap A d` (and complex specialization predicate `IsDegLinearMap`), and formal power
   series tuple `degLinearPowerSeries A d` with origin-Jacobian invertibility for $d \ge 2$.
2. **Jacobian matrix, Jacobian determinant, and Jacobian ideal**: Jacobian determinant
   `degLinearJacobian A d` (via canonical `MvPolynomial.jacobianMatrix`), partial derivative entry
   identity `jacobianMatrix_degLinearPolyMap_apply`, generic coefficients `jacobianCoeff d n α`,
   Jacobian ideal `jacobianIdeal d n` (covering both $d \ge 2$ and $d = 1$), and axis multi-degrees
   `alphaMultidegree d k l`.

## Main declarations

- `degLinearPolyMap`, `degLinearEvalMap`, `IsDegLinearPolyMap`, `IsDegLinearMap`: degree $d$-linear
  polynomial maps and induced maps on $\mathbb{C}^n$.
- `degLinearPowerSeries`, `constantCoeff_degLinearPowerSeries`,
  `originJacobian_degLinearPowerSeries`, `isFormalCoordAuto_degLinearPowerSeries`: formal power
  series lift and formal coordinate automorphism property for $d \ge 2$.
- `degLinearJacobian`, `jacobianMatrix_degLinearPolyMap_apply`, `degLinearJacobian_one`,
  `jacobianCoeff`, `jacobianIdeal`, `alphaMultidegree`: Jacobian determinant, generic coefficients,
  Jacobian ideal $J_{d,n}$, and single-variable multi-degrees $\alpha(k, l)$.

## Source correspondence

- `main.tex` (`arXiv:2111.03771`):
  - Section 1, Definition 1 (`f_i(x) = x_i - (\sum_j a_{i,j} x_j)^d`): `degLinearPolyMap`,
    `degLinearEvalMap`, `IsDegLinearPolyMap`, `IsDegLinearMap`, `degLinearPowerSeries`.
  - Section 3, Definition 7 (`\mathrm{Jac}(f)`, `D(f)`, `J_\alpha`, `J_{d,n}`):
    `degLinearJacobian`, `jacobianMatrix_degLinearPolyMap_apply`, `degLinearJacobian_one`,
    `jacobianCoeff`, `jacobianIdeal`.
  - Section 3, Lemma 3 (`\alpha(k, l)`): `alphaMultidegree`.

## Formalization Notes

None in definitions. (The display typo `x_r` for `x_j` in `main.tex:68` is silently normalized to
the summation index `j`, matching `main.tex:227`.)
-/

public section

namespace Papers.arxiv_2111_03771

/-! ### 1. Degree $d$-Linear Polynomial Maps and Formal Power Series -/

section DegreeLinearMaps

/-- Polynomial tuple of a degree $d$-linear map over a commutative ring `K`, with $i$-th component
$X_i - (\sum_j a_{i,j} X_j)^d$. -/
noncomputable def degLinearPolyMap {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) : Fin n → MvPolynomial (Fin n) K :=
  fun i ↦ MvPolynomial.X i - (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ d

/-- Definitional characterization of `degLinearPolyMap`. -/
theorem degLinearPolyMap_def {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    degLinearPolyMap A d =
      fun i ↦ MvPolynomial.X i - (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ d := by
  rfl

/-- Component evaluation of `degLinearPolyMap`. -/
@[simp, grind =]
theorem degLinearPolyMap_apply {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i : Fin n) :
    degLinearPolyMap A d i =
      MvPolynomial.X i - (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ d := by
  rfl

/-- Evaluation map $(x_1, \ldots, x_n) \mapsto (f_1(x), \ldots, f_n(x))$ on `Fin n → K` induced by
`degLinearPolyMap A d`. -/
noncomputable def degLinearEvalMap {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) : (Fin n → K) → (Fin n → K) :=
  fun x i ↦ MvPolynomial.eval x (degLinearPolyMap A d i)

/-- Definitional characterization of `degLinearEvalMap`. -/
theorem degLinearEvalMap_def {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    degLinearEvalMap A d = fun x i ↦ MvPolynomial.eval x (degLinearPolyMap A d i) := by
  rfl

/-- Coordinate formula $f_i(x) = x_i - (\sum_j A_{i,j} x_j)^d$ for `degLinearEvalMap`. -/
@[simp, grind =]
theorem degLinearEvalMap_apply {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (x : Fin n → K) (i : Fin n) :
    degLinearEvalMap A d x i = x i - (∑ j : Fin n, A i j * x j) ^ d := by
  simp [degLinearEvalMap_def]

/-- Predicate asserting that a polynomial tuple `f : Fin n → MvPolynomial (Fin n) K` is a degree
$d$-linear polynomial map. -/
def IsDegLinearPolyMap {K : Type*} [CommRing K] (d n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) K, f = degLinearPolyMap A d

/-- Definitional characterization of `IsDegLinearPolyMap`. -/
theorem isDegLinearPolyMap_def {K : Type*} [CommRing K] (d n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) :
    IsDegLinearPolyMap d n f = ∃ A : Matrix (Fin n) (Fin n) K, f = degLinearPolyMap A d := by
  rfl

@[simp, grind =]
theorem isDegLinearPolyMap_iff {K : Type*} [CommRing K] {d n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) K} :
    IsDegLinearPolyMap d n f ↔ ∃ A : Matrix (Fin n) (Fin n) K, f = degLinearPolyMap A d := by
  rfl

/-- Predicate asserting that a map `F : (Fin n → ℂ) → (Fin n → ℂ)` is a degree $d$-linear map over
$\mathbb{C}$ (`main.tex:61-71`). -/
def IsDegLinearMap (d n : ℕ) (F : (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℂ, F = degLinearEvalMap A d

/-- Definitional characterization of `IsDegLinearMap`. -/
theorem isDegLinearMap_def (d n : ℕ) (F : (Fin n → ℂ) → (Fin n → ℂ)) :
    IsDegLinearMap d n F = ∃ A : Matrix (Fin n) (Fin n) ℂ, F = degLinearEvalMap A d := by
  rfl

@[simp, grind =]
theorem isDegLinearMap_iff {d n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)} :
    IsDegLinearMap d n F ↔ ∃ A : Matrix (Fin n) (Fin n) ℂ, F = degLinearEvalMap A d := by
  rfl

/-- Formal power series tuple lifted from `degLinearPolyMap A d` into `MvPowerSeries (Fin n) K`. -/
noncomputable def degLinearPowerSeries {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) : Fin n → MvPowerSeries (Fin n) K :=
  fun i ↦ (degLinearPolyMap A d i : MvPowerSeries (Fin n) K)

/-- Definitional characterization of `degLinearPowerSeries`. -/
theorem degLinearPowerSeries_def {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    degLinearPowerSeries A d = fun i ↦ (degLinearPolyMap A d i : MvPowerSeries (Fin n) K) := by
  rfl

/-- Component coercion formula for `degLinearPowerSeries`. -/
@[simp, grind =]
theorem degLinearPowerSeries_apply {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i : Fin n) :
    degLinearPowerSeries A d i = (degLinearPolyMap A d i : MvPowerSeries (Fin n) K) := by
  rfl

/-- Explicit power series expansion $X_i - (\sum_j C(A_{i,j}) X_j)^d$ of `degLinearPowerSeries`. -/
theorem degLinearPowerSeries_apply_eq {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i : Fin n) :
    degLinearPowerSeries A d i =
      MvPowerSeries.X i - (∑ j : Fin n, MvPowerSeries.C (A i j) * MvPowerSeries.X j) ^ d := by
  rw [degLinearPowerSeries_apply, degLinearPolyMap_apply,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp [map_sub, map_pow, map_sum, map_mul]

/-- For $1 \le d$, every component of `degLinearPowerSeries A d` has zero constant term. -/
theorem constantCoeff_degLinearPowerSeries {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {d : ℕ} (hd : 1 ≤ d) (i : Fin n) :
    MvPowerSeries.constantCoeff (degLinearPowerSeries A d i) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [degLinearPowerSeries_apply_eq]
  simp [pow_succ]

/-- Partial derivative entry formula for the Jacobian matrix of `degLinearPolyMap A d`
(`main.tex:227`). -/
theorem jacobianMatrix_degLinearPolyMap_apply {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (i j : Fin n) :
    MvPolynomial.jacobianMatrix (degLinearPolyMap A d) i j =
      (if i = j then 1 else 0) -
        MvPolynomial.C ((d : K) * A i j) *
          (∑ r : Fin n, MvPolynomial.C (A i r) * MvPolynomial.X r) ^ (d - 1) := by
  rw [MvPolynomial.jacobianMatrix_apply, degLinearPolyMap_apply, map_sub, MvPolynomial.pderiv_X]
  have hpi : (Pi.single j 1 : Fin n → MvPolynomial (Fin n) K) i = if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [hij]
  rw [hpi]; congr 1
  rw [Derivation.leibniz_pow]
  have hlin : MvPolynomial.pderiv j (∑ r : Fin n, MvPolynomial.C (A i r) * MvPolynomial.X r) =
      MvPolynomial.C (A i j) := by
    rw [map_sum]
    simp [MvPolynomial.pderiv_X, Pi.single_apply]
  rw [hlin, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
  ring

/-- For $2 \le d$, the origin Jacobian of `degLinearPowerSeries A d` is the identity matrix. -/
theorem originJacobian_degLinearPowerSeries {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {d : ℕ} (hd : 2 ≤ d) :
    MvPowerSeries.originJacobian (degLinearPowerSeries A d) = 1 := by
  ext i j
  rw [MvPowerSeries.originJacobian_eq_coeff_single, degLinearPowerSeries_apply,
    MvPolynomial.coeff_coe, degLinearPolyMap_apply, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
    Matrix.one_apply]
  have hlin : (∑ r : Fin n, MvPolynomial.C (A i r) * MvPolynomial.X r).IsHomogeneous 1 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ ↦ ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin n) (A i r)).mul
      (MvPolynomial.isHomogeneous_X K r)
  have hpow0 : ((∑ r : Fin n, MvPolynomial.C (A i r) * MvPolynomial.X r) ^ d).coeff
      (Finsupp.single j 1) = 0 := by
    apply MvPolynomial.IsHomogeneous.coeff_eq_zero (hlin.pow d)
    simp only [Finsupp.degree_single]
    omega
  rw [hpow0, sub_zero]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun h ↦
      hij (Finsupp.single_left_inj Nat.one_ne_zero |>.mp h)
    simp [hij, hne]

/-- For $2 \le d$, `degLinearPowerSeries A d` is a formal coordinate automorphism over any
commutative ring `K`. -/
theorem isFormalCoordAuto_degLinearPowerSeries {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {d : ℕ} (hd : 2 ≤ d) :
    MvPowerSeries.IsFormalCoordAuto (degLinearPowerSeries A d) := by
  rw [MvPowerSeries.isFormalCoordAuto_iff_isUnit_det]
  refine ⟨fun i ↦ constantCoeff_degLinearPowerSeries A (by omega) i, ?_⟩
  rw [originJacobian_degLinearPowerSeries A hd, Matrix.det_one]
  exact isUnit_one

end DegreeLinearMaps

/-! ### 2. Jacobian Determinant, Generic Coefficients, and Jacobian Ideal -/

section JacobianDefinitions

/-- Jacobian determinant $\mathrm{Jac}(f) = \det(D(f)) \in K[x_1, \ldots, x_n]$ of the degree
$d$-linear polynomial map determined by `A`. -/
noncomputable def degLinearJacobian {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) : MvPolynomial (Fin n) K :=
  (MvPolynomial.jacobianMatrix (degLinearPolyMap A d)).det

/-- Definitional characterization of `degLinearJacobian`. -/
theorem degLinearJacobian_def {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    degLinearJacobian A d = (MvPolynomial.jacobianMatrix (degLinearPolyMap A d)).det := by
  rfl

/-- When $d = 1$, the Jacobian matrix of `degLinearPolyMap A 1` is `(1 - A).map MvPolynomial.C`. -/
theorem jacobianMatrix_degLinearPolyMap_one {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial.jacobianMatrix (degLinearPolyMap A 1) = (1 - A).map MvPolynomial.C := by
  ext i j
  rw [jacobianMatrix_degLinearPolyMap_apply A 1 i j, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_one, one_mul, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub]
  by_cases hij : i = j <;> simp [hij]

/-- When $d = 1$, $\mathrm{Jac}(f) = \det(I - A)$ as a constant polynomial in
$K[x_1, \ldots, x_n]$. -/
theorem degLinearJacobian_one {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    degLinearJacobian A 1 = MvPolynomial.C (1 - A).det := by
  rw [degLinearJacobian_def, jacobianMatrix_degLinearPolyMap_one]
  exact (RingHom.map_det (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) (1 - A)).symm

/-- Coefficient $J_\alpha \in \mathrm{ParamRing}\,n$ of $x^\alpha$ in the generic Jacobian
determinant $\mathrm{Jac}(f)$ (`main.tex:207-210`). -/
noncomputable def jacobianCoeff (d n : ℕ) (α : Fin n →₀ ℕ) : ParamRing n :=
  (degLinearJacobian (genericMatrix n) d).coeff α

/-- Definitional characterization of `jacobianCoeff`. -/
theorem jacobianCoeff_def (d n : ℕ) (α : Fin n →₀ ℕ) :
    jacobianCoeff d n α = (degLinearJacobian (genericMatrix n) d).coeff α := by
  rfl

/-- The Jacobian ideal $J_{d,n} \subseteq \mathrm{ParamRing}\,n$ (`main.tex:212-215`):
for $d = 1$, generated by all positive-degree homogeneous components of $\det(I - A)$;
for $d \neq 1$ (in particular $d \ge 2$), generated by all non-constant coefficients $J_\alpha$
($\alpha \neq 0$) of $\mathrm{Jac}(f)$. -/
noncomputable def jacobianIdeal (d n : ℕ) : Ideal (ParamRing n) :=
  if d = 1 then
    Ideal.span { p : ParamRing n | ∃ m : ℕ, m ≠ 0 ∧
      p = MvPolynomial.homogeneousComponent m
        (MvPolynomial.constantCoeff (degLinearJacobian (genericMatrix n) 1)) }
  else
    Ideal.span { p : ParamRing n | ∃ α : Fin n →₀ ℕ, α ≠ 0 ∧ p = jacobianCoeff d n α }

/-- Unfolding of `jacobianIdeal` at $d = 1$, using $\mathrm{Jac}(f) = \det(I - A)$. -/
theorem jacobianIdeal_one (n : ℕ) :
    jacobianIdeal 1 n = Ideal.span { p : ParamRing n | ∃ m : ℕ, m ≠ 0 ∧
      p = MvPolynomial.homogeneousComponent m (1 - genericMatrix n).det } := by
  simp [jacobianIdeal, degLinearJacobian_one]

/-- Unfolding of `jacobianIdeal` for $d \ge 2$. -/
theorem jacobianIdeal_of_two_le {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    jacobianIdeal d n =
      Ideal.span { p : ParamRing n | ∃ α : Fin n →₀ ℕ, α ≠ 0 ∧ p = jacobianCoeff d n α } := by
  have hd1 : d ≠ 1 := by omega
  simp [jacobianIdeal, hd1]

/-- Every non-constant coefficient $J_\alpha$ ($\alpha \neq 0$) belongs to `jacobianIdeal d n`
when $2 \le d$. -/
theorem jacobianCoeff_mem_jacobianIdeal {d n : ℕ} (hd : 2 ≤ d) {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    jacobianCoeff d n α ∈ jacobianIdeal d n := by
  rw [jacobianIdeal_of_two_le hd]
  exact Ideal.subset_span ⟨α, hα, rfl⟩

/-- Every positive-degree homogeneous component of $\det(I - A)$ belongs to `jacobianIdeal 1 n`. -/
theorem homogeneousComponent_mem_jacobianIdeal_one {n m : ℕ} (hm : m ≠ 0) :
    MvPolynomial.homogeneousComponent m (1 - genericMatrix n).det ∈ jacobianIdeal 1 n := by
  rw [jacobianIdeal_one]
  exact Ideal.subset_span ⟨m, hm, rfl⟩

/-- Axis multi-degree $\alpha(k, l)$ equal to $k(d - 1)$ in coordinate $l$ and $0$ elsewhere
(`main.tex:218`). -/
noncomputable def alphaMultidegree (d : ℕ) {n : ℕ} (k : ℕ) (l : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single l (k * (d - 1))

/-- Definitional characterization of `alphaMultidegree`. -/
theorem alphaMultidegree_def (d : ℕ) {n : ℕ} (k : ℕ) (l : Fin n) :
    alphaMultidegree d k l = Finsupp.single l (k * (d - 1)) := by
  rfl

@[simp, grind =]
theorem alphaMultidegree_apply_self (d : ℕ) {n : ℕ} (k : ℕ) (l : Fin n) :
    alphaMultidegree d k l l = k * (d - 1) := by
  simp [alphaMultidegree_def]

@[simp, grind =]
theorem alphaMultidegree_apply_of_ne (d : ℕ) {n : ℕ} (k : ℕ) {l i : Fin n} (hi : i ≠ l) :
    alphaMultidegree d k l i = 0 := by
  simp [alphaMultidegree_def, hi]

theorem alphaMultidegree_ne_zero {d n k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (l : Fin n) :
    alphaMultidegree d k l ≠ 0 := by
  rw [alphaMultidegree_def, ne_eq, Finsupp.single_eq_zero]
  exact Nat.mul_ne_zero (by omega) (by omega)

end JacobianDefinitions

end Papers.arxiv_2111_03771

end
