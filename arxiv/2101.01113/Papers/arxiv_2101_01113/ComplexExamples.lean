module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Li, Ying Hou, Liangyun Chen, "Product
   and complex structures on 3-Bihom-Lie algebras", arXiv:2101.01113 (v1),
   https://arxiv.org/abs/2101.01113. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01113.SpecialComplexStructures
public import Papers.arxiv_2101_01113.ComplexProductStructures
public import Papers.arxiv_2101_01113.ProductExamples

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Examples of Complex and Complex Product Structures on $3$-Bihom-Lie Algebras

This module formalizes Examples 4.22 and 4.27 of Juan Li, Ying Hou, and Liangyun Chen,
*Product and complex structures on 3-Bihom-Lie algebras* (`arXiv:2101.01113v1`), together with the
formal counterexample documenting the scalar-multiple edge case in Proposition 4.23:

1. **Integer-matrix endomorphism criteria**: `intMatrixEnd`, `intMatMul`, `intDiagMat`, and
   decidable integer-table verification criteria for almost complex, abelian complex, strong
   abelian complex, and anticommuting endomorphisms on `Fin n → R`.
2. **Four-dimensional $3$-Bihom-Lie algebra and complex structures (`ex422Algebra`,
   `ex422J1`–`ex422J5`)**: verification that `ex422Algebra R` is a $3$-Bihom-Lie algebra, `ex422J1`
   and `ex422J2` are strong abelian complex structures, and `ex422J3`, `ex422J4`, and `ex422J5` are
   abelian (non-strong-abelian) complex structures.
3. **Scalar-multiple counterexample for Proposition 4.23**: proof that on any complex
   $3$-Bihom-Lie algebra `L`, `J = i • 1` is a complex structure whereas `E = 1` is not a product
   structure, instantiated concretely on the non-abelian $4$-dimensional complex $3$-Bihom-Lie
   algebra `ex422Algebra ℂ`.
4. **Product and complex product structures (`ex427E1`–`ex427E3`)**: verification that `E₁, E₂, E₃`
   are perfect and abelian product structures on `ex422Algebra K`, and that `(J₁, E₁)`, `(J₂, E₁)`,
   `(J₁, E₃)`, and `(J₂, E₃)` are complex product structures (in particular over `ℝ`).

## Main declarations

- `intMatrixEnd`, `intMatMul`, `intDiagMat`: `R`-linear endomorphisms on `Fin n → R` defined by
  integer matrices and their composition law.
- `ex422Algebra`, `ex422J1`, `ex422J2`, `ex422J3`, `ex422J4`, `ex422J5`: the $4$-dimensional
  $3$-Bihom-Lie algebra of Section 4.5 and its five complex structures.
- `Bihom3LieAlgebra.isComplexStructure_I_smul_one`, `Bihom3LieAlgebra.not_isProductStructure_one`,
  `prop423_counterexample_ex422`: counterexample to the un-repaired converse of Proposition 4.23.
- `ex427E1`, `ex427E2`, `ex427E3`, `ex427_J1_E1_isComplexProductStructure`,
  `ex427_J2_E1_isComplexProductStructure`, `ex427_J1_E3_isComplexProductStructure`,
  `ex427_J2_E3_isComplexProductStructure`: product and complex product structures of Section 4.6.

## Source correspondence

From `main.tex` (Sections 4.5–4.6, `arXiv:2101.01113v1`):
- Example 4.22 (`\label{ex2}`, l. 879–939): `ex422Algebra`,
  `ex422J1_isStrongAbelianComplexStructure`, `ex422J2_isStrongAbelianComplexStructure`,
  `ex422J3_isAbelianComplexStructure`, `ex422J4_isAbelianComplexStructure`,
  `ex422J5_isAbelianComplexStructure`.
- Proposition 4.23 (`\label{4.23}`, l. 945–948): `Bihom3LieAlgebra.isComplexStructure_I_smul_one`,
  `Bihom3LieAlgebra.not_isProductStructure_one`, `prop423_counterexample_ex422`.
- Example 4.27 (l. 997–1029): `ex427E1_isPerfectProductStructure`,
  `ex427E1_isAbelianProductStructure`, `ex427E2_isPerfectProductStructure`,
  `ex427E2_isAbelianProductStructure`, `ex427E3_isPerfectProductStructure`,
  `ex427E3_isAbelianProductStructure`, `ex427_J1_E1_isComplexProductStructure`,
  `ex427_J2_E1_isComplexProductStructure`, `ex427_J1_E3_isComplexProductStructure`,
  `ex427_J2_E3_isComplexProductStructure`.

## Formalization notes

In Proposition 4.23 (`main.tex`, lines 945–948), `E = 1` on any
complex $3$-Bihom-Lie algebra `L` satisfies `L.IsComplexStructure (Complex.I • 1)` while failing
`E ≠ 1` in `L.IsProductStructure E` (`prop423_counterexample_ex422` instantiates this on the
non-abelian $4$-dimensional algebra `ex422Algebra ℂ`).
-/

public section

namespace Papers.arxiv_2101_01113

universe u v

/-! ### 1. Integer-Matrix Endomorphisms and Decidable Trilinear Criteria -/

section MatrixHelpers

private theorem one_ne_neg_one_field {K : Type u} [Field K] [NeZero (2 : K)] :
    (1 : K) ≠ -1 := by
  intro h
  apply two_ne_zero (α := K)
  calc
    (2 : K) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + (-1) := by nth_rw 2 [h]
    _ = 0 := add_neg_cancel 1

private theorem neg_one_ne_one_field {K : Type u} [Field K] [NeZero (2 : K)] :
    (-1 : K) ≠ 1 :=
  one_ne_neg_one_field.symm

/-- Integer matrix product `(M₁ * M₂)_{i,j} = ∑ k, M₁ i k * M₂ k j`. -/
def intMatMul {n : ℕ} (M₁ M₂ : Fin n → Fin n → ℤ) (i j : Fin n) : ℤ :=
  ∑ k : Fin n, M₁ i k * M₂ k j

/-- Diagonal integer matrix associated to `d : Fin n → ℤ`. -/
def intDiagMat {n : ℕ} (d : Fin n → ℤ) (i j : Fin n) : ℤ :=
  if i = j then d i else 0

/-- `R`-linear endomorphism of `Fin n → R` defined by an integer matrix `M : Fin n → Fin n → ℤ`. -/
@[expose] def intMatrixEnd {R : Type u} {n : ℕ} [CommRing R] (M : Fin n → Fin n → ℤ) :
    Module.End R (Fin n → R) where
  toFun x i := ∑ j : Fin n, (M i j : R) * x j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Definitional unfolding of `intMatrixEnd`. -/
theorem intMatrixEnd_def {R : Type u} {n : ℕ} [CommRing R] (M : Fin n → Fin n → ℤ) :
    (intMatrixEnd M : (Fin n → R) → (Fin n → R)) =
      fun x i ↦ ∑ j : Fin n, (M i j : R) * x j := rfl

/-- Coordinate evaluation of `intMatrixEnd M`. -/
@[simp, grind =]
theorem intMatrixEnd_apply {R : Type u} {n : ℕ} [CommRing R] (M : Fin n → Fin n → ℤ)
    (x : Fin n → R) (i : Fin n) :
    intMatrixEnd M x i = ∑ j : Fin n, (M i j : R) * x j := rfl

/-- Action of `intMatrixEnd M` on a standard basis vector `Pi.single j 1`. -/
theorem intMatrixEnd_single {R : Type u} {n : ℕ} [CommRing R] (M : Fin n → Fin n → ℤ)
    (j : Fin n) :
    intMatrixEnd M (Pi.single j (1 : R)) = fun i ↦ (M i j : R) := by
  ext i
  simp only [intMatrixEnd_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Action of `intMatrixEnd M` on `Pi.basisFun R (Fin n) j`. -/
theorem intMatrixEnd_basisFun {R : Type u} {n : ℕ} [CommRing R] (M : Fin n → Fin n → ℤ)
    (j : Fin n) :
    intMatrixEnd M (Pi.basisFun R (Fin n) j) = fun i ↦ (M i j : R) := by
  rw [Pi.basisFun_apply, intMatrixEnd_single]

/-- Composition of integer-matrix endomorphisms corresponds to `intMatMul`. -/
@[simp]
theorem intMatrixEnd_comp {R : Type u} {n : ℕ} [CommRing R] (M₁ M₂ : Fin n → Fin n → ℤ) :
    (intMatrixEnd (R := R) M₁).comp (intMatrixEnd (R := R) M₂) =
      intMatrixEnd (R := R) (intMatMul M₁ M₂) := by
  refine (Pi.basisFun R (Fin n)).ext fun j ↦ ?_
  ext i
  rw [LinearMap.comp_apply, intMatrixEnd_basisFun, intMatrixEnd_basisFun]
  simp [intMatMul, intMatrixEnd_apply, Int.cast_sum, Int.cast_mul]

/-- Negating the integer matrix negates `intMatrixEnd`. -/
theorem intMatrixEnd_neg {R : Type u} {n : ℕ} [CommRing R] (M : Fin n → Fin n → ℤ) :
    intMatrixEnd (R := R) (fun i j ↦ -M i j) = -intMatrixEnd (R := R) M :=
  LinearMap.ext fun x ↦ funext fun i ↦ by simp [intMatrixEnd_apply, Finset.sum_neg_distrib]

/-- `diagEnd` agrees with `intMatrixEnd` of `intDiagMat`. -/
theorem diagEnd_eq_intMatrixEnd {R : Type u} {n : ℕ} [CommRing R] (d : Fin n → ℤ) :
    diagEnd (fun i ↦ (d i : R)) = intMatrixEnd (R := R) (intDiagMat d) :=
  LinearMap.ext fun x ↦ funext fun i ↦ by
    simp only [diagEnd_apply, intMatrixEnd_apply, intDiagMat]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- The integer identity matrix induces `1 : Module.End R (Fin n → R)`. -/
theorem intMatrixEnd_id {R : Type u} {n : ℕ} [CommRing R] :
    intMatrixEnd (R := R) (intDiagMat fun _ : Fin n ↦ 1) = 1 := by
  rw [← diagEnd_eq_intMatrixEnd]
  simp [diagEnd_one]

private theorem vec_eq_sum_basisFun {R : Type u} {n : ℕ} [CommRing R] (v : Fin n → R) :
    v = ∑ m : Fin n, v m • Pi.basisFun R (Fin n) m := by
  ext l
  simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]

/-- Integer evaluation of `D (trilinearOfIntTable c (A e_i) (B e_j) (C e_k))` at coordinate `l`. -/
def trilinearIntMatEval {n : ℕ} (D A B C : Fin n → Fin n → ℤ)
    (c : Fin n → Fin n → Fin n → Fin n → ℤ) (i j k l : Fin n) : ℤ :=
  ∑ s : Fin n, D l s *
    ∑ r : Fin n, C r k * ∑ q : Fin n, B q j * ∑ p : Fin n, A p i * c p q r s

private theorem trilinearComp_intMatrixEnd_basisFun {R : Type u} {n : ℕ} [CommRing R]
    (D A B C : Fin n → Fin n → ℤ) (c : Fin n → Fin n → Fin n → Fin n → ℤ)
    (i j k l : Fin n) :
    trilinearComp (intMatrixEnd (R := R) D) (intMatrixEnd (R := R) A)
        (intMatrixEnd (R := R) B) (intMatrixEnd (R := R) C)
        (trilinearOfIntTable (R := R) c)
        (Pi.basisFun R (Fin n) i) (Pi.basisFun R (Fin n) j) (Pi.basisFun R (Fin n) k) l =
      ((trilinearIntMatEval D A B C c i j k l : ℤ) : R) := by
  have hu : intMatrixEnd (R := R) A (Pi.basisFun R (Fin n) i) =
      ∑ p : Fin n, (A p i : R) • Pi.basisFun R (Fin n) p := by
    refine (vec_eq_sum_basisFun _).trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [intMatrixEnd_basisFun]
  have hv : intMatrixEnd (R := R) B (Pi.basisFun R (Fin n) j) =
      ∑ q : Fin n, (B q j : R) • Pi.basisFun R (Fin n) q := by
    refine (vec_eq_sum_basisFun _).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
    rw [intMatrixEnd_basisFun]
  have hw : intMatrixEnd (R := R) C (Pi.basisFun R (Fin n) k) =
      ∑ r : Fin n, (C r k : R) • Pi.basisFun R (Fin n) r := by
    refine (vec_eq_sum_basisFun _).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [intMatrixEnd_basisFun]
  have hbr : ∀ s : Fin n,
      trilinearOfIntTable (R := R) c
        (intMatrixEnd (R := R) A (Pi.basisFun R (Fin n) i))
        (intMatrixEnd (R := R) B (Pi.basisFun R (Fin n) j))
        (intMatrixEnd (R := R) C (Pi.basisFun R (Fin n) k)) s =
        ∑ r : Fin n, (C r k : R) *
          ∑ q : Fin n, (B q j : R) * ∑ p : Fin n, (A p i : R) * (c p q r s : R) := by
    intro s
    rw [hu, hv, hw]
    simp [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  simp only [trilinearComp_apply, intMatrixEnd_apply, hbr, trilinearIntMatEval,
    Int.cast_sum, Int.cast_mul]

/-- Decidable criterion for `L.IsAlmostComplexStructure (intMatrixEnd M)` when `L.alpha` and
`L.beta` are integer diagonal endomorphisms. -/
theorem isAlmostComplexStructure_intMatrixEnd {R : Type u} {n : ℕ} [CommRing R]
    {L : Bihom3LieAlgebra R (Fin n → R)} (a b : Fin n → ℤ) (M : Fin n → Fin n → ℤ)
    (hα : L.alpha = diagEnd (fun i ↦ (a i : R)))
    (hβ : L.beta = diagEnd (fun i ↦ (b i : R)))
    (hsq : ∀ i j : Fin n, intMatMul M M i j = -intDiagMat (fun _ : Fin n ↦ 1) i j)
    (hcα : ∀ i j : Fin n, intMatMul (intDiagMat a) M i j = intMatMul M (intDiagMat a) i j)
    (hcβ : ∀ i j : Fin n, intMatMul (intDiagMat b) M i j = intMatMul M (intDiagMat b) i j) :
    L.IsAlmostComplexStructure (intMatrixEnd (R := R) M) := by
  have hsq_eq : intMatMul M M = fun i j ↦ -intDiagMat (fun _ : Fin n ↦ 1) i j := by
    ext i j; exact hsq i j
  have hcα_eq : intMatMul (intDiagMat a) M = intMatMul M (intDiagMat a) := by
    ext i j; exact hcα i j
  have hcβ_eq : intMatMul (intDiagMat b) M = intMatMul M (intDiagMat b) := by
    ext i j; exact hcβ i j
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two, show intMatrixEnd (R := R) M * intMatrixEnd (R := R) M =
        (intMatrixEnd (R := R) M).comp (intMatrixEnd (R := R) M) from rfl,
      intMatrixEnd_comp, hsq_eq, intMatrixEnd_neg, intMatrixEnd_id]
  · rw [hα, diagEnd_eq_intMatrixEnd, intMatrixEnd_comp, intMatrixEnd_comp, hcα_eq]
  · rw [hβ, diagEnd_eq_intMatrixEnd, intMatrixEnd_comp, intMatrixEnd_comp, hcβ_eq]

/-- Decidable criterion for the abelian complex bracket identity on `trilinearOfIntTable c`. -/
theorem intMatrixEnd_abelianComplex_trilinearOfIntTable {R : Type u} {n : ℕ} [CommRing R]
    (M : Fin n → Fin n → ℤ) (c : Fin n → Fin n → Fin n → Fin n → ℤ)
    (h : ∀ l i j k : Fin n,
      c i j k l =
        trilinearIntMatEval (intDiagMat fun _ : Fin n ↦ 1)
          (intDiagMat fun _ : Fin n ↦ 1) M M c i j k l +
        trilinearIntMatEval (intDiagMat fun _ : Fin n ↦ 1)
          M (intDiagMat fun _ : Fin n ↦ 1) M c i j k l +
        trilinearIntMatEval (intDiagMat fun _ : Fin n ↦ 1)
          M M (intDiagMat fun _ : Fin n ↦ 1) c i j k l) :
    ∀ x y z : Fin n → R,
      trilinearOfIntTable (R := R) c x y z =
        trilinearOfIntTable (R := R) c x
          (intMatrixEnd (R := R) M y) (intMatrixEnd (R := R) M z) +
        trilinearOfIntTable (R := R) c
          (intMatrixEnd (R := R) M x) y (intMatrixEnd (R := R) M z) +
        trilinearOfIntTable (R := R) c
          (intMatrixEnd (R := R) M x) (intMatrixEnd (R := R) M y) z := by
  let J := intMatrixEnd (R := R) M
  let idM := intMatrixEnd (R := R) (intDiagMat fun _ : Fin n ↦ 1)
  let br := trilinearOfIntTable (R := R) c
  have hid : idM = 1 := intMatrixEnd_id
  have hfg := trilinear_ext_of_basis (Pi.basisFun R (Fin n))
    br (trilinearComp idM idM J J br + trilinearComp idM J idM J br +
      trilinearComp idM J J idM br)
    fun i j k ↦ by
      ext l
      simp only [J, idM, br, LinearMap.add_apply, Pi.add_apply, trilinearOfIntTable_basisFun,
        trilinearComp_intMatrixEnd_basisFun]
      simpa [Int.cast_add] using congrArg (fun z : ℤ ↦ (z : R)) (h l i j k)
  intro x y z
  simpa [J, idM, hid, br] using hfg x y z

/-- Decidable criterion for the strong abelian complex bracket identity on
`trilinearOfIntTable c`. -/
theorem intMatrixEnd_strongAbelianComplex_trilinearOfIntTable {R : Type u} {n : ℕ} [CommRing R]
    (M : Fin n → Fin n → ℤ) (c : Fin n → Fin n → Fin n → Fin n → ℤ)
    (h : ∀ l i j k : Fin n,
      c i j k l =
        -trilinearIntMatEval M M (intDiagMat fun _ : Fin n ↦ 1)
          (intDiagMat fun _ : Fin n ↦ 1) c i j k l -
        trilinearIntMatEval M (intDiagMat fun _ : Fin n ↦ 1)
          M (intDiagMat fun _ : Fin n ↦ 1) c i j k l -
        trilinearIntMatEval M (intDiagMat fun _ : Fin n ↦ 1)
          (intDiagMat fun _ : Fin n ↦ 1) M c i j k l) :
    ∀ x y z : Fin n → R,
      trilinearOfIntTable (R := R) c x y z =
        -intMatrixEnd (R := R) M
          (trilinearOfIntTable (R := R) c (intMatrixEnd (R := R) M x) y z) -
        intMatrixEnd (R := R) M
          (trilinearOfIntTable (R := R) c x (intMatrixEnd (R := R) M y) z) -
        intMatrixEnd (R := R) M
          (trilinearOfIntTable (R := R) c x y (intMatrixEnd (R := R) M z)) := by
  let J := intMatrixEnd (R := R) M
  let idM := intMatrixEnd (R := R) (intDiagMat fun _ : Fin n ↦ 1)
  let br := trilinearOfIntTable (R := R) c
  have hid : idM = 1 := intMatrixEnd_id
  have hfg := trilinear_ext_of_basis (Pi.basisFun R (Fin n))
    br (-trilinearComp J J idM idM br - trilinearComp J idM J idM br -
      trilinearComp J idM idM J br)
    fun i j k ↦ by
      ext l
      simp only [J, idM, br, LinearMap.sub_apply, LinearMap.neg_apply, Pi.sub_apply, Pi.neg_apply,
        trilinearOfIntTable_basisFun, trilinearComp_intMatrixEnd_basisFun]
      simpa [Int.cast_sub, Int.cast_neg] using congrArg (fun z : ℤ ↦ (z : R)) (h l i j k)
  intro x y z
  simpa [J, idM, hid, br] using hfg x y z

/-- Decidable criterion for anticommutation `J ∘ E = -E ∘ J` between `intMatrixEnd M` and
`diagEnd d`. -/
theorem anticomm_intMatrixEnd_diagEnd {R : Type u} {n : ℕ} [CommRing R]
    (M : Fin n → Fin n → ℤ) (d : Fin n → ℤ)
    (h : ∀ i j : Fin n, intMatMul M (intDiagMat d) i j = -intMatMul (intDiagMat d) M i j) :
    (intMatrixEnd (R := R) M).comp (diagEnd fun i ↦ (d i : R)) =
      -(diagEnd fun i ↦ (d i : R)).comp (intMatrixEnd (R := R) M) := by
  have heq : intMatMul M (intDiagMat d) = fun i j ↦ -intMatMul (intDiagMat d) M i j := by
    ext i j; exact h i j
  rw [diagEnd_eq_intMatrixEnd, intMatrixEnd_comp, intMatrixEnd_comp, heq, intMatrixEnd_neg]

end MatrixHelpers

/-! ### 2. Four-Dimensional Algebra and Complex Structures (Section 4.5, Example 4.22) -/

section Example422

/-- Integer structure-constant table for the $4$-dimensional $3$-Bihom-Lie algebra on standard
basis vectors `{e₀, e₁, e₂, e₃}` corresponding to `{e₁, e₂, e₃, e₄}`. -/
def ex422Table (i j k l : Fin 4) : ℤ :=
  match i.val, j.val, k.val, l.val with
  | 0, 1, 2, 3 | 0, 2, 1, 3 | 1, 2, 0, 3 => 1
  | 1, 0, 2, 3 | 2, 0, 1, 3 | 2, 1, 0, 3 => -1
  | 0, 3, 1, 2 | 1, 0, 3, 2 | 1, 3, 0, 2 => 1
  | 0, 1, 3, 2 | 3, 0, 1, 2 | 3, 1, 0, 2 => -1
  | 2, 0, 3, 1 | 2, 3, 0, 1 | 3, 0, 2, 1 => 1
  | 0, 2, 3, 1 | 0, 3, 2, 1 | 3, 2, 0, 1 => -1
  | 2, 1, 3, 0 | 3, 1, 2, 0 | 3, 2, 1, 0 => 1
  | 1, 2, 3, 0 | 1, 3, 2, 0 | 2, 3, 1, 0 => -1
  | _, _, _, _ => 0

/-- Trilinear bracket of the $4$-dimensional algebra on `Fin 4 → R`. -/
noncomputable def ex422Bracket (R : Type u) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  trilinearOfIntTable (R := R) ex422Table

/-- Diagonal twisting map `α = diag(1, -1, 1, -1)` on `Fin 4 → R`. -/
def ex422Alpha (R : Type u) [CommRing R] : Module.End R (Fin 4 → R) :=
  diagEnd (fun i ↦ ((![1, -1, 1, -1] : Fin 4 → ℤ) i : R))

private theorem ex422_isBihom3LieBracket (R : Type u) [CommRing R] :
    IsBihom3LieBracket (ex422Bracket R) (ex422Alpha R) 1 := by
  have h1eq : (1 : Module.End R (Fin 4 → R)) =
      diagEnd (fun _ : Fin 4 ↦ ((1 : ℤ) : R)) := by
    simp [diagEnd_one]
  rw [h1eq]
  exact isBihom3LieBracket_trilinearOfIntTable ![1, -1, 1, -1] (fun _ ↦ 1) ex422Table
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide)
    (by decide)

/-- The $4$-dimensional $3$-Bihom-Lie algebra `(Fin 4 → R, ex422Bracket R, diag(1,-1,1,-1), 1)`. -/
noncomputable def ex422Algebra (R : Type u) [CommRing R] : Bihom3LieAlgebra R (Fin 4 → R) :=
  Bihom3LieAlgebra.mk' (ex422Bracket R) (ex422Alpha R) 1 (ex422_isBihom3LieBracket R)

/-- Integer matrix of the first strong abelian complex structure `J₁`. -/
def ex422J1Mat (i j : Fin 4) : ℤ :=
  match i.val, j.val with
  | 0, 2 => -1
  | 1, 3 => 1
  | 2, 0 => 1
  | 3, 1 => -1
  | _, _ => 0

/-- Integer matrix of the second strong abelian complex structure `J₂`. -/
def ex422J2Mat (i j : Fin 4) : ℤ :=
  match i.val, j.val with
  | 0, 2 => -1
  | 1, 3 => -1
  | 2, 0 => 1
  | 3, 1 => 1
  | _, _ => 0

/-- Integer matrix of the third (abelian) complex structure `J₃`. -/
def ex422J3Mat (i j : Fin 4) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 1  | 0, 2 => 1
  | 1, 1 => 1  | 1, 3 => 1
  | 2, 0 => -2 | 2, 2 => -1
  | 3, 1 => -2 | 3, 3 => -1
  | _, _ => 0

/-- Integer matrix of the fourth (abelian) complex structure `J₄`. -/
def ex422J4Mat (i j : Fin 4) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 1 | 0, 2 => -1
  | 1, 1 => -1 | 1, 3 => 2
  | 2, 0 => 2 | 2, 2 => -1
  | 3, 1 => -1 | 3, 3 => 1
  | _, _ => 0

/-- Integer matrix of the fifth (abelian) complex structure `J₅`. -/
def ex422J5Mat (i j : Fin 4) : ℤ :=
  match i.val, j.val with
  | 0, 0 => -1 | 0, 2 => -1
  | 1, 1 => 1  | 1, 3 => 2
  | 2, 0 => 2  | 2, 2 => 1
  | 3, 1 => -1 | 3, 3 => -1
  | _, _ => 0

/-- First complex structure `J₁` on `ex422Algebra R`. -/
def ex422J1 (R : Type u) [CommRing R] : Module.End R (Fin 4 → R) :=
  intMatrixEnd ex422J1Mat

/-- Second complex structure `J₂` on `ex422Algebra R`. -/
def ex422J2 (R : Type u) [CommRing R] : Module.End R (Fin 4 → R) :=
  intMatrixEnd ex422J2Mat

/-- Third complex structure `J₃` on `ex422Algebra R`. -/
def ex422J3 (R : Type u) [CommRing R] : Module.End R (Fin 4 → R) :=
  intMatrixEnd ex422J3Mat

/-- Fourth complex structure `J₄` on `ex422Algebra R`. -/
def ex422J4 (R : Type u) [CommRing R] : Module.End R (Fin 4 → R) :=
  intMatrixEnd ex422J4Mat

/-- Fifth complex structure `J₅` on `ex422Algebra R`. -/
def ex422J5 (R : Type u) [CommRing R] : Module.End R (Fin 4 → R) :=
  intMatrixEnd ex422J5Mat

private theorem ex422_almost_aux {R : Type u} [CommRing R] (M : Fin 4 → Fin 4 → ℤ)
    (hsq : ∀ i j : Fin 4, intMatMul M M i j = -intDiagMat (fun _ : Fin 4 ↦ 1) i j)
    (hcα : ∀ i j : Fin 4,
      intMatMul (intDiagMat ![1, -1, 1, -1]) M i j =
        intMatMul M (intDiagMat ![1, -1, 1, -1]) i j)
    (hcβ : ∀ i j : Fin 4,
      intMatMul (intDiagMat fun _ : Fin 4 ↦ 1) M i j =
        intMatMul M (intDiagMat fun _ : Fin 4 ↦ 1) i j) :
    (ex422Algebra R).IsAlmostComplexStructure (intMatrixEnd (R := R) M) :=
  isAlmostComplexStructure_intMatrixEnd ![1, -1, 1, -1] (fun _ : Fin 4 ↦ 1) M
    rfl (by simp [ex422Algebra, diagEnd_one]) hsq hcα hcβ

/-- `ex422J1 R` is a strong abelian complex structure on `ex422Algebra R`. -/
theorem ex422J1_isStrongAbelianComplexStructure (R : Type u) [CommRing R] :
    (ex422Algebra R).IsStrongAbelianComplexStructure (ex422J1 R) :=
  ⟨ex422_almost_aux ex422J1Mat (by decide) (by decide) (by decide),
    intMatrixEnd_strongAbelianComplex_trilinearOfIntTable ex422J1Mat ex422Table
      fun l ↦ by fin_cases l <;> decide⟩

/-- `ex422J2 R` is a strong abelian complex structure on `ex422Algebra R`. -/
theorem ex422J2_isStrongAbelianComplexStructure (R : Type u) [CommRing R] :
    (ex422Algebra R).IsStrongAbelianComplexStructure (ex422J2 R) :=
  ⟨ex422_almost_aux ex422J2Mat (by decide) (by decide) (by decide),
    intMatrixEnd_strongAbelianComplex_trilinearOfIntTable ex422J2Mat ex422Table
      fun l ↦ by fin_cases l <;> decide⟩

/-- `ex422J3 R` is an abelian complex structure on `ex422Algebra R`. -/
theorem ex422J3_isAbelianComplexStructure (R : Type u) [CommRing R] :
    (ex422Algebra R).IsAbelianComplexStructure (ex422J3 R) :=
  ⟨ex422_almost_aux ex422J3Mat (by decide) (by decide) (by decide),
    intMatrixEnd_abelianComplex_trilinearOfIntTable ex422J3Mat ex422Table
      fun l ↦ by fin_cases l <;> decide⟩

/-- `ex422J4 R` is an abelian complex structure on `ex422Algebra R`. -/
theorem ex422J4_isAbelianComplexStructure (R : Type u) [CommRing R] :
    (ex422Algebra R).IsAbelianComplexStructure (ex422J4 R) :=
  ⟨ex422_almost_aux ex422J4Mat (by decide) (by decide) (by decide),
    intMatrixEnd_abelianComplex_trilinearOfIntTable ex422J4Mat ex422Table
      fun l ↦ by fin_cases l <;> decide⟩

/-- `ex422J5 R` is an abelian complex structure on `ex422Algebra R`. -/
theorem ex422J5_isAbelianComplexStructure (R : Type u) [CommRing R] :
    (ex422Algebra R).IsAbelianComplexStructure (ex422J5 R) :=
  ⟨ex422_almost_aux ex422J5Mat (by decide) (by decide) (by decide),
    intMatrixEnd_abelianComplex_trilinearOfIntTable ex422J5Mat ex422Table
      fun l ↦ by fin_cases l <;> decide⟩

/-- Over a field of characteristic `≠ 2`, `ex422J3 K` is not a strong abelian complex structure,
confirming that `IsAbelianComplexStructure` is strictly weaker than
`IsStrongAbelianComplexStructure`. -/
theorem ex422J3_not_isStrongAbelianComplexStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    ¬ (ex422Algebra K).IsStrongAbelianComplexStructure (ex422J3 K) := by
  intro hS
  have h := congr_fun
    (hS.2 (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)) 3
  have heval :
      (trilinearComp 1 1 1 1 (ex422Bracket K) (Pi.basisFun K (Fin 4) 0)
          (Pi.basisFun K (Fin 4) 1) (Pi.basisFun K (Fin 4) 2) 3 : K) =
        ((-trilinearComp (ex422J3 K) (ex422J3 K) 1 1 (ex422Bracket K) -
          trilinearComp (ex422J3 K) 1 (ex422J3 K) 1 (ex422Bracket K) -
          trilinearComp (ex422J3 K) 1 1 (ex422J3 K) (ex422Bracket K))
          (Pi.basisFun K (Fin 4) 0) (Pi.basisFun K (Fin 4) 1)
          (Pi.basisFun K (Fin 4) 2) 3 : K) := by
    simpa [Pi.basisFun_apply, ex422Algebra] using h
  rw [← intMatrixEnd_id (R := K) (n := 4)] at heval
  simp only [ex422J3, ex422Bracket, LinearMap.sub_apply, LinearMap.neg_apply, Pi.sub_apply,
    Pi.neg_apply, trilinearComp_intMatrixEnd_basisFun] at heval
  have hlhs :
      trilinearIntMatEval (intDiagMat fun _ : Fin 4 ↦ 1) (intDiagMat fun _ : Fin 4 ↦ 1)
        (intDiagMat fun _ : Fin 4 ↦ 1) (intDiagMat fun _ : Fin 4 ↦ 1) ex422Table 0 1 2 3 =
        1 := by decide
  have hrhs1 :
      trilinearIntMatEval ex422J3Mat ex422J3Mat
        (intDiagMat fun _ : Fin 4 ↦ 1) (intDiagMat fun _ : Fin 4 ↦ 1) ex422Table 0 1 2 3 =
        -1 := by decide
  have hrhs2 :
      trilinearIntMatEval ex422J3Mat (intDiagMat fun _ : Fin 4 ↦ 1)
        ex422J3Mat (intDiagMat fun _ : Fin 4 ↦ 1) ex422Table 0 1 2 3 =
        -5 := by decide
  have hrhs3 :
      trilinearIntMatEval ex422J3Mat (intDiagMat fun _ : Fin 4 ↦ 1)
        (intDiagMat fun _ : Fin 4 ↦ 1) ex422J3Mat ex422Table 0 1 2 3 =
        1 := by decide
  rw [hlhs, hrhs1, hrhs2, hrhs3] at heval
  have h4 : (2 : K) * 2 = 0 := by
    have hsub : ((-((-1 : ℤ) : K) - ((-5 : ℤ) : K) - ((1 : ℤ) : K)) - ((1 : ℤ) : K)) = 0 :=
      sub_eq_zero.mpr heval.symm
    convert hsub using 1
    norm_num
  exact mul_self_ne_zero.mpr (two_ne_zero (α := K)) h4

end Example422

/-! ### 3. Counterexample to the Un-Repaired Converse of Proposition 4.23 -/

section Proposition423Counterexample

namespace Bihom3LieAlgebra

variable {W : Type v} [AddCommGroup W] [Module ℂ W]

private theorem isComplexStructure_smul_one {L : Bihom3LieAlgebra ℂ W} (c : ℂ)
    (hc : c * c = -1) :
    L.IsComplexStructure (c • (1 : Module.End ℂ W)) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x y z ↦ ?_⟩
  · ext w; simp [pow_two, smul_smul, hc]
  · ext w; simp
  · ext w; simp
  · have h3 : L.bracket (c • x) (c • y) (c • z) = (-c) • L.bracket x y z := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]; rw [hc, mul_neg, mul_one]
    have h2a : c • L.bracket (c • x) (c • y) z = (-c) • L.bracket x y z := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]; rw [hc, mul_neg, mul_one]
    have h2b : c • L.bracket x (c • y) (c • z) = (-c) • L.bracket x y z := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]; rw [hc, mul_neg, mul_one]
    have h2c : c • L.bracket (c • x) y (c • z) = (-c) • L.bracket x y z := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]; rw [hc, mul_neg, mul_one]
    simp only [LinearMap.smul_apply, one_apply_eq_self]
    rw [h3, h2a, h2b, h2c, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, map_smul, neg_smul, neg_neg]
    module

/-- On any complex $3$-Bihom-Lie algebra `L`, `J = i • 1` is a `ℂ`-linear complex structure. -/
theorem isComplexStructure_I_smul_one (L : Bihom3LieAlgebra ℂ W) :
    L.IsComplexStructure (Complex.I • (1 : Module.End ℂ W)) :=
  isComplexStructure_smul_one Complex.I Complex.I_mul_I

/-- On any complex $3$-Bihom-Lie algebra `L`, `J = (-i) • 1` is a `ℂ`-linear complex structure. -/
theorem isComplexStructure_neg_I_smul_one (L : Bihom3LieAlgebra ℂ W) :
    L.IsComplexStructure ((-Complex.I : ℂ) • (1 : Module.End ℂ W)) :=
  isComplexStructure_smul_one (-Complex.I) (by simp [Complex.I_mul_I])

/-- The identity endomorphism `1` is never a product structure on a $3$-Bihom-Lie algebra. -/
theorem not_isProductStructure_one {K : Type u} {U : Type v} [Field K] [AddCommGroup U]
    [Module K U] (L : Bihom3LieAlgebra K U) :
    ¬ L.IsProductStructure (1 : Module.End K U) :=
  fun h ↦ h.1.2.1 rfl

/-- Negation `-1` is never a product structure on a $3$-Bihom-Lie algebra. -/
theorem not_isProductStructure_neg_one {K : Type u} {U : Type v} [Field K] [AddCommGroup U]
    [Module K U] (L : Bihom3LieAlgebra K U) :
    ¬ L.IsProductStructure (-1 : Module.End K U) :=
  fun h ↦ h.1.2.2.1 rfl

end Bihom3LieAlgebra

/-- The $4$-dimensional algebra `ex422Algebra K` is non-abelian over any field `K`. -/
theorem ex422Algebra_not_isAbelian {K : Type u} [Field K] :
    ¬ (ex422Algebra K).IsAbelian := by
  intro hab
  have h := congr_fun (hab (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)) 3
  have hval : ex422Table 0 1 2 3 = 1 := rfl
  simp only [ex422Algebra, Bihom3LieAlgebra.bracket_mk', ex422Bracket,
    trilinearOfIntTable_single, hval, Pi.zero_apply, Int.cast_one] at h
  exact one_ne_zero h

/-- Concrete counterexample on the non-abelian $4$-dimensional complex $3$-Bihom-Lie algebra
`ex422Algebra ℂ`: `E = 1` satisfies `(ex422Algebra ℂ).IsComplexStructure (Complex.I • E)` while
`¬ (ex422Algebra ℂ).IsProductStructure E`. -/
theorem prop423_counterexample_ex422 :
    (ex422Algebra ℂ).IsComplexStructure (Complex.I • (1 : Module.End ℂ (Fin 4 → ℂ))) ∧
      ¬ (ex422Algebra ℂ).IsProductStructure (1 : Module.End ℂ (Fin 4 → ℂ)) :=
  ⟨(ex422Algebra ℂ).isComplexStructure_I_smul_one,
    (ex422Algebra ℂ).not_isProductStructure_one⟩

end Proposition423Counterexample

/-! ### 4. Product and Complex Product Structures (Section 4.6, Example 4.27) -/

section Example427

/-- First diagonal involution `E₁ = diag(1, 1, -1, -1)` on `Fin 4 → K`. -/
def ex427E1 (K : Type u) [Field K] : Module.End K (Fin 4 → K) :=
  diagEnd (fun i ↦ ((![1, 1, -1, -1] : Fin 4 → ℤ) i : K))

/-- Second diagonal involution `E₂ = diag(1, -1, 1, -1)` on `Fin 4 → K`. -/
def ex427E2 (K : Type u) [Field K] : Module.End K (Fin 4 → K) :=
  diagEnd (fun i ↦ ((![1, -1, 1, -1] : Fin 4 → ℤ) i : K))

/-- Third diagonal involution `E₃ = diag(1, -1, -1, 1)` on `Fin 4 → K`. -/
def ex427E3 (K : Type u) [Field K] : Module.End K (Fin 4 → K) :=
  diagEnd (fun i ↦ ((![1, -1, -1, 1] : Fin 4 → ℤ) i : K))

private theorem ex427_almostProduct_aux {K : Type u} [Field K] [NeZero (2 : K)]
    (d : Fin 4 → ℤ) (hsq : ∀ i : Fin 4, d i * d i = 1)
    {i₁ i₂ : Fin 4} (hd₁ : d i₁ = -1) (hd₂ : d i₂ = 1) :
    (ex422Algebra K).IsAlmostProductStructure (diagEnd (fun i ↦ (d i : K))) :=
  ⟨diagEnd_sq_eq_one fun i ↦ by
      have hi := congrArg (fun z : ℤ ↦ (z : K)) (hsq i)
      simpa using hi,
    diagEnd_ne_one_of i₁ (by simp [hd₁, neg_one_ne_one_field]),
    diagEnd_ne_neg_one_of i₂ (by simp [hd₂, one_ne_neg_one_field]),
    by simp only [ex422Algebra, Bihom3LieAlgebra.alpha_mk', ex422Alpha]; exact diagEnd_comm _ _,
    by ext x i; simp [ex422Algebra]⟩

/-- `ex427E1 K` is a perfect product structure on `ex422Algebra K`. -/
theorem ex427E1_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex422Algebra K).IsPerfectProductStructure (ex427E1 K) :=
  ⟨ex427_almostProduct_aux ![1, 1, -1, -1] (by decide) (i₁ := 2) rfl (i₂ := 0) rfl,
    diagEnd_bracket_comm_trilinearOfIntTable ![1, 1, -1, -1] ex422Table
      fun i ↦ by fin_cases i <;> decide⟩

/-- `ex427E1 K` is an abelian product structure on `ex422Algebra K`. -/
theorem ex427E1_isAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex422Algebra K).IsAbelianProductStructure (ex427E1 K) :=
  ⟨ex427E1_isPerfectProductStructure.1,
    diagEnd_abelian_trilinearOfIntTable ![1, 1, -1, -1] ex422Table
      fun i ↦ by fin_cases i <;> decide⟩

/-- `ex427E2 K` is a perfect product structure on `ex422Algebra K`. -/
theorem ex427E2_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex422Algebra K).IsPerfectProductStructure (ex427E2 K) :=
  ⟨ex427_almostProduct_aux ![1, -1, 1, -1] (by decide) (i₁ := 1) rfl (i₂ := 0) rfl,
    diagEnd_bracket_comm_trilinearOfIntTable ![1, -1, 1, -1] ex422Table
      fun i ↦ by fin_cases i <;> decide⟩

/-- `ex427E2 K` is an abelian product structure on `ex422Algebra K`. -/
theorem ex427E2_isAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex422Algebra K).IsAbelianProductStructure (ex427E2 K) :=
  ⟨ex427E2_isPerfectProductStructure.1,
    diagEnd_abelian_trilinearOfIntTable ![1, -1, 1, -1] ex422Table
      fun i ↦ by fin_cases i <;> decide⟩

/-- `ex427E3 K` is a perfect product structure on `ex422Algebra K`. -/
theorem ex427E3_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex422Algebra K).IsPerfectProductStructure (ex427E3 K) :=
  ⟨ex427_almostProduct_aux ![1, -1, -1, 1] (by decide) (i₁ := 1) rfl (i₂ := 0) rfl,
    diagEnd_bracket_comm_trilinearOfIntTable ![1, -1, -1, 1] ex422Table
      fun i ↦ by fin_cases i <;> decide⟩

/-- `ex427E3 K` is an abelian product structure on `ex422Algebra K`. -/
theorem ex427E3_isAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex422Algebra K).IsAbelianProductStructure (ex427E3 K) :=
  ⟨ex427E3_isPerfectProductStructure.1,
    diagEnd_abelian_trilinearOfIntTable ![1, -1, -1, 1] ex422Table
      fun i ↦ by fin_cases i <;> decide⟩

/-- `(ex422J1 K, ex427E1 K)` is a complex product structure on `ex422Algebra K` (in particular for
`K = ℝ`). -/
theorem ex427_J1_E1_isComplexProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex422Algebra K).IsComplexProductStructure (ex422J1 K) (ex427E1 K) :=
  ⟨(ex422J1_isStrongAbelianComplexStructure K).isComplexStructure,
    ex427E1_isPerfectProductStructure.isProductStructure,
    anticomm_intMatrixEnd_diagEnd ex422J1Mat ![1, 1, -1, -1] (by decide)⟩

/-- `(ex422J2 K, ex427E1 K)` is a complex product structure on `ex422Algebra K` (in particular for
`K = ℝ`). -/
theorem ex427_J2_E1_isComplexProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex422Algebra K).IsComplexProductStructure (ex422J2 K) (ex427E1 K) :=
  ⟨(ex422J2_isStrongAbelianComplexStructure K).isComplexStructure,
    ex427E1_isPerfectProductStructure.isProductStructure,
    anticomm_intMatrixEnd_diagEnd ex422J2Mat ![1, 1, -1, -1] (by decide)⟩

/-- `(ex422J1 K, ex427E3 K)` is a complex product structure on `ex422Algebra K` (in particular for
`K = ℝ`). -/
theorem ex427_J1_E3_isComplexProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex422Algebra K).IsComplexProductStructure (ex422J1 K) (ex427E3 K) :=
  ⟨(ex422J1_isStrongAbelianComplexStructure K).isComplexStructure,
    ex427E3_isPerfectProductStructure.isProductStructure,
    anticomm_intMatrixEnd_diagEnd ex422J1Mat ![1, -1, -1, 1] (by decide)⟩

/-- `(ex422J2 K, ex427E3 K)` is a complex product structure on `ex422Algebra K` (in particular for
`K = ℝ`). -/
theorem ex427_J2_E3_isComplexProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex422Algebra K).IsComplexProductStructure (ex422J2 K) (ex427E3 K) :=
  ⟨(ex422J2_isStrongAbelianComplexStructure K).isComplexStructure,
    ex427E3_isPerfectProductStructure.isProductStructure,
    anticomm_intMatrixEnd_diagEnd ex422J2Mat ![1, -1, -1, 1] (by decide)⟩

end Example427

end Papers.arxiv_2101_01113
