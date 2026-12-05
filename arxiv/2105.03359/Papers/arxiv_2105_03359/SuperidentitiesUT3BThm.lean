module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03359.SuperidentitiesUT3BSpan
public import Papers.arxiv_2105_03359.SuperidentitiesUT2
public import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Papers.arxiv_2105_03359.FieldIdentities

/-!
# $T_2$-Basis and Quotient Basis for $UT_3$ with Grading $(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$

This module completes the formalization of Section 4 of Quispe Urure and Gouveia
(`arXiv:2105.03359v1`) for $UT_3(F)$ equipped with the elementary $\mathbb{Z}_2$-grading
$(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$ over a finite field $F$, under standard Lean axioms:

1. **Graded subalgebra embedding of $UT_2$ into $(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$**:
   `ut3BGoodSubalgebra`, `ut3BGoodNonUnitalAlgEquiv`, `ut3BGoodEquivUt2`, and
   `superId_ut3B_le_superId_ut2`.
2. **Linear independence, $T_2$-basis theorem, and quotient `Module.Basis`**:
   `UT3BParam`, `ut3BParamPoly`, `range_ut3BParamPoly`,
   `linearIndependent_ut3BParamPoly_mod_superId`, `linearIndependent_ut3BBasisSet_mod_superId`,
   `superId_ut3B_eq_idealQ`, `isT2Basis_ut3B`, and `ut3BQuotBasis`.
3. **Concrete finite-field witnesses over `ZMod 2` and `ZMod 3`**:
   `ut3B_superId_witness_zmod2` and `ut3B_superId_witness_zmod3`.

## Main declarations

- `Papers.arxiv_2105_03359.ut3BGoodSubalgebra`, `Papers.arxiv_2105_03359.ut3BGoodEquivUt2`,
  `Papers.arxiv_2105_03359.superId_ut3B_le_superId_ut2`
- `Papers.arxiv_2105_03359.UT3BParam`, `Papers.arxiv_2105_03359.ut3BParamPoly`,
  `Papers.arxiv_2105_03359.linearIndependent_ut3BBasisSet_mod_superId`,
  `Papers.arxiv_2105_03359.superId_ut3B_eq_idealQ`,
  `Papers.arxiv_2105_03359.isT2Basis_ut3B`, `Papers.arxiv_2105_03359.ut3BQuotBasis`
- `Papers.arxiv_2105_03359.ut3B_superId_witness_zmod2`,
  `Papers.arxiv_2105_03359.ut3B_superId_witness_zmod3`

## Source correspondence

- Section 4, Theorem 4.6 (`artigoversaofinalarkiv.tex`, lines 829–911), building on
  `Papers.arxiv_2105_03359.SuperidentitiesUT3B`,
  `Papers.arxiv_2105_03359.SuperidentitiesUT3BRed`, and
  `Papers.arxiv_2105_03359.SuperidentitiesUT3BSpan`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2105_03359

/-! ### 1. Graded subalgebra embedding of $UT_2$ into $(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$ -/

section SubalgebraComparisonB

private theorem mem_ut3BGoodSubmodule_iff {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ (Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl} ⊔
        Submodule.span F {elemMat F 0 1 (by decide)} : Submodule F (UT 3 F)) ↔
      ∃ a b u : F,
        A = a • elemMat F 0 0 le_rfl + b • elemMat F 1 1 le_rfl +
          u • elemMat F 0 1 (by decide) := by
  rw [Submodule.mem_sup]
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_, fun ⟨a, b, u, h⟩ ↦ ?_⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a, b, u, hxy.symm⟩
  · exact ⟨a • elemMat F 0 0 le_rfl + b • elemMat F 1 1 le_rfl,
      Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩,
      u • elemMat F 0 1 (by decide),
      Submodule.mem_span_singleton.mpr ⟨u, rfl⟩, h.symm⟩

/-- Non-unital subalgebra $\mathcal{D} = \mathrm{span}_F\{e_{00}, e_{11}\} \oplus
\mathrm{span}_F\{e_{01}\}$ of `UT 3 F` (`{e_{11}, e_{22}}` and `{e_{12}}` in 1-indexed
matrix units). -/
def ut3BGoodSubalgebra (F : Type*) [CommRing F] : NonUnitalSubalgebra F (UT 3 F) where
  __ := Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl} ⊔
    Submodule.span F {elemMat F 0 1 (by decide)}
  mul_mem' {x y} hx hy := by
    obtain ⟨a₁, b₁, u₁, rfl⟩ := mem_ut3BGoodSubmodule_iff.mp hx
    obtain ⟨a₂, b₂, u₂, rfl⟩ := mem_ut3BGoodSubmodule_iff.mp hy
    refine mem_ut3BGoodSubmodule_iff.mpr ⟨a₁ * a₂, b₁ * b₂, a₁ * u₂ + u₁ * b₂, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.single]

/-- Underlying submodule formula for `ut3BGoodSubalgebra`. -/
theorem ut3BGoodSubalgebra_def (F : Type*) [CommRing F] :
    (ut3BGoodSubalgebra F).toSubmodule =
      Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 1 1 le_rfl} ⊔
        Submodule.span F {elemMat F 0 1 (by decide)} := rfl

/-- `ut3BGoodSubalgebra F` is an induced graded subalgebra of `(UT 3 F, ut3GradingB F)`. -/
theorem isInducedSuperSubalgebra_ut3BGoodSubalgebra (F : Type*) [CommRing F] :
    IsInducedSuperSubalgebra F (ut3GradingB F) (ut3BGoodSubalgebra F) := by
  intro A hA
  change A ∈ (ut3BGoodSubalgebra F).toSubmodule at hA
  rw [ut3BGoodSubalgebra_def] at hA
  obtain ⟨a, b, u, rfl⟩ := mem_ut3BGoodSubmodule_iff.mp hA
  refine ⟨a • elemMat F 0 0 le_rfl + b • elemMat F 1 1 le_rfl, ?_,
    mem_ut3GradingB_zero_iff.mpr ⟨a, b, 0, 0, by simp⟩,
    u • elemMat F 0 1 (by decide), ?_,
    mem_ut3GradingB_one_iff.mpr ⟨u, 0, by simp⟩, rfl⟩
  · change _ ∈ (ut3BGoodSubalgebra F).toSubmodule
    rw [ut3BGoodSubalgebra_def]
    exact mem_ut3BGoodSubmodule_iff.mpr ⟨a, b, 0, by simp⟩
  · change _ ∈ (ut3BGoodSubalgebra F).toSubmodule
    rw [ut3BGoodSubalgebra_def]
    exact mem_ut3BGoodSubmodule_iff.mpr ⟨0, 0, u, by simp⟩

/-- Explicit non-unital `F`-algebra equivalence between `ut3BGoodSubalgebra F` and `UT 2 F`. -/
def ut3BGoodNonUnitalAlgEquiv (F : Type*) [CommRing F] :
    ut3BGoodSubalgebra F ≃ₙₐ[F] UT 2 F where
  toFun X :=
    ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 0 • elemMat F 0 0 le_rfl +
      ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 1 1 • elemMat F 1 1 le_rfl +
      ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 1 • elemMat F 0 1 (by decide)
  invFun M :=
    ⟨(M : Matrix (Fin 2) (Fin 2) F) 0 0 • elemMat F 0 0 le_rfl +
        (M : Matrix (Fin 2) (Fin 2) F) 1 1 • elemMat F 1 1 le_rfl +
        (M : Matrix (Fin 2) (Fin 2) F) 0 1 • elemMat F 0 1 (by decide), by
      change _ ∈ (ut3BGoodSubalgebra F).toSubmodule
      rw [ut3BGoodSubalgebra_def]
      exact mem_ut3BGoodSubmodule_iff.mpr ⟨_, _, _, rfl⟩⟩
  left_inv X := by
    have hX : (X : UT 3 F) ∈ (ut3BGoodSubalgebra F).toSubmodule := X.2
    rw [ut3BGoodSubalgebra_def] at hX
    obtain ⟨a, b, u, hX_eq⟩ := mem_ut3BGoodSubmodule_iff.mp hX
    apply Subtype.ext
    dsimp only
    rw [hX_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  right_inv M := by
    have hM : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
      (mem_UT_iff.mp M.2) (by decide : (0 : Fin 2) < 1)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single, hM]
  map_mul' X Y := by
    have hX : (X : UT 3 F) ∈ (ut3BGoodSubalgebra F).toSubmodule := X.2
    have hY : (Y : UT 3 F) ∈ (ut3BGoodSubalgebra F).toSubmodule := Y.2
    rw [ut3BGoodSubalgebra_def] at hX hY
    obtain ⟨a₁, b₁, u₁, hX_eq⟩ := mem_ut3BGoodSubmodule_iff.mp hX
    obtain ⟨a₂, b₂, u₂, hY_eq⟩ := mem_ut3BGoodSubmodule_iff.mp hY
    have hXY : ((X * Y : ut3BGoodSubalgebra F) : UT 3 F) = (X : UT 3 F) * (Y : UT 3 F) := rfl
    rw [hXY, hX_eq, hY_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.single]
  map_add' X Y := by
    have hXY : ((X + Y : ut3BGoodSubalgebra F) : UT 3 F) = (X : UT 3 F) + (Y : UT 3 F) := rfl
    rw [hXY]; simp only [Subalgebra.coe_add, Matrix.add_apply, add_smul]; abel
  map_smul' r X := by
    have hrX : ((r • X : ut3BGoodSubalgebra F) : UT 3 F) = r • (X : UT 3 F) := rfl
    rw [hrX]
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, ← smul_smul, smul_add]

/-- Action of `ut3BGoodNonUnitalAlgEquiv F` on `X : ut3BGoodSubalgebra F`. -/
@[simp, grind =]
theorem ut3BGoodNonUnitalAlgEquiv_apply {F : Type*} [CommRing F] (X : ut3BGoodSubalgebra F) :
    ut3BGoodNonUnitalAlgEquiv F X =
      ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 0 • elemMat F 0 0 le_rfl +
        ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 1 1 • elemMat F 1 1 le_rfl +
        ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 1 • elemMat F 0 1 (by decide) := rfl

/-- Explicit $\mathbb{Z}_2$-graded algebra isomorphism between `ut3BGoodSubalgebra F` (equipped
with `inducedGrading (ut3GradingB F) (ut3BGoodSubalgebra F)`) and `(UT 2 F, ut2Grading F)`. -/
def ut3BGoodEquivUt2 (F : Type*) [CommRing F] :
    SuperAlgEquiv F (inducedGrading (ut3GradingB F) (ut3BGoodSubalgebra F)) (ut2Grading F) :=
  SuperAlgEquiv.ofIsSuperGrading
    (isSuperGrading_inducedGrading (isSuperGrading_ut3GradingB F)
      (isInducedSuperSubalgebra_ut3BGoodSubalgebra F))
    (isSuperGrading_ut2Grading F)
    (ut3BGoodNonUnitalAlgEquiv F)
    (fun i {X} hX ↦ by
      fin_cases i
      · change ut3BGoodNonUnitalAlgEquiv F X ∈ ut2Grading F 0
        have hX0 : (X : UT 3 F) ∈ ut3GradingB F 0 := hX
        obtain ⟨_, _, _, _, hM⟩ := mem_ut3GradingB_zero_iff.mp hX0
        have h01 : ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 1 = 0 := by
          rw [hM]; simp [Matrix.single]
        refine mem_ut2Grading_zero_iff.mpr ⟨((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 0,
          ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 1 1, ?_⟩
        rw [ut3BGoodNonUnitalAlgEquiv_apply, h01, zero_smul, add_zero]
      · change ut3BGoodNonUnitalAlgEquiv F X ∈ ut2Grading F 1
        have hX1 : (X : UT 3 F) ∈ ut3GradingB F 1 := hX
        obtain ⟨_, _, hM⟩ := mem_ut3GradingB_one_iff.mp hX1
        have h00 : ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 := by
          rw [hM]; simp [Matrix.single]
        have h11 : ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 1 1 = 0 := by
          rw [hM]; simp [Matrix.single]
        refine mem_ut2Grading_one_iff.mpr ⟨((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 1, ?_⟩
        rw [ut3BGoodNonUnitalAlgEquiv_apply, h00, h11, zero_smul, zero_smul, zero_add, zero_add])

/-- Every polynomial superidentity of `(UT 3 F, ut3GradingB F)` is also a polynomial superidentity
of `(UT 2 F, ut2Grading F)`. -/
theorem superId_ut3B_le_superId_ut2 (F : Type*) [CommRing F] :
    superId F (ut3GradingB F) ≤ superId F (ut2Grading F) := by
  let incl : ut3BGoodSubalgebra F →ₙₐ[F] UT 3 F :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← (ut3BGoodEquivUt2 F).superId_eq]
  exact superId_le_of_injective incl
    (isSuperHom_inclusion (ut3GradingB F) (ut3BGoodSubalgebra F)) Subtype.val_injective

end SubalgebraComparisonB

/-! ### 2. Linear independence, $T_2$-basis theorem, and quotient `Module.Basis` -/

section LinearIndependenceAndBasisB

/-- Duplicate-free index type parameterizing `ut3BBasisSet F`. -/
abbrev UT3BParam (F : Type*) [Field F] [Fintype F] : Type :=
  UT2OrdinaryParam F ⊕
    (({e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F} × ℕ ×
        {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) ⊕
      ({e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F} × ℕ × ℕ ×
        {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F} ×
        {t : ℕ →₀ ℕ // ∀ i, t i < Fintype.card F}))

/-- Canonical evaluation map from `UT3BParam F` onto `ut3BBasisSet F`. -/
noncomputable def ut3BParamPoly (F : Type*) [Field F] [Fintype F] :
    UT3BParam F → NonUnitalFreeAlgebra F SuperVar
  | .inl x => embedY F (ut2OrdinaryOfParam F x)
  | .inr (.inl y) => ut2SuperParamPoly F (.inr y)
  | .inr (.inr (r, j, k, s, t)) =>
      fromFreeAlgebra
        (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
          (optFactor (zYIterComm F j
              ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) 1 *
            optFactor (zYIterComm F k
              ((t.1.support.sort (· ≤ ·)).zip ((t.1.support.sort (· ≤ ·)).map t.1))) 1))

/-- Definitional formula for `ut3BParamPoly`. -/
theorem ut3BParamPoly_def (F : Type*) [Field F] [Fintype F] (p : UT3BParam F) :
    ut3BParamPoly F p = match p with
      | .inl x => embedY F (ut2OrdinaryOfParam F x)
      | .inr (.inl y) => ut2SuperParamPoly F (.inr y)
      | .inr (.inr (r, j, k, s, t)) =>
          fromFreeAlgebra
            (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
              (optFactor (zYIterComm F j
                  ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) 1 *
                optFactor (zYIterComm F k
                  ((t.1.support.sort (· ≤ ·)).zip ((t.1.support.sort (· ≤ ·)).map t.1))) 1)) := rfl

@[simp, grind =]
theorem ut3BParamPoly_inl (F : Type*) [Field F] [Fintype F] (x : UT2OrdinaryParam F) :
    ut3BParamPoly F (.inl x) = embedY F (ut2OrdinaryOfParam F x) := rfl

@[simp, grind =]
theorem ut3BParamPoly_inr_inl (F : Type*) [Field F] [Fintype F]
    (y : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F} × ℕ ×
      {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) :
    ut3BParamPoly F (.inr (.inl y)) = ut2SuperParamPoly F (.inr y) := rfl

@[simp, grind =]
theorem ut3BParamPoly_inr_inr (F : Type*) [Field F] [Fintype F]
    (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (j k : ℕ)
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F})
    (t : {t : ℕ →₀ ℕ // ∀ i, t i < Fintype.card F}) :
    ut3BParamPoly F (.inr (.inr (r, j, k, s, t))) =
      fromFreeAlgebra
        (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
          (optFactor (zYIterComm F j
              ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) 1 *
            optFactor (zYIterComm F k
              ((t.1.support.sort (· ≤ ·)).zip ((t.1.support.sort (· ≤ ·)).map t.1))) 1)) := rfl

private theorem fromFreeAlgebra_mul_optFactor_one_one' {F : Type*} [CommRing F]
    (A : FreeAlgebra F SuperVar) (z₁ z₂ : NonUnitalFreeAlgebra F SuperVar) :
    fromFreeAlgebra (A * (optFactor z₁ 1 * optFactor z₂ 1)) =
      fromFreeAlgebra (A * optFactor z₁ 1) * z₂ := by
  apply toFreeAlgebra_injective
  have hw1 : FreeAlgebra.wordCoeff (A * optFactor z₁ 1) 1 = 0 := by
    rw [optFactor_one, wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, mul_zero]
  have hw2 : FreeAlgebra.wordCoeff (A * (optFactor z₁ 1 * optFactor z₂ 1)) 1 = 0 := by
    rw [← mul_assoc, wordCoeff_mul_one, hw1, zero_mul]
  rw [toFreeAlgebra_fromFreeAlgebra hw2, map_mul, toFreeAlgebra_fromFreeAlgebra hw1,
    optFactor_one, optFactor_one, mul_assoc]

private theorem fromFreeAlgebra_yPrefix_mul_odd_mem_one' {F : Type*} [CommRing F]
    (r : List ℕ) {z : NonUnitalFreeAlgebra F SuperVar} (hz : z ∈ freeSuperGrading F 1) :
    fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor z 1) ∈ freeSuperGrading F 1 := by
  have hFG := isSuperGrading_freeSuperGrading F
  rcases Nat.eq_zero_or_pos r.sum with hr0 | hr_pos
  · have hpref1 : yPrefixPoly F SuperVar.y r = 1 := by
      rw [yPrefixPoly_def]
      have h0 : ∀ e ∈ r, e = 0 := fun e he ↦ by have := List.le_sum_of_mem he; omega
      refine List.prod_eq_one fun x hx ↦ ?_
      obtain ⟨⟨e, i⟩, hei, rfl⟩ := List.mem_map.mp hx
      have he_mem : e ∈ r := by
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hei
        have hidx' : idx < r.length := by simpa using hidx
        have := congrArg Prod.fst hget
        simp only [List.getElem_zipIdx] at this; rw [← this]; exact List.getElem_mem hidx'
      dsimp only
      rw [h0 e he_mem, pow_zero]
    rw [hpref1, one_mul, optFactor_one, fromFreeAlgebra_toFreeAlgebra]
    exact hz
  · have hwy0 : FreeAlgebra.wordCoeff (yPrefixPoly F SuperVar.y r) 1 = 0 := by
      simpa using wordCoeff_one_eq_zero_of_sum_pos SuperVar.y r
        (0 : NonUnitalFreeAlgebra F SuperVar) 0 (by omega)
    have hwid0 : FreeAlgebra.wordCoeff (yPrefixPoly F id r) 1 = 0 := by
      simpa using wordCoeff_one_eq_zero_of_sum_pos id r (0 : NonUnitalFreeAlgebra F ℕ) 0
        (by omega)
    have hw_prod : FreeAlgebra.wordCoeff (yPrefixPoly F SuperVar.y r * optFactor z 1) 1 = 0 := by
      rw [wordCoeff_mul_one, hwy0, zero_mul]
    have hmul : fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor z 1) =
        embedY F (fromFreeAlgebra (yPrefixPoly F id r)) * z := by
      apply toFreeAlgebra_injective
      have hliftY : FreeAlgebra.lift F (FreeAlgebra.ι F ∘ SuperVar.y) (yPrefixPoly F id r) =
          yPrefixPoly F SuperVar.y r := by
        rw [yPrefixPoly_def, yPrefixPoly_def, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun ⟨e, i⟩ _ ↦ ?_
        simp [FreeAlgebra.lift_ι_apply]
      have hembed : toFreeAlgebra (embedY F (fromFreeAlgebra (yPrefixPoly F id r))) =
          FreeAlgebra.lift F (FreeAlgebra.ι F ∘ SuperVar.y) (yPrefixPoly F id r) := by
        rw [toFreeAlgebra_def, embedY_def, NonUnitalFreeAlgebra.eval_rename_apply]
        have hl := lift_toFreeAlgebra (FreeAlgebra.ι F ∘ SuperVar.y)
          (fromFreeAlgebra (yPrefixPoly F id r))
        rw [toFreeAlgebra_fromFreeAlgebra hwid0] at hl
        exact hl.symm
      rw [toFreeAlgebra_fromFreeAlgebra hw_prod, map_mul, optFactor_one, hembed, hliftY]
    rw [hmul]
    simpa using hFG.mul_mem (embedY_mem_freeSuperGrading_zero F _) hz

private theorem zYIterComm_sort_eq_range (F : Type*) [CommRing F] (j : ℕ) (s : ℕ →₀ ℕ) :
    zYIterComm F j ((s.support.sort (· ≤ ·)).zip ((s.support.sort (· ≤ ·)).map s)) =
      zYIterComm F j
        ((List.range (s.support.sup id + 1)).zip ((List.range (s.support.sup id + 1)).map s)) := by
  classical
  have hzip_map : ∀ l : List ℕ,
      (l.zip (l.map s)).map (fun p ↦ (NonUnitalFreeAlgebra.of (R := F) (SuperVar.y p.1), p.2)) =
        l.map (fun i ↦ (NonUnitalFreeAlgebra.of (R := F) (SuperVar.y i), s i)) := by
    intro l; induction l with
    | nil => rfl
    | cons i tl ih => simp [ih]
  have hfilter_seq : ∀ (l : List ℕ) (u : NonUnitalFreeAlgebra F SuperVar),
      iterCommutatorSeq u
          ((l.filter (· ∈ s.support)).map fun i ↦
            (NonUnitalFreeAlgebra.of (R := F) (SuperVar.y i), s i)) =
        iterCommutatorSeq u
          (l.map fun i ↦ (NonUnitalFreeAlgebra.of (R := F) (SuperVar.y i), s i)) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons i tl ih =>
      intro u
      by_cases hi : i ∈ s.support
      · rw [List.filter_cons_of_pos (by simpa using hi), List.map_cons, List.map_cons,
          iterCommutatorSeq_cons, iterCommutatorSeq_cons, ih]
      · have hs0 : s i = 0 := Finsupp.notMem_support_iff.mp hi
        rw [List.filter_cons_of_neg (by simpa using hi), List.map_cons,
          iterCommutatorSeq_cons, hs0, iterCommutator_zero, ih]
  have hsort_eq : (List.range (s.support.sup id + 1)).filter (· ∈ s.support) =
      s.support.sort (· ≤ ·) := by
    refine List.Perm.eq_of_pairwise (fun a _ b _ hab hba ↦ le_antisymm hab hba)
      ((List.pairwise_lt_range.filter _).imp fun h ↦ h.le)
      (Finset.pairwise_sort s.support (· ≤ ·)) ?_
    refine (List.perm_ext_iff_of_nodup
      (List.nodup_range.filter _) (Finset.sort_nodup s.support (· ≤ ·))).mpr fun i ↦ ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_sort]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) h), h⟩⟩
  rw [zYIterComm_def, zYIterComm_def, hzip_map, hzip_map, ← hsort_eq, hfilter_seq]

private theorem exists_ut2SuperParam_inr_of_yPrefix_zYIter {F : Type*} [Field F] [Fintype F]
    (r : List ℕ) (j : ℕ) (js ss : List ℕ) (hlen : js.length = ss.length)
    (hsort : js.Pairwise (· < ·)) (hr_lt : ∀ e ∈ r, e < Fintype.card F)
    (hs_lt : ∀ s ∈ ss, s < Fintype.card F) :
    ∃ (er : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (j' : ℕ)
      (es : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}),
      ut2SuperParamPoly F (.inr (er, j', es)) =
        fromFreeAlgebra
          (yPrefixPoly F SuperVar.y r * optFactor (zIterCommPoly F j js ss) 1) := by
  let g := fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor (zIterCommPoly F j js ss) 1)
  have hg_mem : g ∈ Set.range (ut2SuperParamPoly F) := by
    rw [range_ut2SuperParamPoly]
    exact ⟨r, j, js, ss, 1, hlen, List.sortedLT_iff_pairwise.mpr hsort, hr_lt, hs_lt,
      Or.inr rfl, by omega, rfl⟩
  obtain ⟨param, hparam⟩ := hg_mem
  have hg_odd : g ∈ freeSuperGrading F 1 :=
    fromFreeAlgebra_yPrefix_mul_odd_mem_one' r (zIterCommPoly_mem_freeSuperGrading_one F j js ss)
  cases param with
  | inl e =>
    exfalso
    have hg_even : g ∈ freeSuperGrading F 0 := by
      rw [← hparam, ut2SuperParamPoly_inl]
      exact embedY_mem_freeSuperGrading_zero F _
    have hg0 : g = 0 :=
      Submodule.disjoint_def.mp (isSuperGrading_freeSuperGrading F).disjoint g hg_even hg_odd
    refine (linearIndependent_ut2SuperParamPoly_mod_superId F).ne_zero (.inl e) ?_
    change (superId F (ut2Grading F)).mkQ (ut2SuperParamPoly F (.inl e)) = 0
    rw [hparam, hg0, map_zero]
  | inr y =>
    rcases y with ⟨er, j', es⟩
    exact ⟨er, j', es, hparam⟩

private theorem exists_finsupp_zYIterComm {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (ts : List ℕ) (hts_lt : ∀ t ∈ ts, t < Fintype.card F) :
    ∃ et : {t : ℕ →₀ ℕ // ∀ i, t i < Fintype.card F},
      zYIterComm F k ((et.1.support.sort (· ≤ ·)).zip ((et.1.support.sort (· ≤ ·)).map et.1)) =
        zYIterComm F k ((List.range ts.length).zip ts) := by
  let t0 : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range ts.length)
    (fun i ↦ if hi : i < ts.length then ts[i] else 0)
    (fun i hi ↦ by
      split_ifs at hi with h
      · exact Finset.mem_range.mpr h
      · exact absurd rfl hi)
  have ht0_apply : ∀ i, t0 i = if hi : i < ts.length then ts[i] else 0 := fun i ↦ by
    simp [t0]
  have ht0_lt : ∀ i, t0 i < Fintype.card F := fun i ↦ by
    rw [ht0_apply]; split_ifs with hi
    · exact hts_lt _ (List.getElem_mem hi)
    · exact Fintype.card_pos
  refine ⟨⟨t0, ht0_lt⟩, ?_⟩
  rw [zYIterComm_sort_eq_range]
  have hsub : ∀ N : ℕ, ts.length ≤ N →
      zYIterComm F k ((List.range N).zip ((List.range N).map t0)) =
        zYIterComm F k ((List.range ts.length).zip ts) := by
    intro N hN
    induction N with
    | zero =>
      have hlen0 : ts.length = 0 := by omega
      simp [hlen0]
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hN with hlen_eq | hlt
      · rw [← hlen_eq]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
        have hi : i < ts.length := by simpa using hi1
        simp [ht0_apply, hi]
      · have hn_ge : ts.length ≤ n := Nat.lt_succ_iff.mp hlt
        have hrng : List.range (n + 1) = List.range n ++ [n] := List.range_succ
        have hmap_snoc : (List.range (n + 1)).map t0 = (List.range n).map t0 ++ [0] := by
          rw [hrng, List.map_append]; simp [ht0_apply, show ¬ n < ts.length by omega]
        have hlen_eq : (List.range n).length = ((List.range n).map t0).length := by simp
        rw [hmap_snoc, hrng, List.zip_append hlen_eq, List.zip_cons_cons, List.zip_nil_right,
          zYIterComm_snoc, iterCommutator_zero, ih hn_ge]
  have hsup : t0.support.sup id ≤ ts.length := Finset.sup_le fun i hi ↦ by
    have hmem : i ∈ Finset.range ts.length := Finsupp.support_onFinset_subset hi
    exact Nat.le_of_lt (Finset.mem_range.mp hmem)
  have htrim : ∀ M : ℕ, t0.support.sup id + 1 ≤ M →
      zYIterComm F k ((List.range M).zip ((List.range M).map t0)) =
        zYIterComm F k ((List.range (t0.support.sup id + 1)).zip
          ((List.range (t0.support.sup id + 1)).map t0)) := by
    intro M hM
    induction M with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hM with hEq | hlt
      · rw [← hEq]
      · have hn_ge : t0.support.sup id + 1 ≤ n := Nat.lt_succ_iff.mp hlt
        have hn_not : n ∉ t0.support := fun hmem ↦ by
          have := Finset.le_sup (f := id) hmem; rw [id_eq] at this; omega
        have ht0_n : t0 n = 0 := Finsupp.notMem_support_iff.mp hn_not
        have hrng : List.range (n + 1) = List.range n ++ [n] := List.range_succ
        have hmap_snoc : (List.range (n + 1)).map t0 = (List.range n).map t0 ++ [0] := by
          rw [hrng, List.map_append]; simp [ht0_n]
        have hlen_eq : (List.range n).length = ((List.range n).map t0).length := by simp
        rw [hmap_snoc, hrng, List.zip_append hlen_eq, List.zip_cons_cons, List.zip_nil_right,
          zYIterComm_snoc, iterCommutator_zero, ih hn_ge]
  change zYIterComm F k ((List.range (t0.support.sup id + 1)).zip
    ((List.range (t0.support.sup id + 1)).map t0)) = _
  rw [← htrim (ts.length + 1) (by omega)]
  exact hsub (ts.length + 1) (Nat.le_succ _)

/-- The range of `ut3BParamPoly F` is precisely `ut3BBasisSet F`. -/
@[simp]
theorem range_ut3BParamPoly (F : Type*) [Field F] [Fintype F] :
    Set.range (ut3BParamPoly F) = ut3BBasisSet F := by
  ext f
  refine ⟨?_, ?_⟩
  · rintro ⟨x | (⟨r, j, s⟩ | ⟨r, j, k, s, t⟩), rfl⟩
    · rw [ut3BBasisSet_def]; left
      rw [ut3BBasisSetA_eq_image_embedY]
      refine ⟨ut2OrdinaryOfParam F x, ?_, rfl⟩
      rw [← range_ut2OrdinaryOfParam]
      exact ⟨x, rfl⟩
    · rw [ut3BBasisSet_def]; right
      rw [ut3BParamPoly_inr_inl, ut2SuperParamPoly_inr]
      let r_list := (List.range (r.1.support.sup id + 1)).map r.1
      let s_list := (List.range (s.1.support.sup id + 1)).map s.1
      have hr_lt : ∀ d ∈ r_list, d < Fintype.card F := by
        intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact r.2 i
      have hs_lt : ∀ d ∈ s_list, d < Fintype.card F := by
        intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact s.2 i
      have hpad := pad_to_ut3BBasisSetB (F := F) (r := r_list) (ss := s_list) (ts := [])
        j 0 0 hr_lt hs_lt (by simp) (Or.inl rfl)
      have hz_eq : zIterCommPoly F j (s.1.support.sort (· ≤ ·))
            ((s.1.support.sort (· ≤ ·)).map s.1) =
          zYIterComm F j ((List.range s_list.length).zip s_list) := by
        have hlen : s_list.length = s.1.support.sup id + 1 := by simp [s_list]
        rw [zIterCommPoly_def, ← zYIterComm_def, zYIterComm_sort_eq_range, hlen]
      rw [hz_eq]
      rw [← optFactor_one] at hpad
      simpa [optFactor_zero, optFactor_one, mul_one] using hpad
    · rw [ut3BBasisSet_def]; right
      rw [ut3BParamPoly_inr_inr]
      let r_list := (List.range (r.1.support.sup id + 1)).map r.1
      let s_list := (List.range (s.1.support.sup id + 1)).map s.1
      let t_list := (List.range (t.1.support.sup id + 1)).map t.1
      have hr_lt : ∀ d ∈ r_list, d < Fintype.card F := by
        intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact r.2 i
      have hs_lt : ∀ d ∈ s_list, d < Fintype.card F := by
        intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact s.2 i
      have ht_lt : ∀ d ∈ t_list, d < Fintype.card F := by
        intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact t.2 i
      have hpad := pad_to_ut3BBasisSetB (F := F) (r := r_list) (ss := s_list) (ts := t_list)
        j k 1 hr_lt hs_lt ht_lt (Or.inr rfl)
      have hzs :
          zYIterComm F j ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1)) =
          zYIterComm F j ((List.range s_list.length).zip s_list) := by
        have hlen : s_list.length = s.1.support.sup id + 1 := by simp [s_list]
        rw [zYIterComm_sort_eq_range, hlen]
      have hzt :
          zYIterComm F k ((t.1.support.sort (· ≤ ·)).zip ((t.1.support.sort (· ≤ ·)).map t.1)) =
          zYIterComm F k ((List.range t_list.length).zip t_list) := by
        have hlen : t_list.length = t.1.support.sup id + 1 := by simp [t_list]
        rw [zYIterComm_sort_eq_range, hlen]
      rwa [hzs, hzt, optFactor_one]
  · rw [ut3BBasisSet_def]
    rintro (hfA | hfB)
    · rw [ut3BBasisSetA_eq_image_embedY] at hfA
      obtain ⟨g, hg, rfl⟩ := hfA
      rw [← range_ut2OrdinaryOfParam] at hg
      obtain ⟨x, rfl⟩ := hg
      exact ⟨.inl x, rfl⟩
    · rw [ut3BBasisSetB_def] at hfB
      obtain ⟨m, j, k, r, ss, ts, μ, _, _, hss_len, hts_len, hr_lt, hss_lt, hts_lt, hμ, rfl⟩ := hfB
      have hrange_ss : (List.range m).length = ss.length := by simp [hss_len]
      obtain ⟨er, j', es, her⟩ := exists_ut2SuperParam_inr_of_yPrefix_zYIter
        r j (List.range m) ss hrange_ss List.pairwise_lt_range hr_lt hss_lt
      rcases hμ with rfl | rfl
      · refine ⟨.inr (.inl (er, j', es)), ?_⟩
        rw [ut3BParamPoly_inr_inl, ut2SuperParamPoly_inr]
        have her' : ut2SuperParamPoly F (.inr (er, j', es)) =
            fromFreeAlgebra
              (yPrefixPoly F SuperVar.y r *
                optFactor (zYIterComm F j ((List.range m).zip ss)) 1) := by
          simpa [zIterCommPoly_def, zYIterComm_def] using her
        rw [ut2SuperParamPoly_inr] at her'
        rw [her']
        simp [zYIterComm_def, optFactor_zero, optFactor_one, mul_one]
      · obtain ⟨et, het⟩ := exists_finsupp_zYIterComm k ts hts_lt
        refine ⟨.inr (.inr (er, j', k, es, et)), ?_⟩
        rw [ut3BParamPoly_inr_inr, fromFreeAlgebra_mul_optFactor_one_one']
        have her' : fromFreeAlgebra
            (yPrefixPoly F SuperVar.y ((List.range (er.1.support.sup id + 1)).map er.1) *
              optFactor (zYIterComm F j'
                ((es.1.support.sort (· ≤ ·)).zip ((es.1.support.sort (· ≤ ·)).map es.1))) 1) =
            fromFreeAlgebra
              (yPrefixPoly F SuperVar.y r *
                optFactor (zYIterComm F j ((List.range m).zip ss)) 1) := by
          simpa [ut2SuperParamPoly_inr, zIterCommPoly_def, zYIterComm_def] using her
        rw [her', het, hts_len, ← fromFreeAlgebra_mul_optFactor_one_one', optFactor_one]

private theorem eval_ut3BParamPoly_inr_inl {F B : Type*} [Field F] [Fintype F] [Ring B]
    [Algebra F B] (v : SuperVar → B)
    (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (j : ℕ)
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) :
    NonUnitalFreeAlgebra.eval v (ut3BParamPoly F (.inr (.inl (r, j, s)))) =
      FreeAlgebra.lift F v
          (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1)) *
        NonUnitalFreeAlgebra.eval v
          (zYIterComm F j
            ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) := by
  have hw0 : FreeAlgebra.wordCoeff
      (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
        optFactor (zYIterComm F j
          ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) 1) 1 = 0 :=
    wordCoeff_one_eq_zero_of_sum_pos SuperVar.y _ _ 1 (by omega)
  have hl := lift_toFreeAlgebra v
    (fromFreeAlgebra
      (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
        optFactor (zYIterComm F j
          ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) 1))
  rw [toFreeAlgebra_fromFreeAlgebra hw0, map_mul, optFactor_one, lift_toFreeAlgebra] at hl
  rw [ut3BParamPoly_inr_inl, ut2SuperParamPoly_inr, zIterCommPoly_def, ← zYIterComm_def,
    optFactor_one]
  exact hl.symm

private theorem eval_ut3BParamPoly_inr_inr {F B : Type*} [Field F] [Fintype F] [Ring B]
    [Algebra F B] (v : SuperVar → B)
    (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (j k : ℕ)
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F})
    (t : {t : ℕ →₀ ℕ // ∀ i, t i < Fintype.card F}) :
    NonUnitalFreeAlgebra.eval v (ut3BParamPoly F (.inr (.inr (r, j, k, s, t)))) =
      FreeAlgebra.lift F v
          (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1)) *
        (NonUnitalFreeAlgebra.eval v
            (zYIterComm F j
              ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) *
          NonUnitalFreeAlgebra.eval v
            (zYIterComm F k
              ((t.1.support.sort (· ≤ ·)).zip ((t.1.support.sort (· ≤ ·)).map t.1)))) := by
  rw [ut3BParamPoly_inr_inr, fromFreeAlgebra_mul_optFactor_one_one', map_mul, ← mul_assoc]
  congr 1
  change NonUnitalFreeAlgebra.eval v (ut3BParamPoly F (.inr (.inl (r, j, s)))) = _
  exact eval_ut3BParamPoly_inr_inl v r j s

private def ut3BTestMat {F : Type*} [CommRing F] (a b c : F) : UT 3 F :=
  a • elemMat F 0 0 le_rfl + (a + b) • elemMat F 1 1 le_rfl +
    (a + b + c) • elemMat F 2 2 le_rfl

private def ut3BTestVal {F : Type*} [CommRing F] (a b c : ℕ → F) (j₀ k₀ : ℕ) :
    SuperVar → UT 3 F
  | .y i => ut3BTestMat (a i) (b i) (c i)
  | .z j => (if j = j₀ then elemMat F 0 1 (by decide) else 0) +
      (if j = k₀ then elemMat F 1 2 (by decide) else 0)

private theorem isSuperValuation_ut3BTestVal {F : Type*} [CommRing F]
    (a b c : ℕ → F) (j₀ k₀ : ℕ) :
    IsSuperValuation (ut3GradingB F) (ut3BTestVal a b c j₀ k₀) :=
  ⟨fun i ↦ mem_ut3GradingB_zero_iff.mpr ⟨a i, a i + b i, a i + b i + c i, 0, by
    simp [ut3BTestVal, ut3BTestMat]⟩,
   fun j ↦ by
     dsimp only [ut3BTestVal]
     split_ifs with h1 h2 h2
     · exact mem_ut3GradingB_one_iff.mpr ⟨1, 1, by simp⟩
     · exact mem_ut3GradingB_one_iff.mpr ⟨1, 0, by simp⟩
     · exact mem_ut3GradingB_one_iff.mpr ⟨0, 1, by simp⟩
     · rw [add_zero]; exact (ut3GradingB F 1).zero_mem⟩

private theorem eval_ut3BTestVal_zYIterComm {F : Type*} [Field F] [Fintype F]
    (a b c : ℕ → F) (j₀ k₀ j : ℕ)
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) :
    NonUnitalFreeAlgebra.eval (ut3BTestVal a b c j₀ k₀)
        (zYIterComm F j
          ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) =
      ((if j = j₀ then (1 : F) else 0) * (s.1.prod fun i e ↦ b i ^ e)) •
          elemMat F 0 1 (by decide) +
        ((if j = k₀ then (1 : F) else 0) * (s.1.prod fun i e ↦ c i ^ e)) •
          elemMat F 1 2 (by decide) := by
  have hcomm_step : ∀ (i e : ℕ) (γ₁ γ₂ : F),
      iterCommutator (γ₁ • elemMat F 0 1 (by decide) + γ₂ • elemMat F 1 2 (by decide))
        (ut3BTestMat (a i) (b i) (c i)) e =
        (γ₁ * b i ^ e) • elemMat F 0 1 (by decide) +
          (γ₂ * c i ^ e) • elemMat F 1 2 (by decide) := by
    have h1_01 : ∀ i : ℕ, lieBracket (elemMat F (0 : Fin 3) 1 (by decide))
        (ut3BTestMat (a i) (b i) (c i)) = b i • elemMat F 0 1 (by decide) := by
      intro i; rw [lieBracket_def]; ext p q; fin_cases p <;> fin_cases q <;>
        simp [ut3BTestMat, Matrix.mul_apply, Matrix.single]
    have h1_12 : ∀ i : ℕ, lieBracket (elemMat F (1 : Fin 3) 2 (by decide))
        (ut3BTestMat (a i) (b i) (c i)) = c i • elemMat F 1 2 (by decide) := by
      intro i; rw [lieBracket_def]; ext p q; fin_cases p <;> fin_cases q <;>
        simp [ut3BTestMat, Matrix.mul_apply, Matrix.single]
    intro i e; induction e with
    | zero => intro γ₁ γ₂; simp
    | succ e ih =>
      intro γ₁ γ₂
      rw [iterCommutator_succ, ih, lieBracket_add_left, lieBracket_smul_left,
        lieBracket_smul_left, h1_01 i, h1_12 i, smul_smul, smul_smul, pow_succ, pow_succ,
        mul_assoc, mul_assoc]
  rw [zYIterComm_def, map_iterCommutatorSeq, NonUnitalFreeAlgebra.eval_of]
  have hvz : ut3BTestVal a b c j₀ k₀ (.z j) =
      (if j = j₀ then (1 : F) else 0) • elemMat F 0 1 (by decide) +
        (if j = k₀ then (1 : F) else 0) • elemMat F 1 2 (by decide) := by
    dsimp only [ut3BTestVal]; split_ifs <;> simp
  rw [hvz]
  have hseq : ∀ (l : List ℕ) (γ₁ γ₂ : F),
      iterCommutatorSeq (γ₁ • elemMat F 0 1 (by decide) + γ₂ • elemMat F 1 2 (by decide))
        (List.map (fun p ↦ (NonUnitalFreeAlgebra.eval (ut3BTestVal a b c j₀ k₀) p.1, p.2))
          (List.map (fun p ↦ (NonUnitalFreeAlgebra.of (R := F) (.y p.1), p.2))
            (l.zip (l.map s.1)))) =
        (γ₁ * (l.map fun i ↦ b i ^ s.1 i).prod) • elemMat F 0 1 (by decide) +
          (γ₂ * (l.map fun i ↦ c i ^ s.1 i).prod) • elemMat F 1 2 (by decide) := by
    intro l; induction l with
    | nil => intro γ₁ γ₂; simp
    | cons i tl ih =>
      intro γ₁ γ₂
      simp only [List.map_cons, List.zip_cons_cons, iterCommutatorSeq_cons,
        NonUnitalFreeAlgebra.eval_of, ut3BTestVal]
      rw [hcomm_step, ih]
      simp [List.prod_cons, mul_assoc]
  rw [hseq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq, Finsupp.prod,
    ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq, Finsupp.prod]
  rfl

private theorem eval_ut3BTestVal_yPrefix {F : Type*} [Field F] [Fintype F]
    (a b c : ℕ → F) (j₀ k₀ : ℕ) (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (γ : F) :
    FreeAlgebra.lift F (ut3BTestVal a b c j₀ k₀)
        (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1)) *
      (γ • elemMat F 0 2 (by decide)) =
    ((r.1.prod fun i e ↦ a i ^ e) * γ) • elemMat F 0 2 (by decide) := by
  have hy_pow_mul : ∀ (i e : ℕ) (γ₁ : F),
      ut3BTestMat (a i) (b i) (c i) ^ e * (γ₁ • elemMat F 0 2 (by decide)) =
        (a i ^ e * γ₁) • elemMat F 0 2 (by decide) := by
    have h1 : ∀ (i : ℕ) (γ₁ : F),
        ut3BTestMat (a i) (b i) (c i) * (γ₁ • elemMat F 0 2 (by decide)) =
          (a i * γ₁) • elemMat F 0 2 (by decide) := by
      intro i γ₁; ext p q; fin_cases p <;> fin_cases q <;>
        simp [ut3BTestMat, Matrix.mul_apply, Matrix.single, mul_comm]
    intro i e; induction e with
    | zero => intro γ₁; simp
    | succ e ih => intro γ₁; rw [pow_succ', mul_assoc, ih, h1, pow_succ', mul_assoc]
  let N := r.1.support.sup id + 1
  have hmap_range : yPrefixPoly F SuperVar.y ((List.range N).map r.1) =
      ((List.range N).map fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ r.1 i).prod := by
    have haux : ∀ (l : List ℕ) (k : ℕ), l = List.range' k l.length →
        (((l.map r.1).zipIdx k).map fun ⟨e, i⟩ ↦ FreeAlgebra.ι F (SuperVar.y i) ^ e) =
          l.map fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ r.1 i := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons hd _ ih =>
        intro k hk
        simp only [List.length_cons, List.range'_succ, List.cons.injEq] at hk
        rcases hk with ⟨rfl, htl⟩; simp [ih (hd + 1) htl]
    rw [yPrefixPoly_def, haux (List.range N) 0 (by rw [List.length_range, List.range_eq_range'])]
  rw [hmap_range, map_list_prod, List.map_map]
  have hlist : ∀ (l : List ℕ) (γ₀ : F),
      (l.map (⇑(FreeAlgebra.lift F (ut3BTestVal a b c j₀ k₀)) ∘
          fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ r.1 i)).prod *
        (γ₀ • elemMat F 0 2 (by decide)) =
      ((l.map fun i ↦ a i ^ r.1 i).prod * γ₀) • elemMat F 0 2 (by decide) := by
    intro l; induction l with
    | nil => intro γ₀; simp
    | cons i tl ih =>
      intro γ₀
      rw [List.map_cons, List.prod_cons, Function.comp_apply, map_pow,
        FreeAlgebra.lift_ι_apply, mul_assoc, ih]
      change ut3BTestMat (a i) (b i) (c i) ^ r.1 i * _ = _
      rw [hy_pow_mul, List.map_cons, List.prod_cons, mul_assoc]
  rw [hlist (List.range N) γ]
  have hprod_eq : ((List.range N).map fun i ↦ a i ^ r.1 i).prod =
      r.1.prod (fun i e ↦ a i ^ e) := by
    change ∏ i ∈ Finset.range N, a i ^ r.1 i = ∏ i ∈ r.1.support, a i ^ r.1 i
    refine (Finset.prod_subset (fun i hi ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))) fun i _ hi ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hprod_eq]

private theorem eval_ut3BTestVal_inr_inr {F : Type*} [Field F] [Fintype F]
    (a b c : ℕ → F) (j₀ k₀ : ℕ)
    (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (j k : ℕ)
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F})
    (t : {t : ℕ →₀ ℕ // ∀ i, t i < Fintype.card F}) :
    NonUnitalFreeAlgebra.eval (ut3BTestVal a b c j₀ k₀)
        (ut3BParamPoly F (.inr (.inr (r, j, k, s, t)))) =
      (if j = j₀ ∧ k = k₀ then
        (r.1.prod fun i e ↦ a i ^ e) * (s.1.prod fun i e ↦ b i ^ e) *
          (t.1.prod fun i e ↦ c i ^ e)
      else 0) • elemMat F 0 2 (by decide) := by
  rw [eval_ut3BParamPoly_inr_inr, eval_ut3BTestVal_zYIterComm, eval_ut3BTestVal_zYIterComm]
  have h01_01 : elemMat F (0 : Fin 3) (1 : Fin 3) (by decide) *
      elemMat F (0 : Fin 3) (1 : Fin 3) (by decide) = 0 := by simp
  have h01_12 : elemMat F (0 : Fin 3) (1 : Fin 3) (by decide) *
      elemMat F (1 : Fin 3) (2 : Fin 3) (by decide) =
      elemMat F (0 : Fin 3) (2 : Fin 3) (by decide) := by simp
  have h12_01 : elemMat F (1 : Fin 3) (2 : Fin 3) (by decide) *
      elemMat F (0 : Fin 3) (1 : Fin 3) (by decide) = 0 := by simp
  have h12_12 : elemMat F (1 : Fin 3) (2 : Fin 3) (by decide) *
      elemMat F (1 : Fin 3) (2 : Fin 3) (by decide) = 0 := by simp
  have hprod : (((if j = j₀ then (1 : F) else 0) * (s.1.prod fun i e ↦ b i ^ e)) •
        elemMat F (0 : Fin 3) (1 : Fin 3) (by decide) +
      ((if j = k₀ then (1 : F) else 0) * (s.1.prod fun i e ↦ c i ^ e)) •
        elemMat F (1 : Fin 3) (2 : Fin 3) (by decide)) *
      (((if k = j₀ then (1 : F) else 0) * (t.1.prod fun i e ↦ b i ^ e)) •
        elemMat F (0 : Fin 3) (1 : Fin 3) (by decide) +
      ((if k = k₀ then (1 : F) else 0) * (t.1.prod fun i e ↦ c i ^ e)) •
        elemMat F (1 : Fin 3) (2 : Fin 3) (by decide)) =
      ((if j = j₀ ∧ k = k₀ then (1 : F) else 0) *
        (s.1.prod fun i e ↦ b i ^ e) * (t.1.prod fun i e ↦ c i ^ e)) •
        elemMat F (0 : Fin 3) (2 : Fin 3) (by decide) := by
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      h01_01, h01_12, h12_01, h12_12, smul_zero, smul_zero, smul_zero, smul_zero,
      smul_zero, zero_add, zero_add, add_zero, smul_smul]
    congr 1
    by_cases hj : j = j₀ <;> by_cases hk : k = k₀ <;> simp [hj, hk]
  rw [hprod, eval_ut3BTestVal_yPrefix]
  congr 1
  by_cases hjk : j = j₀ ∧ k = k₀ <;> simp [hjk, mul_assoc]

/-- Over a finite field `F`, `ut3BParamPoly F` is `F`-linearly independent modulo
`superId F (ut3GradingB F)`. -/
theorem linearIndependent_ut3BParamPoly_mod_superId (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F ((superId F (ut3GradingB F)).mkQ ∘ ut3BParamPoly F) := by
  classical
  rw [linearIndependent_iff']
  intro S coeff hlin
  have hf_id : (∑ p ∈ S, coeff p • ut3BParamPoly F p) ∈ superId F (ut3GradingB F) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (superId F (ut3GradingB F)).mkQ (∑ p ∈ S, coeff p • ut3BParamPoly F p) = 0
    simpa [map_sum, map_smul] using hlin
  let S₀ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₁ := S.preimage (Sum.inr ∘ Sum.inl)
    (Sum.inr_injective.comp Sum.inl_injective).injOn
  let S₂ := S.preimage (Sum.inr ∘ Sum.inr)
    (Sum.inr_injective.comp Sum.inr_injective).injOn
  have hsplit_S : ∑ p ∈ S, coeff p • ut3BParamPoly F p =
      (∑ x ∈ S₀, coeff (.inl x) • ut3BParamPoly F (.inl x)) +
        (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut3BParamPoly F (.inr (.inl y))) +
        (∑ t ∈ S₂, coeff (.inr (.inr t)) • ut3BParamPoly F (.inr (.inr t))) := by
    let m₀ : Finset (UT3BParam F) := S₀.map ⟨Sum.inl, Sum.inl_injective⟩
    let m₁ : Finset (UT3BParam F) :=
      S₁.map ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩
    let m₂ : Finset (UT3BParam F) :=
      S₂.map ⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩
    have hd01 : Disjoint m₀ m₁ := by
      rw [Finset.disjoint_left]; intro p hp0 hp1
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp0
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hp1; cases h
    have hd012 : Disjoint (m₀ ∪ m₁) m₂ := by
      rw [Finset.disjoint_left]; intro p hp01 hp2
      obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hp2
      rcases Finset.mem_union.mp hp01 with hp0 | hp1
      · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp0; cases h2
      · obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp1; cases Sum.inr.inj h2
    have hunion : S = (m₀ ∪ m₁) ∪ m₂ := by
      ext p; rcases p with x | (y | t) <;> simp [m₀, m₁, m₂, S₀, S₁, S₂]
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd012, Finset.sum_union hd01, Finset.sum_map, Finset.sum_map,
      Finset.sum_map]
    rfl
  have eval_z_zero_y : ∀ (v : SuperVar → UT 3 F), (∀ j, v (.z j) = 0) →
      ∀ y, NonUnitalFreeAlgebra.eval v (ut3BParamPoly F (.inr (.inl y))) = 0 := by
    intro v hvz ⟨r, j, s⟩
    rw [eval_ut3BParamPoly_inr_inl, zYIterComm_def, map_iterCommutatorSeq,
      NonUnitalFreeAlgebra.eval_of, hvz, iterCommutatorSeq_zero_left, mul_zero]
  have eval_z_zero_t : ∀ (v : SuperVar → UT 3 F), (∀ j, v (.z j) = 0) →
      ∀ t, NonUnitalFreeAlgebra.eval v (ut3BParamPoly F (.inr (.inr t))) = 0 := by
    intro v hvz ⟨r, j, k, s, t⟩
    rw [eval_ut3BParamPoly_inr_inr, zYIterComm_def, map_iterCommutatorSeq,
      NonUnitalFreeAlgebra.eval_of, hvz, iterCommutatorSeq_zero_left, zero_mul, mul_zero]
  -- Step 1: all coefficients in `S₀` vanish.
  have hc_S₀ : ∀ x ∈ S₀, coeff (.inl x) = 0 := by
    let f₀Y : NonUnitalFreeAlgebra F ℕ := ∑ x ∈ S₀, coeff (.inl x) • ut2OrdinaryOfParam F x
    have hf₀Y_id : f₀Y ∈ NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ := by
      rw [NonUnitalAlgebra.mem_ordinaryTIdeal_iff, NonUnitalAlgebra.satisfiesPoly_iff]
      intro u
      let v : SuperVar → UT 3 F
        | .y i => ut2ToUt3BEven F (u i)
        | .z _ => 0
      have hv : IsSuperValuation (ut3GradingB F) v :=
        ⟨fun i ↦ ut2ToUt3BEven_mem_zero F (u i), fun _ ↦ (ut3GradingB F 1).zero_mem⟩
      have heval := hf_id v hv
      rw [hsplit_S, map_add, map_add] at heval
      have hg₀_z : NonUnitalFreeAlgebra.eval v
          (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut3BParamPoly F (.inr (.inl y))) = 0 := by
        rw [map_sum]; refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [map_smul, eval_z_zero_y v (fun _ ↦ rfl), smul_zero]
      have hg₁_z : NonUnitalFreeAlgebra.eval v
          (∑ t ∈ S₂, coeff (.inr (.inr t)) • ut3BParamPoly F (.inr (.inr t))) = 0 := by
        rw [map_sum]; refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [map_smul, eval_z_zero_t v (fun _ ↦ rfl), smul_zero]
      rw [hg₀_z, hg₁_z, add_zero, add_zero] at heval
      have hf₀_eq : NonUnitalFreeAlgebra.eval v
          (∑ x ∈ S₀, coeff (.inl x) • ut3BParamPoly F (.inl x)) =
          ut2ToUt3BEven F (NonUnitalFreeAlgebra.eval u f₀Y) := by
        have hsum_eq : (∑ x ∈ S₀, coeff (.inl x) • ut3BParamPoly F (.inl x)) = embedY F f₀Y := by
          simp [f₀Y, map_sum, map_smul]
        rw [hsum_eq, embedY_def, NonUnitalFreeAlgebra.eval_rename_apply]
        have hcomp : v ∘ SuperVar.y = ut2ToUt3BEven F ∘ u := rfl
        rw [hcomp, ← NonUnitalFreeAlgebra.comp_eval, NonUnitalAlgHom.comp_apply]
      rw [hf₀_eq] at heval
      exact ut2ToUt3BEven_injective F (heval.trans (map_zero _).symm)
    have hmk0 : (NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ f₀Y = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hf₀Y_id
    have hsum0 : ∑ x ∈ S₀, coeff (.inl x) •
        ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ ∘ ut2OrdinaryOfParam F) x = 0 := by
      simpa [f₀Y, map_sum, map_smul] using hmk0
    exact linearIndependent_iff'.mp (linearIndependent_ut2OrdinaryOfParam_mod_ordinaryTIdeal F)
      S₀ (fun x ↦ coeff (.inl x)) hsum0
  have hf₁_id :
      (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut3BParamPoly F (.inr (.inl y))) +
        (∑ t ∈ S₂, coeff (.inr (.inr t)) • ut3BParamPoly F (.inr (.inr t))) ∈
      superId F (ut3GradingB F) := by
    have hf₀_zero : (∑ x ∈ S₀, coeff (.inl x) • ut3BParamPoly F (.inl x)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [hc_S₀ x hx]
    rwa [hsplit_S, hf₀_zero, zero_add] at hf_id
  -- Step 2: all coefficients in `S₁` vanish via `superId_ut3B_le_superId_ut2`.
  have hc_S₁ : ∀ y ∈ S₁, coeff (.inr (.inl y)) = 0 := by
    have hf₁_ut2 := superId_ut3B_le_superId_ut2 F hf₁_id
    have hg₁_ut2 : (∑ t ∈ S₂, coeff (.inr (.inr t)) • ut3BParamPoly F (.inr (.inr t))) ∈
        superId F (ut2Grading F) := by
      refine Submodule.sum_mem _ fun ⟨r, j, k, s, t⟩ _ ↦ ?_
      refine Submodule.smul_mem _ _ ?_
      rw [ut3BParamPoly_inr_inr, fromFreeAlgebra_mul_optFactor_one_one']
      have hodd₁ : fromFreeAlgebra
          (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
            optFactor (zYIterComm F j
              ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) 1) ∈
          freeSuperGrading F 1 :=
        fromFreeAlgebra_yPrefix_mul_odd_mem_one' _ (zYIterComm_mem_freeSuperGrading_one F j _)
      have hodd₂ : zYIterComm F k
          ((t.1.support.sort (· ≤ ·)).zip ((t.1.support.sort (· ≤ ·)).map t.1)) ∈
          freeSuperGrading F 1 :=
        zYIterComm_mem_freeSuperGrading_one F k _
      have hsub := (isT2Ideal_t2IdealSpan F (ut2SuperGen F)).2.2
        (NonUnitalFreeAlgebra.eval fun x ↦ match x with
          | .y _ => 0
          | .z 0 => fromFreeAlgebra
              (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
                optFactor (zYIterComm F j
                  ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) 1)
          | .z (_ + 1) => zYIterComm F k
              ((t.1.support.sort (· ≤ ·)).zip ((t.1.support.sort (· ≤ ·)).map t.1)))
        (isSuperEndo_eval ⟨fun _ ↦ zero_mem _, fun m ↦ by
          cases m with | zero => exact hodd₁ | succ _ => exact hodd₂⟩)
        _ (subset_t2IdealSpan _ (Or.inl rfl))
      exact ut2SuperIdealI_le_superId F (by simpa [ut2SuperIdealI_def] using hsub)
    have hg₀_ut2 : (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut3BParamPoly F (.inr (.inl y))) ∈
        superId F (ut2Grading F) := by
      have := sub_mem hf₁_ut2 hg₁_ut2
      rwa [add_sub_cancel_right] at this
    have hmk0 : (superId F (ut2Grading F)).mkQ
        (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut2SuperParamPoly F (.inr y)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hg₀_ut2
    have hli_inr := (linearIndependent_ut2SuperParamPoly_mod_superId F).comp Sum.inr
      Sum.inr_injective
    have hsum0 : ∑ y ∈ S₁, coeff (.inr (.inl y)) •
        (((superId F (ut2Grading F)).mkQ ∘ ut2SuperParamPoly F) ∘ Sum.inr) y = 0 := by
      simpa [map_sum, map_smul] using hmk0
    exact linearIndependent_iff'.mp hli_inr S₁ (fun y ↦ coeff (.inr (.inl y))) hsum0
  have hg₁_id :
      (∑ t ∈ S₂, coeff (.inr (.inr t)) • ut3BParamPoly F (.inr (.inr t))) ∈
      superId F (ut3GradingB F) := by
    have hg₀_zero : (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut3BParamPoly F (.inr (.inl y))) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [hc_S₁ y hy]
    rwa [hg₀_zero, zero_add] at hf₁_id
  -- Step 3: all coefficients in `S₂` vanish via 3×3 diagonal + superdiagonal evaluations.
  intro p hp
  rcases p with x | (y | ⟨r₀, j₀, k₀, s₀, t₀⟩)
  · exact hc_S₀ x (Finset.mem_preimage.mpr hp)
  · exact hc_S₁ y (Finset.mem_preimage.mpr hp)
  · have ht₀ : (r₀, j₀, k₀, s₀, t₀) ∈ S₂ := Finset.mem_preimage.mpr hp
    let Sjk := S₂.filter fun t ↦ t.2.1 = j₀ ∧ t.2.2.1 = k₀
    let key : ({e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F} × ℕ × ℕ ×
        {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F} ×
        {t : ℕ →₀ ℕ // ∀ i, t i < Fintype.card F}) →
        ((ℕ ⊕ ℕ ⊕ ℕ) →₀ ℕ) :=
      fun t ↦ t.1.1.mapDomain Sum.inl +
        t.2.2.2.1.1.mapDomain (Sum.inr ∘ Sum.inl) +
        t.2.2.2.2.1.mapDomain (Sum.inr ∘ Sum.inr)
    have hinj₁ : Function.Injective (Sum.inr ∘ Sum.inl : ℕ → ℕ ⊕ ℕ ⊕ ℕ) :=
      Sum.inr_injective.comp Sum.inl_injective
    have hinj₂ : Function.Injective (Sum.inr ∘ Sum.inr : ℕ → ℕ ⊕ ℕ ⊕ ℕ) :=
      Sum.inr_injective.comp Sum.inr_injective
    have hkey_inl : ∀ t i, key t (.inl i) = t.1.1 i := fun t i ↦ by
      dsimp only [key]
      rw [Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp),
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero, add_zero]
    have hkey_inr_inl : ∀ t i, key t (.inr (.inl i)) = t.2.2.2.1.1 i := fun t i ↦ by
      dsimp only [key]
      rw [Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      change 0 + (Finsupp.mapDomain (Sum.inr ∘ Sum.inl) t.2.2.2.1.1) ((Sum.inr ∘ Sum.inl) i) +
        (Finsupp.mapDomain (Sum.inr ∘ Sum.inr) t.2.2.2.2.1) (.inr (.inl i)) = t.2.2.2.1.1 i
      rw [Finsupp.mapDomain_apply_of_injective hinj₁,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add, add_zero]
    have hkey_inr_inr : ∀ t i, key t (.inr (.inr i)) = t.2.2.2.2.1 i := fun t i ↦ by
      dsimp only [key]
      rw [Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp),
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      change 0 + 0 + (Finsupp.mapDomain (Sum.inr ∘ Sum.inr) t.2.2.2.2.1) ((Sum.inr ∘ Sum.inr) i) =
        t.2.2.2.2.1 i
      rw [Finsupp.mapDomain_apply_of_injective hinj₂, zero_add, zero_add]
    have hkey_inj : Set.InjOn key ↑Sjk := by
      rintro ⟨r₁, j₁, k₁, s₁, t₁⟩ ht₁ ⟨r₂, j₂, k₂, s₂, t₂⟩ ht₂ h12
      obtain ⟨hj₁, hk₁⟩ := (Finset.mem_filter.mp ht₁).2
      obtain ⟨hj₂, hk₂⟩ := (Finset.mem_filter.mp ht₂).2
      have hr : r₁ = r₂ := Subtype.ext <| Finsupp.ext fun i ↦ by
        have hi := DFunLike.congr_fun h12 (.inl i)
        rwa [hkey_inl, hkey_inl] at hi
      have hs : s₁ = s₂ := Subtype.ext <| Finsupp.ext fun i ↦ by
        have hi := DFunLike.congr_fun h12 (.inr (.inl i))
        rwa [hkey_inr_inl, hkey_inr_inl] at hi
      have ht : t₁ = t₂ := Subtype.ext <| Finsupp.ext fun i ↦ by
        have hi := DFunLike.congr_fun h12 (.inr (.inr i))
        rwa [hkey_inr_inr, hkey_inr_inr] at hi
      subst hj₁ hj₂ hk₁ hk₂ hr hs ht; rfl
    let T := Sjk.image key
    let α : ((ℕ ⊕ ℕ ⊕ ℕ) →₀ ℕ) → F := fun z ↦
      if hz : ∃ t ∈ Sjk, key t = z then coeff (.inr (.inr hz.choose)) else 0
    have hα_apply : ∀ t ∈ Sjk, α (key t) = coeff (.inr (.inr t)) := fun t ht ↦ by
      have hex : ∃ u ∈ Sjk, key u = key t := ⟨t, ht, rfl⟩
      simp only [α, dite_eq_left hex]
      rw [hkey_inj hex.choose_spec.1 ht hex.choose_spec.2]
    have hdeg : ∀ z ∈ T, ∀ u : ℕ ⊕ ℕ ⊕ ℕ, z u < Fintype.card F := by
      intro z hz u; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
      rcases u with i | (i | i)
      · rw [hkey_inl]; exact t.1.2 i
      · rw [hkey_inr_inl]; exact t.2.2.2.1.2 i
      · rw [hkey_inr_inr]; exact t.2.2.2.2.2 i
    have heval : ∀ w : (ℕ ⊕ ℕ ⊕ ℕ) → F,
        ∑ z ∈ T, α z * z.prod (fun u e ↦ w u ^ e) = 0 := by
      intro w
      let a : ℕ → F := w ∘ Sum.inl
      let b : ℕ → F := w ∘ Sum.inr ∘ Sum.inl
      let c : ℕ → F := w ∘ Sum.inr ∘ Sum.inr
      have heval_g₁ := hg₁_id (ut3BTestVal a b c j₀ k₀) (isSuperValuation_ut3BTestVal a b c j₀ k₀)
      rw [map_sum] at heval_g₁
      have hterm_eval : ∀ t ∈ Sjk,
          NonUnitalFreeAlgebra.eval (ut3BTestVal a b c j₀ k₀)
            (coeff (.inr (.inr t)) • ut3BParamPoly F (.inr (.inr t))) =
          (coeff (.inr (.inr t)) * (t.1.1.prod fun i e ↦ a i ^ e) *
            (t.2.2.2.1.1.prod fun i e ↦ b i ^ e) *
            (t.2.2.2.2.1.prod fun i e ↦ c i ^ e)) • elemMat F 0 2 (by decide) := by
        rintro ⟨r, j, k, s, t⟩ ht
        obtain ⟨hj, hk⟩ := (Finset.mem_filter.mp ht).2
        subst hj hk
        rw [map_smul, eval_ut3BTestVal_inr_inr]
        simp only [and_self, ↓reduceIte, smul_smul]
        congr 1; ring
      have hfilter_sum :
          ∑ t ∈ S₂, NonUnitalFreeAlgebra.eval (ut3BTestVal a b c j₀ k₀)
            (coeff (.inr (.inr t)) • ut3BParamPoly F (.inr (.inr t))) =
          (∑ t ∈ Sjk, coeff (.inr (.inr t)) * (t.1.1.prod fun i e ↦ a i ^ e) *
            (t.2.2.2.1.1.prod fun i e ↦ b i ^ e) *
            (t.2.2.2.2.1.prod fun i e ↦ c i ^ e)) • elemMat F 0 2 (by decide) := by
        rw [Finset.sum_smul]
        have hsub : ∑ t ∈ S₂, NonUnitalFreeAlgebra.eval (ut3BTestVal a b c j₀ k₀)
              (coeff (.inr (.inr t)) • ut3BParamPoly F (.inr (.inr t))) =
            ∑ t ∈ Sjk, NonUnitalFreeAlgebra.eval (ut3BTestVal a b c j₀ k₀)
              (coeff (.inr (.inr t)) • ut3BParamPoly F (.inr (.inr t))) := by
          refine (Finset.sum_subset (Finset.filter_subset _ _)
            fun ⟨r, j, k, s, t⟩ ht hnot ↦ ?_).symm
          have hne : ¬ (j = j₀ ∧ k = k₀) := fun hEq ↦ hnot (Finset.mem_filter.mpr ⟨ht, hEq⟩)
          rw [map_smul, eval_ut3BTestVal_inr_inr, ite_eq_right hne, zero_smul, smul_zero]
        rw [hsub]
        exact Finset.sum_congr rfl hterm_eval
      rw [hfilter_sum] at heval_g₁
      have h02 := congrArg (fun M : UT 3 F ↦ (M : Matrix (Fin 3) (Fin 3) F) 0 2) heval_g₁
      simp only [SetLike.val_smul, coe_elemMat, Matrix.smul_apply, Matrix.single_apply_same,
        smul_eq_mul, mul_one, ZeroMemClass.coe_zero, Matrix.zero_apply] at h02
      rw [Finset.sum_image hkey_inj]
      have hcongr : ∑ t ∈ Sjk, α (key t) * (key t).prod (fun u e ↦ w u ^ e) =
          ∑ t ∈ Sjk, coeff (.inr (.inr t)) * (t.1.1.prod fun i e ↦ a i ^ e) *
            (t.2.2.2.1.1.prod fun i e ↦ b i ^ e) *
            (t.2.2.2.2.1.prod fun i e ↦ c i ^ e) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hα_apply t ht]
        dsimp only [key]
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_mapDomain_index_inj Sum.inl_injective,
          Finsupp.prod_mapDomain_index_inj hinj₁,
          Finsupp.prod_mapDomain_index_inj hinj₂]
        dsimp only [a, b, c, Function.comp_def]
        ring
      rwa [hcongr]
    have hzero := coeff_eq_zero_of_sum_prod_pow_eq_zero α hdeg heval
      (key (r₀, j₀, k₀, s₀, t₀))
      (Finset.mem_image_of_mem key (Finset.mem_filter.mpr ⟨ht₀, ⟨rfl, rfl⟩⟩))
    rwa [hα_apply (r₀, j₀, k₀, s₀, t₀) (Finset.mem_filter.mpr ⟨ht₀, ⟨rfl, rfl⟩⟩)] at hzero

/-- `ut3BParamPoly F` is injective on `UT3BParam F`. -/
theorem ut3BParamPoly_injective (F : Type*) [Field F] [Fintype F] :
    Function.Injective (ut3BParamPoly F) :=
  Function.Injective.of_comp (linearIndependent_ut3BParamPoly_mod_superId F).injective

/-- Canonical bijection between `UT3BParam F` and `ut3BBasisSet F`. -/
noncomputable def ut3BParamEquiv (F : Type*) [Field F] [Fintype F] :
    UT3BParam F ≃ ut3BBasisSet F :=
  (Equiv.ofInjective _ (ut3BParamPoly_injective F)).trans
    (Set.equivOfEq (range_ut3BParamPoly F))

@[simp, grind =]
theorem coe_ut3BParamEquiv_apply {F : Type*} [Field F] [Fintype F] (p : UT3BParam F) :
    (ut3BParamEquiv F p : NonUnitalFreeAlgebra F SuperVar) = ut3BParamPoly F p := by
  simp [ut3BParamEquiv]

/-- Over a finite field `F`, `ut3BBasisSet F` is `F`-linearly independent modulo
`superId F (ut3GradingB F)`. -/
theorem linearIndependent_ut3BBasisSet_mod_superId (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F
      ((superId F (ut3GradingB F)).mkQ ∘ Subtype.val : ut3BBasisSet F → _) := by
  refine (linearIndependent_equiv' (ut3BParamEquiv F) ?_).mp
    (linearIndependent_ut3BParamPoly_mod_superId F)
  ext p; simp

/-- `Submodule.span F (ut3BBasisSet F)` is disjoint from `superId F (ut3GradingB F)`. -/
theorem disjoint_span_ut3BBasisSet_superId (F : Type*) [Field F] [Fintype F] :
    Disjoint (Submodule.span F (ut3BBasisSet F)) (superId F (ut3GradingB F)) := by
  have hdisj := Submodule.range_ker_disjoint (linearIndependent_ut3BBasisSet_mod_superId F)
  rwa [Subtype.range_coe, Submodule.ker_mkQ] at hdisj

/-- Over a finite field `F`, `superId F (ut3GradingB F)` equals `idealQ F`. -/
theorem superId_ut3B_eq_idealQ (F : Type*) [Field F] [Fintype F] :
    superId F (ut3GradingB F) = idealQ F := by
  refine le_antisymm ?_ (idealQ_le_superId F)
  intro f hf
  have htop := span_ut3BBasisSet_mod_idealQ_eq_top F
  rw [← Submodule.map_span] at htop
  obtain ⟨f', hf'_span, hf'_eq⟩ := Submodule.mem_map.mp
    (htop.symm ▸ Submodule.mem_top : (idealQ F).mkQ f ∈ _)
  have hsub_Q : f - f' ∈ idealQ F := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (idealQ F).mkQ (f - f') = 0
    rw [map_sub, hf'_eq, sub_self]
  have hf'_id : f' ∈ superId F (ut3GradingB F) := by
    have h := sub_mem hf (idealQ_le_superId F hsub_Q)
    rwa [sub_sub_cancel] at h
  have hf'_zero : f' = 0 :=
    (disjoint_span_ut3BBasisSet_superId F).le_bot ⟨hf'_span, hf'_id⟩
  simpa [hf'_zero] using hsub_Q

/-- Over a finite field `F`, `ut3BGen F` is a $T_2$-basis of `superId F (ut3GradingB F)`. -/
theorem isT2Basis_ut3B (F : Type*) [Field F] [Fintype F] :
    IsT2Basis F (superId F (ut3GradingB F)) (ut3BGen F) :=
  superId_ut3B_eq_idealQ F

/-- Linear `F`-basis of $F\langle Y \cup Z\rangle / \mathrm{Id}(\mathcal{B}^{(0)},
\mathcal{B}^{(1)})$ indexed by `ut3BBasisSet F`. -/
noncomputable def ut3BQuotBasis (F : Type*) [Field F] [Fintype F] :
    Module.Basis (ut3BBasisSet F) F
      (NonUnitalFreeAlgebra F SuperVar ⧸ superId F (ut3GradingB F)) :=
  Module.Basis.mk (linearIndependent_ut3BBasisSet_mod_superId F) (by
    rw [Set.range_comp, Subtype.range_coe, superId_ut3B_eq_idealQ F,
      span_ut3BBasisSet_mod_idealQ_eq_top F])

/-- Action of `ut3BQuotBasis F` on a basis element `f : ut3BBasisSet F`. -/
@[simp, grind =]
theorem ut3BQuotBasis_apply {F : Type*} [Field F] [Fintype F] (f : ut3BBasisSet F) :
    ut3BQuotBasis F f = Submodule.Quotient.mk f.1 :=
  Module.Basis.mk_apply _ _ f

end LinearIndependenceAndBasisB

/-! ### 3. Concrete finite-field witnesses over `ZMod 2` and `ZMod 3` -/

section ConcreteWitnessesB

/-- Concrete finite-field witness over `ZMod 2` for `(UT 3 (ZMod 2), ut3GradingB (ZMod 2))`:
`ut3BGen (ZMod 2)` is a $T_2$-basis of `superId`, $z_0 z_1 z_2 \in \mathrm{superId}$, whereas
$z_0 z_1 \notin \mathrm{superId}$. -/
theorem ut3B_superId_witness_zmod2 :
    IsT2Basis (ZMod 2) (superId (ZMod 2) (ut3GradingB (ZMod 2))) (ut3BGen (ZMod 2)) ∧
    NonUnitalFreeAlgebra.of (R := ZMod 2) (.z 0) *
        NonUnitalFreeAlgebra.of (.z 1) *
        NonUnitalFreeAlgebra.of (.z 2) ∈ superId (ZMod 2) (ut3GradingB (ZMod 2)) ∧
    NonUnitalFreeAlgebra.of (R := ZMod 2) (.z 0) *
        NonUnitalFreeAlgebra.of (.z 1) ∉ superId (ZMod 2) (ut3GradingB (ZMod 2)) := by
  refine ⟨isT2Basis_ut3B (ZMod 2), ?_, ?_⟩
  · exact ut3BGen_subset_superId (ZMod 2) (Or.inl rfl)
  · intro hmem
    let v : SuperVar → UT 3 (ZMod 2)
      | .y _ => 0
      | .z 0 => elemMat (ZMod 2) 0 1 (by decide)
      | .z (_ + 1) => elemMat (ZMod 2) 1 2 (by decide)
    have hv : IsSuperValuation (ut3GradingB (ZMod 2)) v :=
      ⟨fun _ ↦ zero_mem _, fun
        | 0 => mem_ut3GradingB_one_iff.mpr ⟨1, 0, by simp [v]⟩
        | _ + 1 => mem_ut3GradingB_one_iff.mpr ⟨0, 1, by simp [v]⟩⟩
    have heval := hmem v hv
    rw [map_mul, NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of] at heval
    have h02 := congrArg (fun M : UT 3 (ZMod 2) ↦ (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 2) heval
    simp only [v, elemMat_mul_elemMat, ↓reduceDIte, coe_elemMat, Matrix.single_apply_same,
      ZeroMemClass.coe_zero, Matrix.zero_apply] at h02
    exact one_ne_zero h02

/-- Concrete finite-field witness over `ZMod 3`: `ut3BGen (ZMod 3)` is a $T_2$-basis of
`superId (ZMod 3) (ut3GradingB (ZMod 3))`, $z_0 (y_1^3 - y_1) \in \mathrm{superId}$, whereas
$y_1^3 - y_1 \notin \mathrm{superId}$. -/
theorem ut3B_superId_witness_zmod3 :
    IsT2Basis (ZMod 3) (superId (ZMod 3) (ut3GradingB (ZMod 3))) (ut3BGen (ZMod 3)) ∧
    NonUnitalFreeAlgebra.of (R := ZMod 3) (.z 0) *
        (nuPow (NonUnitalFreeAlgebra.of (R := ZMod 3) (.y 1)) 3 -
          NonUnitalFreeAlgebra.of (.y 1)) ∈ superId (ZMod 3) (ut3GradingB (ZMod 3)) ∧
    nuPow (NonUnitalFreeAlgebra.of (R := ZMod 3) (.y 1)) 3 -
        NonUnitalFreeAlgebra.of (.y 1) ∉
      superId (ZMod 3) (ut3GradingB (ZMod 3)) := by
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨isT2Basis_ut3B (ZMod 3), ?_, ?_⟩
  · apply ut3BGen_subset_superId (ZMod 3)
    refine Or.inr (Or.inl ⟨embedY (ZMod 3) (frobDiff (ZMod 3) (NonUnitalFreeAlgebra.of 1)),
      ⟨_, Or.inr rfl, rfl⟩, ?_⟩)
    simp [frobDiff_def, hcard]
  · intro hmem
    let v : SuperVar → UT 3 (ZMod 3)
      | .y _ => elemMat (ZMod 3) 0 2 (by decide)
      | .z _ => 0
    have hv : IsSuperValuation (ut3GradingB (ZMod 3)) v :=
      ⟨fun _ ↦ mem_ut3GradingB_zero_iff.mpr ⟨0, 0, 0, 1, by simp [v]⟩,
       fun _ ↦ zero_mem _⟩
    have heval := hmem v hv
    rw [map_sub, map_nuPow, NonUnitalFreeAlgebra.eval_of, nuPow_eq_pow _ (by decide)] at heval
    have h02 := congrArg (fun M : UT 3 (ZMod 3) ↦ (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) 0 2) heval
    have hpow : (v (.y 1)) ^ 3 = 0 := by
      rw [pow_three, ← mul_assoc]
      simp [v]
    rw [hpow, zero_sub] at h02
    simp only [v, NegMemClass.coe_neg, coe_elemMat, Matrix.neg_apply, Matrix.single_apply_same,
      ZeroMemClass.coe_zero, Matrix.zero_apply, neg_eq_zero] at h02
    exact one_ne_zero h02

end ConcreteWitnessesB

end Papers.arxiv_2105_03359
