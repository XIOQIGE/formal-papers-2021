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

public import Papers.arxiv_2105_03359.SuperidentitiesUT3A
public import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# $T_2$-Basis and Quotient Basis for $UT_3$ with Grading $(\mathcal{A}^{(0)}, \mathcal{A}^{(1)})$

This module completes the formalization of Section 3 of Quispe Urure and Gouveia
(`arXiv:2105.03359v1`) for $UT_3(F)$ equipped with the elementary $\mathbb{Z}_2$-grading
$(\mathcal{A}^{(0)}, \mathcal{A}^{(1)})$ over a finite field $F$, under standard Lean axioms:

1. **Graded subalgebra counterexample and sharp repair for lines 615–618**:
   `ut3ABadSubalgebra`, `ut3ABadGrading`, `y_mul_z_mem_superId_ut3ABadGrading`,
   `y_mul_z_notMem_superId_ut2Grading`, `isEmpty_superAlgEquiv_ut3ABadGrading_ut2Grading` (with
   `ZMod 2` specialization), repaired subalgebra `ut3AGoodSubalgebra`, explicit superalgebra
   isomorphism `ut3AGoodEquivUt2`, and `superId_ut3A_le_superId_ut2`.
2. **Linear independence, $T_2$-basis theorem, and quotient `Module.Basis`**:
   `UT3AParam`, `ut3AParamPoly`, `range_ut3AParamPoly`,
   `linearIndependent_ut3AParamPoly_mod_superId`, `linearIndependent_ut3ABasisSet_mod_superId`,
   `superId_ut3A_eq_idealJ`, `isT2Basis_ut3A`, and `ut3AQuotBasis`.
3. **Concrete finite-field witnesses over `ZMod 2` and `ZMod 3`**:
   `ut3A_superId_witness_zmod2` and `ut3A_superId_witness_zmod3`.

## Main declarations

- `Papers.arxiv_2105_03359.ut3ABadSubalgebra`, `Papers.arxiv_2105_03359.ut3ABadGrading`,
  `Papers.arxiv_2105_03359.y_mul_z_mem_superId_ut3ABadGrading`,
  `Papers.arxiv_2105_03359.y_mul_z_notMem_superId_ut2Grading`,
  `Papers.arxiv_2105_03359.isEmpty_superAlgEquiv_ut3ABadGrading_ut2Grading`,
  `Papers.arxiv_2105_03359.ut3AGoodSubalgebra`, `Papers.arxiv_2105_03359.ut3AGoodEquivUt2`,
  `Papers.arxiv_2105_03359.superId_ut3A_le_superId_ut2`
- `Papers.arxiv_2105_03359.UT3AParam`, `Papers.arxiv_2105_03359.ut3AParamPoly`,
  `Papers.arxiv_2105_03359.linearIndependent_ut3ABasisSet_mod_superId`,
  `Papers.arxiv_2105_03359.superId_ut3A_eq_idealJ`,
  `Papers.arxiv_2105_03359.isT2Basis_ut3A`, `Papers.arxiv_2105_03359.ut3AQuotBasis`
- `Papers.arxiv_2105_03359.ut3A_superId_witness_zmod2`,
  `Papers.arxiv_2105_03359.ut3A_superId_witness_zmod3`

## Source correspondence

- Section 3, Theorem 2 `\label{linear independence of A}` (lines 579–684 of
  `artigoversaofinalarkiv.tex`), building on `Papers.arxiv_2105_03359.SuperidentitiesUT3A`.

## Formalization Notes

- In `arXiv:2105.03359v1`, Section 3, proof of Theorem 2 (lines 615–618), the subspaces
  $\mathcal{C}^{(0)} = \mathrm{span}_F\{e_{22}, e_{33}\}$ and
  $\mathcal{C}^{(1)} = \mathrm{span}_F\{e_{13}\}$ (`{e_{11}, e_{22}}` and `{e_{02}}` in 0-indexed
  `Fin 3`) form an induced graded subalgebra of $(\mathcal{A}^{(0)}, \mathcal{A}^{(1)})$ in which
  $\mathcal{C}^{(0)} \cdot \mathcal{C}^{(1)} = 0$, so $y_1 z_1$ belongs to
  $\mathrm{Id}(\mathcal{C}^{(0)}, \mathcal{C}^{(1)})$ whereas $y_1 z_1 \notin
  \mathrm{Id}^{\mathrm{gr}}(UT_2)$ over every nontrivial ring (`ut3ABadSubalgebra`,
  `isEmpty_superAlgEquiv_ut3ABadGrading_ut2Grading`). Replacing $e_{22}$ by $e_{11}$ yields the
  graded subalgebra $\mathrm{span}_F\{e_{11}, e_{33}\} \oplus \mathrm{span}_F\{e_{13}\}$
  (`ut3AGoodSubalgebra`), which is isomorphic as a superalgebra to $UT_2$ with its canonical
  grading (`ut3AGoodEquivUt2`) and establishes $\mathrm{Id}(\mathcal{A}^{(0)}, \mathcal{A}^{(1)})
  \subseteq \mathrm{Id}^{\mathrm{gr}}(UT_2)$ (`superId_ut3A_le_superId_ut2`).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2105_03359

/-! ### 1. Graded subalgebra counterexample and sharp repair -/

section SubalgebraComparison

private theorem mem_ut3ABadSubmodule_iff {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ (Submodule.span F {elemMat F 1 1 le_rfl, elemMat F 2 2 le_rfl} ⊔
        Submodule.span F {elemMat F 0 2 (by decide)} : Submodule F (UT 3 F)) ↔
      ∃ b c u : F,
        A = b • elemMat F 1 1 le_rfl + c • elemMat F 2 2 le_rfl +
          u • elemMat F 0 2 (by decide) := by
  rw [Submodule.mem_sup]
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_, fun ⟨b, c, u, h⟩ ↦ ?_⟩
  · obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨b, c, u, hxy.symm⟩
  · exact ⟨b • elemMat F 1 1 le_rfl + c • elemMat F 2 2 le_rfl,
      Submodule.mem_span_pair.mpr ⟨b, c, rfl⟩,
      u • elemMat F 0 2 (by decide),
      Submodule.mem_span_singleton.mpr ⟨u, rfl⟩, h.symm⟩

/-- Non-unital subalgebra $\mathcal{C}_{\mathrm{bad}} = \mathrm{span}_F\{e_{11}, e_{22}\} \oplus
\mathrm{span}_F\{e_{02}\}$ of `UT 3 F` (`{e_{22}, e_{33}}` and `{e_{13}}` in 1-indexed matrix
units). -/
def ut3ABadSubalgebra (F : Type*) [CommRing F] : NonUnitalSubalgebra F (UT 3 F) where
  __ := Submodule.span F {elemMat F 1 1 le_rfl, elemMat F 2 2 le_rfl} ⊔
    Submodule.span F {elemMat F 0 2 (by decide)}
  mul_mem' {x y} hx hy := by
    obtain ⟨b₁, c₁, u₁, rfl⟩ := mem_ut3ABadSubmodule_iff.mp hx
    obtain ⟨b₂, c₂, u₂, rfl⟩ := mem_ut3ABadSubmodule_iff.mp hy
    refine mem_ut3ABadSubmodule_iff.mpr ⟨b₁ * b₂, c₁ * c₂, u₁ * c₂, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]

/-- Underlying submodule formula for `ut3ABadSubalgebra`. -/
theorem ut3ABadSubalgebra_def (F : Type*) [CommRing F] :
    (ut3ABadSubalgebra F).toSubmodule =
      Submodule.span F {elemMat F 1 1 le_rfl, elemMat F 2 2 le_rfl} ⊔
        Submodule.span F {elemMat F 0 2 (by decide)} := rfl

/-- Induced $\mathbb{Z}_2$-grading on `ut3ABadSubalgebra F` restricted from `ut3GradingA F`. -/
def ut3ABadGrading (F : Type*) [CommRing F] : ZMod 2 → Submodule F (ut3ABadSubalgebra F) :=
  inducedGrading (ut3GradingA F) (ut3ABadSubalgebra F)

/-- Definitional formula for `ut3ABadGrading`. -/
theorem ut3ABadGrading_def (F : Type*) [CommRing F] :
    ut3ABadGrading F = inducedGrading (ut3GradingA F) (ut3ABadSubalgebra F) := rfl

/-- `ut3ABadSubalgebra F` is an induced graded subalgebra of `(UT 3 F, ut3GradingA F)`. -/
theorem isInducedSuperSubalgebra_ut3ABadSubalgebra (F : Type*) [CommRing F] :
    IsInducedSuperSubalgebra F (ut3GradingA F) (ut3ABadSubalgebra F) := by
  intro A hA
  change A ∈ (ut3ABadSubalgebra F).toSubmodule at hA
  rw [ut3ABadSubalgebra_def] at hA
  obtain ⟨b, c, u, rfl⟩ := mem_ut3ABadSubmodule_iff.mp hA
  refine ⟨b • elemMat F 1 1 le_rfl + c • elemMat F 2 2 le_rfl, ?_,
    mem_ut3GradingA_zero_iff.mpr ⟨0, b, c, 0, by simp⟩,
    u • elemMat F 0 2 (by decide), ?_,
    mem_ut3GradingA_one_iff.mpr ⟨0, u, by simp⟩, rfl⟩
  · change _ ∈ (ut3ABadSubalgebra F).toSubmodule
    rw [ut3ABadSubalgebra_def]
    exact mem_ut3ABadSubmodule_iff.mpr ⟨b, c, 0, by simp⟩
  · change _ ∈ (ut3ABadSubalgebra F).toSubmodule
    rw [ut3ABadSubalgebra_def]
    exact mem_ut3ABadSubmodule_iff.mpr ⟨0, 0, u, by simp⟩

/-- `ut3ABadGrading F` is a $\mathbb{Z}_2$-supergrading on `ut3ABadSubalgebra F`. -/
theorem isSuperGrading_ut3ABadGrading (F : Type*) [CommRing F] :
    IsSuperGrading F (ut3ABadGrading F) :=
  isSuperGrading_inducedGrading (isSuperGrading_ut3GradingA F)
    (isInducedSuperSubalgebra_ut3ABadSubalgebra F)

/-- The monomial $y_0 z_0$ belongs to `superId F (ut3ABadGrading F)` over every commutative ring
`F` because $\mathcal{C}_{\mathrm{bad}}^{(0)} \cdot \mathcal{C}_{\mathrm{bad}}^{(1)} = 0$. -/
theorem y_mul_z_mem_superId_ut3ABadGrading (F : Type*) [CommRing F] :
    NonUnitalFreeAlgebra.of (.y 0) * NonUnitalFreeAlgebra.of (.z 0) ∈
      superId F (ut3ABadGrading F) := by
  intro v hv
  have hy_sub : (v (.y 0) : UT 3 F) ∈ (ut3ABadSubalgebra F).toSubmodule := (v (.y 0)).2
  have hz_sub : (v (.z 0) : UT 3 F) ∈ (ut3ABadSubalgebra F).toSubmodule := (v (.z 0)).2
  rw [ut3ABadSubalgebra_def] at hy_sub hz_sub
  obtain ⟨b₁, c₁, u₁, hy_eq⟩ := mem_ut3ABadSubmodule_iff.mp hy_sub
  obtain ⟨b₂, c₂, u₂, hz_eq⟩ := mem_ut3ABadSubmodule_iff.mp hz_sub
  have hy0 : (v (.y 0) : UT 3 F) ∈ ut3GradingA F 0 := hv.1 0
  have hz1 : (v (.z 0) : UT 3 F) ∈ ut3GradingA F 1 := hv.2 0
  have hu₁ : u₁ = 0 := by
    have h02 := (mem_ut3GradingA_zero_iff_entry.mp hy0).2
    simpa [hy_eq, Matrix.single] using h02
  have hb₂ : b₂ = 0 := by
    have h11 := (mem_ut3GradingA_one_iff_entry.mp hz1).2.1
    simpa [hz_eq, Matrix.single] using h11
  have hc₂ : c₂ = 0 := by
    have h22 := (mem_ut3GradingA_one_iff_entry.mp hz1).2.2.1
    simpa [hz_eq, Matrix.single] using h22
  rw [map_mul, NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of]
  apply Subtype.ext
  change (v (.y 0) : UT 3 F) * (v (.z 0) : UT 3 F) = 0
  rw [hy_eq, hz_eq, hu₁, hb₂, hc₂]
  simp [add_mul]

/-- Over any nontrivial commutative ring `F`, $y_0 z_0$ does not belong to
`superId F (ut2Grading F)`. -/
theorem y_mul_z_notMem_superId_ut2Grading (F : Type*) [CommRing F] [Nontrivial F] :
    NonUnitalFreeAlgebra.of (.y 0) * NonUnitalFreeAlgebra.of (.z 0) ∉
      superId F (ut2Grading F) := by
  intro hmem
  let v : SuperVar → UT 2 F
    | .y _ => elemMat F 0 0 le_rfl
    | .z _ => elemMat F 0 1 (by decide)
  have hv : IsSuperValuation (ut2Grading F) v :=
    ⟨fun _ ↦ mem_ut2Grading_zero_iff.mpr ⟨1, 0, by simp [v]⟩,
     fun _ ↦ elemMat_01_mem_ut2Grading_one F⟩
  have heval := hmem v hv
  rw [map_mul, NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of] at heval
  have h01 := congrArg (fun M : UT 2 F ↦ (M : Matrix (Fin 2) (Fin 2) F) 0 1) heval
  simp only [v, elemMat_mul_elemMat, ↓reduceDIte, coe_elemMat, Matrix.single_apply_same,
    ZeroMemClass.coe_zero, Matrix.zero_apply] at h01
  exact one_ne_zero h01

/-- Over any nontrivial commutative ring `F`, `(ut3ABadSubalgebra F, ut3ABadGrading F)` is not
isomorphic as a $\mathbb{Z}_2$-graded algebra to `(UT 2 F, ut2Grading F)`. -/
theorem isEmpty_superAlgEquiv_ut3ABadGrading_ut2Grading
    (F : Type*) [CommRing F] [Nontrivial F] :
    IsEmpty (SuperAlgEquiv F (ut3ABadGrading F) (ut2Grading F)) :=
  ⟨fun e ↦ y_mul_z_notMem_superId_ut2Grading F
    (e.superId_eq ▸ y_mul_z_mem_superId_ut3ABadGrading F)⟩

/-- Concrete specialization over `ZMod 2`: no `SuperAlgEquiv` exists between `ut3ABadGrading` and
`ut2Grading`. -/
theorem isEmpty_superAlgEquiv_ut3ABadGrading_ut2Grading_zmod2 :
    IsEmpty (SuperAlgEquiv (ZMod 2) (ut3ABadGrading (ZMod 2)) (ut2Grading (ZMod 2))) :=
  isEmpty_superAlgEquiv_ut3ABadGrading_ut2Grading (ZMod 2)

private theorem mem_ut3AGoodSubmodule_iff {F : Type*} [CommRing F] {A : UT 3 F} :
    A ∈ (Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 2 2 le_rfl} ⊔
        Submodule.span F {elemMat F 0 2 (by decide)} : Submodule F (UT 3 F)) ↔
      ∃ a c u : F,
        A = a • elemMat F 0 0 le_rfl + c • elemMat F 2 2 le_rfl +
          u • elemMat F 0 2 (by decide) := by
  rw [Submodule.mem_sup]
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_, fun ⟨a, c, u, h⟩ ↦ ?_⟩
  · obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨a, c, u, hxy.symm⟩
  · exact ⟨a • elemMat F 0 0 le_rfl + c • elemMat F 2 2 le_rfl,
      Submodule.mem_span_pair.mpr ⟨a, c, rfl⟩,
      u • elemMat F 0 2 (by decide),
      Submodule.mem_span_singleton.mpr ⟨u, rfl⟩, h.symm⟩

/-- Repaired non-unital subalgebra $\mathcal{C}_{\mathrm{good}} = \mathrm{span}_F\{e_{00}, e_{22}\}
\oplus \mathrm{span}_F\{e_{02}\}$ of `UT 3 F` (`{e_{11}, e_{33}}` and `{e_{13}}` in 1-indexed
matrix units). -/
def ut3AGoodSubalgebra (F : Type*) [CommRing F] : NonUnitalSubalgebra F (UT 3 F) where
  __ := Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 2 2 le_rfl} ⊔
    Submodule.span F {elemMat F 0 2 (by decide)}
  mul_mem' {x y} hx hy := by
    obtain ⟨a₁, c₁, u₁, rfl⟩ := mem_ut3AGoodSubmodule_iff.mp hx
    obtain ⟨a₂, c₂, u₂, rfl⟩ := mem_ut3AGoodSubmodule_iff.mp hy
    refine mem_ut3AGoodSubmodule_iff.mpr ⟨a₁ * a₂, c₁ * c₂, a₁ * u₂ + u₁ * c₂, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.single]

/-- Underlying submodule formula for `ut3AGoodSubalgebra`. -/
theorem ut3AGoodSubalgebra_def (F : Type*) [CommRing F] :
    (ut3AGoodSubalgebra F).toSubmodule =
      Submodule.span F {elemMat F 0 0 le_rfl, elemMat F 2 2 le_rfl} ⊔
        Submodule.span F {elemMat F 0 2 (by decide)} := rfl

/-- `ut3AGoodSubalgebra F` is an induced graded subalgebra of `(UT 3 F, ut3GradingA F)`. -/
theorem isInducedSuperSubalgebra_ut3AGoodSubalgebra (F : Type*) [CommRing F] :
    IsInducedSuperSubalgebra F (ut3GradingA F) (ut3AGoodSubalgebra F) := by
  intro A hA
  change A ∈ (ut3AGoodSubalgebra F).toSubmodule at hA
  rw [ut3AGoodSubalgebra_def] at hA
  obtain ⟨a, c, u, rfl⟩ := mem_ut3AGoodSubmodule_iff.mp hA
  refine ⟨a • elemMat F 0 0 le_rfl + c • elemMat F 2 2 le_rfl, ?_,
    mem_ut3GradingA_zero_iff.mpr ⟨a, 0, c, 0, by simp⟩,
    u • elemMat F 0 2 (by decide), ?_,
    mem_ut3GradingA_one_iff.mpr ⟨0, u, by simp⟩, rfl⟩
  · change _ ∈ (ut3AGoodSubalgebra F).toSubmodule
    rw [ut3AGoodSubalgebra_def]
    exact mem_ut3AGoodSubmodule_iff.mpr ⟨a, c, 0, by simp⟩
  · change _ ∈ (ut3AGoodSubalgebra F).toSubmodule
    rw [ut3AGoodSubalgebra_def]
    exact mem_ut3AGoodSubmodule_iff.mpr ⟨0, 0, u, by simp⟩

/-- Explicit non-unital `F`-algebra equivalence between `ut3AGoodSubalgebra F` and `UT 2 F`. -/
def ut3AGoodNonUnitalAlgEquiv (F : Type*) [CommRing F] :
    ut3AGoodSubalgebra F ≃ₙₐ[F] UT 2 F where
  toFun X :=
    ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 0 • elemMat F 0 0 le_rfl +
      ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 2 2 • elemMat F 1 1 le_rfl +
      ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 2 • elemMat F 0 1 (by decide)
  invFun M :=
    ⟨(M : Matrix (Fin 2) (Fin 2) F) 0 0 • elemMat F 0 0 le_rfl +
        (M : Matrix (Fin 2) (Fin 2) F) 1 1 • elemMat F 2 2 le_rfl +
        (M : Matrix (Fin 2) (Fin 2) F) 0 1 • elemMat F 0 2 (by decide), by
      change _ ∈ (ut3AGoodSubalgebra F).toSubmodule
      rw [ut3AGoodSubalgebra_def]
      exact mem_ut3AGoodSubmodule_iff.mpr ⟨_, _, _, rfl⟩⟩
  left_inv X := by
    have hX : (X : UT 3 F) ∈ (ut3AGoodSubalgebra F).toSubmodule := X.2
    rw [ut3AGoodSubalgebra_def] at hX
    obtain ⟨a, c, u, hX_eq⟩ := mem_ut3AGoodSubmodule_iff.mp hX
    apply Subtype.ext
    dsimp only
    rw [hX_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  right_inv M := by
    have hM : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
      (mem_UT_iff.mp M.2) (by decide : (0 : Fin 2) < 1)
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single, hM]
  map_mul' X Y := by
    have hX : (X : UT 3 F) ∈ (ut3AGoodSubalgebra F).toSubmodule := X.2
    have hY : (Y : UT 3 F) ∈ (ut3AGoodSubalgebra F).toSubmodule := Y.2
    rw [ut3AGoodSubalgebra_def] at hX hY
    obtain ⟨a₁, c₁, u₁, hX_eq⟩ := mem_ut3AGoodSubmodule_iff.mp hX
    obtain ⟨a₂, c₂, u₂, hY_eq⟩ := mem_ut3AGoodSubmodule_iff.mp hY
    have hXY : ((X * Y : ut3AGoodSubalgebra F) : UT 3 F) = (X : UT 3 F) * (Y : UT 3 F) := rfl
    rw [hXY, hX_eq, hY_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.single]
  map_add' X Y := by
    have hXY : ((X + Y : ut3AGoodSubalgebra F) : UT 3 F) = (X : UT 3 F) + (Y : UT 3 F) := rfl
    rw [hXY]; simp only [Subalgebra.coe_add, Matrix.add_apply, add_smul]; abel
  map_smul' r X := by
    have hrX : ((r • X : ut3AGoodSubalgebra F) : UT 3 F) = r • (X : UT 3 F) := rfl
    rw [hrX]
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, ← smul_smul, smul_add]

/-- Action of `ut3AGoodNonUnitalAlgEquiv F` on `X : ut3AGoodSubalgebra F`. -/
@[simp, grind =]
theorem ut3AGoodNonUnitalAlgEquiv_apply {F : Type*} [CommRing F] (X : ut3AGoodSubalgebra F) :
    ut3AGoodNonUnitalAlgEquiv F X =
      ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 0 • elemMat F 0 0 le_rfl +
        ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 2 2 • elemMat F 1 1 le_rfl +
        ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 2 • elemMat F 0 1 (by decide) := rfl

/-- Explicit $\mathbb{Z}_2$-graded algebra isomorphism between `ut3AGoodSubalgebra F` (equipped
with `inducedGrading (ut3GradingA F) (ut3AGoodSubalgebra F)`) and `(UT 2 F, ut2Grading F)`. -/
def ut3AGoodEquivUt2 (F : Type*) [CommRing F] :
    SuperAlgEquiv F (inducedGrading (ut3GradingA F) (ut3AGoodSubalgebra F)) (ut2Grading F) :=
  SuperAlgEquiv.ofIsSuperGrading
    (isSuperGrading_inducedGrading (isSuperGrading_ut3GradingA F)
      (isInducedSuperSubalgebra_ut3AGoodSubalgebra F))
    (isSuperGrading_ut2Grading F)
    (ut3AGoodNonUnitalAlgEquiv F)
    (fun i {X} hX ↦ by
      fin_cases i
      · change ut3AGoodNonUnitalAlgEquiv F X ∈ ut2Grading F 0
        have h02 : ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 2 = 0 :=
          (mem_ut3GradingA_zero_iff_entry.mp hX).2
        refine mem_ut2Grading_zero_iff.mpr ⟨((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 0,
          ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 2 2, ?_⟩
        rw [ut3AGoodNonUnitalAlgEquiv_apply, h02, zero_smul, add_zero]
      · change ut3AGoodNonUnitalAlgEquiv F X ∈ ut2Grading F 1
        have h00 : ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 :=
          (mem_ut3GradingA_one_iff_entry.mp hX).1
        have h22 : ((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 2 2 = 0 :=
          (mem_ut3GradingA_one_iff_entry.mp hX).2.2.1
        refine mem_ut2Grading_one_iff.mpr ⟨((X : UT 3 F) : Matrix (Fin 3) (Fin 3) F) 0 2, ?_⟩
        rw [ut3AGoodNonUnitalAlgEquiv_apply, h00, h22]
        simp)

/-- Every polynomial superidentity of `(UT 3 F, ut3GradingA F)` is also a polynomial superidentity
of `(UT 2 F, ut2Grading F)`. -/
theorem superId_ut3A_le_superId_ut2 (F : Type*) [CommRing F] :
    superId F (ut3GradingA F) ≤ superId F (ut2Grading F) := by
  let incl : ut3AGoodSubalgebra F →ₙₐ[F] UT 3 F :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← (ut3AGoodEquivUt2 F).superId_eq]
  exact superId_le_of_injective incl
    (isSuperHom_inclusion (ut3GradingA F) (ut3AGoodSubalgebra F)) Subtype.val_injective

end SubalgebraComparison

/-! ### 2. Linear independence, $T_2$-basis theorem, and quotient `Module.Basis` -/

section LinearIndependenceAndBasis

/-- Duplicate-free index type parameterizing `ut3ABasisSet F`. -/
abbrev UT3AParam (F : Type*) [Field F] [Fintype F] : Type :=
  UT2OrdinaryParam F ⊕
    (({e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F} × ℕ ×
        {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) ⊕
      ({e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F} × ℕ ×
        {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F} × QCommParam F))

/-- Canonical evaluation map from `UT3AParam F` onto `ut3ABasisSet F`. -/
noncomputable def ut3AParamPoly (F : Type*) [Field F] [Fintype F] :
    UT3AParam F → NonUnitalFreeAlgebra F SuperVar
  | .inl x => embedY F (ut2OrdinaryOfParam F x)
  | .inr (.inl y) => ut2SuperParamPoly F (.inr y)
  | .inr (.inr (r, j, s, qp)) =>
      fromFreeAlgebra
        (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
          (optFactor (zYIterComm F j
              ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) 1 *
            optFactor (embedY F (qCommOfParam F qp)) 1))

/-- Definitional formula for `ut3AParamPoly`. -/
theorem ut3AParamPoly_def (F : Type*) [Field F] [Fintype F] (p : UT3AParam F) :
    ut3AParamPoly F p = match p with
      | .inl x => embedY F (ut2OrdinaryOfParam F x)
      | .inr (.inl y) => ut2SuperParamPoly F (.inr y)
      | .inr (.inr (r, j, s, qp)) =>
          fromFreeAlgebra
            (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
              (optFactor (zYIterComm F j
                  ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) 1 *
                optFactor (embedY F (qCommOfParam F qp)) 1)) := rfl

@[simp, grind =]
theorem ut3AParamPoly_inl (F : Type*) [Field F] [Fintype F] (x : UT2OrdinaryParam F) :
    ut3AParamPoly F (.inl x) = embedY F (ut2OrdinaryOfParam F x) := rfl

@[simp, grind =]
theorem ut3AParamPoly_inr_inl (F : Type*) [Field F] [Fintype F]
    (y : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F} × ℕ ×
      {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) :
    ut3AParamPoly F (.inr (.inl y)) = ut2SuperParamPoly F (.inr y) := rfl

@[simp, grind =]
theorem ut3AParamPoly_inr_inr (F : Type*) [Field F] [Fintype F]
    (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (j : ℕ)
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) (qp : QCommParam F) :
    ut3AParamPoly F (.inr (.inr (r, j, s, qp))) =
      fromFreeAlgebra
        (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1) *
          (optFactor (zYIterComm F j
              ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) 1 *
            optFactor (embedY F (qCommOfParam F qp)) 1)) := rfl

private theorem fromFreeAlgebra_mul_optFactor_one_one {F : Type*} [CommRing F]
    (A : FreeAlgebra F SuperVar) (z q : NonUnitalFreeAlgebra F SuperVar) :
    fromFreeAlgebra (A * (optFactor z 1 * optFactor q 1)) =
      fromFreeAlgebra (A * optFactor z 1) * q := by
  apply toFreeAlgebra_injective
  have hw1 : FreeAlgebra.wordCoeff (A * optFactor z 1) 1 = 0 := by
    rw [optFactor_one, wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, mul_zero]
  have hw2 : FreeAlgebra.wordCoeff (A * (optFactor z 1 * optFactor q 1)) 1 = 0 := by
    rw [← mul_assoc, wordCoeff_mul_one, hw1, zero_mul]
  rw [toFreeAlgebra_fromFreeAlgebra hw2, map_mul, toFreeAlgebra_fromFreeAlgebra hw1,
    optFactor_one, optFactor_one, mul_assoc]

private theorem fromFreeAlgebra_yPrefix_mul_odd_mem_one {F : Type*} [CommRing F]
    (r : List ℕ) {z : NonUnitalFreeAlgebra F SuperVar} (hz : z ∈ freeSuperGrading F 1) :
    fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor z 1) ∈ freeSuperGrading F 1 := by
  have hFG := isSuperGrading_freeSuperGrading F
  rcases Nat.eq_zero_or_pos r.sum with hr0 | hr_pos
  · rw [yPrefixPoly_eq_one_of_sum_zero SuperVar.y hr0, one_mul, optFactor_one,
      fromFreeAlgebra_toFreeAlgebra]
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
      rw [toFreeAlgebra_fromFreeAlgebra hw_prod, map_mul, optFactor_one,
        embedY_fromFreeAlgebra hwid0, liftYFree_yPrefixPoly, toFreeAlgebra_fromFreeAlgebra hwy0]
    rw [hmul]
    simpa using hFG.mul_mem (embedY_mem_freeSuperGrading_zero F _) hz

/-- The range of `ut3AParamPoly F` is precisely `ut3ABasisSet F`. -/
@[simp]
theorem range_ut3AParamPoly (F : Type*) [Field F] [Fintype F] :
    Set.range (ut3AParamPoly F) = ut3ABasisSet F := by
  ext f
  refine ⟨?_, ?_⟩
  · rintro ⟨x | (⟨r, j, s⟩ | ⟨r, j, s, qp⟩), rfl⟩
    · apply embedY_ut2OrdinaryBasisSet_subset
      refine ⟨ut2OrdinaryOfParam F x, ?_, rfl⟩
      rw [← range_ut2OrdinaryOfParam]
      exact ⟨x, rfl⟩
    · rw [ut3AParamPoly_inr_inl, ut2SuperParamPoly_inr]
      let r_list := (List.range (r.1.support.sup id + 1)).map r.1
      let js := s.1.support.sort (· ≤ ·)
      refine ⟨r_list, j, js, js.map s.1, frobDiff F (NonUnitalFreeAlgebra.of 0), 1, 0,
        (List.length_map _).symm, Finset.sortedLT_sort _, ?_, ?_,
        isOrderedQCommutator_frobDiff_of F 0, Or.inr rfl, Or.inl rfl, by omega, ?_⟩
      · intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact r.2 i
      · intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact s.2 i
      · simp [r_list, js, zIterCommPoly_def, zYIterComm_def]
    · rw [ut3AParamPoly_inr_inr]
      let r_list := (List.range (r.1.support.sup id + 1)).map r.1
      let js := s.1.support.sort (· ≤ ·)
      have hqp : IsOrderedQCommutator F (qCommOfParam F qp) := by
        change qCommOfParam F qp ∈ {q | IsOrderedQCommutator F q}
        rw [← range_qCommOfParam]; exact ⟨qp, rfl⟩
      refine ⟨r_list, j, js, js.map s.1, qCommOfParam F qp, 1, 1,
        (List.length_map _).symm, Finset.sortedLT_sort _, ?_, ?_, hqp,
        Or.inr rfl, Or.inr rfl, by omega, rfl⟩
      · intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact r.2 i
      · intro d hd; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; exact s.2 i
  · rintro ⟨r, j, js, ss, p, θ₁, θ₂, hlen, hsort, hr_lt, hs_lt, hp, rfl | rfl, hθ₂, hpos, rfl⟩
    · simp only [zero_add, optFactor_zero, one_mul] at hpos ⊢
      have hb : fromFreeAlgebra (yPrefixPoly F id r * optFactor p θ₂) ∈
          Set.range (ut2OrdinaryOfParam F) := by
        rw [range_ut2OrdinaryOfParam]
        exact ⟨r, p, θ₂, hr_lt, hp, hθ₂, hpos, rfl⟩
      obtain ⟨x, hx⟩ := hb
      have hw0 : FreeAlgebra.wordCoeff (yPrefixPoly F id r * optFactor p θ₂) 1 = 0 :=
        wordCoeff_one_eq_zero_of_sum_pos id r p θ₂ hpos
      refine ⟨.inl x, ?_⟩
      rw [ut3AParamPoly_inl, hx, embedY_fromFreeAlgebra hw0, map_mul, liftYFree_yPrefixPoly,
        liftYFree_optFactor]
    · let g := fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor (zIterCommPoly F j js ss) 1)
      have hg_mem : g ∈ Set.range (ut2SuperParamPoly F) := by
        rw [range_ut2SuperParamPoly]
        exact ⟨r, j, js, ss, 1, hlen, hsort, hr_lt, hs_lt, Or.inr rfl, by omega, rfl⟩
      obtain ⟨param, hparam⟩ := hg_mem
      have hg_odd : g ∈ freeSuperGrading F 1 :=
        fromFreeAlgebra_yPrefix_mul_odd_mem_one r (zIterCommPoly_mem_freeSuperGrading_one F j js ss)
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
        rcases hθ₂ with rfl | rfl
        · refine ⟨.inr (.inl (er, j', es)), ?_⟩
          simpa [g, zIterCommPoly_def, zYIterComm_def] using hparam
        · obtain ⟨qp, rfl⟩ : p ∈ Set.range (qCommOfParam F) := by rwa [range_qCommOfParam]
          refine ⟨.inr (.inr (er, j', es, qp)), ?_⟩
          rw [ut3AParamPoly_inr_inr, fromFreeAlgebra_mul_optFactor_one_one,
            fromFreeAlgebra_mul_optFactor_one_one]
          change ut2SuperParamPoly F (.inr (er, j', es)) * embedY F (qCommOfParam F qp) =
            g * embedY F (qCommOfParam F qp)
          rw [hparam]

private theorem eval_ut3AParamPoly_inr_inl {F B : Type*} [Field F] [Fintype F] [Ring B]
    [Algebra F B] (v : SuperVar → B)
    (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (j : ℕ)
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) :
    NonUnitalFreeAlgebra.eval v (ut3AParamPoly F (.inr (.inl (r, j, s)))) =
      FreeAlgebra.lift F v
          (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1)) *
        NonUnitalFreeAlgebra.eval v
          (zYIterComm F j
            ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) := by
  let rl := (List.range (r.1.support.sup id + 1)).map r.1
  let zc := zIterCommPoly F j (s.1.support.sort (· ≤ ·)) ((s.1.support.sort (· ≤ ·)).map s.1)
  have hw0 : FreeAlgebra.wordCoeff (yPrefixPoly F SuperVar.y rl * optFactor zc 1) 1 = 0 :=
    wordCoeff_one_eq_zero_of_sum_pos SuperVar.y rl zc 1 (by omega)
  rw [ut3AParamPoly_inr_inl, ut2SuperParamPoly_inr,
    ← lift_toFreeAlgebra v (fromFreeAlgebra (yPrefixPoly F SuperVar.y rl * optFactor zc 1)),
    toFreeAlgebra_fromFreeAlgebra hw0, map_mul, optFactor_one, lift_toFreeAlgebra]
  rfl

private theorem eval_ut3AParamPoly_inr_inr {F B : Type*} [Field F] [Fintype F] [Ring B]
    [Algebra F B] (v : SuperVar → B)
    (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (j : ℕ)
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) (qp : QCommParam F) :
    NonUnitalFreeAlgebra.eval v (ut3AParamPoly F (.inr (.inr (r, j, s, qp)))) =
      FreeAlgebra.lift F v
          (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1)) *
        NonUnitalFreeAlgebra.eval v
          (zYIterComm F j
            ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) *
        NonUnitalFreeAlgebra.eval v (embedY F (qCommOfParam F qp)) := by
  rw [ut3AParamPoly_inr_inr, fromFreeAlgebra_mul_optFactor_one_one, map_mul]
  congr 1
  exact eval_ut3AParamPoly_inr_inl v r j s

private theorem eval_qCommOfParam_field_zero {F : Type*} [Field F] [Fintype F]
    (a : ℕ → F) (qp : QCommParam F) :
    NonUnitalFreeAlgebra.eval a (qCommOfParam F qp) = 0 := by
  have hp : IsOrderedQCommutator F (qCommOfParam F qp) := by
    change qCommOfParam F qp ∈ {q | IsOrderedQCommutator F q}
    rw [← range_qCommOfParam]; exact ⟨qp, rfl⟩
  have hiter0 : ∀ (u : F) (v : F) (n : ℕ), iterCommutator u v n = if n = 0 then u else 0 := by
    intro u v n; induction n with
    | zero => rfl
    | succ n _ =>
      simp only [iterCommutator_succ, Nat.succ_ne_zero, ↓reduceIte, lieBracket_def]
      ring
  rcases hp with ⟨j₁, j₂, js, s₁, s₂, ss, _, _, _, _, _, _, hs₂, _, _, heq⟩ |
      ⟨l₁, lt, _, _, _, heq⟩
  · rw [heq, qCommTypeI_def, map_iterCommutatorSeq, List.map_cons, iterCommutatorSeq_cons,
      NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of, hiter0,
      ite_eq_right (by omega : ¬ s₂ = 0), iterCommutatorSeq_zero_left]
  · rw [heq, qCommTypeII_def, map_iterCommutatorSeq, map_frobDiff, NonUnitalFreeAlgebra.eval_of,
      frobDiff_eq_pow_sub F, FiniteField.pow_card, sub_self, iterCommutatorSeq_zero_left]

private def ut3ATestMat {F : Type*} [CommRing F] (a b c d : F) : UT 3 F :=
  a • elemMat F 0 0 le_rfl + (a + b) • elemMat F 1 1 le_rfl +
    (a + b + c) • elemMat F 2 2 le_rfl + d • elemMat F 1 2 (by decide)

private theorem ut3ATestMat_eq_split {F : Type*} [CommRing F] (a b c d : F) :
    ut3ATestMat a b c d = splitUt3AEven F (a, ut2TestMat F (a + b) c d) := by
  rw [ut3ATestMat, eq_splitUt3AEven]
  congr 2; congr 1; ring

private def ut3ATestVal {F : Type*} [CommRing F] (a b c d : ℕ → F) (j₀ : ℕ) :
    SuperVar → UT 3 F
  | .y i => ut3ATestMat (a i) (b i) (c i) (d i)
  | .z j => if j = j₀ then elemMat F 0 1 (by decide) else 0

private theorem isSuperValuation_ut3ATestVal {F : Type*} [CommRing F]
    (a b c d : ℕ → F) (j₀ : ℕ) :
    IsSuperValuation (ut3GradingA F) (ut3ATestVal a b c d j₀) :=
  ⟨fun _ ↦ mem_ut3GradingA_zero_iff.mpr ⟨_, _, _, _, rfl⟩, fun j ↦ by
    dsimp only [ut3ATestVal]; split_ifs
    · exact elemMat_01_mem_ut3GradingA_one F
    · exact zero_mem _⟩

private theorem eval_prod_apply {F A B : Type*} [CommRing F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] (f : ℕ → A) (g : ℕ → B) (p : NonUnitalFreeAlgebra F ℕ) :
    NonUnitalFreeAlgebra.eval (fun i ↦ (f i, g i)) p =
      (NonUnitalFreeAlgebra.eval f p, NonUnitalFreeAlgebra.eval g p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp; rfl
  | add x y hx hy => simp [hx, hy]
  | single w r =>
    have hw : FreeSemigroup.lift (fun i ↦ (f i, g i)) w =
        (FreeSemigroup.lift f w, FreeSemigroup.lift g w) := by
      induction w using FreeSemigroup.recOnMul with
      | ih1 i => simp
      | ih2 u v hu hv => simp [hu, hv]
    simp [NonUnitalFreeAlgebra.eval_single, hw]

private theorem eval_ut3ATestVal_embedY_qComm {F : Type*} [Field F] [Fintype F]
    (a b c d : ℕ → F) (j₀ : ℕ) (qp : QCommParam F) :
    NonUnitalFreeAlgebra.eval (ut3ATestVal a b c d j₀) (embedY F (qCommOfParam F qp)) =
      qCommCoeff F c d qp • elemMat F 1 2 (by decide) := by
  rw [embedY_def, NonUnitalFreeAlgebra.eval_rename_apply]
  have hvA : ut3ATestVal a b c d j₀ ∘ SuperVar.y =
      splitUt3AEven F ∘ fun i ↦ (a i, ut2TestMat F (a i + b i) (c i) (d i)) :=
    funext fun i ↦ ut3ATestMat_eq_split (a i) (b i) (c i) (d i)
  rw [hvA, ← NonUnitalFreeAlgebra.comp_eval, NonUnitalAlgHom.comp_apply,
    eval_prod_apply, eval_qCommOfParam_field_zero, eval_qCommOfParam_ut2]
  simp [map_smul]

private theorem eval_ut3ATestVal_zYIterComm {F : Type*} [Field F] [Fintype F]
    (a b c d : ℕ → F) (j₀ : ℕ) (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) :
    ∃ β₁ : F,
      NonUnitalFreeAlgebra.eval (ut3ATestVal a b c d j₀)
        (zYIterComm F j₀
          ((s.1.support.sort (· ≤ ·)).zip ((s.1.support.sort (· ≤ ·)).map s.1))) =
        (s.1.prod fun i k ↦ b i ^ k) • elemMat F 0 1 (by decide) +
          β₁ • elemMat F 0 2 (by decide) := by
  have hcomm_step : ∀ (i k : ℕ) (γ β : F),
      ∃ β' : F,
        iterCommutator (γ • elemMat F 0 1 (by decide) + β • elemMat F 0 2 (by decide))
          (ut3ATestMat (a i) (b i) (c i) (d i)) k =
          (γ * b i ^ k) • elemMat F 0 1 (by decide) + β' • elemMat F 0 2 (by decide) := by
    intro i k; induction k with
    | zero => intro γ β; exact ⟨β, by simp⟩
    | succ k ih =>
      intro γ β; obtain ⟨β₀, hβ₀⟩ := ih γ β
      refine ⟨γ * b i ^ k * d i + β₀ * (b i + c i), ?_⟩
      rw [iterCommutator_succ, hβ₀, lieBracket_def]
      ext p q; fin_cases p <;> fin_cases q <;>
        simp [ut3ATestMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single] <;> ring
  rw [zYIterComm_def, map_iterCommutatorSeq, NonUnitalFreeAlgebra.eval_of]
  have hvz : ut3ATestVal a b c d j₀ (.z j₀) =
      (1 : F) • elemMat F 0 1 (by decide) + (0 : F) • elemMat F 0 2 (by decide) := by
    simp [ut3ATestVal]
  rw [hvz]
  have hseq : ∀ (l : List ℕ) (γ β : F),
      ∃ β' : F,
        iterCommutatorSeq (γ • elemMat F 0 1 (by decide) + β • elemMat F 0 2 (by decide))
          (List.map (fun p ↦ (NonUnitalFreeAlgebra.eval (ut3ATestVal a b c d j₀) p.1, p.2))
            (List.map (fun p ↦ (NonUnitalFreeAlgebra.of (R := F) (.y p.1), p.2))
              (l.zip (l.map s.1)))) =
          (γ * (l.map fun i ↦ b i ^ s.1 i).prod) • elemMat F 0 1 (by decide) +
            β' • elemMat F 0 2 (by decide) := by
    intro l; induction l with
    | nil => intro γ β; exact ⟨β, by simp⟩
    | cons i tl ih =>
      intro γ β
      simp only [List.map_cons, List.zip_cons_cons, iterCommutatorSeq_cons,
        NonUnitalFreeAlgebra.eval_of, ut3ATestVal]
      obtain ⟨β₀, hβ₀⟩ := hcomm_step i (s.1 i) γ β
      rw [hβ₀]
      obtain ⟨β', hβ'⟩ := ih (γ * b i ^ s.1 i) β₀
      exact ⟨β', by simpa [mul_assoc] using hβ'⟩
  obtain ⟨β', hβ'⟩ := hseq (s.1.support.sort (· ≤ ·)) 1 0
  refine ⟨β', ?_⟩
  rw [hβ', one_mul, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq, Finsupp.prod]
  rfl

private theorem eval_ut3ATestVal_yPrefix {F : Type*} [Field F] [Fintype F]
    (a b c d : ℕ → F) (j₀ : ℕ) (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F}) (γ β : F) :
    FreeAlgebra.lift F (ut3ATestVal a b c d j₀)
        (yPrefixPoly F SuperVar.y ((List.range (r.1.support.sup id + 1)).map r.1)) *
      (γ • elemMat F 0 1 (by decide) + β • elemMat F 0 2 (by decide)) =
    ((r.1.prod fun i k ↦ a i ^ k) * γ) • elemMat F 0 1 (by decide) +
      ((r.1.prod fun i k ↦ a i ^ k) * β) • elemMat F 0 2 (by decide) := by
  have hy_pow_mul : ∀ (i k : ℕ) (γ₁ β₁ : F),
      ut3ATestMat (a i) (b i) (c i) (d i) ^ k *
        (γ₁ • elemMat F 0 1 (by decide) + β₁ • elemMat F 0 2 (by decide)) =
      (a i ^ k * γ₁) • elemMat F 0 1 (by decide) +
        (a i ^ k * β₁) • elemMat F 0 2 (by decide) := by
    have h1 : ∀ (i : ℕ) (γ₁ β₁ : F),
        ut3ATestMat (a i) (b i) (c i) (d i) *
          (γ₁ • elemMat F 0 1 (by decide) + β₁ • elemMat F 0 2 (by decide)) =
        (a i * γ₁) • elemMat F 0 1 (by decide) + (a i * β₁) • elemMat F 0 2 (by decide) := by
      intro i γ₁ β₁; ext p q; fin_cases p <;> fin_cases q <;>
        simp [ut3ATestMat, Matrix.mul_apply, Matrix.single]
    intro i k; induction k with
    | zero => intro γ₁ β₁; simp
    | succ k ih =>
      intro γ₁ β₁; rw [pow_succ', mul_assoc, ih, h1, pow_succ', mul_assoc, mul_assoc]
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
  have hlist : ∀ (l : List ℕ) (γ₀ β₀ : F),
      (l.map (⇑(FreeAlgebra.lift F (ut3ATestVal a b c d j₀)) ∘
          fun i ↦ FreeAlgebra.ι F (SuperVar.y i) ^ r.1 i)).prod *
        (γ₀ • elemMat F 0 1 (by decide) + β₀ • elemMat F 0 2 (by decide)) =
      ((l.map fun i ↦ a i ^ r.1 i).prod * γ₀) • elemMat F 0 1 (by decide) +
        ((l.map fun i ↦ a i ^ r.1 i).prod * β₀) • elemMat F 0 2 (by decide) := by
    intro l; induction l with
    | nil => intro γ₀ β₀; simp
    | cons i tl ih =>
      intro γ₀ β₀
      rw [List.map_cons, List.prod_cons, Function.comp_apply, map_pow,
        FreeAlgebra.lift_ι_apply, mul_assoc, ih]
      change ut3ATestMat (a i) (b i) (c i) (d i) ^ r.1 i * _ = _
      rw [hy_pow_mul, List.map_cons, List.prod_cons, mul_assoc, mul_assoc]
  rw [hlist (List.range N) γ β]
  have hprod_eq : ((List.range N).map fun i ↦ a i ^ r.1 i).prod =
      r.1.prod (fun i k ↦ a i ^ k) := by
    change ∏ i ∈ Finset.range N, a i ^ r.1 i = ∏ i ∈ r.1.support, a i ^ r.1 i
    refine (Finset.prod_subset (fun i hi ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))) fun i _ hi ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hprod_eq]

private theorem eval_ut3ATestVal_inr_inr_eq {F : Type*} [Field F] [Fintype F]
    (a b c d : ℕ → F) (j₀ : ℕ) (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F})
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) (qp : QCommParam F) :
    NonUnitalFreeAlgebra.eval (ut3ATestVal a b c d j₀)
        (ut3AParamPoly F (.inr (.inr (r, j₀, s, qp)))) =
      ((r.1.prod fun i k ↦ a i ^ k) * (s.1.prod fun i k ↦ b i ^ k) *
        qCommCoeff F c d qp) • elemMat F 0 2 (by decide) := by
  rw [eval_ut3AParamPoly_inr_inr]
  obtain ⟨β₁, hβ₁⟩ := eval_ut3ATestVal_zYIterComm a b c d j₀ s
  rw [hβ₁, eval_ut3ATestVal_yPrefix, eval_ut3ATestVal_embedY_qComm, add_mul,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    elemMat_mul_elemMat, elemMat_mul_elemMat]
  simp [smul_smul, mul_assoc]

private theorem eval_ut3ATestVal_inr_inr_ne {F : Type*} [Field F] [Fintype F]
    (a b c d : ℕ → F) {j j₀ : ℕ} (hne : j ≠ j₀)
    (r : {e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F})
    (s : {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F}) (qp : QCommParam F) :
    NonUnitalFreeAlgebra.eval (ut3ATestVal a b c d j₀)
        (ut3AParamPoly F (.inr (.inr (r, j, s, qp)))) = 0 := by
  have hvz : ut3ATestVal a b c d j₀ (.z j) = 0 := by simp [ut3ATestVal, hne]
  rw [eval_ut3AParamPoly_inr_inr, zYIterComm_def, map_iterCommutatorSeq,
    NonUnitalFreeAlgebra.eval_of, hvz, iterCommutatorSeq_zero_left, mul_zero, zero_mul]

/-- Over a finite field `F`, `ut3AParamPoly F` is `F`-linearly independent modulo
`superId F (ut3GradingA F)`. -/
theorem linearIndependent_ut3AParamPoly_mod_superId (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F ((superId F (ut3GradingA F)).mkQ ∘ ut3AParamPoly F) := by
  classical
  rw [linearIndependent_iff']
  intro S coeff hlin
  have hf_id : (∑ p ∈ S, coeff p • ut3AParamPoly F p) ∈ superId F (ut3GradingA F) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (superId F (ut3GradingA F)).mkQ (∑ p ∈ S, coeff p • ut3AParamPoly F p) = 0
    simpa [map_sum, map_smul] using hlin
  let S₀ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₁ := S.preimage (Sum.inr ∘ Sum.inl)
    (Sum.inr_injective.comp Sum.inl_injective).injOn
  let S₂ := S.preimage (Sum.inr ∘ Sum.inr)
    (Sum.inr_injective.comp Sum.inr_injective).injOn
  have hsplit_S : ∑ p ∈ S, coeff p • ut3AParamPoly F p =
      (∑ x ∈ S₀, coeff (.inl x) • ut3AParamPoly F (.inl x)) +
        (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut3AParamPoly F (.inr (.inl y))) +
        (∑ t ∈ S₂, coeff (.inr (.inr t)) • ut3AParamPoly F (.inr (.inr t))) := by
    let m₀ : Finset (UT3AParam F) := S₀.map ⟨Sum.inl, Sum.inl_injective⟩
    let m₁ : Finset (UT3AParam F) :=
      S₁.map ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩
    let m₂ : Finset (UT3AParam F) :=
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
      ∀ y, NonUnitalFreeAlgebra.eval v (ut3AParamPoly F (.inr (.inl y))) = 0 := by
    intro v hvz ⟨r, j, s⟩
    rw [eval_ut3AParamPoly_inr_inl, zYIterComm_def, map_iterCommutatorSeq,
      NonUnitalFreeAlgebra.eval_of, hvz, iterCommutatorSeq_zero_left, mul_zero]
  have eval_z_zero_t : ∀ (v : SuperVar → UT 3 F), (∀ j, v (.z j) = 0) →
      ∀ t, NonUnitalFreeAlgebra.eval v (ut3AParamPoly F (.inr (.inr t))) = 0 := by
    intro v hvz ⟨r, j, s, qp⟩
    rw [eval_ut3AParamPoly_inr_inr, zYIterComm_def, map_iterCommutatorSeq,
      NonUnitalFreeAlgebra.eval_of, hvz, iterCommutatorSeq_zero_left, mul_zero, zero_mul]
  -- Step 1: all coefficients in `S₀` vanish.
  have hc_S₀ : ∀ x ∈ S₀, coeff (.inl x) = 0 := by
    let f₀Y : NonUnitalFreeAlgebra F ℕ := ∑ x ∈ S₀, coeff (.inl x) • ut2OrdinaryOfParam F x
    have hf₀Y_id : f₀Y ∈ NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ := by
      rw [NonUnitalAlgebra.mem_ordinaryTIdeal_iff, NonUnitalAlgebra.satisfiesPoly_iff]
      intro u
      let v : SuperVar → UT 3 F
        | .y i => ut2ToUt3AEven F (u i)
        | .z _ => 0
      have hv : IsSuperValuation (ut3GradingA F) v :=
        ⟨fun i ↦ ut2ToUt3AEven_mem_zero (u i), fun _ ↦ zero_mem _⟩
      have heval := hf_id v hv
      rw [hsplit_S, map_add, map_add] at heval
      have hg₀_z : NonUnitalFreeAlgebra.eval v
          (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut3AParamPoly F (.inr (.inl y))) = 0 := by
        rw [map_sum]; refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [map_smul, eval_z_zero_y v (fun _ ↦ rfl), smul_zero]
      have hg₁_z : NonUnitalFreeAlgebra.eval v
          (∑ t ∈ S₂, coeff (.inr (.inr t)) • ut3AParamPoly F (.inr (.inr t))) = 0 := by
        rw [map_sum]; refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [map_smul, eval_z_zero_t v (fun _ ↦ rfl), smul_zero]
      rw [hg₀_z, hg₁_z, add_zero, add_zero] at heval
      have hf₀_eq : NonUnitalFreeAlgebra.eval v
          (∑ x ∈ S₀, coeff (.inl x) • ut3AParamPoly F (.inl x)) =
          ut2ToUt3AEven F (NonUnitalFreeAlgebra.eval u f₀Y) := by
        have hsum_eq : (∑ x ∈ S₀, coeff (.inl x) • ut3AParamPoly F (.inl x)) = embedY F f₀Y := by
          simp [f₀Y, map_sum, map_smul]
        rw [hsum_eq, embedY_def, NonUnitalFreeAlgebra.eval_rename_apply]
        have hcomp : v ∘ SuperVar.y = ut2ToUt3AEven F ∘ u := rfl
        rw [hcomp, ← NonUnitalFreeAlgebra.comp_eval, NonUnitalAlgHom.comp_apply]
      rw [hf₀_eq] at heval
      exact ut2ToUt3AEven_injective F (heval.trans (map_zero _).symm)
    have hmk0 : (NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ f₀Y = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hf₀Y_id
    have hsum0 : ∑ x ∈ S₀, coeff (.inl x) •
        ((NonUnitalAlgebra.ordinaryTIdeal F (UT 2 F) ℕ).mkQ ∘ ut2OrdinaryOfParam F) x = 0 := by
      simpa [f₀Y, map_sum, map_smul] using hmk0
    exact linearIndependent_iff'.mp (linearIndependent_ut2OrdinaryOfParam_mod_ordinaryTIdeal F)
      S₀ (fun x ↦ coeff (.inl x)) hsum0
  have hf₁_id :
      (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut3AParamPoly F (.inr (.inl y))) +
        (∑ t ∈ S₂, coeff (.inr (.inr t)) • ut3AParamPoly F (.inr (.inr t))) ∈
      superId F (ut3GradingA F) := by
    have hf₀_zero : (∑ x ∈ S₀, coeff (.inl x) • ut3AParamPoly F (.inl x)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [hc_S₀ x hx]
    rwa [hsplit_S, hf₀_zero, zero_add] at hf_id
  -- Step 2: all coefficients in `S₁` vanish via `superId_ut3A_le_superId_ut2`.
  have hc_S₁ : ∀ y ∈ S₁, coeff (.inr (.inl y)) = 0 := by
    have hf₁_ut2 := superId_ut3A_le_superId_ut2 F hf₁_id
    have hg₁_ut2 : (∑ t ∈ S₂, coeff (.inr (.inr t)) • ut3AParamPoly F (.inr (.inr t))) ∈
        superId F (ut2Grading F) := by
      refine Submodule.sum_mem _ fun ⟨r, j, s, qp⟩ _ ↦ ?_
      refine Submodule.smul_mem _ _ ?_
      rw [ut3AParamPoly_inr_inr, fromFreeAlgebra_mul_optFactor_one_one]
      have hqp : IsOrderedQCommutator F (qCommOfParam F qp) := by
        change qCommOfParam F qp ∈ {q | IsOrderedQCommutator F q}
        rw [← range_qCommOfParam]; exact ⟨qp, rfl⟩
      exact (isT2Ideal_superId (isSuperGrading_ut2Grading F)).1 _ _
        (embedY_mem_superId_ut2_of_isOrderedQCommutator hqp)
    have hg₀_ut2 : (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut3AParamPoly F (.inr (.inl y))) ∈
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
      (∑ t ∈ S₂, coeff (.inr (.inr t)) • ut3AParamPoly F (.inr (.inr t))) ∈
      superId F (ut3GradingA F) := by
    have hg₀_zero : (∑ y ∈ S₁, coeff (.inr (.inl y)) • ut3AParamPoly F (.inr (.inl y))) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [hc_S₁ y hy]
    rwa [hg₀_zero, zero_add] at hf₁_id
  -- Step 3: all coefficients in `S₂` vanish via 3×3 test-matrix evaluations.
  intro p hp
  rcases p with x | (y | ⟨r₀, j₀, s₀, qp₀⟩)
  · exact hc_S₀ x (Finset.mem_preimage.mpr hp)
  · exact hc_S₁ y (Finset.mem_preimage.mpr hp)
  · have ht₀ : (r₀, j₀, s₀, qp₀) ∈ S₂ := Finset.mem_preimage.mpr hp
    let Sj := S₂.filter fun t ↦ t.2.1 = j₀
    let key : ({e : ℕ →₀ ℕ // ∀ i, e i < Fintype.card F} × ℕ ×
        {s : ℕ →₀ ℕ // ∀ i, s i < Fintype.card F} × QCommParam F) →
        ((ℕ ⊕ ℕ) →₀ ℕ) × QCommParam F :=
      fun t ↦ (t.1.1.mapDomain Sum.inl + t.2.2.1.1.mapDomain Sum.inr, t.2.2.2)
    have hkey_inl : ∀ t i, (key t).1 (.inl i) = t.1.1 i := fun t i ↦ by
      dsimp only [key]
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    have hkey_inr : ∀ t i, (key t).1 (.inr i) = t.2.2.1.1 i := fun t i ↦ by
      dsimp only [key]
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]
    have hkey_inj : Set.InjOn key ↑Sj := by
      rintro ⟨r₁, j₁, s₁, q₁⟩ ht₁ ⟨r₂, j₂, s₂, q₂⟩ ht₂ h12
      have hj₁ : j₁ = j₀ := (Finset.mem_filter.mp ht₁).2
      have hj₂ : j₂ = j₀ := (Finset.mem_filter.mp ht₂).2
      have hfst := (Prod.mk.inj h12).1
      have hq : q₁ = q₂ := (Prod.mk.inj h12).2
      have hr : r₁ = r₂ := Subtype.ext <| Finsupp.ext fun i ↦ by
        have hi : (key (r₁, j₁, s₁, q₁)).1 (.inl i) = (key (r₂, j₂, s₂, q₂)).1 (.inl i) :=
          DFunLike.congr_fun hfst (.inl i)
        rwa [hkey_inl, hkey_inl] at hi
      have hs : s₁ = s₂ := Subtype.ext <| Finsupp.ext fun i ↦ by
        have hi : (key (r₁, j₁, s₁, q₁)).1 (.inr i) = (key (r₂, j₂, s₂, q₂)).1 (.inr i) :=
          DFunLike.congr_fun hfst (.inr i)
        rwa [hkey_inr, hkey_inr] at hi
      subst hj₁ hj₂ hr hs hq; rfl
    let T := Sj.image key
    let α : ((ℕ ⊕ ℕ) →₀ ℕ) × QCommParam F → F := fun z ↦
      if hz : ∃ t ∈ Sj, key t = z then coeff (.inr (.inr hz.choose)) else 0
    have hα_apply : ∀ t ∈ Sj, α (key t) = coeff (.inr (.inr t)) := fun t ht ↦ by
      have hex : ∃ u ∈ Sj, key u = key t := ⟨t, ht, rfl⟩
      simp only [α, dite_eq_left hex]
      rw [hkey_inj hex.choose_spec.1 ht hex.choose_spec.2]
    have hdeg : ∀ z ∈ T, ∀ u : ℕ ⊕ ℕ, z.1 u < Fintype.card F := by
      intro z hz u; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
      cases u with
      | inl i => rw [hkey_inl]; exact t.1.2 i
      | inr i => rw [hkey_inr]; exact t.2.2.1.2 i
    have heval : ∀ (w : ℕ ⊕ ℕ → F) (c d : ℕ → F),
        ∑ z ∈ T, α z * z.1.prod (fun u k ↦ w u ^ k) * qCommCoeff F c d z.2 = 0 := by
      intro w c d
      let a : ℕ → F := w ∘ Sum.inl
      let b : ℕ → F := w ∘ Sum.inr
      have heval_g₁ := hg₁_id (ut3ATestVal a b c d j₀) (isSuperValuation_ut3ATestVal a b c d j₀)
      rw [map_sum] at heval_g₁
      have hterm_eval : ∀ t ∈ Sj,
          NonUnitalFreeAlgebra.eval (ut3ATestVal a b c d j₀)
            (coeff (.inr (.inr t)) • ut3AParamPoly F (.inr (.inr t))) =
          (coeff (.inr (.inr t)) * (t.1.1.prod fun i k ↦ a i ^ k) *
            (t.2.2.1.1.prod fun i k ↦ b i ^ k) * qCommCoeff F c d t.2.2.2) •
              elemMat F 0 2 (by decide) := by
        rintro ⟨r, j, s, qp⟩ ht
        have hj : j = j₀ := (Finset.mem_filter.mp ht).2
        subst hj
        rw [map_smul, eval_ut3ATestVal_inr_inr_eq, smul_smul]
        congr 1; ring
      have hfilter_sum :
          ∑ t ∈ S₂, NonUnitalFreeAlgebra.eval (ut3ATestVal a b c d j₀)
            (coeff (.inr (.inr t)) • ut3AParamPoly F (.inr (.inr t))) =
          (∑ t ∈ Sj, coeff (.inr (.inr t)) * (t.1.1.prod fun i k ↦ a i ^ k) *
            (t.2.2.1.1.prod fun i k ↦ b i ^ k) * qCommCoeff F c d t.2.2.2) •
              elemMat F 0 2 (by decide) := by
        rw [Finset.sum_smul]
        have hsub : ∑ t ∈ S₂, NonUnitalFreeAlgebra.eval (ut3ATestVal a b c d j₀)
              (coeff (.inr (.inr t)) • ut3AParamPoly F (.inr (.inr t))) =
            ∑ t ∈ Sj, NonUnitalFreeAlgebra.eval (ut3ATestVal a b c d j₀)
              (coeff (.inr (.inr t)) • ut3AParamPoly F (.inr (.inr t))) := by
          refine (Finset.sum_subset (Finset.filter_subset _ _)
            fun ⟨r, j, s, qp⟩ ht hnot ↦ ?_).symm
          have hj_ne : j ≠ j₀ := fun hEq ↦ hnot (Finset.mem_filter.mpr ⟨ht, hEq⟩)
          rw [map_smul, eval_ut3ATestVal_inr_inr_ne a b c d hj_ne, smul_zero]
        rw [hsub]
        exact Finset.sum_congr rfl hterm_eval
      rw [hfilter_sum] at heval_g₁
      have h02 := congrArg (fun M : UT 3 F ↦ (M : Matrix (Fin 3) (Fin 3) F) 0 2) heval_g₁
      simp only [SetLike.val_smul, coe_elemMat, Matrix.smul_apply, Matrix.single_apply_same,
        smul_eq_mul, mul_one, ZeroMemClass.coe_zero, Matrix.zero_apply] at h02
      rw [Finset.sum_image hkey_inj]
      have hcongr : ∑ t ∈ Sj, α (key t) * (key t).1.prod (fun u k ↦ w u ^ k) *
            qCommCoeff F c d (key t).2 =
          ∑ t ∈ Sj, coeff (.inr (.inr t)) * (t.1.1.prod fun i k ↦ a i ^ k) *
            (t.2.2.1.1.prod fun i k ↦ b i ^ k) * qCommCoeff F c d t.2.2.2 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hα_apply t ht]
        congr 1
        rw [mul_assoc]; congr 1
        dsimp only [key]
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_mapDomain_index_inj Sum.inl_injective,
          Finsupp.prod_mapDomain_index_inj Sum.inr_injective]
        rfl
      rwa [hcongr]
    have hzero := eq_zero_of_sum_prod_qCommCoeff_eq_zero α hdeg heval
      (key (r₀, j₀, s₀, qp₀))
      (Finset.mem_image_of_mem key (Finset.mem_filter.mpr ⟨ht₀, rfl⟩))
    rwa [hα_apply (r₀, j₀, s₀, qp₀) (Finset.mem_filter.mpr ⟨ht₀, rfl⟩)] at hzero

/-- `ut3AParamPoly F` is injective on `UT3AParam F`. -/
theorem ut3AParamPoly_injective (F : Type*) [Field F] [Fintype F] :
    Function.Injective (ut3AParamPoly F) :=
  Function.Injective.of_comp (linearIndependent_ut3AParamPoly_mod_superId F).injective

/-- Canonical bijection between `UT3AParam F` and `ut3ABasisSet F`. -/
noncomputable def ut3AParamEquiv (F : Type*) [Field F] [Fintype F] :
    UT3AParam F ≃ ut3ABasisSet F :=
  (Equiv.ofInjective _ (ut3AParamPoly_injective F)).trans
    (Set.equivOfEq (range_ut3AParamPoly F))

@[simp, grind =]
theorem coe_ut3AParamEquiv_apply {F : Type*} [Field F] [Fintype F] (p : UT3AParam F) :
    (ut3AParamEquiv F p : NonUnitalFreeAlgebra F SuperVar) = ut3AParamPoly F p := by
  simp [ut3AParamEquiv]

/-- Over a finite field `F`, `ut3ABasisSet F` is `F`-linearly independent modulo
`superId F (ut3GradingA F)`. -/
theorem linearIndependent_ut3ABasisSet_mod_superId (F : Type*) [Field F] [Fintype F] :
    LinearIndependent F
      ((superId F (ut3GradingA F)).mkQ ∘ Subtype.val : ut3ABasisSet F → _) := by
  refine (linearIndependent_equiv' (ut3AParamEquiv F) ?_).mp
    (linearIndependent_ut3AParamPoly_mod_superId F)
  ext p; simp

/-- `Submodule.span F (ut3ABasisSet F)` is disjoint from `superId F (ut3GradingA F)`. -/
theorem disjoint_span_ut3ABasisSet_superId (F : Type*) [Field F] [Fintype F] :
    Disjoint (Submodule.span F (ut3ABasisSet F)) (superId F (ut3GradingA F)) := by
  have hdisj := Submodule.range_ker_disjoint (linearIndependent_ut3ABasisSet_mod_superId F)
  rwa [Subtype.range_coe, Submodule.ker_mkQ] at hdisj

/-- Over a finite field `F`, `superId F (ut3GradingA F)` equals `idealJ F`. -/
theorem superId_ut3A_eq_idealJ (F : Type*) [Field F] [Fintype F] :
    superId F (ut3GradingA F) = idealJ F := by
  refine le_antisymm ?_ (idealJ_le_superId F)
  intro f hf
  have htop := span_ut3ABasisSet_mod_idealJ_eq_top F
  rw [← Submodule.map_span] at htop
  obtain ⟨f', hf'_span, hf'_eq⟩ := Submodule.mem_map.mp
    (htop.symm ▸ Submodule.mem_top : (idealJ F).mkQ f ∈ _)
  have hsub_J : f - f' ∈ idealJ F := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (idealJ F).mkQ (f - f') = 0
    rw [map_sub, hf'_eq, sub_self]
  have hf'_id : f' ∈ superId F (ut3GradingA F) := by
    have h := sub_mem hf (idealJ_le_superId F hsub_J)
    rwa [sub_sub_cancel] at h
  have hf'_zero : f' = 0 :=
    (disjoint_span_ut3ABasisSet_superId F).le_bot ⟨hf'_span, hf'_id⟩
  simpa [hf'_zero] using hsub_J

/-- Over a finite field `F`, `ut3AGen F` is a $T_2$-basis of `superId F (ut3GradingA F)`. -/
theorem isT2Basis_ut3A (F : Type*) [Field F] [Fintype F] :
    IsT2Basis F (superId F (ut3GradingA F)) (ut3AGen F) :=
  superId_ut3A_eq_idealJ F

/-- Linear `F`-basis of $F\langle Y \cup Z\rangle / \mathrm{Id}(\mathcal{A}^{(0)},
\mathcal{A}^{(1)})$ indexed by `ut3ABasisSet F`. -/
noncomputable def ut3AQuotBasis (F : Type*) [Field F] [Fintype F] :
    Module.Basis (ut3ABasisSet F) F
      (NonUnitalFreeAlgebra F SuperVar ⧸ superId F (ut3GradingA F)) :=
  Module.Basis.mk (linearIndependent_ut3ABasisSet_mod_superId F) (by
    rw [Set.range_comp, Subtype.range_coe, superId_ut3A_eq_idealJ F,
      span_ut3ABasisSet_mod_idealJ_eq_top F])

/-- Action of `ut3AQuotBasis F` on a basis element `f : ut3ABasisSet F`. -/
@[simp, grind =]
theorem ut3AQuotBasis_apply {F : Type*} [Field F] [Fintype F] (f : ut3ABasisSet F) :
    ut3AQuotBasis F f = Submodule.Quotient.mk f.1 :=
  Module.Basis.mk_apply _ _ f

end LinearIndependenceAndBasis

/-! ### 3. Concrete finite-field witnesses over `ZMod 2` and `ZMod 3` -/

section ConcreteWitnesses

/-- Concrete finite-field witness over `ZMod 2` for `(UT 3 (ZMod 2), ut3GradingA (ZMod 2))`:
`ut3AGen (ZMod 2)` is a $T_2$-basis of `superId`, $[y_0, y_1] z_0$ belongs to `superId`, whereas
the reversed product $z_0 [y_0, y_1]$ does not belong to `superId`. -/
theorem ut3A_superId_witness_zmod2 :
    IsT2Basis (ZMod 2) (superId (ZMod 2) (ut3GradingA (ZMod 2))) (ut3AGen (ZMod 2)) ∧
    lieBracket (NonUnitalFreeAlgebra.of (R := ZMod 2) (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)) *
        NonUnitalFreeAlgebra.of (.z 0) ∈ superId (ZMod 2) (ut3GradingA (ZMod 2)) ∧
    NonUnitalFreeAlgebra.of (R := ZMod 2) (.z 0) *
        lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)) ∉
      superId (ZMod 2) (ut3GradingA (ZMod 2)) := by
  refine ⟨isT2Basis_ut3A (ZMod 2), ?_, ?_⟩
  · apply ut3AGen_subset_superId (ZMod 2)
    refine Or.inr (Or.inl ⟨_, ⟨_, Or.inl rfl, ?_⟩, rfl⟩)
    simp
  · intro hmem
    let v : SuperVar → UT 3 (ZMod 2)
      | .y 0 => elemMat (ZMod 2) 1 1 le_rfl
      | .y (_ + 1) => elemMat (ZMod 2) 1 2 (by decide)
      | .z _ => elemMat (ZMod 2) 0 1 (by decide)
    have hv : IsSuperValuation (ut3GradingA (ZMod 2)) v :=
      ⟨fun | 0 => mem_ut3GradingA_zero_iff.mpr ⟨0, 1, 0, 0, by simp [v]⟩
           | _ + 1 => mem_ut3GradingA_zero_iff.mpr ⟨0, 0, 0, 1, by simp [v]⟩,
       fun _ ↦ elemMat_01_mem_ut3GradingA_one (ZMod 2)⟩
    have heval := hmem v hv
    rw [map_mul, map_lieBracket, NonUnitalFreeAlgebra.eval_of, NonUnitalFreeAlgebra.eval_of,
      NonUnitalFreeAlgebra.eval_of, lieBracket_def] at heval
    have h02 := congrArg (fun M : UT 3 (ZMod 2) ↦ (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 2) heval
    simp only [v, elemMat_mul_elemMat, ↓reduceDIte, Fin.reduceEq, sub_zero, coe_elemMat,
      Matrix.single_apply_same, ZeroMemClass.coe_zero, Matrix.zero_apply] at h02
    exact one_ne_zero h02

/-- Concrete finite-field witness over `ZMod 3`: `ut3AGen (ZMod 3)` is a $T_2$-basis of
`superId (ZMod 3) (ut3GradingA (ZMod 3))`, $(y_1^3 - y_1) z_0 \in \mathrm{superId}$, whereas
$y_1^3 - y_1 \notin \mathrm{superId}$. -/
theorem ut3A_superId_witness_zmod3 :
    IsT2Basis (ZMod 3) (superId (ZMod 3) (ut3GradingA (ZMod 3))) (ut3AGen (ZMod 3)) ∧
    (nuPow (NonUnitalFreeAlgebra.of (R := ZMod 3) (.y 1)) 3 -
          NonUnitalFreeAlgebra.of (.y 1)) *
        NonUnitalFreeAlgebra.of (.z 0) ∈ superId (ZMod 3) (ut3GradingA (ZMod 3)) ∧
    nuPow (NonUnitalFreeAlgebra.of (R := ZMod 3) (.y 1)) 3 -
        NonUnitalFreeAlgebra.of (.y 1) ∉
      superId (ZMod 3) (ut3GradingA (ZMod 3)) := by
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨isT2Basis_ut3A (ZMod 3), ?_, ?_⟩
  · apply ut3AGen_subset_superId (ZMod 3)
    refine Or.inr (Or.inl ⟨embedY (ZMod 3) (frobDiff (ZMod 3) (NonUnitalFreeAlgebra.of 1)),
      ⟨_, Or.inr rfl, rfl⟩, ?_⟩)
    simp [frobDiff_def, hcard]
  · intro hmem
    let v : SuperVar → UT 3 (ZMod 3)
      | .y _ => elemMat (ZMod 3) 1 2 (by decide)
      | .z _ => 0
    have hv : IsSuperValuation (ut3GradingA (ZMod 3)) v :=
      ⟨fun _ ↦ mem_ut3GradingA_zero_iff.mpr ⟨0, 0, 0, 1, by simp [v]⟩,
       fun _ ↦ zero_mem _⟩
    have heval := hmem v hv
    rw [map_sub, map_nuPow, NonUnitalFreeAlgebra.eval_of, nuPow_eq_pow _ (by decide)] at heval
    have h12 := congrArg (fun M : UT 3 (ZMod 3) ↦ (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) 1 2) heval
    have hpow : (v (.y 1)) ^ 3 = 0 := by
      rw [pow_three, ← mul_assoc]
      simp [v]
    rw [hpow, zero_sub] at h12
    simp only [v, NegMemClass.coe_neg, coe_elemMat, Matrix.neg_apply, Matrix.single_apply_same,
      ZeroMemClass.coe_zero, Matrix.zero_apply, neg_eq_zero] at h12
    exact one_ne_zero h12

end ConcreteWitnesses

end Papers.arxiv_2105_03359
