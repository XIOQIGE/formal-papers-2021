module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Papers.arxiv_2109_00941.Defs
public import Papers.arxiv_2109_00941.Examples

/-!
# Intended-Domain Non-Vacuity and Sharpness Witnesses (`arXiv:2109.00941`)

Joint non-vacuity and sharpness witnesses on genuine non-associative algebras (`Example22i`,
`Example22iiRepaired`) confirming that the standing and theorem hypotheses of Rowen and Segev
(`arXiv:2109.00941`) are jointly inhabited on non-degenerate, non-commutative, non-Jordan,
non-flexible objects.
-/

@[expose] public section

namespace Papers.arxiv_2109_00941

section NonVacuityWitnesses

/-- Joint non-vacuity of `IsPrimitiveAxisOfType` on a 3-dimensional non-Jordan, non-flexible
`ℚ`-algebra (`Example22i ℚ (1 / 2) (1 / 3)`). -/
theorem witness_nonJordan_nonFlexible_axis :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A)
      (_ : SMulCommClass ℚ A A) (_ : IsScalarTower ℚ A A) (a : A),
      IsPrimitiveAxisOfType ℚ a (1 / 2) (1 / 3) ∧
      ¬ IsJordanTypeAxis ℚ a (1 / 2) (1 / 3) ∧
      ¬ IsFlexible A := by
  have h12_0 : (1 / 2 : ℚ) ≠ 0 := by norm_num
  have h12_1 : (1 / 2 : ℚ) ≠ 1 := by norm_num
  have h13_0 : (1 / 3 : ℚ) ≠ 0 := by norm_num
  have h13_1 : (1 / 3 : ℚ) ≠ 1 := by norm_num
  refine ⟨Example22i ℚ (1 / 2) (1 / 3), inferInstance, inferInstance, inferInstance, inferInstance,
    ex1_a, ex1_isPrimitiveAxisOfType h12_0 h12_1 h13_0 h13_1,
    ex1_not_isJordanTypeAxis, ex1_not_isFlexible h12_0⟩

/-- Joint non-vacuity and sharpness (`dim A = 5`) for a 2-generated non-Jordan, non-flexible
axial algebra (`Example22iiRepaired ℚ (1 / 3) (2 / 3)`). -/
theorem witness_fiveDim_twoGenerated_axes :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A)
      (_ : SMulCommClass ℚ A A) (_ : IsScalarTower ℚ A A) (a b : A),
      IsPrimitiveAxisOfType ℚ a (1 / 3) (2 / 3) ∧
      ¬ IsJordanTypeAxis ℚ a (1 / 3) (2 / 3) ∧
      IsIdempotentElem b ∧
      Submodule.span ℚ ({a, b, a * b, b * a, (a * b) * a} : Set A) = ⊤ ∧
      Module.finrank ℚ A = 5 := by
  have h13_0 : (1 / 3 : ℚ) ≠ 0 := by norm_num
  have h13_1 : (1 / 3 : ℚ) ≠ 1 := by norm_num
  have h23_0 : (2 / 3 : ℚ) ≠ 0 := by norm_num
  have h23_1 : (2 / 3 : ℚ) ≠ 1 := by norm_num
  have hsum : (1 / 3 : ℚ) + (2 / 3 : ℚ) = 1 := by norm_num
  refine ⟨Example22iiRepaired ℚ (1 / 3) (2 / 3), inferInstance, inferInstance,
    inferInstance, inferInstance, ex2r_a, ex2r_b,
    ex2r_isPrimitiveAxisOfType h13_0 h13_1 h23_0 h23_1,
    ex2r_not_isJordanTypeAxis,
    ex2r_b_idempotent hsum,
    ?_,
    Example22iiFamily.finrank_eq⟩
  refine top_le_iff.mp ?_
  rw [← ex2r_gen_span_top h13_0 h23_0]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert _ _)))
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

end NonVacuityWitnesses

end Papers.arxiv_2109_00941

end
