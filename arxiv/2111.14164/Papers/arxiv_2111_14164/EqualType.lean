module

public import Papers.arxiv_2111_14164.TwoGenerated

/-!
# Equal-Type Axes, Dimension-Three Bound, and the Main Theorem

Completion of the classification of two-generated primitive axial algebras and proof of the Main
Theorem over a field $F$ of characteristic $\ne 2$, following the second half of Section 2 and the
Main Theorem of Rowen and Segev (`arXiv:2111.14164`).

## Main declarations

- `Papers.arxiv_2111_14164.compLD_mul_comp00_comm`,
  `Papers.arxiv_2111_14164.compL0_sq_eq_comp0D_sq`,
  `Papers.arxiv_2111_14164.compL0_sub_comp0D_eq_symm`
- `Papers.arxiv_2111_14164.equal_type_compLD_sub_comp00`,
  `Papers.arxiv_2111_14164.equal_type_alt_sum_eq_symm`,
  `Papers.arxiv_2111_14164.equal_type_compL0_relations`,
  `Papers.arxiv_2111_14164.equal_type_comp0D_relations`,
  `Papers.arxiv_2111_14164.equal_type_comp00_sq_add_comp0D_sq`,
  `Papers.arxiv_2111_14164.equal_type_compL0_sq_add_compLD_sq`,
  `Papers.arxiv_2111_14164.equal_type_compLD_sq_sub_comp00_sq`,
  `Papers.arxiv_2111_14164.equal_type_identities`
- `Papers.arxiv_2111_14164.equal_type_symm_compLD_formula`,
  `Papers.arxiv_2111_14164.equal_type_symm_comp00_formula`,
  `Papers.arxiv_2111_14164.equal_type_symm_compLD_decomp`,
  `Papers.arxiv_2111_14164.equal_type_symm_comp00_off_pp`,
  `Papers.arxiv_2111_14164.finrank_le_three_of_equal_type_half_coeff`
- `Papers.arxiv_2111_14164.exists_miyamoto_four_le_finrank_adjoin`,
  `Papers.arxiv_2111_14164.exists_miyamoto_adjoin_eq_top_of_finrank_eq_four`,
  `Papers.arxiv_2111_14164.exists_miyamoto_adjoin_eq_top_of_finrank_eq_five`
- `Papers.arxiv_2111_14164.finrank_le_three_of_two_axes`,
  `Papers.arxiv_2111_14164.finrank_adjoin_two_axes_le_three`,
  `Papers.arxiv_2111_14164.isJordanType_of_two_axes`,
  `Papers.arxiv_2111_14164.isJordanType_of_adjoin_primitiveAxes`,
  `Papers.arxiv_2111_14164.IsPrimitiveAxialAlgebra.isJordanType`,
  `Papers.arxiv_2111_14164.IsPrimitiveAxialAlgebra.isPrimitiveAxialAlgebraOfJordanType`

## Source correspondence

- `main.tex` (Introduction and Section 2, lines 417–428, 934–1261):
  - `` (1)–(10) — `compLD_mul_comp00_comm`, `compL0_sq_eq_comp0D_sq`,
    `compL0_sub_comp0D_eq_symm`, `equal_type_compLD_sub_comp00`, `equal_type_alt_sum_eq_symm`,
    `equal_type_compL0_relations`, `equal_type_comp0D_relations`,
    `equal_type_comp00_sq_add_comp0D_sq`, `equal_type_compL0_sq_add_compLD_sq`,
    `equal_type_compLD_sq_sub_comp00_sq`, `equal_type_identities`
  - `` (1)–(5) — `equal_type_symm_compLD_formula`, `equal_type_symm_comp00_formula`,
    `equal_type_symm_compLD_decomp`, `equal_type_symm_comp00_off_pp`,
    `finrank_le_three_of_equal_type_half_coeff`
  - `` (1)–(2) — `exists_miyamoto_four_le_finrank_adjoin`,
    `exists_miyamoto_adjoin_eq_top_of_finrank_eq_four`,
    `exists_miyamoto_adjoin_eq_top_of_finrank_eq_five`
  - `` — `finrank_le_three_of_two_axes`, `finrank_adjoin_two_axes_le_three`
  - Main Theorem (`\begin{MT}` (1)–(2)) — `finrank_le_three_of_two_axes`,
    `isJordanType_of_two_axes`, `isJordanType_of_adjoin_primitiveAxes`,
    `IsPrimitiveAxialAlgebra.isJordanType`,
    `IsPrimitiveAxialAlgebra.isPrimitiveAxialAlgebraOfJordanType`

## Formalization Notes

See `README.md#formalization-notes` (minor typographical note on `Definition 1.1(4)`,
`main.tex` line 399, where $A_{0,\lambda}$ is printed for $A_{0,\delta}$).
-/

public section

namespace Papers.arxiv_2111_14164

/-! ### 1. Characteristic-free equal-eigenvalue identities and subalgebra helpers -/

section SubalgebraFinrank
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]

private lemma finrank_toSubmodule (B : NonUnitalSubalgebra F A) :
    Module.finrank F B.toSubmodule = Module.finrank F B :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end SubalgebraFinrank

section EqualEigenvalueCharFree
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

variable (F) in
private lemma adjoin_restrict_pair_eq_top (u v : A) :
    let B := NonUnitalAlgebra.adjoin F ({u, v} : Set A)
    let u' : B := ⟨u, NonUnitalAlgebra.subset_adjoin F (Set.mem_insert u {v})⟩
    let v' : B := ⟨v, NonUnitalAlgebra.subset_adjoin F
      (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
    NonUnitalAlgebra.adjoin F ({u', v'} : Set B) = ⊤ := by
  intro B u' v'
  let C := NonUnitalAlgebra.adjoin F ({u', v'} : Set B)
  let C' : NonUnitalSubalgebra F A :=
    { carrier := {x : A | ∃ hx : x ∈ B, (⟨x, hx⟩ : B) ∈ C}
      add_mem' := fun ⟨hx, hxC⟩ ⟨hy, hyC⟩ ↦ ⟨B.add_mem hx hy, C.add_mem hxC hyC⟩
      zero_mem' := ⟨B.zero_mem, C.zero_mem⟩
      mul_mem' := fun ⟨hx, hxC⟩ ⟨hy, hyC⟩ ↦ ⟨B.mul_mem hx hy, C.mul_mem hxC hyC⟩
      smul_mem' := fun r _ ⟨hx, hxC⟩ ↦ ⟨B.smul_mem r hx, C.smul_mem r hxC⟩ }
  have hle : B ≤ C' := NonUnitalAlgebra.adjoin_le fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hxv
    · exact ⟨u'.2, NonUnitalAlgebra.subset_adjoin F (Set.mem_insert u' {v'})⟩
    · rw [Set.mem_singleton_iff.mp hxv]
      exact ⟨v'.2, NonUnitalAlgebra.subset_adjoin F
        (Set.mem_insert_of_mem u' (Set.mem_singleton v'))⟩
  rw [eq_top_iff]; rintro ⟨x, hxB⟩ _
  rcases hle hxB with ⟨_, hxC⟩
  exact hxC

/-- If `a` is a primitive axis of symmetric type `(l, l)` and `b` is a primitive axis, then the
$(l, l)$- and $(0, 0)$-components of `b` with respect to `a` commute:
$b_{l,l} b_{0,0} = b_{0,0} b_{l,l}$. -/
theorem compLD_mul_comp00_comm {l l' d' : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l' d' b) :
    compLD ha b * comp00 ha b = comp00 ha b * compLD ha b := by
  have h := (bab_compLD_eq ha hb).2
  rw [show l ^ 2 + l = l + l ^ 2 by ring] at h
  exact (smul_right_injective A ha.left_ne_zero (add_left_cancel (add_right_cancel h))).symm

/-- If `a` is a primitive axis of symmetric type `(l, l)` and `b` is a primitive axis, then the
squares of the $(l, 0)$- and $(0, l)$-components of `b` with respect to `a` coincide:
$b_{l,0}^2 = b_{0,l}^2$. -/
theorem compL0_sq_eq_comp0D_sq {l l' d' : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l' d' b) :
    compL0 ha b * compL0 ha b = comp0D ha b * comp0D ha b :=
  smul_right_injective A ha.left_ne_zero
    (add_left_cancel (add_right_cancel (bab_pp_eq ha hb).2))

/-- If `a` and `b` are primitive axes of the same symmetric type `(l, l)`, then
$b_{l,0} - b_{0,l} = a_{0,l} - a_{l,0}$. -/
theorem compL0_sub_comp0D_eq_symm {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) :
    compL0 ha b - comp0D ha b = comp0D hb a - compL0 hb a := by
  have hab : coeff ha b • a + l • compL0 ha b + l • compLD ha b =
      coeff hb a • b + l • comp0D hb a + l • compLD hb a :=
    (ha.mul_left_eq b).symm.trans (hb.mul_right_eq a)
  have hba : coeff hb a • b + l • compL0 hb a + l • compLD hb a =
      coeff ha b • a + l • comp0D ha b + l • compLD ha b :=
    (hb.mul_left_eq a).symm.trans (ha.mul_right_eq b)
  have h0 : l • ((compL0 ha b - comp0D ha b) - (comp0D hb a - compL0 hb a)) = 0 := by
    calc l • ((compL0 ha b - comp0D ha b) - (comp0D hb a - compL0 hb a))
        = ((coeff ha b • a + l • compL0 ha b + l • compLD ha b) +
            (coeff hb a • b + l • compL0 hb a + l • compLD hb a)) -
          ((coeff hb a • b + l • comp0D hb a + l • compLD hb a) +
            (coeff ha b • a + l • comp0D ha b + l • compLD ha b)) := by module
      _ = 0 := by rw [hab, hba, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left ha.left_ne_zero)

private lemma mem_span_acz_of_compL0_comp0D_eq_zero {l d l' d' : F} {a b w : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤)
    (hwL0 : compL0 ha w = 0) (hw0D : comp0D ha w = 0) :
    w ∈ Submodule.span F (Set.range ![a, comp00 ha b, compLD ha b]) := by
  let W := Submodule.span F (Set.range ![a, comp00 ha b, compLD ha b])
  have hma : a ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hmc : comp00 ha b ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have hmz : compLD ha b ∈ W := Submodule.subset_span ⟨2, rfl⟩
  have htop := span_axis_comps_eq_top ha hb hgen
  have hw_span : w ∈ Submodule.span F
      ({a, comp00 ha b, compL0 ha b, comp0D ha b, compLD ha b} : Set A) := by
    rw [htop]; trivial
  have hproj : comp00 ha w ∈ W ∧ compLD ha w ∈ W := by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨by rw [map_add]; exact add_mem h1 h3,
        by rw [map_add]; exact add_mem h2 h4⟩)
      (fun r _ _ ⟨h1, h2⟩ ↦ ⟨by rw [map_smul]; exact Submodule.smul_mem _ r h1,
        by rw [map_smul]; exact Submodule.smul_mem _ r h2⟩) hw_span
    intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · simp [W.zero_mem]
    · simp [ha.comp00_of_mem_00 (ha.comp00_mem b), ha.compLD_of_mem_00 (ha.comp00_mem b), hmc,
        W.zero_mem]
    · simp [ha.comp00_of_mem_L0 (ha.compL0_mem b), ha.compLD_of_mem_L0 (ha.compL0_mem b),
        W.zero_mem]
    · simp [ha.comp00_of_mem_0D (ha.comp0D_mem b), ha.compLD_of_mem_0D (ha.comp0D_mem b),
        W.zero_mem]
    · simp [ha.comp00_of_mem_LD (ha.compLD_mem b), ha.compLD_of_mem_LD (ha.compLD_mem b), hmz,
        W.zero_mem]
  rw [ha.eq_decomp w, hwL0, hw0D, add_zero, add_zero]
  exact add_mem (add_mem (Submodule.smul_mem _ _ hma) hproj.1) hproj.2

end EqualEigenvalueCharFree

/-! ### 2. Equal-type multiplication table ($l = l' = d = d' = 2\alpha_b = 2\beta_a$) -/

section EqualTypeIdentities
variable {F A : Type*} [Field F] [NeZero (2 : F)] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

private lemma coeff_eq_half_mul {l r : F} (h : l = 2 * r) : r = 2⁻¹ * l := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  rw [h, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

private lemma equal_type_f1 {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    (2 : F)⁻¹ • (a - b) + compL0 ha b + compLD ha b = comp0D hb a + compLD hb a := by
  have hab : coeff ha b • a + l • compL0 ha b + l • compLD ha b =
      coeff hb a • b + l • comp0D hb a + l • compLD hb a :=
    (ha.mul_left_eq b).symm.trans (hb.mul_right_eq a)
  rw [coeff_eq_half_mul hα, coeff_eq_half_mul hβ] at hab
  have h0 : l • ((2 : F)⁻¹ • (a - b) + compL0 ha b + compLD ha b -
      (comp0D hb a + compLD hb a)) = 0 := by
    calc l • ((2 : F)⁻¹ • (a - b) + compL0 ha b + compLD ha b - (comp0D hb a + compLD hb a))
        = ((2⁻¹ * l) • a + l • compL0 ha b + l • compLD ha b) -
            ((2⁻¹ * l) • b + l • comp0D hb a + l • compLD hb a) := by module
      _ = 0 := sub_eq_zero.mpr hab
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left ha.left_ne_zero)

/-- Linear relation $\frac{1}{2} l (b - a) + b_{l,l} - b_{0,0} = a_{l,l} - a_{0,0}$ for two
primitive axes `a` and `b` of type `(l, l)` satisfying $l = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_compLD_sub_comp00 {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    (2⁻¹ * l) • (b - a) + compLD ha b - comp00 ha b = compLD hb a - comp00 hb a := by
  have hf1 := equal_type_f1 ha hb hα hβ
  have hf2 := equal_type_f1 hb ha hβ hα
  have hdb := ha.eq_decomp b; rw [coeff_eq_half_mul hα] at hdb
  have hda := hb.eq_decomp a; rw [coeff_eq_half_mul hβ] at hda
  have h2 : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
    have hne : (2 : F) ≠ 0 := NeZero.ne (2 : F)
    rw [← two_mul, mul_inv_cancel₀ hne]
  refine sub_eq_zero.mp ?_
  calc ((2⁻¹ * l) • (b - a) + compLD ha b - comp00 ha b) - (compLD hb a - comp00 hb a)
      = (((2 : F)⁻¹ • (a - b) + compL0 ha b + compLD ha b) - (comp0D hb a + compLD hb a)) -
          (((2 : F)⁻¹ • (b - a) + compL0 hb a + compLD hb a) - (comp0D ha b + compLD ha b)) +
          (b - ((2⁻¹ * l) • a + comp00 ha b + compL0 ha b + comp0D ha b + compLD ha b)) -
          (a - ((2⁻¹ * l) • b + comp00 hb a + compL0 hb a + comp0D hb a + compLD hb a)) +
          (1 - ((2 : F)⁻¹ + (2 : F)⁻¹)) • (a - b) := by module
    _ = 0 := by
        simp only [sub_eq_zero.mpr hf1, sub_eq_zero.mpr hf2, sub_eq_zero.mpr hdb,
          sub_eq_zero.mpr hda, h2, sub_self, zero_smul, add_zero]

/-- Symmetric relation $\frac{1}{2} l a + b_{0,0} + b_{l,0} - b_{0,l} - b_{l,l} =
\frac{1}{2} l b + a_{0,0} - a_{l,0} + a_{0,l} - a_{l,l}$ for two primitive axes `a` and `b` of
type `(l, l)` satisfying $l = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_alt_sum_eq_symm {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    (2⁻¹ * l) • a + comp00 ha b + compL0 ha b - comp0D ha b - compLD ha b =
      (2⁻¹ * l) • b + comp00 hb a - compL0 hb a + comp0D hb a - compLD hb a := by
  have h1 := equal_type_compLD_sub_comp00 ha hb hα hβ
  have h2 := compL0_sub_comp0D_eq_symm ha hb
  refine sub_eq_zero.mp ?_
  calc ((2⁻¹ * l) • a + comp00 ha b + compL0 ha b - comp0D ha b - compLD ha b) -
        ((2⁻¹ * l) • b + comp00 hb a - compL0 hb a + comp0D hb a - compLD hb a)
      = ((compL0 ha b - comp0D ha b) - (comp0D hb a - compL0 hb a)) -
          (((2⁻¹ * l) • (b - a) + compLD ha b - comp00 ha b) - (compLD hb a - comp00 hb a)) := by
          module
    _ = 0 := by rw [sub_eq_zero.mpr h2, sub_eq_zero.mpr h1, sub_self]

/-- The four $(l, 0)$-component product relations for two primitive axes `a` and `b` of type
`(l, l)` satisfying $l = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_compL0_relations {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    (comp0D ha b * compLD ha b + compLD ha b * comp0D ha b = (2⁻¹ * (1 - l)) • compL0 ha b) ∧
    (compL0 ha b * comp00 ha b + compLD ha b * comp0D ha b = (2 : F)⁻¹ • compL0 ha b) ∧
    (compLD ha b * comp0D ha b - comp00 ha b * compL0 ha b =
      (2⁻¹ * l * (l - 1)) • compL0 ha b) ∧
    (compL0 ha b * comp00 ha b + comp00 ha b * compL0 ha b +
      comp0D ha b * compLD ha b + compLD ha b * comp0D ha b =
      (1 - 2⁻¹ * l ^ 2) • compL0 ha b) := by
  have hα' := coeff_eq_half_mul hα
  have hβ' := coeff_eq_half_mul hβ
  have hsc : 2⁻¹ * l * (1 - l) + l * (l - 2⁻¹ * l) = l * 2⁻¹ := by field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : l • (comp0D ha b * compLD ha b + compLD ha b * comp0D ha b) =
        l • ((2⁻¹ * (1 - l)) • compL0 ha b) := by rw [abb_left_compL0 ha hb, hβ']; module
    exact smul_right_injective A ha.left_ne_zero h
  · have h : l • (compL0 ha b * comp00 ha b + compLD ha b * comp0D ha b) =
        l • ((2 : F)⁻¹ • compL0 ha b) := by
      rw [abb_right_compL0 ha hb, hα', hβ', hsc, mul_smul]
    exact smul_right_injective A ha.left_ne_zero h
  · refine smul_right_injective A ha.left_ne_zero (sub_eq_zero.mp ?_)
    have hbab := (bab_compL0_eq ha hb).2; rw [hα'] at hbab
    calc l • (compLD ha b * comp0D ha b - comp00 ha b * compL0 ha b) -
          l • ((2⁻¹ * l * (l - 1)) • compL0 ha b)
        = (l • (comp0D ha b * compLD ha b) + l • (compLD ha b * comp0D ha b) +
            (2⁻¹ * l * l) • compL0 ha b) -
          ((2⁻¹ * l * l ^ 2) • compL0 ha b + l • (comp00 ha b * compL0 ha b) +
            l • (comp0D ha b * compLD ha b)) := by module
      _ = 0 := sub_eq_zero.mpr hbab.symm
  · have hsq := axis_sq_compL0_eq ha hb; rw [hα'] at hsq
    refine sub_eq_zero.mp ?_
    calc (compL0 ha b * comp00 ha b + comp00 ha b * compL0 ha b +
            comp0D ha b * compLD ha b + compLD ha b * comp0D ha b) -
          (1 - 2⁻¹ * l ^ 2) • compL0 ha b
        = ((2⁻¹ * l * l) • compL0 ha b + compL0 ha b * comp00 ha b +
            comp00 ha b * compL0 ha b + comp0D ha b * compLD ha b +
            compLD ha b * comp0D ha b) - compL0 ha b := by module
      _ = 0 := sub_eq_zero.mpr hsq.symm

/-- The four $(0, l)$-component product relations for two primitive axes `a` and `b` of type
`(l, l)` satisfying $l = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_comp0D_relations {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    (compL0 ha b * compLD ha b + compLD ha b * compL0 ha b = (2⁻¹ * (1 - l)) • comp0D ha b) ∧
    (comp00 ha b * comp0D ha b + compL0 ha b * compLD ha b = (2 : F)⁻¹ • comp0D ha b) ∧
    (compL0 ha b * compLD ha b - comp0D ha b * comp00 ha b =
      (2⁻¹ * l * (l - 1)) • comp0D ha b) ∧
    (comp0D ha b * comp00 ha b + comp00 ha b * comp0D ha b +
      compL0 ha b * compLD ha b + compLD ha b * compL0 ha b =
      (1 - 2⁻¹ * l ^ 2) • comp0D ha b) := by
  have hα' := coeff_eq_half_mul hα
  have hβ' := coeff_eq_half_mul hβ
  have hsc : 2⁻¹ * l * (1 - l) + l * (l - 2⁻¹ * l) = l * 2⁻¹ := by field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : l • (compL0 ha b * compLD ha b + compLD ha b * compL0 ha b) =
        l • ((2⁻¹ * (1 - l)) • comp0D ha b) := by rw [abb_right_comp0D ha hb, hβ']; module
    exact smul_right_injective A ha.left_ne_zero h
  · have h : l • (comp00 ha b * comp0D ha b + compL0 ha b * compLD ha b) =
        l • ((2 : F)⁻¹ • comp0D ha b) := by
      rw [abb_left_comp0D ha hb, hα', hβ', hsc, mul_smul]
    exact smul_right_injective A ha.left_ne_zero h
  · refine smul_right_injective A ha.left_ne_zero (sub_eq_zero.mp ?_)
    have hbab := (bab_comp0D_eq ha hb).2; rw [hα'] at hbab
    calc l • (compL0 ha b * compLD ha b - comp0D ha b * comp00 ha b) -
          l • ((2⁻¹ * l * (l - 1)) • comp0D ha b)
        = (l • (compL0 ha b * compLD ha b) + l • (compLD ha b * compL0 ha b) +
            (2⁻¹ * l * l) • comp0D ha b) -
          ((2⁻¹ * l * l ^ 2) • comp0D ha b + l • (comp0D ha b * comp00 ha b) +
            l • (compLD ha b * compL0 ha b)) := by module
      _ = 0 := sub_eq_zero.mpr hbab
  · have hsq := axis_sq_comp0D_eq ha hb; rw [hα'] at hsq
    refine sub_eq_zero.mp ?_
    calc (comp0D ha b * comp00 ha b + comp00 ha b * comp0D ha b +
            compL0 ha b * compLD ha b + compLD ha b * compL0 ha b) -
          (1 - 2⁻¹ * l ^ 2) • comp0D ha b
        = ((2⁻¹ * l * l) • comp0D ha b + comp00 ha b * comp0D ha b +
            comp0D ha b * comp00 ha b + compL0 ha b * compLD ha b +
            compLD ha b * compL0 ha b) - comp0D ha b := by module
      _ = 0 := sub_eq_zero.mpr hsq.symm

/-- Identity $b_{0,0}^2 + b_{0,l}^2 = \frac{1}{2}(1 + l) b_{0,0}$ for two primitive axes `a` and
`b` of type `(l, l)` satisfying $l = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_comp00_sq_add_comp0D_sq {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    comp00 ha b * comp00 ha b + comp0D ha b * comp0D ha b = (2⁻¹ * (1 + l)) • comp00 ha b := by
  have hsc : -(2⁻¹ * l * (1 - l) - l) = l * (2⁻¹ * (1 + l)) := by field_simp; ring
  have h : l • (comp00 ha b * comp00 ha b + comp0D ha b * comp0D ha b) =
      l • ((2⁻¹ * (1 + l)) • comp00 ha b) := by
    rw [sigmaLeft_pp_eq ha hb, coeff_eq_half_mul hα, coeff_eq_half_mul hβ, sub_self, mul_zero,
      zero_smul, zero_sub, ← neg_smul, hsc, mul_smul]
  exact smul_right_injective A ha.left_ne_zero h

/-- Identity $b_{l,0}^2 + b_{l,l}^2 = \frac{1}{2} l (1 - \frac{1}{2} l) a +
\frac{1}{2}(1 - l) b_{0,0}$ for two primitive axes `a` and `b` of type `(l, l)` satisfying
$l = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_compL0_sq_add_compLD_sq {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    compL0 ha b * compL0 ha b + compLD ha b * compLD ha b =
      (2⁻¹ * l * (1 - 2⁻¹ * l)) • a + (2⁻¹ * (1 - l)) • comp00 ha b := by
  have hsc : 2⁻¹ * l * (2⁻¹ * l * (1 - l) + (l - 2⁻¹ * l)) =
      l * (2⁻¹ * l * (1 - 2⁻¹ * l)) := by field_simp; ring
  have h : l • (compL0 ha b * compL0 ha b + compLD ha b * compLD ha b) =
      l • ((2⁻¹ * l * (1 - 2⁻¹ * l)) • a + (2⁻¹ * (1 - l)) • comp00 ha b) := by
    rw [abb_right_pp ha hb, coeff_eq_half_mul hα, coeff_eq_half_mul hβ, hsc]; module
  exact smul_right_injective A ha.left_ne_zero h

/-- Identity $b_{l,l}^2 - b_{0,0}^2 = \frac{1}{2} l (1 - \frac{1}{2} l) a - l b_{0,0}$ for two
primitive axes `a` and `b` of type `(l, l)` satisfying $l = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_compLD_sq_sub_comp00_sq {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    compLD ha b * compLD ha b - comp00 ha b * comp00 ha b =
      (2⁻¹ * l * (1 - 2⁻¹ * l)) • a - l • comp00 ha b := by
  have h7 := compL0_sq_eq_comp0D_sq ha hb
  have h8 := equal_type_comp00_sq_add_comp0D_sq ha hb hα hβ
  have h9 := equal_type_compL0_sq_add_compLD_sq ha hb hα hβ
  have h2 : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
    have hne : (2 : F) ≠ 0 := NeZero.ne (2 : F)
    rw [← two_mul, mul_inv_cancel₀ hne]
  refine sub_eq_zero.mp ?_
  calc (compLD ha b * compLD ha b - comp00 ha b * comp00 ha b) -
        ((2⁻¹ * l * (1 - 2⁻¹ * l)) • a - l • comp00 ha b)
      = ((compL0 ha b * compL0 ha b + compLD ha b * compLD ha b) -
          ((2⁻¹ * l * (1 - 2⁻¹ * l)) • a + (2⁻¹ * (1 - l)) • comp00 ha b)) -
        ((comp00 ha b * comp00 ha b + comp0D ha b * comp0D ha b) -
          (2⁻¹ * (1 + l)) • comp00 ha b) -
        (compL0 ha b * compL0 ha b - comp0D ha b * comp0D ha b) +
        (1 - ((2 : F)⁻¹ + (2 : F)⁻¹)) • (l • comp00 ha b) := by module
    _ = 0 := by
        simp only [sub_eq_zero.mpr h9, sub_eq_zero.mpr h8, sub_eq_zero.mpr h7, h2,
          sub_self, zero_smul, add_zero]

/-- Complete ten-part multiplication table for two primitive axes `a` of type `(l, d)` and `b` of
type `(l', d')` satisfying $l = l' = d = d' = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_identities {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    (hl' : l = l') (hd : l = d) (hd' : d = d')
    (hα : d' = 2 * coeff ha b) (hβ : 2 * coeff ha b = 2 * coeff hb a) :
    ((2⁻¹ * l) • (b - a) + compLD ha b - comp00 ha b = compLD hb a - comp00 hb a) ∧
    (compL0 ha b - comp0D ha b = comp0D hb a - compL0 hb a) ∧
    ((2⁻¹ * l) • a + comp00 ha b + compL0 ha b - comp0D ha b - compLD ha b =
      (2⁻¹ * l) • b + comp00 hb a - compL0 hb a + comp0D hb a - compLD hb a) ∧
    ((comp0D ha b * compLD ha b + compLD ha b * comp0D ha b = (2⁻¹ * (1 - l)) • compL0 ha b) ∧
      (compL0 ha b * comp00 ha b + compLD ha b * comp0D ha b = (2 : F)⁻¹ • compL0 ha b) ∧
      (compLD ha b * comp0D ha b - comp00 ha b * compL0 ha b =
        (2⁻¹ * l * (l - 1)) • compL0 ha b) ∧
      (compL0 ha b * comp00 ha b + comp00 ha b * compL0 ha b +
        comp0D ha b * compLD ha b + compLD ha b * comp0D ha b =
        (1 - 2⁻¹ * l ^ 2) • compL0 ha b)) ∧
    ((compL0 ha b * compLD ha b + compLD ha b * compL0 ha b = (2⁻¹ * (1 - l)) • comp0D ha b) ∧
      (comp00 ha b * comp0D ha b + compL0 ha b * compLD ha b = (2 : F)⁻¹ • comp0D ha b) ∧
      (compL0 ha b * compLD ha b - comp0D ha b * comp00 ha b =
        (2⁻¹ * l * (l - 1)) • comp0D ha b) ∧
      (comp0D ha b * comp00 ha b + comp00 ha b * comp0D ha b +
        compL0 ha b * compLD ha b + compLD ha b * compL0 ha b =
        (1 - 2⁻¹ * l ^ 2) • comp0D ha b)) ∧
    (compLD ha b * comp00 ha b = comp00 ha b * compLD ha b) ∧
    (compL0 ha b * compL0 ha b = comp0D ha b * comp0D ha b) ∧
    (comp00 ha b * comp00 ha b + comp0D ha b * comp0D ha b = (2⁻¹ * (1 + l)) • comp00 ha b) ∧
    (compL0 ha b * compL0 ha b + compLD ha b * compLD ha b =
      (2⁻¹ * l * (1 - 2⁻¹ * l)) • a + (2⁻¹ * (1 - l)) • comp00 ha b) ∧
    (compLD ha b * compLD ha b - comp00 ha b * comp00 ha b =
      (2⁻¹ * l * (1 - 2⁻¹ * l)) • a - l • comp00 ha b) := by
  subst hl'; subst hd; subst hd'
  have hβ' : l = 2 * coeff hb a := hα.trans hβ
  exact ⟨equal_type_compLD_sub_comp00 ha hb hα hβ',
    compL0_sub_comp0D_eq_symm ha hb,
    equal_type_alt_sum_eq_symm ha hb hα hβ',
    equal_type_compL0_relations ha hb hα hβ',
    equal_type_comp0D_relations ha hb hα hβ',
    compLD_mul_comp00_comm ha hb,
    compL0_sq_eq_comp0D_sq ha hb,
    equal_type_comp00_sq_add_comp0D_sq ha hb hα hβ',
    equal_type_compL0_sq_add_compLD_sq ha hb hα hβ',
    equal_type_compLD_sq_sub_comp00_sq ha hb hα hβ'⟩

/-! ### 3. Decomposition of $a_{l,l}$ and $a_{0,0}$ and impossibility of dimension $\ge 4$ -/

/-- Expression $a_{l,l} = \frac{1}{2}(b - b a) + l^{-1}(b b_{l,l} - b b_{0,0})$ for two primitive
axes `a` and `b` of type `(l, l)` satisfying $l = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_symm_compLD_formula {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    compLD hb a = (2 : F)⁻¹ • (b - b * a) + l⁻¹ • (b * compLD ha b - b * comp00 ha b) := by
  have h1 := congrArg (b * ·) (equal_type_compLD_sub_comp00 ha hb hα hβ).symm
  have hbz' : b * compLD hb a = l • compLD hb a := ((mem_biEigenspace_iff F).mp (hb.compLD_mem a)).1
  have hbc' : b * comp00 hb a = 0 := by
    simpa only [zero_smul] using ((mem_biEigenspace_iff F).mp (hb.comp00_mem a)).1
  rw [mul_sub, hbz', hbc', sub_zero, mul_sub, mul_add, mul_smul_comm, mul_sub, hb.mul_self] at h1
  calc compLD hb a = l⁻¹ • (l • compLD hb a) := by
        rw [smul_smul, inv_mul_cancel₀ ha.left_ne_zero, one_smul]
    _ = l⁻¹ • ((2⁻¹ * l) • (b - b * a) + b * compLD ha b - b * comp00 ha b) := by rw [h1]
    _ = (2 : F)⁻¹ • (b - b * a) + l⁻¹ • (b * compLD ha b - b * comp00 ha b) := by
        rw [show (2⁻¹ * l) • (b - b * a) + b * compLD ha b - b * comp00 ha b =
          (2⁻¹ * l) • (b - b * a) + (b * compLD ha b - b * comp00 ha b) by abel,
          smul_add, smul_smul, show l⁻¹ * (2⁻¹ * l) = (2 : F)⁻¹ * (l⁻¹ * l) by ring,
          inv_mul_cancel₀ ha.left_ne_zero, mul_one]

/-- Expression $a_{0,0} = a_{l,l} + \frac{1}{2} l (a - b) - b_{l,l} + b_{0,0}$ for two primitive
axes `a` and `b` of type `(l, l)` satisfying $l = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_symm_comp00_formula {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    comp00 hb a = compLD hb a + (2⁻¹ * l) • (a - b) - compLD ha b + comp00 ha b := by
  have h1 := equal_type_compLD_sub_comp00 ha hb hα hβ
  refine sub_eq_zero.mp ?_
  calc comp00 hb a - (compLD hb a + (2⁻¹ * l) • (a - b) - compLD ha b + comp00 ha b)
      = ((2⁻¹ * l) • (b - a) + compLD ha b - comp00 ha b) - (compLD hb a - comp00 hb a) := by
          module
    _ = 0 := sub_eq_zero.mpr h1

/-- Decomposition of $a_{l,l}$ with respect to `a` for two primitive axes `a` and `b` of type
`(l, l)` satisfying $l = 2 \alpha_a(b) = 2 \beta_b(a)$: $(a_{l,l})_{l,0} = 0$,
$(a_{l,l})_{0,l} = 0$, $(a_{l,l})_{l,l} = \frac{1}{2} b_{l,l}$,
$\alpha_a(a_{l,l}) a + (a_{l,l})_{0,0} = \frac{1}{2}(1 - \frac{1}{2} l) a - \frac{1}{2} b_{0,0}$,
and $a_{l,l} = \frac{1}{2}(1 - \frac{1}{2} l) a - \frac{1}{2} b_{0,0} + \frac{1}{2} b_{l,l}$. -/
theorem equal_type_symm_compLD_decomp {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    compL0 ha (compLD hb a) = 0 ∧
    comp0D ha (compLD hb a) = 0 ∧
    compLD ha (compLD hb a) = (2 : F)⁻¹ • compLD ha b ∧
    coeff ha (compLD hb a) • a + comp00 ha (compLD hb a) =
      (2⁻¹ * (1 - 2⁻¹ * l)) • a - (2 : F)⁻¹ • comp00 ha b ∧
    compLD hb a = (2⁻¹ * (1 - 2⁻¹ * l)) • a - (2 : F)⁻¹ • comp00 ha b +
      (2 : F)⁻¹ • compLD ha b := by
  let c := comp00 ha b; let x := compL0 ha b; let y := comp0D ha b; let z := compLD ha b
  let z' := compLD hb a
  have hα' := coeff_eq_half_mul hα
  have hl0 : l ≠ 0 := ha.left_ne_zero
  have h2 : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
    have hne : (2 : F) ≠ 0 := NeZero.ne (2 : F)
    rw [← two_mul, mul_inv_cancel₀ hne]
  have hb_dec : b = (2⁻¹ * l) • a + c + x + y + z := by rw [← hα']; exact ha.eq_decomp b
  have hba_sub : b - b * a = c + x + (1 - l) • y + (1 - l) • z := by
    calc b - b * a
        = ((2⁻¹ * l) • a + c + x + y + z) - ((2⁻¹ * l) • a + l • y + l • z) := by
            rw [← hb_dec, ha.mul_right_eq b, hα']
      _ = c + x + (1 - l) • y + (1 - l) • z := by module
  have haz : a * z = l • z := ((mem_biEigenspace_iff F).mp (ha.compLD_mem b)).1
  have hac : a * c = 0 := by
    simpa only [zero_smul] using ((mem_biEigenspace_iff F).mp (ha.comp00_mem b)).1
  have hbz_sub : b * z - b * c =
      (z * z - c * c) + (y * z - x * c) + (x * z - y * c) +
        ((2⁻¹ * l ^ 2) • z + (c * z - z * c)) := by
    calc b * z - b * c
        = ((2⁻¹ * l) • a + c + x + y + z) * z - ((2⁻¹ * l) • a + c + x + y + z) * c := by
            rw [← hb_dec]
      _ = (z * z - c * c) + (y * z - x * c) + (x * z - y * c) +
            ((2⁻¹ * l ^ 2) • z + (c * z - z * c)) := by
            simp only [add_mul, smul_mul_assoc, haz, hac, smul_zero]; module
  obtain ⟨h4i, h4ii, _, _⟩ := equal_type_compL0_relations ha hb hα hβ
  have hyz_xc : y * z - x * c = -(2⁻¹ * l) • x := by
    calc y * z - x * c = (y * z + z * y) - (x * c + z * y) := by abel
      _ = (2⁻¹ * (1 - l)) • x - (2 : F)⁻¹ • x := by rw [h4i, h4ii]
      _ = -(2⁻¹ * l) • x := by module
  have hxz_yc : x * z - y * c = (2⁻¹ * l * (l - 1)) • y :=
    (equal_type_comp0D_relations ha hb hα hβ).2.2.1
  have hcz_zc : c * z - z * c = 0 := sub_eq_zero.mpr (compLD_mul_comp00_comm ha hb).symm
  have hzz_cc : z * z - c * c = (2⁻¹ * l * (1 - 2⁻¹ * l)) • a - l • c :=
    equal_type_compLD_sq_sub_comp00_sq ha hb hα hβ
  have hstar : z' = (2⁻¹ * (1 - 2⁻¹ * l)) • a - (2 : F)⁻¹ • c + (2 : F)⁻¹ • z := by
    rw [show z' = (2 : F)⁻¹ • (b - b * a) + l⁻¹ • (b * z - b * c) from
      equal_type_symm_compLD_formula ha hb hα hβ, hba_sub, hbz_sub, hyz_xc, hxz_yc, hcz_zc,
      hzz_cc, add_zero]
    have hl_inv : l⁻¹ * l = 1 := inv_mul_cancel₀ hl0
    calc (2 : F)⁻¹ • (c + x + (1 - l) • y + (1 - l) • z) +
          l⁻¹ • (((2⁻¹ * l * (1 - 2⁻¹ * l)) • a - l • c) + -(2⁻¹ * l) • x +
            (2⁻¹ * l * (l - 1)) • y + (2⁻¹ * l ^ 2) • z)
        = (2⁻¹ * (l⁻¹ * l) * (1 - 2⁻¹ * l)) • a + ((2 : F)⁻¹ - l⁻¹ * l) • c +
            ((2 : F)⁻¹ - 2⁻¹ * (l⁻¹ * l)) • x +
            (2⁻¹ * (1 - l) + 2⁻¹ * (l⁻¹ * l) * (l - 1)) • y +
            (2⁻¹ * (1 - l) + 2⁻¹ * (l⁻¹ * l) * l) • z := by module
      _ = (2⁻¹ * (1 - 2⁻¹ * l)) • a + ((2 : F)⁻¹ - ((2 : F)⁻¹ + (2 : F)⁻¹)) • c +
            0 + 0 + (2 : F)⁻¹ • z := by
            rw [hl_inv, h2]; module
      _ = (2⁻¹ * (1 - 2⁻¹ * l)) • a - (2 : F)⁻¹ • c + (2 : F)⁻¹ • z := by module
  obtain ⟨hcoeff, hc00, hxL0, hy0D, hzLD⟩ :=
    ha.decomp_unique (ha.comp00_mem z') (neg_mem (Submodule.smul_mem _ _ (ha.comp00_mem b)))
      (ha.compL0_mem z') (zero_mem _) (ha.comp0D_mem z') (zero_mem _)
      (ha.compLD_mem z') (Submodule.smul_mem _ _ (ha.compLD_mem b))
      ((ha.eq_decomp z').symm.trans (by rw [hstar]; abel))
  exact ⟨hxL0, hy0D, hzLD, by rw [hcoeff, hc00]; abel, hstar⟩

/-- Off-$++$ components $(a_{0,0})_{l,0} = -\frac{1}{2} l b_{l,0}$ and
$(a_{0,0})_{0,l} = -\frac{1}{2} l b_{0,l}$ of $a_{0,0}$ with respect to `a` for two primitive axes
`a` and `b` of type `(l, l)` satisfying $l = 2 \alpha_a(b) = 2 \beta_b(a)$. -/
theorem equal_type_symm_comp00_off_pp {l : F} {a b : A} (ha : IsPrimitiveAxis F l l a)
    (hb : IsPrimitiveAxis F l l b) (hα : l = 2 * coeff ha b) (hβ : l = 2 * coeff hb a) :
    compL0 ha (comp00 hb a) = -(2⁻¹ * l) • compL0 ha b ∧
    comp0D ha (comp00 hb a) = -(2⁻¹ * l) • comp0D ha b := by
  obtain ⟨hz'L0, hz'0D, _, _, _⟩ := equal_type_symm_compLD_decomp ha hb hα hβ
  have hc' := equal_type_symm_comp00_formula ha hb hα hβ
  refine ⟨?_, ?_⟩
  · have h := congrArg (compL0 ha) hc'
    simp only [map_add, map_sub, map_smul, hz'L0, ha.compL0_self,
      ha.compL0_of_mem_LD (ha.compLD_mem b), ha.compL0_of_mem_00 (ha.comp00_mem b)] at h
    rw [h]; module
  · have h := congrArg (comp0D ha) hc'
    simp only [map_add, map_sub, map_smul, hz'0D, ha.comp0D_self,
      ha.comp0D_of_mem_LD (ha.compLD_mem b), ha.comp0D_of_mem_00 (ha.comp00_mem b)] at h
    rw [h]; module

/-- If `A` is generated by two primitive axes `a` of type `(l, d)` and `b` of type `(l', d')`
satisfying $l = l' = d = d' = 2 \alpha_a(b) = 2 \beta_b(a)$, then $\dim_F A \le 3$. -/
theorem finrank_le_three_of_equal_type_half_coeff {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤)
    (hl' : l = l') (hd : l = d) (hd' : d = d')
    (hα : d' = 2 * coeff ha b) (hβ : 2 * coeff ha b = 2 * coeff hb a) :
    Module.finrank F A ≤ 3 := by
  subst hl'; subst hd; subst hd'
  have hβ' : l = 2 * coeff hb a := hα.trans hβ
  have hc_L0b : compL0 hb (comp00 ha b) = -(2⁻¹ * l) • compL0 hb a :=
    (equal_type_symm_comp00_off_pp hb ha hβ' hα).1
  have hz_eq : compLD ha b =
      (2⁻¹ * (1 - 2⁻¹ * l)) • b - (2 : F)⁻¹ • comp00 hb a + (2 : F)⁻¹ • compLD hb a :=
    (equal_type_symm_compLD_decomp hb ha hβ' hα).2.2.2.2
  have hz_L0b : compL0 hb (compLD ha b) = 0 := by
    have h := congrArg (compL0 hb) hz_eq
    simpa only [map_add, map_sub, map_smul, hb.compL0_self,
      hb.compL0_of_mem_00 (hb.comp00_mem a), hb.compL0_of_mem_LD (hb.compLD_mem a),
      smul_zero, sub_zero, add_zero] using h
  have hz'_eq := (equal_type_symm_compLD_decomp ha hb hα hβ').2.2.2.2
  have hproj := congrArg (compL0 hb) hz'_eq
  rw [hb.compL0_of_mem_LD (hb.compLD_mem a), map_add, map_sub, map_smul, map_smul, map_smul,
    hc_L0b, hz_L0b, smul_zero, add_zero] at hproj
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  have hx'0 : compL0 hb a = 0 := by
    have h0 : (2 : F)⁻¹ • compL0 hb a = 0 := by
      calc (2 : F)⁻¹ • compL0 hb a
          = ((2 : F)⁻¹ * (1 - (2 : F)⁻¹ * l) - (2 : F)⁻¹ * -((2 : F)⁻¹ * l)) • compL0 hb a := by
              rw [show (2 : F)⁻¹ * (1 - (2 : F)⁻¹ * l) - (2 : F)⁻¹ * -((2 : F)⁻¹ * l) =
                (2 : F)⁻¹ by ring]
        _ = (2⁻¹ * (1 - 2⁻¹ * l)) • compL0 hb a - (2 : F)⁻¹ • -(2⁻¹ * l) • compL0 hb a := by module
        _ = 0 := hproj.symm
    exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero h2)
  by_contra hnot3
  have h4 : 4 ≤ Module.finrank F A := by omega
  exact (dim51_four ha hb hgen h4).2.2.2.1 hx'0

end EqualTypeIdentities

/-! ### 4. Miyamoto generation in dimensions $4$ and $5$ -/

section MiyamotoGeneration
variable {F A : Type*} [Field F] [NeZero (2 : F)] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

private lemma linearIndependent_miyamoto_orbit {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤) (h4 : 4 ≤ Module.finrank F A) :
    LinearIndependent F ![a, miyamotoLeft hb a, miyamotoRight hb a, miyamotoDiag hb a] := by
  obtain ⟨hx, _, _, hx', hy', hz'⟩ := dim51_four ha hb hgen h4
  have hβ_ne : coeff hb a ≠ 0 := fun hβ0 ↦ hx (dim51_three ha hb hβ0).1
  let p' := coeff hb a • b + comp00 hb a
  have hp'_mem : p' ∈ ppSubspace F b :=
    ppSubspace_def F b ▸ add_mem
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)))
      (Submodule.mem_sup_right (hb.comp00_mem a))
  have hp'_ne : p' ≠ 0 := fun hp0 ↦ hβ_ne
    (hb.decomp_unique (hb.comp00_mem a) (zero_mem _) (zero_mem _) (zero_mem _)
      (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _)
      (by simpa [p'] using hp0)).1
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  have h4ne : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [Fintype.linearIndependent_iff]; intro f hf
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hf
  have hcomb : (f 0 + f 1 + f 2 + f 3) • p' + (f 0 - f 1 + f 2 - f 3) • compL0 hb a +
      (f 0 + f 1 - f 2 - f 3) • comp0D hb a + (f 0 - f 1 - f 2 + f 3) • compLD hb a = 0 := by
    calc (f 0 + f 1 + f 2 + f 3) • p' + (f 0 - f 1 + f 2 - f 3) • compL0 hb a +
            (f 0 + f 1 - f 2 - f 3) • comp0D hb a + (f 0 - f 1 - f 2 + f 3) • compLD hb a
        = f 0 • (p' + compL0 hb a + comp0D hb a + compLD hb a) +
          f 1 • (p' + comp0D hb a - compL0 hb a - compLD hb a) +
          f 2 • (p' - comp0D hb a + compL0 hb a - compLD hb a) +
          f 3 • (p' - comp0D hb a - compL0 hb a + compLD hb a) := by module
      _ = f 0 • a + f 1 • miyamotoLeft hb a + f 2 • miyamotoRight hb a +
            f 3 • miyamotoDiag hb a := by
          rw [show p' + compL0 hb a + comp0D hb a + compLD hb a = a from (hb.eq_decomp a).symm,
            ← miyamotoLeft_apply hb a, ← miyamotoRight_apply hb a, ← miyamotoDiag_apply hb a]
      _ = 0 := hf
  obtain ⟨hp0, hx0, hy0, hz0⟩ := hb.pp_decomp_unique
    (Submodule.smul_mem _ _ hp'_mem) (zero_mem _)
    (Submodule.smul_mem _ _ (hb.compL0_mem a)) (zero_mem _)
    (Submodule.smul_mem _ _ (hb.comp0D_mem a)) (zero_mem _)
    (Submodule.smul_mem _ _ (hb.compLD_mem a)) (zero_mem _)
    (by simpa only [add_zero] using hcomb)
  have e0 : f 0 + f 1 + f 2 + f 3 = 0 := (smul_eq_zero.mp hp0).resolve_right hp'_ne
  have e1 : f 0 - f 1 + f 2 - f 3 = 0 := (smul_eq_zero.mp hx0).resolve_right hx'
  have e2 : f 0 + f 1 - f 2 - f 3 = 0 := (smul_eq_zero.mp hy0).resolve_right hy'
  have e3 : f 0 - f 1 - f 2 + f 3 = 0 := (smul_eq_zero.mp hz0).resolve_right hz'
  have hf0 : f 0 = 0 := (mul_eq_zero.mp (by
    calc 4 * f 0 = (f 0 + f 1 + f 2 + f 3) + (f 0 - f 1 + f 2 - f 3) +
          (f 0 + f 1 - f 2 - f 3) + (f 0 - f 1 - f 2 + f 3) := by ring
      _ = 0 := by rw [e0, e1, e2, e3]; ring)).resolve_left h4ne
  have hf1 : f 1 = 0 := (mul_eq_zero.mp (by
    calc 4 * f 1 = (f 0 + f 1 + f 2 + f 3) - (f 0 - f 1 + f 2 - f 3) +
          (f 0 + f 1 - f 2 - f 3) - (f 0 - f 1 - f 2 + f 3) := by ring
      _ = 0 := by rw [e0, e1, e2, e3]; ring)).resolve_left h4ne
  have hf2 : f 2 = 0 := (mul_eq_zero.mp (by
    calc 4 * f 2 = (f 0 + f 1 + f 2 + f 3) + (f 0 - f 1 + f 2 - f 3) -
          (f 0 + f 1 - f 2 - f 3) - (f 0 - f 1 - f 2 + f 3) := by ring
      _ = 0 := by rw [e0, e1, e2, e3]; ring)).resolve_left h4ne
  have hf3 : f 3 = 0 := (mul_eq_zero.mp (by
    calc 4 * f 3 = (f 0 + f 1 + f 2 + f 3) - (f 0 - f 1 + f 2 - f 3) -
          (f 0 + f 1 - f 2 - f 3) + (f 0 - f 1 - f 2 + f 3) := by ring
      _ = 0 := by rw [e0, e1, e2, e3]; ring)).resolve_left h4ne
  intro i; fin_cases i <;> assumption

/-- If `A` is generated by two primitive axes `a` and `b` and $\dim_F A \ge 4$, then there exists
a Miyamoto involution `τ` associated with `b` such that the subalgebra generated by `a` and `τ a`
has dimension at least $4$. -/
theorem exists_miyamoto_four_le_finrank_adjoin {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤) (h4 : 4 ≤ Module.finrank F A) :
    ∃ τ : A ≃ₗ[F] A, IsMiyamotoInvolution hb τ ∧
      4 ≤ Module.finrank F (NonUnitalAlgebra.adjoin F ({a, τ a} : Set A)) := by
  classical
  have : Module.Finite F A := finite_of_two_axes ha hb hgen
  by_contra hnone
  push Not at hnone
  have hmemW : ∀ {τ : A ≃ₗ[F] A}, IsMiyamotoInvolution hb τ →
      τ a ∈ Submodule.span F (Set.range ![a, comp00 ha b, compLD ha b]) := fun {τ} hτ ↦ by
    have hle3 : Module.finrank F (NonUnitalAlgebra.adjoin F ({a, τ a} : Set A)) ≤ 3 := by
      have hlt := hnone τ hτ; omega
    let B := NonUnitalAlgebra.adjoin F ({a, τ a} : Set A)
    have haB : a ∈ B := NonUnitalAlgebra.subset_adjoin F (Set.mem_insert a {τ a})
    have hτaB : τ a ∈ B :=
      NonUnitalAlgebra.subset_adjoin F (Set.mem_insert_of_mem a (Set.mem_singleton (τ a)))
    have hu : IsPrimitiveAxis F l d (⟨a, haB⟩ : B) := ha.restrict haB
    have hv : IsPrimitiveAxis F l d (⟨τ a, hτaB⟩ : B) :=
      (hb.map_of_isMiyamotoInvolution ha hτ).restrict hτaB
    obtain ⟨hx0, hy0⟩ := compL0_comp0D_eq_zero_of_finrank_le_three hu hv
      (adjoin_restrict_pair_eq_top F a (τ a)) hle3
    have hxA : compL0 ha (τ a) = 0 := by
      rw [← coe_compL0_restrict ha haB ⟨τ a, hτaB⟩, hx0, ZeroMemClass.coe_zero]
    have hyA : comp0D ha (τ a) = 0 := by
      rw [← coe_comp0D_restrict ha haB ⟨τ a, hτaB⟩, hy0, ZeroMemClass.coe_zero]
    exact mem_span_acz_of_compL0_comp0D_eq_zero ha hb hgen hxA hyA
  let S4 := Submodule.span F
      (Set.range ![a, miyamotoLeft hb a, miyamotoRight hb a, miyamotoDiag hb a])
  let W := Submodule.span F (Set.range ![a, comp00 ha b, compLD ha b])
  have hsub : S4 ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact hmemW (isMiyamotoInvolution_iff.mpr (Or.inl rfl))
    · exact hmemW (isMiyamotoInvolution_iff.mpr (Or.inr (Or.inl rfl)))
    · exact hmemW (isMiyamotoInvolution_iff.mpr (Or.inr (Or.inr rfl)))
  have hcard4 : Module.finrank F S4 = 4 := by
    simpa using finrank_span_eq_card (linearIndependent_miyamoto_orbit ha hb hgen h4)
  have hcardW : Module.finrank F W ≤ 3 :=
    (finrank_span_le_card (R := F) (Set.range ![a, comp00 ha b, compLD ha b])).trans
      (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
  have hmono : Module.finrank F S4 ≤ Module.finrank F W := Submodule.finrank_mono hsub
  omega

/-- If `A` is generated by two primitive axes `a` and `b` and $\dim_F A = 4$, then there exists a
Miyamoto involution `τ` associated with `b` such that `A` is generated by `a` and `τ a`. -/
theorem exists_miyamoto_adjoin_eq_top_of_finrank_eq_four {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤) (h4 : Module.finrank F A = 4) :
    ∃ τ : A ≃ₗ[F] A, IsMiyamotoInvolution hb τ ∧
      NonUnitalAlgebra.adjoin F ({a, τ a} : Set A) = ⊤ := by
  have : Module.Finite F A := finite_of_two_axes ha hb hgen
  obtain ⟨τ, hτ, hge4⟩ := exists_miyamoto_four_le_finrank_adjoin ha hb hgen (by omega)
  let B := NonUnitalAlgebra.adjoin F ({a, τ a} : Set A)
  have hle4 : Module.finrank F B.toSubmodule ≤ Module.finrank F A := B.toSubmodule.finrank_le
  have heq : Module.finrank F B.toSubmodule = Module.finrank F A := by
    rw [finrank_toSubmodule B] at hle4 ⊢
    change 4 ≤ Module.finrank F B at hge4
    omega
  exact ⟨τ, hτ, NonUnitalSubalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq heq)⟩

/-- If `A` is generated by two primitive axes `a` and `b`, $\dim_F A = 5$, and every subalgebra of
`A` generated by two primitive axes of `A` of the same type has dimension distinct from $4$, then
there exists a Miyamoto involution `τ` associated with `b` such that `A` is generated by `a` and
`τ a`. -/
theorem exists_miyamoto_adjoin_eq_top_of_finrank_eq_five {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤) (h5 : Module.finrank F A = 5)
    (hno4 : ∀ {μ ν : F} {u v : A}, IsPrimitiveAxis F μ ν u → IsPrimitiveAxis F μ ν v →
      Module.finrank F (NonUnitalAlgebra.adjoin F ({u, v} : Set A)) ≠ 4) :
    ∃ τ : A ≃ₗ[F] A, IsMiyamotoInvolution hb τ ∧
      NonUnitalAlgebra.adjoin F ({a, τ a} : Set A) = ⊤ := by
  have : Module.Finite F A := finite_of_two_axes ha hb hgen
  obtain ⟨τ, hτ, hge4⟩ := exists_miyamoto_four_le_finrank_adjoin ha hb hgen (by omega)
  let B := NonUnitalAlgebra.adjoin F ({a, τ a} : Set A)
  have hne4 : Module.finrank F B ≠ 4 := hno4 ha (hb.map_of_isMiyamotoInvolution ha hτ)
  have hle5 : Module.finrank F B.toSubmodule ≤ Module.finrank F A := B.toSubmodule.finrank_le
  have heq : Module.finrank F B.toSubmodule = Module.finrank F A := by
    rw [finrank_toSubmodule B] at hle5 ⊢
    change 4 ≤ Module.finrank F B at hge4
    omega
  exact ⟨τ, hτ, NonUnitalSubalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq heq)⟩

/-! ### 5. The dimension-three theorem and the Main Theorem -/

private lemma not_four_le_finrank_of_same_type {l d : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l d b)
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤) :
    ¬ (4 ≤ Module.finrank F A) := fun h4 ↦ by
  obtain ⟨_, _, hld, hα, hβ⟩ := dim51_five ha hb hgen h4 rfl rfl
  have hle3 := finrank_le_three_of_equal_type_half_coeff ha hb hgen rfl hld rfl hα hβ
  omega

private lemma finrank_ne_four_of_two_axes {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤) :
    Module.finrank F A ≠ 4 := fun h4 ↦ by
  obtain ⟨τ, hτ, hgen'⟩ := exists_miyamoto_adjoin_eq_top_of_finrank_eq_four ha hb hgen h4
  exact not_four_le_finrank_of_same_type ha (hb.map_of_isMiyamotoInvolution ha hτ) hgen'
    (by omega)

/-- Any algebra `A` over a field `F` of characteristic $\ne 2$ generated as a non-unital
`F`-algebra by two primitive axes `a` and `b` (not necessarily of the same type) has dimension at
most $3$ over `F`. -/
theorem finrank_le_three_of_two_axes {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤) :
    Module.finrank F A ≤ 3 := by
  have hle5 := finrank_le_five_of_two_axes ha hb hgen
  have hne4 := finrank_ne_four_of_two_axes ha hb hgen
  have hne5 : Module.finrank F A ≠ 5 := fun h5 ↦ by
    have hno4 : ∀ {μ ν : F} {u v : A}, IsPrimitiveAxis F μ ν u → IsPrimitiveAxis F μ ν v →
        Module.finrank F (NonUnitalAlgebra.adjoin F ({u, v} : Set A)) ≠ 4 :=
      fun {μ ν u v} hu hv ↦ by
        let B := NonUnitalAlgebra.adjoin F ({u, v} : Set A)
        have huB : u ∈ B := NonUnitalAlgebra.subset_adjoin F (Set.mem_insert u {v})
        have hvB : v ∈ B :=
          NonUnitalAlgebra.subset_adjoin F (Set.mem_insert_of_mem u (Set.mem_singleton v))
        exact finrank_ne_four_of_two_axes (hu.restrict huB) (hv.restrict hvB)
          (adjoin_restrict_pair_eq_top F u v)
    obtain ⟨τ, hτ, hgen'⟩ := exists_miyamoto_adjoin_eq_top_of_finrank_eq_five ha hb hgen h5 hno4
    exact not_four_le_finrank_of_same_type ha (hb.map_of_isMiyamotoInvolution ha hτ) hgen'
      (by omega)
  omega

/-- For any two primitive axes `a` and `b` in an algebra `A` over a field `F` of characteristic
$\ne 2$, the non-unital subalgebra generated by `a` and `b` is finite-dimensional of dimension at
most $3$ over `F`. -/
theorem finrank_adjoin_two_axes_le_three {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b) :
    Module.Finite F (NonUnitalAlgebra.adjoin F ({a, b} : Set A)) ∧
      Module.finrank F (NonUnitalAlgebra.adjoin F ({a, b} : Set A)) ≤ 3 := by
  let B := NonUnitalAlgebra.adjoin F ({a, b} : Set A)
  have haB : a ∈ B := NonUnitalAlgebra.subset_adjoin F (Set.mem_insert a {b})
  have hbB : b ∈ B :=
    NonUnitalAlgebra.subset_adjoin F (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have hgenB := adjoin_restrict_pair_eq_top F a b
  exact ⟨finite_of_two_axes (ha.restrict haB) (hb.restrict hbB) hgenB,
    finrank_le_three_of_two_axes (ha.restrict haB) (hb.restrict hbB) hgenB⟩

/-- If `A` is generated as a non-unital `F`-algebra by two primitive axes `a` of type `(l, d)` and
`b` of type `(l', d')` over a field `F` of characteristic $\ne 2$, then both `a` and `b` are of
Jordan type in `A`. -/
theorem isJordanType_of_two_axes {l d l' d' : F} {a b : A}
    (ha : IsPrimitiveAxis F l d a) (hb : IsPrimitiveAxis F l' d' b)
    (hgen : NonUnitalAlgebra.adjoin F ({a, b} : Set A) = ⊤) :
    IsJordanType F l d a ∧ IsJordanType F l' d' b := by
  have h3 := finrank_le_three_of_two_axes ha hb hgen
  exact ⟨isJordanType_of_finrank_le_three ha hb hgen h3,
    isJordanType_of_finrank_le_three hb ha (by rwa [Set.pair_comm]) h3⟩

/-- If an algebra `A` over a field `F` of characteristic $\ne 2$ is generated as a non-unital
`F`-algebra by a set `S` of two-sided primitive axes (not necessarily of the same type), then every
two-sided primitive axis in `A` is of Jordan type. -/
theorem isJordanType_of_adjoin_primitiveAxes {S : Set A}
    (hS : ∀ s ∈ S, ∃ l d : F, IsPrimitiveAxis F l d s)
    (hgen : NonUnitalAlgebra.adjoin F S = ⊤) {l d : F} {a : A}
    (ha : IsPrimitiveAxis F l d a) :
    IsJordanType F l d a := by
  let X : Set A := {x : A | ∃ l' d' : F, IsPrimitiveAxis F l' d' x}
  have hspan : Submodule.span F X = ⊤ := span_primitiveAxes_eq_top hS hgen
  have hX_zero : ∀ b ∈ X, compL0 ha b = 0 ∧ comp0D ha b = 0 := by
    rintro b ⟨l', d', hb⟩
    let B := NonUnitalAlgebra.adjoin F ({a, b} : Set A)
    have haB : a ∈ B := NonUnitalAlgebra.subset_adjoin F (Set.mem_insert a {b})
    have hbB : b ∈ B :=
      NonUnitalAlgebra.subset_adjoin F (Set.mem_insert_of_mem a (Set.mem_singleton b))
    have hgenB := adjoin_restrict_pair_eq_top F a b
    have h3B := finrank_le_three_of_two_axes (ha.restrict haB) (hb.restrict hbB) hgenB
    obtain ⟨hx0, hy0⟩ :=
      compL0_comp0D_eq_zero_of_finrank_le_three (ha.restrict haB) (hb.restrict hbB) hgenB h3B
    exact ⟨by rw [← coe_compL0_restrict ha haB ⟨b, hbB⟩, hx0, ZeroMemClass.coe_zero],
      by rw [← coe_comp0D_restrict ha haB ⟨b, hbB⟩, hy0, ZeroMemClass.coe_zero]⟩
  have hall (v : A) : compL0 ha v = 0 ∧ comp0D ha v = 0 := by
    have hv : v ∈ Submodule.span F X := by rw [hspan]; trivial
    exact Submodule.span_induction hX_zero (by simp)
      (fun _ _ _ _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ ⟨by rw [map_add, h1, h3, add_zero],
        by rw [map_add, h2, h4, add_zero]⟩)
      (fun r _ _ ⟨h1, h2⟩ ↦ ⟨by rw [map_smul, h1, smul_zero],
        by rw [map_smul, h2, smul_zero]⟩) hv
  rw [isJordanType_iff]
  exact ⟨eq_bot_iff.mpr fun v hv ↦ by rw [Submodule.mem_bot, ← ha.compL0_of_mem_L0 hv, (hall v).1],
    eq_bot_iff.mpr fun v hv ↦ by rw [Submodule.mem_bot, ← ha.comp0D_of_mem_0D hv, (hall v).2]⟩

/-- In any primitive axial algebra `A` over a field `F` of characteristic $\ne 2$, every two-sided
primitive axis in `A` is of Jordan type. -/
theorem IsPrimitiveAxialAlgebra.isJordanType (hA : IsPrimitiveAxialAlgebra F A)
    {l d : F} {a : A} (ha : IsPrimitiveAxis F l d a) :
    IsJordanType F l d a := by
  obtain ⟨S, hS, hgen⟩ := (isPrimitiveAxialAlgebra_iff F A).mp hA
  exact isJordanType_of_adjoin_primitiveAxes hS hgen ha

/-- Every primitive axial algebra over a field `F` of characteristic $\ne 2$ (generated by primitive
axes not necessarily of the same type) is a primitive axial algebra of Jordan type. -/
theorem IsPrimitiveAxialAlgebra.isPrimitiveAxialAlgebraOfJordanType
    (hA : IsPrimitiveAxialAlgebra F A) :
    IsPrimitiveAxialAlgebraOfJordanType F A := by
  obtain ⟨S, hS, hgen⟩ := (isPrimitiveAxialAlgebra_iff F A).mp hA
  rw [isPrimitiveAxialAlgebraOfJordanType_iff]
  refine ⟨S, fun s hs ↦ ?_, hgen⟩
  rcases hS s hs with ⟨l, d, hs'⟩
  exact ⟨l, d, hs', hA.isJordanType hs'⟩

end MiyamotoGeneration

end Papers.arxiv_2111_14164
