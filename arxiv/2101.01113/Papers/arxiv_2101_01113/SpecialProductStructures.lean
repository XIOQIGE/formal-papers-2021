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

public import Papers.arxiv_2101_01113.ProductStructures

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Special Product Structures on $3$-Bihom-Lie Algebras

This module formalizes Sections 3.3–3.5 of Juan Li, Ying Hou, and Liangyun Chen, *Product and
complex structures on 3-Bihom-Lie algebras* (`arXiv:2101.01113v1`), over a field `K` (assuming
`NeZero (2 : K)` for eigenspace decomposition characterizations):

1. **Abelian product structures**: `Bihom3LieAlgebra.IsAbelianProductStructure`, implication to
   `IsProductStructure`, and decomposition `L = L₁ ⊕ L₂` into non-trivial abelian Bihom
   subalgebras (`exists_abelianProductStructure_iff`).
2. **Strong abelian product structures**: `Bihom3LieAlgebra.IsStrongAbelianProductStructure`,
   implication to `IsAbelianProductStructure`, all six mixed-bracket inclusions, and
   `exists_strongAbelianProductStructure_iff`.
3. **Perfect product structures**: `Bihom3LieAlgebra.IsPerfectProductStructure`, implication to
   `IsProductStructure`, all six mixed-bracket inclusions, `exists_perfectProductStructure_iff`,
   and the repaired `IsStrictProductStructure.isPerfectProductStructure` for surjective `α, β`.

## Main declarations

- `Bihom3LieAlgebra.IsAbelianProductStructure`, `exists_abelianProductStructure_iff`: abelian
  product structures and direct sums of non-trivial abelian Bihom subalgebras.
- `Bihom3LieAlgebra.IsStrongAbelianProductStructure`, `exists_strongAbelianProductStructure_iff`:
  strong abelian product structures and closed mixed-bracket decompositions.
- `Bihom3LieAlgebra.IsPerfectProductStructure`, `exists_perfectProductStructure_iff`,
  `IsStrictProductStructure.isPerfectProductStructure`: perfect product structures,
  parity-swapping decompositions, and the strict-to-perfect implication.

## Source correspondence

From `main.tex` (Sections 3.3–3.5, `arXiv:2101.01113v1`):
- Prop. 3.7 (`\label{3.7}`, l. 237), Def. 3.8 (l. 259), Cor. 3.9 (`\label{cor3.9}`, l. 264):
  `IsAbelianProductStructure.isProductStructure`, `IsAbelianProductStructure`,
  `exists_abelianProductStructure_iff`.
- Prop. 3.10 (`\label{re}`, l. 291), Rem. 3.11 (l. 324), Def. 3.12 (l. 328), Cor. 3.13 (l. 333):
  `IsStrongAbelianProductStructure.isAbelianProductStructure`, `bracket_plus_plus_minus_mem`,
  `bracket_minus_minus_plus_mem`, Remark 3.11 mixed-bracket inclusions,
  `IsStrongAbelianProductStructure`, `exists_strongAbelianProductStructure_iff`.
- Prop. 3.14 (`\label{3.13}`, l. 341), Rem. 3.15 (l. 366), Def. 3.16 (l. 370), Cor. 3.17 (l. 375),
  Cor. 3.18 (l. 384, repaired): `IsPerfectProductStructure.isProductStructure`,
  `bracket_plus_plus_minus_mem`, `bracket_minus_minus_plus_mem`, Remark 3.15 inclusions,
  `IsPerfectProductStructure`, `exists_perfectProductStructure_iff`,
  `IsStrictProductStructure.isPerfectProductStructure`.

## Formalization notes

1. In Corollary 3.18 (`main.tex`, lines 384–386), the source omits
   surjectivity of `α` and `β`. Without surjectivity, a $3$-Bihom-Lie algebra with `α = β = 0`
   satisfies Bihom-skewsymmetry and $3$-Bihom-Jacobi trivially; taking `V = K²` with `E(e₁) = e₁`,
   `E(e₂) = -e₂`, and `[e₁, e₂, e₁] = e₁` (zero elsewhere) gives a strict product structure with
   `E[e₁, e₂, e₁] ≠ [E e₁, E e₂, E e₁]` when `char K ≠ 2`. Adding `Function.Surjective L.alpha`
   and `Function.Surjective L.beta` repairs Corollary 3.18 (without `NeZero (2 : K)`).
2. The eigenspace decomposition `L = L₊ ⊕ L₋` and scalar cancellation by `2` and `4` in
   Proposition 3.10 (part 1) and Corollaries 3.9, 3.13, and 3.17 require `NeZero (2 : K)`.
-/

public section

namespace Papers.arxiv_2101_01113

universe u v

namespace Bihom3LieAlgebra

section Helpers

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private theorem mem_plusSubalgebra [NeZero (2 : K)] {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hP : L.IsProductStructure E) {x : V} :
    x ∈ IsProductStructure.plusSubalgebra hP ↔ x ∈ plusSubmodule E := by
  rw [← BihomSubalgebra.mem_toSubmodule, IsProductStructure.plusSubalgebra_toSubmodule]

private theorem mem_minusSubalgebra [NeZero (2 : K)] {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hP : L.IsProductStructure E) {y : V} :
    y ∈ IsProductStructure.minusSubalgebra hP ↔ y ∈ minusSubmodule E := by
  rw [← BihomSubalgebra.mem_toSubmodule, IsProductStructure.minusSubalgebra_toSubmodule]

private theorem eq_zero_of_eq_neg_three [NeZero (2 : K)] {a : V}
    (h : a = -a - a - a) : a = 0 := by
  apply cancel_four_smul (K := K)
  have heq : a + a + a + a = 0 := by
    nth_rw 1 [h]
    abel
  calc
    (4 : K) • a = a + a + a + a := by module
    _ = 0 := heq
    _ = (4 : K) • (0 : V) := by simp

private theorem eq_zero_of_eq_three [NeZero (2 : K)] {a : V}
    (h : a = a + a + a) : a = 0 := by
  apply cancel_two_smul (K := K)
  have heq : a + a = 0 := by
    calc
      a + a = (a + a + a) + a - (a + a) := by abel
      _ = a + a - (a + a) := by rw [← h]
      _ = 0 := sub_self _
  rw [two_smul, heq, smul_zero]

private theorem bracket_eq_abelian_of_isCompl {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    {S₁ S₂ : Submodule K V} (hcompl : IsCompl S₁ S₂)
    (hE₁ : ∀ x ∈ S₁, E x = x) (hE₂ : ∀ y ∈ S₂, E y = -y)
    (hAb₁ : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₁, ∀ x₃ ∈ S₁, L.bracket x₁ x₂ x₃ = 0)
    (hAb₂ : ∀ y₁ ∈ S₂, ∀ y₂ ∈ S₂, ∀ y₃ ∈ S₂, L.bracket y₁ y₂ y₃ = 0) :
    ∀ x y z : V,
      L.bracket x y z =
        -L.bracket x (E y) (E z) - L.bracket (E x) y (E z) - L.bracket (E x) (E y) z :=
  trilinear_eq_of_isCompl hcompl _ fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ x₃ hx₃ y₃ hy₃ ↦ by
    simp only [map_add, hE₁ _ hx₁, hE₁ _ hx₂, hE₁ _ hx₃, hE₂ _ hy₁, hE₂ _ hy₂, hE₂ _ hy₃,
      map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      hAb₁ x₁ hx₁ x₂ hx₂ x₃ hx₃, hAb₂ y₁ hy₁ y₂ hy₂ y₃ hy₃]
    abel

end Helpers

/-! ### 1. Abelian Product Structures -/

section Abelian

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- An *abelian product structure* on a $3$-Bihom-Lie algebra `L` is an almost product structure
`E` satisfying `[x, y, z] = -[x, Ey, Ez] - [Ex, y, Ez] - [Ex, Ey, z]` for all `x, y, z`. -/
@[expose] def IsAbelianProductStructure (L : Bihom3LieAlgebra K V) (E : Module.End K V) : Prop :=
  L.IsAlmostProductStructure E ∧
  ∀ x y z : V,
    L.bracket x y z =
      -L.bracket x (E y) (E z) - L.bracket (E x) y (E z) - L.bracket (E x) (E y) z

/-- Definitional unfolding of `Bihom3LieAlgebra.IsAbelianProductStructure`. -/
theorem isAbelianProductStructure_def (L : Bihom3LieAlgebra K V) (E : Module.End K V) :
    L.IsAbelianProductStructure E =
      (L.IsAlmostProductStructure E ∧
        ∀ x y z : V,
          L.bracket x y z =
            -L.bracket x (E y) (E z) - L.bracket (E x) y (E z) - L.bracket (E x) (E y) z) :=
  rfl

/-- Characterization of `Bihom3LieAlgebra.IsAbelianProductStructure`. -/
@[simp, grind =]
theorem isAbelianProductStructure_iff (L : Bihom3LieAlgebra K V) (E : Module.End K V) :
    L.IsAbelianProductStructure E ↔
      L.IsAlmostProductStructure E ∧
      ∀ x y z : V,
        L.bracket x y z =
          -L.bracket x (E y) (E z) - L.bracket (E x) y (E z) - L.bracket (E x) (E y) z :=
  Iff.rfl

/-- Every abelian product structure on a $3$-Bihom-Lie algebra is a product structure. -/
theorem IsAbelianProductStructure.isProductStructure {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsAbelianProductStructure E) :
    L.IsProductStructure E := by
  refine ⟨hE.1, fun x y z ↦ ?_⟩
  have hsq : ∀ w : V, E (E w) = w := apply_sq_eq_self_of_sq_eq_one hE.1.1
  have h1 := hE.2 (E x) (E y) (E z)
  rw [hsq, hsq, hsq] at h1
  have h2 := congrArg E (hE.2 x y z)
  simp only [map_sub, map_neg] at h2
  rw [h2, h1]
  abel

section CharNeTwo

variable [NeZero (2 : K)]

/-- The `+1` eigenspace of an abelian product structure is an abelian Bihom subalgebra. -/
theorem IsAbelianProductStructure.isAbelian_plusSubalgebra {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsAbelianProductStructure E) :
    hE.isProductStructure.plusSubalgebra.IsAbelian := by
  rw [BihomSubalgebra.isAbelian_iff]
  intro x₁ hx₁ x₂ hx₂ x₃ hx₃
  rw [mem_plusSubalgebra, mem_plusSubmodule] at hx₁ hx₂ hx₃
  have hbr := hE.2 x₁ x₂ x₃
  rw [hx₁, hx₂, hx₃] at hbr
  exact eq_zero_of_eq_neg_three (K := K) hbr

/-- The `-1` eigenspace of an abelian product structure is an abelian Bihom subalgebra. -/
theorem IsAbelianProductStructure.isAbelian_minusSubalgebra {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsAbelianProductStructure E) :
    hE.isProductStructure.minusSubalgebra.IsAbelian := by
  rw [BihomSubalgebra.isAbelian_iff]
  intro y₁ hy₁ y₂ hy₂ y₃ hy₃
  rw [mem_minusSubalgebra, mem_minusSubmodule] at hy₁ hy₂ hy₃
  have hbr := hE.2 y₁ y₂ y₃
  rw [hy₁, hy₂, hy₃] at hbr
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at hbr
  exact eq_zero_of_eq_neg_three (K := K) hbr

/-- A $3$-Bihom-Lie algebra admits an abelian product structure if and only if it decomposes as
a direct sum `L = L₁ ⊕ L₂` of two non-trivial abelian Bihom subalgebras. -/
theorem exists_abelianProductStructure_iff (L : Bihom3LieAlgebra K V) :
    Nonempty { E : Module.End K V // L.IsAbelianProductStructure E } ↔
      ∃ (L₁ L₂ : BihomSubalgebra L),
        L₁.toSubmodule ≠ ⊥ ∧ L₂.toSubmodule ≠ ⊥ ∧
        IsCompl L₁.toSubmodule L₂.toSubmodule ∧
        L₁.IsAbelian ∧ L₂.IsAbelian := by
  constructor
  · rintro ⟨⟨E, hE⟩⟩
    exact ⟨IsProductStructure.plusSubalgebra hE.isProductStructure,
      IsProductStructure.minusSubalgebra hE.isProductStructure,
      plusSubmodule_ne_bot hE.1.1 hE.1.2.2.1, minusSubmodule_ne_bot hE.1.1 hE.1.2.1,
      isCompl_plus_minus hE.1.1, hE.isAbelian_plusSubalgebra, hE.isAbelian_minusSubalgebra⟩
  · rintro ⟨L₁, L₂, hL₁, hL₂, hcompl, hAb₁, hAb₂⟩
    refine ⟨⟨productMapOfIsCompl hcompl,
      isAlmostProductStructure_productMapOfIsCompl hL₁ hL₂ hcompl,
      bracket_eq_abelian_of_isCompl hcompl
        (fun _ hx ↦ productMapOfIsCompl_apply_left hcompl hx)
        (fun _ hy ↦ productMapOfIsCompl_apply_right hcompl hy)
        (fun x₁ hx₁ x₂ hx₂ x₃ hx₃ ↦ hAb₁ x₁ hx₁ x₂ hx₂ x₃ hx₃)
        (fun y₁ hy₁ y₂ hy₂ y₃ hy₃ ↦ hAb₂ y₁ hy₁ y₂ hy₂ y₃ hy₃)⟩⟩

end CharNeTwo

end Abelian

/-! ### 2. Strong Abelian Product Structures -/

section StrongAbelian

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- A *strong abelian product structure* on a $3$-Bihom-Lie algebra `L` is an almost product
structure `E` satisfying `[x, y, z] = E[Ex, y, z] + E[x, Ey, z] + E[x, y, Ez]` for all
`x, y, z`. -/
@[expose] def IsStrongAbelianProductStructure (L : Bihom3LieAlgebra K V)
    (E : Module.End K V) : Prop :=
  L.IsAlmostProductStructure E ∧
  ∀ x y z : V,
    L.bracket x y z =
      E (L.bracket (E x) y z) + E (L.bracket x (E y) z) + E (L.bracket x y (E z))

/-- Definitional unfolding of `Bihom3LieAlgebra.IsStrongAbelianProductStructure`. -/
theorem isStrongAbelianProductStructure_def (L : Bihom3LieAlgebra K V) (E : Module.End K V) :
    L.IsStrongAbelianProductStructure E =
      (L.IsAlmostProductStructure E ∧
        ∀ x y z : V,
          L.bracket x y z =
            E (L.bracket (E x) y z) + E (L.bracket x (E y) z) + E (L.bracket x y (E z))) :=
  rfl

/-- Characterization of `Bihom3LieAlgebra.IsStrongAbelianProductStructure`. -/
@[simp, grind =]
theorem isStrongAbelianProductStructure_iff (L : Bihom3LieAlgebra K V) (E : Module.End K V) :
    L.IsStrongAbelianProductStructure E ↔
      L.IsAlmostProductStructure E ∧
      ∀ x y z : V,
        L.bracket x y z =
          E (L.bracket (E x) y z) + E (L.bracket x (E y) z) + E (L.bracket x y (E z)) :=
  Iff.rfl

/-- Every strong abelian product structure on a $3$-Bihom-Lie algebra is a product structure. -/
theorem IsStrongAbelianProductStructure.isProductStructure {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrongAbelianProductStructure E) :
    L.IsProductStructure E := by
  refine ⟨hE.1, fun x y z ↦ ?_⟩
  have hsq : ∀ w : V, E (E w) = w := apply_sq_eq_self_of_sq_eq_one hE.1.1
  have h1 := hE.2 (E x) (E y) (E z)
  rw [hsq, hsq, hsq] at h1
  have h2 := congrArg E (hE.2 x y z)
  simp only [map_add, hsq] at h2
  rw [h2, h1]
  abel

private theorem strongAbelian_mem_plus_of_sum {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hE : L.IsStrongAbelianProductStructure E) {u v w : V}
    (h : L.bracket (E u) v w + L.bracket u (E v) w + L.bracket u v (E w) = L.bracket u v w) :
    L.bracket u v w ∈ plusSubmodule E := by
  rw [mem_plusSubmodule]
  have h30 := hE.2 u v w
  rw [← map_add, ← map_add, h] at h30
  exact h30.symm

private theorem strongAbelian_mem_minus_of_sum {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hE : L.IsStrongAbelianProductStructure E) {u v w : V}
    (h : L.bracket (E u) v w + L.bracket u (E v) w + L.bracket u v (E w) = -L.bracket u v w) :
    L.bracket u v w ∈ minusSubmodule E := by
  rw [mem_minusSubmodule]
  have h30 := hE.2 u v w
  rw [← map_add, ← map_add, h, map_neg] at h30
  calc
    E (L.bracket u v w) = E (-E (L.bracket u v w)) := by nth_rw 1 [h30]
    _ = -E (E (L.bracket u v w)) := map_neg _ _
    _ = -L.bracket u v w := by rw [apply_sq_eq_self_of_sq_eq_one hE.1.1]

/-- For a strong abelian product structure, `[L₊, L₊, L₋] ⊆ L₊`. -/
theorem IsStrongAbelianProductStructure.bracket_plus_plus_minus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrongAbelianProductStructure E) {x₁ x₂ y₃ : V}
    (hx₁ : x₁ ∈ plusSubmodule E) (hx₂ : x₂ ∈ plusSubmodule E) (hy₃ : y₃ ∈ minusSubmodule E) :
    L.bracket x₁ x₂ y₃ ∈ plusSubmodule E := by
  apply strongAbelian_mem_plus_of_sum hE
  simp only [mem_plusSubmodule.mp hx₁, mem_plusSubmodule.mp hx₂, mem_minusSubmodule.mp hy₃,
    map_neg]
  abel

/-- For a strong abelian product structure, `[L₋, L₋, L₊] ⊆ L₋`. -/
theorem IsStrongAbelianProductStructure.bracket_minus_minus_plus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrongAbelianProductStructure E) {y₁ y₂ x₃ : V}
    (hy₁ : y₁ ∈ minusSubmodule E) (hy₂ : y₂ ∈ minusSubmodule E) (hx₃ : x₃ ∈ plusSubmodule E) :
    L.bracket y₁ y₂ x₃ ∈ minusSubmodule E := by
  apply strongAbelian_mem_minus_of_sum hE
  simp only [mem_minusSubmodule.mp hy₁, mem_minusSubmodule.mp hy₂, mem_plusSubmodule.mp hx₃,
    map_neg, LinearMap.neg_apply]
  abel

/-- For a strong abelian product structure, `[L₊, L₋, L₊] ⊆ L₊`. -/
theorem IsStrongAbelianProductStructure.bracket_plus_minus_plus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrongAbelianProductStructure E) {x₁ y₂ x₃ : V}
    (hx₁ : x₁ ∈ plusSubmodule E) (hy₂ : y₂ ∈ minusSubmodule E) (hx₃ : x₃ ∈ plusSubmodule E) :
    L.bracket x₁ y₂ x₃ ∈ plusSubmodule E := by
  apply strongAbelian_mem_plus_of_sum hE
  simp only [mem_plusSubmodule.mp hx₁, mem_minusSubmodule.mp hy₂, mem_plusSubmodule.mp hx₃,
    map_neg, LinearMap.neg_apply]
  abel

/-- For a strong abelian product structure, `[L₋, L₊, L₊] ⊆ L₊`. -/
theorem IsStrongAbelianProductStructure.bracket_minus_plus_plus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrongAbelianProductStructure E) {y₁ x₂ x₃ : V}
    (hy₁ : y₁ ∈ minusSubmodule E) (hx₂ : x₂ ∈ plusSubmodule E) (hx₃ : x₃ ∈ plusSubmodule E) :
    L.bracket y₁ x₂ x₃ ∈ plusSubmodule E := by
  apply strongAbelian_mem_plus_of_sum hE
  simp only [mem_minusSubmodule.mp hy₁, mem_plusSubmodule.mp hx₂, mem_plusSubmodule.mp hx₃,
    map_neg, LinearMap.neg_apply]
  abel

/-- For a strong abelian product structure, `[L₋, L₊, L₋] ⊆ L₋`. -/
theorem IsStrongAbelianProductStructure.bracket_minus_plus_minus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrongAbelianProductStructure E) {y₁ x₂ y₃ : V}
    (hy₁ : y₁ ∈ minusSubmodule E) (hx₂ : x₂ ∈ plusSubmodule E) (hy₃ : y₃ ∈ minusSubmodule E) :
    L.bracket y₁ x₂ y₃ ∈ minusSubmodule E := by
  apply strongAbelian_mem_minus_of_sum hE
  simp only [mem_minusSubmodule.mp hy₁, mem_plusSubmodule.mp hx₂, mem_minusSubmodule.mp hy₃,
    map_neg, LinearMap.neg_apply]
  abel

/-- For a strong abelian product structure, `[L₊, L₋, L₋] ⊆ L₋`. -/
theorem IsStrongAbelianProductStructure.bracket_plus_minus_minus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrongAbelianProductStructure E) {x₁ y₂ y₃ : V}
    (hx₁ : x₁ ∈ plusSubmodule E) (hy₂ : y₂ ∈ minusSubmodule E) (hy₃ : y₃ ∈ minusSubmodule E) :
    L.bracket x₁ y₂ y₃ ∈ minusSubmodule E := by
  apply strongAbelian_mem_minus_of_sum hE
  simp only [mem_plusSubmodule.mp hx₁, mem_minusSubmodule.mp hy₂, mem_minusSubmodule.mp hy₃,
    map_neg, LinearMap.neg_apply]
  abel

section CharNeTwo

variable [NeZero (2 : K)]

/-- Over a field of characteristic `≠ 2`, every strong abelian product structure is an abelian
product structure. -/
theorem IsStrongAbelianProductStructure.isAbelianProductStructure
    {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hE : L.IsStrongAbelianProductStructure E) :
    L.IsAbelianProductStructure E := by
  have hP := hE.isProductStructure
  let p := @mem_plusSubalgebra _ _ _ _ _ _ L E hP
  let m := @mem_minusSubalgebra _ _ _ _ _ _ L E hP
  have hAb₁ : ∀ x₁ ∈ plusSubmodule E, ∀ x₂ ∈ plusSubmodule E, ∀ x₃ ∈ plusSubmodule E,
      L.bracket x₁ x₂ x₃ = 0 := fun x₁ hx₁ x₂ hx₂ x₃ hx₃ ↦ by
    have hmem : E (L.bracket x₁ x₂ x₃) = L.bracket x₁ x₂ x₃ := mem_plusSubmodule.mp
      (p.mp (hP.plusSubalgebra.bracket_mem (p.mpr hx₁) (p.mpr hx₂) (p.mpr hx₃)))
    have hbr := hE.2 x₁ x₂ x₃
    rw [mem_plusSubmodule.mp hx₁, mem_plusSubmodule.mp hx₂, mem_plusSubmodule.mp hx₃, hmem] at hbr
    exact eq_zero_of_eq_three (K := K) hbr
  have hAb₂ : ∀ y₁ ∈ minusSubmodule E, ∀ y₂ ∈ minusSubmodule E, ∀ y₃ ∈ minusSubmodule E,
      L.bracket y₁ y₂ y₃ = 0 := fun y₁ hy₁ y₂ hy₂ y₃ hy₃ ↦ by
    have hmem : E (L.bracket y₁ y₂ y₃) = -L.bracket y₁ y₂ y₃ := mem_minusSubmodule.mp
      (m.mp (hP.minusSubalgebra.bracket_mem (m.mpr hy₁) (m.mpr hy₂) (m.mpr hy₃)))
    have hbr := hE.2 y₁ y₂ y₃
    rw [mem_minusSubmodule.mp hy₁, mem_minusSubmodule.mp hy₂, mem_minusSubmodule.mp hy₃] at hbr
    simp only [map_neg, LinearMap.neg_apply, hmem, neg_neg] at hbr
    exact eq_zero_of_eq_three (K := K) hbr
  exact ⟨hE.1, bracket_eq_abelian_of_isCompl (isCompl_plus_minus hE.1.1)
    (fun _ hx ↦ mem_plusSubmodule.mp hx) (fun _ hy ↦ mem_minusSubmodule.mp hy) hAb₁ hAb₂⟩

/-- A $3$-Bihom-Lie algebra admits a strong abelian product structure if and only if it decomposes
as `L = L₁ ⊕ L₂` for two non-trivial abelian Bihom subalgebras satisfying the six mixed-bracket
inclusions into `L₁` and `L₂`. -/
theorem exists_strongAbelianProductStructure_iff (L : Bihom3LieAlgebra K V) :
    Nonempty { E : Module.End K V // L.IsStrongAbelianProductStructure E } ↔
      ∃ (L₁ L₂ : BihomSubalgebra L),
        L₁.toSubmodule ≠ ⊥ ∧ L₂.toSubmodule ≠ ⊥ ∧
        IsCompl L₁.toSubmodule L₂.toSubmodule ∧
        L₁.IsAbelian ∧ L₂.IsAbelian ∧
        (∀ x₁ ∈ L₁, ∀ x₂ ∈ L₁, ∀ y₃ ∈ L₂, L.bracket x₁ x₂ y₃ ∈ L₁) ∧
        (∀ x₁ ∈ L₁, ∀ y₂ ∈ L₂, ∀ x₃ ∈ L₁, L.bracket x₁ y₂ x₃ ∈ L₁) ∧
        (∀ y₁ ∈ L₂, ∀ x₂ ∈ L₁, ∀ x₃ ∈ L₁, L.bracket y₁ x₂ x₃ ∈ L₁) ∧
        (∀ y₁ ∈ L₂, ∀ x₂ ∈ L₁, ∀ y₃ ∈ L₂, L.bracket y₁ x₂ y₃ ∈ L₂) ∧
        (∀ x₁ ∈ L₁, ∀ y₂ ∈ L₂, ∀ y₃ ∈ L₂, L.bracket x₁ y₂ y₃ ∈ L₂) ∧
        (∀ y₁ ∈ L₂, ∀ y₂ ∈ L₂, ∀ x₃ ∈ L₁, L.bracket y₁ y₂ x₃ ∈ L₂) := by
  constructor
  · rintro ⟨⟨E, hE⟩⟩
    have hAb := hE.isAbelianProductStructure
    have hP := hAb.isProductStructure
    let p := @mem_plusSubalgebra _ _ _ _ _ _ L E hP
    let m := @mem_minusSubalgebra _ _ _ _ _ _ L E hP
    exact ⟨IsProductStructure.plusSubalgebra hP, IsProductStructure.minusSubalgebra hP,
      plusSubmodule_ne_bot hE.1.1 hE.1.2.2.1, minusSubmodule_ne_bot hE.1.1 hE.1.2.1,
      isCompl_plus_minus hE.1.1, hAb.isAbelian_plusSubalgebra, hAb.isAbelian_minusSubalgebra,
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hE.bracket_plus_plus_minus_mem (p.mp h₁) (p.mp h₂) (m.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hE.bracket_plus_minus_plus_mem (p.mp h₁) (m.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hE.bracket_minus_plus_plus_mem (m.mp h₁) (p.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hE.bracket_minus_plus_minus_mem (m.mp h₁) (p.mp h₂) (m.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hE.bracket_plus_minus_minus_mem (p.mp h₁) (m.mp h₂) (m.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hE.bracket_minus_minus_plus_mem (m.mp h₁) (m.mp h₂) (p.mp h₃))⟩
  · rintro ⟨L₁, L₂, hL₁, hL₂, hcompl, hAb₁, hAb₂, h112, h121, h211, h212, h122, h221⟩
    let E := productMapOfIsCompl hcompl
    refine ⟨⟨E, isAlmostProductStructure_productMapOfIsCompl hL₁ hL₂ hcompl,
      trilinear_eq_of_isCompl hcompl _ fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ x₃ hx₃ y₃ hy₃ ↦ ?_⟩⟩
    simp only [E, productMapOfIsCompl_apply_left hcompl hx₁,
      productMapOfIsCompl_apply_left hcompl hx₂, productMapOfIsCompl_apply_left hcompl hx₃,
      productMapOfIsCompl_apply_right hcompl hy₁, productMapOfIsCompl_apply_right hcompl hy₂,
      productMapOfIsCompl_apply_right hcompl hy₃, map_add, map_neg, LinearMap.add_apply,
      LinearMap.neg_apply, hAb₁ x₁ hx₁ x₂ hx₂ x₃ hx₃, hAb₂ y₁ hy₁ y₂ hy₂ y₃ hy₃, map_zero,
      productMapOfIsCompl_apply_left hcompl (h112 x₁ hx₁ x₂ hx₂ y₃ hy₃),
      productMapOfIsCompl_apply_left hcompl (h121 x₁ hx₁ y₂ hy₂ x₃ hx₃),
      productMapOfIsCompl_apply_left hcompl (h211 y₁ hy₁ x₂ hx₂ x₃ hx₃),
      productMapOfIsCompl_apply_right hcompl (h212 y₁ hy₁ x₂ hx₂ y₃ hy₃),
      productMapOfIsCompl_apply_right hcompl (h122 x₁ hx₁ y₂ hy₂ y₃ hy₃),
      productMapOfIsCompl_apply_right hcompl (h221 y₁ hy₁ y₂ hy₂ x₃ hx₃)]
    abel

end CharNeTwo

end StrongAbelian

/-! ### 3. Perfect Product Structures -/

section Perfect

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- A *perfect product structure* on a $3$-Bihom-Lie algebra `L` is an almost product
structure `E` satisfying `E[x, y, z] = [Ex, Ey, Ez]` for all `x, y, z`. -/
@[expose] def IsPerfectProductStructure (L : Bihom3LieAlgebra K V) (E : Module.End K V) : Prop :=
  L.IsAlmostProductStructure E ∧
  ∀ x y z : V, E (L.bracket x y z) = L.bracket (E x) (E y) (E z)

/-- Definitional unfolding of `Bihom3LieAlgebra.IsPerfectProductStructure`. -/
theorem isPerfectProductStructure_def (L : Bihom3LieAlgebra K V) (E : Module.End K V) :
    L.IsPerfectProductStructure E =
      (L.IsAlmostProductStructure E ∧
        ∀ x y z : V, E (L.bracket x y z) = L.bracket (E x) (E y) (E z)) :=
  rfl

/-- Characterization of `Bihom3LieAlgebra.IsPerfectProductStructure`. -/
@[simp, grind =]
theorem isPerfectProductStructure_iff (L : Bihom3LieAlgebra K V) (E : Module.End K V) :
    L.IsPerfectProductStructure E ↔
      L.IsAlmostProductStructure E ∧
      ∀ x y z : V, E (L.bracket x y z) = L.bracket (E x) (E y) (E z) :=
  Iff.rfl

/-- Every perfect product structure on a $3$-Bihom-Lie algebra is a product structure. -/
theorem IsPerfectProductStructure.isProductStructure {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsPerfectProductStructure E) :
    L.IsProductStructure E := by
  refine ⟨hE.1, fun x y z ↦ ?_⟩
  have hsq : ∀ w : V, E (E w) = w := apply_sq_eq_self_of_sq_eq_one hE.1.1
  rw [hE.2 x y z, hE.2 (E x) (E y) z, hE.2 x (E y) (E z), hE.2 (E x) y (E z)]
  simp only [hsq]
  abel

/-- For a perfect product structure, `[L₊, L₊, L₋] ⊆ L₋`. -/
theorem IsPerfectProductStructure.bracket_plus_plus_minus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsPerfectProductStructure E) {x₁ x₂ y₃ : V}
    (hx₁ : x₁ ∈ plusSubmodule E) (hx₂ : x₂ ∈ plusSubmodule E) (hy₃ : y₃ ∈ minusSubmodule E) :
    L.bracket x₁ x₂ y₃ ∈ minusSubmodule E := by
  rw [mem_minusSubmodule, hE.2, mem_plusSubmodule.mp hx₁, mem_plusSubmodule.mp hx₂,
    mem_minusSubmodule.mp hy₃, map_neg]

/-- For a perfect product structure, `[L₋, L₋, L₊] ⊆ L₊`. -/
theorem IsPerfectProductStructure.bracket_minus_minus_plus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsPerfectProductStructure E) {y₁ y₂ x₃ : V}
    (hy₁ : y₁ ∈ minusSubmodule E) (hy₂ : y₂ ∈ minusSubmodule E) (hx₃ : x₃ ∈ plusSubmodule E) :
    L.bracket y₁ y₂ x₃ ∈ plusSubmodule E := by
  rw [mem_plusSubmodule, hE.2, mem_minusSubmodule.mp hy₁, mem_minusSubmodule.mp hy₂,
    mem_plusSubmodule.mp hx₃]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- For a perfect product structure, `[L₊, L₋, L₊] ⊆ L₋`. -/
theorem IsPerfectProductStructure.bracket_plus_minus_plus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsPerfectProductStructure E) {x₁ y₂ x₃ : V}
    (hx₁ : x₁ ∈ plusSubmodule E) (hy₂ : y₂ ∈ minusSubmodule E) (hx₃ : x₃ ∈ plusSubmodule E) :
    L.bracket x₁ y₂ x₃ ∈ minusSubmodule E := by
  rw [mem_minusSubmodule, hE.2, mem_plusSubmodule.mp hx₁, mem_minusSubmodule.mp hy₂,
    mem_plusSubmodule.mp hx₃, map_neg, LinearMap.neg_apply]

/-- For a perfect product structure, `[L₋, L₊, L₊] ⊆ L₋`. -/
theorem IsPerfectProductStructure.bracket_minus_plus_plus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsPerfectProductStructure E) {y₁ x₂ x₃ : V}
    (hy₁ : y₁ ∈ minusSubmodule E) (hx₂ : x₂ ∈ plusSubmodule E) (hx₃ : x₃ ∈ plusSubmodule E) :
    L.bracket y₁ x₂ x₃ ∈ minusSubmodule E := by
  rw [mem_minusSubmodule, hE.2, mem_minusSubmodule.mp hy₁, mem_plusSubmodule.mp hx₂,
    mem_plusSubmodule.mp hx₃, map_neg, LinearMap.neg_apply, LinearMap.neg_apply]

/-- For a perfect product structure, `[L₋, L₊, L₋] ⊆ L₊`. -/
theorem IsPerfectProductStructure.bracket_minus_plus_minus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsPerfectProductStructure E) {y₁ x₂ y₃ : V}
    (hy₁ : y₁ ∈ minusSubmodule E) (hx₂ : x₂ ∈ plusSubmodule E) (hy₃ : y₃ ∈ minusSubmodule E) :
    L.bracket y₁ x₂ y₃ ∈ plusSubmodule E := by
  rw [mem_plusSubmodule, hE.2, mem_minusSubmodule.mp hy₁, mem_plusSubmodule.mp hx₂,
    mem_minusSubmodule.mp hy₃]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-- For a perfect product structure, `[L₊, L₋, L₋] ⊆ L₊`. -/
theorem IsPerfectProductStructure.bracket_plus_minus_minus_mem {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsPerfectProductStructure E) {x₁ y₂ y₃ : V}
    (hx₁ : x₁ ∈ plusSubmodule E) (hy₂ : y₂ ∈ minusSubmodule E) (hy₃ : y₃ ∈ minusSubmodule E) :
    L.bracket x₁ y₂ y₃ ∈ plusSubmodule E := by
  rw [mem_plusSubmodule, hE.2, mem_plusSubmodule.mp hx₁, mem_minusSubmodule.mp hy₂,
    mem_minusSubmodule.mp hy₃]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

private theorem strict_bracket_mid {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hE : L.IsStrictProductStructure E) (hα : Function.Surjective L.alpha)
    (hβ : Function.Surjective L.beta) (x y z : V) :
    E (L.bracket x y z) = L.bracket x (E y) z := by
  obtain ⟨x', rfl⟩ := hβ x; obtain ⟨y', rfl⟩ := hβ y; obtain ⟨z', rfl⟩ := hα z
  have hEβ : E (L.beta y') = L.beta (E y') := (LinearMap.congr_fun hE.1.2.2.2.2 y').symm
  calc
    E (L.bracket (L.beta x') (L.beta y') (L.alpha z'))
        = E (-L.bracket (L.beta y') (L.beta x') (L.alpha z')) := by rw [L.bihom_skew_left]
    _ = -E (L.bracket (L.beta y') (L.beta x') (L.alpha z')) := map_neg _ _
    _ = -L.bracket (E (L.beta y')) (L.beta x') (L.alpha z') := by rw [hE.2]
    _ = -L.bracket (L.beta (E y')) (L.beta x') (L.alpha z') := by rw [hEβ]
    _ = L.bracket (L.beta x') (L.beta (E y')) (L.alpha z') := by rw [L.bihom_skew_left, neg_neg]
    _ = L.bracket (L.beta x') (E (L.beta y')) (L.alpha z') := by rw [hEβ]

private theorem strict_bracket_right {L : Bihom3LieAlgebra K V} {E : Module.End K V}
    (hE : L.IsStrictProductStructure E) (hα : Function.Surjective L.alpha)
    (hβ : Function.Surjective L.beta) (x y z : V) :
    E (L.bracket x y z) = L.bracket x y (E z) := by
  obtain ⟨x', rfl⟩ := hβ x; obtain ⟨y', rfl⟩ := hβ y; obtain ⟨z', rfl⟩ := hα z
  have hEα : E (L.alpha z') = L.alpha (E z') := (LinearMap.congr_fun hE.1.2.2.2.1 z').symm
  have hEβ : E (L.beta z') = L.beta (E z') := (LinearMap.congr_fun hE.1.2.2.2.2 z').symm
  calc
    E (L.bracket (L.beta x') (L.beta y') (L.alpha z'))
        = E (L.bracket (L.beta z') (L.beta x') (L.alpha y')) := by rw [L.bihom_skew_cyclic]
    _ = L.bracket (E (L.beta z')) (L.beta x') (L.alpha y') := hE.2 _ _ _
    _ = L.bracket (L.beta (E z')) (L.beta x') (L.alpha y') := by rw [hEβ]
    _ = L.bracket (L.beta x') (L.beta y') (L.alpha (E z')) :=
          (L.bihom_skew_cyclic x' y' (E z')).symm
    _ = L.bracket (L.beta x') (L.beta y') (E (L.alpha z')) := by rw [hEα]

/-- When the twisting maps `α` and `β` are surjective, every strict product structure on a
$3$-Bihom-Lie algebra is a perfect product structure. -/
theorem IsStrictProductStructure.isPerfectProductStructure {L : Bihom3LieAlgebra K V}
    {E : Module.End K V} (hE : L.IsStrictProductStructure E)
    (hα : Function.Surjective L.alpha) (hβ : Function.Surjective L.beta) :
    L.IsPerfectProductStructure E := by
  refine ⟨hE.1, fun x y z ↦ ?_⟩
  calc
    E (L.bracket x y z) = L.bracket x y (E z) := strict_bracket_right hE hα hβ x y z
    _ = E (E (L.bracket x y (E z))) := (apply_sq_eq_self_of_sq_eq_one hE.1.1 _).symm
    _ = E (L.bracket x (E y) (E z)) := by rw [strict_bracket_mid hE hα hβ x y (E z)]
    _ = L.bracket (E x) (E y) (E z) := hE.2 x (E y) (E z)

section CharNeTwo

variable [NeZero (2 : K)]

/-- A $3$-Bihom-Lie algebra admits a perfect product structure if and only if it decomposes as
`L = L₁ ⊕ L₂` for two non-trivial Bihom subalgebras satisfying the six parity-swapping
mixed-bracket inclusions. -/
theorem exists_perfectProductStructure_iff (L : Bihom3LieAlgebra K V) :
    Nonempty { E : Module.End K V // L.IsPerfectProductStructure E } ↔
      ∃ (L₁ L₂ : BihomSubalgebra L),
        L₁.toSubmodule ≠ ⊥ ∧ L₂.toSubmodule ≠ ⊥ ∧
        IsCompl L₁.toSubmodule L₂.toSubmodule ∧
        (∀ x₁ ∈ L₁, ∀ x₂ ∈ L₁, ∀ y₃ ∈ L₂, L.bracket x₁ x₂ y₃ ∈ L₂) ∧
        (∀ x₁ ∈ L₁, ∀ y₂ ∈ L₂, ∀ x₃ ∈ L₁, L.bracket x₁ y₂ x₃ ∈ L₂) ∧
        (∀ y₁ ∈ L₂, ∀ x₂ ∈ L₁, ∀ x₃ ∈ L₁, L.bracket y₁ x₂ x₃ ∈ L₂) ∧
        (∀ y₁ ∈ L₂, ∀ y₂ ∈ L₂, ∀ x₃ ∈ L₁, L.bracket y₁ y₂ x₃ ∈ L₁) ∧
        (∀ y₁ ∈ L₂, ∀ x₂ ∈ L₁, ∀ y₃ ∈ L₂, L.bracket y₁ x₂ y₃ ∈ L₁) ∧
        (∀ x₁ ∈ L₁, ∀ y₂ ∈ L₂, ∀ y₃ ∈ L₂, L.bracket x₁ y₂ y₃ ∈ L₁) := by
  constructor
  · rintro ⟨⟨E, hE⟩⟩
    have hP := hE.isProductStructure
    let p := @mem_plusSubalgebra _ _ _ _ _ _ L E hP
    let m := @mem_minusSubalgebra _ _ _ _ _ _ L E hP
    exact ⟨IsProductStructure.plusSubalgebra hP, IsProductStructure.minusSubalgebra hP,
      plusSubmodule_ne_bot hE.1.1 hE.1.2.2.1, minusSubmodule_ne_bot hE.1.1 hE.1.2.1,
      isCompl_plus_minus hE.1.1,
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hE.bracket_plus_plus_minus_mem (p.mp h₁) (p.mp h₂) (m.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hE.bracket_plus_minus_plus_mem (p.mp h₁) (m.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ m.mpr (hE.bracket_minus_plus_plus_mem (m.mp h₁) (p.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hE.bracket_minus_minus_plus_mem (m.mp h₁) (m.mp h₂) (p.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hE.bracket_minus_plus_minus_mem (m.mp h₁) (p.mp h₂) (m.mp h₃)),
      fun _ h₁ _ h₂ _ h₃ ↦ p.mpr (hE.bracket_plus_minus_minus_mem (p.mp h₁) (m.mp h₂) (m.mp h₃))⟩
  · rintro ⟨L₁, L₂, hL₁, hL₂, hcompl, h112, h121, h211, h221, h212, h122⟩
    let E := productMapOfIsCompl hcompl
    refine ⟨⟨E, isAlmostProductStructure_productMapOfIsCompl hL₁ hL₂ hcompl,
      trilinear_eq_of_isCompl hcompl _ fun x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ x₃ hx₃ y₃ hy₃ ↦ ?_⟩⟩
    simp only [E, productMapOfIsCompl_apply_left hcompl hx₁,
      productMapOfIsCompl_apply_left hcompl hx₂, productMapOfIsCompl_apply_left hcompl hx₃,
      productMapOfIsCompl_apply_right hcompl hy₁, productMapOfIsCompl_apply_right hcompl hy₂,
      productMapOfIsCompl_apply_right hcompl hy₃, map_add, map_neg, LinearMap.add_apply,
      LinearMap.neg_apply,
      productMapOfIsCompl_apply_left hcompl (L₁.bracket_mem hx₁ hx₂ hx₃),
      productMapOfIsCompl_apply_right hcompl (L₂.bracket_mem hy₁ hy₂ hy₃),
      productMapOfIsCompl_apply_right hcompl (h112 x₁ hx₁ x₂ hx₂ y₃ hy₃),
      productMapOfIsCompl_apply_right hcompl (h121 x₁ hx₁ y₂ hy₂ x₃ hx₃),
      productMapOfIsCompl_apply_right hcompl (h211 y₁ hy₁ x₂ hx₂ x₃ hx₃),
      productMapOfIsCompl_apply_left hcompl (h221 y₁ hy₁ y₂ hy₂ x₃ hx₃),
      productMapOfIsCompl_apply_left hcompl (h212 y₁ hy₁ x₂ hx₂ y₃ hy₃),
      productMapOfIsCompl_apply_left hcompl (h122 x₁ hx₁ y₂ hy₂ y₃ hy₃)]
    abel

end CharNeTwo

end Perfect

end Bihom3LieAlgebra

end Papers.arxiv_2101_01113
