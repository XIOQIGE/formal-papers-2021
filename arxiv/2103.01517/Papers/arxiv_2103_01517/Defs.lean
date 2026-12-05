module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilchand Mahto, Jagmohan Tanti, "Invariant
   bilinear forms under the rigid motions of a regular polygon", arXiv:2103.01517 (v1),
   https://arxiv.org/abs/2103.01517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Semisimple

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Definitions and Preliminaries for Dihedral Invariant Bilinear Forms

This module sets up the core definitions and Section 1–2 preliminaries for the study of
finite-dimensional representations and invariant bilinear forms of the dihedral group
`DihedralGroup m` of order `2 * m` (`arXiv:2103.01517v1`).

## Main declarations

- `repMatrix`, `invariantMatrixSpace`: the matrix space `Ξ'_G` of matrices `X` satisfying
  `C(g)ᵀ * X * C(g) = X` for all `g : G` with respect to an ordered basis `b`.
- `invariantFormsEquivMatrixSpace`: the canonical linear equivalence between
  `TauCeti.Representation.invariantForms ρ` and `invariantMatrixSpace ρ b`.
- `invariantFormsEquivOfEquiv`, `symmetricInvariantFormsEquivOfEquiv`,
  `alternatingInvariantFormsEquivOfEquiv`: transport of invariant bilinear forms along a
  representation equivalence `ρ.Equiv σ`.
- `IsDegenerateInvariantSpace`: predicate expressing that every invariant bilinear form of `ρ` is
  degenerate (Definition 4.1).
- `RepClass`: the quotient type of `n`-degree representations of `G` over a field `F` modulo
  representation equivalence (`Representation.Equiv`).
- `character_eq_trace_repMatrix`, `maschke_semisimple`, `nonempty_equiv_iff_character_eq`:
  character trace identity, Maschke's theorem, and character classification of representations over
  characteristic-zero fields.
- `card_center_dihedral`: exact cardinality `|Z(DihedralGroup m)|` (`1` for odd `m ≥ 3`, `2` for
  even `m ≥ 4`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.01517v1`):
- Section 1, Definitions 1.1–1.3 (`main.tex:109-125`).
- Section 2, Definition 2.1 (`main.tex:188-190`), Theorem 2.1 (`main.tex:191-197`),
  Theorem 2.2 (``, `main.tex:199-207`), and dihedral center (`main.tex:186`).
- Section 4, Definition 4.1 (`main.tex:523-525`).

## Formalization Notes

None in the definitions and preliminaries formalized in this module.
-/

public section

namespace Papers.arxiv_2103_01517

open LinearMap (BilinForm)
open Matrix

section InvariantMatrixSpace

variable {F : Type*} {G : Type*} {V : Type*} {ι : Type*}
  [Field F] [Group G] [AddCommGroup V] [Module F V] [Fintype ι] [DecidableEq ι]

/-- The matrix representation `C_{ρ(g)}` of `ρ g` with respect to a basis `b`. -/
noncomputable def repMatrix (ρ : Representation F G V) (b : Module.Basis ι F V) (g : G) :
    Matrix ι ι F :=
  LinearMap.toMatrix b b (ρ g)

theorem repMatrix_def (ρ : Representation F G V) (b : Module.Basis ι F V) (g : G) :
    repMatrix ρ b g = LinearMap.toMatrix b b (ρ g) := by
  rfl

@[simp]
theorem repMatrix_one (ρ : Representation F G V) (b : Module.Basis ι F V) :
    repMatrix ρ b 1 = 1 := by
  simp [repMatrix_def]

@[simp]
theorem repMatrix_mul (ρ : Representation F G V) (b : Module.Basis ι F V) (g h : G) :
    repMatrix ρ b (g * h) = repMatrix ρ b g * repMatrix ρ b h := by
  simp [repMatrix_def, map_mul, LinearMap.toMatrix_mul]

/-- The matrix space `Ξ'_G` of `ρ`-invariant bilinear forms with respect to a basis `b`:
all matrices `X` satisfying `C_{ρ(g)}ᵀ * X * C_{ρ(g)} = X` for every `g : G`. -/
noncomputable def invariantMatrixSpace (ρ : Representation F G V) (b : Module.Basis ι F V) :
    Submodule F (Matrix ι ι F) where
  carrier := {X : Matrix ι ι F | ∀ g : G, (repMatrix ρ b g)ᵀ * X * repMatrix ρ b g = X}
  add_mem' {X Y} hX hY g := by
    rw [Matrix.mul_add, Matrix.add_mul, hX g, hY g]
  zero_mem' g := by
    simp
  smul_mem' c {X} hX g := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hX g]

theorem invariantMatrixSpace_def (ρ : Representation F G V) (b : Module.Basis ι F V) :
    (invariantMatrixSpace ρ b : Set (Matrix ι ι F)) =
      {X : Matrix ι ι F | ∀ g : G, (repMatrix ρ b g)ᵀ * X * repMatrix ρ b g = X} := by
  rfl

@[simp]
theorem mem_invariantMatrixSpace_iff (ρ : Representation F G V) (b : Module.Basis ι F V)
    {X : Matrix ι ι F} :
    X ∈ invariantMatrixSpace ρ b ↔ ∀ g : G, (repMatrix ρ b g)ᵀ * X * repMatrix ρ b g = X := by
  rfl

/-- `B` is `ρ`-invariant if and only if its matrix in basis `b` lies in
`invariantMatrixSpace ρ b`. -/
theorem isInvariantForm_iff_toMatrix_mem (ρ : Representation F G V) (b : Module.Basis ι F V)
    (B : BilinForm F V) :
    TauCeti.Representation.IsInvariantForm ρ B ↔
      BilinForm.toMatrix b B ∈ invariantMatrixSpace ρ b := by
  rw [TauCeti.Representation.isInvariantForm_iff, mem_invariantMatrixSpace_iff]
  constructor
  · intro hB g
    have hcomp : B.comp (ρ g) (ρ g) = B := by
      ext x y
      exact hB g x y
    have hmat := congrArg (BilinForm.toMatrix b) hcomp
    rw [BilinForm.toMatrix_comp b b] at hmat
    exact hmat
  · intro hM g x y
    have hmat : BilinForm.toMatrix b (B.comp (ρ g) (ρ g)) = BilinForm.toMatrix b B := by
      rw [BilinForm.toMatrix_comp b b]
      exact hM g
    have hcomp : B.comp (ρ g) (ρ g) = B := (BilinForm.toMatrix b).injective hmat
    exact LinearMap.congr_fun (LinearMap.congr_fun hcomp x) y

/-- The canonical linear equivalence `Ξ_G ≃ₗ[F] Ξ'_G` sending an invariant bilinear form to its
matrix with respect to a basis `b`. -/
noncomputable def invariantFormsEquivMatrixSpace (ρ : Representation F G V)
    (b : Module.Basis ι F V) :
    TauCeti.Representation.invariantForms ρ ≃ₗ[F] invariantMatrixSpace ρ b where
  toFun B := ⟨BilinForm.toMatrix b B.1,
    (isInvariantForm_iff_toMatrix_mem ρ b B.1).mp
      (TauCeti.Representation.mem_invariantForms.mp B.2)⟩
  invFun X := ⟨Matrix.toBilin b X.1, by
    rw [TauCeti.Representation.mem_invariantForms, isInvariantForm_iff_toMatrix_mem ρ b,
      BilinForm.toMatrix_toBilin]
    exact X.2⟩
  left_inv B := Subtype.ext (Matrix.toBilin_toMatrix b B.1)
  right_inv X := Subtype.ext (BilinForm.toMatrix_toBilin b X.1)
  map_add' B₁ B₂ := Subtype.ext (map_add (BilinForm.toMatrix b) B₁.1 B₂.1)
  map_smul' c B := Subtype.ext (map_smul (BilinForm.toMatrix b) c B.1)

@[simp]
theorem coe_invariantFormsEquivMatrixSpace_apply (ρ : Representation F G V)
    (b : Module.Basis ι F V) (B : TauCeti.Representation.invariantForms ρ) :
    (invariantFormsEquivMatrixSpace ρ b B : Matrix ι ι F) = BilinForm.toMatrix b B.1 := by
  rfl

@[simp]
theorem coe_invariantFormsEquivMatrixSpace_symm_apply (ρ : Representation F G V)
    (b : Module.Basis ι F V) (X : invariantMatrixSpace ρ b) :
    ((invariantFormsEquivMatrixSpace ρ b).symm X : BilinForm F V) = Matrix.toBilin b X.1 := by
  rfl

/-- An invariant bilinear form `B` is non-degenerate if and only if its matrix in
`invariantMatrixSpace ρ b` has unit determinant (i.e. is non-singular). -/
theorem nondegenerate_iff_isUnit_det_invariantFormsEquivMatrixSpace (ρ : Representation F G V)
    (b : Module.Basis ι F V) (B : TauCeti.Representation.invariantForms ρ) :
    B.1.Nondegenerate ↔ IsUnit (invariantFormsEquivMatrixSpace ρ b B : Matrix ι ι F).det := by
  rw [coe_invariantFormsEquivMatrixSpace_apply, ← BilinForm.nondegenerate_toMatrix_iff b,
    ← Matrix.nondegenerate_toBilin'_iff, BilinForm.nondegenerate_toBilin'_iff_det_ne_zero,
    isUnit_iff_ne_zero]

/-- Transport of invariant bilinear forms along a representation equivalence `e : ρ.Equiv σ`. -/
noncomputable def invariantFormsEquivOfEquiv {W : Type*} [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} (e : ρ.Equiv σ) :
    TauCeti.Representation.invariantForms ρ ≃ₗ[F] TauCeti.Representation.invariantForms σ where
  toFun B := ⟨B.1.comp e.symm.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.toLinearMap, by
    rw [TauCeti.Representation.mem_invariantForms, TauCeti.Representation.isInvariantForm_iff]
    have hB := TauCeti.Representation.mem_invariantForms.mp B.2
    intro g x y
    change B.1 (e.symm (σ g x)) (e.symm (σ g y)) = B.1 (e.symm x) (e.symm y)
    have hx : e.symm (σ g x) = ρ g (e.symm x) := LinearMap.congr_fun (e.symm.isIntertwining' g) x
    have hy : e.symm (σ g y) = ρ g (e.symm y) := LinearMap.congr_fun (e.symm.isIntertwining' g) y
    rw [hx, hy]
    exact hB.apply g (e.symm x) (e.symm y)⟩
  invFun B := ⟨B.1.comp e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap, by
    rw [TauCeti.Representation.mem_invariantForms, TauCeti.Representation.isInvariantForm_iff]
    have hB := TauCeti.Representation.mem_invariantForms.mp B.2
    intro g x y
    change B.1 (e (ρ g x)) (e (ρ g y)) = B.1 (e x) (e y)
    have hx : e (ρ g x) = σ g (e x) := LinearMap.congr_fun (e.isIntertwining' g) x
    have hy : e (ρ g y) = σ g (e y) := LinearMap.congr_fun (e.isIntertwining' g) y
    rw [hx, hy]
    exact hB.apply g (e x) (e y)⟩
  left_inv B := Subtype.ext <| by
    ext x y
    simp
  right_inv B := Subtype.ext <| by
    ext x y
    simp
  map_add' B₁ B₂ := Subtype.ext <| by
    ext x y
    simp
  map_smul' c B := Subtype.ext <| by
    ext x y
    simp

@[simp]
theorem coe_invariantFormsEquivOfEquiv_apply {W : Type*} [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} (e : ρ.Equiv σ)
    (B : TauCeti.Representation.invariantForms ρ) (x y : W) :
    (invariantFormsEquivOfEquiv e B : BilinForm F W) x y = B.1 (e.symm x) (e.symm y) := by
  rfl

/-- Transport of symmetric invariant bilinear forms along a representation equivalence. -/
noncomputable def symmetricInvariantFormsEquivOfEquiv {W : Type*} [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} (e : ρ.Equiv σ) :
    TauCeti.Representation.symmetricInvariantForms ρ ≃ₗ[F]
      TauCeti.Representation.symmetricInvariantForms σ where
  toFun B := by
    have hB := TauCeti.Representation.mem_symmetricInvariantForms.mp B.2
    let B' := invariantFormsEquivOfEquiv e
      ⟨B.1, TauCeti.Representation.mem_invariantForms.mpr hB.1⟩
    refine ⟨B'.1, ?_⟩
    rw [TauCeti.Representation.mem_symmetricInvariantForms]
    refine ⟨TauCeti.Representation.mem_invariantForms.mp B'.2, ?_⟩
    rw [BilinForm.isSymm_def]
    intro x y
    exact hB.2.eq (e.symm x) (e.symm y)
  invFun B := by
    have hB := TauCeti.Representation.mem_symmetricInvariantForms.mp B.2
    let B' := (invariantFormsEquivOfEquiv e).symm
      ⟨B.1, TauCeti.Representation.mem_invariantForms.mpr hB.1⟩
    refine ⟨B'.1, ?_⟩
    rw [TauCeti.Representation.mem_symmetricInvariantForms]
    refine ⟨TauCeti.Representation.mem_invariantForms.mp B'.2, ?_⟩
    rw [BilinForm.isSymm_def]
    intro x y
    exact hB.2.eq (e x) (e y)
  left_inv B := Subtype.ext <| by ext x y; simp
  right_inv B := Subtype.ext <| by ext x y; simp
  map_add' B₁ B₂ := Subtype.ext <| by ext x y; simp
  map_smul' c B := Subtype.ext <| by ext x y; simp

/-- Transport of alternating (skew-symmetric) invariant bilinear forms along a representation
equivalence. -/
noncomputable def alternatingInvariantFormsEquivOfEquiv {W : Type*} [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} (e : ρ.Equiv σ) :
    TauCeti.Representation.alternatingInvariantForms ρ ≃ₗ[F]
      TauCeti.Representation.alternatingInvariantForms σ where
  toFun B := by
    have hB := TauCeti.Representation.mem_alternatingInvariantForms.mp B.2
    let B' := invariantFormsEquivOfEquiv e
      ⟨B.1, TauCeti.Representation.mem_invariantForms.mpr hB.1⟩
    refine ⟨B'.1, ?_⟩
    rw [TauCeti.Representation.mem_alternatingInvariantForms]
    refine ⟨TauCeti.Representation.mem_invariantForms.mp B'.2, ?_⟩
    intro x
    exact hB.2 (e.symm x)
  invFun B := by
    have hB := TauCeti.Representation.mem_alternatingInvariantForms.mp B.2
    let B' := (invariantFormsEquivOfEquiv e).symm
      ⟨B.1, TauCeti.Representation.mem_invariantForms.mpr hB.1⟩
    refine ⟨B'.1, ?_⟩
    rw [TauCeti.Representation.mem_alternatingInvariantForms]
    refine ⟨TauCeti.Representation.mem_invariantForms.mp B'.2, ?_⟩
    intro x
    exact hB.2 (e x)
  left_inv B := Subtype.ext <| by ext x y; simp
  right_inv B := Subtype.ext <| by ext x y; simp
  map_add' B₁ B₂ := Subtype.ext <| by ext x y; simp
  map_smul' c B := Subtype.ext <| by ext x y; simp

/-- Representation equivalence preserves non-degeneracy of invariant bilinear forms. -/
theorem nondegenerate_invariantFormsEquivOfEquiv_iff {W : Type*} [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} (e : ρ.Equiv σ)
    (B : TauCeti.Representation.invariantForms ρ) :
    (invariantFormsEquivOfEquiv e B : BilinForm F W).Nondegenerate ↔ B.1.Nondegenerate := by
  have hcongr : (invariantFormsEquivOfEquiv e B : BilinForm F W) =
      BilinForm.congr e.toLinearEquiv B.1 := by
    ext x y
    rfl
  rw [hcongr, BilinForm.nondegenerate_congr_iff]

/-- The space of invariant bilinear forms `Ξ_G` under `ρ` is *degenerate* if every `ρ`-invariant
bilinear form is degenerate. -/
def IsDegenerateInvariantSpace (ρ : Representation F G V) : Prop :=
  ∀ B ∈ TauCeti.Representation.invariantForms ρ, ¬ B.Nondegenerate

theorem isDegenerateInvariantSpace_iff (ρ : Representation F G V) :
    IsDegenerateInvariantSpace ρ ↔
      ∀ B : BilinForm F V, TauCeti.Representation.IsInvariantForm ρ B → ¬ B.Nondegenerate := by
  simp [IsDegenerateInvariantSpace, TauCeti.Representation.mem_invariantForms]

end InvariantMatrixSpace

section RepClassesAndPreliminaries

/-- The equivalence relation of representation isomorphism on `n`-degree representations
`Representation F G (Fin n → F)`. -/
def repEquivSetoid (F : Type*) (G : Type*) [Field F] [Monoid G] (n : ℕ) :
    Setoid (Representation F G (Fin n → F)) where
  r ρ σ := Nonempty (ρ.Equiv σ)
  iseqv :=
    ⟨fun ρ ↦ ⟨Representation.Equiv.refl ρ⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of `n`-degree representations of `G` over a field `F`. -/
def RepClass (F : Type*) (G : Type*) [Field F] [Monoid G] (n : ℕ) : Type _ :=
  Quotient (repEquivSetoid F G n)

/-- The isomorphism class of a representation `ρ : Representation F G (Fin n → F)`. -/
def RepClass.mk {F : Type*} {G : Type*} [Field F] [Monoid G] {n : ℕ}
    (ρ : Representation F G (Fin n → F)) : RepClass F G n :=
  Quotient.mk (repEquivSetoid F G n) ρ

theorem RepClass.mk_eq_mk_iff {F : Type*} {G : Type*} [Field F] [Monoid G] {n : ℕ}
    (ρ σ : Representation F G (Fin n → F)) :
    RepClass.mk ρ = RepClass.mk σ ↔ Nonempty (ρ.Equiv σ) :=
  Quotient.eq (r := repEquivSetoid F G n)

/-- The character of a finite-dimensional representation equals the trace of its matrix
representation with respect to any ordered basis. -/
theorem character_eq_trace_repMatrix {F : Type*} {G : Type*} {V : Type*} {ι : Type*}
    [Field F] [Group G] [AddCommGroup V] [Module F V] [Fintype ι] [DecidableEq ι]
    (ρ : Representation F G V) (b : Module.Basis ι F V) (g : G) :
    ρ.character g = Matrix.trace (repMatrix ρ b g) := by
  rw [Representation.character, repMatrix_def, LinearMap.trace_eq_matrix_trace F b]

/-- Maschke's theorem: if `|G|` is invertible in `F` (so `char(F)` does not divide `|G|`), then
every representation of `G` over `F` is semisimple (completely reducible). -/
theorem maschke_semisimple {F : Type*} {G : Type*} {V : Type*}
    [Field F] [Group G] [Finite G] [Invertible (Nat.card G : F)]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) :
    ρ.IsSemisimpleRepresentation := by
  infer_instance

/-- Over a characteristic-zero field, two finite-dimensional representations of a finite group `G`
are isomorphic if and only if their characters agree on all elements of `G`. -/
theorem nonempty_equiv_iff_character_eq {F : Type*} {G : Type*} {V : Type*} {W : Type*}
    [Field F] [CharZero F] [Group G] [Finite G]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (ρ : Representation F G V) (σ : Representation F G W) :
    Nonempty (ρ.Equiv σ) ↔ ρ.character = σ.character := by
  have hcard_ne : (Nat.card G : F) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Invertible (Nat.card G : F) := invertibleOfNonzero hcard_ne
  constructor
  · rintro ⟨e⟩
    exact Representation.char_iso e
  · intro hchar
    exact Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρ σ hchar

end RepClassesAndPreliminaries

section DihedralCenter

/-- For odd `m ≥ 3`, the center of `DihedralGroup m` has cardinality `1`. -/
theorem card_center_dihedral_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    Nat.card (Subgroup.center (DihedralGroup m)) = 1 := by
  rw [DihedralGroup.center_eq_bot_of_odd_ne_one hodd (by omega)]
  simp

/-- For even `m ≥ 4`, the center of `DihedralGroup m` has cardinality `2`. -/
theorem card_center_dihedral_even {m : ℕ} (hm : 3 ≤ m) (heven : Even m) :
    Nat.card (Subgroup.center (DihedralGroup m)) = 2 := by
  have : NeZero m := ⟨by omega⟩
  rw [DihedralGroup.center_eq_closure_of_even_ne_two heven (by omega)]
  rw [Nat.card_zpowers, DihedralGroup.orderOf_r]
  obtain ⟨k, rfl⟩ := heven
  have hk : 2 ≤ k := by omega
  have hhalf : (k + k) / 2 = k := by omega
  rw [hhalf]
  have hval : ((k : ZMod (k + k))).val = k := ZMod.val_natCast_of_lt (by omega)
  rw [hval]
  have hgcd : Nat.gcd (k + k) k = k := Nat.gcd_eq_right ⟨2, by omega⟩
  rw [hgcd, show k + k = 2 * k by omega, Nat.mul_div_cancel _ (by omega)]

/-- Cardinality of the center of `DihedralGroup m` for `m ≥ 3`: `2` if `m` is even and `1` if `m`
is odd. -/
theorem card_center_dihedral {m : ℕ} (hm : 3 ≤ m) :
    Nat.card (Subgroup.center (DihedralGroup m)) = if Even m then 2 else 1 := by
  by_cases h : Even m
  · simp [h, card_center_dihedral_even hm h]
  · simp [h, card_center_dihedral_odd hm (Nat.not_even_iff_odd.mp h)]

end DihedralCenter

end Papers.arxiv_2103_01517
