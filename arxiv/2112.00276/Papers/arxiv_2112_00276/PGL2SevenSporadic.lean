module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marston Conder, Jeroen Schillewaert,
   Gabriel Verret, "Parameters for certain locally-regular graphs", arXiv:2112.00276 (v1),
   https://arxiv.org/abs/2112.00276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Papers.arxiv_2112_00276.SymmetricSporadic

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Projective General Linear `PGL(2, 7)` Model, Dihedral Subgroup `D₁₄`, and Order-`14` Conjugacy

This module develops the group-theoretic foundation for the sporadic `(14, 8)`-regular graph of
order `24` in Conder, Schillewaert, and Verret, *Parameters for certain locally-regular graphs*
(`arXiv:2112.00276v1`), proved under standard Lean axioms:

1. **`ProjLine7`, `CosetModel24`, `PGL(2, ZMod 7)` order `336`, and dihedral subgroup `D₁₄`**:
   Explicit action of `PGL(2, ZMod 7)` on the `8`-element projective line `ProjLine7` and on the
   `24`-element coset space model `CosetModel24 := ProjLine7 × CubeRoot7`, injective homomorphism
   `pgl2_7DihedralHom : DihedralGroup 7 →* PGL(2, ZMod 7)`, canonical dihedral subgroup
   `pgl2_7Subgroup14` of order `14` and index `24`, and `Nat.card PGL(2, ZMod 7) = 336`.

2. **Single conjugacy class of subgroups of order `14` in `PGL(2, ZMod 7)`**:
   Every subgroup `K ≤ PGL(2, ZMod 7)` of order `14` is conjugate in `PGL(2, ZMod 7)` to
   `pgl2_7Subgroup14` (and hence isomorphic to `DihedralGroup 7`), proved via Sylow `7`-theory
   and upper-triangular normalizer reduction.

3. **Coset equivariance and invariant `invRatio24`**:
   `PGL(2, ZMod 7)`-equivariant bijection
   `pgl2_7CosetEquivModel24 : (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ≃ CosetModel24` and the
   `PGL(2, ZMod 7)`-invariant symmetric function
   `invRatio24 : CosetModel24 → CosetModel24 → ZMod 7`.

## Main declarations

- `Papers.arxiv_2112_00276.ProjLine7`, `Papers.arxiv_2112_00276.CubeRoot7`,
  `Papers.arxiv_2112_00276.CosetModel24`,
  `Papers.arxiv_2112_00276.pgl2_7DihedralHom`,
  `Papers.arxiv_2112_00276.pgl2_7Subgroup14`,
  `Papers.arxiv_2112_00276.dihedralMulEquivSubgroup14`,
  `Papers.arxiv_2112_00276.card_pgl2_7`,
  `Papers.arxiv_2112_00276.card_pgl2_7Subgroup14`,
  `Papers.arxiv_2112_00276.card_quotient_pgl2_7Subgroup14`.
- `Papers.arxiv_2112_00276.exists_conj_pgl2_7Subgroup14_of_card_eq`,
  `Papers.arxiv_2112_00276.card_eq_14_iff_exists_conj_pgl2_7Subgroup14`,
  `Papers.arxiv_2112_00276.nonempty_mulEquiv_dihedral_of_card_eq`.
- `Papers.arxiv_2112_00276.pgl2_7CosetEquivModel24`,
  `Papers.arxiv_2112_00276.pgl2_7CosetEquivModel24_one`,
  `Papers.arxiv_2112_00276.pgl2_7CosetEquivModel24_smul`,
  `Papers.arxiv_2112_00276.invRatio24`,
  `Papers.arxiv_2112_00276.invRatio24_symm`,
  `Papers.arxiv_2112_00276.invRatio24_smul`.

## Source correspondence

`main.tex` (Section 5, ):
-  (lines 395--401): `pgl2_7DihedralHom`, `pgl2_7Subgroup14`, `card_pgl2_7`,
  `exists_conj_pgl2_7Subgroup14_of_card_eq`, `nonempty_mulEquiv_dihedral_of_card_eq`,
  `pgl2_7CosetEquivModel24`, `invRatio24`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00276

open scoped Matrix MatrixGroups

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Projective Line `ProjLine7`, `CosetModel24`, and Group Action of `PGL(2, ZMod 7)` -/

section ProjLineAndModel24

/-- Normalized representative predicate for points of the projective line over `ZMod 7`:
`![x, 1]` for `x : ZMod 7` and `![1, 0]` for infinity. -/
def IsProjLine7Rep (v : Fin 2 → ZMod 7) : Prop :=
  v 1 = 1 ∨ (v 1 = 0 ∧ v 0 = 1)

/-- Decidable representative predicate `IsProjLine7Rep`. -/
instance instDecidablePredIsProjLine7Rep : DecidablePred IsProjLine7Rep := fun v ↦
  inferInstanceAs (Decidable (v 1 = 1 ∨ (v 1 = 0 ∧ v 0 = 1)))

/-- The `8`-element projective line over `ZMod 7`. -/
abbrev ProjLine7 : Type := {v : Fin 2 → ZMod 7 // IsProjLine7Rep v}

/-- `ProjLine7` has `8` elements. -/
theorem card_projLine7 : Fintype.card ProjLine7 = 8 := by decide

/-- Point at infinity `![1, 0]` in `ProjLine7`. -/
def ptInf7 : ProjLine7 := ⟨![1, 0], Or.inr ⟨rfl, rfl⟩⟩

@[simp]
theorem ptInf7_val_zero : ptInf7.1 0 = 1 := rfl

@[simp]
theorem ptInf7_val_one : ptInf7.1 1 = 0 := rfl

/-- A point `p : ProjLine7` equals `ptInf7` if and only if its second coordinate vanishes. -/
theorem eq_ptInf7_iff (p : ProjLine7) : p = ptInf7 ↔ p.1 1 = 0 := by
  refine ⟨fun h ↦ h ▸ rfl, fun h1 ↦ Subtype.ext ?_⟩
  rcases p.2 with hp1 | ⟨_, hp0⟩
  · exact absurd (hp1.symm.trans h1) one_ne_zero
  · ext k; fin_cases k <;> simp [ptInf7, hp0, h1]

/-- A point `p : ProjLine7` differs from `ptInf7` if and only if `p.1 1 = 1`. -/
theorem ne_ptInf7_iff (p : ProjLine7) : p ≠ ptInf7 ↔ p.1 1 = 1 := by
  rw [ne_eq, eq_ptInf7_iff]
  rcases p.2 with hp1 | ⟨hp1, _⟩
  · exact ⟨fun _ ↦ hp1, fun _ h0 ↦ one_ne_zero (hp1.symm.trans h0)⟩
  · exact ⟨fun hne ↦ absurd hp1 hne, fun h1 ↦ absurd (hp1.symm.trans h1) zero_ne_one⟩

/-- Every normalized representative `p.1` in `ProjLine7` is a nonzero vector. -/
theorem projLine7_ne_zero (p : ProjLine7) : p.1 ≠ 0 := by
  intro h
  rcases p.2 with h1 | ⟨_, h0⟩
  · have : p.1 1 = 0 := congrFun h 1
    rw [h1] at this; exact one_ne_zero this
  · have : p.1 0 = 0 := congrFun h 0
    rw [h0] at this; exact one_ne_zero this

/-- Canonical normalizing scalar for a nonzero vector `v : Fin 2 → ZMod 7` into `IsProjLine7Rep`. -/
def normScale7 (v : Fin 2 → ZMod 7) : ZMod 7 :=
  if v 1 ≠ 0 then (v 1)⁻¹ else (v 0)⁻¹

/-- Definitional unfolding of `normScale7`. -/
theorem normScale7_def (v : Fin 2 → ZMod 7) :
    normScale7 v = if v 1 ≠ 0 then (v 1)⁻¹ else (v 0)⁻¹ := rfl

/-- `normScale7 v` is nonzero whenever `v ≠ 0`. -/
theorem normScale7_ne_zero {v : Fin 2 → ZMod 7} (hv : v ≠ 0) : normScale7 v ≠ 0 := by
  dsimp [normScale7]
  by_cases hv1 : v 1 ≠ 0
  · simp [hv1]
  · push Not at hv1
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> simp [h0, hv1])
    simp [hv1, hv0]

/-- Normalized representative vector in `Fin 2 → ZMod 7` associated with `v`. -/
def toProjLine7Vec (v : Fin 2 → ZMod 7) : Fin 2 → ZMod 7 :=
  if v ≠ 0 then normScale7 v • v else ![1, 0]

/-- For nonzero `v`, `toProjLine7Vec v` equals `normScale7 v • v`. -/
theorem toProjLine7Vec_eq_smul {v : Fin 2 → ZMod 7} (hv : v ≠ 0) :
    toProjLine7Vec v = normScale7 v • v := by
  simp [toProjLine7Vec, hv]

/-- `toProjLine7Vec v` always satisfies `IsProjLine7Rep`. -/
lemma isProjLine7Rep_toProjLine7Vec (v : Fin 2 → ZMod 7) :
    IsProjLine7Rep (toProjLine7Vec v) := by
  dsimp [toProjLine7Vec, IsProjLine7Rep]
  by_cases hv : v ≠ 0
  · simp only [hv]
    dsimp [normScale7]
    by_cases hv1 : v 1 ≠ 0
    · exact Or.inl (by simp [hv1])
    · push Not at hv1
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> simp [h0, hv1])
      exact Or.inr ⟨by simp [hv1], by simp [hv1, inv_mul_cancel₀ hv0]⟩
  · push Not at hv
    simp [hv]

/-- On an already normalized point `p : ProjLine7`, `normScale7 p.1 = 1`. -/
theorem normScale7_projLine7 (p : ProjLine7) : normScale7 p.1 = 1 := by
  rcases p.2 with h1 | ⟨h1, h0⟩
  · simp [normScale7, h1]
  · simp [normScale7, h1, h0]

private lemma toProjLine7Vec_self (p : ProjLine7) : toProjLine7Vec p.1 = p.1 := by
  rw [toProjLine7Vec_eq_smul (projLine7_ne_zero p), normScale7_projLine7 p, one_smul]

private lemma normScale7_smul {s : ZMod 7} (hs : s ≠ 0) {v : Fin 2 → ZMod 7} (hv : v ≠ 0) :
    normScale7 (s • v) * s = normScale7 v := by
  dsimp [normScale7]
  by_cases hv1 : v 1 ≠ 0
  · have hsv1 : s * v 1 ≠ 0 := mul_ne_zero hs hv1
    change (if s * v 1 ≠ 0 then (s * v 1)⁻¹ else (s * v 0)⁻¹) * s =
      if v 1 ≠ 0 then (v 1)⁻¹ else (v 0)⁻¹
    simp only [hv1, hsv1, ne_eq, not_false_eq_true, ↓reduceIte]
    field_simp
  · push Not at hv1
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> simp [h0, hv1])
    change (if s * v 1 ≠ 0 then (s * v 1)⁻¹ else (s * v 0)⁻¹) * s =
      if v 1 ≠ 0 then (v 1)⁻¹ else (v 0)⁻¹
    simp only [hv1, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte]
    field_simp

private lemma toProjLine7Vec_smul {s : ZMod 7} (hs : s ≠ 0) {v : Fin 2 → ZMod 7} (hv : v ≠ 0) :
    toProjLine7Vec (s • v) = toProjLine7Vec v := by
  have hsv : s • v ≠ 0 := fun h0 ↦ hv (by simpa [smul_smul, hs] using congrArg (s⁻¹ • ·) h0)
  rw [toProjLine7Vec_eq_smul hsv, toProjLine7Vec_eq_smul hv, smul_smul, normScale7_smul hs hv]

/-- Projection of a vector `v : Fin 2 → ZMod 7` onto `ProjLine7` (mapping `0` to `ptInf7`). -/
def toProjLine7 (v : Fin 2 → ZMod 7) : ProjLine7 :=
  ⟨toProjLine7Vec v, isProjLine7Rep_toProjLine7Vec v⟩

/-- Invertible `2 × 2` matrices over `ZMod 7` preserve nonzero vectors under `mulVec`. -/
theorem gl2_mulVec_ne_zero (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7))
    {v : Fin 2 → ZMod 7} (hv : v ≠ 0) :
    (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ v ≠ 0 := by
  intro h0
  apply hv
  calc v = (((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) : Matrix _ _ _) *
      (A : Matrix _ _ _)) *ᵥ v := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
    _ = ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) : Matrix _ _ _) *ᵥ
        ((A : Matrix _ _ _) *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
    _ = 0 := by rw [h0, Matrix.mulVec_zero]

private lemma scalar_mulVec (u : (ZMod 7)ˣ) (v : Fin 2 → ZMod 7) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
      Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ v = (u : ZMod 7) • v := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Projective action of `GL(2, ZMod 7)` on `ProjLine7`. -/
noncomputable scoped instance instMulActionGL2ProjLine7 :
    MulAction (Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) ProjLine7 where
  smul A p := toProjLine7 ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1)
  one_smul p := by
    apply Subtype.ext
    change toProjLine7Vec
      (((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) : Matrix _ _ _) *ᵥ p.1) = p.1
    rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, toProjLine7Vec_self]
  mul_smul A B p := by
    apply Subtype.ext
    have hBp : (B : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1 ≠ 0 :=
      gl2_mulVec_ne_zero B (projLine7_ne_zero p)
    have hABp : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ
        ((B : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1) ≠ 0 := by
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul]
      exact gl2_mulVec_ne_zero (A * B) (projLine7_ne_zero p)
    change toProjLine7Vec
        (((A * B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) : Matrix _ _ _) *ᵥ p.1) =
      toProjLine7Vec ((A : Matrix _ _ _) *ᵥ toProjLine7Vec ((B : Matrix _ _ _) *ᵥ p.1))
    rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      toProjLine7Vec_eq_smul hBp, Matrix.mulVec_smul,
      toProjLine7Vec_smul (normScale7_ne_zero hBp) hABp]

/-- Scalar matrices in `GL(2, ZMod 7)` act trivially on `ProjLine7`. -/
lemma projLine7_gl2_scalar_triv (u : (ZMod 7)ˣ) (p : ProjLine7) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u • p = p := Subtype.ext <| by
  change toProjLine7Vec (((Matrix.GeneralLinearGroup.scalar (Fin 2) u :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) : Matrix _ _ _) *ᵥ p.1) = p.1
  rw [scalar_mulVec, toProjLine7Vec_smul u.ne_zero (projLine7_ne_zero p), toProjLine7Vec_self]

/-- Induced action of `PGL(2, ZMod 7)` on `ProjLine7`. -/
noncomputable scoped instance instMulActionPGL2ProjLine7 : MulAction PGL(2, ZMod 7) ProjLine7 :=
  Matrix.ProjGenLinGroup.mulActionOfGL projLine7_gl2_scalar_triv

/-- Normalized vector formula for `Matrix.ProjGenLinGroup.mk A • p` on `ProjLine7`. -/
theorem pgl2_mk_smul_projLine7_val (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7))
    (p : ProjLine7) :
    (Matrix.ProjGenLinGroup.mk A • p).1 =
      normScale7 ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1) •
        ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1) := by
  have h1 : (Matrix.ProjGenLinGroup.mk A • p).1 =
      toProjLine7Vec ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1) := by
    have h2 : Matrix.ProjGenLinGroup.mk A • p = A • p :=
      Matrix.ProjGenLinGroup.mk_smul projLine7_gl2_scalar_triv A p
    rw [h2]
    rfl
  rw [h1, toProjLine7Vec_eq_smul (gl2_mulVec_ne_zero A (projLine7_ne_zero p))]

/-- Subgroup `{1, 2, 4}` of nonzero cubes in `(ZMod 7)`, indexing the `3` coset sheets over
`ProjLine7`. -/
abbrev CubeRoot7 : Type := {q : ZMod 7 // q ^ 3 = 1}

/-- `CubeRoot7` has `3` elements `{1, 2, 4}`. -/
theorem card_cubeRoot7 : Fintype.card CubeRoot7 = 3 := by decide

/-- Multiplication on the subgroup `CubeRoot7` of cube roots of unity in `ZMod 7`. -/
def cubeRoot7Mul (q₁ q₂ : CubeRoot7) : CubeRoot7 :=
  ⟨q₁.1 * q₂.1, by rw [mul_pow, q₁.2, q₂.2, mul_one]⟩

@[simp]
theorem cubeRoot7Mul_val (q₁ q₂ : CubeRoot7) : (cubeRoot7Mul q₁ q₂).1 = q₁.1 * q₂.1 := rfl

/-- Identity element `1` of `CubeRoot7`. -/
def cubeRoot7One : CubeRoot7 := ⟨1, one_pow 3⟩

@[simp]
theorem cubeRoot7One_val : cubeRoot7One.1 = 1 := rfl

/-- Squaring map `u ↦ u^2` from nonzero elements of `ZMod 7` into `CubeRoot7` (`0 ↦ 1`). -/
def sqToCubeRoot7 (u : ZMod 7) : CubeRoot7 :=
  ⟨if u = 0 then 1 else u ^ 2, by revert u; decide⟩

/-- On nonzero `u : ZMod 7`, `(sqToCubeRoot7 u).1 = u ^ 2`. -/
theorem sqToCubeRoot7_ne_zero {u : ZMod 7} (hu : u ≠ 0) :
    (sqToCubeRoot7 u).1 = u ^ 2 := by
  simp [sqToCubeRoot7, hu]

private lemma sqToCubeRoot7_mul {u v : ZMod 7} (hu : u ≠ 0) (hv : v ≠ 0) :
    cubeRoot7Mul (sqToCubeRoot7 u) (sqToCubeRoot7 v) = sqToCubeRoot7 (u * v) := by
  apply Subtype.ext
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  simp [cubeRoot7Mul, sqToCubeRoot7, hu, hv, huv, mul_pow]

private lemma sqToCubeRoot7_cube {s : ZMod 7} (hs : s ≠ 0) :
    sqToCubeRoot7 (s ^ 3) = cubeRoot7One := by
  apply Subtype.ext
  revert s hs; decide

/-- The `24`-element `PGL(2, ZMod 7)`-set modeling `PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14`. -/
abbrev CosetModel24 : Type := ProjLine7 × CubeRoot7

/-- `CosetModel24` has `24` elements. -/
theorem card_cosetModel24 : Fintype.card CosetModel24 = 24 := by decide

/-- Base point `(ptInf7, 1)` of `CosetModel24`. -/
def baseModel24 : CosetModel24 := (ptInf7, ⟨1, one_pow 3⟩)

@[simp]
theorem baseModel24_fst : baseModel24.1 = ptInf7 := rfl

@[simp]
theorem baseModel24_snd : baseModel24.2 = cubeRoot7One := rfl

/-- Fiber multiplier `(normScale7 (A *ᵥ p.1))⁻¹ * det A` governing the `GL(2, ZMod 7)` action on
`CosetModel24`. -/
def gl2ActScale (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) (p : ProjLine7) : ZMod 7 :=
  (normScale7 ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1))⁻¹ * (A.det : ZMod 7)

/-- `gl2ActScale A p` is always nonzero in `ZMod 7`. -/
theorem gl2ActScale_ne_zero (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) (p : ProjLine7) :
    gl2ActScale A p ≠ 0 :=
  mul_ne_zero (inv_ne_zero (normScale7_ne_zero (gl2_mulVec_ne_zero A (projLine7_ne_zero p))))
    A.det.ne_zero

private lemma gl2ActScale_mul (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) (p : ProjLine7) :
    sqToCubeRoot7 (gl2ActScale (A * B) p) =
      cubeRoot7Mul (sqToCubeRoot7 (gl2ActScale A (B • p)))
        (sqToCubeRoot7 (gl2ActScale B p)) := by
  have hBp : (B : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1 ≠ 0 :=
    gl2_mulVec_ne_zero B (projLine7_ne_zero p)
  have hABp : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ
      ((B : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1) ≠ 0 := by
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul]
    exact gl2_mulVec_ne_zero (A * B) (projLine7_ne_zero p)
  have hBsmul : (B • p : ProjLine7).1 = normScale7 ((B : Matrix _ _ _) *ᵥ p.1) •
      ((B : Matrix _ _ _) *ᵥ p.1) := by
    have h1 : (B • p : ProjLine7).1 = toProjLine7Vec ((B : Matrix _ _ _) *ᵥ p.1) := rfl
    rw [h1, toProjLine7Vec_eq_smul hBp]
  have hns : normScale7 ((A : Matrix _ _ _) *ᵥ (B • p : ProjLine7).1) *
      normScale7 ((B : Matrix _ _ _) *ᵥ p.1) =
      normScale7 (((A * B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
        Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1) := by
    rw [hBsmul, Matrix.mulVec_smul, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    exact normScale7_smul (normScale7_ne_zero hBp) hABp
  rw [sqToCubeRoot7_mul (gl2ActScale_ne_zero A (B • p)) (gl2ActScale_ne_zero B p)]
  congr 1
  change (normScale7 (((A * B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
      Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1))⁻¹ *
      (((A * B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)).det : ZMod 7)) =
    (normScale7 ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ (B • p).1))⁻¹ * (A.det : ZMod 7) *
      ((normScale7 ((B : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1))⁻¹ * (B.det : ZMod 7))
  rw [Matrix.GeneralLinearGroup.coe_mul] at hns ⊢
  rw [← hns, mul_inv_rev, map_mul, Units.val_mul]
  ring

private lemma gl2ActScale_one (p : ProjLine7) :
    gl2ActScale (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) p = 1 := by
  have h1 : ((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
      Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1 = p.1 := by
    rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
  dsimp [gl2ActScale]
  change (normScale7 (((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
      Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1))⁻¹ *
    ((1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)).det : ZMod 7) = 1
  rw [h1, normScale7_projLine7 p, map_one, Units.val_one, inv_one, one_mul]

/-- Twisted `GL(2, ZMod 7)` action on the `24`-element sheeted projective line `CosetModel24`. -/
noncomputable scoped instance instMulActionGL2CosetModel24 :
    MulAction (Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) CosetModel24 where
  smul A z := (A • z.1, cubeRoot7Mul (sqToCubeRoot7 (gl2ActScale A z.1)) z.2)
  one_smul z := by
    apply Prod.ext
    · exact one_smul _ z.1
    · apply Subtype.ext
      change (sqToCubeRoot7 (gl2ActScale (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7))
        z.1)).1 * z.2.1 = z.2.1
      rw [gl2ActScale_one]
      simp [sqToCubeRoot7]
  mul_smul A B z := by
    apply Prod.ext
    · exact mul_smul A B z.1
    · change cubeRoot7Mul (sqToCubeRoot7 (gl2ActScale (A * B) z.1)) z.2 =
        cubeRoot7Mul (sqToCubeRoot7 (gl2ActScale A (B • z.1)))
          (cubeRoot7Mul (sqToCubeRoot7 (gl2ActScale B z.1)) z.2)
      have hassoc : ∀ a b c : CubeRoot7, cubeRoot7Mul (cubeRoot7Mul a b) c =
          cubeRoot7Mul a (cubeRoot7Mul b c) := by
        intro a b c; apply Subtype.ext; exact mul_assoc a.1 b.1 c.1
      rw [← hassoc, ← gl2ActScale_mul A B z.1]

private lemma scalar_gl2ActScale_cube (u : (ZMod 7)ˣ) (p : ProjLine7) :
    sqToCubeRoot7 (gl2ActScale (Matrix.GeneralLinearGroup.scalar (Fin 2) u) p) =
      cubeRoot7One := by
  have hp : p.1 ≠ 0 := projLine7_ne_zero p
  have h1 : ((Matrix.GeneralLinearGroup.scalar (Fin 2) u :
      Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
      Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1 = (u : ZMod 7) • p.1 := scalar_mulVec u p.1
  have hns : normScale7 ((u : ZMod 7) • p.1) * (u : ZMod 7) = normScale7 p.1 :=
    normScale7_smul u.ne_zero hp
  rw [normScale7_projLine7 p] at hns
  have hinv : (normScale7 ((u : ZMod 7) • p.1))⁻¹ = (u : ZMod 7) := by
    have hne : normScale7 ((u : ZMod 7) • p.1) ≠ 0 :=
      normScale7_ne_zero fun h0 ↦ hp <| by
        have h2 : (u : ZMod 7)⁻¹ • ((u : ZMod 7) • p.1) = (u : ZMod 7)⁻¹ • 0 :=
          congrArg ((u : ZMod 7)⁻¹ • ·) h0
        rw [smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul, smul_zero] at h2
        exact h2
    field_simp [hne] at hns ⊢
    exact hns.symm
  have hdet : ((Matrix.GeneralLinearGroup.scalar (Fin 2) u).det : ZMod 7) = (u : ZMod 7) ^ 2 := by
    simp [Matrix.GeneralLinearGroup.det_scalar]
  have hsc : gl2ActScale (Matrix.GeneralLinearGroup.scalar (Fin 2) u) p = (u : ZMod 7) ^ 3 := by
    change (normScale7 (((Matrix.GeneralLinearGroup.scalar (Fin 2) u :
        Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
        Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p.1))⁻¹ *
      ((Matrix.GeneralLinearGroup.scalar (Fin 2) u).det : ZMod 7) = (u : ZMod 7) ^ 3
    rw [h1, hinv, hdet]
    ring
  rw [hsc]
  exact sqToCubeRoot7_cube u.ne_zero

/-- Scalar matrices in `GL(2, ZMod 7)` act trivially on `CosetModel24`. -/
lemma cosetModel24_gl2_scalar_triv (u : (ZMod 7)ˣ) (z : CosetModel24) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u • z = z := by
  have hsm : Matrix.GeneralLinearGroup.scalar (Fin 2) u • z =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u • z.1,
        cubeRoot7Mul (sqToCubeRoot7 (gl2ActScale (Matrix.GeneralLinearGroup.scalar (Fin 2) u) z.1))
          z.2) := rfl
  rw [hsm]
  apply Prod.ext
  · exact projLine7_gl2_scalar_triv u z.1
  · dsimp
    rw [scalar_gl2ActScale_cube]
    apply Subtype.ext; exact one_mul z.2.1

/-- Induced action of `PGL(2, ZMod 7)` on `CosetModel24`. -/
noncomputable scoped instance instMulActionPGL2CosetModel24 :
    MulAction PGL(2, ZMod 7) CosetModel24 :=
  Matrix.ProjGenLinGroup.mulActionOfGL cosetModel24_gl2_scalar_triv

/-- First coordinate of `Matrix.ProjGenLinGroup.mk A • z` in `CosetModel24`. -/
theorem pgl2_mk_smul_cosetModel24_fst (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7))
    (z : CosetModel24) :
    (Matrix.ProjGenLinGroup.mk A • z).1 = Matrix.ProjGenLinGroup.mk A • z.1 := by
  have h1 : Matrix.ProjGenLinGroup.mk A • z = A • z :=
    Matrix.ProjGenLinGroup.mk_smul cosetModel24_gl2_scalar_triv A z
  have h2 : Matrix.ProjGenLinGroup.mk A • z.1 = A • z.1 :=
    Matrix.ProjGenLinGroup.mk_smul projLine7_gl2_scalar_triv A z.1
  rw [h1, h2]
  rfl

/-- Second coordinate of `Matrix.ProjGenLinGroup.mk A • z` in `CosetModel24`. -/
theorem pgl2_mk_smul_cosetModel24_snd (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7))
    (z : CosetModel24) :
    (Matrix.ProjGenLinGroup.mk A • z).2 =
      cubeRoot7Mul (sqToCubeRoot7 (gl2ActScale A z.1)) z.2 := by
  have h1 : Matrix.ProjGenLinGroup.mk A • z = A • z :=
    Matrix.ProjGenLinGroup.mk_smul cosetModel24_gl2_scalar_triv A z
  rw [h1]
  rfl

/-- `Prod.fst : CosetModel24 → ProjLine7` is `PGL(2, ZMod 7)`-equivariant. -/
theorem pgl2_smul_fst (g : PGL(2, ZMod 7)) (z : CosetModel24) :
    (g • z).1 = g • z.1 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  exact pgl2_mk_smul_cosetModel24_fst A z

private lemma pgl2_faithful_projLine7 {g : PGL(2, ZMod 7)}
    (hg : ∀ p : ProjLine7, g • p = p) : g = 1 := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  have h10 : A.1 1 0 = 0 := by
    have h := congrArg (fun p : ProjLine7 ↦ p.1 1) (hg ptInf7)
    rw [pgl2_mk_smul_projLine7_val] at h
    have hmul := gl2_mulVec_ne_zero A (projLine7_ne_zero ptInf7)
    have hv1 : ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ ptInf7.1) 1 = A.1 1 0 := by
      simp [ptInf7, Matrix.mulVec, dotProduct]
    rw [Pi.smul_apply, smul_eq_mul, hv1] at h
    exact (mul_eq_zero.mp h).resolve_left (normScale7_ne_zero hmul)
  let p0 : ProjLine7 := ⟨![0, 1], Or.inl rfl⟩
  have h01 : A.1 0 1 = 0 := by
    have h := congrArg (fun p : ProjLine7 ↦ p.1 0) (hg p0)
    rw [pgl2_mk_smul_projLine7_val] at h
    have hmul := gl2_mulVec_ne_zero A (projLine7_ne_zero p0)
    have hv0 : ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ p0.1) 0 = A.1 0 1 := by
      simp [p0, Matrix.mulVec, dotProduct]
    rw [Pi.smul_apply, smul_eq_mul, hv0] at h
    exact (mul_eq_zero.mp h).resolve_left (normScale7_ne_zero hmul)
  let p1 : ProjLine7 := ⟨![1, 1], Or.inl rfl⟩
  have hdiag : A.1 0 0 = A.1 1 1 := by
    have h := congrArg Subtype.val (hg p1)
    rw [pgl2_mk_smul_projLine7_val] at h
    have hmul := gl2_mulVec_ne_zero A (projLine7_ne_zero p1)
    have hz0 := congrFun h 0
    have hz1 := congrFun h 1
    simp only [Pi.smul_apply, smul_eq_mul, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, h01, h10, add_zero, zero_add, mul_one] at hz0 hz1
    exact mul_left_cancel₀ (normScale7_ne_zero hmul) (hz0.trans hz1.symm)
  have h00_ne : A.1 0 0 ≠ 0 := by
    intro h00
    have hdet := A.det.ne_zero
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h01] at hdet
    simp at hdet
  let u : (ZMod 7)ˣ := Units.mk0 (A.1 0 0) h00_ne
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨u, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u, h01, h10, hdiag]

/-- Faithfulness of the `PGL(2, ZMod 7)` action on `CosetModel24`. -/
theorem pgl2_faithful_cosetModel24 {g : PGL(2, ZMod 7)}
    (hg : ∀ z : CosetModel24, g • z = z) : g = 1 :=
  pgl2_faithful_projLine7 fun p ↦ by
    have h := congrArg Prod.fst (hg (p, cubeRoot7One))
    rwa [pgl2_smul_fst] at h

end ProjLineAndModel24

/-! ### 2. Dihedral Subgroup `D₁₄ ≤ PGL(2, 7)` and Order `336` of `PGL(2, 7)` -/

section DihedralAndPGL2Order

/-- Explicit `2 × 2` matrix in `GL(2, ZMod 7)` constructed from entries `a, b, c, d` with
`a * d - b * c ≠ 0`. -/
def gl2Of (a b c d : ZMod 7) (hdet : a * d - b * c ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![a, b], ![c, d]])
    (by simpa [Matrix.det_fin_two] using hdet)

/-- Underlying `2 × 2` matrix of `gl2Of a b c d hdet`. -/
theorem gl2Of_val (a b c d : ZMod 7) (hdet : a * d - b * c ≠ 0) :
    (gl2Of a b c d hdet : Matrix (Fin 2) (Fin 2) (ZMod 7)) = Matrix.of ![![a, b], ![c, d]] := rfl

@[simp]
theorem gl2Of_det (a b c d : ZMod 7) (hdet : a * d - b * c ≠ 0) :
    (gl2Of a b c d hdet : Matrix (Fin 2) (Fin 2) (ZMod 7)).det = a * d - b * c := by
  simp [gl2Of_val, Matrix.det_fin_two]

/-- Determinant value in `ZMod 7` of `gl2Of a b c d hdet`. -/
theorem gl2Of_val_det (a b c d : ZMod 7) (hdet : a * d - b * c ≠ 0) :
    ((gl2Of a b c d hdet).det : ZMod 7) = a * d - b * c := by
  simp

private lemma upperGLDetNeZero (a : (ZMod 7)ˣ) (b : ZMod 7) :
    (a : ZMod 7) * 1 - b * 0 ≠ 0 := by
  simp

/-- Upper-triangular projective matrix `[[a, b], [0, 1]]` in `PGL(2, ZMod 7)`. -/
def upperPGL (a : (ZMod 7)ˣ) (b : ZMod 7) : PGL(2, ZMod 7) :=
  Matrix.ProjGenLinGroup.mk (gl2Of a b 0 1 (by simp))

/-- Definitional unfolding of `upperPGL`. -/
theorem upperPGL_def (a : (ZMod 7)ˣ) (b : ZMod 7) :
    upperPGL a b = Matrix.ProjGenLinGroup.mk (gl2Of a b 0 1 (by simp)) := rfl

/-- `upperPGL 1 0` is the identity element of `PGL(2, ZMod 7)`. -/
theorem upperPGL_one_zero : upperPGL 1 0 = 1 := by
  dsimp [upperPGL]
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2Of]

/-- Multiplication law for upper-triangular projective matrices `upperPGL`. -/
theorem upperPGL_mul (a₁ a₂ : (ZMod 7)ˣ) (b₁ b₂ : ZMod 7) :
    upperPGL a₁ b₁ * upperPGL a₂ b₂ =
      upperPGL (a₁ * a₂) ((a₁ : ZMod 7) * b₂ + b₁) := by
  dsimp [upperPGL]
  rw [← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gl2Of, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, add_comm]

private lemma upperPGL_eq_upperPGL_iff (a₁ a₂ : (ZMod 7)ˣ) (b₁ b₂ : ZMod 7) :
    upperPGL a₁ b₁ = upperPGL a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  dsimp [upperPGL] at h
  rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  have h11 := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hu 1 1
  have hu1 : (u : ZMod 7) = 1 := by
    simpa [gl2Of, Matrix.mul_apply, Fin.sum_univ_two] using h11
  have h00 := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hu 0 0
  have h01 := (Matrix.GeneralLinearGroup.ext_iff _ _).mp hu 0 1
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, gl2Of_val,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, mul_zero,
    add_zero, zero_add, hu1, mul_one] at h00 h01
  exact ⟨Units.ext h00, h01⟩

/-- Canonical injective group homomorphism `DihedralGroup 7 →* PGL(2, ZMod 7)` sending
`r i ↦ mk [[1, i], [0, 1]]` and `sr i ↦ mk [[-1, -i], [0, 1]]`. -/
def pgl2_7DihedralHom : DihedralGroup 7 →* PGL(2, ZMod 7) where
  toFun
    | .r i => Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
        (Matrix.of ![![1, i], ![0, 1]]) (by simp [Matrix.det_fin_two]))
    | .sr i => Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
        (Matrix.of ![![-1, -i], ![0, 1]]) (by simp [Matrix.det_fin_two]))
  map_one' := by
    change upperPGL 1 0 = 1
    exact upperPGL_one_zero
  map_mul' x y := by
    have hr : ∀ i : ZMod 7, Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
        (Matrix.of ![![1, i], ![0, 1]]) (by simp [Matrix.det_fin_two])) = upperPGL 1 i := fun _ ↦
      rfl
    have hsr : ∀ i : ZMod 7, Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero
        (Matrix.of ![![-1, -i], ![0, 1]]) (by simp [Matrix.det_fin_two])) = upperPGL (-1) (-i) :=
      fun _ ↦ rfl
    cases x with
    | r i =>
      cases y with
      | r j =>
        simp only [DihedralGroup.r_mul_r]
        rw [hr, hr, hr, upperPGL_mul, one_mul, Units.val_one, one_mul, add_comm]
      | sr j =>
        simp only [DihedralGroup.r_mul_sr]
        rw [hsr, hr, hsr, upperPGL_mul, one_mul, Units.val_one, one_mul]
        congr 1; ring
    | sr i =>
      cases y with
      | r j =>
        simp only [DihedralGroup.sr_mul_r]
        rw [hsr, hsr, hr, upperPGL_mul, mul_one, Units.val_neg, Units.val_one]
        congr 1; ring
      | sr j =>
        simp only [DihedralGroup.sr_mul_sr]
        rw [hr, hsr, hsr, upperPGL_mul]
        have hu1 : (-1 : (ZMod 7)ˣ) * (-1) = 1 := by decide
        rw [hu1]
        congr 1
        simp [Units.val_neg, Units.val_one]; ring

/-- Image of a rotation `DihedralGroup.r i` under `pgl2_7DihedralHom`. -/
theorem pgl2_7DihedralHom_r (i : ZMod 7) :
    pgl2_7DihedralHom (DihedralGroup.r i) = upperPGL 1 i := rfl

/-- Image of a reflection `DihedralGroup.sr i` under `pgl2_7DihedralHom`. -/
theorem pgl2_7DihedralHom_sr (i : ZMod 7) :
    pgl2_7DihedralHom (DihedralGroup.sr i) = upperPGL (-1) (-i) := rfl

/-- `pgl2_7DihedralHom` is injective. -/
theorem injective_pgl2_7DihedralHom : Function.Injective pgl2_7DihedralHom := by
  rw [injective_iff_map_eq_one]
  intro x hx
  cases x with
  | r i =>
    rw [pgl2_7DihedralHom_r, ← upperPGL_one_zero, upperPGL_eq_upperPGL_iff] at hx
    rw [hx.2, DihedralGroup.r_zero]
  | sr i =>
    rw [pgl2_7DihedralHom_sr, ← upperPGL_one_zero, upperPGL_eq_upperPGL_iff] at hx
    have hne : (-1 : (ZMod 7)ˣ) ≠ 1 := by decide
    exact absurd hx.1 hne

/-- Canonical dihedral subgroup of `PGL(2, ZMod 7)` of order `14`. -/
def pgl2_7Subgroup14 : Subgroup PGL(2, ZMod 7) :=
  pgl2_7DihedralHom.range

/-- Definitional unfolding of `pgl2_7Subgroup14`. -/
theorem pgl2_7Subgroup14_def : pgl2_7Subgroup14 = pgl2_7DihedralHom.range := rfl

/-- Explicit group isomorphism `DihedralGroup 7 ≃* pgl2_7Subgroup14`. -/
noncomputable def dihedralMulEquivSubgroup14 : DihedralGroup 7 ≃* pgl2_7Subgroup14 :=
  MonoidHom.ofInjective injective_pgl2_7DihedralHom

/-- `pgl2_7Subgroup14` has order `14`. -/
theorem card_pgl2_7Subgroup14 : Nat.card pgl2_7Subgroup14 = 14 := by
  have h1 : Nat.card pgl2_7Subgroup14 = Nat.card (DihedralGroup 7) :=
    Nat.card_congr dihedralMulEquivSubgroup14.symm.toEquiv
  rw [h1, Nat.card_eq_fintype_card, DihedralGroup.card]

private lemma upperPGL_smul_ptInf7 (a : (ZMod 7)ˣ) (b : ZMod 7) :
    upperPGL a b • ptInf7 = ptInf7 := by
  apply Subtype.ext
  rw [upperPGL, pgl2_mk_smul_projLine7_val]
  have hmul : (gl2Of a b 0 1 (upperGLDetNeZero a b) : Matrix _ _ _) *ᵥ ptInf7.1 =
      (a : ZMod 7) • ptInf7.1 := by
    ext i; fin_cases i <;> simp [gl2Of, ptInf7, Matrix.mulVec, dotProduct]
  have hne : (a : ZMod 7) • ptInf7.1 ≠ 0 := fun h0 ↦ (projLine7_ne_zero ptInf7) <| by
    have h2 : (a : ZMod 7)⁻¹ • ((a : ZMod 7) • ptInf7.1) = (a : ZMod 7)⁻¹ • 0 :=
      congrArg ((a : ZMod 7)⁻¹ • ·) h0
    rw [smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul, smul_zero] at h2
    exact h2
  rw [hmul, ← toProjLine7Vec_eq_smul hne,
    toProjLine7Vec_smul a.ne_zero (projLine7_ne_zero ptInf7), toProjLine7Vec_self]

/-- `upperPGL a b` lies in `pgl2_7Subgroup14` if and only if `a = 1` or `a = -1`. -/
theorem mem_pgl2_7Subgroup14_iff_upper {a : (ZMod 7)ˣ} {b : ZMod 7} :
    upperPGL a b ∈ pgl2_7Subgroup14 ↔ a = 1 ∨ a = -1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    cases x with
    | r i =>
      rw [pgl2_7DihedralHom_r, upperPGL_eq_upperPGL_iff] at hx
      exact Or.inl hx.1.symm
    | sr i =>
      rw [pgl2_7DihedralHom_sr, upperPGL_eq_upperPGL_iff] at hx
      exact Or.inr hx.1.symm
  · rintro (rfl | rfl)
    · exact ⟨DihedralGroup.r b, pgl2_7DihedralHom_r b⟩
    · exact ⟨DihedralGroup.sr (-b), by rw [pgl2_7DihedralHom_sr, neg_neg]⟩

/-- Action of an upper-triangular projective matrix `upperPGL a b` on `baseModel24`. -/
theorem upperPGL_smul_baseModel24 (a : (ZMod 7)ˣ) (b : ZMod 7) :
    upperPGL a b • baseModel24 =
      (ptInf7, sqToCubeRoot7 ((a : ZMod 7) ^ 2)) := by
  apply Prod.ext
  · change (upperPGL a b • baseModel24).1 = ptInf7
    rw [pgl2_smul_fst]
    exact upperPGL_smul_ptInf7 a b
  · rw [upperPGL, pgl2_mk_smul_cosetModel24_snd]
    have hmul : (gl2Of a b 0 1 (upperGLDetNeZero a b) : Matrix _ _ _) *ᵥ ptInf7.1 =
        (a : ZMod 7) • ptInf7.1 := by
      ext i; fin_cases i <;> simp [gl2Of, ptInf7, Matrix.mulVec, dotProduct]
    have hns : normScale7 ((a : ZMod 7) • ptInf7.1) * (a : ZMod 7) = normScale7 ptInf7.1 :=
      normScale7_smul a.ne_zero (projLine7_ne_zero ptInf7)
    rw [normScale7_projLine7 ptInf7] at hns
    have hne : normScale7 ((a : ZMod 7) • ptInf7.1) ≠ 0 :=
      normScale7_ne_zero fun h0 ↦ (projLine7_ne_zero ptInf7) <| by
        have h2 : (a : ZMod 7)⁻¹ • ((a : ZMod 7) • ptInf7.1) = (a : ZMod 7)⁻¹ • 0 :=
          congrArg ((a : ZMod 7)⁻¹ • ·) h0
        rw [smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul, smul_zero] at h2
        exact h2
    have hinv : (normScale7 ((a : ZMod 7) • ptInf7.1))⁻¹ = (a : ZMod 7) := by
      field_simp [hne] at hns ⊢
      exact hns.symm
    have hdet : ((gl2Of a b 0 1 (upperGLDetNeZero a b)).det : ZMod 7) = (a : ZMod 7) := by
      simp [gl2Of, Matrix.det_fin_two]
    have hsc : gl2ActScale (gl2Of a b 0 1 (upperGLDetNeZero a b)) baseModel24.1 =
        (a : ZMod 7) ^ 2 := by
      change (normScale7 ((gl2Of a b 0 1 (upperGLDetNeZero a b) : Matrix _ _ _) *ᵥ ptInf7.1))⁻¹ *
        ((gl2Of a b 0 1 (upperGLDetNeZero a b)).det : ZMod 7) = (a : ZMod 7) ^ 2
      rw [hmul, hinv, hdet, sq]
    rw [hsc]
    apply Subtype.ext
    change (sqToCubeRoot7 ((a : ZMod 7) ^ 2)).1 * 1 = (sqToCubeRoot7 ((a : ZMod 7) ^ 2)).1
    exact mul_one _

private lemma stabilizer_ptInf7_iff (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
    Matrix.ProjGenLinGroup.mk A • ptInf7 = ptInf7 ↔ A.1 1 0 = 0 := by
  refine ⟨fun h ↦ ?_, fun h10 ↦ ?_⟩
  · have h1 := congrArg (fun p : ProjLine7 ↦ p.1 1) h
    rw [pgl2_mk_smul_projLine7_val] at h1
    have hmul := gl2_mulVec_ne_zero A (projLine7_ne_zero ptInf7)
    have hv1 : ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ ptInf7.1) 1 = A.1 1 0 := by
      simp [ptInf7, Matrix.mulVec, dotProduct]
    rw [Pi.smul_apply, smul_eq_mul, hv1] at h1
    exact (mul_eq_zero.mp h1).resolve_left (normScale7_ne_zero hmul)
  · have h11_ne : A.1 1 1 ≠ 0 := by
      intro h11
      have hdet := A.det.ne_zero
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10, h11] at hdet
      simp at hdet
    have h00_ne : A.1 0 0 ≠ 0 := by
      intro h00
      have hdet := A.det.ne_zero
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h10] at hdet
      simp at hdet
    let a : (ZMod 7)ˣ := Units.mk0 (A.1 0 0 * (A.1 1 1)⁻¹) (mul_ne_zero h00_ne (inv_ne_zero h11_ne))
    let b : ZMod 7 := A.1 0 1 * (A.1 1 1)⁻¹
    have hmk : Matrix.ProjGenLinGroup.mk A = upperPGL a b := by
      dsimp [upperPGL]
      rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
      refine ⟨(Units.mk0 (A.1 1 1) h11_ne)⁻¹, ?_⟩
      ext i j
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Units.val_inv_eq_inv_val,
        Units.val_mk0, gl2Of_val]
      fin_cases i <;> fin_cases j <;> simp [a, b, h10, mul_inv_cancel₀ h11_ne]
    rw [hmk]
    exact upperPGL_smul_ptInf7 a b

private lemma mem_stabilizer_ptInf7_iff (g : PGL(2, ZMod 7)) :
    g ∈ MulAction.stabilizer PGL(2, ZMod 7) ptInf7 ↔
      ∃ (a : (ZMod 7)ˣ) (b : ZMod 7), g = upperPGL a b := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [MulAction.mem_stabilizer_iff, stabilizer_ptInf7_iff]
  refine ⟨fun h10 ↦ ?_, ?_⟩
  · have h11_ne : A.1 1 1 ≠ 0 := by
      intro h11
      have hdet := A.det.ne_zero
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10, h11] at hdet
      simp at hdet
    have h00_ne : A.1 0 0 ≠ 0 := by
      intro h00
      have hdet := A.det.ne_zero
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h10] at hdet
      simp at hdet
    let a : (ZMod 7)ˣ := Units.mk0 (A.1 0 0 * (A.1 1 1)⁻¹) (mul_ne_zero h00_ne (inv_ne_zero h11_ne))
    let b : ZMod 7 := A.1 0 1 * (A.1 1 1)⁻¹
    refine ⟨a, b, ?_⟩
    dsimp [upperPGL]
    rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨(Units.mk0 (A.1 1 1) h11_ne)⁻¹, ?_⟩
    ext i j
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Units.val_inv_eq_inv_val,
      Units.val_mk0, gl2Of_val]
    fin_cases i <;> fin_cases j <;> simp [a, b, h10, mul_inv_cancel₀ h11_ne]
  · rintro ⟨a, b, h⟩
    have hst : Matrix.ProjGenLinGroup.mk A • ptInf7 = ptInf7 := by
      rw [h]; exact upperPGL_smul_ptInf7 a b
    exact (stabilizer_ptInf7_iff A).mp hst

/-- The point-stabilizer of `baseModel24` in `PGL(2, ZMod 7)` is `pgl2_7Subgroup14`. -/
theorem stabilizer_baseModel24 :
    MulAction.stabilizer PGL(2, ZMod 7) baseModel24 = pgl2_7Subgroup14 := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hinf : g • ptInf7 = ptInf7 := by
      have h := congrArg Prod.fst hg
      rwa [pgl2_smul_fst] at h
    obtain ⟨a, b, rfl⟩ := (mem_stabilizer_ptInf7_iff g).mp ((MulAction.mem_stabilizer_iff).mpr hinf)
    rw [upperPGL_smul_baseModel24] at hg
    have hq : sqToCubeRoot7 ((a : ZMod 7) ^ 2) = cubeRoot7One := by
      have hs := congrArg Prod.snd hg
      exact hs
    have ha4 : (a : ZMod 7) ^ 4 = 1 := by
      have hval := congrArg Subtype.val hq
      rw [sqToCubeRoot7_ne_zero (pow_ne_zero 2 a.ne_zero)] at hval
      calc (a : ZMod 7) ^ 4 = ((a : ZMod 7) ^ 2) ^ 2 := by ring
        _ = (1 : ZMod 7) ^ 2 := by rw [hval]; rfl
        _ = 1 := one_pow 2
    have hpm : ∀ x : (ZMod 7)ˣ, (x : ZMod 7) ^ 4 = 1 → x = 1 ∨ x = -1 := by decide
    exact mem_pgl2_7Subgroup14_iff_upper.mpr (hpm a ha4)
  · obtain ⟨x, rfl⟩ := hg
    cases x with
    | r i =>
      rw [pgl2_7DihedralHom_r, upperPGL_smul_baseModel24]
      apply Prod.ext rfl
      apply Subtype.ext; decide
    | sr i =>
      rw [pgl2_7DihedralHom_sr, upperPGL_smul_baseModel24]
      apply Prod.ext rfl
      apply Subtype.ext; decide

/-- Transitivity of the `PGL(2, ZMod 7)` action on `CosetModel24`. -/
scoped instance instIsPretransitivePGL2CosetModel24 :
    MulAction.IsPretransitive PGL(2, ZMod 7) CosetModel24 where
  exists_smul_eq z₁ z₂ := by
    suffices hbase : ∀ z : CosetModel24, ∃ g : PGL(2, ZMod 7), g • baseModel24 = z by
      obtain ⟨g₁, hg₁⟩ := hbase z₁
      obtain ⟨g₂, hg₂⟩ := hbase z₂
      exact ⟨g₂ * g₁⁻¹, by rw [← hg₁, ← hg₂, mul_smul, inv_smul_smul]⟩
    rintro ⟨p, q⟩
    have hp : ∃ A_p : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7),
        Matrix.ProjGenLinGroup.mk A_p • baseModel24 = (p, cubeRoot7One) := by
      rcases p.2 with hp1 | ⟨hp1, hp0⟩
      · have hdet : (p.1 0) * 0 - (-1 : ZMod 7) * 1 ≠ 0 := by simp
        let Ap := gl2Of (p.1 0) (-1) 1 0 hdet
        refine ⟨Ap, ?_⟩
        have hmul : (Ap : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ ptInf7.1 = p.1 := by
          ext i; fin_cases i <;> simp [Ap, gl2Of, ptInf7, hp1, Matrix.mulVec, dotProduct]
        apply Prod.ext
        · apply Subtype.ext
          rw [pgl2_smul_fst, pgl2_mk_smul_projLine7_val]
          change normScale7 ((Ap : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ ptInf7.1) •
              ((Ap : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ ptInf7.1) = p.1
          rw [hmul, normScale7_projLine7 p, one_smul]
        · rw [pgl2_mk_smul_cosetModel24_snd]
          change cubeRoot7Mul (sqToCubeRoot7 (gl2ActScale Ap ptInf7)) cubeRoot7One = cubeRoot7One
          have hns : normScale7 p.1 = 1 := normScale7_projLine7 p
          have hdetAp : (Ap.det : ZMod 7) = 1 := by simp [Ap, gl2Of, Matrix.det_fin_two]
          have hsc : gl2ActScale Ap ptInf7 = 1 := by
            dsimp [gl2ActScale]
            rw [hmul, hns, hdetAp, inv_one, one_mul]
          rw [hsc]; apply Subtype.ext; decide
      · refine ⟨1, ?_⟩
        have hp_eq : p = ptInf7 := Subtype.ext <| by
          ext i; fin_cases i <;> simp [ptInf7, hp0, hp1]
        rw [hp_eq, map_one, one_smul]; rfl
    obtain ⟨Ap, hAp⟩ := hp
    have hq_ne : q.1 ≠ 0 := by
      intro h0
      have hq3 := q.2
      rw [h0, zero_pow (by decide)] at hq3
      exact zero_ne_one hq3
    let uq : (ZMod 7)ˣ := Units.mk0 q.1 hq_ne
    let gq := upperPGL uq 0
    have hgq : gq • baseModel24 = (ptInf7, q) := by
      rw [upperPGL_smul_baseModel24]
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [sqToCubeRoot7_ne_zero (pow_ne_zero 2 uq.ne_zero)]
      have hq4 : q.1 ^ 4 = q.1 := by
        calc q.1 ^ 4 = q.1 ^ 3 * q.1 := by ring
          _ = 1 * q.1 := by rw [q.2]
          _ = q.1 := one_mul _
      change (q.1 ^ 2) ^ 2 = q.1
      calc (q.1 ^ 2) ^ 2 = q.1 ^ 4 := by ring
        _ = q.1 := hq4
    refine ⟨Matrix.ProjGenLinGroup.mk Ap * gq, ?_⟩
    rw [mul_smul, hgq, Prod.ext_iff]
    have hAp_fst : (Matrix.ProjGenLinGroup.mk Ap • ptInf7) = p := by
      have h := congrArg Prod.fst hAp
      rwa [pgl2_smul_fst] at h
    have hAp_snd : sqToCubeRoot7 (gl2ActScale Ap ptInf7) = cubeRoot7One := by
      have h := congrArg Prod.snd hAp
      rw [pgl2_mk_smul_cosetModel24_snd] at h
      apply Subtype.ext
      have h1 : (sqToCubeRoot7 (gl2ActScale Ap baseModel24.1)).1 * baseModel24.2.1 = 1 :=
        congrArg Subtype.val h
      change (sqToCubeRoot7 (gl2ActScale Ap ptInf7)).1 * 1 = 1 at h1
      rwa [mul_one] at h1
    refine ⟨?_, ?_⟩
    · rw [pgl2_mk_smul_cosetModel24_fst]; exact hAp_fst
    · rw [pgl2_mk_smul_cosetModel24_snd, hAp_snd]
      apply Subtype.ext
      exact one_mul q.1

/-- `PGL(2, ZMod 7)` has cardinality `336`. -/
theorem card_pgl2_7 : Nat.card PGL(2, ZMod 7) = 336 := by
  have _ : Finite PGL(2, ZMod 7) := Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  classical
  let _ : Fintype PGL(2, ZMod 7) := Fintype.ofFinite _
  have horb : MulAction.orbit PGL(2, ZMod 7) baseModel24 = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ MulAction.exists_smul_eq _ baseModel24 z
  have horb24 : Fintype.card (MulAction.orbit PGL(2, ZMod 7) baseModel24) = 24 := by
    rw [Fintype.card_congr ((Set.equivOfEq horb).trans (Equiv.Set.univ _)), card_cosetModel24]
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group PGL(2, ZMod 7) baseModel24
  rw [horb24, ← Nat.card_eq_fintype_card (α := MulAction.stabilizer PGL(2, ZMod 7) baseModel24),
    stabilizer_baseModel24, card_pgl2_7Subgroup14, ← Nat.card_eq_fintype_card] at hmul
  omega

/-- `pgl2_7Subgroup14` has index `24` in `PGL(2, ZMod 7)`. -/
theorem index_pgl2_7Subgroup14 : pgl2_7Subgroup14.index = 24 := by
  have hmul := pgl2_7Subgroup14.index_mul_card
  rw [card_pgl2_7Subgroup14, card_pgl2_7] at hmul
  omega

/-- The coset space `PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14` has cardinality `24`. -/
theorem card_quotient_pgl2_7Subgroup14 :
    Nat.card (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) = 24 :=
  index_pgl2_7Subgroup14

end DihedralAndPGL2Order

/-! ### 3. Single Conjugacy Class of Subgroups of Order `14` in `PGL(2, ZMod 7)` -/

section ConjugacyClassOrder14

private def pgl2_7Sylow7Subgroup : Subgroup PGL(2, ZMod 7) :=
  { carrier := {g | ∃ b : ZMod 7, g = upperPGL 1 b}
    one_mem' := ⟨0, upperPGL_one_zero.symm⟩
    mul_mem' := by
      rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
      exact ⟨b₂ + b₁, by simp [upperPGL_mul]⟩
    inv_mem' := by
      rintro _ ⟨b, rfl⟩
      refine ⟨-b, ?_⟩
      apply inv_eq_of_mul_eq_one_right
      rw [upperPGL_mul, one_mul, Units.val_one, one_mul, neg_add_cancel]
      exact upperPGL_one_zero }

private lemma mem_pgl2_7Sylow7Subgroup_iff {g : PGL(2, ZMod 7)} :
    g ∈ pgl2_7Sylow7Subgroup ↔ ∃ b : ZMod 7, g = upperPGL 1 b :=
  Iff.rfl

private lemma card_pgl2_7Sylow7Subgroup : Nat.card pgl2_7Sylow7Subgroup = 7 := by
  classical
  let e : ZMod 7 ≃ pgl2_7Sylow7Subgroup :=
    { toFun := fun b ↦ ⟨upperPGL 1 b, mem_pgl2_7Sylow7Subgroup_iff.mpr ⟨b, rfl⟩⟩
      invFun := fun g ↦ (mem_pgl2_7Sylow7Subgroup_iff.mp g.2).choose
      left_inv := fun b ↦ by
        have h := (mem_pgl2_7Sylow7Subgroup_iff.mp
          (⟨upperPGL 1 b, mem_pgl2_7Sylow7Subgroup_iff.mpr ⟨b, rfl⟩⟩ :
            pgl2_7Sylow7Subgroup).2).choose_spec
        rw [upperPGL_eq_upperPGL_iff] at h
        exact h.2.symm
      right_inv := fun g ↦
        Subtype.ext (mem_pgl2_7Sylow7Subgroup_iff.mp g.2).choose_spec.symm }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

private lemma normalizer_pgl2_7Sylow7_le_upper :
    ∀ g ∈ Subgroup.normalizer pgl2_7Sylow7Subgroup,
      ∃ (a : (ZMod 7)ˣ) (b : ZMod 7), g = upperPGL a b := by
  intro g hg
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  have ht1 : upperPGL 1 1 ∈ pgl2_7Sylow7Subgroup := mem_pgl2_7Sylow7Subgroup_iff.mpr ⟨1, rfl⟩
  have hconj : Matrix.ProjGenLinGroup.mk A * upperPGL 1 1 *
      (Matrix.ProjGenLinGroup.mk A)⁻¹ ∈ pgl2_7Sylow7Subgroup :=
    (Subgroup.mem_normalizer_iff.mp hg (upperPGL 1 1)).mp ht1
  obtain ⟨y, hy⟩ := mem_pgl2_7Sylow7Subgroup_iff.mp hconj
  let T1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
    gl2Of 1 1 0 1 (upperGLDetNeZero 1 1)
  let Ty : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
    gl2Of 1 y 0 1 (upperGLDetNeZero 1 y)
  have hmk : Matrix.ProjGenLinGroup.mk (A * T1 * A⁻¹) = Matrix.ProjGenLinGroup.mk Ty := by
    simpa [upperPGL, T1, Ty] using hy
  rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hmk
  obtain ⟨u, hu⟩ := hmk
  have hmat : ((A * T1 * A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
      Matrix (Fin 2) (Fin 2) (ZMod 7)) *
      (Matrix.scalar (Fin 2) (u : ZMod 7)) = (Ty : Matrix _ _ _) := by
    have hu' := congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) ↦
        (M : Matrix (Fin 2) (Fin 2) (ZMod 7))) hu
    simpa [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar] using hu'
  have hmat' : (u : ZMod 7) • ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
      (T1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
      ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
        Matrix (Fin 2) (Fin 2) (ZMod 7))) =
      (Ty : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
    rw [← hmat, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_two, mul_comm, mul_assoc]
  have htr : Matrix.trace ((u : ZMod 7) • ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
      (T1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
      ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
        Matrix (Fin 2) (Fin 2) (ZMod 7)))) =
      Matrix.trace (Ty : Matrix (Fin 2) (Fin 2) (ZMod 7)) :=
    congrArg Matrix.trace hmat'
  have hAinv : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
      Matrix (Fin 2) (Fin 2) (ZMod 7)) *
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have htr_T1 : Matrix.trace (T1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 2 := by
    simp only [T1, gl2Of_val, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have htr_Ty : Matrix.trace (Ty : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 2 := by
    simp only [Ty, gl2Of_val, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have htr_conj : Matrix.trace ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
      (T1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
      ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
        Matrix (Fin 2) (Fin 2) (ZMod 7))) = 2 := by
    rw [Matrix.trace_mul_cycle, hAinv, Matrix.one_mul, htr_T1]
  rw [Matrix.trace_smul, smul_eq_mul, htr_conj, htr_Ty] at htr
  have hu1 : (u : ZMod 7) = 1 := by
    have h2 : (u : ZMod 7) * 2 = 2 := htr
    have h2ne : (2 : ZMod 7) ≠ 0 := by decide
    exact mul_right_cancel₀ h2ne (by simpa using h2)
  have hm : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (T1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      (Ty : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
    have h1 : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (T1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
          Matrix (Fin 2) (Fin 2) (ZMod 7)) =
        (Ty : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
      simpa [hu1] using hmat'
    calc (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (T1 : Matrix (Fin 2) (Fin 2) (ZMod 7))
        = ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (T1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
            ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)) :
              Matrix (Fin 2) (Fin 2) (ZMod 7))) *
            (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
          rw [Matrix.mul_assoc, hAinv, Matrix.mul_one]
      _ = (Ty : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
        rw [h1]
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 7) ↦ M 1 1) hm
  simp only [T1, Ty, Matrix.mul_apply, Fin.sum_univ_two, gl2Of_val, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, zero_mul, zero_add] at h11
  have hA10 : A.1 1 0 = 0 := by
    have : A.1 1 0 + A.1 1 1 = A.1 1 1 := by simpa using h11
    exact add_right_cancel (by simpa using this : A.1 1 0 + A.1 1 1 = 0 + A.1 1 1)
  exact (mem_stabilizer_ptInf7_iff (Matrix.ProjGenLinGroup.mk A)).mp
    ((MulAction.mem_stabilizer_iff).mpr ((stabilizer_ptInf7_iff A).mpr hA10))

/-- Every subgroup `K ≤ PGL(2, ZMod 7)` of order `14` is conjugate in `PGL(2, ZMod 7)` to
`pgl2_7Subgroup14`. -/
theorem exists_conj_pgl2_7Subgroup14_of_card_eq {K : Subgroup PGL(2, ZMod 7)}
    (hK : Nat.card K = 14) :
    ∃ g : PGL(2, ZMod 7), Subgroup.map (MulAut.conj g).toMonoidHom pgl2_7Subgroup14 = K := by
  have _ : Finite PGL(2, ZMod 7) := Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  obtain ⟨Q, hQ_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := K) 7 (n := 1)
    (by rw [pow_one, hK]; decide)
  have hQ_idx : Q.index = 2 := by
    have hmul := Q.index_mul_card
    rw [pow_one] at hQ_card
    rw [hQ_card, hK] at hmul
    omega
  let PK : Sylow 7 K :=
    (IsPGroup.of_card (p := 7) (n := 1) hQ_card).toSylow (by rw [hQ_idx]; decide)
  have hmod : Nat.card (Sylow 7 K) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 K
  have hdvd : Nat.card (Sylow 7 K) ∣ 2 := by
    have := PK.card_dvd_index
    rwa [show (PK : Subgroup K) = Q from rfl, hQ_idx] at this
  have hle2 : Nat.card (Sylow 7 K) ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have hmod' : Nat.card (Sylow 7 K) % 7 = 1 := hmod
  have hcard_syl1 : Nat.card (Sylow 7 K) = 1 := by omega
  have _ : Subsingleton (Sylow 7 K) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hQ_norm : Q.Normal := PK.normal_of_subsingleton
  let P₁ : Subgroup PGL(2, ZMod 7) := Q.map K.subtype
  have hP₁_card : Nat.card P₁ = 7 := by
    rw [Subgroup.card_map_of_injective K.subtype_injective, hQ_card, pow_one]
  have hP₁_idx : P₁.index = 48 := by
    have hmul := P₁.index_mul_card
    rw [hP₁_card, card_pgl2_7] at hmul
    omega
  have hK_norm_P₁ : K ≤ Subgroup.normalizer P₁ := by
    intro k hk
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨k, hk⟩ * q * ⟨k, hk⟩⁻¹, hQ_norm.conj_mem q hq ⟨k, hk⟩, rfl⟩
    · rintro ⟨q, hq, hxq⟩
      refine ⟨⟨k, hk⟩⁻¹ * q * ⟨k, hk⟩, ?_, ?_⟩
      · simpa using hQ_norm.conj_mem q hq ⟨k, hk⟩⁻¹
      · change k⁻¹ * q.1 * k = x
        have hxq' : q.1 = k * x * k⁻¹ := hxq
        rw [hxq']
        group
  let S₁ : Sylow 7 PGL(2, ZMod 7) :=
    (IsPGroup.of_card (p := 7) (n := 1) (by rw [pow_one]; exact hP₁_card)).toSylow
      (by rw [hP₁_idx]; decide)
  have hP₀_idx : pgl2_7Sylow7Subgroup.index = 48 := by
    have hmul := pgl2_7Sylow7Subgroup.index_mul_card
    rw [card_pgl2_7Sylow7Subgroup, card_pgl2_7] at hmul
    omega
  let S₀ : Sylow 7 PGL(2, ZMod 7) :=
    (IsPGroup.of_card (p := 7) (n := 1) (by rw [pow_one]; exact card_pgl2_7Sylow7Subgroup)).toSylow
      (by rw [hP₀_idx]; decide)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PGL(2, ZMod 7) S₁ S₀
  have hg_sub : Subgroup.map (MulAut.conj g).toMonoidHom P₁ = pgl2_7Sylow7Subgroup := by
    have := congrArg Sylow.toSubgroup hg
    rwa [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at this
  let K' : Subgroup PGL(2, ZMod 7) := Subgroup.map (MulAut.conj g).toMonoidHom K
  have hK'_card : Nat.card K' = 14 := by
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, hK]
  have hP₀_le_K' : pgl2_7Sylow7Subgroup ≤ K' := by
    rw [← hg_sub]
    exact Subgroup.map_mono (Subgroup.map_subtype_le Q)
  have hK'_le_norm : K' ≤ Subgroup.normalizer pgl2_7Sylow7Subgroup := by
    rintro _ ⟨k, hk, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro z
    rw [← hg_sub]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨k * x * k⁻¹, (Subgroup.mem_normalizer_iff.mp (hK_norm_P₁ hk) x).mp hx, ?_⟩
      simp [MulAut.conj_apply, mul_assoc]
    · rintro ⟨x, hx, hzx⟩
      have hzx' : g * x * g⁻¹ = (g * k * g⁻¹) * z * (g * k * g⁻¹)⁻¹ := hzx
      have hconj : k * (g⁻¹ * z * g) * k⁻¹ = x := by
        have h1 : g * (k * (g⁻¹ * z * g) * k⁻¹) * g⁻¹ = (g * k * g⁻¹) * z * (g * k * g⁻¹)⁻¹ := by
          group
        rw [← h1] at hzx'
        exact (MulAut.conj g).injective (by simpa [MulAut.conj_apply] using hzx'.symm)
      have hmem : g⁻¹ * z * g ∈ P₁ :=
        (Subgroup.mem_normalizer_iff.mp (hK_norm_P₁ hk) (g⁻¹ * z * g)).mpr
          (by rw [hconj]; exact hx)
      exact ⟨g⁻¹ * z * g, hmem, by simp [MulAut.conj_apply, mul_assoc]⟩
  let P₀K' : Subgroup K' := pgl2_7Sylow7Subgroup.subgroupOf K'
  have hP₀K'_card : Nat.card P₀K' = 7 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP₀_le_K').toEquiv, card_pgl2_7Sylow7Subgroup]
  have hP₀K'_idx : P₀K'.index = 2 := by
    have hmul := P₀K'.index_mul_card
    rw [hP₀K'_card, hK'_card] at hmul
    omega
  have _ : P₀K'.Normal := Subgroup.normal_of_index_eq_two hP₀K'_idx
  have hK'_le_sub14 : K' ≤ pgl2_7Subgroup14 := by
    intro k hk
    obtain ⟨a, b, rfl⟩ := normalizer_pgl2_7Sylow7_le_upper k (hK'_le_norm hk)
    let π := QuotientGroup.mk' P₀K'
    have hsq : π (⟨upperPGL a b, hk⟩ ^ 2) = 1 := by
      classical
      have _ : Fintype (K' ⧸ P₀K') := Fintype.ofFinite _
      have hq : Fintype.card (K' ⧸ P₀K') = 2 := by
        rw [← Nat.card_eq_fintype_card]; exact hP₀K'_idx
      have hpow := pow_card_eq_one (x := π ⟨upperPGL a b, hk⟩)
      rw [hq, ← map_pow] at hpow
      exact hpow
    have hsq' : (⟨upperPGL a b, hk⟩ ^ 2 : K') ∈ P₀K' := (QuotientGroup.eq_one_iff _).mp hsq
    have hsq_mem : (upperPGL a b) ^ 2 ∈ pgl2_7Sylow7Subgroup := by
      simpa [P₀K', Subgroup.mem_subgroupOf] using hsq'
    rw [sq, upperPGL_mul] at hsq_mem
    obtain ⟨c, hc⟩ := mem_pgl2_7Sylow7Subgroup_iff.mp hsq_mem
    have ha2 : a * a = 1 := ((upperPGL_eq_upperPGL_iff (a * a) 1 _ c).mp hc).1
    have hpm : ∀ x : (ZMod 7)ˣ, x * x = 1 → x = 1 ∨ x = -1 := by decide
    exact mem_pgl2_7Subgroup14_iff_upper.mpr (hpm a ha2)
  have hK'_eq : K' = pgl2_7Subgroup14 :=
    Subgroup.eq_of_le_of_card_ge hK'_le_sub14 (by rw [card_pgl2_7Subgroup14, hK'_card])
  refine ⟨g⁻¹, ?_⟩
  rw [← hK'_eq, Subgroup.map_map]
  have hid : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id _ := by
    ext x; simp [MulAut.conj_apply, mul_assoc]
  rw [hid, Subgroup.map_id]

/-- A subgroup of `PGL(2, ZMod 7)` has order `14` if and only if it is conjugate to
`pgl2_7Subgroup14`. -/
theorem card_eq_14_iff_exists_conj_pgl2_7Subgroup14 {K : Subgroup PGL(2, ZMod 7)} :
    Nat.card K = 14 ↔
      ∃ g : PGL(2, ZMod 7), Subgroup.map (MulAut.conj g).toMonoidHom pgl2_7Subgroup14 = K := by
  refine ⟨exists_conj_pgl2_7Subgroup14_of_card_eq, ?_⟩
  rintro ⟨g, rfl⟩
  rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, card_pgl2_7Subgroup14]

/-- Every subgroup `K ≤ PGL(2, ZMod 7)` of order `14` is isomorphic to `DihedralGroup 7`. -/
theorem nonempty_mulEquiv_dihedral_of_card_eq {K : Subgroup PGL(2, ZMod 7)}
    (hK : Nat.card K = 14) : Nonempty (K ≃* DihedralGroup 7) := by
  obtain ⟨g, rfl⟩ := exists_conj_pgl2_7Subgroup14_of_card_eq hK
  exact ⟨(pgl2_7Subgroup14.equivMapOfInjective (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).symm.trans dihedralMulEquivSubgroup14.symm⟩

end ConjugacyClassOrder14

/-! ### 4. Coset Equivariance and Sub-Orbit Decomposition `[1, 1, 1, 7, 7, 7]` -/

section SubOrbitsModel24

/-- Canonical `PGL(2, ZMod 7)`-equivariant map from `PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14` to
`CosetModel24`. -/
noncomputable def pgl2_7CosetToModel24 (q : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) : CosetModel24 :=
  Quotient.liftOn' q (· • baseModel24) fun g₁ g₂ h ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ pgl2_7Subgroup14 := QuotientGroup.leftRel_apply.mp h
    rw [← stabilizer_baseModel24, MulAction.mem_stabilizer_iff] at hmem
    calc g₁ • baseModel24 = g₁ • ((g₁⁻¹ * g₂) • baseModel24) := by rw [hmem]
      _ = g₂ • baseModel24 := by rw [← mul_smul, mul_inv_cancel_left]

private lemma bijective_pgl2_7CosetToModel24 : Function.Bijective pgl2_7CosetToModel24 := by
  have _ : Finite PGL(2, ZMod 7) := Finite.of_surjective _ Matrix.ProjGenLinGroup.mk_surjective
  classical
  let _ : Fintype (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
    card_quotient_pgl2_7Subgroup14, card_cosetModel24]
  refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂
    fun g₁ g₂ (h : g₁ • baseModel24 = g₂ • baseModel24) ↦ Quotient.sound' ?_, rfl⟩
  rw [QuotientGroup.leftRel_apply, ← stabilizer_baseModel24, MulAction.mem_stabilizer_iff,
    mul_smul, ← h, inv_smul_smul]

/-- Canonical `PGL(2, ZMod 7)`-equivariant bijection between
`PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14` and `CosetModel24`. -/
noncomputable def pgl2_7CosetEquivModel24 :
    (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ≃ CosetModel24 :=
  Equiv.ofBijective pgl2_7CosetToModel24 (by exact bijective_pgl2_7CosetToModel24)

@[simp]
theorem pgl2_7CosetEquivModel24_mk (g : PGL(2, ZMod 7)) :
    pgl2_7CosetEquivModel24 (g : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) = g • baseModel24 :=
  rfl

/-- `pgl2_7CosetEquivModel24` sends the identity coset to `baseModel24`. -/
theorem pgl2_7CosetEquivModel24_one :
    pgl2_7CosetEquivModel24 ((1 : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) =
      baseModel24 := by
  simp

/-- `pgl2_7CosetEquivModel24` is `PGL(2, ZMod 7)`-equivariant. -/
theorem pgl2_7CosetEquivModel24_smul (g : PGL(2, ZMod 7))
    (q : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :
    pgl2_7CosetEquivModel24 (g • q) = g • pgl2_7CosetEquivModel24 q := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  exact mul_smul g k baseModel24

/-- Two-point projective invariant `((p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) ^ 4 * (q₁ * q₂) ^ 2 : ZMod 7)` on
`CosetModel24`, taking values `{0, 1, 2, 4}`. -/
def invRatio24 (z₁ z₂ : CosetModel24) : ZMod 7 :=
  (z₁.1.1 0 * z₂.1.1 1 - z₁.1.1 1 * z₂.1.1 0) ^ 4 * (z₁.2.1 * z₂.2.1) ^ 2

/-- Definitional unfolding of `invRatio24`. -/
theorem invRatio24_def (z₁ z₂ : CosetModel24) :
    invRatio24 z₁ z₂ = (z₁.1.1 0 * z₂.1.1 1 - z₁.1.1 1 * z₂.1.1 0) ^ 4 * (z₁.2.1 * z₂.2.1) ^ 2 :=
  rfl

/-- Symmetry of the two-point projective invariant `invRatio24`. -/
theorem invRatio24_symm (z₁ z₂ : CosetModel24) : invRatio24 z₁ z₂ = invRatio24 z₂ z₁ := by
  dsimp [invRatio24]
  have h1 : z₁.1.1 0 * z₂.1.1 1 - z₁.1.1 1 * z₂.1.1 0 =
      -(z₂.1.1 0 * z₁.1.1 1 - z₂.1.1 1 * z₁.1.1 0) := by ring
  have h2 : z₁.2.1 * z₂.2.1 = z₂.2.1 * z₁.2.1 := mul_comm _ _
  rw [h1, h2]
  simp only [Even.neg_pow (by decide : Even 4)]

/-- Diagonal vanishing `invRatio24 z z = 0` on `CosetModel24`. -/
theorem invRatio24_self (z : CosetModel24) : invRatio24 z z = 0 := by
  dsimp [invRatio24]
  have h0 : z.1.1 0 * z.1.1 1 - z.1.1 1 * z.1.1 0 = 0 := by ring
  rw [h0]
  simp

/-- Diagonal `PGL(2, ZMod 7)`-invariance of `invRatio24`. -/
theorem invRatio24_smul (g : PGL(2, ZMod 7)) (z₁ z₂ : CosetModel24) :
    invRatio24 (g • z₁) (g • z₂) = invRatio24 z₁ z₂ := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  let v₁ := (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ z₁.1.1
  let v₂ := (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ z₂.1.1
  have hv₁ : v₁ ≠ 0 := gl2_mulVec_ne_zero A (projLine7_ne_zero z₁.1)
  have hv₂ : v₂ ≠ 0 := gl2_mulVec_ne_zero A (projLine7_ne_zero z₂.1)
  let c₁ := normScale7 v₁
  let c₂ := normScale7 v₂
  have hc₁ : c₁ ≠ 0 := normScale7_ne_zero hv₁
  have hc₂ : c₂ ≠ 0 := normScale7_ne_zero hv₂
  have hdetA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = (A.det : ZMod 7) := by
    simp [Matrix.det_fin_two]
  have hz₁_1 : (Matrix.ProjGenLinGroup.mk A • z₁).1.1 = c₁ • v₁ := by
    rw [pgl2_mk_smul_cosetModel24_fst, pgl2_mk_smul_projLine7_val]
  have hz₂_1 : (Matrix.ProjGenLinGroup.mk A • z₂).1.1 = c₂ • v₂ := by
    rw [pgl2_mk_smul_cosetModel24_fst, pgl2_mk_smul_projLine7_val]
  have hz₁_2 : (Matrix.ProjGenLinGroup.mk A • z₁).2.1 =
      (c₁⁻¹ * (A.det : ZMod 7)) ^ 2 * z₁.2.1 := by
    rw [pgl2_mk_smul_cosetModel24_snd]
    change (sqToCubeRoot7 (gl2ActScale A z₁.1)).1 * z₁.2.1 = _
    rw [sqToCubeRoot7_ne_zero (gl2ActScale_ne_zero A z₁.1)]
    dsimp [gl2ActScale, c₁, v₁]
  have hz₂_2 : (Matrix.ProjGenLinGroup.mk A • z₂).2.1 =
      (c₂⁻¹ * (A.det : ZMod 7)) ^ 2 * z₂.2.1 := by
    rw [pgl2_mk_smul_cosetModel24_snd]
    change (sqToCubeRoot7 (gl2ActScale A z₂.1)).1 * z₂.2.1 = _
    rw [sqToCubeRoot7_ne_zero (gl2ActScale_ne_zero A z₂.1)]
    dsimp [gl2ActScale, c₂, v₂]
  have hcross : (c₁ • v₁) 0 * (c₂ • v₂) 1 - (c₁ • v₁) 1 * (c₂ • v₂) 0 =
      c₁ * c₂ * (A.det : ZMod 7) * (z₁.1.1 0 * z₂.1.1 1 - z₁.1.1 1 * z₂.1.1 0) := by
    dsimp [v₁, v₂]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (c₁ * (A.1 0 0 * z₁.1.1 0 + A.1 0 1 * z₁.1.1 1)) *
        (c₂ * (A.1 1 0 * z₂.1.1 0 + A.1 1 1 * z₂.1.1 1)) -
        (c₁ * (A.1 1 0 * z₁.1.1 0 + A.1 1 1 * z₁.1.1 1)) *
        (c₂ * (A.1 0 0 * z₂.1.1 0 + A.1 0 1 * z₂.1.1 1)) = _
    calc (c₁ * (A.1 0 0 * z₁.1.1 0 + A.1 0 1 * z₁.1.1 1)) *
          (c₂ * (A.1 1 0 * z₂.1.1 0 + A.1 1 1 * z₂.1.1 1)) -
          (c₁ * (A.1 1 0 * z₁.1.1 0 + A.1 1 1 * z₁.1.1 1)) *
          (c₂ * (A.1 0 0 * z₂.1.1 0 + A.1 0 1 * z₂.1.1 1))
        = c₁ * c₂ * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) *
            (z₁.1.1 0 * z₂.1.1 1 - z₁.1.1 1 * z₂.1.1 0) := by ring
      _ = c₁ * c₂ * (A.det : ZMod 7) * (z₁.1.1 0 * z₂.1.1 1 - z₁.1.1 1 * z₂.1.1 0) := by
        rw [hdetA]
  have hpow6 : ∀ x : ZMod 7, x ≠ 0 → x ^ 6 = 1 := by decide
  have hdet_6 : (A.det : ZMod 7) ^ 6 = 1 := hpow6 _ A.det.ne_zero
  dsimp [invRatio24]
  rw [hz₁_1, hz₂_1, hz₁_2, hz₂_2, hcross]
  have hc1_inv : c₁ ^ 4 * (c₁⁻¹) ^ 4 = 1 := by field_simp [hc₁]
  have hc2_inv : c₂ ^ 4 * (c₂⁻¹) ^ 4 = 1 := by field_simp [hc₂]
  have hdet_12 : (A.det : ZMod 7) ^ 12 = 1 := by
    calc (A.det : ZMod 7) ^ 12 = ((A.det : ZMod 7) ^ 6) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hdet_6]
      _ = 1 := one_pow 2
  calc (c₁ * c₂ * (A.det : ZMod 7) * (z₁.1.1 0 * z₂.1.1 1 - z₁.1.1 1 * z₂.1.1 0)) ^ 4 *
        ((c₁⁻¹ * (A.det : ZMod 7)) ^ 2 * z₁.2.1 * ((c₂⁻¹ * (A.det : ZMod 7)) ^ 2 * z₂.2.1)) ^ 2
      = (c₁ ^ 4 * (c₁⁻¹) ^ 4) * (c₂ ^ 4 * (c₂⁻¹) ^ 4) * (A.det : ZMod 7) ^ 12 *
          ((z₁.1.1 0 * z₂.1.1 1 - z₁.1.1 1 * z₂.1.1 0) ^ 4 * (z₁.2.1 * z₂.2.1) ^ 2) := by ring
    _ = 1 * 1 * 1 *
          ((z₁.1.1 0 * z₂.1.1 1 - z₁.1.1 1 * z₂.1.1 0) ^ 4 * (z₁.2.1 * z₂.2.1) ^ 2) := by
        rw [hc1_inv, hc2_inv, hdet_12]
    _ = (z₁.1.1 0 * z₂.1.1 1 - z₁.1.1 1 * z₂.1.1 0) ^ 4 * (z₁.2.1 * z₂.2.1) ^ 2 := by ring

/-- Any upper-triangular element `upperPGL a b` with `a ∈ {1, -1}` fixes every fiber point
`(ptInf7, q)`. -/
theorem upperPGL_smul_ptInf7_pair (a : (ZMod 7)ˣ) (b : ZMod 7) (q : CubeRoot7)
    (ha : a = 1 ∨ a = -1) :
    upperPGL a b • (ptInf7, q) = (ptInf7, q) := by
  apply Prod.ext
  · rw [pgl2_smul_fst]; exact upperPGL_smul_ptInf7 a b
  · rw [upperPGL_def, pgl2_mk_smul_cosetModel24_snd]
    have hsnd := congrArg Prod.snd (upperPGL_smul_baseModel24 a b)
    rw [upperPGL_def, pgl2_mk_smul_cosetModel24_snd] at hsnd
    have hsq1 : sqToCubeRoot7 ((a : ZMod 7) ^ 2) = cubeRoot7One := by
      rcases ha with rfl | rfl <;> exact Subtype.ext (by decide)
    rw [hsq1] at hsnd
    have h1c : sqToCubeRoot7 (gl2ActScale (gl2Of a b 0 1 (by simp)) ptInf7) = cubeRoot7One := by
      apply Subtype.ext
      simpa [baseModel24, cubeRoot7Mul, cubeRoot7One] using congrArg Subtype.val hsnd
    change cubeRoot7Mul (sqToCubeRoot7 (gl2ActScale (gl2Of a b 0 1 (by simp)) ptInf7)) q = q
    rw [h1c]
    exact Subtype.ext (one_mul q.1)

/-- Closed-form evaluation of `invRatio24 baseModel24 z`. -/
@[simp]
theorem invRatio24_baseModel24_left (z : CosetModel24) :
    invRatio24 baseModel24 z = (z.1.1 1) ^ 4 * (z.2.1) ^ 2 := by
  dsimp [invRatio24, baseModel24, ptInf7]
  ring

end SubOrbitsModel24

end Papers.arxiv_2112_00276

end
