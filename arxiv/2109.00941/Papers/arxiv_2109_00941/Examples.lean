module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Rowen, Yoav Segev, "Axes in
   non-associative algebras", arXiv:2109.00941, https://arxiv.org/abs/2109.00941. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Papers.arxiv_2109_00941.Defs

/-!
# Examples of Non-Flexible Primitive Axes Not of Jordan Type

Formalization of Section 2.1, Examples 2.2(i) and 2.2(ii) from Rowen–Segev
(`arXiv:2109.00941`, lines 700–759), together with the repaired version of Example 2.2(ii)
obtained by setting `z^2 = c` so that `b = a + c + x + y + z` is idempotent.

## Main declarations

- `Example22i`, `ex1_a`, `ex1_x`, `ex1_y`: 3-dimensional non-associative algebra with basis
  `(a, x, y)` and product `a^2 = x^2 = y^2 = a`, `a * x = λ x`, `y * a = δ y`, and all other
  basis products zero.
- `ex1_isPrimitiveAxisOfType`, `ex1_eigenspace₂_lam_zero`, `ex1_eigenspace₂_zero_del`,
  `ex1_not_isJordanTypeAxis`, `ex1_not_flexible_right`, `ex1_not_isFlexible`,
  `ex1_not_isFlexibleElem`, `ex1_unique_axis`: verification that `ex1_a` is the unique nonzero
  primitive axis in `Example22i`, of type `(λ, δ)`, not of Jordan type, and not flexible.
- `Example22iiFamily`, `Example22ii`, `Example22iiRepaired`: 5-dimensional algebras with basis
  `(a, c, x, y, z)` and `z^2 = ε c` (`ε = 0` as written in Example 2.2(ii); `ε = 1` in the
  repaired algebra).
- `ex2_isPrimitiveAxisOfType`, `ex2_not_isJordanTypeAxis`, `ex2_not_flexible_right`,
  `ex2_not_isFlexible`, `ex2_b_mul_self`, `ex2_b_not_idempotent`: verification that `a` is a
  non-flexible primitive axis not of Jordan type in `Example22ii`, while `b = a + c + x + y + z`
  satisfies `b * b = b - c ≠ b`.
- `ex2r_isPrimitiveAxisOfType`, `ex2r_not_isJordanTypeAxis`, `ex2r_not_flexible_right`,
  `ex2r_not_isFlexible`, `ex2r_b_idempotent`, `ex2r_gen_linearIndependent`, `ex2r_gen_span_top`:
  verification that in `Example22iiRepaired`, `b` is idempotent (`b * b = b`) and
  `{a, b, a * b, b * a, (a * b) * a}` is a basis of the 5-dimensional algebra.
-/

@[expose] public section

namespace Papers.arxiv_2109_00941

section Example22i

/-- 3-dimensional non-associative `F`-algebra of Example 2.2(i) (`\label{notJJ}(i)`), with
basis `(e₀, e₁, e₂) = (a, x, y)` and product parameterized by `lam, del : F`. -/
@[ext]
structure Example22i (F : Type*) (_lam _del : F) where
  /-- Coordinate vector in `Fin 3 → F` with respect to the basis `(a, x, y)`. -/
  toFun : Fin 3 → F

namespace Example22i

variable {F : Type*} {lam del : F}

instance : CoeFun (Example22i F lam del) (fun _ ↦ Fin 3 → F) where
  coe := toFun

@[simp]
theorem mk_apply (v : Fin 3 → F) (i : Fin 3) : (⟨v⟩ : Example22i F lam del) i = v i := rfl

instance [Zero F] : Zero (Example22i F lam del) where
  zero := ⟨0⟩

instance [Add F] : Add (Example22i F lam del) where
  add u v := ⟨u.toFun + v.toFun⟩

instance [Neg F] : Neg (Example22i F lam del) where
  neg u := ⟨-u.toFun⟩

instance [Sub F] : Sub (Example22i F lam del) where
  sub u v := ⟨u.toFun - v.toFun⟩

instance {R : Type*} [SMul R F] : SMul R (Example22i F lam del) where
  smul r u := ⟨r • u.toFun⟩

@[simp] theorem zero_apply [Zero F] (i : Fin 3) : (0 : Example22i F lam del) i = 0 := rfl
@[simp] theorem add_apply [Add F] (u v : Example22i F lam del) (i : Fin 3) :
    (u + v) i = u i + v i := rfl
@[simp] theorem neg_apply [Neg F] (u : Example22i F lam del) (i : Fin 3) : (-u) i = -u i := rfl
@[simp] theorem sub_apply [Sub F] (u v : Example22i F lam del) (i : Fin 3) :
    (u - v) i = u i - v i := rfl
@[simp] theorem smul_apply {R : Type*} [SMul R F] (r : R) (u : Example22i F lam del) (i : Fin 3) :
    (r • u) i = r • u i := rfl

instance [AddCommMonoid F] : AddCommMonoid (Example22i F lam del) where
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero u := by ext i; exact zero_nsmul _
  nsmul_succ n u := by ext i; exact succ_nsmul _ _
  add_comm u v := by ext i; exact add_comm _ _

instance [AddCommGroup F] : AddCommGroup (Example22i F lam del) where
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero u := by ext i; exact zero_nsmul _
  nsmul_succ n u := by ext i; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' u := by ext i; exact zero_zsmul _
  zsmul_succ' n u := by ext i; exact SubNegMonoid.zsmul_succ' n (u i)
  zsmul_neg' n u := by ext i; exact SubNegMonoid.zsmul_neg' n (u i)
  neg_add_cancel u := by ext i; exact neg_add_cancel _
  add_comm u v := by ext i; exact add_comm _ _
  sub_eq_add_neg u v := by ext i; exact sub_eq_add_neg _ _

instance [Semiring F] : Module F (Example22i F lam del) where
  smul := (· • ·)
  one_smul u := by ext i; exact one_smul F (u i)
  mul_smul r s u := by ext i; exact mul_smul r s (u i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r u v := by ext i; exact smul_add r (u i) (v i)
  add_smul r s u := by ext i; exact add_smul r s (u i)
  zero_smul u := by ext i; exact zero_smul F (u i)

/-- Coordinate linear equivalence `Example22i F lam del ≃ₗ[F] (Fin 3 → F)`. -/
def coordEquiv [Semiring F] : Example22i F lam del ≃ₗ[F] (Fin 3 → F) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Field F] : FiniteDimensional F (Example22i F lam del) :=
  Module.Finite.equiv coordEquiv.symm

/-- Dimension of `Example22i F lam del` over `F` is `3`. -/
theorem finrank_eq [Field F] : Module.finrank F (Example22i F lam del) = 3 := by
  rw [LinearEquiv.finrank_eq coordEquiv, Module.finrank_fin_fun]

/-- Multiplication in `Example22i F lam del`:
`a^2 = x^2 = y^2 = a`, `a * x = lam • x`, `y * a = del • y`, and other basis products zero. -/
instance [Ring F] : Mul (Example22i F lam del) where
  mul u v := ⟨![u 0 * v 0 + u 1 * v 1 + u 2 * v 2, lam * (u 0 * v 1), del * (u 2 * v 0)]⟩

/-- Coordinate formula for multiplication in `Example22i F lam del`. -/
theorem mul_apply [Ring F] (u v : Example22i F lam del) :
    (u * v).toFun = ![u 0 * v 0 + u 1 * v 1 + u 2 * v 2, lam * (u 0 * v 1), del * (u 2 * v 0)] :=
  rfl

instance [CommRing F] : NonUnitalNonAssocRing (Example22i F lam del) where
  left_distrib u v w := by
    ext i; fin_cases i <;> simp [mul_apply] <;> ring
  right_distrib u v w := by
    ext i; fin_cases i <;> simp [mul_apply] <;> ring
  zero_mul u := by
    ext i; fin_cases i <;> simp [mul_apply]
  mul_zero u := by
    ext i; fin_cases i <;> simp [mul_apply]

instance [CommRing F] : SMulCommClass F (Example22i F lam del) (Example22i F lam del) where
  smul_comm r u v := by
    ext i; fin_cases i <;> simp [mul_apply, smul_eq_mul] <;> ring

instance [CommRing F] : IsScalarTower F (Example22i F lam del) (Example22i F lam del) where
  smul_assoc r u v := by
    ext i; fin_cases i <;> simp [mul_apply, smul_eq_mul] <;> ring

end Example22i

/-- First basis vector `a = e₀` in `Example22i F lam del`. -/
def ex1_a {F : Type*} [Zero F] [One F] {lam del : F} : Example22i F lam del := ⟨![1, 0, 0]⟩

/-- Second basis vector `x = e₁` in `Example22i F lam del`. -/
def ex1_x {F : Type*} [Zero F] [One F] {lam del : F} : Example22i F lam del := ⟨![0, 1, 0]⟩

/-- Third basis vector `y = e₂` in `Example22i F lam del`. -/
def ex1_y {F : Type*} [Zero F] [One F] {lam del : F} : Example22i F lam del := ⟨![0, 0, 1]⟩

section Example22iProperties

variable {F : Type*} [Field F] {lam del : F}

@[simp] theorem ex1_a_zero : (ex1_a : Example22i F lam del) 0 = 1 := rfl
@[simp] theorem ex1_a_one : (ex1_a : Example22i F lam del) 1 = 0 := rfl
@[simp] theorem ex1_a_two : (ex1_a : Example22i F lam del) 2 = 0 := rfl
@[simp] theorem ex1_x_zero : (ex1_x : Example22i F lam del) 0 = 0 := rfl
@[simp] theorem ex1_x_one : (ex1_x : Example22i F lam del) 1 = 1 := rfl
@[simp] theorem ex1_x_two : (ex1_x : Example22i F lam del) 2 = 0 := rfl
@[simp] theorem ex1_y_zero : (ex1_y : Example22i F lam del) 0 = 0 := rfl
@[simp] theorem ex1_y_one : (ex1_y : Example22i F lam del) 1 = 0 := rfl
@[simp] theorem ex1_y_two : (ex1_y : Example22i F lam del) 2 = 1 := rfl

/-- `a^2 = a` in `Example22i F lam del`. -/
theorem ex1_a_mul_self : (ex1_a : Example22i F lam del) * ex1_a = ex1_a := by
  ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- `x^2 = a` in `Example22i F lam del`. -/
theorem ex1_x_mul_self : (ex1_x : Example22i F lam del) * ex1_x = ex1_a := by
  ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- `y^2 = a` in `Example22i F lam del`. -/
theorem ex1_y_mul_self : (ex1_y : Example22i F lam del) * ex1_y = ex1_a := by
  ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- `a * x = lam • x` in `Example22i F lam del`. -/
theorem ex1_a_mul_x : (ex1_a : Example22i F lam del) * ex1_x = lam • ex1_x := by
  ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- `x * a = 0` in `Example22i F lam del`. -/
theorem ex1_x_mul_a : (ex1_x : Example22i F lam del) * ex1_a = 0 := by
  ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- `a * y = 0` in `Example22i F lam del`. -/
theorem ex1_a_mul_y : (ex1_a : Example22i F lam del) * ex1_y = 0 := by
  ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- `y * a = del • y` in `Example22i F lam del`. -/
theorem ex1_y_mul_a : (ex1_y : Example22i F lam del) * ex1_a = del • ex1_y := by
  ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- `x * y = 0` in `Example22i F lam del`. -/
theorem ex1_x_mul_y : (ex1_x : Example22i F lam del) * ex1_y = 0 := by
  ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- `y * x = 0` in `Example22i F lam del`. -/
theorem ex1_y_mul_x : (ex1_y : Example22i F lam del) * ex1_x = 0 := by
  ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- Left and right multiplication by `a` commute in `Example22i F lam del`. -/
theorem ex1_commute_mul :
    Commute (leftMul F (ex1_a : Example22i F lam del)) (rightMul F ex1_a) := by
  ext u i
  fin_cases i <;> simp [mul_apply_eq_comp, Example22i.mul_apply]

/-- `(L_a - lam)(L_a - 1)L_a = 0` in `Example22i F lam del`. -/
theorem ex1_left_poly :
    (leftMul F (ex1_a : Example22i F lam del) - lam • 1) *
      (leftMul F ex1_a - 1) * leftMul F ex1_a = 0 := by
  ext u i
  fin_cases i <;>
    simp [mul_apply_eq_comp, one_apply_eq_self, Example22i.mul_apply]

/-- `(R_a - del)(R_a - 1)R_a = 0` in `Example22i F lam del`. -/
theorem ex1_right_poly :
    (rightMul F (ex1_a : Example22i F lam del) - del • 1) *
      (rightMul F ex1_a - 1) * rightMul F ex1_a = 0 := by
  ext u i
  fin_cases i <;>
    simp [mul_apply_eq_comp, one_apply_eq_self, Example22i.mul_apply]

/-- Left `1`-eigenspace of `ex1_a` is `F ∙ ex1_a`. -/
theorem ex1_leftEigenspace_one (hlam1 : lam ≠ 1) :
    leftEigenspace F (ex1_a : Example22i F lam del) 1 = Submodule.span F {ex1_a} := by
  ext u
  rw [Module.End.mem_eigenspace_iff, one_smul, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h1 : lam * u 1 = u 1 := by
      simpa [Example22i.mul_apply] using congrArg (· 1) hu
    have h2 : (0 : F) = u 2 := by
      simpa [Example22i.mul_apply] using congrArg (· 2) hu
    have hu1 : u 1 = 0 := by
      have hfac : (lam - 1) * u 1 = 0 := by
        calc (lam - 1) * u 1 = lam * u 1 - u 1 := by ring
          _ = 0 := sub_eq_zero.mpr h1
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlam1)
    refine ⟨u 0, ?_⟩
    ext i; fin_cases i <;> simp [hu1, ← h2]
  · rintro ⟨c, rfl⟩
    ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- Right `1`-eigenspace of `ex1_a` is `F ∙ ex1_a`. -/
theorem ex1_rightEigenspace_one (hdel1 : del ≠ 1) :
    rightEigenspace F (ex1_a : Example22i F lam del) 1 = Submodule.span F {ex1_a} := by
  ext u
  rw [Module.End.mem_eigenspace_iff, one_smul, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h1 : (0 : F) = u 1 := by
      simpa [Example22i.mul_apply] using congrArg (· 1) hu
    have h2 : del * u 2 = u 2 := by
      simpa [Example22i.mul_apply] using congrArg (· 2) hu
    have hu2 : u 2 = 0 := by
      have hfac : (del - 1) * u 2 = 0 := by
        calc (del - 1) * u 2 = del * u 2 - u 2 := by ring
          _ = 0 := sub_eq_zero.mpr h2
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hdel1)
    refine ⟨u 0, ?_⟩
    ext i; fin_cases i <;> simp [← h1, hu2]
  · rintro ⟨c, rfl⟩
    ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- Left `0`-eigenspace of `ex1_a` is `F ∙ ex1_y`. -/
theorem ex1_leftEigenspace_zero (hlam0 : lam ≠ 0) :
    leftEigenspace F (ex1_a : Example22i F lam del) 0 = Submodule.span F {ex1_y} := by
  ext u
  rw [Module.End.mem_eigenspace_iff, zero_smul, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h0 : u 0 = 0 := by simpa [Example22i.mul_apply] using congrArg (· 0) hu
    have h1 : lam * u 1 = 0 := by simpa [Example22i.mul_apply] using congrArg (· 1) hu
    refine ⟨u 2, ?_⟩
    ext i; fin_cases i <;> simp [h0, (mul_eq_zero.mp h1).resolve_left hlam0]
  · rintro ⟨c, rfl⟩
    ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- Left `lam`-eigenspace of `ex1_a` is `F ∙ ex1_x`. -/
theorem ex1_leftEigenspace_lam (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) :
    leftEigenspace F (ex1_a : Example22i F lam del) lam = Submodule.span F {ex1_x} := by
  ext u
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h0 : u 0 = lam * u 0 := by simpa [Example22i.mul_apply] using congrArg (· 0) hu
    have h2 : (0 : F) = lam * u 2 := by
      simpa [Example22i.mul_apply] using congrArg (· 2) hu
    have hu0 : u 0 = 0 := by
      have hfac : (lam - 1) * u 0 = 0 := by
        calc (lam - 1) * u 0 = lam * u 0 - u 0 := by ring
          _ = 0 := sub_eq_zero.mpr h0.symm
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlam1)
    refine ⟨u 1, ?_⟩
    ext i; fin_cases i <;> simp [hu0, (mul_eq_zero.mp h2.symm).resolve_left hlam0]
  · rintro ⟨c, rfl⟩
    ext i; fin_cases i <;> simp [Example22i.mul_apply]; ring

/-- Right `0`-eigenspace of `ex1_a` is `F ∙ ex1_x`. -/
theorem ex1_rightEigenspace_zero (hdel0 : del ≠ 0) :
    rightEigenspace F (ex1_a : Example22i F lam del) 0 = Submodule.span F {ex1_x} := by
  ext u
  rw [Module.End.mem_eigenspace_iff, zero_smul, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h0 : u 0 = 0 := by simpa [Example22i.mul_apply] using congrArg (· 0) hu
    have h2 : del * u 2 = 0 := by
      simpa [Example22i.mul_apply] using congrArg (· 2) hu
    refine ⟨u 1, ?_⟩
    ext i; fin_cases i <;> simp [h0, (mul_eq_zero.mp h2).resolve_left hdel0]
  · rintro ⟨c, rfl⟩
    ext i; fin_cases i <;> simp [Example22i.mul_apply]

/-- Right `del`-eigenspace of `ex1_a` is `F ∙ ex1_y`. -/
theorem ex1_rightEigenspace_del (hdel0 : del ≠ 0) (hdel1 : del ≠ 1) :
    rightEigenspace F (ex1_a : Example22i F lam del) del = Submodule.span F {ex1_y} := by
  ext u
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h0 : u 0 = del * u 0 := by
      simpa [Example22i.mul_apply] using congrArg (· 0) hu
    have h1 : (0 : F) = del * u 1 := by
      simpa [Example22i.mul_apply] using congrArg (· 1) hu
    have hu0 : u 0 = 0 := by
      have hfac : (del - 1) * u 0 = 0 := by
        calc (del - 1) * u 0 = del * u 0 - u 0 := by ring
          _ = 0 := sub_eq_zero.mpr h0.symm
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hdel1)
    refine ⟨u 2, ?_⟩
    ext i; fin_cases i <;> simp [hu0, (mul_eq_zero.mp h1.symm).resolve_left hdel0]
  · rintro ⟨c, rfl⟩
    ext i; fin_cases i <;> simp [Example22i.mul_apply]; ring

private theorem ex1_mem_leftZeroOne_iff (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (u : Example22i F lam del) :
    u ∈ leftZeroOneSubspace F (ex1_a : Example22i F lam del) ↔ u 1 = 0 := by
  rw [leftZeroOneSubspace_def, ex1_leftEigenspace_one hlam1, ex1_leftEigenspace_zero hlam0,
    Submodule.mem_sup]
  constructor
  · rintro ⟨v₁, hv₁, v₀, hv₀, rfl⟩
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hv₀
    simp
  · intro hu1
    refine ⟨u 0 • ex1_a, Submodule.mem_span_singleton.mpr ⟨u 0, rfl⟩,
      u 2 • ex1_y, Submodule.mem_span_singleton.mpr ⟨u 2, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp [hu1]

private theorem ex1_mem_rightZeroOne_iff (hdel0 : del ≠ 0) (hdel1 : del ≠ 1)
    (u : Example22i F lam del) :
    u ∈ rightZeroOneSubspace F (ex1_a : Example22i F lam del) ↔ u 2 = 0 := by
  rw [rightZeroOneSubspace_def, ex1_rightEigenspace_one hdel1, ex1_rightEigenspace_zero hdel0,
    Submodule.mem_sup]
  constructor
  · rintro ⟨v₁, hv₁, v₀, hv₀, rfl⟩
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hv₀
    simp
  · intro hu2
    refine ⟨u 0 • ex1_a, Submodule.mem_span_singleton.mpr ⟨u 0, rfl⟩,
      u 1 • ex1_x, Submodule.mem_span_singleton.mpr ⟨u 1, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp [hu2]

/-- `ex1_a` is a two-sided primitive axis of type `(lam, del)` in `Example22i F lam del`. -/
theorem ex1_isPrimitiveAxisOfType (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hdel0 : del ≠ 0) (hdel1 : del ≠ 1) :
    IsPrimitiveAxisOfType F (ex1_a : Example22i F lam del) lam del where
  left := {
    idempotent := ex1_a_mul_self
    ne_zero := hlam0
    ne_one := hlam1
    poly_annihilates := ex1_left_poly
    primitive := ex1_leftEigenspace_one hlam1
    mul_mem_zeroOne := fun {u v} hu hv ↦ by
      rw [ex1_mem_leftZeroOne_iff hlam0 hlam1] at hu hv ⊢
      simp [Example22i.mul_apply, hu, hv]
    zeroOne_mul_eigenspace := fun {b v} hb hv ↦ by
      rw [ex1_mem_leftZeroOne_iff hlam0 hlam1] at hb
      rw [ex1_leftEigenspace_lam hlam0 hlam1, Submodule.mem_span_singleton] at hv ⊢
      obtain ⟨c, rfl⟩ := hv
      refine ⟨lam * b 0 * c, ?_⟩
      ext i; fin_cases i <;> simp [Example22i.mul_apply, hb]; ring
    eigenspace_mul_zeroOne := fun {v b} hv hb ↦ by
      rw [ex1_mem_leftZeroOne_iff hlam0 hlam1] at hb
      rw [ex1_leftEigenspace_lam hlam0 hlam1, Submodule.mem_span_singleton] at hv ⊢
      obtain ⟨c, rfl⟩ := hv
      refine ⟨0, ?_⟩
      ext i; fin_cases i <;> simp [Example22i.mul_apply, hb]
    eigenspace_mul_self := fun {u v} hu hv ↦ by
      rw [ex1_leftEigenspace_lam hlam0 hlam1, Submodule.mem_span_singleton] at hu hv
      rw [ex1_mem_leftZeroOne_iff hlam0 hlam1]
      obtain ⟨c₁, rfl⟩ := hu
      obtain ⟨c₂, rfl⟩ := hv
      simp [Example22i.mul_apply]
  }
  right := {
    idempotent := ex1_a_mul_self
    ne_zero := hdel0
    ne_one := hdel1
    poly_annihilates := ex1_right_poly
    primitive := ex1_rightEigenspace_one hdel1
    mul_mem_zeroOne := fun {u v} hu hv ↦ by
      rw [ex1_mem_rightZeroOne_iff hdel0 hdel1] at hu hv ⊢
      simp [Example22i.mul_apply, hu, hv]
    zeroOne_mul_eigenspace := fun {b v} hb hv ↦ by
      rw [ex1_mem_rightZeroOne_iff hdel0 hdel1] at hb
      rw [ex1_rightEigenspace_del hdel0 hdel1, Submodule.mem_span_singleton] at hv ⊢
      obtain ⟨c, rfl⟩ := hv
      refine ⟨0, ?_⟩
      ext i; fin_cases i <;> simp [Example22i.mul_apply, hb]
    eigenspace_mul_zeroOne := fun {v b} hv hb ↦ by
      rw [ex1_mem_rightZeroOne_iff hdel0 hdel1] at hb
      rw [ex1_rightEigenspace_del hdel0 hdel1, Submodule.mem_span_singleton] at hv ⊢
      obtain ⟨c, rfl⟩ := hv
      refine ⟨del * c * b 0, ?_⟩
      ext i; fin_cases i <;> simp [Example22i.mul_apply, hb]; ring
    eigenspace_mul_self := fun {u v} hu hv ↦ by
      rw [ex1_rightEigenspace_del hdel0 hdel1, Submodule.mem_span_singleton] at hu hv
      rw [ex1_mem_rightZeroOne_iff hdel0 hdel1]
      obtain ⟨c₁, rfl⟩ := hu
      obtain ⟨c₂, rfl⟩ := hv
      simp [Example22i.mul_apply]
  }
  commute_mul := ex1_commute_mul

/-- The two-sided `(lam, 0)`-eigenspace of `ex1_a` is `F ∙ ex1_x`. -/
theorem ex1_eigenspace₂_lam_zero (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1) (hdel0 : del ≠ 0) :
    eigenspace₂ F (ex1_a : Example22i F lam del) lam 0 = Submodule.span F {ex1_x} := by
  ext u
  rw [mem_eigenspace₂_iff]
  change (leftMul F ex1_a u = lam • u ∧ rightMul F ex1_a u = (0 : F) • u) ↔ _
  rw [← Module.End.mem_eigenspace_iff, ← Module.End.mem_eigenspace_iff]
  change u ∈ leftEigenspace F ex1_a lam ∧ u ∈ rightEigenspace F ex1_a 0 ↔ _
  rw [ex1_leftEigenspace_lam hlam0 hlam1, ex1_rightEigenspace_zero hdel0]
  exact and_self_iff

/-- The two-sided `(0, del)`-eigenspace of `ex1_a` is `F ∙ ex1_y`. -/
theorem ex1_eigenspace₂_zero_del (hlam0 : lam ≠ 0) (hdel0 : del ≠ 0) (hdel1 : del ≠ 1) :
    eigenspace₂ F (ex1_a : Example22i F lam del) 0 del = Submodule.span F {ex1_y} := by
  ext u
  rw [mem_eigenspace₂_iff]
  change (leftMul F ex1_a u = (0 : F) • u ∧ rightMul F ex1_a u = del • u) ↔ _
  rw [← Module.End.mem_eigenspace_iff, ← Module.End.mem_eigenspace_iff]
  change u ∈ leftEigenspace F ex1_a 0 ∧ u ∈ rightEigenspace F ex1_a del ↔ _
  rw [ex1_leftEigenspace_zero hlam0, ex1_rightEigenspace_del hdel0 hdel1]
  exact and_self_iff

/-- `ex1_a` is not of Jordan type `(lam, del)` because `ex1_x ∈ eigenspace₂ F ex1_a lam 0`. -/
theorem ex1_not_isJordanTypeAxis :
    ¬ IsJordanTypeAxis F (ex1_a : Example22i F lam del) lam del := by
  intro hj
  have hx : (ex1_x : Example22i F lam del) ∈ eigenspace₂ F ex1_a lam 0 :=
    mem_eigenspace₂_iff.mpr ⟨ex1_a_mul_x, by rw [ex1_x_mul_a, zero_smul]⟩
  rw [hj.eigenspace_lam_zero_eq_bot, Submodule.mem_bot] at hx
  have h1 := congrArg (· 1) hx
  simp at h1

/-- `ex1_a` fails right flexibility `(x * a) * x = x * (a * x)` when `lam ≠ 0`. -/
theorem ex1_not_flexible_right (hlam0 : lam ≠ 0) :
    ¬ ∀ x : Example22i F lam del, (x * ex1_a) * x = x * (ex1_a * x) := by
  intro hflex
  have h : (ex1_x * ex1_a) * ex1_x = ex1_x * (ex1_a * ex1_x) := hflex ex1_x
  rw [ex1_x_mul_a, zero_mul, ex1_a_mul_x, mul_smul_comm, ex1_x_mul_self] at h
  have h0 := congrArg (· 0) h
  simp at h0
  exact hlam0 h0.symm

/-- The algebra `Example22i F lam del` is not flexible when `lam ≠ 0`. -/
theorem ex1_not_isFlexible (hlam0 : lam ≠ 0) :
    ¬ IsFlexible (Example22i F lam del) := by
  intro hflex
  exact ex1_not_flexible_right hlam0 (fun x ↦ hflex.flexible x ex1_a)

/-- `ex1_a` is not flexible in the sense of `IsFlexibleElem` when `lam ≠ 0`. -/
theorem ex1_not_isFlexibleElem (hlam0 : lam ≠ 0) :
    ¬ IsFlexibleElem (ex1_a : Example22i F lam del) :=
  fun hflex ↦ ex1_not_flexible_right hlam0 ((isFlexibleElem_iff _).mp hflex).2

omit [Field F] in
private theorem cons3_0 (a b c : F) : (![a, b, c] : Fin 3 → F) 0 = a := rfl
omit [Field F] in
private theorem cons3_1 (a b c : F) : (![a, b, c] : Fin 3 → F) 1 = b := rfl
omit [Field F] in
private theorem cons3_2 (a b c : F) : (![a, b, c] : Fin 3 → F) 2 = c := rfl

/-- `ex1_a` is the unique nonzero primitive axis in `Example22i F lam del`. -/
theorem ex1_unique_axis (hlam0 : lam ≠ 0) (hdel1 : del ≠ 1)
    (e : Example22i F lam del) (he_ne : e ≠ 0) {lam' del' : F}
    (he : IsPrimitiveAxisOfType F e lam' del') :
    e = ex1_a := by
  have he1 : e 1 = 0 := by
    have hc := LinearMap.congr_fun he.commute_mul ex1_x
    simp only [mul_apply_eq_comp,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hc
    have h1 : (0 : F) = lam * (e 1 * e 1) := by
      have h1' := congrArg (· 1) hc
      simp only [Example22i.mul_apply, cons3_0, cons3_1, cons3_2,
        ex1_x_zero, ex1_x_one, ex1_x_two,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at h1'
      exact h1'
    have hsq : e 1 * e 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hlam0
    exact mul_self_eq_zero.mp hsq
  have he2 : e 2 = 0 := by
    have h2 : del * (e 2 * e 0) = e 2 := by
      have h2' := congrArg (· 2) he.left.idempotent
      simp only [Example22i.mul_apply, cons3_2] at h2'
      exact h2'
    have hc := LinearMap.congr_fun he.commute_mul ex1_a
    simp only [mul_apply_eq_comp,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hc
    have h2' : del * (e 2 * e 0) = del * (del * e 2 * e 0) := by
      have h2'' := congrArg (· 2) hc
      simp only [Example22i.mul_apply, cons3_0, cons3_1, cons3_2,
        ex1_a_zero, ex1_a_one, ex1_a_two,
        mul_zero, zero_mul, add_zero, mul_one, one_mul] at h2''
      exact h2''
    have hfac : (1 - del) * e 2 = 0 := by
      calc (1 - del) * e 2 = (1 - del) * (del * (e 2 * e 0)) := by rw [h2]
        _ = del * (e 2 * e 0) - del * (del * e 2 * e 0) := by ring
        _ = 0 := sub_eq_zero.mpr h2'
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm hdel1))
  have he0_sq : e 0 * e 0 = e 0 := by
    have h0' := congrArg (· 0) he.left.idempotent
    simp only [Example22i.mul_apply, cons3_0, he1, he2, mul_zero, add_zero] at h0'
    exact h0'
  have he0_ne : e 0 ≠ 0 := by
    intro h0
    apply he_ne
    ext i; fin_cases i <;> simp [h0, he1, he2]
  have he0_one : e 0 = 1 := mul_left_cancel₀ he0_ne (he0_sq.trans (mul_one (e 0)).symm)
  ext i; fin_cases i <;> simp [he0_one, he1, he2]

end Example22iProperties

end Example22i

section Example22ii

/-- 5-dimensional non-associative `F`-algebra family for Example 2.2(ii) (`\label{notJJ}(ii)`),
with basis `(e₀, e₁, e₂, e₃, e₄) = (a, c, x, y, z)` and `z^2 = eps • c`
(`eps = 0` as written in `main.tex` lines 726–739; `eps = 1` in the repaired algebra). -/
@[ext]
structure Example22iiFamily (F : Type*) (_lam _del _eps : F) where
  /-- Coordinate vector in `Fin 5 → F` with respect to the basis `(a, c, x, y, z)`. -/
  toFun : Fin 5 → F

namespace Example22iiFamily

variable {F : Type*} {lam del eps : F}

instance : CoeFun (Example22iiFamily F lam del eps) (fun _ ↦ Fin 5 → F) where
  coe := toFun

@[simp]
theorem mk_apply (v : Fin 5 → F) (i : Fin 5) :
    (⟨v⟩ : Example22iiFamily F lam del eps) i = v i := rfl

instance [Zero F] : Zero (Example22iiFamily F lam del eps) where
  zero := ⟨0⟩

instance [Add F] : Add (Example22iiFamily F lam del eps) where
  add u v := ⟨u.toFun + v.toFun⟩

instance [Neg F] : Neg (Example22iiFamily F lam del eps) where
  neg u := ⟨-u.toFun⟩

instance [Sub F] : Sub (Example22iiFamily F lam del eps) where
  sub u v := ⟨u.toFun - v.toFun⟩

instance {R : Type*} [SMul R F] : SMul R (Example22iiFamily F lam del eps) where
  smul r u := ⟨r • u.toFun⟩

@[simp] theorem zero_apply [Zero F] (i : Fin 5) :
    (0 : Example22iiFamily F lam del eps) i = 0 := rfl
@[simp] theorem add_apply [Add F] (u v : Example22iiFamily F lam del eps) (i : Fin 5) :
    (u + v) i = u i + v i := rfl
@[simp] theorem neg_apply [Neg F] (u : Example22iiFamily F lam del eps) (i : Fin 5) :
    (-u) i = -u i := rfl
@[simp] theorem sub_apply [Sub F] (u v : Example22iiFamily F lam del eps) (i : Fin 5) :
    (u - v) i = u i - v i := rfl
@[simp] theorem smul_apply {R : Type*} [SMul R F] (r : R)
    (u : Example22iiFamily F lam del eps) (i : Fin 5) :
    (r • u) i = r • u i := rfl

instance [AddCommMonoid F] : AddCommMonoid (Example22iiFamily F lam del eps) where
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero u := by ext i; exact zero_nsmul _
  nsmul_succ n u := by ext i; exact succ_nsmul _ _
  add_comm u v := by ext i; exact add_comm _ _

instance [AddCommGroup F] : AddCommGroup (Example22iiFamily F lam del eps) where
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero u := by ext i; exact zero_nsmul _
  nsmul_succ n u := by ext i; exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' u := by ext i; exact zero_zsmul _
  zsmul_succ' n u := by ext i; exact SubNegMonoid.zsmul_succ' n (u i)
  zsmul_neg' n u := by ext i; exact SubNegMonoid.zsmul_neg' n (u i)
  neg_add_cancel u := by ext i; exact neg_add_cancel _
  add_comm u v := by ext i; exact add_comm _ _
  sub_eq_add_neg u v := by ext i; exact sub_eq_add_neg _ _

instance [Semiring F] : Module F (Example22iiFamily F lam del eps) where
  smul := (· • ·)
  one_smul u := by ext i; exact one_smul F (u i)
  mul_smul r s u := by ext i; exact mul_smul r s (u i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r u v := by ext i; exact smul_add r (u i) (v i)
  add_smul r s u := by ext i; exact add_smul r s (u i)
  zero_smul u := by ext i; exact zero_smul F (u i)

/-- Coordinate linear equivalence `Example22iiFamily F lam del eps ≃ₗ[F] (Fin 5 → F)`. -/
def coordEquiv [Semiring F] : Example22iiFamily F lam del eps ≃ₗ[F] (Fin 5 → F) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Field F] : FiniteDimensional F (Example22iiFamily F lam del eps) :=
  Module.Finite.equiv coordEquiv.symm

/-- Dimension of `Example22iiFamily F lam del eps` over `F` is `5`. -/
theorem finrank_eq [Field F] : Module.finrank F (Example22iiFamily F lam del eps) = 5 := by
  rw [LinearEquiv.finrank_eq coordEquiv, Module.finrank_fin_fun]

/-- Multiplication in `Example22iiFamily F lam del eps` (`z^2 = eps • c`). -/
instance [Ring F] : Mul (Example22iiFamily F lam del eps) where
  mul u v :=
    ⟨![u 0 * v 0,
       -(u 2 * v 2) + u 3 * v 3 + eps * (u 4 * v 4),
       lam * (u 0 * v 2) + del * (u 3 * v 4),
       del * (u 3 * v 0) + lam * (u 2 * v 4),
       lam * (u 0 * v 4) + del * (u 4 * v 0)]⟩

/-- Coordinate formula for multiplication in `Example22iiFamily F lam del eps`. -/
theorem mul_apply [Ring F] (u v : Example22iiFamily F lam del eps) :
    (u * v).toFun =
      ![u 0 * v 0,
        -(u 2 * v 2) + u 3 * v 3 + eps * (u 4 * v 4),
        lam * (u 0 * v 2) + del * (u 3 * v 4),
        del * (u 3 * v 0) + lam * (u 2 * v 4),
        lam * (u 0 * v 4) + del * (u 4 * v 0)] := rfl

private theorem cons5_0 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 0 = a := rfl
private theorem cons5_1 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 1 = b := rfl
private theorem cons5_2 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 2 = c := rfl
private theorem cons5_3 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl
private theorem cons5_4 {α : Type*} (a b c d e : α) : (![a, b, c, d, e] : Fin 5 → α) 4 = e := rfl

instance [CommRing F] : NonUnitalNonAssocRing (Example22iiFamily F lam del eps) where
  left_distrib u v w := by
    ext i; fin_cases i <;> simp [mul_apply, cons5_2, cons5_3, cons5_4] <;> ring
  right_distrib u v w := by
    ext i; fin_cases i <;> simp [mul_apply, cons5_2, cons5_3, cons5_4] <;> ring
  zero_mul u := by
    ext i; fin_cases i <;> simp [mul_apply, cons5_2, cons5_3, cons5_4]
  mul_zero u := by
    ext i; fin_cases i <;> simp [mul_apply, cons5_2, cons5_3, cons5_4]

instance [CommRing F] :
    SMulCommClass F (Example22iiFamily F lam del eps) (Example22iiFamily F lam del eps) where
  smul_comm r u v := by
    ext i; fin_cases i <;>
      simp [mul_apply, cons5_2, cons5_3, cons5_4, smul_eq_mul] <;> ring

instance [CommRing F] :
    IsScalarTower F (Example22iiFamily F lam del eps) (Example22iiFamily F lam del eps) where
  smul_assoc r u v := by
    ext i; fin_cases i <;>
      simp [mul_apply, cons5_2, cons5_3, cons5_4, smul_eq_mul] <;> ring

end Example22iiFamily

/-- Basis vector `a = e₀` in `Example22iiFamily F lam del eps`. -/
def ex2Fam_a {F : Type*} [Zero F] [One F] {lam del eps : F} :
    Example22iiFamily F lam del eps := ⟨![1, 0, 0, 0, 0]⟩

/-- Basis vector `c = e₁` in `Example22iiFamily F lam del eps`. -/
def ex2Fam_c {F : Type*} [Zero F] [One F] {lam del eps : F} :
    Example22iiFamily F lam del eps := ⟨![0, 1, 0, 0, 0]⟩

/-- Basis vector `x = e₂` in `Example22iiFamily F lam del eps`. -/
def ex2Fam_x {F : Type*} [Zero F] [One F] {lam del eps : F} :
    Example22iiFamily F lam del eps := ⟨![0, 0, 1, 0, 0]⟩

/-- Basis vector `y = e₃` in `Example22iiFamily F lam del eps`. -/
def ex2Fam_y {F : Type*} [Zero F] [One F] {lam del eps : F} :
    Example22iiFamily F lam del eps := ⟨![0, 0, 0, 1, 0]⟩

/-- Basis vector `z = e₄` in `Example22iiFamily F lam del eps`. -/
def ex2Fam_z {F : Type*} [Zero F] [One F] {lam del eps : F} :
    Example22iiFamily F lam del eps := ⟨![0, 0, 0, 0, 1]⟩

/-- Element `b = a + c + x + y + z` in `Example22iiFamily F lam del eps`. -/
def ex2Fam_b {F : Type*} [One F] {lam del eps : F} :
    Example22iiFamily F lam del eps := ⟨![1, 1, 1, 1, 1]⟩

section Example22iiFamilyProperties

variable {F : Type*} [Field F] {lam del eps : F}

omit [Field F] in
private theorem cons5_2' (a b c d e : F) : (![a, b, c, d, e] : Fin 5 → F) 2 = c := rfl
omit [Field F] in
private theorem cons5_3' (a b c d e : F) : (![a, b, c, d, e] : Fin 5 → F) 3 = d := rfl
omit [Field F] in
private theorem cons5_4' (a b c d e : F) : (![a, b, c, d, e] : Fin 5 → F) 4 = e := rfl

@[simp] theorem ex2Fam_a_apply (i : Fin 5) :
    (ex2Fam_a : Example22iiFamily F lam del eps) i = (![1, 0, 0, 0, 0] : Fin 5 → F) i := rfl
@[simp] theorem ex2Fam_c_apply (i : Fin 5) :
    (ex2Fam_c : Example22iiFamily F lam del eps) i = (![0, 1, 0, 0, 0] : Fin 5 → F) i := rfl
@[simp] theorem ex2Fam_x_apply (i : Fin 5) :
    (ex2Fam_x : Example22iiFamily F lam del eps) i = (![0, 0, 1, 0, 0] : Fin 5 → F) i := rfl
@[simp] theorem ex2Fam_y_apply (i : Fin 5) :
    (ex2Fam_y : Example22iiFamily F lam del eps) i = (![0, 0, 0, 1, 0] : Fin 5 → F) i := rfl
@[simp] theorem ex2Fam_z_apply (i : Fin 5) :
    (ex2Fam_z : Example22iiFamily F lam del eps) i = (![0, 0, 0, 0, 1] : Fin 5 → F) i := rfl
@[simp] theorem ex2Fam_b_apply (i : Fin 5) :
    (ex2Fam_b : Example22iiFamily F lam del eps) i = (![1, 1, 1, 1, 1] : Fin 5 → F) i := rfl

/-- `ex2Fam_b = ex2Fam_a + ex2Fam_c + ex2Fam_x + ex2Fam_y + ex2Fam_z`. -/
theorem ex2Fam_b_eq_sum :
    (ex2Fam_b : Example22iiFamily F lam del eps) =
      ex2Fam_a + ex2Fam_c + ex2Fam_x + ex2Fam_y + ex2Fam_z := by
  ext i; fin_cases i <;> simp [cons5_2', cons5_3', cons5_4']

/-- `a^2 = a` in `Example22iiFamily F lam del eps`. -/
theorem ex2Fam_a_mul_self :
    (ex2Fam_a : Example22iiFamily F lam del eps) * ex2Fam_a = ex2Fam_a := by
  ext i; fin_cases i <;>
    simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4']

/-- `a * x = lam • x` in `Example22iiFamily F lam del eps`. -/
theorem ex2Fam_a_mul_x :
    (ex2Fam_a : Example22iiFamily F lam del eps) * ex2Fam_x = lam • ex2Fam_x := by
  ext i; fin_cases i <;>
    simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4']

/-- `x * a = 0` in `Example22iiFamily F lam del eps`. -/
theorem ex2Fam_x_mul_a :
    (ex2Fam_x : Example22iiFamily F lam del eps) * ex2Fam_a = 0 := by
  ext i; fin_cases i <;>
    simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4']

/-- `x^2 = -c` in `Example22iiFamily F lam del eps`. -/
theorem ex2Fam_x_mul_self :
    (ex2Fam_x : Example22iiFamily F lam del eps) * ex2Fam_x = -ex2Fam_c := by
  ext i; fin_cases i <;>
    simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4']

/-- `z^2 = eps • c` in `Example22iiFamily F lam del eps`. -/
theorem ex2Fam_z_mul_self :
    (ex2Fam_z : Example22iiFamily F lam del eps) * ex2Fam_z =
      (eps • ex2Fam_c : Example22iiFamily F lam del eps) := by
  ext i; fin_cases i <;>
    simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4']

/-- Left and right multiplication by `a` commute in `Example22iiFamily F lam del eps`. -/
theorem ex2Fam_commute_mul :
    Commute (leftMul F (ex2Fam_a : Example22iiFamily F lam del eps)) (rightMul F ex2Fam_a) := by
  ext u i
  fin_cases i <;>
    simp [mul_apply_eq_comp, Example22iiFamily.mul_apply,
      cons5_2', cons5_3', cons5_4'];
    ring

/-- `(L_a - lam)(L_a - 1)L_a = 0` in `Example22iiFamily F lam del eps`. -/
theorem ex2Fam_left_poly :
    (leftMul F (ex2Fam_a : Example22iiFamily F lam del eps) - lam • 1) *
      (leftMul F ex2Fam_a - 1) * leftMul F ex2Fam_a = 0 := by
  ext u i
  fin_cases i <;>
    simp [mul_apply_eq_comp, one_apply_eq_self, Example22iiFamily.mul_apply,
      cons5_2', cons5_3', cons5_4']

/-- `(R_a - del)(R_a - 1)R_a = 0` in `Example22iiFamily F lam del eps`. -/
theorem ex2Fam_right_poly :
    (rightMul F (ex2Fam_a : Example22iiFamily F lam del eps) - del • 1) *
      (rightMul F ex2Fam_a - 1) * rightMul F ex2Fam_a = 0 := by
  ext u i
  fin_cases i <;>
    simp [mul_apply_eq_comp, one_apply_eq_self, Example22iiFamily.mul_apply,
      cons5_2', cons5_3', cons5_4']

/-- Left `1`-eigenspace of `ex2Fam_a` is `F ∙ ex2Fam_a`. -/
theorem ex2Fam_leftEigenspace_one (hlam1 : lam ≠ 1) :
    leftEigenspace F (ex2Fam_a : Example22iiFamily F lam del eps) 1 =
      Submodule.span F {ex2Fam_a} := by
  ext u
  rw [Module.End.mem_eigenspace_iff, one_smul, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h1 : (0 : F) = u 1 := by
      simpa [Example22iiFamily.mul_apply] using congrArg (· 1) hu
    have h2 : lam * u 2 = u 2 := by
      simpa [Example22iiFamily.mul_apply, cons5_2'] using congrArg (· 2) hu
    have h3 : (0 : F) = u 3 := by
      simpa [Example22iiFamily.mul_apply, cons5_3'] using congrArg (· 3) hu
    have h4 : lam * u 4 = u 4 := by
      simpa [Example22iiFamily.mul_apply, cons5_4'] using congrArg (· 4) hu
    have hu2 : u 2 = 0 := by
      have hfac : (lam - 1) * u 2 = 0 := by
        calc (lam - 1) * u 2 = lam * u 2 - u 2 := by ring
          _ = 0 := sub_eq_zero.mpr h2
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlam1)
    have hu4 : u 4 = 0 := by
      have hfac : (lam - 1) * u 4 = 0 := by
        calc (lam - 1) * u 4 = lam * u 4 - u 4 := by ring
          _ = 0 := sub_eq_zero.mpr h4
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlam1)
    refine ⟨u 0, ?_⟩
    ext i; fin_cases i <;> dsimp only <;>
      simp [cons5_2', cons5_3', cons5_4', ← h1, hu2, ← h3, hu4]
  · rintro ⟨r, rfl⟩
    ext i; fin_cases i <;> dsimp only <;>
      simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4']

/-- Right `1`-eigenspace of `ex2Fam_a` is `F ∙ ex2Fam_a`. -/
theorem ex2Fam_rightEigenspace_one (hdel1 : del ≠ 1) :
    rightEigenspace F (ex2Fam_a : Example22iiFamily F lam del eps) 1 =
      Submodule.span F {ex2Fam_a} := by
  ext u
  rw [Module.End.mem_eigenspace_iff, one_smul, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h1 : (0 : F) = u 1 := by
      simpa [Example22iiFamily.mul_apply] using congrArg (· 1) hu
    have h2 : (0 : F) = u 2 := by
      simpa [Example22iiFamily.mul_apply, cons5_2'] using congrArg (· 2) hu
    have h3 : del * u 3 = u 3 := by
      simpa [Example22iiFamily.mul_apply, cons5_3'] using congrArg (· 3) hu
    have h4 : del * u 4 = u 4 := by
      simpa [Example22iiFamily.mul_apply, cons5_4'] using congrArg (· 4) hu
    have hu3 : u 3 = 0 := by
      have hfac : (del - 1) * u 3 = 0 := by
        calc (del - 1) * u 3 = del * u 3 - u 3 := by ring
          _ = 0 := sub_eq_zero.mpr h3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hdel1)
    have hu4 : u 4 = 0 := by
      have hfac : (del - 1) * u 4 = 0 := by
        calc (del - 1) * u 4 = del * u 4 - u 4 := by ring
          _ = 0 := sub_eq_zero.mpr h4
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hdel1)
    refine ⟨u 0, ?_⟩
    ext i; fin_cases i <;> dsimp only <;>
      simp [cons5_2', cons5_3', cons5_4', ← h1, ← h2, hu3, hu4]
  · rintro ⟨r, rfl⟩
    ext i; fin_cases i <;> dsimp only <;>
      simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4']

private theorem ex2Fam_mem_leftEigenspace_zero_iff (hlam0 : lam ≠ 0)
    (u : Example22iiFamily F lam del eps) :
    u ∈ leftEigenspace F (ex2Fam_a : Example22iiFamily F lam del eps) 0 ↔
      u 0 = 0 ∧ u 2 = 0 ∧ u 4 = 0 := by
  rw [Module.End.mem_eigenspace_iff, zero_smul]
  constructor
  · intro hu
    have h0 : u 0 = 0 := by
      simpa [Example22iiFamily.mul_apply] using congrArg (· 0) hu
    have h2 : lam * u 2 = 0 := by
      simpa [Example22iiFamily.mul_apply, cons5_2'] using congrArg (· 2) hu
    have h4 : lam * u 4 = 0 := by
      simpa [Example22iiFamily.mul_apply, cons5_4'] using congrArg (· 4) hu
    exact ⟨h0, (mul_eq_zero.mp h2).resolve_left hlam0, (mul_eq_zero.mp h4).resolve_left hlam0⟩
  · rintro ⟨h0, h2, h4⟩
    ext i; fin_cases i <;> dsimp only <;>
      simp [Example22iiFamily.mul_apply,
        cons5_2', cons5_3', cons5_4', h0, h2, h4]

private theorem ex2Fam_mem_leftEigenspace_lam_iff (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (u : Example22iiFamily F lam del eps) :
    u ∈ leftEigenspace F (ex2Fam_a : Example22iiFamily F lam del eps) lam ↔
      u 0 = 0 ∧ u 1 = 0 ∧ u 3 = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro hu
    have h0 : u 0 = lam * u 0 := by
      simpa [Example22iiFamily.mul_apply] using congrArg (· 0) hu
    have h1 : (0 : F) = lam * u 1 := by
      simpa [Example22iiFamily.mul_apply] using congrArg (· 1) hu
    have h3 : (0 : F) = lam * u 3 := by
      simpa [Example22iiFamily.mul_apply, cons5_3'] using congrArg (· 3) hu
    have hu0 : u 0 = 0 := by
      have hfac : (lam - 1) * u 0 = 0 := by
        calc (lam - 1) * u 0 = lam * u 0 - u 0 := by ring
          _ = 0 := sub_eq_zero.mpr h0.symm
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlam1)
    exact ⟨hu0, (mul_eq_zero.mp h1.symm).resolve_left hlam0,
      (mul_eq_zero.mp h3.symm).resolve_left hlam0⟩
  · rintro ⟨h0, h1, h3⟩
    ext i; fin_cases i <;> dsimp only <;>
      simp [Example22iiFamily.mul_apply,
        cons5_2', cons5_3', cons5_4', h0, h1, h3]

private theorem ex2Fam_mem_rightEigenspace_zero_iff (hdel0 : del ≠ 0)
    (u : Example22iiFamily F lam del eps) :
    u ∈ rightEigenspace F (ex2Fam_a : Example22iiFamily F lam del eps) 0 ↔
      u 0 = 0 ∧ u 3 = 0 ∧ u 4 = 0 := by
  rw [Module.End.mem_eigenspace_iff, zero_smul]
  constructor
  · intro hu
    have h0 : u 0 = 0 := by
      simpa [Example22iiFamily.mul_apply] using congrArg (· 0) hu
    have h3 : del * u 3 = 0 := by
      simpa [Example22iiFamily.mul_apply, cons5_3'] using congrArg (· 3) hu
    have h4 : del * u 4 = 0 := by
      simpa [Example22iiFamily.mul_apply, cons5_4'] using congrArg (· 4) hu
    exact ⟨h0, (mul_eq_zero.mp h3).resolve_left hdel0, (mul_eq_zero.mp h4).resolve_left hdel0⟩
  · rintro ⟨h0, h3, h4⟩
    ext i; fin_cases i <;> dsimp only <;>
      simp [Example22iiFamily.mul_apply,
        cons5_2', cons5_3', cons5_4', h0, h3, h4]

private theorem ex2Fam_mem_rightEigenspace_del_iff (hdel0 : del ≠ 0) (hdel1 : del ≠ 1)
    (u : Example22iiFamily F lam del eps) :
    u ∈ rightEigenspace F (ex2Fam_a : Example22iiFamily F lam del eps) del ↔
      u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro hu
    have h0 : u 0 = del * u 0 := by
      simpa [Example22iiFamily.mul_apply] using congrArg (· 0) hu
    have h1 : (0 : F) = del * u 1 := by
      simpa [Example22iiFamily.mul_apply] using congrArg (· 1) hu
    have h2 : (0 : F) = del * u 2 := by
      simpa [Example22iiFamily.mul_apply, cons5_2'] using congrArg (· 2) hu
    have hu0 : u 0 = 0 := by
      have hfac : (del - 1) * u 0 = 0 := by
        calc (del - 1) * u 0 = del * u 0 - u 0 := by ring
          _ = 0 := sub_eq_zero.mpr h0.symm
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hdel1)
    exact ⟨hu0, (mul_eq_zero.mp h1.symm).resolve_left hdel0,
      (mul_eq_zero.mp h2.symm).resolve_left hdel0⟩
  · rintro ⟨h0, h1, h2⟩
    ext i; fin_cases i <;> dsimp only <;>
      simp [Example22iiFamily.mul_apply,
        cons5_2', cons5_3', cons5_4', h0, h1, h2]

private theorem ex2Fam_mem_leftZeroOne_iff (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (u : Example22iiFamily F lam del eps) :
    u ∈ leftZeroOneSubspace F (ex2Fam_a : Example22iiFamily F lam del eps) ↔
      u 2 = 0 ∧ u 4 = 0 := by
  rw [leftZeroOneSubspace_def, ex2Fam_leftEigenspace_one hlam1, Submodule.mem_sup]
  constructor
  · rintro ⟨v₁, hv₁, v₀, hv₀, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨_, hv2, hv4⟩ := (ex2Fam_mem_leftEigenspace_zero_iff hlam0 v₀).mp hv₀
    simp [cons5_2', cons5_4', hv2, hv4]
  · rintro ⟨hu2, hu4⟩
    refine ⟨u 0 • ex2Fam_a, Submodule.mem_span_singleton.mpr ⟨u 0, rfl⟩,
      u 1 • ex2Fam_c + u 3 • ex2Fam_y,
      (ex2Fam_mem_leftEigenspace_zero_iff hlam0 _).mpr
        (by simp [cons5_2', cons5_4']), ?_⟩
    ext i; fin_cases i <;> dsimp only <;> simp [cons5_2', cons5_3', cons5_4', hu2, hu4]

private theorem ex2Fam_mem_rightZeroOne_iff (hdel0 : del ≠ 0) (hdel1 : del ≠ 1)
    (u : Example22iiFamily F lam del eps) :
    u ∈ rightZeroOneSubspace F (ex2Fam_a : Example22iiFamily F lam del eps) ↔
      u 3 = 0 ∧ u 4 = 0 := by
  rw [rightZeroOneSubspace_def, ex2Fam_rightEigenspace_one hdel1, Submodule.mem_sup]
  constructor
  · rintro ⟨v₁, hv₁, v₀, hv₀, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    obtain ⟨_, hv3, hv4⟩ := (ex2Fam_mem_rightEigenspace_zero_iff hdel0 v₀).mp hv₀
    simp [cons5_3', cons5_4', hv3, hv4]
  · rintro ⟨hu3, hu4⟩
    refine ⟨u 0 • ex2Fam_a, Submodule.mem_span_singleton.mpr ⟨u 0, rfl⟩,
      u 1 • ex2Fam_c + u 2 • ex2Fam_x,
      (ex2Fam_mem_rightEigenspace_zero_iff hdel0 _).mpr
        (by simp [cons5_3', cons5_4']), ?_⟩
    ext i; fin_cases i <;> dsimp only <;> simp [cons5_2', cons5_3', cons5_4', hu3, hu4]

/-- `ex2Fam_a` is a two-sided primitive axis of type `(lam, del)` in
`Example22iiFamily F lam del eps` for every `eps : F`. -/
theorem ex2Fam_isPrimitiveAxisOfType (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hdel0 : del ≠ 0) (hdel1 : del ≠ 1) :
    IsPrimitiveAxisOfType F (ex2Fam_a : Example22iiFamily F lam del eps) lam del where
  left := {
    idempotent := ex2Fam_a_mul_self
    ne_zero := hlam0
    ne_one := hlam1
    poly_annihilates := ex2Fam_left_poly
    primitive := ex2Fam_leftEigenspace_one hlam1
    mul_mem_zeroOne := fun {u v} hu hv ↦ by
      obtain ⟨hu2, hu4⟩ := (ex2Fam_mem_leftZeroOne_iff hlam0 hlam1 u).mp hu
      obtain ⟨hv2, hv4⟩ := (ex2Fam_mem_leftZeroOne_iff hlam0 hlam1 v).mp hv
      rw [ex2Fam_mem_leftZeroOne_iff hlam0 hlam1]
      simp [Example22iiFamily.mul_apply, cons5_2', cons5_4', hu2, hu4, hv2, hv4]
    zeroOne_mul_eigenspace := fun {b v} hb hv ↦ by
      obtain ⟨hb2, hb4⟩ := (ex2Fam_mem_leftZeroOne_iff hlam0 hlam1 b).mp hb
      obtain ⟨hv0, _, hv3⟩ := (ex2Fam_mem_leftEigenspace_lam_iff hlam0 hlam1 v).mp hv
      rw [ex2Fam_mem_leftEigenspace_lam_iff hlam0 hlam1]
      simp [Example22iiFamily.mul_apply, cons5_3', hb2, hb4, hv0, hv3]
    eigenspace_mul_zeroOne := fun {v b} hv hb ↦ by
      obtain ⟨hb2, hb4⟩ := (ex2Fam_mem_leftZeroOne_iff hlam0 hlam1 b).mp hb
      obtain ⟨hv0, _, hv3⟩ := (ex2Fam_mem_leftEigenspace_lam_iff hlam0 hlam1 v).mp hv
      rw [ex2Fam_mem_leftEigenspace_lam_iff hlam0 hlam1]
      simp [Example22iiFamily.mul_apply, cons5_3', hb2, hb4, hv0, hv3]
    eigenspace_mul_self := fun {u v} hu hv ↦ by
      obtain ⟨hu0, _, hu3⟩ := (ex2Fam_mem_leftEigenspace_lam_iff hlam0 hlam1 u).mp hu
      obtain ⟨hv0, _, hv3⟩ := (ex2Fam_mem_leftEigenspace_lam_iff hlam0 hlam1 v).mp hv
      rw [ex2Fam_mem_leftZeroOne_iff hlam0 hlam1]
      simp [Example22iiFamily.mul_apply, cons5_2', cons5_4', hu0, hu3, hv0, hv3]
  }
  right := {
    idempotent := ex2Fam_a_mul_self
    ne_zero := hdel0
    ne_one := hdel1
    poly_annihilates := ex2Fam_right_poly
    primitive := ex2Fam_rightEigenspace_one hdel1
    mul_mem_zeroOne := fun {u v} hu hv ↦ by
      obtain ⟨hu3, hu4⟩ := (ex2Fam_mem_rightZeroOne_iff hdel0 hdel1 u).mp hu
      obtain ⟨hv3, hv4⟩ := (ex2Fam_mem_rightZeroOne_iff hdel0 hdel1 v).mp hv
      rw [ex2Fam_mem_rightZeroOne_iff hdel0 hdel1]
      simp [Example22iiFamily.mul_apply, cons5_3', cons5_4', hu3, hu4, hv3, hv4]
    zeroOne_mul_eigenspace := fun {b v} hb hv ↦ by
      obtain ⟨hb3, hb4⟩ := (ex2Fam_mem_rightZeroOne_iff hdel0 hdel1 b).mp hb
      obtain ⟨hv0, _, hv2⟩ := (ex2Fam_mem_rightEigenspace_del_iff hdel0 hdel1 v).mp hv
      rw [ex2Fam_mem_rightEigenspace_del_iff hdel0 hdel1]
      simp [Example22iiFamily.mul_apply, cons5_2', hb3, hb4, hv0, hv2]
    eigenspace_mul_zeroOne := fun {v b} hv hb ↦ by
      obtain ⟨hb3, hb4⟩ := (ex2Fam_mem_rightZeroOne_iff hdel0 hdel1 b).mp hb
      obtain ⟨hv0, _, hv2⟩ := (ex2Fam_mem_rightEigenspace_del_iff hdel0 hdel1 v).mp hv
      rw [ex2Fam_mem_rightEigenspace_del_iff hdel0 hdel1]
      simp [Example22iiFamily.mul_apply, cons5_2', hb3, hb4, hv0, hv2]
    eigenspace_mul_self := fun {u v} hu hv ↦ by
      obtain ⟨hu0, _, hu2⟩ := (ex2Fam_mem_rightEigenspace_del_iff hdel0 hdel1 u).mp hu
      obtain ⟨hv0, _, hv2⟩ := (ex2Fam_mem_rightEigenspace_del_iff hdel0 hdel1 v).mp hv
      rw [ex2Fam_mem_rightZeroOne_iff hdel0 hdel1]
      simp [Example22iiFamily.mul_apply, cons5_3', cons5_4', hu0, hu2, hv0, hv2]
  }
  commute_mul := ex2Fam_commute_mul

/-- Simultaneous eigenspaces of `ex2Fam_a` in `Example22iiFamily F lam del eps`:
`A_{1,1} = F a`, `A_{0,0} = F c`, `A_{lam,0} = F x`, `A_{0,del} = F y`, `A_{lam,del} = F z`. -/
theorem ex2Fam_eigenspaces₂ (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hdel0 : del ≠ 0) (hdel1 : del ≠ 1) :
    eigenspace₂ F (ex2Fam_a : Example22iiFamily F lam del eps) 1 1 =
      Submodule.span F {ex2Fam_a} ∧
    eigenspace₂ F (ex2Fam_a : Example22iiFamily F lam del eps) 0 0 =
      Submodule.span F {ex2Fam_c} ∧
    eigenspace₂ F (ex2Fam_a : Example22iiFamily F lam del eps) lam 0 =
      Submodule.span F {ex2Fam_x} ∧
    eigenspace₂ F (ex2Fam_a : Example22iiFamily F lam del eps) 0 del =
      Submodule.span F {ex2Fam_y} ∧
    eigenspace₂ F (ex2Fam_a : Example22iiFamily F lam del eps) lam del =
      Submodule.span F {ex2Fam_z} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext u
    rw [mem_eigenspace₂_iff]
    change (leftMul F ex2Fam_a u = (1 : F) • u ∧ rightMul F ex2Fam_a u = (1 : F) • u) ↔ _
    rw [← Module.End.mem_eigenspace_iff, ← Module.End.mem_eigenspace_iff]
    change u ∈ leftEigenspace F ex2Fam_a 1 ∧ u ∈ rightEigenspace F ex2Fam_a 1 ↔ _
    rw [ex2Fam_leftEigenspace_one hlam1, ex2Fam_rightEigenspace_one hdel1]
    exact and_self_iff
  · ext u
    rw [mem_eigenspace₂_iff]
    change (leftMul F ex2Fam_a u = (0 : F) • u ∧ rightMul F ex2Fam_a u = (0 : F) • u) ↔ _
    rw [← Module.End.mem_eigenspace_iff, ← Module.End.mem_eigenspace_iff]
    change u ∈ leftEigenspace F ex2Fam_a 0 ∧ u ∈ rightEigenspace F ex2Fam_a 0 ↔ _
    rw [ex2Fam_mem_leftEigenspace_zero_iff hlam0,
      ex2Fam_mem_rightEigenspace_zero_iff hdel0, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨h0, h2, _⟩, ⟨_, h3, h4⟩⟩
      refine ⟨u 1, ?_⟩
      ext i; fin_cases i <;> dsimp only <;>
        simp [cons5_2', cons5_3', cons5_4', h0, h2, h3, h4]
    · rintro ⟨r, rfl⟩; simp [cons5_2', cons5_3', cons5_4']
  · ext u
    rw [mem_eigenspace₂_iff]
    change (leftMul F ex2Fam_a u = lam • u ∧ rightMul F ex2Fam_a u = (0 : F) • u) ↔ _
    rw [← Module.End.mem_eigenspace_iff, ← Module.End.mem_eigenspace_iff]
    change u ∈ leftEigenspace F ex2Fam_a lam ∧ u ∈ rightEigenspace F ex2Fam_a 0 ↔ _
    rw [ex2Fam_mem_leftEigenspace_lam_iff hlam0 hlam1,
      ex2Fam_mem_rightEigenspace_zero_iff hdel0, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨h0, h1, h3⟩, ⟨_, _, h4⟩⟩
      refine ⟨u 2, ?_⟩
      ext i; fin_cases i <;> dsimp only <;>
        simp [cons5_2', cons5_3', cons5_4', h0, h1, h3, h4]
    · rintro ⟨r, rfl⟩; simp [cons5_3', cons5_4']
  · ext u
    rw [mem_eigenspace₂_iff]
    change (leftMul F ex2Fam_a u = (0 : F) • u ∧ rightMul F ex2Fam_a u = del • u) ↔ _
    rw [← Module.End.mem_eigenspace_iff, ← Module.End.mem_eigenspace_iff]
    change u ∈ leftEigenspace F ex2Fam_a 0 ∧ u ∈ rightEigenspace F ex2Fam_a del ↔ _
    rw [ex2Fam_mem_leftEigenspace_zero_iff hlam0,
      ex2Fam_mem_rightEigenspace_del_iff hdel0 hdel1, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨h0, h2, h4⟩, ⟨_, h1, _⟩⟩
      refine ⟨u 3, ?_⟩
      ext i; fin_cases i <;> dsimp only <;>
        simp [cons5_2', cons5_3', cons5_4', h0, h1, h2, h4]
    · rintro ⟨r, rfl⟩; simp [cons5_2', cons5_4']
  · ext u
    rw [mem_eigenspace₂_iff]
    change (leftMul F ex2Fam_a u = lam • u ∧ rightMul F ex2Fam_a u = del • u) ↔ _
    rw [← Module.End.mem_eigenspace_iff, ← Module.End.mem_eigenspace_iff]
    change u ∈ leftEigenspace F ex2Fam_a lam ∧ u ∈ rightEigenspace F ex2Fam_a del ↔ _
    rw [ex2Fam_mem_leftEigenspace_lam_iff hlam0 hlam1,
      ex2Fam_mem_rightEigenspace_del_iff hdel0 hdel1, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨h0, h1, h3⟩, ⟨_, _, h2⟩⟩
      refine ⟨u 4, ?_⟩
      ext i; fin_cases i <;> dsimp only <;>
        simp [cons5_2', cons5_3', cons5_4', h0, h1, h2, h3]
    · rintro ⟨r, rfl⟩; simp [cons5_2', cons5_3']

/-- `ex2Fam_a` is not of Jordan type `(lam, del)` in `Example22iiFamily F lam del eps`. -/
theorem ex2Fam_not_isJordanTypeAxis :
    ¬ IsJordanTypeAxis F (ex2Fam_a : Example22iiFamily F lam del eps) lam del := by
  intro hj
  have hx : (ex2Fam_x : Example22iiFamily F lam del eps) ∈ eigenspace₂ F ex2Fam_a lam 0 :=
    mem_eigenspace₂_iff.mpr ⟨ex2Fam_a_mul_x, by rw [ex2Fam_x_mul_a, zero_smul]⟩
  rw [hj.eigenspace_lam_zero_eq_bot, Submodule.mem_bot] at hx
  have h2 := congrArg (· 2) hx
  simp [cons5_2'] at h2

/-- `ex2Fam_a` fails right flexibility `(x * a) * x = x * (a * x)` when `lam ≠ 0`. -/
theorem ex2Fam_not_flexible_right (hlam0 : lam ≠ 0) :
    ¬ ∀ x : Example22iiFamily F lam del eps,
      (x * ex2Fam_a) * x = x * (ex2Fam_a * x) := by
  intro hflex
  have h : (ex2Fam_x * ex2Fam_a) * ex2Fam_x = ex2Fam_x * (ex2Fam_a * ex2Fam_x) :=
    hflex ex2Fam_x
  rw [ex2Fam_x_mul_a, zero_mul, ex2Fam_a_mul_x, mul_smul_comm, ex2Fam_x_mul_self] at h
  have h1 := congrArg (· 1) h
  simp [hlam0] at h1

/-- The algebra `Example22iiFamily F lam del eps` is not flexible when `lam ≠ 0`. -/
theorem ex2Fam_not_isFlexible (hlam0 : lam ≠ 0) :
    ¬ IsFlexible (Example22iiFamily F lam del eps) := by
  intro hflex
  exact ex2Fam_not_flexible_right hlam0 (fun x ↦ hflex.flexible x ex2Fam_a)

/-- `ex2Fam_a` is not flexible in the sense of `IsFlexibleElem` when `lam ≠ 0`. -/
theorem ex2Fam_not_isFlexibleElem (hlam0 : lam ≠ 0) :
    ¬ IsFlexibleElem (ex2Fam_a : Example22iiFamily F lam del eps) :=
  fun hflex ↦ ex2Fam_not_flexible_right hlam0 ((isFlexibleElem_iff _).mp hflex).2

/-- Product formula `b * b = b + (eps - 1) • c` for `b = a + c + x + y + z` when
`lam + del = 1`. -/
theorem ex2Fam_b_mul_self (hsum : lam + del = 1) :
    (ex2Fam_b : Example22iiFamily F lam del eps) * ex2Fam_b =
      ex2Fam_b + (eps - 1) • ex2Fam_c := by
  have hsum' : del + lam = 1 := by rw [add_comm, hsum]
  ext i
  fin_cases i <;> dsimp only <;>
    simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4',
      hsum, hsum']

/-- 5-dimensional algebra of Example 2.2(ii) as written (`z^2 = 0`, `eps = 0`). -/
abbrev Example22ii (F : Type*) [Zero F] (lam del : F) : Type _ := Example22iiFamily F lam del 0

/-- Basis vector `a` in `Example22ii F lam del`. -/
abbrev ex2_a {F : Type*} [Zero F] [One F] {lam del : F} : Example22ii F lam del := ex2Fam_a

/-- Basis vector `c` in `Example22ii F lam del`. -/
abbrev ex2_c {F : Type*} [Zero F] [One F] {lam del : F} : Example22ii F lam del := ex2Fam_c

/-- Basis vector `x` in `Example22ii F lam del`. -/
abbrev ex2_x {F : Type*} [Zero F] [One F] {lam del : F} : Example22ii F lam del := ex2Fam_x

/-- Basis vector `y` in `Example22ii F lam del`. -/
abbrev ex2_y {F : Type*} [Zero F] [One F] {lam del : F} : Example22ii F lam del := ex2Fam_y

/-- Basis vector `z` in `Example22ii F lam del`. -/
abbrev ex2_z {F : Type*} [Zero F] [One F] {lam del : F} : Example22ii F lam del := ex2Fam_z

/-- Candidate idempotent `b = a + c + x + y + z` in `Example22ii F lam del`. -/
abbrev ex2_b {F : Type*} [Zero F] [One F] {lam del : F} : Example22ii F lam del := ex2Fam_b

/-- `ex2_a` is a primitive axis of type `(lam, del)` in `Example22ii F lam del`. -/
theorem ex2_isPrimitiveAxisOfType (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hdel0 : del ≠ 0) (hdel1 : del ≠ 1) :
    IsPrimitiveAxisOfType F (ex2_a : Example22ii F lam del) lam del :=
  ex2Fam_isPrimitiveAxisOfType hlam0 hlam1 hdel0 hdel1

/-- Simultaneous eigenspaces of `ex2_a` in `Example22ii F lam del`. -/
theorem ex2_eigenspaces₂ (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hdel0 : del ≠ 0) (hdel1 : del ≠ 1) :
    eigenspace₂ F (ex2_a : Example22ii F lam del) 1 1 = Submodule.span F {ex2_a} ∧
    eigenspace₂ F (ex2_a : Example22ii F lam del) 0 0 = Submodule.span F {ex2_c} ∧
    eigenspace₂ F (ex2_a : Example22ii F lam del) lam 0 = Submodule.span F {ex2_x} ∧
    eigenspace₂ F (ex2_a : Example22ii F lam del) 0 del = Submodule.span F {ex2_y} ∧
    eigenspace₂ F (ex2_a : Example22ii F lam del) lam del = Submodule.span F {ex2_z} :=
  ex2Fam_eigenspaces₂ hlam0 hlam1 hdel0 hdel1

/-- `ex2_a` is not of Jordan type `(lam, del)` in `Example22ii F lam del`. -/
theorem ex2_not_isJordanTypeAxis :
    ¬ IsJordanTypeAxis F (ex2_a : Example22ii F lam del) lam del :=
  ex2Fam_not_isJordanTypeAxis

/-- `ex2_a` fails right flexibility `(x * a) * x = x * (a * x)` in `Example22ii F lam del`. -/
theorem ex2_not_flexible_right (hlam0 : lam ≠ 0) :
    ¬ ∀ x : Example22ii F lam del, (x * ex2_a) * x = x * (ex2_a * x) :=
  ex2Fam_not_flexible_right hlam0

/-- `Example22ii F lam del` is not flexible when `lam ≠ 0`. -/
theorem ex2_not_isFlexible (hlam0 : lam ≠ 0) :
    ¬ IsFlexible (Example22ii F lam del) :=
  ex2Fam_not_isFlexible hlam0

/-- `ex2_a` is not flexible in the sense of `IsFlexibleElem` in `Example22ii F lam del`. -/
theorem ex2_not_isFlexibleElem (hlam0 : lam ≠ 0) :
    ¬ IsFlexibleElem (ex2_a : Example22ii F lam del) :=
  ex2Fam_not_isFlexibleElem hlam0

/-- In `Example22ii F lam del` (`z^2 = 0`), `b = a + c + x + y + z` satisfies `b * b = b - c`. -/
theorem ex2_b_mul_self (hsum : lam + del = 1) :
    (ex2_b : Example22ii F lam del) * ex2_b = ex2_b - ex2_c := by
  rw [ex2Fam_b_mul_self hsum]
  ext i; fin_cases i <;> simp [cons5_2', cons5_3', cons5_4']

/-- In `Example22ii F lam del` (`z^2 = 0`), `b = a + c + x + y + z` is NOT an idempotent. -/
theorem ex2_b_not_idempotent (hsum : lam + del = 1) :
    ¬ IsIdempotentElem (ex2_b : Example22ii F lam del) := by
  intro hidem
  change (ex2_b : Example22ii F lam del) * ex2_b = ex2_b at hidem
  rw [ex2_b_mul_self hsum] at hidem
  have h1 := congrArg (· 1) hidem
  simp at h1

/-- Repaired 5-dimensional algebra of Example 2.2(ii) (`z^2 = c`, `eps = 1`). -/
abbrev Example22iiRepaired (F : Type*) [One F] (lam del : F) : Type _ :=
  Example22iiFamily F lam del 1

/-- Basis vector `a` in `Example22iiRepaired F lam del`. -/
abbrev ex2r_a {F : Type*} [Zero F] [One F] {lam del : F} :
    Example22iiRepaired F lam del := ex2Fam_a

/-- Basis vector `c` in `Example22iiRepaired F lam del`. -/
abbrev ex2r_c {F : Type*} [Zero F] [One F] {lam del : F} :
    Example22iiRepaired F lam del := ex2Fam_c

/-- Basis vector `x` in `Example22iiRepaired F lam del`. -/
abbrev ex2r_x {F : Type*} [Zero F] [One F] {lam del : F} :
    Example22iiRepaired F lam del := ex2Fam_x

/-- Basis vector `y` in `Example22iiRepaired F lam del`. -/
abbrev ex2r_y {F : Type*} [Zero F] [One F] {lam del : F} :
    Example22iiRepaired F lam del := ex2Fam_y

/-- Basis vector `z` in `Example22iiRepaired F lam del`. -/
abbrev ex2r_z {F : Type*} [Zero F] [One F] {lam del : F} :
    Example22iiRepaired F lam del := ex2Fam_z

/-- Second axis `b = a + c + x + y + z` in `Example22iiRepaired F lam del`. -/
abbrev ex2r_b {F : Type*} [One F] {lam del : F} :
    Example22iiRepaired F lam del := ex2Fam_b

/-- `ex2r_a` is a primitive axis of type `(lam, del)` in `Example22iiRepaired F lam del`. -/
theorem ex2r_isPrimitiveAxisOfType (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hdel0 : del ≠ 0) (hdel1 : del ≠ 1) :
    IsPrimitiveAxisOfType F (ex2r_a : Example22iiRepaired F lam del) lam del :=
  ex2Fam_isPrimitiveAxisOfType hlam0 hlam1 hdel0 hdel1

/-- Simultaneous eigenspaces of `ex2r_a` in `Example22iiRepaired F lam del`. -/
theorem ex2r_eigenspaces₂ (hlam0 : lam ≠ 0) (hlam1 : lam ≠ 1)
    (hdel0 : del ≠ 0) (hdel1 : del ≠ 1) :
    eigenspace₂ F (ex2r_a : Example22iiRepaired F lam del) 1 1 = Submodule.span F {ex2r_a} ∧
    eigenspace₂ F (ex2r_a : Example22iiRepaired F lam del) 0 0 = Submodule.span F {ex2r_c} ∧
    eigenspace₂ F (ex2r_a : Example22iiRepaired F lam del) lam 0 = Submodule.span F {ex2r_x} ∧
    eigenspace₂ F (ex2r_a : Example22iiRepaired F lam del) 0 del = Submodule.span F {ex2r_y} ∧
    eigenspace₂ F (ex2r_a : Example22iiRepaired F lam del) lam del = Submodule.span F {ex2r_z} :=
  ex2Fam_eigenspaces₂ hlam0 hlam1 hdel0 hdel1

/-- `ex2r_a` is not of Jordan type `(lam, del)` in `Example22iiRepaired F lam del`. -/
theorem ex2r_not_isJordanTypeAxis :
    ¬ IsJordanTypeAxis F (ex2r_a : Example22iiRepaired F lam del) lam del :=
  ex2Fam_not_isJordanTypeAxis

/-- `ex2r_a` fails right flexibility `(x * a) * x = x * (a * x)` in
`Example22iiRepaired F lam del`. -/
theorem ex2r_not_flexible_right (hlam0 : lam ≠ 0) :
    ¬ ∀ x : Example22iiRepaired F lam del, (x * ex2r_a) * x = x * (ex2r_a * x) :=
  ex2Fam_not_flexible_right hlam0

/-- `Example22iiRepaired F lam del` is not flexible when `lam ≠ 0`. -/
theorem ex2r_not_isFlexible (hlam0 : lam ≠ 0) :
    ¬ IsFlexible (Example22iiRepaired F lam del) :=
  ex2Fam_not_isFlexible hlam0

/-- `ex2r_a` is not flexible in the sense of `IsFlexibleElem` in
`Example22iiRepaired F lam del`. -/
theorem ex2r_not_isFlexibleElem (hlam0 : lam ≠ 0) :
    ¬ IsFlexibleElem (ex2r_a : Example22iiRepaired F lam del) :=
  ex2Fam_not_isFlexibleElem hlam0

/-- In `Example22iiRepaired F lam del` (`z^2 = c`), `b = a + c + x + y + z` is idempotent
(`b * b = b`) whenever `lam + del = 1`. -/
theorem ex2r_b_idempotent (hsum : lam + del = 1) :
    IsIdempotentElem (ex2r_b : Example22iiRepaired F lam del) := by
  change (ex2r_b : Example22iiRepaired F lam del) * ex2r_b = ex2r_b
  rw [ex2Fam_b_mul_self hsum]
  ext i; fin_cases i <;> simp [cons5_2', cons5_3', cons5_4']

/-- Coordinate formula for `a * b` in `Example22iiRepaired F lam del`. -/
theorem ex2r_a_mul_b :
    ((ex2r_a : Example22iiRepaired F lam del) * ex2r_b).toFun = ![1, 0, lam, 0, lam] := by
  ext i; fin_cases i <;>
    simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4']

/-- Coordinate formula for `b * a` in `Example22iiRepaired F lam del`. -/
theorem ex2r_b_mul_a :
    ((ex2r_b : Example22iiRepaired F lam del) * ex2r_a).toFun = ![1, 0, 0, del, del] := by
  ext i; fin_cases i <;>
    simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4']

/-- Coordinate formula for `(a * b) * a` in `Example22iiRepaired F lam del`. -/
theorem ex2r_a_mul_b_mul_a :
    (((ex2r_a : Example22iiRepaired F lam del) * ex2r_b) * ex2r_a).toFun =
      ![1, 0, 0, 0, lam * del] := by
  ext i; fin_cases i <;>
    simp [Example22iiFamily.mul_apply, cons5_2', cons5_3', cons5_4'];
    ring

/-- The 5-element tuple `(a, b, a * b, b * a, (a * b) * a)` in `Example22iiRepaired F lam del`. -/
def ex2r_genTuple : Fin 5 → Example22iiRepaired F lam del :=
  ![ex2r_a, ex2r_b, ex2r_a * ex2r_b, ex2r_b * ex2r_a, (ex2r_a * ex2r_b) * ex2r_a]

/-- `{a, b, a * b, b * a, (a * b) * a}` is linearly independent over `F` for all
`lam ≠ 0` and `del ≠ 0`. -/
theorem ex2r_gen_linearIndependent (hlam0 : lam ≠ 0) (hdel0 : del ≠ 0) :
    LinearIndependent F (ex2r_genTuple : Fin 5 → Example22iiRepaired F lam del) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let v : Fin 5 → Example22iiRepaired F lam del := ex2r_genTuple
  have hcoord : ∀ i : Fin 5, (∑ k : Fin 5, g k • v k) i = 0 := fun i ↦ congrArg (· i) hg
  have h1 : g 1 = 0 := by
    simpa [v, Fin.sum_univ_five, ex2r_genTuple, ex2r_a_mul_b, ex2r_b_mul_a, ex2r_a_mul_b_mul_a,
      cons5_2', cons5_3', cons5_4'] using hcoord 1
  have h2 : g 2 = 0 := by
    have := hcoord 2
    simp [v, Fin.sum_univ_five, ex2r_genTuple, ex2r_a_mul_b, ex2r_b_mul_a, ex2r_a_mul_b_mul_a,
      cons5_2', cons5_3', cons5_4', h1] at this
    exact this.resolve_right hlam0
  have h3 : g 3 = 0 := by
    have := hcoord 3
    simp [v, Fin.sum_univ_five, ex2r_genTuple, ex2r_a_mul_b, ex2r_b_mul_a, ex2r_a_mul_b_mul_a,
      cons5_2', cons5_3', cons5_4', h1] at this
    exact this.resolve_right hdel0
  have h4 : g 4 = 0 := by
    have := hcoord 4
    simp [v, Fin.sum_univ_five, ex2r_genTuple, ex2r_a_mul_b_mul_a,
      cons5_2', cons5_3', cons5_4', h1, h2, h3] at this
    exact this.resolve_right (not_or.mpr ⟨hlam0, hdel0⟩)
  have h0 : g 0 = 0 := by
    simpa [v, Fin.sum_univ_five, ex2r_genTuple, cons5_2', cons5_3', cons5_4',
      h1, h2, h3, h4] using hcoord 0
  intro k; fin_cases k <;> assumption

/-- `{a, b, a * b, b * a, (a * b) * a}` spans the entire 5-dimensional algebra
`Example22iiRepaired F lam del` whenever `lam ≠ 0` and `del ≠ 0`. -/
theorem ex2r_gen_span_top (hlam0 : lam ≠ 0) (hdel0 : del ≠ 0) :
    Submodule.span F (Set.range (ex2r_genTuple : Fin 5 → Example22iiRepaired F lam del)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  let c1 : F := u 1
  let c2 : F := lam⁻¹ * (u 2 - u 1)
  let c3 : F := del⁻¹ * (u 3 - u 1)
  let c4 : F := (lam * del)⁻¹ * (u 4 - u 1 - (u 2 - u 1) - (u 3 - u 1))
  let c0 : F := u 0 - c1 - c2 - c3 - c4
  have hu : u = c0 • ex2r_genTuple 0 + c1 • ex2r_genTuple 1 + c2 • ex2r_genTuple 2 +
      c3 • ex2r_genTuple 3 + c4 • ex2r_genTuple 4 := by
    ext i
    fin_cases i
    · simp [c0, ex2r_genTuple, ex2r_a_mul_b, ex2r_b_mul_a, ex2r_a_mul_b_mul_a,
        cons5_2', cons5_3', cons5_4']; ring
    · simp [c1, ex2r_genTuple, ex2r_a_mul_b, ex2r_b_mul_a, ex2r_a_mul_b_mul_a,
        cons5_2', cons5_3', cons5_4']
    · simp only [Example22iiFamily.add_apply, Example22iiFamily.smul_apply, smul_eq_mul,
        ex2r_genTuple, ex2r_a_mul_b, ex2r_b_mul_a, ex2r_a_mul_b_mul_a,
        cons5_2', cons5_3', cons5_4']
      dsimp only [c1, c2]
      calc u 2 = u 1 + (lam * lam⁻¹) * (u 2 - u 1) := by
              rw [mul_inv_cancel₀ hlam0, one_mul]; ring
        _ = c0 * 0 + u 1 * 1 + (lam⁻¹ * (u 2 - u 1)) * lam + c3 * 0 + c4 * 0 := by ring
    · simp only [Example22iiFamily.add_apply, Example22iiFamily.smul_apply, smul_eq_mul,
        ex2r_genTuple, ex2r_a_mul_b, ex2r_b_mul_a, ex2r_a_mul_b_mul_a,
        cons5_2', cons5_3', cons5_4']
      dsimp only [c1, c3]
      calc u 3 = u 1 + (del * del⁻¹) * (u 3 - u 1) := by
              rw [mul_inv_cancel₀ hdel0, one_mul]; ring
        _ = c0 * 0 + u 1 * 1 + c2 * 0 + (del⁻¹ * (u 3 - u 1)) * del + c4 * 0 := by ring
    · simp only [Example22iiFamily.add_apply, Example22iiFamily.smul_apply, smul_eq_mul,
        ex2r_genTuple, ex2r_a_mul_b, ex2r_b_mul_a, ex2r_a_mul_b_mul_a,
        cons5_2', cons5_3', cons5_4']
      dsimp only [c1, c2, c3, c4]
      have hlam_inv : lam⁻¹ * (u 2 - u 1) * lam = u 2 - u 1 := by
        calc lam⁻¹ * (u 2 - u 1) * lam = (lam * lam⁻¹) * (u 2 - u 1) := by ring
          _ = u 2 - u 1 := by rw [mul_inv_cancel₀ hlam0, one_mul]
      have hdel_inv : del⁻¹ * (u 3 - u 1) * del = u 3 - u 1 := by
        calc del⁻¹ * (u 3 - u 1) * del = (del * del⁻¹) * (u 3 - u 1) := by ring
          _ = u 3 - u 1 := by rw [mul_inv_cancel₀ hdel0, one_mul]
      have hld_inv :
          (lam * del)⁻¹ * (u 4 - u 1 - (u 2 - u 1) - (u 3 - u 1)) * (lam * del) =
            u 4 - u 1 - (u 2 - u 1) - (u 3 - u 1) := by
        calc (lam * del)⁻¹ * (u 4 - u 1 - (u 2 - u 1) - (u 3 - u 1)) * (lam * del) =
              ((lam * del) * (lam * del)⁻¹) * (u 4 - u 1 - (u 2 - u 1) - (u 3 - u 1)) := by ring
          _ = u 4 - u 1 - (u 2 - u 1) - (u 3 - u 1) := by
              rw [mul_inv_cancel₀ (mul_ne_zero hlam0 hdel0), one_mul]
      calc u 4 = u 1 + (u 2 - u 1) + (u 3 - u 1) +
              (u 4 - u 1 - (u 2 - u 1) - (u 3 - u 1)) := by ring
        _ = c0 * 0 + u 1 * 1 + lam⁻¹ * (u 2 - u 1) * lam +
              del⁻¹ * (u 3 - u 1) * del +
              (lam * del)⁻¹ * (u 4 - u 1 - (u 2 - u 1) - (u 3 - u 1)) * (lam * del) := by
            rw [hlam_inv, hdel_inv, hld_inv]; ring
  rw [hu]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨4, rfl⟩)

end Example22iiFamilyProperties
end Example22ii
end Papers.arxiv_2109_00941
end

