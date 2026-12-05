module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan G. Murray, "More Counterexamples to
   the Unit Conjecture for Group Rings", arXiv:2106.02147v1, https://arxiv.org/abs/2106.02147.
   Original paper copyright (c) 2021 Alan G. Murray, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2106_02147.GroupP

import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Group Ring Decomposition of `R[P]` and Gardam's Reduction

This module formalizes Kaplansky's unit conjecture, the three-variable Laurent polynomial ring
$R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$, its variable-inversion automorphisms $f_x, f_y, f_z,
f_{yz}, f_{xz}, f_{xy}$, the direct-sum decomposition
$$R[P] \cong R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]^4$$
along the four cosets $\{1, a, b, ab\}$, the injective $4 \times 4$ matrix representation proving
Dedekind-finiteness of $R[P]$ over any commutative ring $R$, and Gardam's two-equation reduction
for units of $R[P]$ (`arXiv:2106.02147v1`, Section 1).

## Main declarations

- `Papers.arxiv_2106_02147.IsTrivialUnit`, `Papers.arxiv_2106_02147.UnitConjecture`,
  `Papers.arxiv_2106_02147.GlobalUnitConjecture`: formal statement of Kaplansky's unit
  conjecture for group rings.
- `Papers.arxiv_2106_02147.LaurentPoly3`, `Papers.arxiv_2106_02147.lx`,
  `Papers.arxiv_2106_02147.ly`, `Papers.arxiv_2106_02147.lz`,
  `Papers.arxiv_2106_02147.lxInv`, `Papers.arxiv_2106_02147.lyInv`,
  `Papers.arxiv_2106_02147.lzInv`, `Papers.arxiv_2106_02147.lzPow`: three-variable Laurent
  polynomial ring $R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$ and its monomial generators.
- `Papers.arxiv_2106_02147.invX`, `Papers.arxiv_2106_02147.invY`,
  `Papers.arxiv_2106_02147.invZ`, `Papers.arxiv_2106_02147.invYZ`,
  `Papers.arxiv_2106_02147.invXZ`, `Papers.arxiv_2106_02147.invXY`: variable-inversion
  ring automorphisms of `LaurentPoly3 R`.
- `Papers.arxiv_2106_02147.single_a_mul_embed3`,
  `Papers.arxiv_2106_02147.single_b_mul_embed3`,
  `Papers.arxiv_2106_02147.single_ab_mul_embed3`: commutation laws $af = f_{yz}a$,
  $bf = f_{xz}b$, and $abf = f_{xy}ab$ in $R[P]$.
- `Papers.arxiv_2106_02147.quadElem`, `Papers.arxiv_2106_02147.quadEquiv`,
  `Papers.arxiv_2106_02147.quadElem_mul`, `Papers.arxiv_2106_02147.not_isTrivialUnit_quadElem`:
  four-coset decomposition $p + qa + rb + sab$ of $R[P]$, multiplication formula, and
  non-triviality criterion.
- `Papers.arxiv_2106_02147.toMatrix4`,
  `Papers.arxiv_2106_02147.instIsDedekindFiniteMonoidAlgebraP`: injective matrix representation
  and Dedekind-finiteness of $R[P]$ over any commutative ring $R$.
- `Papers.arxiv_2106_02147.quadElem_mul_eq_one_iff`,
  `Papers.arxiv_2106_02147.gardam_selection_four_eqs_iff`,
  `Papers.arxiv_2106_02147.gardam_selection_mul_eq_one_iff`,
  `Papers.arxiv_2106_02147.isUnit_quadElem_of_gardam_eqs`,
  `Papers.arxiv_2106_02147.qr_mul_lzInv_gardam`,
  `Papers.arxiv_2106_02147.qr_swap_xy_gardam`: four-equation characterization, Gardam's
  selection and two-equation reduction for units of $R[P]$, and `(q, r)` symmetry lemmas.

## Source correspondence

- `main.tex`, Section 1 (lines 26–33): Kaplansky's unit conjecture.
- `main.tex`, Section 1 (lines 38–76): variable inversions,
  decomposition $p + qa + rb + sab$, four-equation inverse system, and Gardam's selection
  reducing the system to two equations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_02147

/-! ### Kaplansky's unit conjecture -/

/-- A unit `u` in a group ring `R[G]` is *trivial* if `u = r • g` for some `g ∈ G` and
`r ∈ Rˣ`. -/
@[expose] def IsTrivialUnit {R G : Type*} [Ring R] (u : MonoidAlgebra R G) : Prop :=
  ∃ (g : G) (r : R), IsUnit r ∧ u = MonoidAlgebra.single g r

/-- Unfolding equation for `IsTrivialUnit`. -/
theorem isTrivialUnit_def {R G : Type*} [Ring R] (u : MonoidAlgebra R G) :
    IsTrivialUnit u ↔ ∃ (g : G) (r : R), IsUnit r ∧ u = MonoidAlgebra.single g r :=
  Iff.rfl

/-- Over a field `K`, trivial units in `K[G]` are nonzero scalar multiples of group elements. -/
@[simp, grind =] theorem isTrivialUnit_field_iff {K G : Type*} [Field K]
    (u : MonoidAlgebra K G) :
    IsTrivialUnit u ↔ ∃ (g : G) (c : K), c ≠ 0 ∧ u = MonoidAlgebra.single g c := by
  simp [isTrivialUnit_def, isUnit_iff_ne_zero]

/-- Kaplansky's unit conjecture for a ring `K` and group `G`: every unit of `K[G]` is trivial. -/
@[expose] def UnitConjecture (K G : Type*) [Ring K] [Group G] : Prop :=
  ∀ u : MonoidAlgebra K G, IsUnit u → IsTrivialUnit u

/-- Unfolding equation for `UnitConjecture`. -/
theorem unitConjecture_def (K G : Type*) [Ring K] [Group G] :
    UnitConjecture K G ↔ ∀ u : MonoidAlgebra K G, IsUnit u → IsTrivialUnit u :=
  Iff.rfl

universe u v in
/-- Global form of Kaplansky's unit conjecture across all fields `K` and torsion-free groups
`G`. -/
@[expose] def GlobalUnitConjecture : Prop :=
  ∀ (K : Type u) [Field K] (G : Type v) [Group G] [IsMulTorsionFree G], UnitConjecture K G

universe u v in
/-- Unfolding equation for `GlobalUnitConjecture`. -/
theorem globalUnitConjecture_def :
    GlobalUnitConjecture.{u, v} ↔
      ∀ (K : Type u) [Field K] (G : Type v) [Group G] [IsMulTorsionFree G], UnitConjecture K G :=
  Iff.rfl

/-! ### Three-variable Laurent polynomial ring `R[x^{±1}, y^{±1}, z^{±1}]` -/

/-- Three-variable Laurent polynomial ring $R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$. -/
abbrev LaurentPoly3 (R : Type*) [Semiring R] : Type _ :=
  MonoidAlgebra R (Multiplicative (ℤ × ℤ × ℤ))

/-- Monomial $r x^i y^j z^k$ in `LaurentPoly3 R`. -/
@[expose] noncomputable def monom3 {R : Type*} [Semiring R] (i j k : ℤ) (r : R) :
    LaurentPoly3 R :=
  MonoidAlgebra.single (Multiplicative.ofAdd (i, j, k)) r

/-- Unfolding equation for `monom3`. -/
theorem monom3_def {R : Type*} [Semiring R] (i j k : ℤ) (r : R) :
    monom3 i j k r = MonoidAlgebra.single (Multiplicative.ofAdd (i, j, k)) r :=
  rfl

@[simp, grind =] theorem monom3_zero {R : Type*} [Semiring R] (i j k : ℤ) :
    monom3 i j k (0 : R) = 0 := by
  simp [monom3_def]

theorem monom3_add {R : Type*} [Semiring R] (i j k : ℤ) (r₁ r₂ : R) :
    monom3 i j k r₁ + monom3 i j k r₂ = monom3 i j k (r₁ + r₂) := by
  simp [monom3_def, MonoidAlgebra.single_add]

@[simp, grind =] theorem monom3_mul {R : Type*} [Semiring R] (i₁ j₁ k₁ i₂ j₂ k₂ : ℤ)
    (r₁ r₂ : R) :
    monom3 i₁ j₁ k₁ r₁ * monom3 i₂ j₂ k₂ r₂ =
      monom3 (i₁ + i₂) (j₁ + j₂) (k₁ + k₂) (r₁ * r₂) := by
  simp only [monom3_def, MonoidAlgebra.single_mul_single, ← ofAdd_add]
  rfl

theorem one_eq_monom3 {R : Type*} [Semiring R] :
    (1 : LaurentPoly3 R) = monom3 0 0 0 1 := by
  simp only [monom3_def, MonoidAlgebra.one_def, ← ofAdd_zero]
  rfl

/-- Generator `x` in `LaurentPoly3 R`. -/
@[expose] noncomputable def lx {R : Type*} [Semiring R] : LaurentPoly3 R :=
  monom3 1 0 0 1

/-- Generator `y` in `LaurentPoly3 R`. -/
@[expose] noncomputable def ly {R : Type*} [Semiring R] : LaurentPoly3 R :=
  monom3 0 1 0 1

/-- Generator `z` in `LaurentPoly3 R`. -/
@[expose] noncomputable def lz {R : Type*} [Semiring R] : LaurentPoly3 R :=
  monom3 0 0 1 1

/-- Inverse generator `x⁻¹` in `LaurentPoly3 R`. -/
@[expose] noncomputable def lxInv {R : Type*} [Semiring R] : LaurentPoly3 R :=
  monom3 (-1) 0 0 1

/-- Inverse generator `y⁻¹` in `LaurentPoly3 R`. -/
@[expose] noncomputable def lyInv {R : Type*} [Semiring R] : LaurentPoly3 R :=
  monom3 0 (-1) 0 1

/-- Inverse generator `z⁻¹` in `LaurentPoly3 R`. -/
@[expose] noncomputable def lzInv {R : Type*} [Semiring R] : LaurentPoly3 R :=
  monom3 0 0 (-1) 1

/-- Integer power `z^k` in `LaurentPoly3 R`. -/
@[expose] noncomputable def lzPow {R : Type*} [Semiring R] (k : ℤ) : LaurentPoly3 R :=
  monom3 0 0 k 1

theorem lx_def {R : Type*} [Semiring R] : (lx : LaurentPoly3 R) = monom3 1 0 0 1 := rfl
theorem ly_def {R : Type*} [Semiring R] : (ly : LaurentPoly3 R) = monom3 0 1 0 1 := rfl
theorem lz_def {R : Type*} [Semiring R] : (lz : LaurentPoly3 R) = monom3 0 0 1 1 := rfl
theorem lxInv_def {R : Type*} [Semiring R] : (lxInv : LaurentPoly3 R) = monom3 (-1) 0 0 1 := rfl
theorem lyInv_def {R : Type*} [Semiring R] : (lyInv : LaurentPoly3 R) = monom3 0 (-1) 0 1 := rfl
theorem lzInv_def {R : Type*} [Semiring R] : (lzInv : LaurentPoly3 R) = monom3 0 0 (-1) 1 := rfl
theorem lzPow_def {R : Type*} [Semiring R] (k : ℤ) :
    (lzPow k : LaurentPoly3 R) = monom3 0 0 k 1 := rfl

@[simp, grind =] theorem lx_mul_lxInv {R : Type*} [Semiring R] :
    (lx : LaurentPoly3 R) * lxInv = 1 := by
  simp [lx_def, lxInv_def, one_eq_monom3]

@[simp, grind =] theorem lxInv_mul_lx {R : Type*} [Semiring R] :
    (lxInv : LaurentPoly3 R) * lx = 1 := by
  simp [lx_def, lxInv_def, one_eq_monom3]

@[simp, grind =] theorem ly_mul_lyInv {R : Type*} [Semiring R] :
    (ly : LaurentPoly3 R) * lyInv = 1 := by
  simp [ly_def, lyInv_def, one_eq_monom3]

@[simp, grind =] theorem lyInv_mul_ly {R : Type*} [Semiring R] :
    (lyInv : LaurentPoly3 R) * ly = 1 := by
  simp [ly_def, lyInv_def, one_eq_monom3]

@[simp, grind =] theorem lz_mul_lzInv {R : Type*} [Semiring R] :
    (lz : LaurentPoly3 R) * lzInv = 1 := by
  simp [lz_def, lzInv_def, one_eq_monom3]

@[simp, grind =] theorem lzInv_mul_lz {R : Type*} [Semiring R] :
    (lzInv : LaurentPoly3 R) * lz = 1 := by
  simp [lz_def, lzInv_def, one_eq_monom3]

@[simp, grind =] theorem lzPow_zero {R : Type*} [Semiring R] :
    (lzPow 0 : LaurentPoly3 R) = 1 := by
  simp [lzPow_def, one_eq_monom3]

@[simp, grind =] theorem lzPow_one {R : Type*} [Semiring R] :
    (lzPow 1 : LaurentPoly3 R) = lz := rfl

@[simp, grind =] theorem lzPow_neg_one {R : Type*} [Semiring R] :
    (lzPow (-1) : LaurentPoly3 R) = lzInv := rfl

@[simp, grind =] theorem lzPow_add {R : Type*} [Semiring R] (k₁ k₂ : ℤ) :
    (lzPow k₁ : LaurentPoly3 R) * lzPow k₂ = lzPow (k₁ + k₂) := by
  simp [lzPow_def]

/-- `x` as a unit in `LaurentPoly3 R`. -/
@[expose] noncomputable def lxUnit {R : Type*} [Semiring R] : (LaurentPoly3 R)ˣ :=
  ⟨lx, lxInv, lx_mul_lxInv, lxInv_mul_lx⟩

/-- `y` as a unit in `LaurentPoly3 R`. -/
@[expose] noncomputable def lyUnit {R : Type*} [Semiring R] : (LaurentPoly3 R)ˣ :=
  ⟨ly, lyInv, ly_mul_lyInv, lyInv_mul_ly⟩

/-- `z` as a unit in `LaurentPoly3 R`. -/
@[expose] noncomputable def lzUnit {R : Type*} [Semiring R] : (LaurentPoly3 R)ˣ :=
  ⟨lz, lzInv, lz_mul_lzInv, lzInv_mul_lz⟩

@[simp, grind =] theorem coe_lxUnit {R : Type*} [Semiring R] :
    ((lxUnit : (LaurentPoly3 R)ˣ) : LaurentPoly3 R) = lx := rfl

@[simp, grind =] theorem coe_inv_lxUnit {R : Type*} [Semiring R] :
    (((lxUnit⁻¹ : (LaurentPoly3 R)ˣ)) : LaurentPoly3 R) = lxInv := rfl

@[simp, grind =] theorem coe_lyUnit {R : Type*} [Semiring R] :
    ((lyUnit : (LaurentPoly3 R)ˣ) : LaurentPoly3 R) = ly := rfl

@[simp, grind =] theorem coe_inv_lyUnit {R : Type*} [Semiring R] :
    (((lyUnit⁻¹ : (LaurentPoly3 R)ˣ)) : LaurentPoly3 R) = lyInv := rfl

@[simp, grind =] theorem coe_lzUnit {R : Type*} [Semiring R] :
    ((lzUnit : (LaurentPoly3 R)ˣ) : LaurentPoly3 R) = lz := rfl

@[simp, grind =] theorem coe_inv_lzUnit {R : Type*} [Semiring R] :
    (((lzUnit⁻¹ : (LaurentPoly3 R)ˣ)) : LaurentPoly3 R) = lzInv := rfl

/-! ### Variable-inversion automorphisms -/

/-- Coordinate-wise sign homomorphism on `ℤ × ℤ × ℤ`. -/
@[expose] def signMonoidHom (sx sy sz : ℤ) :
    Multiplicative (ℤ × ℤ × ℤ) →* Multiplicative (ℤ × ℤ × ℤ) where
  toFun m :=
    let p := Multiplicative.toAdd m
    Multiplicative.ofAdd (sx * p.1, sy * p.2.1, sz * p.2.2)
  map_one' := by simp [toAdd_one]
  map_mul' m₁ m₂ := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, mul_add, ← ofAdd_add]
    rfl

@[simp] theorem signMonoidHom_apply (sx sy sz i j k : ℤ) :
    signMonoidHom sx sy sz (Multiplicative.ofAdd (i, j, k)) =
      Multiplicative.ofAdd (sx * i, sy * j, sz * k) :=
  rfl

/-- Variable inversion $f(x, y, z) \mapsto f(x^{-1}, y, z)$. -/
@[expose] noncomputable def invX (R : Type*) [Semiring R] : LaurentPoly3 R →+* LaurentPoly3 R :=
  MonoidAlgebra.mapDomainRingHom R (signMonoidHom (-1) 1 1)

/-- Variable inversion $f(x, y, z) \mapsto f(x, y^{-1}, z)$. -/
@[expose] noncomputable def invY (R : Type*) [Semiring R] : LaurentPoly3 R →+* LaurentPoly3 R :=
  MonoidAlgebra.mapDomainRingHom R (signMonoidHom 1 (-1) 1)

/-- Variable inversion $f(x, y, z) \mapsto f(x, y, z^{-1})$. -/
@[expose] noncomputable def invZ (R : Type*) [Semiring R] : LaurentPoly3 R →+* LaurentPoly3 R :=
  MonoidAlgebra.mapDomainRingHom R (signMonoidHom 1 1 (-1))

/-- Variable inversion $f(x, y, z) \mapsto f(x, y^{-1}, z^{-1})$. -/
@[expose] noncomputable def invYZ (R : Type*) [Semiring R] : LaurentPoly3 R →+* LaurentPoly3 R :=
  MonoidAlgebra.mapDomainRingHom R (signMonoidHom 1 (-1) (-1))

/-- Variable inversion $f(x, y, z) \mapsto f(x^{-1}, y, z^{-1})$. -/
@[expose] noncomputable def invXZ (R : Type*) [Semiring R] : LaurentPoly3 R →+* LaurentPoly3 R :=
  MonoidAlgebra.mapDomainRingHom R (signMonoidHom (-1) 1 (-1))

/-- Variable inversion $f(x, y, z) \mapsto f(x^{-1}, y^{-1}, z)$. -/
@[expose] noncomputable def invXY (R : Type*) [Semiring R] : LaurentPoly3 R →+* LaurentPoly3 R :=
  MonoidAlgebra.mapDomainRingHom R (signMonoidHom (-1) (-1) 1)

@[simp, grind =] theorem invX_monom3 {R : Type*} [Semiring R] (i j k : ℤ) (r : R) :
    invX R (monom3 i j k r) = monom3 (-i) j k r := by
  rw [invX, monom3_def, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    signMonoidHom_apply]
  simp [monom3_def]

@[simp, grind =] theorem invY_monom3 {R : Type*} [Semiring R] (i j k : ℤ) (r : R) :
    invY R (monom3 i j k r) = monom3 i (-j) k r := by
  rw [invY, monom3_def, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    signMonoidHom_apply]
  simp [monom3_def]

@[simp, grind =] theorem invZ_monom3 {R : Type*} [Semiring R] (i j k : ℤ) (r : R) :
    invZ R (monom3 i j k r) = monom3 i j (-k) r := by
  rw [invZ, monom3_def, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    signMonoidHom_apply]
  simp [monom3_def]

@[simp, grind =] theorem invYZ_monom3 {R : Type*} [Semiring R] (i j k : ℤ) (r : R) :
    invYZ R (monom3 i j k r) = monom3 i (-j) (-k) r := by
  rw [invYZ, monom3_def, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    signMonoidHom_apply]
  simp [monom3_def]

@[simp, grind =] theorem invXZ_monom3 {R : Type*} [Semiring R] (i j k : ℤ) (r : R) :
    invXZ R (monom3 i j k r) = monom3 (-i) j (-k) r := by
  rw [invXZ, monom3_def, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    signMonoidHom_apply]
  simp [monom3_def]

@[simp, grind =] theorem invXY_monom3 {R : Type*} [Semiring R] (i j k : ℤ) (r : R) :
    invXY R (monom3 i j k r) = monom3 (-i) (-j) k r := by
  rw [invXY, monom3_def, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
    signMonoidHom_apply]
  simp [monom3_def]

@[simp] theorem invX_lx {R : Type*} [Semiring R] : invX R lx = lxInv := by
  simp [lx_def, lxInv_def]
@[simp] theorem invX_ly {R : Type*} [Semiring R] : invX R ly = ly := by
  simp [ly_def]
@[simp] theorem invX_lz {R : Type*} [Semiring R] : invX R lz = lz := by
  simp [lz_def]
@[simp] theorem invX_lxInv {R : Type*} [Semiring R] : invX R lxInv = lx := by
  simp [lx_def, lxInv_def]
@[simp] theorem invX_lyInv {R : Type*} [Semiring R] : invX R lyInv = lyInv := by
  simp [lyInv_def]
@[simp] theorem invX_lzInv {R : Type*} [Semiring R] : invX R lzInv = lzInv := by
  simp [lzInv_def]

@[simp] theorem invY_lx {R : Type*} [Semiring R] : invY R lx = lx := by
  simp [lx_def]
@[simp] theorem invY_ly {R : Type*} [Semiring R] : invY R ly = lyInv := by
  simp [ly_def, lyInv_def]
@[simp] theorem invY_lz {R : Type*} [Semiring R] : invY R lz = lz := by
  simp [lz_def]
@[simp] theorem invY_lxInv {R : Type*} [Semiring R] : invY R lxInv = lxInv := by
  simp [lxInv_def]
@[simp] theorem invY_lyInv {R : Type*} [Semiring R] : invY R lyInv = ly := by
  simp [ly_def, lyInv_def]
@[simp] theorem invY_lzInv {R : Type*} [Semiring R] : invY R lzInv = lzInv := by
  simp [lzInv_def]

@[simp] theorem invZ_lx {R : Type*} [Semiring R] : invZ R lx = lx := by
  simp [lx_def]
@[simp] theorem invZ_ly {R : Type*} [Semiring R] : invZ R ly = ly := by
  simp [ly_def]
@[simp] theorem invZ_lz {R : Type*} [Semiring R] : invZ R lz = lzInv := by
  simp [lz_def, lzInv_def]
@[simp] theorem invZ_lxInv {R : Type*} [Semiring R] : invZ R lxInv = lxInv := by
  simp [lxInv_def]
@[simp] theorem invZ_lyInv {R : Type*} [Semiring R] : invZ R lyInv = lyInv := by
  simp [lyInv_def]
@[simp] theorem invZ_lzInv {R : Type*} [Semiring R] : invZ R lzInv = lz := by
  simp [lz_def, lzInv_def]
@[simp] theorem invZ_lzPow {R : Type*} [Semiring R] (k : ℤ) :
    invZ R (lzPow k) = lzPow (-k) := by
  simp [lzPow_def]

@[simp] theorem invYZ_lx {R : Type*} [Semiring R] : invYZ R lx = lx := by
  simp [lx_def]
@[simp] theorem invYZ_ly {R : Type*} [Semiring R] : invYZ R ly = lyInv := by
  simp [ly_def, lyInv_def]
@[simp] theorem invYZ_lz {R : Type*} [Semiring R] : invYZ R lz = lzInv := by
  simp [lz_def, lzInv_def]
@[simp] theorem invYZ_lxInv {R : Type*} [Semiring R] : invYZ R lxInv = lxInv := by
  simp [lxInv_def]
@[simp] theorem invYZ_lyInv {R : Type*} [Semiring R] : invYZ R lyInv = ly := by
  simp [ly_def, lyInv_def]
@[simp] theorem invYZ_lzInv {R : Type*} [Semiring R] : invYZ R lzInv = lz := by
  simp [lz_def, lzInv_def]
@[simp] theorem invYZ_lzPow {R : Type*} [Semiring R] (k : ℤ) :
    invYZ R (lzPow k) = lzPow (-k) := by
  simp [lzPow_def]

@[simp] theorem invXZ_lx {R : Type*} [Semiring R] : invXZ R lx = lxInv := by
  simp [lx_def, lxInv_def]
@[simp] theorem invXZ_ly {R : Type*} [Semiring R] : invXZ R ly = ly := by
  simp [ly_def]
@[simp] theorem invXZ_lz {R : Type*} [Semiring R] : invXZ R lz = lzInv := by
  simp [lz_def, lzInv_def]
@[simp] theorem invXZ_lxInv {R : Type*} [Semiring R] : invXZ R lxInv = lx := by
  simp [lx_def, lxInv_def]
@[simp] theorem invXZ_lyInv {R : Type*} [Semiring R] : invXZ R lyInv = lyInv := by
  simp [lyInv_def]
@[simp] theorem invXZ_lzInv {R : Type*} [Semiring R] : invXZ R lzInv = lz := by
  simp [lz_def, lzInv_def]
@[simp] theorem invXZ_lzPow {R : Type*} [Semiring R] (k : ℤ) :
    invXZ R (lzPow k) = lzPow (-k) := by
  simp [lzPow_def]

@[simp] theorem invXY_lx {R : Type*} [Semiring R] : invXY R lx = lxInv := by
  simp [lx_def, lxInv_def]
@[simp] theorem invXY_ly {R : Type*} [Semiring R] : invXY R ly = lyInv := by
  simp [ly_def, lyInv_def]
@[simp] theorem invXY_lz {R : Type*} [Semiring R] : invXY R lz = lz := by
  simp [lz_def]
@[simp] theorem invXY_lxInv {R : Type*} [Semiring R] : invXY R lxInv = lx := by
  simp [lx_def, lxInv_def]
@[simp] theorem invXY_lyInv {R : Type*} [Semiring R] : invXY R lyInv = ly := by
  simp [ly_def, lyInv_def]
@[simp] theorem invXY_lzInv {R : Type*} [Semiring R] : invXY R lzInv = lzInv := by
  simp [lzInv_def]
@[simp] theorem invXY_lzPow {R : Type*} [Semiring R] (k : ℤ) :
    invXY R (lzPow k) = lzPow k := by
  simp [lzPow_def]

theorem invXZ_eq_invYZ_invXY {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invXZ R f = invYZ R (invXY R f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invXZ R (monom3 i j k r) = invYZ R (invXY R (monom3 i j k r))
    simp

theorem invZ_invZ {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invZ R (invZ R f) = f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invZ R (invZ R (monom3 i j k r)) = monom3 i j k r
    simp

theorem invYZ_invZ {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invYZ R (invZ R f) = invY R f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invYZ R (invZ R (monom3 i j k r)) = invY R (monom3 i j k r)
    simp

theorem invY_invY {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invY R (invY R f) = f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m c =>
    rcases m with ⟨i, j, k⟩
    change invY R (invY R (monom3 i j k c)) = monom3 i j k c
    simp

theorem invXY_comm_invX {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invXY R (invX R f) = invX R (invXY R f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invXY R (invX R (monom3 i j k r)) = invX R (invXY R (monom3 i j k r))
    simp

theorem invXY_comm_invY {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invXY R (invY R f) = invY R (invXY R f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invXY R (invY R (monom3 i j k r)) = invY R (invXY R (monom3 i j k r))
    simp

theorem invXY_comm_invZ {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invXY R (invZ R f) = invZ R (invXY R f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invXY R (invZ R (monom3 i j k r)) = invZ R (invXY R (monom3 i j k r))
    simp

theorem invYZ_comm_invX {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invYZ R (invX R f) = invX R (invYZ R f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invYZ R (invX R (monom3 i j k r)) = invX R (invYZ R (monom3 i j k r))
    simp

theorem invYZ_invY {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invYZ R (invY R f) = invZ R f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invYZ R (invY R (monom3 i j k r)) = invZ R (monom3 i j k r)
    simp

theorem invX_invZ {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invX R (invZ R f) = invXZ R f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invX R (invZ R (monom3 i j k r)) = invXZ R (monom3 i j k r)
    simp

theorem invY_invXY {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    invY R (invXY R f) = invX R f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change invY R (invXY R (monom3 i j k r)) = invX R (monom3 i j k r)
    simp

theorem coeff_monom3 {R : Type*} [Semiring R] (i j k i' j' k' : ℤ) (r : R) :
    (monom3 i j k r).coeff (Multiplicative.ofAdd (i', j', k')) =
      if i = i' ∧ j = j' ∧ k = k' then r else 0 := by
  simp only [monom3_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

theorem eq_of_mul_lx_pow {R : Type*} [CommRing R] (k : ℕ) {a b : LaurentPoly3 R}
    (h : (lx : LaurentPoly3 R) ^ k * a = (lx : LaurentPoly3 R) ^ k * b) : a = b :=
  (lxUnit.isUnit.pow k).mul_right_inj.mp h

theorem eq_of_mul_xyz_pow {R : Type*} [CommRing R] (k : ℕ) {a b : LaurentPoly3 R}
    (h : (lx * ly * lz) ^ k * a = (lx * ly * lz) ^ k * b) : a = b :=
  (((lxUnit.isUnit.mul lyUnit.isUnit).mul lzUnit.isUnit).pow k).mul_right_inj.mp h

/-! ### Embedding `LaurentPoly3 R →+* R[P]` and four-coset decomposition -/

/-- Embedding of the abelian subgroup `⟨x, y, z⟩ ≅ ℤ³` into `P`. -/
@[expose] def xyzHom : Multiplicative (ℤ × ℤ × ℤ) →* P where
  toFun m :=
    let p := Multiplicative.toAdd m
    x ^ p.1 * y ^ p.2.1 * z ^ p.2.2
  map_one' := by simp [toAdd_one]
  map_mul' m₁ m₂ := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    exact (xyz_mul_xyz _ _ _ _ _ _).symm

@[simp, grind =] theorem xyzHom_apply (i j k : ℤ) :
    xyzHom (Multiplicative.ofAdd (i, j, k)) = x ^ i * y ^ j * z ^ k :=
  rfl

theorem xyzHom_injective : Function.Injective xyzHom := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
  have hinj := @normalForm_injective ((i₁, j₁, k₁), 0) ((i₂, j₂, k₂), 0) (by
    dsimp only
    rw [cosetRep_zero, mul_one, mul_one]
    exact h)
  exact Prod.mk.inj hinj |>.1

/-- Canonical ring embedding `LaurentPoly3 R →+* MonoidAlgebra R P`. -/
@[expose] noncomputable def embed3 (R : Type*) [Semiring R] :
    LaurentPoly3 R →+* MonoidAlgebra R P :=
  MonoidAlgebra.mapDomainRingHom R xyzHom

@[simp, grind =] theorem embed3_monom3 {R : Type*} [Semiring R] (i j k : ℤ) (r : R) :
    embed3 R (monom3 i j k r) = MonoidAlgebra.single (x ^ i * y ^ j * z ^ k) r := by
  simp [embed3, monom3_def]

@[simp] theorem embed3_lx {R : Type*} [Semiring R] :
    embed3 R lx = MonoidAlgebra.single x 1 := by
  simp [lx_def]

@[simp] theorem embed3_ly {R : Type*} [Semiring R] :
    embed3 R ly = MonoidAlgebra.single y 1 := by
  simp [ly_def]

@[simp] theorem embed3_lz {R : Type*} [Semiring R] :
    embed3 R lz = MonoidAlgebra.single z 1 := by
  simp [lz_def]

@[simp] theorem embed3_lxInv {R : Type*} [Semiring R] :
    embed3 R lxInv = MonoidAlgebra.single x⁻¹ 1 := by
  simp [lxInv_def]

@[simp] theorem embed3_lyInv {R : Type*} [Semiring R] :
    embed3 R lyInv = MonoidAlgebra.single y⁻¹ 1 := by
  simp [lyInv_def]

@[simp] theorem embed3_lzInv {R : Type*} [Semiring R] :
    embed3 R lzInv = MonoidAlgebra.single z⁻¹ 1 := by
  simp [lzInv_def]

theorem embed3_injective {R : Type*} [Semiring R] : Function.Injective (embed3 R) :=
  MonoidAlgebra.mapDomain_injective xyzHom_injective

/-- Commutation law `a * f = f_{yz} * a` in `R[P]`. -/
theorem single_a_mul_embed3 {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    MonoidAlgebra.single a (1 : R) * embed3 R f =
      embed3 R (invYZ R f) * MonoidAlgebra.single a 1 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, mul_add, add_mul, hf, hg]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change MonoidAlgebra.single a (1 : R) * embed3 R (monom3 i j k r) =
      embed3 R (invYZ R (monom3 i j k r)) * MonoidAlgebra.single a 1
    simp only [embed3_monom3, invYZ_monom3, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      a_mul_xyz]

/-- Commutation law `b * f = f_{xz} * b` in `R[P]`. -/
theorem single_b_mul_embed3 {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    MonoidAlgebra.single b (1 : R) * embed3 R f =
      embed3 R (invXZ R f) * MonoidAlgebra.single b 1 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, mul_add, add_mul, hf, hg]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change MonoidAlgebra.single b (1 : R) * embed3 R (monom3 i j k r) =
      embed3 R (invXZ R (monom3 i j k r)) * MonoidAlgebra.single b 1
    simp only [embed3_monom3, invXZ_monom3, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      b_mul_xyz]

/-- Commutation law `(a * b) * f = f_{xy} * (a * b)` in `R[P]`. -/
theorem single_ab_mul_embed3 {R : Type*} [Semiring R] (f : LaurentPoly3 R) :
    MonoidAlgebra.single (a * b) (1 : R) * embed3 R f =
      embed3 R (invXY R f) * MonoidAlgebra.single (a * b) 1 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, mul_add, add_mul, hf, hg]
  | single m r =>
    rcases m with ⟨i, j, k⟩
    change MonoidAlgebra.single (a * b) (1 : R) * embed3 R (monom3 i j k r) =
      embed3 R (invXY R (monom3 i j k r)) * MonoidAlgebra.single (a * b) 1
    simp only [embed3_monom3, invXY_monom3, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      ab_mul_xyz]

private lemma single_a_mul_single_a {R : Type*} [Semiring R] :
    MonoidAlgebra.single a (1 : R) * MonoidAlgebra.single a 1 = embed3 R lx := by
  rw [MonoidAlgebra.single_mul_single, one_mul, ← pow_two, ← x_def, embed3_lx]

private lemma single_a_mul_single_b {R : Type*} [Semiring R] :
    MonoidAlgebra.single a (1 : R) * MonoidAlgebra.single b 1 =
      MonoidAlgebra.single (a * b) 1 := by
  simp [MonoidAlgebra.single_mul_single]

private lemma single_a_mul_single_ab {R : Type*} [Semiring R] :
    MonoidAlgebra.single a (1 : R) * MonoidAlgebra.single (a * b) 1 =
      embed3 R lx * MonoidAlgebra.single b 1 := by
  simp only [MonoidAlgebra.single_mul_single, one_mul, embed3_lx, ← mul_assoc, x_def, pow_two]

private lemma single_b_mul_single_a {R : Type*} [Semiring R] :
    MonoidAlgebra.single b (1 : R) * MonoidAlgebra.single a 1 =
      embed3 R (lxInv * ly * lzInv) * MonoidAlgebra.single (a * b) 1 := by
  simp only [map_mul, embed3_lxInv, embed3_ly, embed3_lzInv, MonoidAlgebra.single_mul_single,
    one_mul, b_mul_a]

private lemma single_b_mul_single_b {R : Type*} [Semiring R] :
    MonoidAlgebra.single b (1 : R) * MonoidAlgebra.single b 1 = embed3 R ly := by
  rw [MonoidAlgebra.single_mul_single, one_mul, ← pow_two, ← y_def, embed3_ly]

private lemma single_b_mul_single_ab {R : Type*} [Semiring R] :
    MonoidAlgebra.single b (1 : R) * MonoidAlgebra.single (a * b) 1 =
      embed3 R (lxInv * lzInv) * MonoidAlgebra.single a 1 := by
  have hb : b * (a * b) = x⁻¹ * z⁻¹ * a := by
    calc b * (a * b) = (b * a) * b := by rw [mul_assoc]
      _ = (x⁻¹ * y * z⁻¹ * (a * b)) * b := by rw [b_mul_a]
      _ = x⁻¹ * y * z⁻¹ * (a * (b * b)) := by group
      _ = x⁻¹ * y * z⁻¹ * (a * y) := by rw [y_def, pow_two]
      _ = x⁻¹ * y * z⁻¹ * (y⁻¹ * a) := by rw [a_mul_y]
      _ = x⁻¹ * (y * (z⁻¹ * y⁻¹)) * a := by group
      _ = x⁻¹ * (y * (y⁻¹ * z⁻¹)) * a := by rw [commute_y_z.symm.inv_left.inv_right.eq]
      _ = x⁻¹ * z⁻¹ * a := by group
  simp only [map_mul, embed3_lxInv, embed3_lzInv, MonoidAlgebra.single_mul_single, one_mul, hb]

private lemma single_ab_mul_single_a {R : Type*} [Semiring R] :
    MonoidAlgebra.single (a * b) (1 : R) * MonoidAlgebra.single a 1 =
      embed3 R (lyInv * lz) * MonoidAlgebra.single b 1 := by
  have hab : (a * b) * a = y⁻¹ * z * b := by
    calc (a * b) * a = a * (b * a) := by rw [mul_assoc]
      _ = a * (x⁻¹ * y * z⁻¹ * (a * b)) := by rw [b_mul_a]
      _ = (a * (x⁻¹ * y * z⁻¹)) * a * b := by group
      _ = ((x⁻¹ * y⁻¹ * z) * a) * a * b := by
        have h := a_mul_xyz (-1) 1 (-1)
        simp only [zpow_neg_one, zpow_one, neg_neg] at h
        rw [h]
      _ = (x⁻¹ * y⁻¹ * z) * (a * a) * b := by group
      _ = (x⁻¹ * y⁻¹ * z) * x * b := by rw [x_def, pow_two]
      _ = (y⁻¹ * z) * (x⁻¹ * x) * b := by
        have h1 : Commute x⁻¹ (y⁻¹ * z) := commute_x_y.inv_left.inv_right.mul_right
          commute_x_z.inv_left
        rw [mul_assoc x⁻¹ y⁻¹ z, h1.eq, mul_assoc (y⁻¹ * z) x⁻¹ x]
      _ = y⁻¹ * z * b := by rw [inv_mul_cancel, mul_one]
  simp only [map_mul, embed3_lyInv, embed3_lz, MonoidAlgebra.single_mul_single, one_mul, hab]

private lemma single_ab_mul_single_b {R : Type*} [Semiring R] :
    MonoidAlgebra.single (a * b) (1 : R) * MonoidAlgebra.single b 1 =
      embed3 R lyInv * MonoidAlgebra.single a 1 := by
  have hab : (a * b) * b = y⁻¹ * a := by
    calc (a * b) * b = a * (b * b) := by rw [mul_assoc]
      _ = a * y := by rw [y_def, pow_two]
      _ = y⁻¹ * a := a_mul_y
  simp only [embed3_lyInv, MonoidAlgebra.single_mul_single, one_mul, hab]

private lemma single_ab_mul_single_ab {R : Type*} [Semiring R] :
    MonoidAlgebra.single (a * b) (1 : R) * MonoidAlgebra.single (a * b) 1 = embed3 R lz := by
  rw [MonoidAlgebra.single_mul_single, one_mul, ← pow_two, ← z_def, embed3_lz]

/-- Element `p + q * a + r * b + s * (a * b)` of `R[P]` with `p, q, r, s ∈ LaurentPoly3 R`. -/
@[expose] noncomputable def quadElem {R : Type*} [Semiring R] (p q r s : LaurentPoly3 R) :
    MonoidAlgebra R P :=
  embed3 R p + embed3 R q * MonoidAlgebra.single a 1 +
    embed3 R r * MonoidAlgebra.single b 1 + embed3 R s * MonoidAlgebra.single (a * b) 1

/-- Unfolding equation for `quadElem`. -/
theorem quadElem_def {R : Type*} [Semiring R] (p q r s : LaurentPoly3 R) :
    quadElem p q r s =
      embed3 R p + embed3 R q * MonoidAlgebra.single a 1 +
        embed3 R r * MonoidAlgebra.single b 1 + embed3 R s * MonoidAlgebra.single (a * b) 1 :=
  rfl

/-- Embedding of the `c`-th coset `ℤ³ ↪ P` sending `(i, j, k) ↦ x^i * y^j * z^k * cosetRep c`. -/
@[expose] def cosetMap (c : Fin 4) : Multiplicative (ℤ × ℤ × ℤ) → P :=
  fun m ↦ xyzHom m * cosetRep c

@[simp] theorem cosetMap_apply (c : Fin 4) (i j k : ℤ) :
    cosetMap c (Multiplicative.ofAdd (i, j, k)) = x ^ i * y ^ j * z ^ k * cosetRep c :=
  rfl

theorem cosetMap_injective (c : Fin 4) : Function.Injective (cosetMap c) := by
  rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
  have hinj := @normalForm_injective ((i₁, j₁, k₁), c) ((i₂, j₂, k₂), c) h
  exact Prod.mk.inj hinj |>.1

private lemma cosetMap_ne {c c' : Fin 4} (hc : c ≠ c') (m m' : Multiplicative (ℤ × ℤ × ℤ)) :
    cosetMap c m ≠ cosetMap c' m' := by
  intro h
  have hinj := @normalForm_injective (m.toAdd, c) (m'.toAdd, c') h
  exact hc (Prod.mk.inj hinj).2

private lemma embed3_mul_cosetRep_eq_mapDomain {R : Type*} [Semiring R]
    (f : LaurentPoly3 R) (c : Fin 4) :
    embed3 R f * MonoidAlgebra.single (cosetRep c) (1 : R) =
      MonoidAlgebra.mapDomain (cosetMap c) f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, add_mul, MonoidAlgebra.mapDomain_add, hf, hg]
  | single m _ => simp [embed3, cosetMap]

private lemma coeff_embed3_mul_cosetRep {R : Type*} [Semiring R] (f : LaurentPoly3 R)
    (c c' : Fin 4) (m : Multiplicative (ℤ × ℤ × ℤ)) :
    (embed3 R f * MonoidAlgebra.single (cosetRep c) (1 : R)).coeff (cosetMap c' m) =
      if c = c' then f.coeff m else 0 := by
  rw [embed3_mul_cosetRep_eq_mapDomain]
  split_ifs with hc
  · subst hc
    simp only [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff]
    simp [cosetMap_injective]
  · simp only [MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff]
    refine Finsupp.mapDomain_of_notMem_range f.coeff (cosetMap c' m) ?_
    rintro ⟨m₀, hm₀⟩
    exact cosetMap_ne hc m₀ m hm₀

/-- Coordinate extraction `R[P] →+ (Fin 4 → LaurentPoly3 R)` inverse to `quadElem`. -/
@[expose] noncomputable def quadCoords {R : Type*} [Semiring R] (F : MonoidAlgebra R P) :
    Fin 4 → LaurentPoly3 R :=
  fun c ↦ MonoidAlgebra.comapDomain (cosetMap c) (cosetMap_injective c) F

@[simp, grind =] theorem quadCoords_apply {R : Type*} [Semiring R] (F : MonoidAlgebra R P)
    (c : Fin 4) (m : Multiplicative (ℤ × ℤ × ℤ)) :
    (quadCoords F c).coeff m = F.coeff (cosetMap c m) := by
  simp [quadCoords]

theorem quadElem_eq_sum {R : Type*} [Semiring R] (v : Fin 4 → LaurentPoly3 R) :
    quadElem (v 0) (v 1) (v 2) (v 3) =
      ∑ c : Fin 4, embed3 R (v c) * MonoidAlgebra.single (cosetRep c) 1 := by
  rw [Fin.sum_univ_four]
  simp [quadElem_def, ← MonoidAlgebra.one_def]

private lemma quadElem_eq_coset_sum {R : Type*} [Semiring R] (p q r s : LaurentPoly3 R) :
    quadElem p q r s =
      embed3 R p * MonoidAlgebra.single (cosetRep 0) 1 +
      embed3 R q * MonoidAlgebra.single (cosetRep 1) 1 +
      embed3 R r * MonoidAlgebra.single (cosetRep 2) 1 +
      embed3 R s * MonoidAlgebra.single (cosetRep 3) 1 := by
  simp [quadElem_def, ← MonoidAlgebra.one_def]

@[simp, grind =] theorem quadCoords_quadElem {R : Type*} [Semiring R]
    (p q r s : LaurentPoly3 R) :
    quadCoords (quadElem p q r s) = ![p, q, r, s] := by
  ext c m
  rw [quadCoords_apply, quadElem_eq_coset_sum]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep,
    coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep]
  fin_cases c <;> simp

theorem quadElem_quadCoords {R : Type*} [Semiring R] (F : MonoidAlgebra R P) :
    quadElem (quadCoords F 0) (quadCoords F 1) (quadCoords F 2) (quadCoords F 3) = F := by
  ext g
  obtain ⟨i, j, k, c, rfl⟩ := exists_normalForm g
  have hg : x ^ i * y ^ j * z ^ k * cosetRep c =
      cosetMap c (Multiplicative.ofAdd (i, j, k)) := rfl
  rw [hg, quadElem_eq_coset_sum]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep,
    coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep]
  fin_cases c <;> simp

theorem quadElem_injective {R : Type*} [Semiring R] :
    Function.Injective (fun v : LaurentPoly3 R × LaurentPoly3 R × LaurentPoly3 R × LaurentPoly3 R ↦
      quadElem v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  rintro ⟨p₁, q₁, r₁, s₁⟩ ⟨p₂, q₂, r₂, s₂⟩ h
  have hc := congrArg quadCoords h
  rw [quadCoords_quadElem, quadCoords_quadElem] at hc
  have h0 : p₁ = p₂ := by simpa using congrFun hc 0
  have h1 : q₁ = q₂ := by simpa using congrFun hc 1
  have h2 : r₁ = r₂ := by simpa using congrFun hc 2
  have h3 : s₁ = s₂ := by simpa using congrFun hc 3
  subst h0; subst h1; subst h2; subst h3
  rfl

@[simp, grind =] theorem quadElem_inj_iff {R : Type*} [Semiring R]
    (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : LaurentPoly3 R) :
    quadElem p₁ q₁ r₁ s₁ = quadElem p₂ q₂ r₂ s₂ ↔
      p₁ = p₂ ∧ q₁ = q₂ ∧ r₁ = r₂ ∧ s₁ = s₂ := by
  constructor
  · intro h
    have heq := @quadElem_injective R _ (p₁, q₁, r₁, s₁) (p₂, q₂, r₂, s₂) h
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

theorem quadElem_one {R : Type*} [Semiring R] :
    (1 : MonoidAlgebra R P) = quadElem 1 0 0 0 := by
  simp [quadElem_def]

theorem quadElem_zero {R : Type*} [Semiring R] :
    (0 : MonoidAlgebra R P) = quadElem 0 0 0 0 := by
  simp [quadElem_def]

private lemma embed3_smul {R : Type*} [CommRing R] (c : R) (f : LaurentPoly3 R) :
    embed3 R (c • f) = c • embed3 R f :=
  MonoidAlgebra.mapDomain_smul xyzHom c f

/-- Linear equivalence `(LaurentPoly3 R)⁴ ≃ₗ[R] R[P]`. -/
@[expose] noncomputable def quadEquiv (R : Type*) [CommRing R] :
    (LaurentPoly3 R × LaurentPoly3 R × LaurentPoly3 R × LaurentPoly3 R) ≃ₗ[R]
      MonoidAlgebra R P where
  toFun v := quadElem v.1 v.2.1 v.2.2.1 v.2.2.2
  invFun F := (quadCoords F 0, quadCoords F 1, quadCoords F 2, quadCoords F 3)
  left_inv v := by
    rcases v with ⟨p, q, r, s⟩
    simp [quadCoords_quadElem]
  right_inv F := quadElem_quadCoords F
  map_add' u v := by
    simp only [quadElem_def, Prod.fst_add, Prod.snd_add, map_add, add_mul]
    abel
  map_smul' c v := by
    simp only [quadElem_def, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, embed3_smul,
      smul_mul_assoc, smul_add]

/-- Any `quadElem p q r s` with `p ≠ 0` and `s ≠ 0` cannot be a trivial unit `r₀ • g`. -/
theorem not_isTrivialUnit_quadElem {R : Type*} [Ring R]
    {p q r s : LaurentPoly3 R} (hp : p ≠ 0) (hs : s ≠ 0) :
    ¬ IsTrivialUnit (quadElem p q r s) := by
  rintro ⟨g, r₀, _, hg⟩
  obtain ⟨i, j, k, c, rfl⟩ := exists_normalForm g
  have hsingle : MonoidAlgebra.single (x ^ i * y ^ j * z ^ k * cosetRep c) r₀ =
      embed3 R (monom3 i j k r₀) * MonoidAlgebra.single (cosetRep c) 1 := by
    simp [MonoidAlgebra.single_mul_single]
  rw [hsingle, quadElem_eq_coset_sum] at hg
  fin_cases c
  · refine hs ?_
    ext m
    have hcoeff := congrArg (fun u : MonoidAlgebra R P ↦ u.coeff (cosetMap 3 m)) hg
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff
    rw [coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep,
      coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep] at hcoeff
    simpa using hcoeff
  · refine hp ?_
    ext m
    have hcoeff := congrArg (fun u : MonoidAlgebra R P ↦ u.coeff (cosetMap 0 m)) hg
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff
    rw [coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep,
      coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep] at hcoeff
    simpa using hcoeff
  · refine hp ?_
    ext m
    have hcoeff := congrArg (fun u : MonoidAlgebra R P ↦ u.coeff (cosetMap 0 m)) hg
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff
    rw [coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep,
      coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep] at hcoeff
    simpa using hcoeff
  · refine hp ?_
    ext m
    have hcoeff := congrArg (fun u : MonoidAlgebra R P ↦ u.coeff (cosetMap 0 m)) hg
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff
    rw [coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep,
      coeff_embed3_mul_cosetRep, coeff_embed3_mul_cosetRep] at hcoeff
    simpa using hcoeff

/-- Multiplication law for `(p' + q'a + r'b + s'ab) * (p + qa + rb + sab)` in `R[P]`. -/
theorem quadElem_mul {R : Type*} [CommRing R] (p' q' r' s' p q r s : LaurentPoly3 R) :
    quadElem p' q' r' s' * quadElem p q r s =
      quadElem
        (p' * p + lx * q' * invYZ R q + ly * r' * invXZ R r + lz * s' * invXY R s)
        (p' * q + q' * invYZ R p + lxInv * lzInv * r' * invXZ R s + lyInv * s' * invXY R r)
        (p' * r + lx * q' * invYZ R s + r' * invXZ R p + lyInv * lz * s' * invXY R q)
        (p' * s + q' * invYZ R r + lxInv * ly * lzInv * r' * invXZ R q + s' * invXY R p) := by
  set ea : MonoidAlgebra R P := MonoidAlgebra.single a 1
  set eb : MonoidAlgebra R P := MonoidAlgebra.single b 1
  set eab : MonoidAlgebra R P := MonoidAlgebra.single (a * b) 1
  have t10 : (embed3 R q' * ea) * embed3 R p = embed3 R (q' * invYZ R p) * ea := by
    rw [mul_assoc, single_a_mul_embed3, ← mul_assoc, ← map_mul]
  have t11 : (embed3 R q' * ea) * (embed3 R q * ea) = embed3 R (lx * q' * invYZ R q) := by
    calc (embed3 R q' * ea) * (embed3 R q * ea)
        = embed3 R q' * (ea * embed3 R q) * ea := by simp only [mul_assoc]
      _ = embed3 R q' * (embed3 R (invYZ R q) * ea) * ea := by rw [single_a_mul_embed3]
      _ = embed3 R (q' * invYZ R q) * (ea * ea) := by simp only [mul_assoc, map_mul]
      _ = embed3 R (q' * invYZ R q) * embed3 R lx := by rw [single_a_mul_single_a]
      _ = embed3 R (lx * q' * invYZ R q) := by rw [← map_mul]; ring_nf
  have t12 : (embed3 R q' * ea) * (embed3 R r * eb) = embed3 R (q' * invYZ R r) * eab := by
    calc (embed3 R q' * ea) * (embed3 R r * eb)
        = embed3 R q' * (ea * embed3 R r) * eb := by simp only [mul_assoc]
      _ = embed3 R q' * (embed3 R (invYZ R r) * ea) * eb := by rw [single_a_mul_embed3]
      _ = embed3 R (q' * invYZ R r) * (ea * eb) := by simp only [mul_assoc, map_mul]
      _ = embed3 R (q' * invYZ R r) * eab := by rw [single_a_mul_single_b]
  have t13 : (embed3 R q' * ea) * (embed3 R s * eab) =
      embed3 R (lx * q' * invYZ R s) * eb := by
    calc (embed3 R q' * ea) * (embed3 R s * eab)
        = embed3 R q' * (ea * embed3 R s) * eab := by simp only [mul_assoc]
      _ = embed3 R q' * (embed3 R (invYZ R s) * ea) * eab := by rw [single_a_mul_embed3]
      _ = embed3 R (q' * invYZ R s) * (ea * eab) := by simp only [mul_assoc, map_mul]
      _ = embed3 R (q' * invYZ R s) * (embed3 R lx * eb) := by rw [single_a_mul_single_ab]
      _ = embed3 R (lx * q' * invYZ R s) * eb := by
        simp only [← mul_assoc, ← map_mul]; ring_nf
  have t20 : (embed3 R r' * eb) * embed3 R p = embed3 R (r' * invXZ R p) * eb := by
    rw [mul_assoc, single_b_mul_embed3, ← mul_assoc, ← map_mul]
  have t21 : (embed3 R r' * eb) * (embed3 R q * ea) =
      embed3 R (lxInv * ly * lzInv * r' * invXZ R q) * eab := by
    calc (embed3 R r' * eb) * (embed3 R q * ea)
        = embed3 R r' * (eb * embed3 R q) * ea := by simp only [mul_assoc]
      _ = embed3 R r' * (embed3 R (invXZ R q) * eb) * ea := by rw [single_b_mul_embed3]
      _ = embed3 R (r' * invXZ R q) * (eb * ea) := by simp only [mul_assoc, map_mul]
      _ = embed3 R (r' * invXZ R q) * (embed3 R (lxInv * ly * lzInv) * eab) := by
        rw [single_b_mul_single_a]
      _ = embed3 R (lxInv * ly * lzInv * r' * invXZ R q) * eab := by
        simp only [← mul_assoc, ← map_mul]; ring_nf
  have t22 : (embed3 R r' * eb) * (embed3 R r * eb) = embed3 R (ly * r' * invXZ R r) := by
    calc (embed3 R r' * eb) * (embed3 R r * eb)
        = embed3 R r' * (eb * embed3 R r) * eb := by simp only [mul_assoc]
      _ = embed3 R r' * (embed3 R (invXZ R r) * eb) * eb := by rw [single_b_mul_embed3]
      _ = embed3 R (r' * invXZ R r) * (eb * eb) := by simp only [mul_assoc, map_mul]
      _ = embed3 R (r' * invXZ R r) * embed3 R ly := by rw [single_b_mul_single_b]
      _ = embed3 R (ly * r' * invXZ R r) := by rw [← map_mul]; ring_nf
  have t23 : (embed3 R r' * eb) * (embed3 R s * eab) =
      embed3 R (lxInv * lzInv * r' * invXZ R s) * ea := by
    calc (embed3 R r' * eb) * (embed3 R s * eab)
        = embed3 R r' * (eb * embed3 R s) * eab := by simp only [mul_assoc]
      _ = embed3 R r' * (embed3 R (invXZ R s) * eb) * eab := by rw [single_b_mul_embed3]
      _ = embed3 R (r' * invXZ R s) * (eb * eab) := by simp only [mul_assoc, map_mul]
      _ = embed3 R (r' * invXZ R s) * (embed3 R (lxInv * lzInv) * ea) := by
        rw [single_b_mul_single_ab]
      _ = embed3 R (lxInv * lzInv * r' * invXZ R s) * ea := by
        simp only [← mul_assoc, ← map_mul]; ring_nf
  have t30 : (embed3 R s' * eab) * embed3 R p = embed3 R (s' * invXY R p) * eab := by
    rw [mul_assoc, single_ab_mul_embed3, ← mul_assoc, ← map_mul]
  have t31 : (embed3 R s' * eab) * (embed3 R q * ea) =
      embed3 R (lyInv * lz * s' * invXY R q) * eb := by
    calc (embed3 R s' * eab) * (embed3 R q * ea)
        = embed3 R s' * (eab * embed3 R q) * ea := by simp only [mul_assoc]
      _ = embed3 R s' * (embed3 R (invXY R q) * eab) * ea := by rw [single_ab_mul_embed3]
      _ = embed3 R (s' * invXY R q) * (eab * ea) := by simp only [mul_assoc, map_mul]
      _ = embed3 R (s' * invXY R q) * (embed3 R (lyInv * lz) * eb) := by
        rw [single_ab_mul_single_a]
      _ = embed3 R (lyInv * lz * s' * invXY R q) * eb := by
        simp only [← mul_assoc, ← map_mul]; ring_nf
  have t32 : (embed3 R s' * eab) * (embed3 R r * eb) =
      embed3 R (lyInv * s' * invXY R r) * ea := by
    calc (embed3 R s' * eab) * (embed3 R r * eb)
        = embed3 R s' * (eab * embed3 R r) * eb := by simp only [mul_assoc]
      _ = embed3 R s' * (embed3 R (invXY R r) * eab) * eb := by rw [single_ab_mul_embed3]
      _ = embed3 R (s' * invXY R r) * (eab * eb) := by simp only [mul_assoc, map_mul]
      _ = embed3 R (s' * invXY R r) * (embed3 R lyInv * ea) := by rw [single_ab_mul_single_b]
      _ = embed3 R (lyInv * s' * invXY R r) * ea := by
        simp only [← mul_assoc, ← map_mul]; ring_nf
  have t33 : (embed3 R s' * eab) * (embed3 R s * eab) = embed3 R (lz * s' * invXY R s) := by
    calc (embed3 R s' * eab) * (embed3 R s * eab)
        = embed3 R s' * (eab * embed3 R s) * eab := by simp only [mul_assoc]
      _ = embed3 R s' * (embed3 R (invXY R s) * eab) * eab := by rw [single_ab_mul_embed3]
      _ = embed3 R (s' * invXY R s) * (eab * eab) := by simp only [mul_assoc, map_mul]
      _ = embed3 R (s' * invXY R s) * embed3 R lz := by rw [single_ab_mul_single_ab]
      _ = embed3 R (lz * s' * invXY R s) := by rw [← map_mul]; ring_nf
  simp only [quadElem_def]
  change (embed3 R p' + embed3 R q' * ea + embed3 R r' * eb + embed3 R s' * eab) *
      (embed3 R p + embed3 R q * ea + embed3 R r * eb + embed3 R s * eab) =
    embed3 R (p' * p + lx * q' * invYZ R q + ly * r' * invXZ R r + lz * s' * invXY R s) +
      embed3 R (p' * q + q' * invYZ R p + lxInv * lzInv * r' * invXZ R s +
        lyInv * s' * invXY R r) * ea +
      embed3 R (p' * r + lx * q' * invYZ R s + r' * invXZ R p +
        lyInv * lz * s' * invXY R q) * eb +
      embed3 R (p' * s + q' * invYZ R r + lxInv * ly * lzInv * r' * invXZ R q +
        s' * invXY R p) * eab
  simp only [add_mul, mul_add]
  rw [t10, t11, t12, t13, t20, t21, t22, t23, t30, t31, t32, t33]
  simp only [← mul_assoc, ← map_mul, map_add, add_mul]
  abel

/-! ### Injective `4 × 4` matrix representation and Dedekind-finiteness of `R[P]` -/

private lemma quadCoords_zero {R : Type*} [Semiring R] (j : Fin 4) :
    quadCoords (0 : MonoidAlgebra R P) j = 0 := by
  simp [quadCoords]

private lemma quadCoords_add {R : Type*} [Semiring R] (F G : MonoidAlgebra R P) (j : Fin 4) :
    quadCoords (F + G) j = quadCoords F j + quadCoords G j := by
  simp [quadCoords]

private lemma quadCoords_embed3_mul {R : Type*} [Semiring R] (g : LaurentPoly3 R)
    (u : MonoidAlgebra R P) (j : Fin 4) :
    quadCoords (embed3 R g * u) j = g * quadCoords u j := by
  conv_lhs => rw [← quadElem_quadCoords u]
  have hq : embed3 R g *
      quadElem (quadCoords u 0) (quadCoords u 1) (quadCoords u 2) (quadCoords u 3) =
      quadElem (g * quadCoords u 0) (g * quadCoords u 1)
        (g * quadCoords u 2) (g * quadCoords u 3) := by
    simp only [quadElem_def, mul_add, ← mul_assoc, ← map_mul]
  rw [hq, quadCoords_quadElem]
  fin_cases j <;> rfl

private lemma quadCoords_single_cosetRep {R : Type*} [Semiring R] (i k : Fin 4) :
    quadCoords (MonoidAlgebra.single (cosetRep i) (1 : R)) k = if i = k then 1 else 0 := by
  ext m
  have h : MonoidAlgebra.single (cosetRep i) (1 : R) =
      embed3 R 1 * MonoidAlgebra.single (cosetRep i) 1 := by simp
  rw [quadCoords_apply, h, coeff_embed3_mul_cosetRep]
  split_ifs with hik <;> simp

/-- Faithful `4 × 4` matrix representation `R[P] →+* Matrix (Fin 4) (Fin 4) (LaurentPoly3 R)`. -/
@[expose] noncomputable def toMatrix4 (R : Type*) [CommRing R] :
    MonoidAlgebra R P →+* Matrix (Fin 4) (Fin 4) (LaurentPoly3 R) where
  toFun u := Matrix.of fun i j ↦ quadCoords (MonoidAlgebra.single (cosetRep i) 1 * u) j
  map_one' := by
    ext i j
    simp [Matrix.one_apply, quadCoords_single_cosetRep]
  map_mul' u₁ u₂ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four]
    set w := MonoidAlgebra.single (cosetRep i) (1 : R) * u₁
    have hw : w =
        embed3 R (quadCoords w 0) * MonoidAlgebra.single (cosetRep 0) 1 +
        embed3 R (quadCoords w 1) * MonoidAlgebra.single (cosetRep 1) 1 +
        embed3 R (quadCoords w 2) * MonoidAlgebra.single (cosetRep 2) 1 +
        embed3 R (quadCoords w 3) * MonoidAlgebra.single (cosetRep 3) 1 := by
      simpa [quadElem_eq_coset_sum] using (quadElem_quadCoords w).symm
    have hmul : MonoidAlgebra.single (cosetRep i) (1 : R) * (u₁ * u₂) =
        (embed3 R (quadCoords w 0) * MonoidAlgebra.single (cosetRep 0) 1 +
        embed3 R (quadCoords w 1) * MonoidAlgebra.single (cosetRep 1) 1 +
        embed3 R (quadCoords w 2) * MonoidAlgebra.single (cosetRep 2) 1 +
        embed3 R (quadCoords w 3) * MonoidAlgebra.single (cosetRep 3) 1) * u₂ := by
      rw [← mul_assoc]
      exact congrArg (· * u₂) hw
    rw [hmul]
    simp only [add_mul, mul_assoc, quadCoords_add, quadCoords_embed3_mul]
  map_zero' := by
    ext i j
    simp [quadCoords_zero]
  map_add' u₁ u₂ := by
    ext i j
    simp [mul_add, quadCoords_add]

theorem toMatrix4_injective {R : Type*} [CommRing R] :
    Function.Injective (toMatrix4 R) := by
  intro u₁ u₂ h
  have h0 : MonoidAlgebra.single (1 : P) (1 : R) = 1 := MonoidAlgebra.one_def.symm
  have hrow0 : ∀ j : Fin 4, quadCoords u₁ j = quadCoords u₂ j := by
    intro j
    have hij := congrFun (congrFun h 0) j
    simpa [toMatrix4, h0] using hij
  rw [← quadElem_quadCoords u₁, ← quadElem_quadCoords u₂, hrow0 0, hrow0 1, hrow0 2, hrow0 3]

/-- Over any commutative ring `R`, the group algebra `R[P]` is Dedekind-finite
(`v * u = 1 → u * v = 1`). -/
instance instIsDedekindFiniteMonoidAlgebraP (R : Type*) [CommRing R] :
    IsDedekindFiniteMonoid (MonoidAlgebra R P) :=
  IsDedekindFiniteMonoid.of_injective (toMatrix4 R).toMonoidHom toMatrix4_injective

/-! ### Four-equation characterization and Gardam's two-equation reduction -/

/-- The inverse condition `(p' + q'a + r'b + s'ab)(p + qa + rb + sab) = 1` in `R[P]`
is equivalent to the four equations in `LaurentPoly3 R`. -/
theorem quadElem_mul_eq_one_iff {R : Type*} [CommRing R]
    (p' q' r' s' p q r s : LaurentPoly3 R) :
    quadElem p' q' r' s' * quadElem p q r s = 1 ↔
      (p' * p + lx * q' * invYZ R q + ly * r' * invXZ R r + lz * s' * invXY R s = 1) ∧
      (p' * q + q' * invYZ R p + lxInv * lzInv * r' * invXZ R s + lyInv * s' * invXY R r = 0) ∧
      (p' * r + lx * q' * invYZ R s + r' * invXZ R p + lyInv * lz * s' * invXY R q = 0) ∧
      (p' * s + q' * invYZ R r + lxInv * ly * lzInv * r' * invXZ R q + s' * invXY R p = 0) := by
  rw [quadElem_mul, quadElem_one, quadElem_inj_iff]

/-- Evaluating the four-equation inverse system at Gardam's selection
`(p', q', r', s') = (x⁻¹ p_{yz}, -x⁻¹ q, -y⁻¹ r, z⁻¹ s_{yz})` cancels the first two terms of
the second equation identically and yields the four simplified equations in `LaurentPoly3 R`. -/
theorem gardam_selection_four_eqs_iff {R : Type*} [CommRing R] (p q r s : LaurentPoly3 R) :
    quadElem (lxInv * invYZ R p) (-lxInv * q) (-lyInv * r) (lzInv * invYZ R s) *
        quadElem p q r s = 1 ↔
      (lxInv * invYZ R p * p + (-q * invYZ R q) + (-r * invXZ R r) +
          invYZ R s * invXY R s = 1) ∧
      (-lxInv * lzInv * lyInv * r * invXZ R s + lyInv * lzInv * invYZ R s * invXY R r = 0) ∧
      (lxInv * invYZ R p * r + (-q * invYZ R s) + (-lyInv * r * invXZ R p) +
          lyInv * invYZ R s * invXY R q = 0) ∧
      (lxInv * invYZ R p * s + (-lxInv * q * invYZ R r) +
          (-lxInv * lzInv * r * invXZ R q) + lzInv * invYZ R s * invXY R p = 0) := by
  rw [quadElem_mul_eq_one_iff]
  have e1 :
      (lxInv * invYZ R p) * p + lx * (-lxInv * q) * invYZ R q +
          ly * (-lyInv * r) * invXZ R r + lz * (lzInv * invYZ R s) * invXY R s =
        lxInv * invYZ R p * p + (-q * invYZ R q) + (-r * invXZ R r) +
          invYZ R s * invXY R s := by
    calc
      (lxInv * invYZ R p) * p + lx * (-lxInv * q) * invYZ R q +
          ly * (-lyInv * r) * invXZ R r + lz * (lzInv * invYZ R s) * invXY R s
        = lxInv * invYZ R p * p - (lx * lxInv) * (q * invYZ R q) -
            (ly * lyInv) * (r * invXZ R r) + (lz * lzInv) * (invYZ R s * invXY R s) := by ring
      _ = lxInv * invYZ R p * p + (-q * invYZ R q) + (-r * invXZ R r) +
            invYZ R s * invXY R s := by
          rw [lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]; ring
  have e2 :
      (lxInv * invYZ R p) * q + (-lxInv * q) * invYZ R p +
          lxInv * lzInv * (-lyInv * r) * invXZ R s +
          lyInv * (lzInv * invYZ R s) * invXY R r =
        -lxInv * lzInv * lyInv * r * invXZ R s + lyInv * lzInv * invYZ R s * invXY R r := by
    ring
  have e3 :
      (lxInv * invYZ R p) * r + lx * (-lxInv * q) * invYZ R s +
          (-lyInv * r) * invXZ R p + lyInv * lz * (lzInv * invYZ R s) * invXY R q =
        lxInv * invYZ R p * r + (-q * invYZ R s) + (-lyInv * r * invXZ R p) +
          lyInv * invYZ R s * invXY R q := by
    calc
      (lxInv * invYZ R p) * r + lx * (-lxInv * q) * invYZ R s +
          (-lyInv * r) * invXZ R p + lyInv * lz * (lzInv * invYZ R s) * invXY R q
        = lxInv * invYZ R p * r - (lx * lxInv) * (q * invYZ R s) -
            lyInv * r * invXZ R p + (lz * lzInv) * (lyInv * invYZ R s * invXY R q) := by ring
      _ = lxInv * invYZ R p * r + (-q * invYZ R s) + (-lyInv * r * invXZ R p) +
            lyInv * invYZ R s * invXY R q := by
          rw [lx_mul_lxInv, lz_mul_lzInv]; ring
  have e4 :
      (lxInv * invYZ R p) * s + (-lxInv * q) * invYZ R r +
          lxInv * ly * lzInv * (-lyInv * r) * invXZ R q +
          (lzInv * invYZ R s) * invXY R p =
        lxInv * invYZ R p * s + (-lxInv * q * invYZ R r) +
          (-lxInv * lzInv * r * invXZ R q) + lzInv * invYZ R s * invXY R p := by
    calc
      (lxInv * invYZ R p) * s + (-lxInv * q) * invYZ R r +
          lxInv * ly * lzInv * (-lyInv * r) * invXZ R q +
          (lzInv * invYZ R s) * invXY R p
        = lxInv * invYZ R p * s + (-lxInv * q * invYZ R r) -
            (ly * lyInv) * (lxInv * lzInv * r * invXZ R q) +
            lzInv * invYZ R s * invXY R p := by ring
      _ = lxInv * invYZ R p * s + (-lxInv * q * invYZ R r) +
            (-lxInv * lzInv * r * invXZ R q) + lzInv * invYZ R s * invXY R p := by
          rw [ly_mul_lyInv]; ring
  rw [e1, e2, e3, e4]

/-- **Gardam's Two-Equation Reduction (Equivalence)**: Under the `xy`-symmetry relations
`p_{xy} = x⁻¹ y⁻¹ p`, `q_{xy} = y q`, `r_{xy} = x⁻¹ r`, `s_{xy} = s`, Gardam's inverse selection
`(x⁻¹ p_{yz} - x⁻¹ q a - y⁻¹ r b + z⁻¹ s_{yz} ab)(p + qa + rb + sab) = 1` holds in `R[P]`
if and only if
`p p_{yz} + x s s_{yz} = r r_{yz} + x q q_{yz} + x` and
`p s_{yz} + y z p_{yz} s = r q_{yz} + y z q r_{yz}`. -/
theorem gardam_selection_mul_eq_one_iff {R : Type*} [CommRing R]
    {p q r s : LaurentPoly3 R}
    (hpxy : invXY R p = lxInv * lyInv * p)
    (hqxy : invXY R q = ly * q)
    (hrxy : invXY R r = lxInv * r)
    (hsxy : invXY R s = s) :
    quadElem (lxInv * invYZ R p) (-lxInv * q) (-lyInv * r) (lzInv * invYZ R s) *
        quadElem p q r s = 1 ↔
      (p * invYZ R p + lx * s * invYZ R s = r * invYZ R r + lx * q * invYZ R q + lx) ∧
      (p * invYZ R s + ly * lz * invYZ R p * s = r * invYZ R q + ly * lz * q * invYZ R r) := by
  have hpxz : invXZ R p = lxInv * ly * invYZ R p := by
    rw [invXZ_eq_invYZ_invXY, hpxy, map_mul, map_mul, invYZ_lxInv, invYZ_lyInv]
  have hqxz : invXZ R q = lyInv * invYZ R q := by
    rw [invXZ_eq_invYZ_invXY, hqxy, map_mul, invYZ_ly]
  have hrxz : invXZ R r = lxInv * invYZ R r := by
    rw [invXZ_eq_invYZ_invXY, hrxy, map_mul, invYZ_lxInv]
  have hsxz : invXZ R s = invYZ R s := by
    rw [invXZ_eq_invYZ_invXY, hsxy]
  rw [quadElem_mul_eq_one_iff, hpxy, hqxy, hrxy, hsxy, hpxz, hqxz, hrxz, hsxz]
  have heq_second :
      (lxInv * invYZ R p) * q + (-lxInv * q) * invYZ R p +
        lxInv * lzInv * (-lyInv * r) * invYZ R s + lyInv * (lzInv * invYZ R s) * (lxInv * r) =
        0 := by ring
  have heq_third :
      (lxInv * invYZ R p) * r + lx * (-lxInv * q) * invYZ R s +
        (-lyInv * r) * (lxInv * ly * invYZ R p) + lyInv * lz * (lzInv * invYZ R s) * (ly * q) =
        0 := by
    calc
      (lxInv * invYZ R p) * r + lx * (-lxInv * q) * invYZ R s +
          (-lyInv * r) * (lxInv * ly * invYZ R p) + lyInv * lz * (lzInv * invYZ R s) * (ly * q)
        = -(lx * lxInv) * (q * invYZ R s) + (lyInv * ly) * (lz * lzInv) * (q * invYZ R s) +
            lxInv * (1 - lyInv * ly) * (r * invYZ R p) := by ring
      _ = 0 := by rw [lx_mul_lxInv, lyInv_mul_ly, lz_mul_lzInv]; ring
  constructor
  · rintro ⟨h1, _, _, h4⟩
    refine ⟨?_, ?_⟩
    · have h1x := congrArg (fun u : LaurentPoly3 R ↦ lx * u) h1
      have h1x' :
          lx * ((lxInv * invYZ R p) * p + lx * (-lxInv * q) * invYZ R q +
              ly * (-lyInv * r) * (lxInv * invYZ R r) + lz * (lzInv * invYZ R s) * s) =
            p * invYZ R p - lx * q * invYZ R q - r * invYZ R r + lx * s * invYZ R s := by
        calc
          lx * ((lxInv * invYZ R p) * p + lx * (-lxInv * q) * invYZ R q +
              ly * (-lyInv * r) * (lxInv * invYZ R r) + lz * (lzInv * invYZ R s) * s)
            = (lx * lxInv) * (p * invYZ R p) - (lx * lxInv) * (lx * q * invYZ R q) -
                (lx * lxInv) * (ly * lyInv) * (r * invYZ R r) +
                (lz * lzInv) * (lx * s * invYZ R s) := by ring
          _ = p * invYZ R p - lx * q * invYZ R q - r * invYZ R r + lx * s * invYZ R s := by
              rw [lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]; ring
      rw [h1x', mul_one] at h1x
      calc p * invYZ R p + lx * s * invYZ R s
          = (p * invYZ R p - lx * q * invYZ R q - r * invYZ R r + lx * s * invYZ R s) +
              (r * invYZ R r + lx * q * invYZ R q) := by ring
        _ = r * invYZ R r + lx * q * invYZ R q + lx := by rw [h1x]; ring
    · have h4xyz := congrArg (fun u : LaurentPoly3 R ↦ lx * ly * lz * u) h4
      have h4xyz' :
          lx * ly * lz * ((lxInv * invYZ R p) * s + (-lxInv * q) * invYZ R r +
              lxInv * ly * lzInv * (-lyInv * r) * (lyInv * invYZ R q) +
              (lzInv * invYZ R s) * (lxInv * lyInv * p)) =
            (p * invYZ R s + ly * lz * invYZ R p * s) -
              (r * invYZ R q + ly * lz * q * invYZ R r) := by
        calc
          lx * ly * lz * ((lxInv * invYZ R p) * s + (-lxInv * q) * invYZ R r +
              lxInv * ly * lzInv * (-lyInv * r) * (lyInv * invYZ R q) +
              (lzInv * invYZ R s) * (lxInv * lyInv * p))
            = (lx * lxInv) * (ly * lz * invYZ R p * s - ly * lz * q * invYZ R r) -
                (lx * lxInv) * (ly * lyInv) ^ 2 * (lz * lzInv) * (r * invYZ R q) +
                (lx * lxInv) * (ly * lyInv) * (lz * lzInv) * (p * invYZ R s) := by ring
          _ = (p * invYZ R s + ly * lz * invYZ R p * s) -
                (r * invYZ R q + ly * lz * q * invYZ R r) := by
              rw [lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]; ring
      rw [h4xyz', mul_zero] at h4xyz
      exact sub_eq_zero.mp h4xyz
  · rintro ⟨heq₁, heq₂⟩
    refine ⟨?_, heq_second, heq_third, ?_⟩
    · calc
        (lxInv * invYZ R p) * p + lx * (-lxInv * q) * invYZ R q +
            ly * (-lyInv * r) * (lxInv * invYZ R r) + lz * (lzInv * invYZ R s) * s
          = lxInv * (p * invYZ R p + lx * s * invYZ R s) -
              (lx * lxInv) * (q * invYZ R q) -
              (ly * lyInv) * lxInv * (r * invYZ R r) +
              (lz * lzInv) * (s * invYZ R s) - lxInv * (lx * s * invYZ R s) := by ring
        _ = lxInv * (r * invYZ R r + lx * q * invYZ R q + lx) -
              1 * (q * invYZ R q) - 1 * lxInv * (r * invYZ R r) +
              1 * (s * invYZ R s) - lxInv * (lx * s * invYZ R s) := by
            rw [heq₁, lx_mul_lxInv, ly_mul_lyInv, lz_mul_lzInv]
        _ = (lxInv * lx) * (1 + q * invYZ R q - s * invYZ R s) -
              q * invYZ R q + s * invYZ R s := by ring
        _ = 1 * (1 + q * invYZ R q - s * invYZ R s) -
              q * invYZ R q + s * invYZ R s := by rw [lxInv_mul_lx]
        _ = 1 := by ring
    · calc
        (lxInv * invYZ R p) * s + (-lxInv * q) * invYZ R r +
            lxInv * ly * lzInv * (-lyInv * r) * (lyInv * invYZ R q) +
            (lzInv * invYZ R s) * (lxInv * lyInv * p)
          = lxInv * lyInv * lzInv *
              ((p * invYZ R s + ly * lz * invYZ R p * s) -
                (r * invYZ R q + ly * lz * q * invYZ R r)) +
              lxInv * (1 - (ly * lyInv) * (lz * lzInv)) * (invYZ R p * s - q * invYZ R r) +
              lxInv * lyInv * lzInv * (1 - ly * lyInv) * (r * invYZ R q) := by ring
        _ = lxInv * lyInv * lzInv * 0 + lxInv * (1 - 1 * 1) * (invYZ R p * s - q * invYZ R r) +
              lxInv * lyInv * lzInv * (1 - 1) * (r * invYZ R q) := by
            rw [heq₂, sub_self, ly_mul_lyInv, lz_mul_lzInv]
        _ = 0 := by ring

/-- **Gardam's Reduction**: If `p, q, r, s ∈ R[x^{±1}, y^{±1}, z^{±1}]` satisfy the `xy`-symmetry
relations
`p_{xy} = x⁻¹ y⁻¹ p`, `q_{xy} = y q`, `r_{xy} = x⁻¹ r`, `s_{xy} = s`
and the two equations
`p p_{yz} + x s s_{yz} = r r_{yz} + x q q_{yz} + x` and
`p s_{yz} + y z p_{yz} s = r q_{yz} + y z q r_{yz}`,
then `p + qa + rb + sab` is a unit in `R[P]` with inverse
`x⁻¹ p_{yz} - x⁻¹ q a - y⁻¹ r b + z⁻¹ s_{yz} ab`. -/
theorem isUnit_quadElem_of_gardam_eqs {R : Type*} [CommRing R]
    {p q r s : LaurentPoly3 R}
    (hpxy : invXY R p = lxInv * lyInv * p)
    (hqxy : invXY R q = ly * q)
    (hrxy : invXY R r = lxInv * r)
    (hsxy : invXY R s = s)
    (heq₁ : p * invYZ R p + lx * s * invYZ R s = r * invYZ R r + lx * q * invYZ R q + lx)
    (heq₂ : p * invYZ R s + ly * lz * invYZ R p * s = r * invYZ R q + ly * lz * q * invYZ R r) :
    IsUnit (quadElem p q r s) :=
  IsUnit.of_mul_eq_one_right _
    ((gardam_selection_mul_eq_one_iff hpxy hqxy hrxy hsxy).mpr ⟨heq₁, heq₂⟩)

/-- Scaling `(q, r)` by `z⁻¹` preserves Gardam's `xy`-symmetries and both RHS expressions. -/
theorem qr_mul_lzInv_gardam {R : Type*} [CommRing R] {q r t₁ t₂ : LaurentPoly3 R}
    (hqxy : invXY R q = ly * q) (hrxy : invXY R r = lxInv * r)
    (heq₁ : r * invYZ R r + lx * q * invYZ R q + lx = t₁)
    (heq₂ : r * invYZ R q + ly * lz * q * invYZ R r = t₂) :
    invXY R (lzInv * q) = ly * (lzInv * q) ∧
    invXY R (lzInv * r) = lxInv * (lzInv * r) ∧
    (lzInv * r) * invYZ R (lzInv * r) + lx * (lzInv * q) * invYZ R (lzInv * q) + lx = t₁ ∧
    (lzInv * r) * invYZ R (lzInv * q) + ly * lz * (lzInv * q) * invYZ R (lzInv * r) = t₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_mul, invXY_lzInv, hqxy]; ring
  · rw [map_mul, invXY_lzInv, hrxy]; ring
  · simp only [map_mul, invYZ_lzInv]
    calc (lzInv * r) * (lz * invYZ R r) + lx * (lzInv * q) * (lz * invYZ R q) + lx
        = (lzInv * lz) * (r * invYZ R r + lx * q * invYZ R q) + lx := by ring
      _ = t₁ := by rw [lzInv_mul_lz, one_mul, heq₁]
  · simp only [map_mul, invYZ_lzInv]
    calc (lzInv * r) * (lz * invYZ R q) + ly * lz * (lzInv * q) * (lz * invYZ R r)
        = (lzInv * lz) * (r * invYZ R q + ly * lz * q * invYZ R r) := by ring
      _ = t₂ := by rw [lzInv_mul_lz, one_mul, heq₂]

/-- Applying `(q, r) ↦ (q_x, r_y)` preserves Gardam's `xy`-symmetries and both equations whenever
`p_x = x⁻¹ p` and `s_x = s`. -/
theorem qr_swap_xy_gardam {R : Type*} [CommRing R] {p q r s t₁ t₂ : LaurentPoly3 R}
    (hpx : invX R p = lxInv * p) (hsx : invX R s = s)
    (hqxy : invXY R q = ly * q) (hrxy : invXY R r = lxInv * r)
    (ht₁ : p * invYZ R p + lx * s * invYZ R s = t₁)
    (ht₂ : p * invYZ R s + ly * lz * invYZ R p * s = t₂)
    (heq₁ : r * invYZ R r + lx * q * invYZ R q + lx = t₁)
    (heq₂ : r * invYZ R q + ly * lz * q * invYZ R r = t₂) :
    invXY R (invX R q) = ly * invX R q ∧
    invXY R (invY R r) = lxInv * invY R r ∧
    (invY R r) * invYZ R (invY R r) + lx * (invX R q) * invYZ R (invX R q) + lx = t₁ ∧
    (invY R r) * invYZ R (invX R q) + ly * lz * (invX R q) * invYZ R (invY R r) = t₂ := by
  have hinvX_invYZ : ∀ f : LaurentPoly3 R, invX R (invYZ R f) = invYZ R (invX R f) :=
    fun f ↦ (invYZ_comm_invX f).symm
  have hqx_xy : invXY R (invX R q) = ly * invX R q := by
    rw [invXY_comm_invX, hqxy, map_mul, invX_ly]
  have hry_xy : invXY R (invY R r) = lxInv * invY R r := by
    rw [invXY_comm_invY, hrxy, map_mul, invY_lxInv]
  have hrx_eq : invX R r = lxInv * invY R r := by
    calc invX R r = invY R (invXY R r) := (invY_invXY r).symm
      _ = invY R (lxInv * r) := by rw [hrxy]
      _ = lxInv * invY R r := by simp
  have hry_yz : invYZ R (invY R r) = invZ R r := invYZ_invY r
  have hrx_yz : invYZ R (invX R r) = lxInv * invZ R r := by
    calc invYZ R (invX R r) = invX R (invYZ R r) := invYZ_comm_invX r
      _ = invX R (invYZ R (invY R (invY R r))) := by rw [invY_invY]
      _ = invX R (invZ R (invY R r)) := by rw [invYZ_invY]
      _ = invXZ R (invY R r) := invX_invZ (invY R r)
      _ = invYZ R (invXY R (invY R r)) := invXZ_eq_invYZ_invXY (invY R r)
      _ = invYZ R (lxInv * invY R r) := by rw [hry_xy]
      _ = lxInv * invZ R r := by simp [hry_yz]
  have hpx_yz : invYZ R (invX R p) = lxInv * invYZ R p := by
    rw [hpx, map_mul, invYZ_lxInv]
  have hsx_yz : invYZ R (invX R s) = invYZ R s := by
    rw [hsx]
  have h1_raw : r * invYZ R r + lx * q * invYZ R q + lx =
      p * invYZ R p + lx * s * invYZ R s := heq₁.trans ht₁.symm
  have h1_invX := congrArg (invX R) h1_raw
  simp only [map_add, map_mul, invX_lx, hinvX_invYZ] at h1_invX
  rw [hrx_yz, ← hry_yz, hrx_eq, hpx_yz, hpx, hsx_yz, hsx] at h1_invX
  have h1_final :
      (invY R r) * invYZ R (invY R r) + lx * (invX R q) * invYZ R (invX R q) + lx = t₁ := by
    rw [← ht₁]
    calc (invY R r) * invYZ R (invY R r) + lx * (invX R q) * invYZ R (invX R q) + lx
        = (lx * lxInv) ^ 2 * (invY R r) * invYZ R (invY R r) +
            (lx * lxInv) * lx * (invX R q) * invYZ R (invX R q) + (lx * lxInv) * lx := by
          rw [lx_mul_lxInv]; ring
      _ = ((lxInv * invY R r) * (lxInv * invYZ R (invY R r)) +
            lxInv * (invX R q) * invYZ R (invX R q) + lxInv) * lx ^ 2 := by ring
      _ = ((lxInv * p) * (lxInv * invYZ R p) + lxInv * s * invYZ R s) * lx ^ 2 := by
          rw [h1_invX]
      _ = (lx * lxInv) ^ 2 * p * invYZ R p + (lx * lxInv) * lx * s * invYZ R s := by ring
      _ = p * invYZ R p + lx * s * invYZ R s := by rw [lx_mul_lxInv]; ring
  have h2_raw : r * invYZ R q + ly * lz * q * invYZ R r =
      p * invYZ R s + ly * lz * invYZ R p * s := heq₂.trans ht₂.symm
  have h2_invX := congrArg (invX R) h2_raw
  simp only [map_add, map_mul, invX_ly, invX_lz, hinvX_invYZ] at h2_invX
  rw [hrx_yz, ← hry_yz, hrx_eq, hpx_yz, hpx, hsx_yz, hsx] at h2_invX
  have h2_final :
      (invY R r) * invYZ R (invX R q) + ly * lz * (invX R q) * invYZ R (invY R r) = t₂ := by
    rw [← ht₂]
    calc (invY R r) * invYZ R (invX R q) + ly * lz * (invX R q) * invYZ R (invY R r)
        = (lx * lxInv) * (invY R r) * invYZ R (invX R q) +
            (lx * lxInv) * ly * lz * (invX R q) * invYZ R (invY R r) := by
          rw [lx_mul_lxInv]; ring
      _ = lx * ((lxInv * invY R r) * invYZ R (invX R q) +
            ly * lz * (invX R q) * (lxInv * invYZ R (invY R r))) := by ring
      _ = lx * ((lxInv * p) * invYZ R s + ly * lz * (lxInv * invYZ R p) * s) := by
          rw [h2_invX]
      _ = (lx * lxInv) * (p * invYZ R s + ly * lz * invYZ R p * s) := by ring
      _ = p * invYZ R s + ly * lz * invYZ R p * s := by rw [lx_mul_lxInv, one_mul]
  exact ⟨hqx_xy, hry_xy, h1_final, h2_final⟩

end Papers.arxiv_2106_02147
