module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2108_08159.HeisenbergModel

import Mathlib.Tactic.FinCases

/-!
# The 5-Dimensional Solvable Lie Algebra Model ($\mathfrak{s}_{5,45}$)

This module constructs the 5-dimensional solvable Lie algebra `S545 R` ($\mathfrak{s}_{5,45}$)
over an arbitrary commutative ring `R`, establishes its derived series, non-nilpotency, center
triviality in characteristic zero, universal basis recognition, and non-isomorphism with every
odd-dimensional Heisenberg Lie algebra `OddHeisenberg K m`, proved under standard Lean axioms:

1. **The 5-dimensional solvable Lie algebra `S545 R`**: free of rank `5` on `eX1 R`, `eX2 R`,
   `eY1 R`, `eY2 R`, `eZ R` with nonvanishing generator brackets `⁅eX1 R, eY1 R⁆ = eY1 R`,
   `⁅eX1 R, eY2 R⁆ = eY2 R`, `⁅eX1 R, eZ R⁆ = (2 : R) • eZ R`, `⁅eX2 R, eY1 R⁆ = eY2 R`,
   `⁅eX2 R, eY2 R⁆ = -eY1 R`, and `⁅eY1 R, eY2 R⁆ = eZ R`.
2. **Structural invariants and separation**: over any commutative ring `R`, `S545 R` is 3-step
   solvable (`derivedSeries_three_eq_bot`), non-nilpotent over nontrivial `R` (`not_isNilpotent`),
   has derived dimensions `3` and `1` over any field `K`, has trivial center over any field `K`
   of characteristic zero (`center_eq_bot`), and is never isomorphic to `OddHeisenberg K m`
   (`isEmpty_oddHeisenberg_lieEquiv_s545`).

## Main declarations

- `Papers.arxiv_2108_08159.S545`,
  `Papers.arxiv_2108_08159.S545.eX1`, `Papers.arxiv_2108_08159.S545.eX2`,
  `Papers.arxiv_2108_08159.S545.eY1`, `Papers.arxiv_2108_08159.S545.eY2`,
  `Papers.arxiv_2108_08159.S545.eZ`,
  `Papers.arxiv_2108_08159.S545.toFunLinearEquiv`,
  `Papers.arxiv_2108_08159.S545.basis`,
  `Papers.arxiv_2108_08159.S545.finrank_eq`.
- `Papers.arxiv_2108_08159.S545.mem_derivedSeries_one_iff`,
  `Papers.arxiv_2108_08159.S545.mem_derivedSeries_two_iff`,
  `Papers.arxiv_2108_08159.S545.finrank_derivedSeries_one`,
  `Papers.arxiv_2108_08159.S545.finrank_derivedSeries_two`,
  `Papers.arxiv_2108_08159.S545.derivedSeries_three_eq_bot`,
  `Papers.arxiv_2108_08159.S545.not_isNilpotent`,
  `Papers.arxiv_2108_08159.S545.center_eq_bot`,
  `Papers.arxiv_2108_08159.S545.lieEquivOfBasis`,
  `Papers.arxiv_2108_08159.isEmpty_oddHeisenberg_lieEquiv_s545`.

## Source correspondence

In `HieuVuHoa_Ver10.tex` (`arXiv:2108.08159`):
- Theorem 3.6 item (2) (`\label{item7}`, lines 553–557, 605):
  `Papers.arxiv_2108_08159.S545`,
  `Papers.arxiv_2108_08159.S545.lieEquivOfBasis`,
  `Papers.arxiv_2108_08159.isEmpty_oddHeisenberg_lieEquiv_s545`.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open LieAlgebra

/-! ### The 5-dimensional solvable Lie algebra (`S545 R`) -/

/-- **The 5-dimensional solvable Lie algebra** ($\mathfrak{s}_{5,45}$) over `R`.
Free of rank `5` on `eX1, eX2, eY1, eY2, eZ` with nonvanishing generator brackets
`⁅eX1, eY1⁆ = eY1`, `⁅eX1, eY2⁆ = eY2`, `⁅eX1, eZ⁆ = 2 • eZ`, `⁅eX2, eY1⁆ = eY2`,
`⁅eX2, eY2⁆ = -eY1`, and `⁅eY1, eY2⁆ = eZ`. -/
@[ext]
structure S545 (R : Type*) where
  /-- Coordinate along the scaling generator `x_1`. -/
  x1 : R
  /-- Coordinate along the rotational generator `x_2`. -/
  x2 : R
  /-- Coordinate along `y_1`. -/
  y1 : R
  /-- Coordinate along `y_2`. -/
  y2 : R
  /-- Coordinate along the second-derived generator `z = ⁅y_1, y_2⁆`. -/
  z : R

namespace S545

section ModuleStructure

/-- Componentwise scalar multiplication on `S545 R`. -/
instance {S R : Type*} [SMul S R] : SMul S (S545 R) :=
  ⟨fun s u ↦ ⟨s • u.x1, s • u.x2, s • u.y1, s • u.y2, s • u.z⟩⟩

@[simp, grind =] theorem smul_x1 {S R : Type*} [SMul S R] (s : S) (u : S545 R) :
    (s • u).x1 = s • u.x1 := rfl
@[simp, grind =] theorem smul_x2 {S R : Type*} [SMul S R] (s : S) (u : S545 R) :
    (s • u).x2 = s • u.x2 := rfl
@[simp, grind =] theorem smul_y1 {S R : Type*} [SMul S R] (s : S) (u : S545 R) :
    (s • u).y1 = s • u.y1 := rfl
@[simp, grind =] theorem smul_y2 {S R : Type*} [SMul S R] (s : S) (u : S545 R) :
    (s • u).y2 = s • u.y2 := rfl
@[simp, grind =] theorem smul_z {S R : Type*} [SMul S R] (s : S) (u : S545 R) :
    (s • u).z = s • u.z := rfl

variable {R : Type*} [AddCommGroup R]

/-- Zero element of `S545 R`. -/
instance : Zero (S545 R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
/-- Componentwise addition on `S545 R`. -/
instance : Add (S545 R) :=
  ⟨fun u v ↦ ⟨u.x1 + v.x1, u.x2 + v.x2, u.y1 + v.y1, u.y2 + v.y2, u.z + v.z⟩⟩
/-- Componentwise negation on `S545 R`. -/
instance : Neg (S545 R) := ⟨fun u ↦ ⟨-u.x1, -u.x2, -u.y1, -u.y2, -u.z⟩⟩
/-- Componentwise subtraction on `S545 R`. -/
instance : Sub (S545 R) :=
  ⟨fun u v ↦ ⟨u.x1 - v.x1, u.x2 - v.x2, u.y1 - v.y1, u.y2 - v.y2, u.z - v.z⟩⟩

@[simp, grind =] theorem zero_x1 : (0 : S545 R).x1 = 0 := rfl
@[simp, grind =] theorem zero_x2 : (0 : S545 R).x2 = 0 := rfl
@[simp, grind =] theorem zero_y1 : (0 : S545 R).y1 = 0 := rfl
@[simp, grind =] theorem zero_y2 : (0 : S545 R).y2 = 0 := rfl
@[simp, grind =] theorem zero_z : (0 : S545 R).z = 0 := rfl
@[simp, grind =] theorem add_x1 (u v : S545 R) : (u + v).x1 = u.x1 + v.x1 := rfl
@[simp, grind =] theorem add_x2 (u v : S545 R) : (u + v).x2 = u.x2 + v.x2 := rfl
@[simp, grind =] theorem add_y1 (u v : S545 R) : (u + v).y1 = u.y1 + v.y1 := rfl
@[simp, grind =] theorem add_y2 (u v : S545 R) : (u + v).y2 = u.y2 + v.y2 := rfl
@[simp, grind =] theorem add_z (u v : S545 R) : (u + v).z = u.z + v.z := rfl
@[simp, grind =] theorem neg_x1 (u : S545 R) : (-u).x1 = -u.x1 := rfl
@[simp, grind =] theorem neg_x2 (u : S545 R) : (-u).x2 = -u.x2 := rfl
@[simp, grind =] theorem neg_y1 (u : S545 R) : (-u).y1 = -u.y1 := rfl
@[simp, grind =] theorem neg_y2 (u : S545 R) : (-u).y2 = -u.y2 := rfl
@[simp, grind =] theorem neg_z (u : S545 R) : (-u).z = -u.z := rfl
@[simp, grind =] theorem sub_x1 (u v : S545 R) : (u - v).x1 = u.x1 - v.x1 := rfl
@[simp, grind =] theorem sub_x2 (u v : S545 R) : (u - v).x2 = u.x2 - v.x2 := rfl
@[simp, grind =] theorem sub_y1 (u v : S545 R) : (u - v).y1 = u.y1 - v.y1 := rfl
@[simp, grind =] theorem sub_y2 (u v : S545 R) : (u - v).y2 = u.y2 - v.y2 := rfl
@[simp, grind =] theorem sub_z (u v : S545 R) : (u - v).z = u.z - v.z := rfl

/-- Componentwise additive commutative group structure on `S545 R`. -/
instance : AddCommGroup (S545 R) :=
  Function.Injective.addCommGroup (fun u : S545 R ↦ ((u.x1, u.x2), (u.y1, u.y2, u.z)))
    (fun u v h ↦ by
      cases u; cases v; simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `S545 R`. -/
instance {S : Type*} [Semiring S] [Module S R] : Module S (S545 R) where
  one_smul u := by ext <;> simp
  mul_smul r s u := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r u v := by ext <;> simp [smul_add]
  add_smul r s u := by ext <;> simp [add_smul]
  zero_smul u := by ext <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} [CommRing R]

/-- The Lie bracket on `S545 R`. -/
instance : Bracket (S545 R) (S545 R) where
  bracket u v :=
    ⟨0, 0,
     (u.x1 * v.y1 - v.x1 * u.y1) - (u.x2 * v.y2 - v.x2 * u.y2),
     (u.x1 * v.y2 - v.x1 * u.y2) + (u.x2 * v.y1 - v.x2 * u.y1),
     2 * (u.x1 * v.z - v.x1 * u.z) + (u.y1 * v.y2 - v.y1 * u.y2)⟩

@[simp, grind =] theorem lie_x1 (u v : S545 R) : ⁅u, v⁆.x1 = 0 := rfl
@[simp, grind =] theorem lie_x2 (u v : S545 R) : ⁅u, v⁆.x2 = 0 := rfl
@[simp, grind =] theorem lie_y1 (u v : S545 R) :
    ⁅u, v⁆.y1 = (u.x1 * v.y1 - v.x1 * u.y1) - (u.x2 * v.y2 - v.x2 * u.y2) := rfl
@[simp, grind =] theorem lie_y2 (u v : S545 R) :
    ⁅u, v⁆.y2 = (u.x1 * v.y2 - v.x1 * u.y2) + (u.x2 * v.y1 - v.x2 * u.y1) := rfl
@[simp, grind =] theorem lie_z (u v : S545 R) :
    ⁅u, v⁆.z = 2 * (u.x1 * v.z - v.x1 * u.z) + (u.y1 * v.y2 - v.y1 * u.y2) := rfl

/-- Lie ring structure on `S545 R`. -/
instance : LieRing (S545 R) where
  add_lie u v w := by ext <;> simp <;> ring
  lie_add u v w := by ext <;> simp <;> ring
  lie_self u := by ext <;> simp
  leibniz_lie u v w := by ext <;> simp <;> ring

/-- `R`-Lie algebra structure on `S545 R`. -/
instance : LieAlgebra R (S545 R) where
  lie_smul r u v := by ext <;> simp <;> ring

variable (R)

/-- Canonical first basis vector `eX1 = ⟨1, 0, 0, 0, 0⟩` of `S545 R`. -/
def eX1 : S545 R := ⟨1, 0, 0, 0, 0⟩
/-- Canonical second basis vector `eX2 = ⟨0, 1, 0, 0, 0⟩` of `S545 R`. -/
def eX2 : S545 R := ⟨0, 1, 0, 0, 0⟩
/-- Canonical third basis vector `eY1 = ⟨0, 0, 1, 0, 0⟩` of `S545 R`. -/
def eY1 : S545 R := ⟨0, 0, 1, 0, 0⟩
/-- Canonical fourth basis vector `eY2 = ⟨0, 0, 0, 1, 0⟩` of `S545 R`. -/
def eY2 : S545 R := ⟨0, 0, 0, 1, 0⟩
/-- Canonical fifth basis vector `eZ = ⟨0, 0, 0, 0, 1⟩` of `S545 R`. -/
def eZ : S545 R := ⟨0, 0, 0, 0, 1⟩

theorem eX1_def : eX1 R = ⟨1, 0, 0, 0, 0⟩ := rfl
theorem eX2_def : eX2 R = ⟨0, 1, 0, 0, 0⟩ := rfl
theorem eY1_def : eY1 R = ⟨0, 0, 1, 0, 0⟩ := rfl
theorem eY2_def : eY2 R = ⟨0, 0, 0, 1, 0⟩ := rfl
theorem eZ_def : eZ R = ⟨0, 0, 0, 0, 1⟩ := rfl

@[simp] theorem lie_eX1_eX2 : ⁅eX1 R, eX2 R⁆ = 0 := by ext <;> simp [eX1_def, eX2_def]
@[simp] theorem lie_eX2_eX1 : ⁅eX2 R, eX1 R⁆ = 0 := by ext <;> simp [eX1_def, eX2_def]
@[simp] theorem lie_eX1_eY1 : ⁅eX1 R, eY1 R⁆ = eY1 R := by ext <;> simp [eX1_def, eY1_def]
@[simp] theorem lie_eY1_eX1 : ⁅eY1 R, eX1 R⁆ = -eY1 R := by ext <;> simp [eX1_def, eY1_def]
@[simp] theorem lie_eX1_eY2 : ⁅eX1 R, eY2 R⁆ = eY2 R := by ext <;> simp [eX1_def, eY2_def]
@[simp] theorem lie_eY2_eX1 : ⁅eY2 R, eX1 R⁆ = -eY2 R := by ext <;> simp [eX1_def, eY2_def]
@[simp] theorem lie_eX1_eZ : ⁅eX1 R, eZ R⁆ = (2 : R) • eZ R := by ext <;> simp [eX1_def, eZ_def]
@[simp] theorem lie_eZ_eX1 : ⁅eZ R, eX1 R⁆ = -((2 : R) • eZ R) := by ext <;> simp [eX1_def, eZ_def]
@[simp] theorem lie_eX2_eY1 : ⁅eX2 R, eY1 R⁆ = eY2 R := by
  ext <;> simp [eX2_def, eY1_def, eY2_def]
@[simp] theorem lie_eY1_eX2 : ⁅eY1 R, eX2 R⁆ = -eY2 R := by
  ext <;> simp [eX2_def, eY1_def, eY2_def]
@[simp] theorem lie_eX2_eY2 : ⁅eX2 R, eY2 R⁆ = -eY1 R := by
  ext <;> simp [eX2_def, eY1_def, eY2_def]
@[simp] theorem lie_eY2_eX2 : ⁅eY2 R, eX2 R⁆ = eY1 R := by
  ext <;> simp [eX2_def, eY1_def, eY2_def]
@[simp] theorem lie_eX2_eZ : ⁅eX2 R, eZ R⁆ = 0 := by ext <;> simp [eX2_def, eZ_def]
@[simp] theorem lie_eZ_eX2 : ⁅eZ R, eX2 R⁆ = 0 := by ext <;> simp [eX2_def, eZ_def]
@[simp] theorem lie_eY1_eY2 : ⁅eY1 R, eY2 R⁆ = eZ R := by
  ext <;> simp [eY1_def, eY2_def, eZ_def]
@[simp] theorem lie_eY2_eY1 : ⁅eY2 R, eY1 R⁆ = -eZ R := by
  ext <;> simp [eY1_def, eY2_def, eZ_def]
@[simp] theorem lie_eY1_eZ : ⁅eY1 R, eZ R⁆ = 0 := by ext <;> simp [eY1_def, eZ_def]
@[simp] theorem lie_eZ_eY1 : ⁅eZ R, eY1 R⁆ = 0 := by ext <;> simp [eY1_def, eZ_def]
@[simp] theorem lie_eY2_eZ : ⁅eY2 R, eZ R⁆ = 0 := by ext <;> simp [eY2_def, eZ_def]
@[simp] theorem lie_eZ_eY2 : ⁅eZ R, eY2 R⁆ = 0 := by ext <;> simp [eY2_def, eZ_def]

/-- Coordinate `R`-linear equivalence `S545 R ≃ₗ[R] (Fin 5 → R)`. -/
def toFunLinearEquiv : S545 R ≃ₗ[R] (Fin 5 → R) where
  toFun u := ![u.x1, u.x2, u.y1, u.y2, u.z]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

theorem toFunLinearEquiv_def (u : S545 R) :
    toFunLinearEquiv R u = ![u.x1, u.x2, u.y1, u.y2, u.z] := rfl
@[simp, grind =] theorem toFunLinearEquiv_apply (u : S545 R) :
    toFunLinearEquiv R u = ![u.x1, u.x2, u.y1, u.y2, u.z] := rfl
@[simp, grind =] theorem toFunLinearEquiv_symm_apply (v : Fin 5 → R) :
    (toFunLinearEquiv R).symm v = ⟨v 0, v 1, v 2, v 3, v 4⟩ := rfl

/-- Canonical `R`-basis `(eX1, eX2, eY1, eY2, eZ)` of `S545 R`. -/
noncomputable def basis : Module.Basis (Fin 5) R (S545 R) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv R)

theorem basis_def : basis R = Module.Basis.ofEquivFun (toFunLinearEquiv R) := rfl
@[simp] theorem basis_equivFun : (basis R).equivFun = toFunLinearEquiv R :=
  Module.Basis.equivFun_ofEquivFun _
@[simp] theorem basis_zero : basis R 0 = eX1 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [eX1_def]
@[simp] theorem basis_one : basis R 1 = eX2 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [eX2_def]
@[simp] theorem basis_two : basis R 2 = eY1 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [eY1_def]
@[simp] theorem basis_three : basis R 3 = eY2 R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [eY2_def]
@[simp] theorem basis_four : basis R 4 = eZ R := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp [eZ_def]

/-- `S545 R` is a free `R`-module of rank `5`. -/
instance : Module.Free R (S545 R) := Module.Free.of_equiv (toFunLinearEquiv R).symm
/-- `S545 R` is a finite `R`-module. -/
instance : Module.Finite R (S545 R) := Module.Finite.equiv (toFunLinearEquiv R).symm
/-- `S545 R` is nontrivial whenever `R` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (S545 R) := (toFunLinearEquiv R).symm.injective.nontrivial

/-- `S545 R` has rank `5` over any commutative ring with the strong rank condition. -/
@[simp] theorem finrank_eq [StrongRankCondition R] : Module.finrank R (S545 R) = 5 := by
  rw [(toFunLinearEquiv R).finrank_eq, Module.finrank_fin_fun]

variable {R}

/-- Exact coordinate characterization of the first derived ideal of `S545 R`:
`u ∈ derivedSeries R (S545 R) 1 ↔ u.x1 = 0 ∧ u.x2 = 0`. -/
theorem mem_derivedSeries_one_iff (u : S545 R) :
    u ∈ derivedSeries R (S545 R) 1 ↔ u.x1 = 0 ∧ u.x2 = 0 := by
  constructor
  · intro hu
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    refine Submodule.span_induction (p := fun w _ ↦ w.x1 = 0 ∧ w.x2 = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, -, b, -, rfl⟩; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rintro a b _ _ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩; simp [ha1, ha2, hb1, hb2]
    · rintro r a _ ⟨ha1, ha2⟩; simp [ha1, ha2]
  · rintro ⟨hx1, hx2⟩
    have hu : u = u.y1 • ⁅eX1 R, eY1 R⁆ + u.y2 • ⁅eX1 R, eY2 R⁆ + u.z • ⁅eY1 R, eY2 R⁆ := by
      rw [lie_eX1_eY1, lie_eX1_eY2, lie_eY1_eY2]
      ext <;> simp [eY1_def, eY2_def, eZ_def, hx1, hx2]
    rw [hu, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact add_mem
      (add_mem (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
        (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial)))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))

/-- Exact coordinate characterization of the second derived ideal of `S545 R`:
`u ∈ derivedSeries R (S545 R) 2 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.y1 = 0 ∧ u.y2 = 0`. -/
theorem mem_derivedSeries_two_iff (u : S545 R) :
    u ∈ derivedSeries R (S545 R) 2 ↔ u.x1 = 0 ∧ u.x2 = 0 ∧ u.y1 = 0 ∧ u.y2 = 0 := by
  constructor
  · intro hu
    rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    refine Submodule.span_induction
      (p := fun w _ ↦ w.x1 = 0 ∧ w.x2 = 0 ∧ w.y1 = 0 ∧ w.y2 = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨ha1, ha2⟩ := (mem_derivedSeries_one_iff a).mp ha
      obtain ⟨hb1, hb2⟩ := (mem_derivedSeries_one_iff b).mp hb
      simp [ha1, ha2, hb1, hb2]
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro a b _ _ ⟨ha1, ha2, hay1, hay2⟩ ⟨hb1, hb2, hby1, hby2⟩
      simp [ha1, ha2, hay1, hay2, hb1, hb2, hby1, hby2]
    · rintro r a _ ⟨ha1, ha2, hay1, hay2⟩; simp [ha1, ha2, hay1, hay2]
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    have heY1 : eY1 R ∈ derivedSeries R (S545 R) 1 := (mem_derivedSeries_one_iff _).mpr ⟨rfl, rfl⟩
    have heY2 : eY2 R ∈ derivedSeries R (S545 R) 1 := (mem_derivedSeries_one_iff _).mpr ⟨rfl, rfl⟩
    have hu : u = u.z • ⁅eY1 R, eY2 R⁆ := by
      rw [lie_eY1_eY2]; ext <;> simp [eZ_def, hx1, hx2, hy1, hy2]
    rw [hu, derivedSeries_def, derivedSeriesOfIdeal_succ]
    exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie heY1 heY2)

variable (R)

/-- The first derived ideal of `S545 R` is linearly isomorphic to `Fin 3 → R`. -/
def derivedSeriesOneEquivFun : derivedSeries R (S545 R) 1 ≃ₗ[R] (Fin 3 → R) where
  toFun u := ![u.1.y1, u.1.y2, u.1.z]
  invFun v := ⟨⟨0, 0, v 0, v 1, v 2⟩, (mem_derivedSeries_one_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv u := Subtype.ext <| by
    obtain ⟨hx1, hx2⟩ := (mem_derivedSeries_one_iff u.1).mp u.2; ext <;> simp [hx1, hx2]
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- Over any field `K`, the first derived ideal of `S545 K` has dimension `3`. -/
theorem finrank_derivedSeries_one (K : Type*) [Field K] :
    Module.finrank K (derivedSeries K (S545 K) 1) = 3 := by
  rw [(derivedSeriesOneEquivFun K).finrank_eq, Module.finrank_fin_fun]

/-- The second derived ideal of `S545 R` is linearly isomorphic to `R`. -/
def derivedSeriesTwoEquiv : derivedSeries R (S545 R) 2 ≃ₗ[R] R where
  toFun u := u.1.z
  invFun r := ⟨⟨0, 0, 0, 0, r⟩, (mem_derivedSeries_two_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
  left_inv u := Subtype.ext <| by
    obtain ⟨hx1, hx2, hy1, hy2⟩ := (mem_derivedSeries_two_iff u.1).mp u.2
    ext <;> simp [hx1, hx2, hy1, hy2]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over any field `K`, the second derived ideal of `S545 K` has dimension `1`. -/
theorem finrank_derivedSeries_two (K : Type*) [Field K] :
    Module.finrank K (derivedSeries K (S545 K) 2) = 1 := by
  rw [(derivedSeriesTwoEquiv K).finrank_eq, Module.finrank_self]

/-- The third derived ideal of `S545 R` vanishes over any commutative ring `R`. -/
theorem derivedSeries_three_eq_bot : derivedSeries R (S545 R) 3 = ⊥ := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
  intro u hu v hv
  obtain ⟨hux1, hux2, huy1, huy2⟩ := (mem_derivedSeries_two_iff u).mp hu
  obtain ⟨hvx1, hvx2, hvy1, hvy2⟩ := (mem_derivedSeries_two_iff v).mp hv
  ext <;> simp [hux1, hux2, huy1, huy2, hvx1, hvx2, hvy1, hvy2]

/-- `S545 R` is solvable (of derived length at most `3`). -/
instance instIsSolvable : LieAlgebra.IsSolvable (S545 R) :=
  LieAlgebra.IsSolvable.mk (R := R) (derivedSeries_three_eq_bot R)

private lemma eY1_mem_lowerCentralSeries (k : ℕ) :
    eY1 R ∈ LieModule.lowerCentralSeries R (S545 R) (S545 R) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, ← lie_eX1_eY1 R]
    exact LieSubmodule.lie_mem_lie trivial ih

/-- Over any nontrivial commutative ring `R`, `S545 R` is not nilpotent. -/
theorem not_isNilpotent [Nontrivial R] : ¬ LieRing.IsNilpotent (S545 R) := by
  intro h
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff R _ _).mp h
  have hmem := eY1_mem_lowerCentralSeries R k
  rw [hk, LieSubmodule.mem_bot] at hmem
  exact one_ne_zero (congrArg y1 hmem)

/-- Over any field `K` of characteristic zero, the center of `S545 K` is trivial. -/
@[simp] theorem center_eq_bot (K : Type*) [Field K] [CharZero K] : center K (S545 K) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [LieModule.mem_maxTrivSubmodule] at hu
  have hY1 := hu (eY1 K)
  have hx1 : u.x1 = 0 := by simpa [eY1_def] using congrArg y1 hY1
  have hx2 : u.x2 = 0 := by simpa [eY1_def] using congrArg y2 hY1
  have hy2 : u.y2 = 0 := by simpa [eY1_def] using congrArg z hY1
  have hy1 : u.y1 = 0 := neg_eq_zero.mp (by simpa [eY2_def] using congrArg z (hu (eY2 K)))
  have hz2 : 2 * u.z = 0 := neg_eq_zero.mp (by simpa [eX1_def] using congrArg z (hu (eX1 K)))
  have hz : u.z = 0 := by
    simpa [inv_mul_cancel_left₀ (two_ne_zero : (2 : K) ≠ 0)] using congrArg ((2 : K)⁻¹ * ·) hz2
  rw [LieSubmodule.mem_bot]
  ext <;> simp [hx1, hx2, hy1, hy2, hz]

variable {R}

/-- **Universal basis recognition for `S545 R`**: any `R`-Lie algebra `L` admitting a `Fin 5`-basis
`(b 0, b 1, b 2, b 3, b 4)` satisfying the 10 upper-triangle bracket relations of
`(x_1, x_2, y_1, y_2, z)` is isomorphic to `S545 R`. -/
noncomputable def lieEquivOfBasis {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis (Fin 5) R L)
    (h01 : ⁅b 0, b 1⁆ = 0) (h02 : ⁅b 0, b 2⁆ = b 2)
    (h03 : ⁅b 0, b 3⁆ = b 3) (h04 : ⁅b 0, b 4⁆ = (2 : R) • b 4)
    (h12 : ⁅b 1, b 2⁆ = b 3) (h13 : ⁅b 1, b 3⁆ = -b 2) (h14 : ⁅b 1, b 4⁆ = 0)
    (h23 : ⁅b 2, b 3⁆ = b 4) (h24 : ⁅b 2, b 4⁆ = 0) (h34 : ⁅b 3, b 4⁆ = 0) :
    S545 R ≃ₗ⁅R⁆ L :=
  { (basis R).equiv b (Equiv.refl _) with
    map_lie' {u v} :=
      have heY1 : (basis R).equiv b (Equiv.refl _) (eY1 R) = b 2 := by
        rw [← basis_two R, Module.Basis.equiv_apply, Equiv.refl_apply]
      have heY2 : (basis R).equiv b (Equiv.refl _) (eY2 R) = b 3 := by
        rw [← basis_three R, Module.Basis.equiv_apply, Equiv.refl_apply]
      have heZ : (basis R).equiv b (Equiv.refl _) (eZ R) = b 4 := by
        rw [← basis_four R, Module.Basis.equiv_apply, Equiv.refl_apply]
      basis_equiv_map_lie_of_lt (basis R) b (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd hij (by decide)
          | simp [heY1, heY2, heZ, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]) u v }

theorem lieEquivOfBasis_def {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis (Fin 5) R L) (h01 h02 h03 h04 h12 h13 h14 h23 h24 h34) (u : S545 R) :
    lieEquivOfBasis b h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 u =
      (basis R).equiv b (Equiv.refl _) u := rfl

@[simp] theorem lieEquivOfBasis_eX1 {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis (Fin 5) R L) (h01 h02 h03 h04 h12 h13 h14 h23 h24 h34) :
    lieEquivOfBasis b h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (eX1 R) = b 0 := by
  rw [lieEquivOfBasis_def, ← basis_zero R, Module.Basis.equiv_apply, Equiv.refl_apply]

@[simp] theorem lieEquivOfBasis_eX2 {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis (Fin 5) R L) (h01 h02 h03 h04 h12 h13 h14 h23 h24 h34) :
    lieEquivOfBasis b h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (eX2 R) = b 1 := by
  rw [lieEquivOfBasis_def, ← basis_one R, Module.Basis.equiv_apply, Equiv.refl_apply]

@[simp] theorem lieEquivOfBasis_eY1 {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis (Fin 5) R L) (h01 h02 h03 h04 h12 h13 h14 h23 h24 h34) :
    lieEquivOfBasis b h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (eY1 R) = b 2 := by
  rw [lieEquivOfBasis_def, ← basis_two R, Module.Basis.equiv_apply, Equiv.refl_apply]

@[simp] theorem lieEquivOfBasis_eY2 {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis (Fin 5) R L) (h01 h02 h03 h04 h12 h13 h14 h23 h24 h34) :
    lieEquivOfBasis b h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (eY2 R) = b 3 := by
  rw [lieEquivOfBasis_def, ← basis_three R, Module.Basis.equiv_apply, Equiv.refl_apply]

@[simp] theorem lieEquivOfBasis_eZ {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis (Fin 5) R L) (h01 h02 h03 h04 h12 h13 h14 h23 h24 h34) :
    lieEquivOfBasis b h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (eZ R) = b 4 := by
  rw [lieEquivOfBasis_def, ← basis_four R, Module.Basis.equiv_apply, Equiv.refl_apply]

@[simp] theorem lieEquivOfBasis_symm_apply_basis {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis (Fin 5) R L) (h01 h02 h03 h04 h12 h13 h14 h23 h24 h34) (i : Fin 5) :
    (lieEquivOfBasis b h01 h02 h03 h04 h12 h13 h14 h23 h24 h34).symm (b i) = basis R i := by
  apply EquivLike.injective (lieEquivOfBasis b h01 h02 h03 h04 h12 h13 h14 h23 h24 h34)
  rw [LieEquiv.apply_symm_apply, lieEquivOfBasis_def, Module.Basis.equiv_apply, Equiv.refl_apply]

end LieStructure

end S545

/-- Over any field `K` of characteristic zero, `OddHeisenberg K m` is never isomorphic to
`S545 K` as a `K`-Lie algebra (the former has nontrivial center while the latter is centerless). -/
theorem isEmpty_oddHeisenberg_lieEquiv_s545 (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    IsEmpty (OddHeisenberg K m ≃ₗ⁅K⁆ S545 K) := by
  refine ⟨fun e ↦ ?_⟩
  have hz_ne : OddHeisenberg.genZ K m ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrArg OddHeisenberg.z h)
  have hmem : e (OddHeisenberg.genZ K m) ∈ center K (S545 K) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    rw [← e.apply_symm_apply y, ← LieEquiv.map_lie, OddHeisenberg.lie_genZ, map_zero]
  rw [S545.center_eq_bot K, LieSubmodule.mem_bot] at hmem
  exact hz_ne (e.injective (hmem.trans (map_zero e).symm))

end Papers.arxiv_2108_08159
