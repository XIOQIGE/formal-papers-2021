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

public import Papers.arxiv_2112_00276.PGL2SevenSporadic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sub-Orbit Decomposition `[1, 1, 1, 7, 7, 7]` and `Sym(4)` Complement in `PGL(2, 7)`

This module develops the sub-orbit decomposition of `PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14` and the
regular `Sym(4)` complement inside `PGL(2, ZMod 7)` for the sporadic `(14, 8)`-regular graph of
order `24` in Conder, Schillewaert, and Verret, *Parameters for certain locally-regular graphs*
(`arXiv:2112.00276v1`), proved under standard Lean axioms:

1. **Sub-orbit decomposition `[1, 1, 1, 7, 7, 7]` on `PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14`**:
   Explicit enumeration of the `3` sub-orbits of length `1` (`pgl2_7LenOneSubOrbit : Fin 3 → ...`)
   and the `3` self-paired sub-orbits of length `7` (`pgl2_7LenSevenSubOrbit : Fin 3 → ...`),
   partitioning `SubOrbitSet pgl2_7Subgroup14` into `6` sub-orbits.

2. **Regular `Sym(4)` complement inside `PGL(2, ZMod 7)`**:
   Explicit injective homomorphism `sym4ToPGL : Equiv.Perm (Fin 4) →* PGL(2, ZMod 7)` whose image
   meets `pgl2_7Subgroup14` trivially and induces a left-`Equiv.Perm (Fin 4)`-equivariant
   bijection `sym4EquivPGLCoset : Equiv.Perm (Fin 4) ≃ (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)`.

## Main declarations

- `Papers.arxiv_2112_00276.pgl2_7CubeRoot`,
  `Papers.arxiv_2112_00276.pgl2_7LenOneRep`,
  `Papers.arxiv_2112_00276.pgl2_7LenOneSubOrbit`,
  `Papers.arxiv_2112_00276.pgl2_7LenSevenRep`,
  `Papers.arxiv_2112_00276.pgl2_7LenSevenSubOrbit`,
  `Papers.arxiv_2112_00276.ncard_pgl2_7LenOneSubOrbit`,
  `Papers.arxiv_2112_00276.ncard_pgl2_7LenSevenSubOrbit`,
  `Papers.arxiv_2112_00276.isSelfPairedSubOrbit_pgl2_7LenSevenSubOrbit`,
  `Papers.arxiv_2112_00276.subOrbitSet_pgl2_7Subgroup14_eq_range_union`,
  `Papers.arxiv_2112_00276.ncard_subOrbitSet_pgl2_7Subgroup14`.
- `Papers.arxiv_2112_00276.sym4ToPGL`,
  `Papers.arxiv_2112_00276.injective_sym4ToPGL`,
  `Papers.arxiv_2112_00276.sym4ToPGL_disjoint_subgroup14`,
  `Papers.arxiv_2112_00276.sym4EquivPGLCoset`,
  `Papers.arxiv_2112_00276.sym4EquivPGLCoset_mul`.

## Source correspondence

`main.tex` (Section 5, ):
-  (lines 395--401): `pgl2_7LenOneSubOrbit`, `pgl2_7LenSevenSubOrbit`,
  `isSelfPairedSubOrbit_pgl2_7LenSevenSubOrbit`, `subOrbitSet_pgl2_7Subgroup14_eq_range_union`,
  `ncard_subOrbitSet_pgl2_7Subgroup14`, `sym4ToPGL`, `sym4EquivPGLCoset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00276

open scoped Matrix MatrixGroups

local instance instFactPrimeSevenSub : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Sub-Orbit Decomposition `[1, 1, 1, 7, 7, 7]` on `PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14` -/

section SubOrbitDecomposition24

/-- Elements `![1, 4, 2]` of `CubeRoot7`, ordered so `(pgl2_7CubeRoot i).1 ^ 2` gives `1, 2, 4`
respectively. -/
@[expose]
def pgl2_7CubeRoot : Fin 3 → CubeRoot7
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨2, by decide⟩

/-- The enumeration `pgl2_7CubeRoot : Fin 3 → CubeRoot7` is injective. -/
theorem injective_pgl2_7CubeRoot : Function.Injective pgl2_7CubeRoot := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (congrArg Subtype.val h) (by decide)
  · exact absurd (congrArg Subtype.val h) (by decide)
  · exact absurd (congrArg Subtype.val h) (by decide)
  · rfl
  · exact absurd (congrArg Subtype.val h) (by decide)
  · exact absurd (congrArg Subtype.val h) (by decide)
  · exact absurd (congrArg Subtype.val h) (by decide)
  · rfl

private lemma exists_pgl2_7CubeRoot (q : CubeRoot7) : ∃ i : Fin 3, pgl2_7CubeRoot i = q := by
  have hmem : ∀ x : CubeRoot7, x = pgl2_7CubeRoot 0 ∨ x = pgl2_7CubeRoot 1 ∨
      x = pgl2_7CubeRoot 2 := by
    decide
  rcases hmem q with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- Representatives in `PGL(2, ZMod 7)` for the `3` sub-orbits of length `1`. -/
def pgl2_7LenOneRep : Fin 3 → PGL(2, ZMod 7)
  | 0 => upperPGL 1 0
  | 1 => upperPGL (Units.mk0 3 (by decide)) 0
  | 2 => upperPGL (Units.mk0 2 (by decide)) 0

private lemma pgl2_7LenOneRep_smul_baseModel24 (i : Fin 3) :
    pgl2_7LenOneRep i • baseModel24 = (ptInf7, pgl2_7CubeRoot i) := by
  fin_cases i
  · change upperPGL 1 0 • baseModel24 = (ptInf7, pgl2_7CubeRoot 0)
    rw [upperPGL_smul_baseModel24]
    exact Prod.ext rfl (Subtype.ext (by
      rw [sqToCubeRoot7_ne_zero (by decide)]
      decide))
  · change upperPGL (Units.mk0 3 (by decide)) 0 • baseModel24 = (ptInf7, pgl2_7CubeRoot 1)
    rw [upperPGL_smul_baseModel24]
    exact Prod.ext rfl (Subtype.ext (by
      rw [sqToCubeRoot7_ne_zero (by decide)]
      change (((3 : ZMod 7) ^ 2) ^ 2) = 4
      decide))
  · change upperPGL (Units.mk0 2 (by decide)) 0 • baseModel24 = (ptInf7, pgl2_7CubeRoot 2)
    rw [upperPGL_smul_baseModel24]
    exact Prod.ext rfl (Subtype.ext (by
      rw [sqToCubeRoot7_ne_zero (by decide)]
      change (((2 : ZMod 7) ^ 2) ^ 2) = 2
      decide))

/-- The `3` sub-orbits of length `1` of `pgl2_7Subgroup14` on
`PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14`. -/
def pgl2_7LenOneSubOrbit (i : Fin 3) : Set (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :=
  MulAction.orbit pgl2_7Subgroup14 (pgl2_7LenOneRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)

/-- Definitional characterization of `pgl2_7LenOneSubOrbit` as an orbit of `pgl2_7Subgroup14`. -/
theorem pgl2_7LenOneSubOrbit_def (i : Fin 3) :
    pgl2_7LenOneSubOrbit i =
      MulAction.orbit pgl2_7Subgroup14
        (pgl2_7LenOneRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) := by
  rfl

private lemma mem_pgl2_7LenOneSubOrbit_iff (i : Fin 3)
    (q : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :
    q ∈ pgl2_7LenOneSubOrbit i ↔ pgl2_7CosetEquivModel24 q = (ptInf7, pgl2_7CubeRoot i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨h, hh⟩, rfl⟩
    change pgl2_7CosetEquivModel24 (h • (pgl2_7LenOneRep i :
      PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)) = _
    rw [pgl2_7CosetEquivModel24_smul, pgl2_7CosetEquivModel24_mk, pgl2_7LenOneRep_smul_baseModel24]
    obtain ⟨x, rfl⟩ := hh
    cases x with
    | r b =>
      rw [pgl2_7DihedralHom_r]
      exact upperPGL_smul_ptInf7_pair 1 b (pgl2_7CubeRoot i) (Or.inl rfl)
    | sr b =>
      rw [pgl2_7DihedralHom_sr]
      exact upperPGL_smul_ptInf7_pair (-1) (-b) (pgl2_7CubeRoot i) (Or.inr rfl)
  · intro hq
    have hsm : pgl2_7CosetEquivModel24 q =
        pgl2_7CosetEquivModel24 (pgl2_7LenOneRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) := by
      rw [hq, pgl2_7CosetEquivModel24_mk, pgl2_7LenOneRep_smul_baseModel24]
    have hq_eq : q = (pgl2_7LenOneRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :=
      pgl2_7CosetEquivModel24.injective hsm
    rw [hq_eq]
    exact MulAction.mem_orbit_self _

/-- Every `pgl2_7LenOneSubOrbit i` belongs to `SubOrbitSet pgl2_7Subgroup14`. -/
theorem pgl2_7LenOneSubOrbit_mem_subOrbitSet (i : Fin 3) :
    pgl2_7LenOneSubOrbit i ∈ SubOrbitSet pgl2_7Subgroup14 := ⟨_, rfl⟩

/-- The `3` length-`1` sub-orbits `pgl2_7LenOneSubOrbit i` are pairwise distinct. -/
theorem injective_pgl2_7LenOneSubOrbit : Function.Injective pgl2_7LenOneSubOrbit := by
  intro i j h
  have hmem : (pgl2_7LenOneRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈
      pgl2_7LenOneSubOrbit j := by
    rw [← h]; exact MulAction.mem_orbit_self _
  rw [mem_pgl2_7LenOneSubOrbit_iff, pgl2_7CosetEquivModel24_mk,
    pgl2_7LenOneRep_smul_baseModel24] at hmem
  exact injective_pgl2_7CubeRoot (congrArg Prod.snd hmem)

/-- Cardinality `1` of each `pgl2_7LenOneSubOrbit i`. -/
theorem ncard_pgl2_7LenOneSubOrbit (i : Fin 3) : (pgl2_7LenOneSubOrbit i).ncard = 1 := by
  have heq : pgl2_7LenOneSubOrbit i =
      {(pgl2_7LenOneRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)} := by
    ext q
    rw [mem_pgl2_7LenOneSubOrbit_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ pgl2_7CosetEquivModel24.injective
      (h.trans (by rw [pgl2_7CosetEquivModel24_mk, pgl2_7LenOneRep_smul_baseModel24])),
      fun h ↦ by rw [h, pgl2_7CosetEquivModel24_mk, pgl2_7LenOneRep_smul_baseModel24]⟩
  rw [heq, Set.ncard_singleton]

/-- Representatives in `PGL(2, ZMod 7)` for the `3` self-paired sub-orbits of length `7`. -/
def pgl2_7LenSevenRep : Fin 3 → PGL(2, ZMod 7)
  | 0 => Matrix.ProjGenLinGroup.mk (gl2Of 0 (-1) 1 0 (by decide))
  | 1 => Matrix.ProjGenLinGroup.mk (gl2Of 0 (-1) 3 0 (by decide))
  | 2 => Matrix.ProjGenLinGroup.mk (gl2Of 0 (-1) 2 0 (by decide))

/-- Point `(0 : 1)` on `ProjLine7`. -/
@[expose]
def ptZero7 : ProjLine7 := ⟨![0, 1], Or.inl rfl⟩

/-- First homogeneous coordinate of `ptZero7`. -/
@[simp]
theorem ptZero7_val_zero : ptZero7.1 0 = 0 := by rfl

/-- Second homogeneous coordinate of `ptZero7`. -/
@[simp]
theorem ptZero7_val_one : ptZero7.1 1 = 1 := by rfl

private lemma pgl2_7LenSevenRep_smul_baseModel24 (i : Fin 3) :
    pgl2_7LenSevenRep i • baseModel24 = (ptZero7, pgl2_7CubeRoot i) := by
  have hstep : ∀ (c : ZMod 7) (hc : 0 * 0 - (-1) * c ≠ 0), c ≠ 0 →
      Matrix.ProjGenLinGroup.mk (gl2Of 0 (-1) c 0 hc) • baseModel24 =
        (ptZero7, sqToCubeRoot7 (c ^ 2)) := by
    intro c hc hc0
    have hmul : (gl2Of 0 (-1) c 0 hc : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ ptInf7.1 =
        c • ptZero7.1 := by
      ext k; fin_cases k <;> simp [gl2Of_val, Matrix.mulVec, dotProduct]
    have hns : normScale7 (c • ptZero7.1) = c⁻¹ := by
      rw [normScale7_def]
      simp [hc0]
    apply Prod.ext
    · apply Subtype.ext
      rw [pgl2_smul_fst, pgl2_mk_smul_projLine7_val]
      change normScale7 ((gl2Of 0 (-1) c 0 hc : Matrix _ _ _) *ᵥ ptInf7.1) •
          ((gl2Of 0 (-1) c 0 hc : Matrix _ _ _) *ᵥ ptInf7.1) = ptZero7.1
      rw [hmul, hns, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    · rw [pgl2_mk_smul_cosetModel24_snd]
      apply Subtype.ext
      have hsc : gl2ActScale (gl2Of 0 (-1) c 0 hc) ptInf7 = c ^ 2 := by
        change (normScale7 ((gl2Of 0 (-1) c 0 hc : Matrix _ _ _) *ᵥ ptInf7.1))⁻¹ *
          ((gl2Of 0 (-1) c 0 hc).det : ZMod 7) = c ^ 2
        have hdet : ((gl2Of 0 (-1) c 0 hc).det : ZMod 7) = c := by
          rw [gl2Of_val_det]
          ring
        rw [hmul, hns, inv_inv, hdet, sq]
      change (sqToCubeRoot7 (gl2ActScale (gl2Of 0 (-1) c 0 hc) ptInf7)).1 * 1 =
        (sqToCubeRoot7 (c ^ 2)).1
      rw [hsc, mul_one]
  fin_cases i
  · change Matrix.ProjGenLinGroup.mk (gl2Of 0 (-1) 1 0 _) • baseModel24 =
      (ptZero7, pgl2_7CubeRoot 0)
    rw [hstep 1 (by decide) (by decide)]
    exact Prod.ext rfl (Subtype.ext (by rw [sqToCubeRoot7_ne_zero (by decide)]; decide))
  · change Matrix.ProjGenLinGroup.mk (gl2Of 0 (-1) 3 0 _) • baseModel24 =
      (ptZero7, pgl2_7CubeRoot 1)
    rw [hstep 3 (by decide) (by decide)]
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [sqToCubeRoot7_ne_zero (by decide)]
    change (((3 : ZMod 7) ^ 2) ^ 2) = 4
    decide
  · change Matrix.ProjGenLinGroup.mk (gl2Of 0 (-1) 2 0 _) • baseModel24 =
      (ptZero7, pgl2_7CubeRoot 2)
    rw [hstep 2 (by decide) (by decide)]
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [sqToCubeRoot7_ne_zero (by decide)]
    change (((2 : ZMod 7) ^ 2) ^ 2) = 2
    decide

/-- The `3` self-paired sub-orbits of length `7` of `pgl2_7Subgroup14` on
`PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14`. -/
def pgl2_7LenSevenSubOrbit (i : Fin 3) : Set (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :=
  MulAction.orbit pgl2_7Subgroup14 (pgl2_7LenSevenRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)

/-- Definitional characterization of `pgl2_7LenSevenSubOrbit` as an orbit of `pgl2_7Subgroup14`. -/
theorem pgl2_7LenSevenSubOrbit_def (i : Fin 3) :
    pgl2_7LenSevenSubOrbit i =
      MulAction.orbit pgl2_7Subgroup14
        (pgl2_7LenSevenRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) := by
  rfl

/-- Action of `upperPGL a b` (with `a ∈ {1, -1}`) on affine fiber points `((x : 1), q)` of
`CosetModel24`. -/
theorem upperPGL_smul_finPoint (a : (ZMod 7)ˣ) (b x : ZMod 7) (q : CubeRoot7)
    (ha : a = 1 ∨ a = -1) :
    upperPGL a b • ((⟨![x, 1], Or.inl rfl⟩ : ProjLine7), q) =
      ((⟨![(a : ZMod 7) * x + b, 1], Or.inl rfl⟩ : ProjLine7), q) := by
  let px : ProjLine7 := ⟨![x, 1], Or.inl rfl⟩
  let py : ProjLine7 := ⟨![(a : ZMod 7) * x + b, 1], Or.inl rfl⟩
  have hmul : (gl2Of a b 0 1 (by simp) : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ px.1 = py.1 := by
    ext k; fin_cases k <;> simp [gl2Of_val, px, py, Matrix.mulVec, dotProduct]
  apply Prod.ext
  · apply Subtype.ext
    rw [pgl2_smul_fst, upperPGL_def, pgl2_mk_smul_projLine7_val]
    change normScale7 ((gl2Of a b 0 1 (by simp) : Matrix _ _ _) *ᵥ px.1) •
        ((gl2Of a b 0 1 (by simp) : Matrix _ _ _) *ᵥ px.1) = py.1
    rw [hmul, normScale7_projLine7 py, one_smul]
  · rw [upperPGL_def, pgl2_mk_smul_cosetModel24_snd]
    have hsc : gl2ActScale (gl2Of a b 0 1 (by simp)) px = (a : ZMod 7) := by
      change (normScale7 ((gl2Of a b 0 1 (by simp) : Matrix _ _ _) *ᵥ px.1))⁻¹ *
        ((gl2Of a b 0 1 (by simp)).det : ZMod 7) = (a : ZMod 7)
      rw [hmul, normScale7_projLine7 py, inv_one, one_mul, gl2Of_val_det]
      ring
    change cubeRoot7Mul (sqToCubeRoot7 (gl2ActScale (gl2Of a b 0 1 (by simp)) px)) q = q
    rw [hsc]
    rcases ha with rfl | rfl
    · apply Subtype.ext; revert q; decide
    · apply Subtype.ext; revert q; decide

/-- Characterization of membership in `pgl2_7LenSevenSubOrbit i` via `CosetModel24` coordinates. -/
theorem mem_pgl2_7LenSevenSubOrbit_iff (i : Fin 3)
    (q : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :
    q ∈ pgl2_7LenSevenSubOrbit i ↔
      (pgl2_7CosetEquivModel24 q).1 ≠ ptInf7 ∧
        (pgl2_7CosetEquivModel24 q).2 = pgl2_7CubeRoot i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨h, hh⟩, rfl⟩
    dsimp only
    have hsmul : (⟨h, hh⟩ : pgl2_7Subgroup14) •
        (pgl2_7LenSevenRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) =
        h • (pgl2_7LenSevenRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) := rfl
    rw [hsmul, pgl2_7CosetEquivModel24_smul, pgl2_7CosetEquivModel24_mk,
      pgl2_7LenSevenRep_smul_baseModel24]
    obtain ⟨x, rfl⟩ := hh
    cases x with
    | r b =>
      rw [pgl2_7DihedralHom_r]
      have hact := upperPGL_smul_finPoint 1 b 0 (pgl2_7CubeRoot i) (Or.inl rfl)
      change upperPGL 1 b • (ptZero7, pgl2_7CubeRoot i) = _ at hact
      rw [hact]
      exact ⟨(ne_ptInf7_iff _).mpr rfl, rfl⟩
    | sr b =>
      rw [pgl2_7DihedralHom_sr]
      have hact := upperPGL_smul_finPoint (-1) (-b) 0 (pgl2_7CubeRoot i) (Or.inr rfl)
      change upperPGL (-1) (-b) • (ptZero7, pgl2_7CubeRoot i) = _ at hact
      rw [hact]
      exact ⟨(ne_ptInf7_iff _).mpr rfl, rfl⟩
  · rintro ⟨hne, hq⟩
    have hq' : (pgl2_7CosetEquivModel24 q).2 = pgl2_7CubeRoot i := hq
    let p := (pgl2_7CosetEquivModel24 q).1
    have hp1 : p.1 1 = 1 := (ne_ptInf7_iff p).mp hne
    have hp_eq : p = ⟨![p.1 0, 1], Or.inl rfl⟩ := Subtype.ext <| by
      ext k; fin_cases k <;> simp [hp1]
    let h : PGL(2, ZMod 7) := upperPGL 1 (p.1 0)
    have hh : h ∈ pgl2_7Subgroup14 := ⟨DihedralGroup.r (p.1 0), pgl2_7DihedralHom_r _⟩
    have hsm : pgl2_7CosetEquivModel24 ((⟨h, hh⟩ : pgl2_7Subgroup14) • (pgl2_7LenSevenRep i :
        PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)) = pgl2_7CosetEquivModel24 q := by
      change pgl2_7CosetEquivModel24 (h • (pgl2_7LenSevenRep i :
        PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)) = _
      rw [pgl2_7CosetEquivModel24_smul, pgl2_7CosetEquivModel24_mk,
        pgl2_7LenSevenRep_smul_baseModel24]
      have hact := upperPGL_smul_finPoint 1 (p.1 0) 0 (pgl2_7CubeRoot i) (Or.inl rfl)
      change h • (ptZero7, pgl2_7CubeRoot i) = _ at hact
      rw [hact, Units.val_one, mul_zero, zero_add, ← hp_eq]
      exact Prod.ext rfl hq'.symm
    have hq_eq : q = (⟨h, hh⟩ : pgl2_7Subgroup14) •
        (pgl2_7LenSevenRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :=
      pgl2_7CosetEquivModel24.injective hsm.symm
    rw [hq_eq]
    exact ⟨⟨h, hh⟩, rfl⟩

/-- Characterization of membership in `pgl2_7LenSevenSubOrbit i` via the projective invariant
`invRatio24`. -/
theorem mem_pgl2_7LenSevenSubOrbit_iff_invRatio (i : Fin 3)
    (q : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :
    q ∈ pgl2_7LenSevenSubOrbit i ↔
      invRatio24 baseModel24 (pgl2_7CosetEquivModel24 q) = (pgl2_7CubeRoot i).1 ^ 2 := by
  rw [mem_pgl2_7LenSevenSubOrbit_iff]
  obtain ⟨p, r⟩ := pgl2_7CosetEquivModel24 q
  dsimp
  rw [invRatio24_baseModel24_left]
  refine ⟨fun ⟨hne, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hp1 : p.1 1 = 1 := (ne_ptInf7_iff p).mp hne
    rw [hp1, one_pow, one_mul, hr]
  · have hp1 : p.1 1 = 1 := by
      rcases p.2 with h1 | ⟨h1, _⟩
      · exact h1
      · exfalso
        rw [h1] at h
        have h0' : (0 : ZMod 7) = (pgl2_7CubeRoot i).1 ^ 2 := by simpa using h
        have hno : ∀ k : Fin 3, (0 : ZMod 7) = (pgl2_7CubeRoot k).1 ^ 2 → False := by decide
        exact hno i h0'
    have hne : p ≠ ptInf7 := (ne_ptInf7_iff p).mpr hp1
    rw [hp1, one_pow, one_mul] at h
    have hr_eq : r = pgl2_7CubeRoot i := by
      have hsq : ∀ (x y : CubeRoot7), x.1 ^ 2 = y.1 ^ 2 → x = y := by decide
      exact hsq r (pgl2_7CubeRoot i) h
    exact ⟨hne, hr_eq⟩

/-- Every `pgl2_7LenSevenSubOrbit i` belongs to `SubOrbitSet pgl2_7Subgroup14`. -/
theorem pgl2_7LenSevenSubOrbit_mem_subOrbitSet (i : Fin 3) :
    pgl2_7LenSevenSubOrbit i ∈ SubOrbitSet pgl2_7Subgroup14 := ⟨_, rfl⟩

/-- The `3` length-`7` sub-orbits `pgl2_7LenSevenSubOrbit i` are pairwise distinct. -/
theorem injective_pgl2_7LenSevenSubOrbit : Function.Injective pgl2_7LenSevenSubOrbit := by
  intro i j h
  have hmem : (pgl2_7LenSevenRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈
      pgl2_7LenSevenSubOrbit j := by
    rw [← h]; exact MulAction.mem_orbit_self _
  rw [mem_pgl2_7LenSevenSubOrbit_iff, pgl2_7CosetEquivModel24_mk,
    pgl2_7LenSevenRep_smul_baseModel24] at hmem
  exact injective_pgl2_7CubeRoot hmem.2

/-- Cardinality `7` of each `pgl2_7LenSevenSubOrbit i`. -/
theorem ncard_pgl2_7LenSevenSubOrbit (i : Fin 3) : (pgl2_7LenSevenSubOrbit i).ncard = 7 := by
  have heq : pgl2_7CosetEquivModel24 '' pgl2_7LenSevenSubOrbit i =
      Set.range (fun x : ZMod 7 ↦ ((⟨![x, 1], Or.inl rfl⟩ : ProjLine7), pgl2_7CubeRoot i)) := by
    ext z
    simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      rw [mem_pgl2_7LenSevenSubOrbit_iff] at hq
      have hp1 : (pgl2_7CosetEquivModel24 q).1.1 1 = 1 := (ne_ptInf7_iff _).mp hq.1
      refine ⟨(pgl2_7CosetEquivModel24 q).1.1 0, Prod.ext (Subtype.ext ?_) hq.2.symm⟩
      ext k; fin_cases k <;> simp [hp1]
    · rintro ⟨x, rfl⟩
      refine ⟨pgl2_7CosetEquivModel24.symm (⟨![x, 1], Or.inl rfl⟩, pgl2_7CubeRoot i), ?_,
        pgl2_7CosetEquivModel24.apply_symm_apply _⟩
      rw [mem_pgl2_7LenSevenSubOrbit_iff, pgl2_7CosetEquivModel24.apply_symm_apply]
      exact ⟨(ne_ptInf7_iff _).mpr rfl, rfl⟩
  have hinj : Function.Injective
      (fun x : ZMod 7 ↦ ((⟨![x, 1], Or.inl rfl⟩ : ProjLine7), pgl2_7CubeRoot i)) := by
    intro x y h
    have h0 := congrArg (fun z : CosetModel24 ↦ z.1.1 0) h
    simpa using h0
  rw [← Set.ncard_image_of_injective (pgl2_7LenSevenSubOrbit i) pgl2_7CosetEquivModel24.injective,
    heq, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, ZMod.card]

/-- Every sub-orbit of length `7` of `pgl2_7Subgroup14` is self-paired. -/
theorem isSelfPairedSubOrbit_pgl2_7LenSevenSubOrbit (i : Fin 3) :
    IsSelfPairedSubOrbit pgl2_7Subgroup14 (pgl2_7LenSevenSubOrbit i) := by
  rw [pgl2_7LenSevenSubOrbit_def, isSelfPairedSubOrbit_orbit_iff]
  change (((pgl2_7LenSevenRep i)⁻¹ : PGL(2, ZMod 7)) : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈
    pgl2_7LenSevenSubOrbit i
  rw [mem_pgl2_7LenSevenSubOrbit_iff_invRatio, pgl2_7CosetEquivModel24_mk,
    ← invRatio24_smul (pgl2_7LenSevenRep i) _ _, ← mul_smul, mul_inv_cancel, one_smul,
    invRatio24_symm]
  have h1 : (pgl2_7LenSevenRep i : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈
      pgl2_7LenSevenSubOrbit i := MulAction.mem_orbit_self _
  rwa [mem_pgl2_7LenSevenSubOrbit_iff_invRatio, pgl2_7CosetEquivModel24_mk] at h1

/-- Partition of `SubOrbitSet pgl2_7Subgroup14` into `3` sub-orbits of length `1` and `3`
self-paired sub-orbits of length `7`. -/
theorem subOrbitSet_pgl2_7Subgroup14_eq_range_union :
    SubOrbitSet pgl2_7Subgroup14 =
      Set.range pgl2_7LenOneSubOrbit ∪ Set.range pgl2_7LenSevenSubOrbit := by
  ext O
  refine ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨i, hi⟩ := exists_pgl2_7CubeRoot (pgl2_7CosetEquivModel24
      (g : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)).2
    by_cases hp : (pgl2_7CosetEquivModel24 (g : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)).1 = ptInf7
    · refine Or.inl ⟨i, ?_⟩
      have hmem : (g : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈ pgl2_7LenOneSubOrbit i :=
        (mem_pgl2_7LenOneSubOrbit_iff i _).mpr (Prod.ext hp hi.symm)
      exact (MulAction.orbit_eq_iff.mpr hmem).symm
    · refine Or.inr ⟨i, ?_⟩
      have hmem : (g : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) ∈ pgl2_7LenSevenSubOrbit i :=
        (mem_pgl2_7LenSevenSubOrbit_iff i _).mpr ⟨hp, hi.symm⟩
      exact (MulAction.orbit_eq_iff.mpr hmem).symm
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩

/-- The total number of sub-orbits of `pgl2_7Subgroup14` on `PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14` is
`6` (with lengths `1, 1, 1, 7, 7, 7`). -/
theorem ncard_subOrbitSet_pgl2_7Subgroup14 : (SubOrbitSet pgl2_7Subgroup14).ncard = 6 := by
  rw [subOrbitSet_pgl2_7Subgroup14_eq_range_union]
  have hdisj : Disjoint (Set.range pgl2_7LenOneSubOrbit) (Set.range pgl2_7LenSevenSubOrbit) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have hc := congrArg Set.ncard hj
    rw [ncard_pgl2_7LenOneSubOrbit, ncard_pgl2_7LenSevenSubOrbit] at hc
    omega
  rw [Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
    Set.ncard_range_of_injective injective_pgl2_7LenOneSubOrbit,
    Set.ncard_range_of_injective injective_pgl2_7LenSevenSubOrbit, Nat.card_fin]

end SubOrbitDecomposition24

/-! ### 2. Embedding of `Sym(4)` as a Regular Complement in `PGL(2, ZMod 7)` -/

section Sym4Complement

private abbrev Mat2Seven := ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7

private def mat2Mul (A B : Mat2Seven) : Mat2Seven :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

private def mat2Gen0 : Mat2Seven := (1, 6, 2, 6)
private def mat2Gen1 : Mat2Seven := (1, 2, 1, 6)
private def mat2Gen2 : Mat2Seven := (1, 2, 6, 6)

private def sym4Gen0 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
  gl2Of 1 6 2 6 (by decide)

private def sym4Gen1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
  gl2Of 1 2 1 6 (by decide)

private def sym4Gen2 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
  gl2Of 1 2 6 6 (by decide)

private lemma sym4Gen0_val :
    (sym4Gen0 : Matrix (Fin 2) (Fin 2) (ZMod 7)) = Matrix.of ![![1, 6], ![2, 6]] := rfl

private lemma sym4Gen1_val :
    (sym4Gen1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) = Matrix.of ![![1, 2], ![1, 6]] := rfl

private lemma sym4Gen2_val :
    (sym4Gen2 : Matrix (Fin 2) (Fin 2) (ZMod 7)) = Matrix.of ![![1, 2], ![6, 6]] := rfl

private def sPGL0 : PGL(2, ZMod 7) := Matrix.ProjGenLinGroup.mk sym4Gen0
private def sPGL1 : PGL(2, ZMod 7) := Matrix.ProjGenLinGroup.mk sym4Gen1
private def sPGL2 : PGL(2, ZMod 7) := Matrix.ProjGenLinGroup.mk sym4Gen2

private lemma gl2_mk_eq_of_scalar {A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)}
    (s : ZMod 7) (hs : s ≠ 0)
    (hmat : ∀ i j : Fin 2, s * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) i j =
      (B : Matrix (Fin 2) (Fin 2) (ZMod 7)) i j) :
    Matrix.ProjGenLinGroup.mk A = Matrix.ProjGenLinGroup.mk B := by
  rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 s hs, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar]
  simp only [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    Units.val_mk0]
  fin_cases i <;> fin_cases j <;> simp [← hmat, mul_comm]

private lemma sPGL0_sq : sPGL0 * sPGL0 = 1 := by
  rw [sPGL0, ← map_mul, ← map_one Matrix.ProjGenLinGroup.mk]
  refine gl2_mk_eq_of_scalar 6 (by decide) fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.coe_mul, sym4Gen0_val]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> decide

private lemma sPGL1_sq : sPGL1 * sPGL1 = 1 := by
  rw [sPGL1, ← map_mul, ← map_one Matrix.ProjGenLinGroup.mk]
  refine gl2_mk_eq_of_scalar 5 (by decide) fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.coe_mul, sym4Gen1_val]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> decide

private lemma sPGL2_sq : sPGL2 * sPGL2 = 1 := by
  rw [sPGL2, ← map_mul, ← map_one Matrix.ProjGenLinGroup.mk]
  refine gl2_mk_eq_of_scalar 6 (by decide) fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.coe_mul, sym4Gen2_val]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> decide

private lemma sPGL0_mul_sPGL2 : sPGL0 * sPGL2 = sPGL2 * sPGL0 := by
  rw [sPGL0, sPGL2, ← map_mul, ← map_mul]
  refine gl2_mk_eq_of_scalar 6 (by decide) fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    sym4Gen0_val, sym4Gen2_val]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> decide

private lemma sPGL01_braid : sPGL0 * sPGL1 * sPGL0 = sPGL1 * sPGL0 * sPGL1 := by
  rw [sPGL0, sPGL1, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  refine gl2_mk_eq_of_scalar 5 (by decide) fun i j ↦ ?_
  simp only [Matrix.GeneralLinearGroup.coe_mul, sym4Gen0_val, sym4Gen1_val]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> decide

private lemma sPGL12_braid : sPGL1 * sPGL2 * sPGL1 = sPGL2 * sPGL1 * sPGL2 := by
  rw [sPGL1, sPGL2, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  refine gl2_mk_eq_of_scalar 4 (by decide) fun i j ↦ ?_
  simp only [Matrix.GeneralLinearGroup.coe_mul, sym4Gen1_val, sym4Gen2_val]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;> decide

private def sym4PermStep3 : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 2 3)
  | 1 => Equiv.swap 1 2 * Equiv.swap 2 3
  | 2 => Equiv.swap 2 3
  | 3 => 1

private def sym4PermStep2 : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 1 => Equiv.swap 1 2
  | _ => 1

private def sym4PermStep1 : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 0 1
  | _ => 1

private def sym4GLStep3 : Fin 4 → Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)
  | 0 => sym4Gen0 * (sym4Gen1 * sym4Gen2)
  | 1 => sym4Gen1 * sym4Gen2
  | 2 => sym4Gen2
  | 3 => 1

private def sym4GLStep2 : Fin 4 → Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)
  | 0 => sym4Gen0 * sym4Gen1
  | 1 => sym4Gen1
  | _ => 1

private def sym4GLStep1 : Fin 4 → Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)
  | 0 => sym4Gen0
  | _ => 1

private def sym4PGLStep3 : Fin 4 → PGL(2, ZMod 7)
  | 0 => sPGL0 * sPGL1 * sPGL2
  | 1 => sPGL1 * sPGL2
  | 2 => sPGL2
  | 3 => 1

private def sym4PGLStep2 : Fin 4 → PGL(2, ZMod 7)
  | 0 => sPGL0 * sPGL1
  | 1 => sPGL1
  | _ => 1

private def sym4PGLStep1 : Fin 4 → PGL(2, ZMod 7)
  | 0 => sPGL0
  | _ => 1

private lemma mk_sym4GLStep3 (k : Fin 4) :
    Matrix.ProjGenLinGroup.mk (sym4GLStep3 k) = sym4PGLStep3 k := by
  fin_cases k
  · dsimp [sym4GLStep3, sym4PGLStep3]
    rw [map_mul, map_mul, mul_assoc]; rfl
  · dsimp [sym4GLStep3, sym4PGLStep3]
    rw [map_mul]; rfl
  · dsimp [sym4GLStep3, sym4PGLStep3]; rfl
  · exact map_one _

private lemma mk_sym4GLStep2 (k : Fin 4) :
    Matrix.ProjGenLinGroup.mk (sym4GLStep2 k) = sym4PGLStep2 k := by
  fin_cases k <;> simp [sym4GLStep2, sym4PGLStep2, sPGL0, sPGL1]

private lemma mk_sym4GLStep1 (k : Fin 4) :
    Matrix.ProjGenLinGroup.mk (sym4GLStep1 k) = sym4PGLStep1 k := by
  fin_cases k <;> simp [sym4GLStep1, sym4PGLStep1, sPGL0]

private lemma sym4PermStep3_three (k : Fin 4) : sym4PermStep3 k 3 = k := by
  fin_cases k <;> decide

private lemma sym4PermStep2_three (k : Fin 4) : sym4PermStep2 k 3 = 3 := by
  fin_cases k <;> decide

private lemma sym4PermStep2_two {k : Fin 4} (hk : k ≠ 3) : sym4PermStep2 k 2 = k := by
  fin_cases k
  · decide
  · decide
  · decide
  · exact absurd rfl hk

private lemma sym4PermStep1_three (k : Fin 4) : sym4PermStep1 k 3 = 3 := by
  fin_cases k <;> decide

private lemma sym4PermStep1_two (k : Fin 4) : sym4PermStep1 k 2 = 2 := by
  fin_cases k <;> decide

private def sym4Idx3 (σ : Equiv.Perm (Fin 4)) : Fin 4 := σ 3

private def sym4Idx2 (σ : Equiv.Perm (Fin 4)) : Fin 4 :=
  ((sym4PermStep3 (σ 3))⁻¹ * σ) 2

private def sym4Idx1 (σ : Equiv.Perm (Fin 4)) : Fin 4 :=
  ((sym4PermStep2 (((sym4PermStep3 (σ 3))⁻¹ * σ) 2))⁻¹ * ((sym4PermStep3 (σ 3))⁻¹ * σ)) 1

private lemma sym4Perm_decomp (σ : Equiv.Perm (Fin 4)) :
    sym4PermStep3 (sym4Idx3 σ) *
        (sym4PermStep2 (sym4Idx2 σ) * sym4PermStep1 (sym4Idx1 σ)) = σ ∧
      sym4Idx2 σ ≠ 3 ∧
      (sym4Idx2 σ = 0 ∨ sym4Idx2 σ = 1 ∨ sym4Idx2 σ = 2) ∧
      (sym4Idx1 σ = 0 ∨ sym4Idx1 σ = 1) := by
  let t3 := sym4PermStep3 (σ 3)
  let τ := t3⁻¹ * σ
  let t2 := sym4PermStep2 (τ 2)
  let ρ := t2⁻¹ * τ
  have hτ3 : τ 3 = 3 := by
    change t3.symm (σ 3) = 3
    exact t3.symm_apply_eq.mpr (sym4PermStep3_three (σ 3)).symm
  have hτ2_ne : τ 2 ≠ 3 := fun h ↦ absurd (τ.injective (h.trans hτ3.symm)) (by decide)
  have hτ2_cases : τ 2 = 0 ∨ τ 2 = 1 ∨ τ 2 = 2 := by
    generalize τ 2 = x at hτ2_ne
    fin_cases x <;> simp_all
  have hρ3 : ρ 3 = 3 := by
    change t2.symm (τ 3) = 3
    rw [hτ3]
    exact t2.symm_apply_eq.mpr (sym4PermStep2_three (τ 2)).symm
  have hρ2 : ρ 2 = 2 := by
    change t2.symm (τ 2) = 2
    exact t2.symm_apply_eq.mpr (sym4PermStep2_two hτ2_ne).symm
  have hρ1_le : ρ 1 = 0 ∨ ρ 1 = 1 := by
    have hne2 : ρ 1 ≠ 2 := fun h ↦ absurd (ρ.injective (h.trans hρ2.symm)) (by decide)
    have hne3 : ρ 1 ≠ 3 := fun h ↦ absurd (ρ.injective (h.trans hρ3.symm)) (by decide)
    generalize ρ 1 = x at hne2 hne3
    fin_cases x <;> simp_all
  have hρ_eq : sym4PermStep1 (ρ 1) = ρ := by
    rcases hρ1_le with h0 | h1
    · rw [h0]
      ext x
      have hρ0 : ρ 0 = 1 := by
        have hne0 : ρ 0 ≠ 0 := fun h ↦ absurd (ρ.injective (h.trans h0.symm)) (by decide)
        have hne2 : ρ 0 ≠ 2 := fun h ↦ absurd (ρ.injective (h.trans hρ2.symm)) (by decide)
        have hne3 : ρ 0 ≠ 3 := fun h ↦ absurd (ρ.injective (h.trans hρ3.symm)) (by decide)
        generalize ρ 0 = y at hne0 hne2 hne3
        fin_cases y <;> simp_all
      fin_cases x <;> simp [sym4PermStep1, h0, hρ0, hρ2, hρ3, Equiv.swap_apply_of_ne_of_ne]
    · rw [h1]
      ext x
      have hρ0 : ρ 0 = 0 := by
        have hne1 : ρ 0 ≠ 1 := fun h ↦ absurd (ρ.injective (h.trans h1.symm)) (by decide)
        have hne2 : ρ 0 ≠ 2 := fun h ↦ absurd (ρ.injective (h.trans hρ2.symm)) (by decide)
        have hne3 : ρ 0 ≠ 3 := fun h ↦ absurd (ρ.injective (h.trans hρ3.symm)) (by decide)
        generalize ρ 0 = y at hne1 hne2 hne3
        fin_cases y <;> simp_all
      fin_cases x <;> simp [sym4PermStep1, h1, hρ0, hρ2, hρ3]
  refine ⟨?_, hτ2_ne, hτ2_cases, hρ1_le⟩
  change t3 * (t2 * sym4PermStep1 (ρ 1)) = σ
  rw [hρ_eq]
  simp [ρ, τ]

private def sym4ToGL (σ : Equiv.Perm (Fin 4)) : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
  sym4GLStep3 (sym4Idx3 σ) * (sym4GLStep2 (sym4Idx2 σ) * sym4GLStep1 (sym4Idx1 σ))

private def sym4Eval (k3 k2 k1 : Fin 4) : PGL(2, ZMod 7) :=
  sym4PGLStep3 k3 * (sym4PGLStep2 k2 * sym4PGLStep1 k1)

private lemma sym4Eval_step (σ : Equiv.Perm (Fin 4)) :
    Matrix.ProjGenLinGroup.mk (sym4ToGL σ) =
      sym4Eval (sym4Idx3 σ) (sym4Idx2 σ) (sym4Idx1 σ) := by
  dsimp [sym4ToGL, sym4Eval]
  rw [map_mul, map_mul, mk_sym4GLStep3, mk_sym4GLStep2, mk_sym4GLStep1]

private lemma sym4Eval_eq_of_perm (k3 k2 k1 : Fin 4) (hk2 : k2 ≠ 3) (hk1 : k1 = 0 ∨ k1 = 1) :
    let σ := sym4PermStep3 k3 * (sym4PermStep2 k2 * sym4PermStep1 k1)
    Matrix.ProjGenLinGroup.mk (sym4ToGL σ) = sym4Eval k3 k2 k1 := by
  intro σ
  have hσ3 : sym4Idx3 σ = k3 := by
    change sym4PermStep3 k3 (sym4PermStep2 k2 (sym4PermStep1 k1 3)) = k3
    rw [sym4PermStep1_three, sym4PermStep2_three, sym4PermStep3_three]
  have hτ : (sym4PermStep3 k3)⁻¹ * σ = sym4PermStep2 k2 * sym4PermStep1 k1 := by
    simp [σ]
  have hτ2 : ((sym4PermStep3 k3)⁻¹ * σ) 2 = k2 := by
    rw [hτ]
    change sym4PermStep2 k2 (sym4PermStep1 k1 2) = k2
    rw [sym4PermStep1_two, sym4PermStep2_two hk2]
  have hτ2' : sym4Idx2 σ = k2 := by
    change ((sym4PermStep3 (σ 3))⁻¹ * σ) 2 = k2
    rwa [show σ 3 = k3 from hσ3]
  have hρ1' : sym4Idx1 σ = k1 := by
    change ((sym4PermStep2 (((sym4PermStep3 (σ 3))⁻¹ * σ) 2))⁻¹ *
      ((sym4PermStep3 (σ 3))⁻¹ * σ)) 1 = k1
    rw [show σ 3 = k3 from hσ3, hτ2, hτ, inv_mul_cancel_left]
    rcases hk1 with rfl | rfl <;> decide
  rw [sym4Eval_step, hσ3, hτ2', hρ1']

private lemma sym4Eval_mul_s0 (k3 k2 k1 : Fin 4) (hk1 : k1 = 0 ∨ k1 = 1) :
    sym4Eval k3 k2 k1 * sPGL0 =
      sym4Eval k3 k2 (if k1 = 0 then 1 else 0) := by
  dsimp [sym4Eval]
  rcases hk1 with rfl | rfl
  · simp [sym4PGLStep1, mul_assoc, sPGL0_sq]
  · simp [sym4PGLStep1, mul_assoc]

private lemma sym4ToPGL_mul_s0 (σ : Equiv.Perm (Fin 4)) :
    Matrix.ProjGenLinGroup.mk (sym4ToGL (σ * Equiv.swap 0 1)) =
      Matrix.ProjGenLinGroup.mk (sym4ToGL σ) * sPGL0 := by
  obtain ⟨hfac, hk2, _, hk1⟩ := sym4Perm_decomp σ
  have hswap : sym4PermStep1 (sym4Idx1 σ) * Equiv.swap 0 1 =
      sym4PermStep1 (if sym4Idx1 σ = 0 then 1 else 0) := by
    rcases hk1 with h1 | h1 <;> rw [h1] <;> decide
  have hprod : σ * Equiv.swap 0 1 =
      sym4PermStep3 (sym4Idx3 σ) *
        (sym4PermStep2 (sym4Idx2 σ) * sym4PermStep1 (if sym4Idx1 σ = 0 then 1 else 0)) := by
    conv_lhs => rw [← hfac]
    rw [mul_assoc, mul_assoc, hswap]
  have hk1' : (if sym4Idx1 σ = 0 then (1 : Fin 4) else 0) = 0 ∨
      (if sym4Idx1 σ = 0 then (1 : Fin 4) else 0) = 1 := by
    rcases hk1 with h1 | h1 <;> simp [h1]
  rw [hprod, sym4Eval_eq_of_perm _ _ _ hk2 hk1', ← sym4Eval_mul_s0 _ _ _ hk1, sym4Eval_step]

private def mulS1Step2 : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 2 | 2, 0 => 0 | 2, 1 => 1 | k2, _ => k2

private def mulS1Step1 : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 1 | _, k1 => k1

private def s2Next3 : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2
  | k3, _ => k3

private def s2Next2 : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 2
  | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 2
  | _, k2 => k2

private lemma sym4_s1_step_perm (k2 k1 : Fin 4) (hk2 : k2 ≠ 3) (hk1 : k1 = 0 ∨ k1 = 1) :
    (sym4PermStep2 k2 * sym4PermStep1 k1) * Equiv.swap 1 2 =
      sym4PermStep2 (mulS1Step2 k2 k1) * sym4PermStep1 (mulS1Step1 k2 k1) := by
  have hk2' : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 := by fin_cases k2 <;> simp_all
  rcases hk2' with rfl | rfl | rfl <;> rcases hk1 with rfl | rfl <;> decide

private lemma sym4_s1_step_pgl (k2 k1 : Fin 4) (hk2 : k2 ≠ 3) (hk1 : k1 = 0 ∨ k1 = 1) :
    (sym4PGLStep2 k2 * sym4PGLStep1 k1) * sPGL1 =
      sym4PGLStep2 (mulS1Step2 k2 k1) * sym4PGLStep1 (mulS1Step1 k2 k1) := by
  have hk2' : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 := by fin_cases k2 <;> simp_all
  rcases hk2' with rfl | rfl | rfl <;> rcases hk1 with rfl | rfl
  · dsimp [sym4PGLStep2, sym4PGLStep1, mulS1Step2, mulS1Step1]
    calc sPGL0 * sPGL1 * sPGL0 * sPGL1 = (sPGL1 * sPGL0 * sPGL1) * sPGL1 := by rw [sPGL01_braid]
      _ = sPGL1 * sPGL0 * (sPGL1 * sPGL1) := by group
      _ = sPGL1 * sPGL0 := by rw [sPGL1_sq, mul_one]
  · simp [sym4PGLStep2, sym4PGLStep1, mulS1Step2, mulS1Step1, mul_assoc, sPGL1_sq]
  · dsimp [sym4PGLStep2, sym4PGLStep1, mulS1Step2, mulS1Step1]
    exact sPGL01_braid.symm
  · simp [sym4PGLStep2, sym4PGLStep1, mulS1Step2, mulS1Step1, sPGL1_sq]
  · simp [sym4PGLStep2, sym4PGLStep1, mulS1Step2, mulS1Step1]
  · simp [sym4PGLStep2, sym4PGLStep1, mulS1Step2, mulS1Step1]

private lemma sym4ToPGL_mul_s1 (σ : Equiv.Perm (Fin 4)) :
    Matrix.ProjGenLinGroup.mk (sym4ToGL (σ * Equiv.swap 1 2)) =
      Matrix.ProjGenLinGroup.mk (sym4ToGL σ) * sPGL1 := by
  obtain ⟨hfac, hk2, hk2'', hk1⟩ := sym4Perm_decomp σ
  have hk2' : mulS1Step2 (sym4Idx2 σ) (sym4Idx1 σ) ≠ 3 := by
    rcases hk2'' with h2 | h2 | h2 <;> rcases hk1 with h1 | h1 <;> rw [h2, h1] <;> decide
  have hk1' : mulS1Step1 (sym4Idx2 σ) (sym4Idx1 σ) = 0 ∨
      mulS1Step1 (sym4Idx2 σ) (sym4Idx1 σ) = 1 := by
    rcases hk2'' with h2 | h2 | h2 <;> rcases hk1 with h1 | h1 <;> simp [h2, h1, mulS1Step1]
  have hprod : σ * Equiv.swap 1 2 =
      sym4PermStep3 (sym4Idx3 σ) *
        (sym4PermStep2 (mulS1Step2 (sym4Idx2 σ) (sym4Idx1 σ)) *
          sym4PermStep1 (mulS1Step1 (sym4Idx2 σ) (sym4Idx1 σ))) := by
    conv_lhs => rw [← hfac]
    rw [mul_assoc, mul_assoc, ← mul_assoc (sym4PermStep2 _), ← sym4_s1_step_perm _ _ hk2 hk1]
  rw [hprod, sym4Eval_eq_of_perm _ _ _ hk2' hk1', sym4Eval_step]
  dsimp [sym4Eval]
  rw [mul_assoc, sym4_s1_step_pgl _ _ hk2 hk1]

private lemma sym4_s2_step_perm (k3 k2 : Fin 4) (hk2 : k2 ≠ 3) :
    (sym4PermStep3 k3 * sym4PermStep2 k2) * Equiv.swap 2 3 =
      sym4PermStep3 (s2Next3 k3 k2) * sym4PermStep2 (s2Next2 k3 k2) := by
  have hk2' : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 := by fin_cases k2 <;> simp_all
  fin_cases k3 <;> rcases hk2' with rfl | rfl | rfl <;> decide

private lemma sym4_s2_step_pgl (k3 k2 : Fin 4) (hk2 : k2 ≠ 3) :
    (sym4PGLStep3 k3 * sym4PGLStep2 k2) * sPGL2 =
      sym4PGLStep3 (s2Next3 k3 k2) * sym4PGLStep2 (s2Next2 k3 k2) := by
  have hk3' : k3 = 0 ∨ k3 = 1 ∨ k3 = 2 ∨ k3 = 3 := by fin_cases k3 <;> simp
  have hk2' : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 := by fin_cases k2 <;> simp_all
  rcases hk3' with rfl | rfl | rfl | rfl <;> rcases hk2' with rfl | rfl | rfl
  · dsimp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2]
    calc sPGL0 * sPGL1 * sPGL2 * (sPGL0 * sPGL1) * sPGL2
        = sPGL0 * sPGL1 * (sPGL2 * sPGL0) * sPGL1 * sPGL2 := by group
      _ = sPGL0 * sPGL1 * (sPGL0 * sPGL2) * sPGL1 * sPGL2 := by rw [sPGL0_mul_sPGL2]
      _ = (sPGL0 * sPGL1 * sPGL0) * (sPGL2 * sPGL1 * sPGL2) := by group
      _ = (sPGL1 * sPGL0 * sPGL1) * (sPGL1 * sPGL2 * sPGL1) := by rw [sPGL01_braid, sPGL12_braid]
      _ = sPGL1 * sPGL0 * (sPGL1 * sPGL1) * sPGL2 * sPGL1 := by group
      _ = sPGL1 * sPGL0 * 1 * sPGL2 * sPGL1 := by rw [sPGL1_sq]
      _ = sPGL1 * (sPGL0 * sPGL2) * sPGL1 := by group
      _ = sPGL1 * (sPGL2 * sPGL0) * sPGL1 := by rw [sPGL0_mul_sPGL2]
      _ = sPGL1 * sPGL2 * (sPGL0 * sPGL1) := by group
  · dsimp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2]
    calc sPGL0 * sPGL1 * sPGL2 * sPGL1 * sPGL2
        = sPGL0 * (sPGL1 * sPGL2 * sPGL1) * sPGL2 := by group
      _ = sPGL0 * (sPGL2 * sPGL1 * sPGL2) * sPGL2 := by rw [sPGL12_braid]
      _ = sPGL0 * sPGL2 * sPGL1 * (sPGL2 * sPGL2) := by group
      _ = (sPGL0 * sPGL2) * sPGL1 := by rw [sPGL2_sq, mul_one]
      _ = sPGL2 * (sPGL0 * sPGL1) := by rw [sPGL0_mul_sPGL2]; group
  · simp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2, mul_assoc, sPGL2_sq]
  · dsimp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2]
    calc sPGL1 * sPGL2 * (sPGL0 * sPGL1) * sPGL2
        = sPGL1 * (sPGL2 * sPGL0) * sPGL1 * sPGL2 := by group
      _ = sPGL1 * (sPGL0 * sPGL2) * sPGL1 * sPGL2 := by rw [sPGL0_mul_sPGL2]
      _ = sPGL1 * sPGL0 * (sPGL2 * sPGL1 * sPGL2) := by group
      _ = sPGL1 * sPGL0 * (sPGL1 * sPGL2 * sPGL1) := by rw [← sPGL12_braid]
      _ = (sPGL1 * sPGL0 * sPGL1) * sPGL2 * sPGL1 := by group
      _ = (sPGL0 * sPGL1 * sPGL0) * sPGL2 * sPGL1 := by rw [← sPGL01_braid]
      _ = sPGL0 * sPGL1 * (sPGL0 * sPGL2) * sPGL1 := by group
      _ = sPGL0 * sPGL1 * (sPGL2 * sPGL0) * sPGL1 := by rw [sPGL0_mul_sPGL2]
      _ = sPGL0 * sPGL1 * sPGL2 * (sPGL0 * sPGL1) := by group
  · dsimp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2]
    calc sPGL1 * sPGL2 * sPGL1 * sPGL2
        = (sPGL2 * sPGL1 * sPGL2) * sPGL2 := by rw [sPGL12_braid]
      _ = sPGL2 * sPGL1 * (sPGL2 * sPGL2) := by group
      _ = sPGL2 * sPGL1 := by rw [sPGL2_sq, mul_one]
  · simp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2, mul_assoc, sPGL2_sq]
  · dsimp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2]
    calc sPGL2 * (sPGL0 * sPGL1) * sPGL2
        = (sPGL2 * sPGL0) * sPGL1 * sPGL2 := by group
      _ = (sPGL0 * sPGL2) * sPGL1 * sPGL2 := by rw [← sPGL0_mul_sPGL2]
      _ = sPGL0 * (sPGL2 * sPGL1 * sPGL2) := by group
      _ = sPGL0 * (sPGL1 * sPGL2 * sPGL1) := by rw [← sPGL12_braid]
      _ = sPGL0 * sPGL1 * sPGL2 * sPGL1 := by group
  · dsimp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2]
    exact sPGL12_braid.symm
  · simp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2, sPGL2_sq]
  · simp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2, mul_assoc]
  · simp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2]
  · simp [sym4PGLStep3, sym4PGLStep2, s2Next3, s2Next2]

private lemma sym4ToPGL_mul_s2 (σ : Equiv.Perm (Fin 4)) :
    Matrix.ProjGenLinGroup.mk (sym4ToGL (σ * Equiv.swap 2 3)) =
      Matrix.ProjGenLinGroup.mk (sym4ToGL σ) * sPGL2 := by
  obtain ⟨hfac, hk2, hk2'', hk1⟩ := sym4Perm_decomp σ
  have hk2' : s2Next2 (sym4Idx3 σ) (sym4Idx2 σ) ≠ 3 := by
    generalize sym4Idx3 σ = k3
    fin_cases k3 <;> rcases hk2'' with h2 | h2 | h2 <;> rw [h2] <;> decide
  have hcomm_perm : sym4PermStep1 (sym4Idx1 σ) * Equiv.swap 2 3 =
      Equiv.swap 2 3 * sym4PermStep1 (sym4Idx1 σ) := by
    rcases hk1 with h1 | h1 <;> rw [h1] <;> decide
  have hcomm_pgl : sym4PGLStep1 (sym4Idx1 σ) * sPGL2 =
      sPGL2 * sym4PGLStep1 (sym4Idx1 σ) := by
    rcases hk1 with h1 | h1
    · rw [h1]; exact sPGL0_mul_sPGL2
    · rw [h1]; simp [sym4PGLStep1]
  have hprod : σ * Equiv.swap 2 3 =
      sym4PermStep3 (s2Next3 (sym4Idx3 σ) (sym4Idx2 σ)) *
        (sym4PermStep2 (s2Next2 (sym4Idx3 σ) (sym4Idx2 σ)) *
          sym4PermStep1 (sym4Idx1 σ)) := by
    conv_lhs => rw [← hfac]
    rw [mul_assoc, mul_assoc, hcomm_perm, ← mul_assoc, ← mul_assoc,
      sym4_s2_step_perm _ _ hk2, mul_assoc]
  rw [hprod, sym4Eval_eq_of_perm _ _ _ hk2' hk1, sym4Eval_step]
  dsimp [sym4Eval]
  calc sym4PGLStep3 (s2Next3 (sym4Idx3 σ) (sym4Idx2 σ)) *
        (sym4PGLStep2 (s2Next2 (sym4Idx3 σ) (sym4Idx2 σ)) * sym4PGLStep1 (sym4Idx1 σ))
      = (sym4PGLStep3 (s2Next3 (sym4Idx3 σ) (sym4Idx2 σ)) *
          sym4PGLStep2 (s2Next2 (sym4Idx3 σ) (sym4Idx2 σ))) *
            sym4PGLStep1 (sym4Idx1 σ) := by group
    _ = ((sym4PGLStep3 (sym4Idx3 σ) * sym4PGLStep2 (sym4Idx2 σ)) * sPGL2) *
          sym4PGLStep1 (sym4Idx1 σ) := by rw [← sym4_s2_step_pgl _ _ hk2]
    _ = sym4PGLStep3 (sym4Idx3 σ) *
          (sym4PGLStep2 (sym4Idx2 σ) * (sPGL2 * sym4PGLStep1 (sym4Idx1 σ))) := by group
    _ = sym4PGLStep3 (sym4Idx3 σ) *
          (sym4PGLStep2 (sym4Idx2 σ) * (sym4PGLStep1 (sym4Idx1 σ) * sPGL2)) := by
        rw [← hcomm_pgl]
    _ = sym4PGLStep3 (sym4Idx3 σ) *
          (sym4PGLStep2 (sym4Idx2 σ) * sym4PGLStep1 (sym4Idx1 σ)) * sPGL2 := by group

private lemma sym4ToPGL_mul_step1 (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    Matrix.ProjGenLinGroup.mk (sym4ToGL (σ * sym4PermStep1 k)) =
      Matrix.ProjGenLinGroup.mk (sym4ToGL σ) * sym4PGLStep1 k := by
  fin_cases k
  · exact sym4ToPGL_mul_s0 σ
  · simp [sym4PermStep1, sym4PGLStep1]
  · simp [sym4PermStep1, sym4PGLStep1]
  · simp [sym4PermStep1, sym4PGLStep1]

private lemma sym4ToPGL_mul_step2 (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    Matrix.ProjGenLinGroup.mk (sym4ToGL (σ * sym4PermStep2 k)) =
      Matrix.ProjGenLinGroup.mk (sym4ToGL σ) * sym4PGLStep2 k := by
  fin_cases k
  · change Matrix.ProjGenLinGroup.mk (sym4ToGL (σ * (Equiv.swap 0 1 * Equiv.swap 1 2))) = _
    rw [← mul_assoc, sym4ToPGL_mul_s1, sym4ToPGL_mul_s0, mul_assoc]; rfl
  · exact sym4ToPGL_mul_s1 σ
  · simp [sym4PermStep2, sym4PGLStep2]
  · simp [sym4PermStep2, sym4PGLStep2]

private lemma sym4ToPGL_mul_step3 (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    Matrix.ProjGenLinGroup.mk (sym4ToGL (σ * sym4PermStep3 k)) =
      Matrix.ProjGenLinGroup.mk (sym4ToGL σ) * sym4PGLStep3 k := by
  fin_cases k
  · change Matrix.ProjGenLinGroup.mk
      (sym4ToGL (σ * (Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 2 3)))) = _
    rw [← mul_assoc, ← mul_assoc, sym4ToPGL_mul_s2, sym4ToPGL_mul_s1, sym4ToPGL_mul_s0]
    simp [sym4PGLStep3, mul_assoc]
  · change Matrix.ProjGenLinGroup.mk (sym4ToGL (σ * (Equiv.swap 1 2 * Equiv.swap 2 3))) = _
    rw [← mul_assoc, sym4ToPGL_mul_s2, sym4ToPGL_mul_s1]
    simp [sym4PGLStep3, mul_assoc]
  · exact sym4ToPGL_mul_s2 σ
  · simp [sym4PermStep3, sym4PGLStep3]

/-- Canonical injective group homomorphism `Equiv.Perm (Fin 4) →* PGL(2, ZMod 7)` whose image
acts simply transitively on `PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14`. -/
def sym4ToPGL : Equiv.Perm (Fin 4) →* PGL(2, ZMod 7) where
  toFun σ := Matrix.ProjGenLinGroup.mk (sym4ToGL σ)
  map_one' := by
    rw [sym4Eval_step]
    have h1 : sym4Idx3 1 = 3 := rfl
    have h2 : sym4Idx2 1 = 2 := by decide
    have h3 : sym4Idx1 1 = 1 := by decide
    rw [h1, h2, h3]
    simp [sym4Eval, sym4PGLStep3, sym4PGLStep2, sym4PGLStep1]
  map_mul' σ τ := by
    obtain ⟨hfac, _⟩ := sym4Perm_decomp τ
    conv_lhs => rw [← hfac, ← mul_assoc, ← mul_assoc]
    rw [sym4ToPGL_mul_step1, sym4ToPGL_mul_step2, sym4ToPGL_mul_step3, sym4Eval_step τ]
    dsimp [sym4Eval]
    group

private lemma sym4ToPGL_apply (σ : Equiv.Perm (Fin 4)) :
    sym4ToPGL σ = Matrix.ProjGenLinGroup.mk (sym4ToGL σ) := rfl

private def sym4MatStep3 : Fin 4 → Mat2Seven
  | 0 => mat2Mul mat2Gen0 (mat2Mul mat2Gen1 mat2Gen2)
  | 1 => mat2Mul mat2Gen1 mat2Gen2
  | 2 => mat2Gen2
  | 3 => (1, 0, 0, 1)

private def sym4MatStep2 : Fin 4 → Mat2Seven
  | 0 => mat2Mul mat2Gen0 mat2Gen1
  | 1 => mat2Gen1
  | _ => (1, 0, 0, 1)

private def sym4MatStep1 : Fin 4 → Mat2Seven
  | 0 => mat2Gen0
  | _ => (1, 0, 0, 1)

private def mat2ActModel24Fast (M : Mat2Seven) (z : CosetModel24) : CosetModel24 :=
  let vx := M.1 * z.1.1 0 + M.2.1 * z.1.1 1
  let vy := M.2.2.1 * z.1.1 0 + M.2.2.2 * z.1.1 1
  let ns := if vy ≠ 0 then vy ^ 5 else vx ^ 5
  let p : ProjLine7 :=
    if vy ≠ 0 then ⟨![ns * vx, 1], Or.inl rfl⟩
    else ⟨![1, 0], Or.inr ⟨rfl, rfl⟩⟩
  let det : ZMod 7 := M.1 * M.2.2.2 - M.2.1 * M.2.2.1
  let sc := ns ^ 5 * det
  let q : CubeRoot7 := ⟨if sc = 0 then z.2.1 else sc ^ 2 * z.2.1, by
    have hz := z.2.2
    have hpow : ∀ (a b : ZMod 7), b ^ 3 = 1 → (if a = 0 then b else a ^ 2 * b) ^ 3 = 1 := by
      decide
    exact hpow sc z.2.1 hz⟩
  (p, q)

private lemma zmod7_pow_five_eq_inv (x : ZMod 7) : x ^ 5 = x⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hm : x ^ 5 * x = 1 := by revert x hx; decide
    exact (inv_eq_of_mul_eq_one_left hm).symm

private lemma pgl2_mk_smul_cosetModel24_eq_mat2 (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7))
    (M : Mat2Seven)
    (hM : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      Matrix.of ![![M.1, M.2.1], ![M.2.2.1, M.2.2.2]])
    (z : CosetModel24) :
    Matrix.ProjGenLinGroup.mk A • z = mat2ActModel24Fast M z := by
  let v : Fin 2 → ZMod 7 := (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ z.1.1
  have hv0 : v 0 = M.1 * z.1.1 0 + M.2.1 * z.1.1 1 := by
    simp [v, hM, dotProduct, Fin.sum_univ_two]
  have hv1 : v 1 = M.2.2.1 * z.1.1 0 + M.2.2.2 * z.1.1 1 := by
    simp [v, hM, dotProduct, Fin.sum_univ_two]
  have hv_ne : v ≠ 0 := gl2_mulVec_ne_zero A (projLine7_ne_zero z.1)
  have hns : normScale7 v = if M.2.2.1 * z.1.1 0 + M.2.2.2 * z.1.1 1 ≠ 0 then
      (M.2.2.1 * z.1.1 0 + M.2.2.2 * z.1.1 1) ^ 5 else
      (M.1 * z.1.1 0 + M.2.1 * z.1.1 1) ^ 5 := by
    rw [normScale7_def, hv0, hv1, zmod7_pow_five_eq_inv, zmod7_pow_five_eq_inv]
  have hdet : (A.det : ZMod 7) = M.1 * M.2.2.2 - M.2.1 * M.2.2.1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hM, Matrix.det_fin_two]
    rfl
  apply Prod.ext
  · apply Subtype.ext
    rw [pgl2_smul_fst, pgl2_mk_smul_projLine7_val]
    change normScale7 v • v = (mat2ActModel24Fast M z).1.1
    dsimp [mat2ActModel24Fast]
    by_cases hvy : M.2.2.1 * z.1.1 0 + M.2.2.2 * z.1.1 1 = 0
    · have hv1' : v 1 = 0 := by rw [hv1]; exact hvy
      have hv0' : v 0 ≠ 0 := fun h0 ↦ hv_ne (by ext k; fin_cases k <;> simp [h0, hv1'])
      have hvx' : M.1 * z.1.1 0 + M.2.1 * z.1.1 1 ≠ 0 := by rwa [← hv0]
      simp only [hvy, not_true_eq_false, ↓reduceIte]
      ext k; fin_cases k
      · simp [Pi.smul_apply, smul_eq_mul, hv0, hns, hvy, zmod7_pow_five_eq_inv,
          inv_mul_cancel₀ hvx']
      · simp [Pi.smul_apply, smul_eq_mul, hv1, hvy]
    · simp only [hvy, not_false_eq_true, ↓reduceIte]
      ext k; fin_cases k
      · simp [Pi.smul_apply, smul_eq_mul, hv0, hns, hvy]
      · simp [Pi.smul_apply, smul_eq_mul, hv1, hns, hvy, zmod7_pow_five_eq_inv]
  · rw [pgl2_mk_smul_cosetModel24_snd]
    apply Subtype.ext
    have hsc_ne : gl2ActScale A z.1 ≠ 0 := gl2ActScale_ne_zero A z.1
    change (sqToCubeRoot7 (gl2ActScale A z.1)).1 * z.2.1 = (mat2ActModel24Fast M z).2.1
    rw [sqToCubeRoot7_ne_zero hsc_ne]
    have hsc_eq : gl2ActScale A z.1 =
        (if M.2.2.1 * z.1.1 0 + M.2.2.2 * z.1.1 1 ≠ 0 then
          (M.2.2.1 * z.1.1 0 + M.2.2.2 * z.1.1 1) ^ 5 else
          (M.1 * z.1.1 0 + M.2.1 * z.1.1 1) ^ 5) ^ 5 *
        (M.1 * M.2.2.2 - M.2.1 * M.2.2.1) := by
      change (normScale7 v)⁻¹ * (A.det : ZMod 7) = _
      rw [← zmod7_pow_five_eq_inv (normScale7 v), hns, hdet]
    dsimp [mat2ActModel24Fast]
    rw [← hsc_eq]
    simp only [hsc_ne, ↓reduceIte]

private lemma sym4MatStep3_eq (k : Fin 4) :
    (sym4GLStep3 k : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      Matrix.of ![![(sym4MatStep3 k).1, (sym4MatStep3 k).2.1],
        ![(sym4MatStep3 k).2.2.1, (sym4MatStep3 k).2.2.2]] := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

private lemma sym4MatStep2_eq (k : Fin 4) :
    (sym4GLStep2 k : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      Matrix.of ![![(sym4MatStep2 k).1, (sym4MatStep2 k).2.1],
        ![(sym4MatStep2 k).2.2.1, (sym4MatStep2 k).2.2.2]] := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

private lemma sym4MatStep1_eq (k : Fin 4) :
    (sym4GLStep1 k : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      Matrix.of ![![(sym4MatStep1 k).1, (sym4MatStep1 k).2.1],
        ![(sym4MatStep1 k).2.2.1, (sym4MatStep1 k).2.2.2]] := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

private lemma sym4ToGL_coe_eq_mat (σ : Equiv.Perm (Fin 4)) :
    let M := mat2Mul (sym4MatStep3 (sym4Idx3 σ))
      (mat2Mul (sym4MatStep2 (sym4Idx2 σ)) (sym4MatStep1 (sym4Idx1 σ)))
    (sym4ToGL σ : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      Matrix.of ![![M.1, M.2.1], ![M.2.2.1, M.2.2.2]] := by
  dsimp [sym4ToGL]
  rw [sym4MatStep3_eq, sym4MatStep2_eq, sym4MatStep1_eq]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [mat2Mul]

private lemma sym4_stab_base_check :
    ∀ (k3 : Fin 4) (k2 : Fin 3) (k1 : Fin 2),
      mat2ActModel24Fast
          (mat2Mul (sym4MatStep3 k3)
            (mat2Mul (sym4MatStep2 ⟨k2.1, by omega⟩) (sym4MatStep1 ⟨k1.1, by omega⟩)))
          baseModel24 = baseModel24 →
        k3 = 3 ∧ k2 = 2 ∧ k1 = 1 := by
  decide

private lemma bijective_sym4ToPGL_baseModel24 :
    Function.Bijective (fun σ : Equiv.Perm (Fin 4) ↦ sym4ToPGL σ • baseModel24) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun σ₁ σ₂ h ↦ ?_, ?_⟩
  · have h' : sym4ToPGL σ₁ • baseModel24 = sym4ToPGL σ₂ • baseModel24 := h
    have hinv : sym4ToPGL (σ₂⁻¹ * σ₁) • baseModel24 = baseModel24 := by
      rw [map_mul, map_inv, mul_smul, h', inv_smul_smul]
    set σ := σ₂⁻¹ * σ₁
    obtain ⟨hfac, hk2_ne, _, hk1_or⟩ := sym4Perm_decomp σ
    have hk2 : (sym4Idx2 σ).1 < 3 := by
      have hlt := (sym4Idx2 σ).isLt
      have hne : (sym4Idx2 σ).1 ≠ 3 := fun hv ↦ hk2_ne (Fin.ext hv)
      omega
    have hk1 : (sym4Idx1 σ).1 < 2 := by
      rcases hk1_or with h01 | h01 <;> simp [h01]
    rw [sym4ToPGL_apply, pgl2_mk_smul_cosetModel24_eq_mat2 (sym4ToGL σ) _
      (sym4ToGL_coe_eq_mat σ)] at hinv
    have hchk := sym4_stab_base_check (sym4Idx3 σ) ⟨(sym4Idx2 σ).1, hk2⟩
      ⟨(sym4Idx1 σ).1, hk1⟩ hinv
    have hk3_eq : sym4Idx3 σ = 3 := hchk.1
    have hk2_eq : sym4Idx2 σ = 2 := Fin.ext (by simpa using congrArg Fin.val hchk.2.1)
    have hk1_eq : sym4Idx1 σ = 1 := Fin.ext (by simpa using congrArg Fin.val hchk.2.2)
    have hσ_eq : σ = 1 := by
      rw [← hfac, hk3_eq, hk2_eq, hk1_eq]
      decide
    exact (inv_mul_eq_one.mp hσ_eq).symm
  · rw [Fintype.card_perm, Fintype.card_fin, card_cosetModel24]
    decide

/-- `sym4ToPGL` is injective. -/
theorem injective_sym4ToPGL : Function.Injective sym4ToPGL := fun _ _ h ↦
  bijective_sym4ToPGL_baseModel24.1 (congrArg (· • baseModel24) h)

/-- `sym4ToPGL` meets `pgl2_7Subgroup14` trivially (`sym4ToPGL.range ⊓ pgl2_7Subgroup14 = ⊥`). -/
theorem sym4ToPGL_disjoint_subgroup14 : sym4ToPGL.range ⊓ pgl2_7Subgroup14 = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨⟨σ, rfl⟩, hg14⟩
  have hstab : sym4ToPGL σ ∈ MulAction.stabilizer PGL(2, ZMod 7) baseModel24 := by
    rw [stabilizer_baseModel24]; exact hg14
  have hg14' : sym4ToPGL σ • baseModel24 = baseModel24 :=
    (MulAction.mem_stabilizer_iff).mp hstab
  have hσ : σ = 1 := bijective_sym4ToPGL_baseModel24.1 <| by
    change sym4ToPGL σ • baseModel24 = sym4ToPGL 1 • baseModel24
    rw [map_one, one_smul]
    exact hg14'
  rw [hσ, map_one]
  rfl

/-- Left-`Equiv.Perm (Fin 4)`-equivariant bijection
`Equiv.Perm (Fin 4) ≃ (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)`. -/
noncomputable def sym4EquivPGLCoset :
    Equiv.Perm (Fin 4) ≃ (PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) :=
  (Equiv.ofBijective _ bijective_sym4ToPGL_baseModel24).trans pgl2_7CosetEquivModel24.symm

/-- `sym4EquivPGLCoset` sends `σ` to the coset `(sym4ToPGL σ : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14)`.
-/
@[simp]
theorem sym4EquivPGLCoset_apply (σ : Equiv.Perm (Fin 4)) :
    sym4EquivPGLCoset σ = (sym4ToPGL σ : PGL(2, ZMod 7) ⧸ pgl2_7Subgroup14) := by
  apply pgl2_7CosetEquivModel24.injective
  rw [sym4EquivPGLCoset, Equiv.trans_apply, pgl2_7CosetEquivModel24.apply_symm_apply,
    Equiv.ofBijective_apply, pgl2_7CosetEquivModel24_mk]

/-- `sym4EquivPGLCoset` is left-`Equiv.Perm (Fin 4)`-equivariant. -/
theorem sym4EquivPGLCoset_mul (σ τ : Equiv.Perm (Fin 4)) :
    sym4EquivPGLCoset (σ * τ) = sym4ToPGL σ • sym4EquivPGLCoset τ := by
  rw [sym4EquivPGLCoset_apply, sym4EquivPGLCoset_apply, map_mul]
  rfl

end Sym4Complement

end Papers.arxiv_2112_00276

end
