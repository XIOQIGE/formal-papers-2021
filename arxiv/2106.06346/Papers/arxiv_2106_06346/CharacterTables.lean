module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihong Xia, Tingjie Zhou, "Symmetry in
   n-body problem via group representations", arXiv:2106.06346,
   https://arxiv.org/abs/2106.06346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06346.GroupRepresentations

import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Character Tables of $D_4$ and $S_3$

This module formalizes the explicit generators, conjugacy classes, irreducible representations, and
character tables of the dihedral group $D_4$ (Section 2.5, Table 2) and the symmetric group $S_3$
(Section 2.6, Table 3) of Zhihong Xia and Tingjie Zhou, *Symmetry in $n$-body problem via group
representations* (`arXiv:2106.06346`), in Lean under standard Lean axioms.

## Main declarations

* `d4e`, `d4a`, `d4r`, `card_d4`, `d4RealIrrep1`–`d4RealIrrep5`, `d4Irrep1`–`d4Irrep5`,
  `d4IrrepFamily`: generators, group order, conjugacy classes, real and complex irreducible
  representations, and complete character table of $D_4$.
* `s3I`, `s3T`, `s3R`, `card_s3`, `s3MatI`–`s3MatTR2`, `s3PermRep`, `s3RealIrrep1`–`s3RealIrrep3`,
  `s3Irrep1`–`s3Irrep3`, `s3IrrepFamily`: generators, group order, degree-$3$ faithful permutation
  matrices, conjugacy classes, real and complex irreducible representations, and complete character
  table of $S_3$.

## Source correspondence

* Section 2.5 (`main_rev.tex`, lines 292–358, Table 2 `\label{d4}`):
  `d4e`, `d4a`, `d4r`, conjugacy classes of `DihedralGroup 4`, `d4RealIrrep1`–`d4RealIrrep5`,
  `d4Irrep1`–`d4Irrep5`, and `d4_charTable_irrep1`–`d4_charTable_irrep5`.
* Section 2.6 (`main_rev.tex`, lines 360–464, Table 3 `\label{tab:my_label3}`):
  `s3I`, `s3T`, `s3R`, `s3MatI`–`s3MatTR2`, `s3PermRep`, conjugacy classes of
  `Equiv.Perm (Fin 3)`, `s3Irrep1`–`s3Irrep3`, and `s3_charTable_irrep1`–`s3_charTable_irrep3`.
-/

public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators Matrix Polynomial

/-! ### Section 2.5: The Dihedral Group $D_4$ and Its Character Table -/

/-- Identity element $e = 1$ of $D_4$. -/
@[expose] def d4e : DihedralGroup 4 := 1

/-- Rotation generator $a \in D_4$ (rotation by $\pi/2$). -/
@[expose] def d4a : DihedralGroup 4 := DihedralGroup.r 1

/-- Reflection generator $r \in D_4$. -/
@[expose] def d4r : DihedralGroup 4 := DihedralGroup.sr 0

theorem d4a_pow_four : d4a ^ 4 = d4e := by decide

theorem d4r_sq : d4r ^ 2 = d4e := by decide

theorem d4r_mul_d4a_sq : (d4r * d4a) ^ 2 = d4e := by decide

theorem card_d4 : Fintype.card (DihedralGroup 4) = 8 :=
  DihedralGroup.card

/-- Explicit enumeration of the 8 elements of $D_4$:
$e, a, a^2, a^3, r, ar, a^2 r, a^3 r$. -/
theorem d4_univ_eq :
    (Finset.univ : Finset (DihedralGroup 4)) =
      {d4e, d4a, d4a ^ 2, d4a ^ 3, d4r, d4a * d4r, d4a ^ 2 * d4r, d4a ^ 3 * d4r} := by
  decide

/-- Explicit conjugacy classes of $D_4$:
$\{e\}$, $\{a, a^3\}$, $\{a^2\}$, $\{r, a^2 r\}$, and $\{ar, a^3 r\}$. -/
theorem d4_conjClasses_carriers :
    ({x : DihedralGroup 4 | IsConj d4e x} = {d4e}) ∧
    ({x : DihedralGroup 4 | IsConj d4a x} = {d4a, d4a ^ 3}) ∧
    ({x : DihedralGroup 4 | IsConj (d4a ^ 2) x} = {d4a ^ 2}) ∧
    ({x : DihedralGroup 4 | IsConj d4r x} = {d4r, d4a ^ 2 * d4r}) ∧
    ({x : DihedralGroup 4 | IsConj (d4a * d4r) x} = {d4a * d4r, d4a ^ 3 * d4r}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x;
     decide)

theorem d4_conjClasses_univ :
    (Finset.univ : Finset (ConjClasses (DihedralGroup 4))) =
      {ConjClasses.mk d4e, ConjClasses.mk d4a, ConjClasses.mk (d4a ^ 2),
       ConjClasses.mk d4r, ConjClasses.mk (d4a * d4r)} := by
  ext C
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    ConjClasses.mk_eq_mk_iff_isConj, true_iff]
  revert g
  decide

theorem card_conjClasses_d4 : Fintype.card (ConjClasses (DihedralGroup 4)) = 5 := by
  rw [← Finset.card_univ, d4_conjClasses_univ]
  have h01 : ConjClasses.mk d4e ≠ ConjClasses.mk d4a := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h02 : ConjClasses.mk d4e ≠ ConjClasses.mk (d4a ^ 2) := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h03 : ConjClasses.mk d4e ≠ ConjClasses.mk d4r := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h04 : ConjClasses.mk d4e ≠ ConjClasses.mk (d4a * d4r) := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h12 : ConjClasses.mk d4a ≠ ConjClasses.mk (d4a ^ 2) := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h13 : ConjClasses.mk d4a ≠ ConjClasses.mk d4r := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h14 : ConjClasses.mk d4a ≠ ConjClasses.mk (d4a * d4r) := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h23 : ConjClasses.mk (d4a ^ 2) ≠ ConjClasses.mk d4r := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h24 : ConjClasses.mk (d4a ^ 2) ≠ ConjClasses.mk (d4a * d4r) := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h34 : ConjClasses.mk d4r ≠ ConjClasses.mk (d4a * d4r) := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]

/-- Construct a real degree-$1$ representation of `G` from a homomorphism into `ℝˣ`. -/
@[expose] def realMatRepOfUnitsHom {G : Type*} [Group G] (φ : G →* ℝˣ) : RealMatRep G 1 :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp φ

@[simp]
theorem realMatRepOfUnitsHom_apply_entry {G : Type*} [Group G] (φ : G →* ℝˣ) (g : G) :
    (realMatRepOfUnitsHom φ g).1 0 0 = (φ g : ℝ) :=
  rfl

private def d4Sign2 : DihedralGroup 4 →* ℤˣ where
  toFun g := match g with | DihedralGroup.r _ => 1 | DihedralGroup.sr _ => -1
  map_one' := rfl
  map_mul' := by decide

private def d4Sign3 : DihedralGroup 4 →* ℤˣ where
  toFun g := match g with
    | DihedralGroup.r i => if i.val % 2 = 0 then 1 else -1
    | DihedralGroup.sr i => if i.val % 2 = 0 then 1 else -1
  map_one' := rfl
  map_mul' := by decide

private def d4Sign4 : DihedralGroup 4 →* ℤˣ where
  toFun g := match g with
    | DihedralGroup.r i => if i.val % 2 = 0 then 1 else -1
    | DihedralGroup.sr i => if i.val % 2 = 0 then -1 else 1
  map_one' := rfl
  map_mul' := by decide

private def intUnitsToRealUnits : ℤˣ →* ℝˣ :=
  Units.map (Int.castRingHom ℝ).toMonoidHom

/-- Trivial real degree-$1$ representation of $D_4$ ($\chi_1$). -/
def d4RealIrrep1 : RealMatRep (DihedralGroup 4) 1 :=
  realMatRepOfUnitsHom (1 : DihedralGroup 4 →* ℝˣ)

/-- Orientation-sign real degree-$1$ representation of $D_4$ ($\chi_2$: rotations $\mapsto 1$,
reflections $\mapsto -1$). -/
def d4RealIrrep2 : RealMatRep (DihedralGroup 4) 1 :=
  realMatRepOfUnitsHom (intUnitsToRealUnits.comp d4Sign2)

/-- Real degree-$1$ representation of $D_4$ sending $a \mapsto -1$ and $r \mapsto 1$ ($\chi_3$). -/
def d4RealIrrep3 : RealMatRep (DihedralGroup 4) 1 :=
  realMatRepOfUnitsHom (intUnitsToRealUnits.comp d4Sign3)

/-- Real degree-$1$ representation of $D_4$ sending $a \mapsto -1$ and $r \mapsto -1$ ($\chi_4$). -/
def d4RealIrrep4 : RealMatRep (DihedralGroup 4) 1 :=
  realMatRepOfUnitsHom (intUnitsToRealUnits.comp d4Sign4)

/-- Integral $2 \times 2$ matrices for the standard degree-$2$ representation of $D_4$. -/
private def d4Mat2Int : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
  | DihedralGroup.r i =>
    if i = 0 then !![1, 0; 0, 1]
    else if i = 1 then !![0, -1; 1, 0]
    else if i = 2 then !![-1, 0; 0, -1]
    else !![0, 1; -1, 0]
  | DihedralGroup.sr i =>
    if i = 0 then !![-1, 0; 0, 1]
    else if i = 1 then !![0, 1; 1, 0]
    else if i = 2 then !![1, 0; 0, -1]
    else !![0, -1; -1, 0]

private theorem d4Mat2Int_one : d4Mat2Int 1 = 1 := by decide

private theorem d4Mat2Int_mul (g h : DihedralGroup 4) :
    d4Mat2Int (g * h) = d4Mat2Int g * d4Mat2Int h := by
  revert g h
  decide

/-- Planar $2 \times 2$ matrices for the standard degree-$2$ representation of $D_4$, where
$a \mapsto \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ and
$r \mapsto \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$. -/
private def d4Mat2 (g : DihedralGroup 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  (d4Mat2Int g).map (Int.castRingHom ℝ)

private theorem d4Mat2_one : d4Mat2 1 = 1 := by
  rw [d4Mat2, d4Mat2Int_one, Matrix.map_one _ (map_zero _) (map_one _)]

private theorem d4Mat2_mul (g h : DihedralGroup 4) :
    d4Mat2 (g * h) = d4Mat2 g * d4Mat2 h := by
  simp only [d4Mat2, d4Mat2Int_mul]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, eq_intCast, Int.cast_sum, Int.cast_mul]

/-- Standard real degree-$2$ representation of $D_4$ ($\chi_5$). -/
def d4RealIrrep5 : RealMatRep (DihedralGroup 4) 2 where
  toFun g :=
    ⟨d4Mat2 g, d4Mat2 g⁻¹,
     by rw [← d4Mat2_mul, mul_inv_cancel, d4Mat2_one],
     by rw [← d4Mat2_mul, inv_mul_cancel, d4Mat2_one]⟩
  map_one' := Units.ext d4Mat2_one
  map_mul' g h := Units.ext (d4Mat2_mul g h)

theorem d4RealIrrep5_d4a : (d4RealIrrep5 d4a).1 = !![0, -1; 1, 0] := by
  have h : d4Mat2Int d4a = !![0, -1; 1, 0] := by decide
  change d4Mat2 d4a = !![0, -1; 1, 0]
  rw [d4Mat2, h]
  ext r c; fin_cases r <;> fin_cases c <;> simp

theorem d4RealIrrep5_d4r : (d4RealIrrep5 d4r).1 = !![-1, 0; 0, 1] := by
  have h : d4Mat2Int d4r = !![-1, 0; 0, 1] := by decide
  change d4Mat2 d4r = !![-1, 0; 0, 1]
  rw [d4Mat2, h]
  ext r c; fin_cases r <;> fin_cases c <;> simp

/-- First degree-$1$ complex irreducible representation $\mathscr{D}_1$ of $D_4$. -/
noncomputable def d4Irrep1 : MatRep (DihedralGroup 4) 1 := d4RealIrrep1.toComplex

/-- Second degree-$1$ complex irreducible representation $\mathscr{D}_2$ of $D_4$. -/
noncomputable def d4Irrep2 : MatRep (DihedralGroup 4) 1 := d4RealIrrep2.toComplex

/-- Third degree-$1$ complex irreducible representation $\mathscr{D}_3$ of $D_4$. -/
noncomputable def d4Irrep3 : MatRep (DihedralGroup 4) 1 := d4RealIrrep3.toComplex

/-- Fourth degree-$1$ complex irreducible representation $\mathscr{D}_4$ of $D_4$. -/
noncomputable def d4Irrep4 : MatRep (DihedralGroup 4) 1 := d4RealIrrep4.toComplex

/-- Faithful degree-$2$ complex irreducible representation $\mathscr{D}_5$ of $D_4$. -/
noncomputable def d4Irrep5 : MatRep (DihedralGroup 4) 2 := d4RealIrrep5.toComplex

/-- All entries of the irreducible character table of $D_4$ for
$\chi_1, \dots, \chi_5$ evaluated on $e, a, a^3, a^2, r, a^2 r, ar, a^3 r$. -/
theorem d4_charTable_irrep1 :
    matCharacter d4Irrep1 d4e = 1 ∧
    matCharacter d4Irrep1 d4a = 1 ∧
    matCharacter d4Irrep1 (d4a ^ 3) = 1 ∧
    matCharacter d4Irrep1 (d4a ^ 2) = 1 ∧
    matCharacter d4Irrep1 d4r = 1 ∧
    matCharacter d4Irrep1 (d4a ^ 2 * d4r) = 1 ∧
    matCharacter d4Irrep1 (d4a * d4r) = 1 ∧
    matCharacter d4Irrep1 (d4a ^ 3 * d4r) = 1 := by
  have heval : ∀ g : DihedralGroup 4, matCharacter d4Irrep1 g = 1 := fun g => by
    rw [d4Irrep1, matCharacter_toComplex, Matrix.trace_fin_one]
    simp [d4RealIrrep1]
  simp only [heval, and_self]

theorem d4_charTable_irrep2 :
    matCharacter d4Irrep2 d4e = 1 ∧
    matCharacter d4Irrep2 d4a = 1 ∧
    matCharacter d4Irrep2 (d4a ^ 3) = 1 ∧
    matCharacter d4Irrep2 (d4a ^ 2) = 1 ∧
    matCharacter d4Irrep2 d4r = -1 ∧
    matCharacter d4Irrep2 (d4a ^ 2 * d4r) = -1 ∧
    matCharacter d4Irrep2 (d4a * d4r) = -1 ∧
    matCharacter d4Irrep2 (d4a ^ 3 * d4r) = -1 := by
  have heval : ∀ g : DihedralGroup 4,
      matCharacter d4Irrep2 g = (((d4Sign2 g : ℤ) : ℂ)) := fun g => by
    rw [d4Irrep2, matCharacter_toComplex, Matrix.trace_fin_one, d4RealIrrep2,
      realMatRepOfUnitsHom_apply_entry]
    simp [intUnitsToRealUnits]
  have h1 : (d4Sign2 d4e : ℤ) = 1 := by decide
  have h2 : (d4Sign2 d4a : ℤ) = 1 := by decide
  have h3 : (d4Sign2 (d4a ^ 3) : ℤ) = 1 := by decide
  have h4 : (d4Sign2 (d4a ^ 2) : ℤ) = 1 := by decide
  have h5 : (d4Sign2 d4r : ℤ) = -1 := by decide
  have h6 : (d4Sign2 (d4a ^ 2 * d4r) : ℤ) = -1 := by decide
  have h7 : (d4Sign2 (d4a * d4r) : ℤ) = -1 := by decide
  have h8 : (d4Sign2 (d4a ^ 3 * d4r) : ℤ) = -1 := by decide
  simp only [heval, h1, h2, h3, h4, h5, h6, h7, h8, Int.cast_one, Int.cast_neg, and_self]

theorem d4_charTable_irrep3 :
    matCharacter d4Irrep3 d4e = 1 ∧
    matCharacter d4Irrep3 d4a = -1 ∧
    matCharacter d4Irrep3 (d4a ^ 3) = -1 ∧
    matCharacter d4Irrep3 (d4a ^ 2) = 1 ∧
    matCharacter d4Irrep3 d4r = 1 ∧
    matCharacter d4Irrep3 (d4a ^ 2 * d4r) = 1 ∧
    matCharacter d4Irrep3 (d4a * d4r) = -1 ∧
    matCharacter d4Irrep3 (d4a ^ 3 * d4r) = -1 := by
  have heval : ∀ g : DihedralGroup 4,
      matCharacter d4Irrep3 g = (((d4Sign3 g : ℤ) : ℂ)) := fun g => by
    rw [d4Irrep3, matCharacter_toComplex, Matrix.trace_fin_one, d4RealIrrep3,
      realMatRepOfUnitsHom_apply_entry]
    simp [intUnitsToRealUnits]
  have h1 : (d4Sign3 d4e : ℤ) = 1 := by decide
  have h2 : (d4Sign3 d4a : ℤ) = -1 := by decide
  have h3 : (d4Sign3 (d4a ^ 3) : ℤ) = -1 := by decide
  have h4 : (d4Sign3 (d4a ^ 2) : ℤ) = 1 := by decide
  have h5 : (d4Sign3 d4r : ℤ) = 1 := by decide
  have h6 : (d4Sign3 (d4a ^ 2 * d4r) : ℤ) = 1 := by decide
  have h7 : (d4Sign3 (d4a * d4r) : ℤ) = -1 := by decide
  have h8 : (d4Sign3 (d4a ^ 3 * d4r) : ℤ) = -1 := by decide
  simp only [heval, h1, h2, h3, h4, h5, h6, h7, h8, Int.cast_one, Int.cast_neg, and_self]

theorem d4_charTable_irrep4 :
    matCharacter d4Irrep4 d4e = 1 ∧
    matCharacter d4Irrep4 d4a = -1 ∧
    matCharacter d4Irrep4 (d4a ^ 3) = -1 ∧
    matCharacter d4Irrep4 (d4a ^ 2) = 1 ∧
    matCharacter d4Irrep4 d4r = -1 ∧
    matCharacter d4Irrep4 (d4a ^ 2 * d4r) = -1 ∧
    matCharacter d4Irrep4 (d4a * d4r) = 1 ∧
    matCharacter d4Irrep4 (d4a ^ 3 * d4r) = 1 := by
  have heval : ∀ g : DihedralGroup 4,
      matCharacter d4Irrep4 g = (((d4Sign4 g : ℤ) : ℂ)) := fun g => by
    rw [d4Irrep4, matCharacter_toComplex, Matrix.trace_fin_one, d4RealIrrep4,
      realMatRepOfUnitsHom_apply_entry]
    simp [intUnitsToRealUnits]
  have h1 : (d4Sign4 d4e : ℤ) = 1 := by decide
  have h2 : (d4Sign4 d4a : ℤ) = -1 := by decide
  have h3 : (d4Sign4 (d4a ^ 3) : ℤ) = -1 := by decide
  have h4 : (d4Sign4 (d4a ^ 2) : ℤ) = 1 := by decide
  have h5 : (d4Sign4 d4r : ℤ) = -1 := by decide
  have h6 : (d4Sign4 (d4a ^ 2 * d4r) : ℤ) = -1 := by decide
  have h7 : (d4Sign4 (d4a * d4r) : ℤ) = 1 := by decide
  have h8 : (d4Sign4 (d4a ^ 3 * d4r) : ℤ) = 1 := by decide
  simp only [heval, h1, h2, h3, h4, h5, h6, h7, h8, Int.cast_one, Int.cast_neg, and_self]

theorem d4_charTable_irrep5 :
    matCharacter d4Irrep5 d4e = 2 ∧
    matCharacter d4Irrep5 d4a = 0 ∧
    matCharacter d4Irrep5 (d4a ^ 3) = 0 ∧
    matCharacter d4Irrep5 (d4a ^ 2) = -2 ∧
    matCharacter d4Irrep5 d4r = 0 ∧
    matCharacter d4Irrep5 (d4a ^ 2 * d4r) = 0 ∧
    matCharacter d4Irrep5 (d4a * d4r) = 0 ∧
    matCharacter d4Irrep5 (d4a ^ 3 * d4r) = 0 := by
  have heval : ∀ g : DihedralGroup 4,
      matCharacter d4Irrep5 g = ((Matrix.trace (d4Mat2Int g) : ℤ) : ℂ) := fun g => by
    rw [d4Irrep5, matCharacter_toComplex]
    change (((Matrix.trace (d4Mat2 g) : ℝ) : ℂ)) = _
    simp only [d4Mat2, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, eq_intCast,
      Int.cast_sum]
    norm_cast
  have h1 : Matrix.trace (d4Mat2Int d4e) = 2 := by decide
  have h2 : Matrix.trace (d4Mat2Int d4a) = 0 := by decide
  have h3 : Matrix.trace (d4Mat2Int (d4a ^ 3)) = 0 := by decide
  have h4 : Matrix.trace (d4Mat2Int (d4a ^ 2)) = -2 := by decide
  have h5 : Matrix.trace (d4Mat2Int d4r) = 0 := by decide
  have h6 : Matrix.trace (d4Mat2Int (d4a ^ 2 * d4r)) = 0 := by decide
  have h7 : Matrix.trace (d4Mat2Int (d4a * d4r)) = 0 := by decide
  have h8 : Matrix.trace (d4Mat2Int (d4a ^ 3 * d4r)) = 0 := by decide
  simp only [heval, h1, h2, h3, h4, h5, h6, h7, h8]
  norm_num

theorem isIrreducible_d4Irrep1 : IsIrreducibleMatRep d4Irrep1 :=
  isIrreducibleMatRep_of_deg_one d4Irrep1

theorem isIrreducible_d4Irrep2 : IsIrreducibleMatRep d4Irrep2 :=
  isIrreducibleMatRep_of_deg_one d4Irrep2

theorem isIrreducible_d4Irrep3 : IsIrreducibleMatRep d4Irrep3 :=
  isIrreducibleMatRep_of_deg_one d4Irrep3

theorem isIrreducible_d4Irrep4 : IsIrreducibleMatRep d4Irrep4 :=
  isIrreducibleMatRep_of_deg_one d4Irrep4

theorem isIrreducible_d4Irrep5 : IsIrreducibleMatRep d4Irrep5 := by
  rw [isIrreducibleMatRep_iff_charInner_self_eq_one]
  refine ⟨by norm_num, ?_⟩
  rw [charInner_apply, card_d4]
  have hnodup : ([d4e, d4a, d4a ^ 2, d4a ^ 3, d4r, d4a * d4r, d4a ^ 2 * d4r, d4a ^ 3 * d4r] :
      List (DihedralGroup 4)).Nodup := by decide
  have hfinset : (Finset.univ : Finset (DihedralGroup 4)) =
      ([d4e, d4a, d4a ^ 2, d4a ^ 3, d4r, d4a * d4r, d4a ^ 2 * d4r, d4a ^ 3 * d4r] :
        List (DihedralGroup 4)).toFinset := by
    ext x; simp [d4_univ_eq]
  rw [hfinset, List.sum_toFinset _ hnodup]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := d4_charTable_irrep5
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    c1, c2, c3, c4, c5, c6, c7, c8]
  norm_num

/-- Degree function `[1, 1, 1, 1, 2]` of the five irreducible representations of $D_4$. -/
@[expose] def d4IrrepDeg : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

/-- Complete indexed family of the five irreducible complex representations of $D_4$. -/
@[expose] noncomputable def d4IrrepFamily : ∀ i : Fin 5, MatRep (DihedralGroup 4) (d4IrrepDeg i)
  | 0 => d4Irrep1
  | 1 => d4Irrep2
  | 2 => d4Irrep3
  | 3 => d4Irrep4
  | 4 => d4Irrep5

theorem d4IrrepFamily_isIrreducible (i : Fin 5) : IsIrreducibleMatRep (d4IrrepFamily i) := by
  fin_cases i
  · exact isIrreducible_d4Irrep1
  · exact isIrreducible_d4Irrep2
  · exact isIrreducible_d4Irrep3
  · exact isIrreducible_d4Irrep4
  · exact isIrreducible_d4Irrep5

theorem d4IrrepFamily_pairwise_inequiv :
    Pairwise fun i j : Fin 5 => ¬ MatRepEquivHet (d4IrrepFamily i) (d4IrrepFamily j) := by
  intro i j hij
  apply not_matRepEquivHet_of_matCharacter_ne
  intro hchar
  obtain ⟨c1e, c1a, -, -, c1r, -, -, -⟩ := d4_charTable_irrep1
  obtain ⟨c2e, c2a, -, -, c2r, -, -, -⟩ := d4_charTable_irrep2
  obtain ⟨c3e, c3a, -, -, c3r, -, -, -⟩ := d4_charTable_irrep3
  obtain ⟨c4e, c4a, -, -, c4r, -, -, -⟩ := d4_charTable_irrep4
  obtain ⟨c5e, c5a, -, -, c5r, -, -, -⟩ := d4_charTable_irrep5
  have hsig : ∀ k : Fin 5,
      (matCharacter (d4IrrepFamily k) d4e,
       matCharacter (d4IrrepFamily k) d4a,
       matCharacter (d4IrrepFamily k) d4r) =
      match k with
      | 0 => (1, 1, 1)
      | 1 => (1, 1, -1)
      | 2 => (1, -1, 1)
      | 3 => (1, -1, -1)
      | 4 => (2, 0, 0) := by
    intro k
    fin_cases k
    · change (matCharacter d4Irrep1 d4e, matCharacter d4Irrep1 d4a, matCharacter d4Irrep1 d4r) =
        (1, 1, 1)
      rw [c1e, c1a, c1r]
    · change (matCharacter d4Irrep2 d4e, matCharacter d4Irrep2 d4a, matCharacter d4Irrep2 d4r) =
        (1, 1, -1)
      rw [c2e, c2a, c2r]
    · change (matCharacter d4Irrep3 d4e, matCharacter d4Irrep3 d4a, matCharacter d4Irrep3 d4r) =
        (1, -1, 1)
      rw [c3e, c3a, c3r]
    · change (matCharacter d4Irrep4 d4e, matCharacter d4Irrep4 d4a, matCharacter d4Irrep4 d4r) =
        (1, -1, -1)
      rw [c4e, c4a, c4r]
    · change (matCharacter d4Irrep5 d4e, matCharacter d4Irrep5 d4a, matCharacter d4Irrep5 d4r) =
        (2, 0, 0)
      rw [c5e, c5a, c5r]
  have heq :
      (matCharacter (d4IrrepFamily i) d4e,
       matCharacter (d4IrrepFamily i) d4a,
       matCharacter (d4IrrepFamily i) d4r) =
      (matCharacter (d4IrrepFamily j) d4e,
       matCharacter (d4IrrepFamily j) d4a,
       matCharacter (d4IrrepFamily j) d4r) := by
    rw [congrFun hchar d4e, congrFun hchar d4a, congrFun hchar d4r]
  rw [hsig i, hsig j] at heq
  fin_cases i <;> fin_cases j <;> simp at hij heq <;> norm_num at heq

theorem d4IrrepFamily_exhausts {m : ℕ} (D : MatRep (DihedralGroup 4) m)
    (hD : IsIrreducibleMatRep D) :
    ∃ i : Fin 5, MatRepEquivHet D (d4IrrepFamily i) :=
  exists_equiv_of_irreducible_matRep_family d4IrrepFamily card_conjClasses_d4.symm
    d4IrrepFamily_isIrreducible d4IrrepFamily_pairwise_inequiv D hD

/-! ### Section 2.6: The Symmetric Group $S_3$ and Its Character Table -/

/-- Identity element $I \in S_3$. -/
@[expose] def s3I : Equiv.Perm (Fin 3) := 1

/-- Transposition $T = (2\,3) \in S_3$ (swapping indices `1` and `2` of `Fin 3`). -/
@[expose] def s3T : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Three-cycle $R = (1\,2\,3) \in S_3$ sending `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0` so `R⁻¹ 0 = 2`,
`R⁻¹ 1 = 0`, `R⁻¹ 2 = 1`. -/
@[expose] def s3R : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1

theorem s3R_eval : s3R 0 = 1 ∧ s3R 1 = 2 ∧ s3R 2 = 0 := by decide

theorem s3R_inv_eval : s3R⁻¹ 0 = 2 ∧ s3R⁻¹ 1 = 0 ∧ s3R⁻¹ 2 = 1 := by decide

/-- Degree-$3$ identity matrix $I$ in the permutation representation of $S_3$. -/
@[expose] def s3MatI : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- Degree-$3$ permutation matrix $T$ swapping the second and third coordinates. -/
@[expose] def s3MatT : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- Degree-$3$ cyclic permutation matrix $R$ of $S_3$. -/
@[expose] def s3MatR : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- Degree-$3$ cyclic permutation matrix $R^2$ of $S_3$. -/
@[expose] def s3MatR2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- Degree-$3$ permutation matrix $TR$ of $S_3$. -/
@[expose] def s3MatTR : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

/-- Degree-$3$ permutation matrix $TR^2$ of $S_3$. -/
@[expose] def s3MatTR2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

private def permMat3Int (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if j = σ⁻¹ i then 1 else 0

private def permMat3 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (permMat3Int σ).map (Int.castRingHom ℝ)

private theorem permMat3Int_one : permMat3Int 1 = 1 := by decide

private theorem permMat3Int_mul (σ τ : Equiv.Perm (Fin 3)) :
    permMat3Int (σ * τ) = permMat3Int σ * permMat3Int τ := by
  revert σ τ
  decide

private theorem permMat3_one : permMat3 1 = 1 := by
  rw [permMat3, permMat3Int_one, Matrix.map_one _ (map_zero _) (map_one _)]

private theorem permMat3_mul (σ τ : Equiv.Perm (Fin 3)) :
    permMat3 (σ * τ) = permMat3 σ * permMat3 τ := by
  simp only [permMat3, permMat3Int_mul]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, eq_intCast, Int.cast_sum, Int.cast_mul]

/-- Faithful degree-$3$ permutation matrix representation of $S_3$ sending $\sigma \in S_3$ to
the matrix with $(i, j)$-entry $1$ when $j = \sigma^{-1}(i)$ and $0$ otherwise. -/
def s3PermRep : RealMatRep (Equiv.Perm (Fin 3)) 3 where
  toFun σ :=
    ⟨permMat3 σ, permMat3 σ⁻¹,
     by rw [← permMat3_mul, mul_inv_cancel, permMat3_one],
     by rw [← permMat3_mul, inv_mul_cancel, permMat3_one]⟩
  map_one' := Units.ext permMat3_one
  map_mul' σ τ := Units.ext (permMat3_mul σ τ)

theorem s3PermRep_injective : Function.Injective s3PermRep := by
  intro σ τ h
  apply Equiv.ext
  intro j
  have hentry : (s3PermRep σ).1 (σ j) j = (s3PermRep τ).1 (σ j) j :=
    congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) ℝ => M.1 (σ j) j) h
  change permMat3 σ (σ j) j = permMat3 τ (σ j) j at hentry
  simp only [permMat3, Matrix.map_apply, permMat3Int, Matrix.of_apply, eq_intCast] at hentry
  have hσ : σ⁻¹ (σ j) = j := σ.symm_apply_apply j
  rw [hσ, ite_eq_left rfl] at hentry
  split_ifs at hentry with hjt
  · exact ((congrArg τ hjt).trans (τ.apply_symm_apply (σ j))).symm
  · norm_num at hentry

/-- Evaluation of `s3PermRep` on $I, T, R, R^2, TR, TR^2$ matches the explicit $3 \times 3$
permutation matrices `s3MatI` through `s3MatTR2`. -/
theorem s3PermRep_matrices :
    (s3PermRep s3I).1 = s3MatI ∧
    (s3PermRep s3T).1 = s3MatT ∧
    (s3PermRep s3R).1 = s3MatR ∧
    (s3PermRep (s3R ^ 2)).1 = s3MatR2 ∧
    (s3PermRep (s3T * s3R)).1 = s3MatTR ∧
    (s3PermRep (s3T * s3R ^ 2)).1 = s3MatTR2 := by
  have hI : permMat3Int s3I = !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by decide
  have hT : permMat3Int s3T = !![1, 0, 0; 0, 0, 1; 0, 1, 0] := by decide
  have hR : permMat3Int s3R = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by decide
  have hR2 : permMat3Int (s3R ^ 2) = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by decide
  have hTR : permMat3Int (s3T * s3R) = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by decide
  have hTR2 : permMat3Int (s3T * s3R ^ 2) = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := by decide
  have hval : ∀ σ : Equiv.Perm (Fin 3), (s3PermRep σ).1 = permMat3 σ := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval, permMat3, hI]; ext i j; fin_cases i <;> fin_cases j <;> simp [s3MatI]
  · rw [hval, permMat3, hT]; ext i j; fin_cases i <;> fin_cases j <;> simp [s3MatT]
  · rw [hval, permMat3, hR]; ext i j; fin_cases i <;> fin_cases j <;> simp [s3MatR]
  · rw [hval, permMat3, hR2]; ext i j; fin_cases i <;> fin_cases j <;> simp [s3MatR2]
  · rw [hval, permMat3, hTR]; ext i j; fin_cases i <;> fin_cases j <;> simp [s3MatTR]
  · rw [hval, permMat3, hTR2]; ext i j; fin_cases i <;> fin_cases j <;> simp [s3MatTR2]

theorem card_s3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide

theorem s3_univ_eq :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {s3I, s3R, s3R ^ 2, s3T, s3T * s3R, s3T * s3R ^ 2} := by
  decide

/-- Explicit conjugacy classes of $S_3$: $\{I\}$, $\{R, R^2\}$, and $\{T, TR, TR^2\}$. -/
theorem s3_conjClasses_carriers :
    ({x : Equiv.Perm (Fin 3) | IsConj s3I x} = {s3I}) ∧
    ({x : Equiv.Perm (Fin 3) | IsConj s3R x} = {s3R, s3R ^ 2}) ∧
    ({x : Equiv.Perm (Fin 3) | IsConj s3T x} = {s3T, s3T * s3R, s3T * s3R ^ 2}) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x;
     decide)

theorem s3_conjClasses_univ :
    (Finset.univ : Finset (ConjClasses (Equiv.Perm (Fin 3)))) =
      {ConjClasses.mk s3I, ConjClasses.mk s3R, ConjClasses.mk s3T} := by
  ext C
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    ConjClasses.mk_eq_mk_iff_isConj, true_iff]
  revert g
  decide

theorem card_conjClasses_s3 : Fintype.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
  rw [← Finset.card_univ, s3_conjClasses_univ]
  have h01 : ConjClasses.mk s3I ≠ ConjClasses.mk s3R := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h02 : ConjClasses.mk s3I ≠ ConjClasses.mk s3T := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  have h12 : ConjClasses.mk s3R ≠ ConjClasses.mk s3T := by
    rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj]; decide
  simp [h01, h02, h12]

/-- Trivial real degree-$1$ representation $\mathscr{D}_1(A) = 1$ of $S_3$. -/
def s3RealIrrep1 : RealMatRep (Equiv.Perm (Fin 3)) 1 :=
  realMatRepOfUnitsHom (1 : Equiv.Perm (Fin 3) →* ℝˣ)

/-- Trivial complex degree-$1$ irreducible representation $\mathscr{D}_1$ of $S_3$. -/
noncomputable def s3Irrep1 : MatRep (Equiv.Perm (Fin 3)) 1 := s3RealIrrep1.toComplex

/-- Determinant real degree-$1$ representation $\mathscr{D}_2(A) = \det(A)$ of $S_3$
built directly via `Matrix.GeneralLinearGroup.det` on `s3PermRep`. -/
def s3RealIrrep2 : RealMatRep (Equiv.Perm (Fin 3)) 1 :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (Matrix.GeneralLinearGroup.det.comp s3PermRep)

/-- Determinant complex degree-$1$ irreducible representation $\mathscr{D}_2$ of $S_3$. -/
noncomputable def s3Irrep2 : MatRep (Equiv.Perm (Fin 3)) 1 := s3RealIrrep2.toComplex

@[simp]
theorem s3Irrep2_apply_entry (A : Equiv.Perm (Fin 3)) :
    (s3Irrep2 A).1 0 0 = ((Matrix.det (s3PermRep A).1 : ℝ) : ℂ) := by
  rw [s3Irrep2, RealMatRep.toComplex_apply_entry, s3RealIrrep2]
  simp

/-- Map from Mathlib's canonical quadratic ring `Zsqrtd 3` ($\mathbb{Z}[\sqrt{3}]$) to $\mathbb{R}$,
sending $\sqrt{3} \mapsto \mathrm{Real.sqrt}\, 3$. -/
private noncomputable def zSqrt3ToReal : Zsqrtd 3 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 3, Real.mul_self_sqrt (by norm_num)⟩

private def s3Mat2Z (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) (Zsqrtd 3) :=
  if σ = s3I then !![⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨2, 0⟩]
  else if σ = s3T then !![⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-2, 0⟩]
  else if σ = s3R then !![⟨-1, 0⟩, ⟨0, -1⟩; ⟨0, 1⟩, ⟨-1, 0⟩]
  else if σ = s3R ^ 2 then !![⟨-1, 0⟩, ⟨0, 1⟩; ⟨0, -1⟩, ⟨-1, 0⟩]
  else if σ = s3T * s3R then !![⟨-1, 0⟩, ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩]
  else !![⟨-1, 0⟩, ⟨0, 1⟩; ⟨0, 1⟩, ⟨1, 0⟩]

private theorem s3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = s3I ∨ σ = s3T ∨ σ = s3R ∨ σ = s3R ^ 2 ∨ σ = s3T * s3R ∨ σ = s3T * s3R ^ 2 := by
  revert σ; decide

private theorem s3Mat2Z_one : s3Mat2Z 1 = !![⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨2, 0⟩] := by
  decide

private theorem s3Mat2Z_mul (σ τ : Equiv.Perm (Fin 3)) :
    (⟨2, 0⟩ : Zsqrtd 3) • s3Mat2Z (σ * τ) = s3Mat2Z σ * s3Mat2Z τ := by
  rcases s3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases s3_cases τ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Identity $2 \times 2$ matrix $\bar{I}$ for $\mathscr{D}_3$ of $S_3$. -/
@[expose] noncomputable def s3BarI : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]

/-- Reflection $2 \times 2$ matrix $\bar{T}$ for $\mathscr{D}_3$ of $S_3$. -/
@[expose] noncomputable def s3BarT : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Rotation $2 \times 2$ matrix $\bar{R} = R(2\pi/3)$ for $\mathscr{D}_3$ of $S_3$. -/
@[expose] noncomputable def s3BarR : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / 2, -Real.sqrt 3 / 2; Real.sqrt 3 / 2, -1 / 2]

/-- Rotation $2 \times 2$ matrix $\bar{R}^2$ for $\mathscr{D}_3$ of $S_3$. -/
@[expose] noncomputable def s3BarR2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / 2, Real.sqrt 3 / 2; -Real.sqrt 3 / 2, -1 / 2]

/-- Reflection $2 \times 2$ matrix $\bar{T}\bar{R}$ for $\mathscr{D}_3$ of $S_3$. -/
@[expose] noncomputable def s3BarTR : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / 2, -Real.sqrt 3 / 2; -Real.sqrt 3 / 2, 1 / 2]

/-- Reflection $2 \times 2$ matrix $\bar{T}\bar{R}^2$ for $\mathscr{D}_3$ of $S_3$. -/
@[expose] noncomputable def s3BarTR2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / 2, Real.sqrt 3 / 2; Real.sqrt 3 / 2, 1 / 2]

private noncomputable def s3Mat2 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (s3Mat2Z σ).map zSqrt3ToReal

private theorem s3Mat2_one : s3Mat2 1 = 1 := by
  rw [s3Mat2, s3Mat2Z_one]
  ext r c; fin_cases r <;> fin_cases c <;> simp [zSqrt3ToReal]

private theorem s3Mat2_mul (σ τ : Equiv.Perm (Fin 3)) :
    s3Mat2 (σ * τ) = s3Mat2 σ * s3Mat2 τ := by
  have h2z : zSqrt3ToReal ⟨2, 0⟩ = 2 := by
    change ((2 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 3 = 2
    norm_num
  have hmap := s3Mat2Z_mul σ τ
  ext r c
  have hrc := congrArg (fun M => zSqrt3ToReal (M r c)) hmap
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, h2z, Matrix.mul_apply, map_sum] at hrc
  simp only [s3Mat2, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, smul_eq_mul]
  calc
    (1 / 2 : ℝ) * zSqrt3ToReal (s3Mat2Z (σ * τ) r c)
        = (1 / 4 : ℝ) * (2 * zSqrt3ToReal (s3Mat2Z (σ * τ) r c)) := by ring
    _ = (1 / 4 : ℝ) * ∑ x, zSqrt3ToReal (s3Mat2Z σ r x) * zSqrt3ToReal (s3Mat2Z τ x c) := by
        rw [hrc]
    _ = ∑ x, ((1 / 2 : ℝ) * zSqrt3ToReal (s3Mat2Z σ r x)) *
          ((1 / 2 : ℝ) * zSqrt3ToReal (s3Mat2Z τ x c)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring

/-- Standard real degree-$2$ representation $\mathscr{D}_3$ of $S_3$. -/
noncomputable def s3RealIrrep3 : RealMatRep (Equiv.Perm (Fin 3)) 2 where
  toFun σ :=
    ⟨s3Mat2 σ, s3Mat2 σ⁻¹,
     by rw [← s3Mat2_mul, mul_inv_cancel, s3Mat2_one],
     by rw [← s3Mat2_mul, inv_mul_cancel, s3Mat2_one]⟩
  map_one' := Units.ext s3Mat2_one
  map_mul' σ τ := Units.ext (s3Mat2_mul σ τ)

/-- Complex degree-$2$ irreducible representation $\mathscr{D}_3$ of $S_3$. -/
noncomputable def s3Irrep3 : MatRep (Equiv.Perm (Fin 3)) 2 := s3RealIrrep3.toComplex

theorem s3RealIrrep3_matrices :
    (s3RealIrrep3 s3I).1 = s3BarI ∧
    (s3RealIrrep3 s3T).1 = s3BarT ∧
    (s3RealIrrep3 s3R).1 = s3BarR ∧
    (s3RealIrrep3 (s3R ^ 2)).1 = s3BarR2 ∧
    (s3RealIrrep3 (s3T * s3R)).1 = s3BarTR ∧
    (s3RealIrrep3 (s3T * s3R ^ 2)).1 = s3BarTR2 := by
  have hI : s3Mat2Z s3I = !![⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨2, 0⟩] := by decide
  have hT : s3Mat2Z s3T = !![⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-2, 0⟩] := by decide
  have hR : s3Mat2Z s3R = !![⟨-1, 0⟩, ⟨0, -1⟩; ⟨0, 1⟩, ⟨-1, 0⟩] := by decide
  have hR2 : s3Mat2Z (s3R ^ 2) = !![⟨-1, 0⟩, ⟨0, 1⟩; ⟨0, -1⟩, ⟨-1, 0⟩] := by decide
  have hTR : s3Mat2Z (s3T * s3R) = !![⟨-1, 0⟩, ⟨0, -1⟩; ⟨0, -1⟩, ⟨1, 0⟩] := by decide
  have hTR2 : s3Mat2Z (s3T * s3R ^ 2) = !![⟨-1, 0⟩, ⟨0, 1⟩; ⟨0, 1⟩, ⟨1, 0⟩] := by decide
  have hval : ∀ σ : Equiv.Perm (Fin 3), (s3RealIrrep3 σ).1 = s3Mat2 σ := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval, s3Mat2, hI]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [zSqrt3ToReal, s3BarI]
  · rw [hval, s3Mat2, hT]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [zSqrt3ToReal, s3BarT]
  · rw [hval, s3Mat2, hR]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [zSqrt3ToReal, s3BarR] <;> ring
  · rw [hval, s3Mat2, hR2]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [zSqrt3ToReal, s3BarR2] <;> ring
  · rw [hval, s3Mat2, hTR]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [zSqrt3ToReal, s3BarTR] <;> ring
  · rw [hval, s3Mat2, hTR2]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [zSqrt3ToReal, s3BarTR2] <;> ring

/-- Complete verification of every entry of the character table of $S_3$
for $\chi_1, \chi_2, \chi_3$ on $I, R, R^2, T, TR, TR^2$. -/
theorem s3_charTable_irrep1 :
    matCharacter s3Irrep1 s3I = 1 ∧
    matCharacter s3Irrep1 s3R = 1 ∧
    matCharacter s3Irrep1 (s3R ^ 2) = 1 ∧
    matCharacter s3Irrep1 s3T = 1 ∧
    matCharacter s3Irrep1 (s3T * s3R) = 1 ∧
    matCharacter s3Irrep1 (s3T * s3R ^ 2) = 1 := by
  have heval : ∀ g : Equiv.Perm (Fin 3), matCharacter s3Irrep1 g = 1 := fun g => by
    rw [s3Irrep1, matCharacter_toComplex, Matrix.trace_fin_one]
    simp [s3RealIrrep1]
  simp only [heval, and_self]

theorem s3_charTable_irrep2 :
    matCharacter s3Irrep2 s3I = 1 ∧
    matCharacter s3Irrep2 s3R = 1 ∧
    matCharacter s3Irrep2 (s3R ^ 2) = 1 ∧
    matCharacter s3Irrep2 s3T = -1 ∧
    matCharacter s3Irrep2 (s3T * s3R) = -1 ∧
    matCharacter s3Irrep2 (s3T * s3R ^ 2) = -1 := by
  obtain ⟨mI, mT, mR, mR2, mTR, mTR2⟩ := s3PermRep_matrices
  have hchar : ∀ A : Equiv.Perm (Fin 3),
      matCharacter s3Irrep2 A = ((Matrix.det (s3PermRep A).1 : ℝ) : ℂ) := by
    intro A
    rw [matCharacter_apply, Matrix.trace_fin_one, s3Irrep2_apply_entry]
  simp only [hchar, mI, mT, mR, mR2, mTR, mTR2, s3MatI, s3MatT, s3MatR, s3MatR2, s3MatTR,
    s3MatTR2, Matrix.det_fin_three]
  norm_num

theorem s3_charTable_irrep3 :
    matCharacter s3Irrep3 s3I = 2 ∧
    matCharacter s3Irrep3 s3R = -1 ∧
    matCharacter s3Irrep3 (s3R ^ 2) = -1 ∧
    matCharacter s3Irrep3 s3T = 0 ∧
    matCharacter s3Irrep3 (s3T * s3R) = 0 ∧
    matCharacter s3Irrep3 (s3T * s3R ^ 2) = 0 := by
  obtain ⟨mI, mT, mR, mR2, mTR, mTR2⟩ := s3RealIrrep3_matrices
  simp only [s3Irrep3, matCharacter_toComplex, mI, mT, mR, mR2, mTR, mTR2,
    s3BarI, s3BarT, s3BarR, s3BarR2, s3BarTR, s3BarTR2, Matrix.trace_fin_two_of]
  norm_num

theorem isIrreducible_s3Irrep1 : IsIrreducibleMatRep s3Irrep1 :=
  isIrreducibleMatRep_of_deg_one s3Irrep1

theorem isIrreducible_s3Irrep2 : IsIrreducibleMatRep s3Irrep2 :=
  isIrreducibleMatRep_of_deg_one s3Irrep2

theorem isIrreducible_s3Irrep3 : IsIrreducibleMatRep s3Irrep3 := by
  rw [isIrreducibleMatRep_iff_charInner_self_eq_one]
  refine ⟨by norm_num, ?_⟩
  rw [charInner_apply, card_s3]
  have hnodup : ([s3I, s3R, s3R ^ 2, s3T, s3T * s3R, s3T * s3R ^ 2] :
      List (Equiv.Perm (Fin 3))).Nodup := by decide
  have hfinset : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      ([s3I, s3R, s3R ^ 2, s3T, s3T * s3R, s3T * s3R ^ 2] :
        List (Equiv.Perm (Fin 3))).toFinset := by
    ext x; simp [s3_univ_eq]
  rw [hfinset, List.sum_toFinset _ hnodup]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := s3_charTable_irrep3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    c1, c2, c3, c4, c5, c6]
  norm_num

/-- Degree function `[1, 1, 2]` of the three irreducible representations of $S_3$. -/
@[expose] def s3IrrepDeg : Fin 3 → ℕ := ![1, 1, 2]

/-- Complete indexed family of the three irreducible complex representations of $S_3$. -/
@[expose] noncomputable def s3IrrepFamily : ∀ i : Fin 3, MatRep (Equiv.Perm (Fin 3)) (s3IrrepDeg i)
  | 0 => s3Irrep1
  | 1 => s3Irrep2
  | 2 => s3Irrep3

theorem s3IrrepFamily_isIrreducible (i : Fin 3) : IsIrreducibleMatRep (s3IrrepFamily i) := by
  fin_cases i
  · exact isIrreducible_s3Irrep1
  · exact isIrreducible_s3Irrep2
  · exact isIrreducible_s3Irrep3

theorem s3IrrepFamily_pairwise_inequiv :
    Pairwise fun i j : Fin 3 => ¬ MatRepEquivHet (s3IrrepFamily i) (s3IrrepFamily j) := by
  intro i j hij
  apply not_matRepEquivHet_of_matCharacter_ne
  intro hchar
  obtain ⟨c1I, -, -, c1T, -, -⟩ := s3_charTable_irrep1
  obtain ⟨c2I, -, -, c2T, -, -⟩ := s3_charTable_irrep2
  obtain ⟨c3I, -, -, c3T, -, -⟩ := s3_charTable_irrep3
  have hsig : ∀ k : Fin 3,
      (matCharacter (s3IrrepFamily k) s3I, matCharacter (s3IrrepFamily k) s3T) =
      match k with
      | 0 => (1, 1)
      | 1 => (1, -1)
      | 2 => (2, 0) := by
    intro k
    fin_cases k
    · change (matCharacter s3Irrep1 s3I, matCharacter s3Irrep1 s3T) = (1, 1)
      rw [c1I, c1T]
    · change (matCharacter s3Irrep2 s3I, matCharacter s3Irrep2 s3T) = (1, -1)
      rw [c2I, c2T]
    · change (matCharacter s3Irrep3 s3I, matCharacter s3Irrep3 s3T) = (2, 0)
      rw [c3I, c3T]
  have heq :
      (matCharacter (s3IrrepFamily i) s3I, matCharacter (s3IrrepFamily i) s3T) =
      (matCharacter (s3IrrepFamily j) s3I, matCharacter (s3IrrepFamily j) s3T) := by
    rw [congrFun hchar s3I, congrFun hchar s3T]
  rw [hsig i, hsig j] at heq
  fin_cases i <;> fin_cases j <;> simp at hij heq <;> norm_num at heq

theorem s3IrrepFamily_exhausts {m : ℕ} (D : MatRep (Equiv.Perm (Fin 3)) m)
    (hD : IsIrreducibleMatRep D) :
    ∃ i : Fin 3, MatRepEquivHet D (s3IrrepFamily i) :=
  exists_equiv_of_irreducible_matRep_family s3IrrepFamily card_conjClasses_s3.symm
    s3IrrepFamily_isIrreducible s3IrrepFamily_pairwise_inequiv D hD

end Papers.arxiv_2106_06346
