module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Salamander lemma for
   non-abelian group-like structures", arXiv:2110.12517 (v1), https://arxiv.org/abs/2110.12517
   (also published in J. Algebra Appl. 19 (2) (2020), 2050022). Original paper copyright (c)
   2021 Amartya Goswami, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2110_12517.Salamander
public import PaperLib.CategoryTheory.NoetherianForm.Models
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The $3 \times 3$ Lemma in Noetherian Forms

This module formalizes Theorem 4.8 (the $3 \times 3$ Lemma) of `arXiv:2110.12517v1` in an
arbitrary Goswami--Janelidze Noetherian form (`CategoryTheory.NoetherianForm`), establishes the
exactness of the top row when all three columns and the bottom two rows are exact, and provides
concrete non-vacuity instantiations in `GrpCat` (via the non-abelian symmetric group `Perm (Fin 3)`)
and `ModuleCat ℤ`.

## Main declarations

- `ThreeByThreeDiagram`: a $3 \times 3$ commutative diagram bordered by trivial objects in a
  category equipped with a `SubgroupForm`.
- `ThreeByThreeDiagram.ExactCols`, `ThreeByThreeDiagram.ExactLowerRows`,
  `ThreeByThreeDiagram.ExactTopRow`: exactness predicates for the columns, the lower two rows,
  and the top row.
- `ThreeByThreeDiagram.isZeroHom_x2_comp_x3`: complex condition `x₂ ≫ x₃ = 0` on the top row.
- `ThreeByThreeDiagram.exact_x1_x2`, `ThreeByThreeDiagram.exact_x2_x3`,
  `ThreeByThreeDiagram.exact_x3_x4`, `ThreeByThreeDiagram.three_by_three_exact`: Theorem 4.8 (the
  $3 \times 3$ Lemma) proved unconditionally in every `NoetherianForm`.
- `nonabelianThreeByThreeDiagram`: concrete non-vacuity witness on `Perm (Fin 3)` in
  `GrpCat.noetherianForm`.
- `moduleThreeByThreeDiagram`: concrete non-vacuity witness in `ModuleCat.noetherianForm ℤ`.

## Source correspondence

Corresponds to `arXiv:2110.12517v1`, Section 4:
- Theorem 4.8 ($3 \times 3$ Lemma): `ThreeByThreeDiagram`, `ThreeByThreeDiagram.ExactCols`,
  `ThreeByThreeDiagram.ExactLowerRows`, `ThreeByThreeDiagram.ExactTopRow`,
  `ThreeByThreeDiagram.isZeroHom_x2_comp_x3`, `ThreeByThreeDiagram.three_by_three_exact`.

## Formalization Notes

None; `ThreeByThreeDiagram.three_by_three_exact` establishes Theorem 4.8 directly from Axioms
2.1--2.5 by proving ${}^\Box\!C = 1$ via Axiom 2.2 (`NoetherianForm.dir_inv` and
`NoetherianForm.inv_dir`).
-/

@[expose] public section

namespace Papers.arxiv_2110_12517

open CategoryTheory CategoryTheory.NoetherianForm

universe w v u

variable {Cat : Type u} [Category.{v} Cat]

/-- A $3 \times 3$ commutative diagram bordered by trivial objects in a category `Cat` equipped
with a `SubgroupForm`. -/
@[ext]
structure ThreeByThreeDiagram (F : SubgroupForm.{w} Cat) where
  /-- Top-left object `A'`. -/
  A' : Cat
  /-- Top-middle object `B'`. -/
  B' : Cat
  /-- Top-right object `C'`. -/
  C' : Cat
  /-- Middle-left object `A`. -/
  A : Cat
  /-- Center object `B`. -/
  B : Cat
  /-- Middle-right object `C`. -/
  C : Cat
  /-- Bottom-left object `A''`. -/
  A'' : Cat
  /-- Bottom-middle object `B''`. -/
  B'' : Cat
  /-- Bottom-right object `C''`. -/
  C'' : Cat
  /-- Trivial object bordering row 1 on the left. -/
  left1 : Cat
  /-- Triviality of `left1`. -/
  hleft1 : F.IsTrivial left1
  /-- Trivial object bordering row 1 on the right. -/
  right1 : Cat
  /-- Triviality of `right1`. -/
  hright1 : F.IsTrivial right1
  /-- Trivial object bordering row 2 on the left. -/
  left2 : Cat
  /-- Triviality of `left2`. -/
  hleft2 : F.IsTrivial left2
  /-- Trivial object bordering row 2 on the right. -/
  right2 : Cat
  /-- Triviality of `right2`. -/
  hright2 : F.IsTrivial right2
  /-- Trivial object bordering row 3 on the left. -/
  left3 : Cat
  /-- Triviality of `left3`. -/
  hleft3 : F.IsTrivial left3
  /-- Trivial object bordering row 3 on the right. -/
  right3 : Cat
  /-- Triviality of `right3`. -/
  hright3 : F.IsTrivial right3
  /-- Trivial object bordering column 1 on the top. -/
  top1 : Cat
  /-- Triviality of `top1`. -/
  htop1 : F.IsTrivial top1
  /-- Trivial object bordering column 1 on the bottom. -/
  bot1 : Cat
  /-- Triviality of `bot1`. -/
  hbot1 : F.IsTrivial bot1
  /-- Trivial object bordering column 2 on the top. -/
  top2 : Cat
  /-- Triviality of `top2`. -/
  htop2 : F.IsTrivial top2
  /-- Trivial object bordering column 2 on the bottom. -/
  bot2 : Cat
  /-- Triviality of `bot2`. -/
  hbot2 : F.IsTrivial bot2
  /-- Trivial object bordering column 3 on the top. -/
  top3 : Cat
  /-- Triviality of `top3`. -/
  htop3 : F.IsTrivial top3
  /-- Trivial object bordering column 3 on the bottom. -/
  bot3 : Cat
  /-- Triviality of `bot3`. -/
  hbot3 : F.IsTrivial bot3
  /-- Left boundary morphism `x₁ : left1 ⟶ A'` of row 1. -/
  x1 : left1 ⟶ A'
  /-- First interior morphism `x₂ : A' ⟶ B'` of row 1. -/
  x2 : A' ⟶ B'
  /-- Second interior morphism `x₃ : B' ⟶ C'` of row 1. -/
  x3 : B' ⟶ C'
  /-- Right boundary morphism `x₄ : C' ⟶ right1` of row 1. -/
  x4 : C' ⟶ right1
  /-- Left boundary morphism `x₅ : left2 ⟶ A` of row 2. -/
  x5 : left2 ⟶ A
  /-- First interior morphism `x₆ : A ⟶ B` of row 2. -/
  x6 : A ⟶ B
  /-- Second interior morphism `x₇ : B ⟶ C` of row 2. -/
  x7 : B ⟶ C
  /-- Right boundary morphism `x₈ : C ⟶ right2` of row 2. -/
  x8 : C ⟶ right2
  /-- Left boundary morphism `x₉ : left3 ⟶ A''` of row 3. -/
  x9 : left3 ⟶ A''
  /-- First interior morphism `x₁₀ : A'' ⟶ B''` of row 3. -/
  x10 : A'' ⟶ B''
  /-- Second interior morphism `x₁₁ : B'' ⟶ C''` of row 3. -/
  x11 : B'' ⟶ C''
  /-- Right boundary morphism `x₁₂ : C'' ⟶ right3` of row 3. -/
  x12 : C'' ⟶ right3
  /-- Top boundary morphism `y₁ : top1 ⟶ A'` of column 1. -/
  y1 : top1 ⟶ A'
  /-- Upper interior morphism `y₂ : A' ⟶ A` of column 1. -/
  y2 : A' ⟶ A
  /-- Lower interior morphism `y₃ : A ⟶ A''` of column 1. -/
  y3 : A ⟶ A''
  /-- Bottom boundary morphism `y₄ : A'' ⟶ bot1` of column 1. -/
  y4 : A'' ⟶ bot1
  /-- Top boundary morphism `y₅ : top2 ⟶ B'` of column 2. -/
  y5 : top2 ⟶ B'
  /-- Upper interior morphism `y₆ : B' ⟶ B` of column 2. -/
  y6 : B' ⟶ B
  /-- Lower interior morphism `y₇ : B ⟶ B''` of column 2. -/
  y7 : B ⟶ B''
  /-- Bottom boundary morphism `y₈ : B'' ⟶ bot2` of column 2. -/
  y8 : B'' ⟶ bot2
  /-- Top boundary morphism `y₉ : top3 ⟶ C'` of column 3. -/
  y9 : top3 ⟶ C'
  /-- Upper interior morphism `y₁₀ : C' ⟶ C` of column 3. -/
  y10 : C' ⟶ C
  /-- Lower interior morphism `y₁₁ : C ⟶ C''` of column 3. -/
  y11 : C ⟶ C''
  /-- Bottom boundary morphism `y₁₂ : C'' ⟶ bot3` of column 3. -/
  y12 : C'' ⟶ bot3
  /-- Commutativity of the top-left square `x₂ ≫ y₆ = y₂ ≫ x₆`. -/
  comm_top_left : x2 ≫ y6 = y2 ≫ x6
  /-- Commutativity of the top-right square `x₃ ≫ y₁₀ = y₆ ≫ x₇`. -/
  comm_top_right : x3 ≫ y10 = y6 ≫ x7
  /-- Commutativity of the bottom-left square `x₆ ≫ y₇ = y₃ ≫ x₁₀`. -/
  comm_bot_left : x6 ≫ y7 = y3 ≫ x10
  /-- Commutativity of the bottom-right square `x₇ ≫ y₁₁ = y₇ ≫ x₁₁`. -/
  comm_bot_right : x7 ≫ y11 = y7 ≫ x11

namespace ThreeByThreeDiagram

section SubgroupFormDefs

variable {F : SubgroupForm.{w} Cat} (D : arxiv_2110_12517.ThreeByThreeDiagram F)

/-- Diagonal composite `z₁ = x₂ ≫ y₆ : A' ⟶ B`. -/
def z1 : D.A' ⟶ D.B :=
  D.x2 ≫ D.y6

/-- Diagonal composite `z₂ = x₃ ≫ y₁₀ : B' ⟶ C`. -/
def z2 : D.B' ⟶ D.C :=
  D.x3 ≫ D.y10

/-- Diagonal composite `z₄ = x₆ ≫ y₇ : A ⟶ B''`. -/
def z4 : D.A ⟶ D.B'' :=
  D.x6 ≫ D.y7

/-- Diagonal composite `z₅ = x₇ ≫ y₁₁ : B ⟶ C''`. -/
def z5 : D.B ⟶ D.C'' :=
  D.x7 ≫ D.y11

/-- Alternative factorization of `z₁` through `A`. -/
lemma z1_eq : D.z1 = D.y2 ≫ D.x6 :=
  D.comm_top_left

/-- Alternative factorization of `z₂` through `B`. -/
lemma z2_eq : D.z2 = D.y6 ≫ D.x7 :=
  D.comm_top_right

/-- Alternative factorization of `z₄` through `A''`. -/
lemma z4_eq : D.z4 = D.y3 ≫ D.x10 :=
  D.comm_bot_left

/-- Alternative factorization of `z₅` through `B''`. -/
lemma z5_eq : D.z5 = D.y7 ≫ D.x11 :=
  D.comm_bot_right

/-- Exactness of all three columns of the $3 \times 3$ diagram. -/
def ExactCols : Prop :=
  F.Exact D.y1 D.y2 ∧ F.Exact D.y2 D.y3 ∧ F.Exact D.y3 D.y4 ∧
    F.Exact D.y5 D.y6 ∧ F.Exact D.y6 D.y7 ∧ F.Exact D.y7 D.y8 ∧
    F.Exact D.y9 D.y10 ∧ F.Exact D.y10 D.y11 ∧ F.Exact D.y11 D.y12

/-- Exactness of the lower two rows (rows 2 and 3) of the $3 \times 3$ diagram. -/
def ExactLowerRows : Prop :=
  F.Exact D.x5 D.x6 ∧ F.Exact D.x6 D.x7 ∧ F.Exact D.x7 D.x8 ∧
    F.Exact D.x9 D.x10 ∧ F.Exact D.x10 D.x11 ∧ F.Exact D.x11 D.x12

/-- Exactness of the top row (row 1) of the $3 \times 3$ diagram. -/
def ExactTopRow : Prop :=
  F.Exact D.x1 D.x2 ∧ F.Exact D.x2 D.x3 ∧ F.Exact D.x3 D.x4

end SubgroupFormDefs

/-! ### Proof of Theorem 4.8 ($3 \times 3$ Lemma) -/

section NoetherianProof

variable {F : NoetherianForm.{w} Cat} (D : arxiv_2110_12517.ThreeByThreeDiagram F.toSubgroupForm)

private lemma ker_y2_eq_bot (hcols : D.ExactCols) : F.ker D.y2 = ⊥ := by
  rw [← hcols.1.im_eq_ker]
  exact D.htop1.im_from D.y1

private lemma ker_y6_eq_bot (hcols : D.ExactCols) : F.ker D.y6 = ⊥ := by
  rw [← hcols.2.2.2.1.im_eq_ker]
  exact D.htop2.im_from D.y5

private lemma ker_y10_eq_bot (hcols : D.ExactCols) : F.ker D.y10 = ⊥ := by
  rw [← hcols.2.2.2.2.2.2.1.im_eq_ker]
  exact D.htop3.im_from D.y9

private lemma im_y3_eq_top (hcols : D.ExactCols) : F.im D.y3 = ⊤ := by
  rw [hcols.2.2.1.im_eq_ker]
  exact D.hbot1.ker_to D.y4

private lemma im_y7_eq_top (hcols : D.ExactCols) : F.im D.y7 = ⊤ := by
  rw [hcols.2.2.2.2.2.1.im_eq_ker]
  exact D.hbot2.ker_to D.y8

private lemma ker_x6_eq_bot (hrows : D.ExactLowerRows) : F.ker D.x6 = ⊥ := by
  rw [← hrows.1.im_eq_ker]
  exact D.hleft2.im_from D.x5

private lemma ker_x10_eq_bot (hrows : D.ExactLowerRows) : F.ker D.x10 = ⊥ := by
  rw [← hrows.2.2.2.1.im_eq_ker]
  exact D.hleft3.im_from D.x9

private lemma im_x7_eq_top (hrows : D.ExactLowerRows) : F.im D.x7 = ⊤ := by
  rw [hrows.2.2.1.im_eq_ker]
  exact D.hright2.ker_to D.x8

/-- First step of Theorem 4.8: the top row forms a complex (`F.IsZeroHom (x₂ ≫ x₃)`). -/
theorem isZeroHom_x2_comp_x3 (hcols : D.ExactCols) (hrows : D.ExactLowerRows) :
    F.IsZeroHom (D.x2 ≫ D.x3) := by
  rw [SubgroupForm.isZeroHom_iff]
  have hcomp : D.x2 ≫ D.x3 ≫ D.y10 = D.y2 ≫ D.x6 ≫ D.x7 := by
    rw [D.comm_top_right, ← Category.assoc, D.comm_top_left, Category.assoc]
  have hzero : F.IsZeroHom (D.x6 ≫ D.x7) :=
    (F.isZeroHom_comp_iff_im_le_ker D.x6 D.x7).mpr hrows.2.1.im_eq_ker.le
  calc
    F.ker (D.x2 ≫ D.x3) = F.inv (D.x2 ≫ D.x3) ⊥ := rfl
    _ = F.inv (D.x2 ≫ D.x3) (F.ker D.y10) := by rw [ker_y10_eq_bot D hcols]
    _ = F.ker ((D.x2 ≫ D.x3) ≫ D.y10) := (F.ker_comp (D.x2 ≫ D.x3) D.y10).symm
    _ = F.ker (D.x2 ≫ D.x3 ≫ D.y10) := by rw [Category.assoc]
    _ = F.ker (D.y2 ≫ D.x6 ≫ D.x7) := by rw [hcomp]
    _ = F.inv D.y2 (F.ker (D.x6 ≫ D.x7)) := F.ker_comp D.y2 (D.x6 ≫ D.x7)
    _ = F.inv D.y2 ⊤ := by rw [hzero.ker_eq_top]
    _ = ⊤ := F.inv_top D.y2

/-- Exactness of the first row at `A'` (`1 ⟶ A' ⟶ B'`), corresponding to
`A'_h ≅ A'_□ ≅ A'_v = 1`. -/
theorem exact_x1_x2 (hcols : D.ExactCols) (hrows : D.ExactLowerRows) :
    F.Exact D.x1 D.x2 := by
  rw [SubgroupForm.exact_iff, D.hleft1.im_from D.x1]
  have hker_z1 : F.ker D.z1 = ⊥ := by
    rw [D.z1_eq, F.ker_comp, ker_x6_eq_bot D hrows, ← F.ker_def, ker_y2_eq_bot D hcols]
  have hle : F.ker D.x2 ≤ ⊥ := by
    calc
      F.ker D.x2 ≤ F.inv D.x2 (F.ker D.y6) := F.ker_le_inv D.x2 (F.ker D.y6)
      _ = F.ker D.z1 := (F.ker_comp D.x2 D.y6).symm
      _ = ⊥ := hker_z1
  exact (le_bot_iff.mp hle).symm

/-- Exactness of the first row at `B'` (`A' ⟶ B' ⟶ C'`), corresponding to
`B'_h ≅ B'_□ ≅ □B ≅ A_□ ≅ A_v = 1`. -/
theorem exact_x2_x3 (hcols : D.ExactCols) (hrows : D.ExactLowerRows) :
    F.Exact D.x2 D.x3 := by
  rw [SubgroupForm.exact_iff]
  apply le_antisymm
  · exact (F.isZeroHom_comp_iff_im_le_ker D.x2 D.x3).mp (D.isZeroHom_x2_comp_x3 hcols hrows)
  · have hker3 : F.ker D.x3 = F.inv D.y6 (F.im D.x6) := by
      calc
        F.ker D.x3 = F.inv D.x3 (F.ker D.y10) := by rw [ker_y10_eq_bot D hcols, F.ker_def]
        _ = F.ker D.z2 := (F.ker_comp D.x3 D.y10).symm
        _ = F.ker (D.y6 ≫ D.x7) := by rw [D.z2_eq]
        _ = F.inv D.y6 (F.ker D.x7) := F.ker_comp D.y6 D.x7
        _ = F.inv D.y6 (F.im D.x6) := by rw [hrows.2.1.im_eq_ker]
    have hdir6 : F.dir D.y6 (F.ker D.x3) = F.im D.x6 ⊓ F.ker D.y7 := by
      rw [hker3, F.dir_inv, hcols.2.2.2.2.1.im_eq_ker]
    have hker_z4 : F.ker D.z4 = F.im D.y2 := by
      rw [D.z4_eq, F.ker_comp, ker_x10_eq_bot D hrows, ← F.ker_def, hcols.2.1.im_eq_ker]
    have hbox : F.im D.x6 ⊓ F.ker D.y7 = F.dir D.y6 (F.im D.x2) := by
      calc
        F.im D.x6 ⊓ F.ker D.y7 = F.ker D.y7 ⊓ F.im D.x6 := inf_comm _ _
        _ = F.dir D.x6 (F.inv D.x6 (F.ker D.y7)) := (F.dir_inv D.x6 (F.ker D.y7)).symm
        _ = F.dir D.x6 (F.ker D.z4) := by rw [← F.ker_comp]; rfl
        _ = F.dir D.x6 (F.im D.y2) := by rw [hker_z4]
        _ = F.im D.z1 := by rw [D.z1_eq, F.im_comp]
        _ = F.dir D.y6 (F.im D.x2) := F.im_comp D.x2 D.y6
    calc
      F.ker D.x3 ≤ F.inv D.y6 (F.dir D.y6 (F.ker D.x3)) := F.le_inv_dir D.y6 (F.ker D.x3)
      _ = F.inv D.y6 (F.dir D.y6 (F.im D.x2)) := by rw [hdir6, hbox]
      _ = F.im D.x2 ⊔ F.ker D.y6 := F.inv_dir D.y6 (F.im D.x2)
      _ = F.im D.x2 := by rw [ker_y6_eq_bot D hcols, sup_bot_eq]

/-- Exactness of the first row at `C'` (`B' ⟶ C' ⟶ 1`), established via
`C'_h ≅ C'_□ ≅ □C = 1`. -/
theorem exact_x3_x4 (hcols : D.ExactCols) (hrows : D.ExactLowerRows) :
    F.Exact D.x3 D.x4 := by
  rw [SubgroupForm.exact_iff, D.hright1.ker_to D.x4]
  have him_z4 : F.im D.z4 = F.ker D.x11 := by
    calc
      F.im D.z4 = F.im (D.y3 ≫ D.x10) := by rw [D.z4_eq]
      _ = F.dir D.x10 (F.im D.y3) := F.im_comp D.y3 D.x10
      _ = F.im D.x10 := by rw [im_y3_eq_top D hcols, F.im_def]
      _ = F.ker D.x11 := hrows.2.2.2.2.1.im_eq_ker
  have hinv_z4 : F.inv D.y7 (F.ker D.x11) = F.im D.x6 ⊔ F.ker D.y7 := by
    rw [← him_z4]
    dsimp only [ThreeByThreeDiagram.z4]
    rw [F.im_comp, F.inv_dir]
  have hdir_z2 : F.dir D.y10 (F.im D.x3) = F.im D.y10 := by
    calc
      F.dir D.y10 (F.im D.x3) = F.im D.z2 := (F.im_comp D.x3 D.y10).symm
      _ = F.dir D.x7 (F.im D.y6) := by rw [D.z2_eq, F.im_comp]
      _ = F.dir D.x7 (F.ker D.y7) := by rw [hcols.2.2.2.2.1.im_eq_ker]
      _ = F.im (D.x6 ≫ D.x7) ⊔ F.dir D.x7 (F.ker D.y7) := by
        have hzero : F.IsZeroHom (D.x6 ≫ D.x7) :=
          (F.isZeroHom_comp_iff_im_le_ker D.x6 D.x7).mpr hrows.2.1.im_eq_ker.le
        rw [hzero.im_eq_bot, bot_sup_eq]
      _ = F.dir D.x7 (F.im D.x6 ⊔ F.ker D.y7) := by rw [F.im_comp, F.dir_sup]
      _ = F.dir D.x7 (F.inv D.y7 (F.ker D.x11)) := by rw [hinv_z4]
      _ = F.dir D.x7 (F.ker (D.y7 ≫ D.x11)) := by rw [F.ker_comp]
      _ = F.dir D.x7 (F.ker (D.x7 ≫ D.y11)) := by rw [← D.comm_bot_right]
      _ = F.dir D.x7 (F.inv D.x7 (F.ker D.y11)) := by rw [F.ker_comp]
      _ = F.ker D.y11 ⊓ F.im D.x7 := F.dir_inv D.x7 (F.ker D.y11)
      _ = F.im D.y10 := by
        rw [im_x7_eq_top D hrows, inf_top_eq, hcols.2.2.2.2.2.2.2.1.im_eq_ker]
  calc
    F.im D.x3 = F.im D.x3 ⊔ F.ker D.y10 := by rw [ker_y10_eq_bot D hcols, sup_bot_eq]
    _ = F.inv D.y10 (F.dir D.y10 (F.im D.x3)) := (F.inv_dir D.y10 (F.im D.x3)).symm
    _ = F.inv D.y10 (F.im D.y10) := by rw [hdir_z2]
    _ = ⊤ := F.inv_im_eq_top D.y10

/-- Theorem 4.8 ($3 \times 3$ Lemma): in a $3 \times 3$ commutative diagram bordered by trivial
objects in a `NoetherianForm`, if all three columns and the lower two rows are exact, then the
top row is also exact. -/
theorem three_by_three_exact (hcols : D.ExactCols) (hrows : D.ExactLowerRows) :
    D.ExactTopRow :=
  ⟨D.exact_x1_x2 hcols hrows, D.exact_x2_x3 hcols hrows, D.exact_x3_x4 hcols hrows⟩

end NoetherianProof

end ThreeByThreeDiagram

/-! ### Concrete Non-Vacuity Witnesses in `GrpCat` and `ModuleCat` -/

section NonVacuity

/-- The alternating subgroup `A₃ ≤ S₃`, defined as the kernel of `Equiv.Perm.sign`. -/
abbrev alt3 : Subgroup (Equiv.Perm (Fin 3)) :=
  Equiv.Perm.sign.ker

private lemma not_isTrivial_perm3 :
    ¬ GrpCat.noetherianForm.IsTrivial (GrpCat.of (Equiv.Perm (Fin 3))) := by
  rw [GrpCat.noetherianForm_isTrivial_iff]
  intro h
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
  exact hne (Subsingleton.elim _ _)

private lemma not_isTrivial_alt3 :
    ¬ GrpCat.noetherianForm.IsTrivial (GrpCat.of alt3) := by
  rw [GrpCat.noetherianForm_isTrivial_iff]
  intro h
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have hc : c ∈ alt3 := by decide
  have hne : (1 : alt3) ≠ ⟨c, hc⟩ := by
    intro heq
    have hval : (1 : Equiv.Perm (Fin 3)) = c := congrArg Subtype.val heq
    revert hval
    decide
  exact hne (Subsingleton.elim _ _)

private lemma not_isTrivial_unitsInt :
    ¬ GrpCat.noetherianForm.IsTrivial (GrpCat.of ℤˣ) := by
  rw [GrpCat.noetherianForm_isTrivial_iff]
  intro h
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  exact hne (Subsingleton.elim _ _)

/-- Concrete non-abelian $3 \times 3$ exact diagram in `GrpCat` built from the non-abelian
extension `1 ⟶ A₃ ⟶ S₃ ⟶ ℤˣ ⟶ 1`. -/
noncomputable def nonabelianThreeByThreeDiagram :
    ThreeByThreeDiagram GrpCat.noetherianForm.{0}.toSubgroupForm where
  A' := GrpCat.of alt3
  B' := GrpCat.of alt3
  C' := GrpCat.of PUnit
  A := GrpCat.of alt3
  B := GrpCat.of (Equiv.Perm (Fin 3))
  C := GrpCat.of ℤˣ
  A'' := GrpCat.of PUnit
  B'' := GrpCat.of ℤˣ
  C'' := GrpCat.of ℤˣ
  left1 := GrpCat.of PUnit
  hleft1 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  right1 := GrpCat.of PUnit
  hright1 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  left2 := GrpCat.of PUnit
  hleft2 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  right2 := GrpCat.of PUnit
  hright2 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  left3 := GrpCat.of PUnit
  hleft3 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  right3 := GrpCat.of PUnit
  hright3 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  top1 := GrpCat.of PUnit
  htop1 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  bot1 := GrpCat.of PUnit
  hbot1 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  top2 := GrpCat.of PUnit
  htop2 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  bot2 := GrpCat.of PUnit
  hbot2 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  top3 := GrpCat.of PUnit
  htop3 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  bot3 := GrpCat.of PUnit
  hbot3 := (GrpCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  x1 := 1
  x2 := 𝟙 _
  x3 := 1
  x4 := 1
  x5 := 1
  x6 := GrpCat.ofHom alt3.subtype
  x7 := GrpCat.ofHom Equiv.Perm.sign
  x8 := 1
  x9 := 1
  x10 := 1
  x11 := 𝟙 _
  x12 := 1
  y1 := 1
  y2 := 𝟙 _
  y3 := 1
  y4 := 1
  y5 := 1
  y6 := GrpCat.ofHom alt3.subtype
  y7 := GrpCat.ofHom Equiv.Perm.sign
  y8 := 1
  y9 := 1
  y10 := 1
  y11 := 𝟙 _
  y12 := 1
  comm_top_left := rfl
  comm_top_right := by
    ext g
    exact congrArg Units.val g.2.symm
  comm_bot_left := by
    ext g
    exact congrArg Units.val g.2
  comm_bot_right := rfl

private lemma exact_id_one_grp {G : GrpCat.{0}} :
    GrpCat.noetherianForm.Exact (𝟙 G) (1 : G ⟶ GrpCat.of PUnit) := by
  rw [GrpCat.noetherianForm_exact_iff]
  ext x
  simp

private lemma exact_one_id_grp {G : GrpCat.{0}} :
    GrpCat.noetherianForm.Exact (1 : GrpCat.of PUnit ⟶ G) (𝟙 G) := by
  rw [GrpCat.noetherianForm_exact_iff]
  ext x
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨PUnit.unit, h.symm⟩⟩

private lemma exact_one_subtype_grp :
    GrpCat.noetherianForm.Exact
      (1 : GrpCat.of PUnit ⟶ GrpCat.of alt3) (GrpCat.ofHom alt3.subtype) := by
  rw [GrpCat.noetherianForm_exact_iff]
  ext x
  simp only [GrpCat.hom_ofHom, MonoidHom.mem_range, Subgroup.ker_subtype]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨PUnit.unit, h.symm⟩⟩

private lemma exact_subtype_sign_grp :
    GrpCat.noetherianForm.Exact
      (GrpCat.ofHom alt3.subtype) (GrpCat.ofHom Equiv.Perm.sign) := by
  rw [GrpCat.noetherianForm_exact_iff]
  ext x
  simp [alt3, Subgroup.range_subtype]

private lemma exact_sign_one_grp :
    GrpCat.noetherianForm.{0}.Exact
      (GrpCat.ofHom Equiv.Perm.sign : GrpCat.of (Equiv.Perm (Fin 3)) ⟶ GrpCat.of ℤˣ)
      (1 : GrpCat.of ℤˣ ⟶ GrpCat.of PUnit) := by
  rw [GrpCat.noetherianForm_exact_iff]
  ext u
  simp only [GrpCat.hom_ofHom, MonoidHom.mem_range, MonoidHom.mem_ker]
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  rcases Int.units_eq_one_or (u : ℤˣ) with h | h
  · refine ⟨(1 : Equiv.Perm (Fin 3)), ?_⟩
    have h1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := by decide
    change Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = (u : ℤˣ)
    rw [h, h1]
  · refine ⟨Equiv.swap (0 : Fin 3) 1, ?_⟩
    have hswap : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
    change Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = (u : ℤˣ)
    rw [h, hswap]

private lemma exact_one_one_grp {G H : GrpCat.{0}} :
    GrpCat.noetherianForm.{0}.Exact
      (1 : G ⟶ GrpCat.of PUnit) (1 : GrpCat.of PUnit ⟶ H) := by
  rw [GrpCat.noetherianForm_exact_iff]
  ext x
  change (∃ _ : ↑G, (1 : PUnit) = x) ↔ (1 : ↑H) = 1
  exact ⟨fun _ => rfl, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩

/-- Non-vacuity check: `nonabelianThreeByThreeDiagram` satisfies all hypotheses of Theorem 4.8
on nontrivial non-abelian objects (`S₃`, `A₃`, `ℤˣ`) and yields an exact top row. -/
theorem nonabelianThreeByThreeDiagram_exact :
    nonabelianThreeByThreeDiagram.ExactCols ∧
      nonabelianThreeByThreeDiagram.ExactLowerRows ∧
      nonabelianThreeByThreeDiagram.ExactTopRow ∧
      ¬ GrpCat.noetherianForm.IsTrivial nonabelianThreeByThreeDiagram.B ∧
      ¬ GrpCat.noetherianForm.IsTrivial nonabelianThreeByThreeDiagram.A' ∧
      ¬ GrpCat.noetherianForm.IsTrivial nonabelianThreeByThreeDiagram.C := by
  have hcols : nonabelianThreeByThreeDiagram.ExactCols :=
    ⟨exact_one_id_grp, exact_id_one_grp, exact_one_one_grp,
      exact_one_subtype_grp, exact_subtype_sign_grp, exact_sign_one_grp,
      exact_one_one_grp, exact_one_id_grp, exact_id_one_grp⟩
  have hrows : nonabelianThreeByThreeDiagram.ExactLowerRows :=
    ⟨exact_one_subtype_grp, exact_subtype_sign_grp, exact_sign_one_grp,
      exact_one_one_grp, exact_one_id_grp, exact_id_one_grp⟩
  exact ⟨hcols, hrows, nonabelianThreeByThreeDiagram.three_by_three_exact hcols hrows,
    not_isTrivial_perm3, not_isTrivial_alt3, not_isTrivial_unitsInt⟩

/-- Concrete $3 \times 3$ exact diagram in `ModuleCat ℤ` built from the nontrivial `ℤ`-module
`ℤ`. -/
noncomputable def moduleThreeByThreeDiagram :
    ThreeByThreeDiagram (ModuleCat.noetherianForm.{0} ℤ).toSubgroupForm where
  A' := ModuleCat.of ℤ ℤ
  B' := ModuleCat.of ℤ ℤ
  C' := ModuleCat.of ℤ PUnit
  A := ModuleCat.of ℤ ℤ
  B := ModuleCat.of ℤ ℤ
  C := ModuleCat.of ℤ PUnit
  A'' := ModuleCat.of ℤ PUnit
  B'' := ModuleCat.of ℤ PUnit
  C'' := ModuleCat.of ℤ PUnit
  left1 := ModuleCat.of ℤ PUnit
  hleft1 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  right1 := ModuleCat.of ℤ PUnit
  hright1 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  left2 := ModuleCat.of ℤ PUnit
  hleft2 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  right2 := ModuleCat.of ℤ PUnit
  hright2 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  left3 := ModuleCat.of ℤ PUnit
  hleft3 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  right3 := ModuleCat.of ℤ PUnit
  hright3 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  top1 := ModuleCat.of ℤ PUnit
  htop1 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  bot1 := ModuleCat.of ℤ PUnit
  hbot1 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  top2 := ModuleCat.of ℤ PUnit
  htop2 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  bot2 := ModuleCat.of ℤ PUnit
  hbot2 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  top3 := ModuleCat.of ℤ PUnit
  htop3 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  bot3 := ModuleCat.of ℤ PUnit
  hbot3 := (ModuleCat.noetherianForm_isTrivial_iff _).mpr inferInstance
  x1 := 0
  x2 := 𝟙 _
  x3 := 0
  x4 := 0
  x5 := 0
  x6 := 𝟙 _
  x7 := 0
  x8 := 0
  x9 := 0
  x10 := 0
  x11 := 0
  x12 := 0
  y1 := 0
  y2 := 𝟙 _
  y3 := 0
  y4 := 0
  y5 := 0
  y6 := 𝟙 _
  y7 := 0
  y8 := 0
  y9 := 0
  y10 := 0
  y11 := 0
  y12 := 0
  comm_top_left := rfl
  comm_top_right := rfl
  comm_bot_left := rfl
  comm_bot_right := rfl

/-- Non-vacuity check: `moduleThreeByThreeDiagram` satisfies all hypotheses of Theorem 4.8 on a
nontrivial `ℤ`-module and yields an exact top row. -/
theorem moduleThreeByThreeDiagram_exact :
    moduleThreeByThreeDiagram.ExactCols ∧
      moduleThreeByThreeDiagram.ExactLowerRows ∧
      moduleThreeByThreeDiagram.ExactTopRow ∧
      ¬ (ModuleCat.noetherianForm.{0} ℤ).IsTrivial moduleThreeByThreeDiagram.A' := by
  have h0id : (ModuleCat.noetherianForm.{0} ℤ).Exact
      (0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ ℤ) (𝟙 (ModuleCat.of ℤ ℤ)) := by
    rw [ModuleCat.noetherianForm_exact_iff]
    ext x
    simp
  have hid0 : (ModuleCat.noetherianForm.{0} ℤ).Exact
      (𝟙 (ModuleCat.of ℤ ℤ)) (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ PUnit) := by
    rw [ModuleCat.noetherianForm_exact_iff]
    ext x
    simp
  have h00 : ∀ {M N : ModuleCat.{0} ℤ}, (ModuleCat.noetherianForm.{0} ℤ).Exact
      (0 : M ⟶ ModuleCat.of ℤ PUnit)
      (0 : ModuleCat.of ℤ PUnit ⟶ N) := by
    intro M N
    rw [ModuleCat.noetherianForm_exact_iff]
    ext x
    simp
  have hcols : moduleThreeByThreeDiagram.ExactCols :=
    ⟨h0id, hid0, h00, h0id, hid0, h00, h00, h00, h00⟩
  have hrows : moduleThreeByThreeDiagram.ExactLowerRows :=
    ⟨h0id, hid0, h00, h00, h00, h00⟩
  have hnt : ¬ (ModuleCat.noetherianForm.{0} ℤ).IsTrivial moduleThreeByThreeDiagram.A' := by
    rw [ModuleCat.noetherianForm_isTrivial_iff]
    intro h
    exact (zero_ne_one : (0 : ℤ) ≠ 1) (h.elim (0 : ℤ) (1 : ℤ))
  exact ⟨hcols, hrows, moduleThreeByThreeDiagram.three_by_three_exact hcols hrows, hnt⟩

end NonVacuity

end Papers.arxiv_2110_12517
