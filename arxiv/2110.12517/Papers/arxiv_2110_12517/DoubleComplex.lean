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

public import PaperLib.CategoryTheory.NoetherianForm.Subquotient
public import Mathlib.CategoryTheory.EqToHom

/-!
# Double Complexes and Homology Objects in Noetherian Forms

This module formalizes double complexes and the four associated homology objects (`A_h`, `A_v`,
`A_□`, and `□A`) in a Goswami--Janelidze Noetherian form (`CategoryTheory.NoetherianForm`),
together with incoming/diagonal differential bridges, exact transpose symmetry, and triviality
criteria.

## Main declarations

- `DoubleComplex`: double complexes `(X, δ_h, δ_v)` indexed by `ℤ × ℤ` over a `SubgroupForm`,
  with `dh_comp`, `dv_comp`, and square commutativity `comm`.
- `DoubleComplex.dhIn`, `DoubleComplex.dvIn`, `DoubleComplex.diagOut`, `DoubleComplex.diagIn`:
  incoming horizontal, incoming vertical, outgoing diagonal, and incoming diagonal morphisms with
  `@[simp]` image/kernel identities.
- `DoubleComplex.transpose`: transposition swapping row and column indices and horizontal/vertical
  differentials.
- `DoubleComplex.HorizHomologyDefined`, `DoubleComplex.VertHomologyDefined`,
  `DoubleComplex.LowerBoxDefined`, `DoubleComplex.UpperBoxDefined`: relative-normality conditions
  for the homology objects `A_h`, `A_v`, `A_□`, and `□A`.
- `DoubleComplex.horizHomology`, `DoubleComplex.vertHomology`, `DoubleComplex.lowerBox`,
  `DoubleComplex.upperBox`: the homology objects `A_h`, `A_v`, `A_□`, and `□A` as canonical
  subquotients.

## Source correspondence

Corresponds to `arXiv:2110.12517v1`, Section 4:
- Definition 4.1 (double complex): `DoubleComplex`.
- Definition 4.2 (homology objects `A_h`, `A_□`, `□A`, together with `A_v`):
  `DoubleComplex.HorizHomologyDefined`, `DoubleComplex.VertHomologyDefined`,
  `DoubleComplex.LowerBoxDefined`, `DoubleComplex.UpperBoxDefined`, `DoubleComplex.horizHomology`,
  `DoubleComplex.vertHomology`, `DoubleComplex.lowerBox`, `DoubleComplex.upperBox`.
-/

@[expose] public section

namespace Papers.arxiv_2110_12517

open CategoryTheory CategoryTheory.NoetherianForm

universe w v u

variable {C : Type u} [Category.{v} C]

/-- A double complex `(X, δ_h, δ_v)` in a category equipped with a `SubgroupForm`, indexed by
rows `n : ℤ` and columns `m : ℤ`. -/
@[ext]
structure DoubleComplex (F : SubgroupForm.{w} C) where
  /-- Objects `X^{n,m}` of the double complex. -/
  obj : ℤ → ℤ → C
  /-- Horizontal differentials `δ_h^{n,m} : X^{n,m} ⟶ X^{n,m+1}`. -/
  dh : ∀ n m : ℤ, obj n m ⟶ obj n (m + 1)
  /-- Vertical differentials `δ_v^{n,m} : X^{n,m} ⟶ X^{n+1,m}`. -/
  dv : ∀ n m : ℤ, obj n m ⟶ obj (n + 1) m
  /-- Successive horizontal differentials compose to a zero morphism. -/
  dh_comp : ∀ n m : ℤ, F.IsZeroHom (dh n m ≫ dh n (m + 1))
  /-- Successive vertical differentials compose to a zero morphism. -/
  dv_comp : ∀ n m : ℤ, F.IsZeroHom (dv n m ≫ dv (n + 1) m)
  /-- Each elementary square commutes: `δ_h^{n,m} ≫ δ_v^{n,m+1} = δ_v^{n,m} ≫ δ_h^{n+1,m}`. -/
  comm : ∀ n m : ℤ, dh n m ≫ dv n (m + 1) = dv n m ≫ dh (n + 1) m

namespace DoubleComplex

section Basic

variable {F : SubgroupForm.{w} C} (X : DoubleComplex F)

private lemma eqToHom_dh_left {i j : ℤ} (h : i = j) (m : ℤ) :
    eqToHom (congrArg (fun k ↦ X.obj k m) h) ≫ X.dh j m =
      X.dh i m ≫ eqToHom (congrArg (fun k ↦ X.obj k (m + 1)) h) := by
  cases h
  simp

private lemma eqToHom_dv_right (n : ℤ) {i j : ℤ} (h : i = j) :
    eqToHom (congrArg (X.obj n) h) ≫ X.dv n j =
      X.dv n i ≫ eqToHom (congrArg (X.obj (n + 1)) h) := by
  cases h
  simp

private lemma eqToHom_square (n m : ℤ) {n' m' : ℤ} (hn : n' + 1 = n) (hm : m' + 1 = m) :
    (X.dh n' m' ≫ eqToHom (congrArg (X.obj n') hm)) ≫
        (X.dv n' m ≫ eqToHom (congrArg (fun k ↦ X.obj k m) hn)) =
      (X.dv n' m' ≫ eqToHom (congrArg (fun k ↦ X.obj k m') hn)) ≫
        (X.dh n m' ≫ eqToHom (congrArg (X.obj n) hm)) := by
  cases hn
  cases hm
  simpa using X.comm n' m'

private lemma isZeroHom_dh_eqToHom_dh (n : ℤ) {i j : ℤ} (h : i + 1 = j) :
    F.IsZeroHom ((X.dh n i ≫ eqToHom (congrArg (X.obj n) h)) ≫ X.dh n j) := by
  cases h
  simpa using X.dh_comp n i

private lemma isZeroHom_dv_eqToHom_dv {i j : ℤ} (h : i + 1 = j) (m : ℤ) :
    F.IsZeroHom ((X.dv i m ≫ eqToHom (congrArg (fun k ↦ X.obj k m) h)) ≫ X.dv j m) := by
  cases h
  simpa using X.dv_comp i m

private lemma im_dh_eqToHom (n m : ℤ) {i : ℤ} (h : i + 1 = m + 1) :
    F.im (X.dh n i ≫ eqToHom (congrArg (X.obj n) h)) = F.im (X.dh n m) := by
  have him : i = m := by omega
  cases him
  simp

private lemma im_dv_eqToHom (n m : ℤ) {i : ℤ} (h : i + 1 = n + 1) :
    F.im (X.dv i m ≫ eqToHom (congrArg (fun k ↦ X.obj k m) h)) = F.im (X.dv n m) := by
  have hin : i = n := by omega
  cases hin
  simp

private lemma im_diag_congr {n n' m m' : ℤ} (hn : n' = n) (hm : m' = m)
    (h1 : m' + 1 = m + 1) (h2 : n' + 1 = n + 1) :
    F.im (((X.dh n' m' ≫ X.dv n' (m' + 1)) ≫
        eqToHom (congrArg (X.obj (n' + 1)) h1)) ≫
        eqToHom (congrArg (fun k ↦ X.obj k (m + 1)) h2)) =
      F.im (X.dh n m ≫ X.dv n (m + 1)) := by
  cases hn
  cases hm
  simp

private lemma im_dv_dh_congr (n : ℤ) {n' m m' : ℤ} (hn : n' + 1 = n) (hm : m' = m) :
    F.im ((X.dv n' m ≫ eqToHom (congrArg (fun k ↦ X.obj k m) hn)) ≫ X.dh n m) =
      F.im ((X.dv n' m' ≫ eqToHom (congrArg (fun k ↦ X.obj k m') hn)) ≫
        X.dh n m' ≫
          eqToHom (congrArg (X.obj n) (congrArg (· + 1) hm))) := by
  cases hn
  cases hm
  simp

private lemma ker_dv_eqToHom_dh {n' n : ℤ} (hn : n' + 1 = n) (m : ℤ) :
    F.ker ((X.dv n' m ≫ eqToHom (congrArg (fun k ↦ X.obj k m) hn)) ≫ X.dh n m) =
      F.ker (X.dh n' m ≫ X.dv n' (m + 1)) := by
  cases hn
  simp [X.comm n' m]

/-- Incoming horizontal morphism `X^{n, m - 1} ⟶ X^{n, m}`. -/
def dhIn (n m : ℤ) : X.obj n (m - 1) ⟶ X.obj n m :=
  X.dh n (m - 1) ≫ eqToHom (congrArg (X.obj n) (Int.sub_add_cancel m 1))

/-- Incoming vertical morphism `X^{n - 1, m} ⟶ X^{n, m}`. -/
def dvIn (n m : ℤ) : X.obj (n - 1) m ⟶ X.obj n m :=
  X.dv (n - 1) m ≫ eqToHom (congrArg (fun k ↦ X.obj k m) (Int.sub_add_cancel n 1))

/-- Outgoing diagonal morphism `X^{n, m} ⟶ X^{n + 1, m + 1}`. -/
def diagOut (n m : ℤ) : X.obj n m ⟶ X.obj (n + 1) (m + 1) :=
  X.dh n m ≫ X.dv n (m + 1)

/-- Definitional unfolding of `DoubleComplex.diagOut`. -/
lemma diagOut_def (n m : ℤ) : X.diagOut n m = X.dh n m ≫ X.dv n (m + 1) :=
  rfl

/-- Alternative expression for `diagOut` via vertical then horizontal differential. -/
lemma diagOut_eq (n m : ℤ) : X.diagOut n m = X.dv n m ≫ X.dh (n + 1) m :=
  X.comm n m

/-- Incoming diagonal morphism `X^{n - 1, m - 1} ⟶ X^{n, m}`. -/
def diagIn (n m : ℤ) : X.obj (n - 1) (m - 1) ⟶ X.obj n m :=
  X.dhIn (n - 1) m ≫ X.dvIn n m

/-- Definitional unfolding of `DoubleComplex.diagIn`. -/
lemma diagIn_def (n m : ℤ) : X.diagIn n m = X.dhIn (n - 1) m ≫ X.dvIn n m :=
  rfl

/-- Alternative expression for `diagIn` via incoming vertical then incoming horizontal
morphism. -/
lemma diagIn_eq (n m : ℤ) : X.diagIn n m = X.dvIn n (m - 1) ≫ X.dhIn n m :=
  eqToHom_square X n m (Int.sub_add_cancel n 1) (Int.sub_add_cancel m 1)

@[simp]
lemma dhIn_comp_dh (n m : ℤ) : F.IsZeroHom (X.dhIn n m ≫ X.dh n m) :=
  isZeroHom_dh_eqToHom_dh X n (Int.sub_add_cancel m 1)

@[simp]
lemma dvIn_comp_dv (n m : ℤ) : F.IsZeroHom (X.dvIn n m ≫ X.dv n m) :=
  isZeroHom_dv_eqToHom_dv X (Int.sub_add_cancel n 1) m

/-- Incoming horizontal differential at `(n, m + 1)` has the same image as `X.dh n m`. -/
@[simp]
lemma im_dhIn_add_one (n m : ℤ) : F.im (X.dhIn n (m + 1)) = F.im (X.dh n m) :=
  im_dh_eqToHom X n m (Int.sub_add_cancel (m + 1) 1)

/-- Incoming vertical differential at `(n + 1, m)` has the same image as `X.dv n m`. -/
@[simp]
lemma im_dvIn_add_one (n m : ℤ) : F.im (X.dvIn (n + 1) m) = F.im (X.dv n m) :=
  im_dv_eqToHom X n m (Int.sub_add_cancel (n + 1) 1)

/-- Incoming vertical followed by horizontal differential has the same image as
`diagIn n (m + 1)`. -/
@[simp]
lemma im_dvIn_comp_dh (n m : ℤ) :
    F.im (X.dvIn n m ≫ X.dh n m) = F.im (X.diagIn n (m + 1)) := by
  rw [X.diagIn_eq]
  exact im_dv_dh_congr X n (Int.sub_add_cancel n 1) (Int.add_sub_cancel m 1)

/-- Incoming vertical followed by horizontal differential has the same kernel as
`diagOut (n - 1) m`. -/
@[simp]
lemma ker_dvIn_comp_dh (n m : ℤ) :
    F.ker (X.dvIn n m ≫ X.dh n m) = F.ker (X.diagOut (n - 1) m) :=
  ker_dv_eqToHom_dh X (Int.sub_add_cancel n 1) m

/-- Incoming diagonal at `(n + 1, m + 1)` has the same image as `diagOut n m`. -/
@[simp]
lemma im_diagIn_add_one (n m : ℤ) :
    F.im (X.diagIn (n + 1) (m + 1)) = F.im (X.diagOut n m) := by
  dsimp only [diagIn, dhIn, dvIn, diagOut]
  rw [← Category.assoc, Category.assoc _ (eqToHom _) _,
    eqToHom_dv_right X (n + 1 - 1) (Int.sub_add_cancel (m + 1) 1), ← Category.assoc]
  exact im_diag_congr X (Int.add_sub_cancel n 1) (Int.add_sub_cancel m 1)
    (Int.sub_add_cancel (m + 1) 1) (Int.sub_add_cancel (n + 1) 1)

/-- Composition of `dhIn n m` with `diagOut n m` is a zero morphism. -/
lemma isZeroHom_dhIn_comp_diagOut (n m : ℤ) :
    F.IsZeroHom (X.dhIn n m ≫ X.diagOut n m) := by
  rw [diagOut, ← Category.assoc]
  exact (X.dhIn_comp_dh n m).comp_right _

/-- Composition of `dvIn n m` with `diagOut n m` is a zero morphism. -/
lemma isZeroHom_dvIn_comp_diagOut (n m : ℤ) :
    F.IsZeroHom (X.dvIn n m ≫ X.diagOut n m) := by
  rw [diagOut_eq, ← Category.assoc]
  exact (X.dvIn_comp_dv n m).comp_right _

/-- Composition of `diagIn n m` with `dh n m` is a zero morphism. -/
lemma isZeroHom_diagIn_comp_dh (n m : ℤ) :
    F.IsZeroHom (X.diagIn n m ≫ X.dh n m) := by
  rw [diagIn_eq, Category.assoc]
  exact (X.dhIn_comp_dh n m).comp_left _

/-- Composition of `diagIn n m` with `dv n m` is a zero morphism. -/
lemma isZeroHom_diagIn_comp_dv (n m : ℤ) :
    F.IsZeroHom (X.diagIn n m ≫ X.dv n m) := by
  rw [diagIn, Category.assoc]
  exact (X.dvIn_comp_dv n m).comp_left _

/-- Every incoming horizontal image is contained in `F.ker (X.dh n m)`. -/
lemma im_dhIn_le_ker_dh (n m : ℤ) : F.im (X.dhIn n m) ≤ F.ker (X.dh n m) :=
  (F.isZeroHom_comp_iff_im_le_ker _ _).mp (X.dhIn_comp_dh n m)

/-- Every incoming vertical image is contained in `F.ker (X.dv n m)`. -/
lemma im_dvIn_le_ker_dv (n m : ℤ) : F.im (X.dvIn n m) ≤ F.ker (X.dv n m) :=
  (F.isZeroHom_comp_iff_im_le_ker _ _).mp (X.dvIn_comp_dv n m)

/-- Every horizontal differential image `F.im (X.dh n m)` is contained in
`F.ker (X.dh n (m + 1))`. -/
lemma im_dh_le_ker_dh_add_one (n m : ℤ) : F.im (X.dh n m) ≤ F.ker (X.dh n (m + 1)) :=
  (F.isZeroHom_comp_iff_im_le_ker _ _).mp (X.dh_comp n m)

/-- Every vertical differential image `F.im (X.dv n m)` is contained in
`F.ker (X.dv (n + 1) m)`. -/
lemma im_dv_le_ker_dv_add_one (n m : ℤ) : F.im (X.dv n m) ≤ F.ker (X.dv (n + 1) m) :=
  (F.isZeroHom_comp_iff_im_le_ker _ _).mp (X.dv_comp n m)

/-- The join `F.im (X.dvIn n m) ⊔ F.im (X.dhIn n m)` is contained in `F.ker (X.diagOut n m)`. -/
lemma im_dvIn_sup_im_dhIn_le_ker_diagOut (n m : ℤ) :
    F.im (X.dvIn n m) ⊔ F.im (X.dhIn n m) ≤ F.ker (X.diagOut n m) :=
  sup_le ((F.isZeroHom_comp_iff_im_le_ker _ _).mp (X.isZeroHom_dvIn_comp_diagOut n m))
    ((F.isZeroHom_comp_iff_im_le_ker _ _).mp (X.isZeroHom_dhIn_comp_diagOut n m))

/-- The incoming diagonal image `F.im (X.diagIn n m)` is contained in
`F.ker (X.dh n m) ⊓ F.ker (X.dv n m)`. -/
lemma im_diagIn_le_ker_dh_inf_ker_dv (n m : ℤ) :
    F.im (X.diagIn n m) ≤ F.ker (X.dh n m) ⊓ F.ker (X.dv n m) :=
  le_inf ((F.isZeroHom_comp_iff_im_le_ker _ _).mp (X.isZeroHom_diagIn_comp_dh n m))
    ((F.isZeroHom_comp_iff_im_le_ker _ _).mp (X.isZeroHom_diagIn_comp_dv n m))

/-- The transpose of a double complex, swapping row and column indices and horizontal and vertical
differentials. -/
def transpose : DoubleComplex F where
  obj n m := X.obj m n
  dh n m := X.dv m n
  dv n m := X.dh m n
  dh_comp n m := X.dv_comp m n
  dv_comp n m := X.dh_comp m n
  comm n m := (X.comm m n).symm

@[simp]
lemma transpose_obj (n m : ℤ) : X.transpose.obj n m = X.obj m n :=
  rfl

@[simp]
lemma transpose_dh (n m : ℤ) : X.transpose.dh n m = X.dv m n :=
  rfl

@[simp]
lemma transpose_dv (n m : ℤ) : X.transpose.dv n m = X.dh m n :=
  rfl

@[simp]
lemma transpose_dhIn (n m : ℤ) : X.transpose.dhIn n m = X.dvIn m n :=
  rfl

@[simp]
lemma transpose_dvIn (n m : ℤ) : X.transpose.dvIn n m = X.dhIn m n :=
  rfl

@[simp]
lemma transpose_diagOut (n m : ℤ) : X.transpose.diagOut n m = X.diagOut m n :=
  (X.comm m n).symm

@[simp]
lemma transpose_diagIn (n m : ℤ) : X.transpose.diagIn n m = X.diagIn m n :=
  (X.diagIn_eq m n).symm

@[simp]
lemma transpose_transpose : X.transpose.transpose = X :=
  rfl

end Basic

/-! ### Homology objects of a double complex -/

section Homology

variable {F : NoetherianForm.{w} C} (X : DoubleComplex F.toSubgroupForm)

/-- Predicate expressing that the horizontal homology object `A_h = Ker e / Im d` is defined at
position `(n, m)` of `X`. -/
def HorizHomologyDefined (n m : ℤ) : Prop :=
  F.NormalTo (F.im (X.dhIn n m)) (F.ker (X.dh n m))

/-- Definitional unfolding of `HorizHomologyDefined`. -/
lemma horizHomologyDefined_iff (n m : ℤ) :
    X.HorizHomologyDefined n m ↔ F.NormalTo (F.im (X.dhIn n m)) (F.ker (X.dh n m)) :=
  Iff.rfl

/-- Predicate expressing that the vertical homology object `A_v = Ker f / Im c` is defined at
position `(n, m)` of `X`. -/
def VertHomologyDefined (n m : ℤ) : Prop :=
  F.NormalTo (F.im (X.dvIn n m)) (F.ker (X.dv n m))

/-- Definitional unfolding of `VertHomologyDefined`. -/
lemma vertHomologyDefined_iff (n m : ℤ) :
    X.VertHomologyDefined n m ↔ F.NormalTo (F.im (X.dvIn n m)) (F.ker (X.dv n m)) :=
  Iff.rfl

/-- Predicate expressing that the lower-right box homology object `A_□ = Ker q / (Im c ∨ Im d)` is
defined at position `(n, m)` of `X`. -/
def LowerBoxDefined (n m : ℤ) : Prop :=
  F.NormalTo (F.im (X.dvIn n m) ⊔ F.im (X.dhIn n m)) (F.ker (X.diagOut n m))

/-- Definitional unfolding of `LowerBoxDefined`. -/
lemma lowerBoxDefined_iff (n m : ℤ) :
    X.LowerBoxDefined n m ↔
      F.NormalTo (F.im (X.dvIn n m) ⊔ F.im (X.dhIn n m)) (F.ker (X.diagOut n m)) :=
  Iff.rfl

/-- Predicate expressing that the upper-left box homology object `□A = (Ker e ∧ Ker f) / Im p` is
defined at position `(n, m)` of `X`. -/
def UpperBoxDefined (n m : ℤ) : Prop :=
  F.NormalTo (F.im (X.diagIn n m)) (F.ker (X.dh n m) ⊓ F.ker (X.dv n m))

/-- Definitional unfolding of `UpperBoxDefined`. -/
lemma upperBoxDefined_iff (n m : ℤ) :
    X.UpperBoxDefined n m ↔
      F.NormalTo (F.im (X.diagIn n m)) (F.ker (X.dh n m) ⊓ F.ker (X.dv n m)) :=
  Iff.rfl

/-- Horizontal homology object `A_h = Ker e / Im d` at position `(n, m)`. -/
noncomputable def horizHomology {n m : ℤ} (h : X.HorizHomologyDefined n m) : C :=
  F.subquotient h

/-- Vertical homology object `A_v = Ker f / Im c` at position `(n, m)`. -/
noncomputable def vertHomology {n m : ℤ} (h : X.VertHomologyDefined n m) : C :=
  F.subquotient h

/-- Lower-right box homology object `A_□ = Ker q / (Im c ∨ Im d)` at position `(n, m)`. -/
noncomputable def lowerBox {n m : ℤ} (h : X.LowerBoxDefined n m) : C :=
  F.subquotient h

/-- Upper-left box homology object `□A = (Ker e ∧ Ker f) / Im p` at position `(n, m)`. -/
noncomputable def upperBox {n m : ℤ} (h : X.UpperBoxDefined n m) : C :=
  F.subquotient h

lemma horizHomology_def {n m : ℤ} (h : X.HorizHomologyDefined n m) :
    X.horizHomology h = F.subquotient h :=
  rfl

lemma vertHomology_def {n m : ℤ} (h : X.VertHomologyDefined n m) :
    X.vertHomology h = F.subquotient h :=
  rfl

lemma lowerBox_def {n m : ℤ} (h : X.LowerBoxDefined n m) :
    X.lowerBox h = F.subquotient h :=
  rfl

lemma upperBox_def {n m : ℤ} (h : X.UpperBoxDefined n m) :
    X.upperBox h = F.subquotient h :=
  rfl

/-- Transposing a double complex exchanges `HorizHomologyDefined` and `VertHomologyDefined`. -/
@[simp]
lemma transpose_horizHomologyDefined_iff (n m : ℤ) :
    X.transpose.HorizHomologyDefined n m ↔ X.VertHomologyDefined m n :=
  Iff.rfl

/-- Transposing a double complex exchanges `VertHomologyDefined` and `HorizHomologyDefined`. -/
@[simp]
lemma transpose_vertHomologyDefined_iff (n m : ℤ) :
    X.transpose.VertHomologyDefined n m ↔ X.HorizHomologyDefined m n :=
  Iff.rfl

/-- Transposing a double complex preserves `LowerBoxDefined` up to swapping indices and
supremum operands. -/
@[simp]
lemma transpose_lowerBoxDefined_iff (n m : ℤ) :
    X.transpose.LowerBoxDefined n m ↔ X.LowerBoxDefined m n := by
  rw [lowerBoxDefined_iff, lowerBoxDefined_iff, transpose_dvIn, transpose_dhIn,
    transpose_diagOut, sup_comm]
  rfl

/-- Transposing a double complex preserves `UpperBoxDefined` up to swapping indices and
infimum operands. -/
@[simp]
lemma transpose_upperBoxDefined_iff (n m : ℤ) :
    X.transpose.UpperBoxDefined n m ↔ X.UpperBoxDefined m n := by
  rw [upperBoxDefined_iff, upperBoxDefined_iff, transpose_diagIn, transpose_dh, transpose_dv,
    inf_comm]
  rfl

/-- Triviality of `horizHomology` is equivalent to `F.im (X.dhIn n m) = F.ker (X.dh n m)`. -/
@[simp]
lemma isTrivial_horizHomology_iff {n m : ℤ} (h : X.HorizHomologyDefined n m) :
    F.IsTrivial (X.horizHomology h) ↔ F.im (X.dhIn n m) = F.ker (X.dh n m) :=
  F.isTrivial_subquotient_iff h

/-- Triviality of `vertHomology` is equivalent to `F.im (X.dvIn n m) = F.ker (X.dv n m)`. -/
@[simp]
lemma isTrivial_vertHomology_iff {n m : ℤ} (h : X.VertHomologyDefined n m) :
    F.IsTrivial (X.vertHomology h) ↔ F.im (X.dvIn n m) = F.ker (X.dv n m) :=
  F.isTrivial_subquotient_iff h

/-- Triviality of `lowerBox` is equivalent to
`F.im (X.dvIn n m) ⊔ F.im (X.dhIn n m) = F.ker (X.diagOut n m)`. -/
@[simp]
lemma isTrivial_lowerBox_iff {n m : ℤ} (h : X.LowerBoxDefined n m) :
    F.IsTrivial (X.lowerBox h) ↔
      F.im (X.dvIn n m) ⊔ F.im (X.dhIn n m) = F.ker (X.diagOut n m) :=
  F.isTrivial_subquotient_iff h

/-- Triviality of `upperBox` is equivalent to
`F.im (X.diagIn n m) = F.ker (X.dh n m) ⊓ F.ker (X.dv n m)`. -/
@[simp]
lemma isTrivial_upperBox_iff {n m : ℤ} (h : X.UpperBoxDefined n m) :
    F.IsTrivial (X.upperBox h) ↔
      F.im (X.diagIn n m) = F.ker (X.dh n m) ⊓ F.ker (X.dv n m) :=
  F.isTrivial_subquotient_iff h

end Homology

end DoubleComplex

end Papers.arxiv_2110_12517
