module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili,
   "Right-cancellable protomodular algebras", arXiv:2103.00278 (v1),
   https://arxiv.org/abs/2103.00278. Original paper copyright (c) 2021 Dali Zangurashvili,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2103_00278.Syntax

import Mathlib.Tactic.FinCases

/-!
# Syntactic Group-Term Criterion and Ideal-Determined Congruence Classes

Classical group-term criterion and ideal-determined congruence class characterization for
protomodular varieties (`arXiv:2103.00278v1`, Sections 1 and 2):

- **Group terms & induced protomodular terms**: `GroupTerms`, `GroupTerms.HoldsIn`,
  `GroupTerms.toGroup`, `GroupTerms.toProtomodularTerms`, `GroupTerms.HoldsIn.toProtomodularTerms`,
  `GroupTerms.isStrict_toProtomodularAlgebra`, `GroupTerms.malcevTerm`.
- **Classical group-term criterion**: `Variety.HoldsGroupTerms`, `HasGroupTerm`,
  `holdsProtomodularTerms_toProtomodularTerms`, `hasProtomodularTerms_of_hasGroupTerm`,
  `isBournProtomodular_of_hasGroupTerm`, `IsMalcevTerm`, `IsAssocMalcevTerm`,
  `Variety.HasAssocMalcevTerm`, `hasGroupTerm_iff_nonempty_closedTerm_and_assocMalcevTerm`.
- **Ideal-determined congruence classes**: `congruenceClass_eq_image_theta`,
  `vnCongruence_class_eq`, `protomodularTerms_congruenceClass_eq`.

## Main declarations

- `GroupTerms`, `GroupTerms.HoldsIn`, `GroupTerms.toGroup`, `GroupTerms.toProtomodularTerms`,
  `GroupTerms.HoldsIn.toProtomodularTerms`, `GroupTerms.isStrict_toProtomodularAlgebra`,
  `GroupTerms.malcevTerm` (in `Papers.«arxiv-2103.00278»`).
- `Variety.HoldsGroupTerms`, `HasGroupTerm`, `holdsProtomodularTerms_toProtomodularTerms`,
  `hasProtomodularTerms_of_hasGroupTerm`, `isBournProtomodular_of_hasGroupTerm`, `IsMalcevTerm`,
  `IsAssocMalcevTerm`, `Variety.HasAssocMalcevTerm`,
  `hasGroupTerm_iff_nonempty_closedTerm_and_assocMalcevTerm`.
- `congruenceClass_eq_image_theta`, `vnCongruence_class_eq`, `protomodularTerms_congruenceClass_eq`.

## Source correspondence

`arXiv:2103.00278v1`: Section 1 (eq. (1.1), ll. 68–73), Section 2 (eqs. (2.3)–(2.4),
ll. 132–139, l. 178, l. 180).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_00278

open PaperLib
open CategoryTheory FirstOrder FirstOrder.Language

attribute [local simp, local grind =] ProtomodularAlgebra.alpha_self
attribute [local simp] ProtomodularAlgebra.theta_alpha
attribute [local simp, local grind =] LeftSemiloop.div_self LeftSemiloop.div_mul_cancel
attribute [local simp, local grind =] RightSemiloop.ldiv_self RightSemiloop.mul_ldiv_cancel
universe u v w

/-! ### 1. Classical Group-Term Criterion and Induced Protomodular Terms -/

section GroupTermsCriterion
variable {L : Language.{u, v}}

/-- Syntactic group terms over `L`: a closed constant `const`, unary `inv`, and binary `mul`. -/
@[ext] structure GroupTerms (L : Language.{u, v}) : Type u where
  /-- Closed constant term `e : L.Term Empty`. -/ const : L.Term Empty
  /-- Unary inverse term `x⁻¹ : L.Term (Fin 1)`. -/ inv : L.Term (Fin 1)
  /-- Binary multiplication term `x * y : L.Term (Fin 2)`. -/ mul : L.Term (Fin 2)

namespace GroupTerms

/-- `gt` holds in an `L`-structure `M` iff `(gt.const, gt.inv, gt.mul)` satisfies the group
identities (`mul_assoc`, `one_mul`, `mul_one`, and `inv_mul_cancel`). -/
def HoldsIn (gt : GroupTerms L) (M : Type w) [L.Structure M] : Prop :=
  (∀ x y z : M, gt.mul.realize ![gt.mul.realize ![x, y], z] =
    gt.mul.realize ![x, gt.mul.realize ![y, z] ]) ∧
  (∀ x : M, gt.mul.realize ![gt.const.realize Empty.elim, x] = x) ∧
  (∀ x : M, gt.mul.realize ![x, gt.const.realize Empty.elim] = x) ∧
  (∀ x : M, gt.mul.realize ![gt.inv.realize ![x], x] = gt.const.realize Empty.elim)
/-- Definitional unfolding of `GroupTerms.HoldsIn`. -/
theorem holdsIn_def (gt : GroupTerms L) (M : Type w) [L.Structure M] : gt.HoldsIn M =
    ((∀ x y z : M, gt.mul.realize ![gt.mul.realize ![x, y], z] =
      gt.mul.realize ![x, gt.mul.realize ![y, z] ]) ∧
      (∀ x : M, gt.mul.realize ![gt.const.realize Empty.elim, x] = x) ∧
      (∀ x : M, gt.mul.realize ![x, gt.const.realize Empty.elim] = x) ∧
      (∀ x : M, gt.mul.realize ![gt.inv.realize ![x], x] = gt.const.realize Empty.elim)) := (rfl)
/-- Unfolding equivalence for `GroupTerms.HoldsIn`. -/
@[grind =] theorem holdsIn_iff (gt : GroupTerms L) (M : Type w) [L.Structure M] : gt.HoldsIn M ↔
    (∀ x y z : M, gt.mul.realize ![gt.mul.realize ![x, y], z] =
      gt.mul.realize ![x, gt.mul.realize ![y, z] ]) ∧
      (∀ x : M, gt.mul.realize ![gt.const.realize Empty.elim, x] = x) ∧
      (∀ x : M, gt.mul.realize ![x, gt.const.realize Empty.elim] = x) ∧
      (∀ x : M, gt.mul.realize ![gt.inv.realize ![x], x] = gt.const.realize Empty.elim) := by
  rw [holdsIn_def]
/-- Every `L`-structure `M` satisfying `gt` carries a `Group M` structure. -/
@[instance_reducible]
def toGroup (gt : GroupTerms L) (M : Type w) [L.Structure M] (h : gt.HoldsIn M) : Group M :=
  let h' := (holdsIn_iff gt M).mp h
  { mul := fun x y ↦ gt.mul.realize ![x, y], one := gt.const.realize Empty.elim
    inv := fun x ↦ gt.inv.realize ![x], mul_assoc := h'.1, one_mul := h'.2.1
    mul_one := h'.2.2.1, inv_mul_cancel := h'.2.2.2 }
/-- Multiplication in `GroupTerms.toGroup` is `gt.mul.realize ![x, y]`. -/
@[simp] theorem toGroup_mul (gt : GroupTerms L) (M : Type w) [L.Structure M] (h : gt.HoldsIn M)
    (x y : M) : @HMul.hMul M M M (@instHMul M (gt.toGroup M h).toMul) x y =
      gt.mul.realize ![x, y] := (rfl)
/-- Identity element in `GroupTerms.toGroup` is `gt.const.realize Empty.elim`. -/
@[simp] theorem toGroup_one (gt : GroupTerms L) (M : Type w) [L.Structure M] (h : gt.HoldsIn M) :
    @One.one M (gt.toGroup M h).toOne = gt.const.realize Empty.elim := (rfl)
/-- Inverse in `GroupTerms.toGroup` is `gt.inv.realize ![x]`. -/
@[simp] theorem toGroup_inv (gt : GroupTerms L) (M : Type w) [L.Structure M] (h : gt.HoldsIn M)
    (x : M) : @Inv.inv M (gt.toGroup M h).toInv x = gt.inv.realize ![x] := (rfl)
/-- Right inverse identity extracted from `gt.HoldsIn M`. -/
theorem HoldsIn.mul_inv_cancel {gt : GroupTerms L} {M : Type w} [L.Structure M]
    (h : gt.HoldsIn M) (x : M) :
    gt.mul.realize ![x, gt.inv.realize ![x] ] = gt.const.realize Empty.elim := by
  let _ : Group M := gt.toGroup M h; exact _root_.mul_inv_cancel x
/-- Arity-`1` syntactic protomodular terms induced by `gt : GroupTerms L`: `theta = mul`,
`alpha 0 = mul(x, inv(y))`, and `const 0 = const`. -/
@[expose] def toProtomodularTerms (gt : GroupTerms L) : ProtomodularTerms L where
  arity := 1; const _ := gt.const
  alpha _ := gt.mul.subst ![Term.var 0, gt.inv.subst ![Term.var 1] ]; theta := gt.mul
/-- Definitional unfolding of `GroupTerms.toProtomodularTerms`. -/
theorem toProtomodularTerms_def (gt : GroupTerms L) : gt.toProtomodularTerms =
    ⟨1, fun _ ↦ gt.const,
      fun _ ↦ gt.mul.subst ![Term.var 0, gt.inv.subst ![Term.var 1] ], gt.mul⟩ := rfl
/-- Arity of `gt.toProtomodularTerms` is `1`. -/
@[simp, grind =] theorem toProtomodularTerms_arity (gt : GroupTerms L) :
    gt.toProtomodularTerms.arity = 1 := rfl
/-- Constant term of `gt.toProtomodularTerms` is `gt.const`. -/
@[simp, grind =] theorem toProtomodularTerms_const (gt : GroupTerms L) (i : Fin 1) :
    gt.toProtomodularTerms.const i = gt.const := rfl
/-- Binary difference term of `gt.toProtomodularTerms` is `mul(x, inv(y))`. -/
@[simp, grind =] theorem toProtomodularTerms_alpha (gt : GroupTerms L) (i : Fin 1) :
    gt.toProtomodularTerms.alpha i = gt.mul.subst ![Term.var 0, gt.inv.subst ![Term.var 1] ] := rfl
/-- Reconstruction term of `gt.toProtomodularTerms` is `gt.mul`. -/
@[simp, grind =] theorem toProtomodularTerms_theta (gt : GroupTerms L) :
    gt.toProtomodularTerms.theta = gt.mul := rfl
private theorem realize_toProtomodularTerms_alpha (gt : GroupTerms L) {M : Type w} [L.Structure M]
    (i : Fin 1) (a b : M) : (gt.toProtomodularTerms.alpha i).realize ![a, b] =
      gt.mul.realize ![a, gt.inv.realize ![b] ] := by
  rw [toProtomodularTerms_alpha, Term.realize_subst]; congr 1; funext j; fin_cases j
  · rfl
  · change (gt.inv.subst ![Term.var 1]).realize ![a, b] = gt.inv.realize ![b]
    rw [Term.realize_subst]; congr 1; funext k; fin_cases k; rfl
/-- Any `L`-structure satisfying `gt : GroupTerms L` satisfies `gt.toProtomodularTerms`. -/
theorem HoldsIn.toProtomodularTerms {gt : GroupTerms L} {M : Type w} [L.Structure M]
    (h : gt.HoldsIn M) : gt.toProtomodularTerms.HoldsIn M := by
  let _ : Group M := gt.toGroup M h; rw [ProtomodularTerms.holdsIn_iff]
  refine ⟨fun i a ↦ ?_, fun a b ↦ ?_⟩
  · let j : Fin 1 := ⟨i.1, i.2⟩
    change (gt.toProtomodularTerms.alpha j).realize ![a, a] =
      (gt.toProtomodularTerms.const j).realize Empty.elim
    rw [realize_toProtomodularTerms_alpha, toProtomodularTerms_const]; exact _root_.mul_inv_cancel a
  · have hvec : (fun i : Fin 1 ↦ (gt.toProtomodularTerms.alpha i).realize ![a, b]) =
        fun _ ↦ gt.mul.realize ![a, gt.inv.realize ![b] ] :=
      funext fun i ↦ realize_toProtomodularTerms_alpha gt i a b
    have hsnoc : Fin.snoc (fun _ : Fin 1 ↦ gt.mul.realize ![a, gt.inv.realize ![b] ]) b =
        ![gt.mul.realize ![a, gt.inv.realize ![b] ], b] := by funext j; fin_cases j <;> rfl
    change gt.mul.realize
      (Fin.snoc (fun i : Fin 1 ↦ (gt.toProtomodularTerms.alpha i).realize ![a, b]) b) = a
    rw [hvec, hsnoc]; exact _root_.inv_mul_cancel_right a b
/-- The `1`-ary protomodular algebra induced by `gt : GroupTerms L` is strict. -/
theorem isStrict_toProtomodularAlgebra {gt : GroupTerms L} {M : Type w} [L.Structure M]
    (h : gt.HoldsIn M) : @ProtomodularAlgebra.IsStrict 1 M
      (gt.toProtomodularTerms.toProtomodularAlgebra M h.toProtomodularTerms) := by
  let _ : Group M := gt.toGroup M h
  refine (@ProtomodularAlgebra.isStrict_iff 1 M
    (gt.toProtomodularTerms.toProtomodularAlgebra M h.toProtomodularTerms)).mpr fun i a b ↦ ?_
  have hθ : @ProtomodularAlgebra.theta 1 M
      (gt.toProtomodularTerms.toProtomodularAlgebra M h.toProtomodularTerms) a b =
      gt.mul.realize ![a 0, b] := by
    refine (ProtomodularTerms.toProtomodularAlgebra_theta gt.toProtomodularTerms M
      h.toProtomodularTerms (fun j ↦ a ⟨j.1, j.2⟩) b).trans ?_
    change gt.mul.realize (Fin.snoc (fun j : Fin 1 ↦ a j) b) = _
    congr 1; funext j; fin_cases j <;> rfl
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  have hα := ProtomodularTerms.toProtomodularAlgebra_alpha gt.toProtomodularTerms M
    h.toProtomodularTerms ⟨0, by simp⟩
    (@ProtomodularAlgebra.theta 1 M
      (gt.toProtomodularTerms.toProtomodularAlgebra M h.toProtomodularTerms) a b) b
  have h1 := congrArg (fun x ↦ (gt.toProtomodularTerms.alpha (0 : Fin 1)).realize ![x, b]) hθ
  have h2 := realize_toProtomodularTerms_alpha gt 0 (gt.mul.realize ![a 0, b]) b
  exact hα.trans (h1.trans (h2.trans (_root_.mul_inv_cancel_right (a 0) b)))
/-- Ternary Mal'cev term `mul(mul(x, inv(y)), z)` induced by `gt : GroupTerms L`. -/
def malcevTerm (gt : GroupTerms L) : L.Term (Fin 3) :=
  gt.mul.subst ![gt.mul.subst ![Term.var 0, gt.inv.subst ![Term.var 1] ], Term.var 2]
/-- Definitional unfolding of `GroupTerms.malcevTerm`. -/
theorem malcevTerm_def (gt : GroupTerms L) : gt.malcevTerm =
    gt.mul.subst ![gt.mul.subst ![Term.var 0, gt.inv.subst ![Term.var 1] ], Term.var 2] := (rfl)
private theorem realize_malcevTerm (gt : GroupTerms L) {M : Type w} [L.Structure M] (a b c : M) :
    gt.malcevTerm.realize ![a, b, c] =
      gt.mul.realize ![gt.mul.realize ![a, gt.inv.realize ![b] ], c] := by
  rw [malcevTerm_def, Term.realize_subst]; congr 1; funext j; fin_cases j
  · change (gt.mul.subst ![Term.var 0, gt.inv.subst ![Term.var 1] ]).realize ![a, b, c] = _
    rw [Term.realize_subst]; congr 1; funext k; fin_cases k
    · rfl
    · change (gt.inv.subst ![Term.var 1]).realize ![a, b, c] = _
      rw [Term.realize_subst]; congr 1; funext r; fin_cases r; rfl
  · rfl
end GroupTerms
/-- A variety `V` satisfies group terms `gt` iff `gt.HoldsIn M` for every `V`-model `M : Type u`.
-/
def Variety.HoldsGroupTerms (V : L.Variety) (gt : GroupTerms L) : Prop :=
  ∀ (M : Type u) [L.Structure M], V.Models M → gt.HoldsIn M
/-- Definitional unfolding of `Variety.HoldsGroupTerms`. -/
theorem Variety.holdsGroupTerms_def (V : L.Variety) (gt : GroupTerms L) :
    Variety.HoldsGroupTerms V gt =
      ∀ (M : Type u) [L.Structure M], V.Models M → gt.HoldsIn M := (rfl)
/-- Unfolding equivalence for `Variety.HoldsGroupTerms`. -/
@[grind =] theorem Variety.holdsGroupTerms_iff (V : L.Variety) (gt : GroupTerms L) :
    Variety.HoldsGroupTerms V gt ↔ ∀ (M : Type u) [L.Structure M], V.Models M → gt.HoldsIn M := by
  rw [Variety.holdsGroupTerms_def]
/-- A variety `V` contains a group term iff some `gt : GroupTerms L` holds in all `V`-models. -/
def HasGroupTerm (V : L.Variety) : Prop := ∃ gt : GroupTerms L, Variety.HoldsGroupTerms V gt
/-- Definitional unfolding of `HasGroupTerm`. -/
theorem hasGroupTerm_def (V : L.Variety) :
    HasGroupTerm V = ∃ gt : GroupTerms L, Variety.HoldsGroupTerms V gt := (rfl)
/-- Unfolding equivalence for `HasGroupTerm`. -/
@[grind =] theorem hasGroupTerm_iff (V : L.Variety) :
    HasGroupTerm V ↔ ∃ gt : GroupTerms L, Variety.HoldsGroupTerms V gt := by rw [hasGroupTerm_def]
/-- Every variety containing group terms `gt` satisfies `gt.toProtomodularTerms`. -/
theorem holdsProtomodularTerms_toProtomodularTerms {V : L.Variety} {gt : GroupTerms L}
    (h : Variety.HoldsGroupTerms V gt) :
    Variety.HoldsProtomodularTerms V gt.toProtomodularTerms := by
  rw [Variety.holdsGroupTerms_iff] at h; rw [Variety.holdsProtomodularTerms_iff]
  exact fun M _ hM ↦ (h M hM).toProtomodularTerms
/-- Every variety with a group term admits arity-`1` syntactic protomodular terms. -/
theorem hasProtomodularTerms_of_hasGroupTerm {V : L.Variety} (h : HasGroupTerm V) :
    Variety.HasProtomodularTerms V :=
  let ⟨gt, hgt⟩ := (hasGroupTerm_iff V).mp h
  (Variety.hasProtomodularTerms_iff V).mpr
    ⟨gt.toProtomodularTerms, holdsProtomodularTerms_toProtomodularTerms hgt⟩
/-- Any variety over an algebraic language with a group term has a Bourn-protomodular category of
models in every universe `w`. -/
theorem isBournProtomodular_of_hasGroupTerm [L.IsAlgebraic] {V : L.Variety} (h : HasGroupTerm V) :
    IsBournProtomodular (FirstOrder.Language.Variety.ModelCat.{u, v, w} V) :=
  let ⟨_, hgt⟩ := (hasGroupTerm_iff V).mp h
  FirstOrder.Language.Variety.isBournProtomodular_of_satisfiesBournTerms
    ((Variety.holdsProtomodularTerms_iff_satisfiesBournTerms V _).mp
      (holdsProtomodularTerms_toProtomodularTerms hgt))
/-- A ternary term `p : L.Term (Fin 3)` is a *Mal'cev term* for `V` iff `p.realize ![·, ·, ·]`
is a Mal'cev operation in every `V`-model `M : Type u`. -/
def IsMalcevTerm (V : L.Variety) (p : L.Term (Fin 3)) : Prop := ∀ (M : Type u) [L.Structure M],
  V.Models M → IsMalcevOperation (fun x y z : M ↦ p.realize ![x, y, z])
/-- Definitional unfolding of `IsMalcevTerm`. -/
theorem isMalcevTerm_def (V : L.Variety) (p : L.Term (Fin 3)) : IsMalcevTerm V p =
    ∀ (M : Type u) [L.Structure M], V.Models M →
      IsMalcevOperation (fun x y z : M ↦ p.realize ![x, y, z]) := (rfl)
/-- Unfolding equivalence for `IsMalcevTerm`. -/
@[grind =] theorem isMalcevTerm_iff (V : L.Variety) (p : L.Term (Fin 3)) : IsMalcevTerm V p ↔
    ∀ (M : Type u) [L.Structure M], V.Models M →
      IsMalcevOperation (fun x y z : M ↦ p.realize ![x, y, z]) := by rw [isMalcevTerm_def]
/-- A ternary term `p : L.Term (Fin 3)` is an *associative Mal'cev term* for `V` iff it is a
Mal'cev term for `V` and `p.realize ![·, ·, ·]` satisfies `IsAssocMalcev` in every `V`-model. -/
def IsAssocMalcevTerm (V : L.Variety) (p : L.Term (Fin 3)) : Prop := IsMalcevTerm V p ∧
  ∀ (M : Type u) [L.Structure M], V.Models M → IsAssocMalcev (fun x y z : M ↦ p.realize ![x, y, z])
/-- Definitional unfolding of `IsAssocMalcevTerm`. -/
theorem isAssocMalcevTerm_def (V : L.Variety) (p : L.Term (Fin 3)) :
    IsAssocMalcevTerm V p = (IsMalcevTerm V p ∧ ∀ (M : Type u) [L.Structure M],
      V.Models M → IsAssocMalcev (fun x y z : M ↦ p.realize ![x, y, z])) := (rfl)
/-- Unfolding equivalence for `IsAssocMalcevTerm`. -/
@[grind =] theorem isAssocMalcevTerm_iff (V : L.Variety) (p : L.Term (Fin 3)) :
    IsAssocMalcevTerm V p ↔ (IsMalcevTerm V p ∧ ∀ (M : Type u) [L.Structure M],
      V.Models M → IsAssocMalcev (fun x y z : M ↦ p.realize ![x, y, z])) := by
  rw [isAssocMalcevTerm_def]
/-- A variety `V` admits an associative Mal'cev term iff `∃ p, IsAssocMalcevTerm V p`. -/
def Variety.HasAssocMalcevTerm (V : L.Variety) : Prop := ∃ p : L.Term (Fin 3), IsAssocMalcevTerm V p
/-- Definitional unfolding of `Variety.HasAssocMalcevTerm`. -/
theorem Variety.hasAssocMalcevTerm_def (V : L.Variety) :
    Variety.HasAssocMalcevTerm V = ∃ p : L.Term (Fin 3), IsAssocMalcevTerm V p := (rfl)
/-- Unfolding equivalence for `Variety.HasAssocMalcevTerm`. -/
@[grind =] theorem Variety.hasAssocMalcevTerm_iff (V : L.Variety) :
    Variety.HasAssocMalcevTerm V ↔ ∃ p : L.Term (Fin 3), IsAssocMalcevTerm V p := by
  rw [Variety.hasAssocMalcevTerm_def]

private theorem realize_relabel_elim {M : Type w} [L.Structure M] {α : Type*}
    (e : L.Term Empty) (v : α → M) : (e.relabel Empty.elim).realize v = e.realize Empty.elim := by
  rw [Term.realize_relabel]; congr 1; funext x; exact x.elim

/-- **Classical group-term criterion**: a variety `V` contains a group term if and only if its
signature admits a closed `0`-ary term and `V` admits an associative Mal'cev term. -/
theorem hasGroupTerm_iff_nonempty_closedTerm_and_assocMalcevTerm (V : L.Variety) :
    HasGroupTerm V ↔ Nonempty (L.Term Empty) ∧ Variety.HasAssocMalcevTerm V := by
  rw [hasGroupTerm_iff, Variety.hasAssocMalcevTerm_iff]
  constructor
  · rintro ⟨gt, hgt⟩; rw [Variety.holdsGroupTerms_iff] at hgt
    have hval (M : Type u) [L.Structure M] (hM : V.Models M) :
        (fun x y z : M ↦ gt.malcevTerm.realize ![x, y, z]) =
          @groupMalcevOp M (gt.toGroup M (hgt M hM)) := by
      let _ : Group M := gt.toGroup M (hgt M hM); funext a b c
      rw [gt.realize_malcevTerm, groupMalcevOp_apply]; change a * b⁻¹ * c = a / b * c
      rw [div_eq_mul_inv]
    refine ⟨⟨gt.const⟩, gt.malcevTerm, (isAssocMalcevTerm_iff V gt.malcevTerm).mpr ⟨?_, ?_⟩⟩
    · rw [isMalcevTerm_iff]
      exact fun M _ hM ↦ hval M hM ▸ @isMalcevOperation_groupMalcevOp M (gt.toGroup M (hgt M hM))
    · exact fun M _ hM ↦ hval M hM ▸ @isAssocMalcev_groupMalcevOp M (gt.toGroup M (hgt M hM))
  · rintro ⟨⟨e⟩, p, hp⟩; obtain ⟨hpM, hpA⟩ := (isAssocMalcevTerm_iff V p).mp hp
    rw [isMalcevTerm_iff] at hpM
    let gt : GroupTerms L :=
      { const := e, inv := p.subst ![e.relabel Empty.elim, Term.var 0, e.relabel Empty.elim]
        mul := p.subst ![Term.var 0, e.relabel Empty.elim, Term.var 1] }
    refine ⟨gt, (Variety.holdsGroupTerms_iff V gt).mpr fun M _ hM ↦ ?_⟩
    rw [GroupTerms.holdsIn_iff]
    let u : M := e.realize Empty.elim
    let op : M → M → M → M := fun x y z ↦ p.realize ![x, y, z]
    have hmul (a b : M) : gt.mul.realize ![a, b] = op a u b := by
      change (p.subst ![Term.var 0, e.relabel Empty.elim, Term.var 1]).realize ![a, b] = _
      rw [Term.realize_subst, show (fun j : Fin 3 ↦ (![Term.var 0, e.relabel Empty.elim,
          Term.var 1] j).realize ![a, b]) = ![a, u, b] by
        funext j; fin_cases j <;> first | rfl | exact realize_relabel_elim e _]
    have hinv (a : M) : gt.inv.realize ![a] = op u a u := by
      change (p.subst ![e.relabel Empty.elim, Term.var 0, e.relabel Empty.elim]).realize ![a] = _
      rw [Term.realize_subst, show (fun j : Fin 3 ↦ (![e.relabel Empty.elim, Term.var 0,
          e.relabel Empty.elim] j).realize ![a]) = ![u, a, u] by
        funext j; fin_cases j <;> first | rfl | exact realize_relabel_elim e _]
    refine ⟨fun x y z ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hmul, hmul, hmul, hmul]; exact (hpA M hM x u y u z).symm
    · rw [hmul]; exact (hpM M hM).apply_self_left u x
    · rw [hmul]; exact (hpM M hM).apply_self_right x u
    · rw [hmul, hinv]; change op (op u x u) u x = u
      have hAssoc := hpA M hM u x u u x; dsimp only at hAssoc; dsimp only [op]
      rw [← hAssoc, (hpM M hM).apply_self_left u x, (hpM M hM).apply_self_right u x]

end GroupTermsCriterion

/-! ### 2. Ideal-Determined Congruence Class Characterization -/

section CongruenceClass

/-- In any protomodular algebra `A` whose constants all equal `e`, the `R`-equivalence class of
`a` for any reflexive relation `R` compatible with `theta` and `alpha` coincides with
`{y | ∃ b : Fin n → A, (∀ i, R (b i) e) ∧ theta b a = y}`. -/
theorem congruenceClass_eq_image_theta {n : ℕ} {A : Type*} [ProtomodularAlgebra n A]
    {e : A} (he : ∀ i : Fin n, ProtomodularAlgebra.const (n := n) i = e)
    (R : A → A → Prop) (hRefl : ∀ x : A, R x x)
    (hθ : ∀ {u₁ u₂ : Fin n → A} {b₁ b₂ : A}, (∀ i, R (u₁ i) (u₂ i)) → R b₁ b₂ →
      R (ProtomodularAlgebra.theta u₁ b₁) (ProtomodularAlgebra.theta u₂ b₂))
    (hα : ∀ (i : Fin n) {a₁ a₂ b₁ b₂ : A}, R a₁ a₂ → R b₁ b₂ →
      R (ProtomodularAlgebra.alpha i a₁ b₁) (ProtomodularAlgebra.alpha i a₂ b₂))
    (a : A) : {x : A | R x a} =
      {y : A | ∃ b : Fin n → A, (∀ i, R (b i) e) ∧ ProtomodularAlgebra.theta b a = y} := by
  ext y; refine ⟨fun hya ↦ ?_, ?_⟩
  · refine ⟨fun i ↦ ProtomodularAlgebra.alpha i y a, fun i ↦ ?_,
      ProtomodularAlgebra.theta_alpha y a⟩
    have hrel := hα i hya (hRefl a); rwa [ProtomodularAlgebra.alpha_self i a, he i] at hrel
  · rintro ⟨b, hb, rfl⟩; have hrel := hθ hb (hRefl a)
    have hconst : (fun _ : Fin n ↦ e) = ProtomodularAlgebra.const (n := n) :=
      funext fun i ↦ (he i).symm
    rwa [hconst, ProtomodularAlgebra.theta_const a] at hrel
private theorem snoc_rel_of_forall {n : ℕ} {A : Type*} {R : A → A → Prop}
    {u₁ u₂ : Fin n → A} {b₁ b₂ : A} (hu : ∀ i, R (u₁ i) (u₂ i)) (hb : R b₁ b₂) :
    ∀ j : Fin (n + 1), R (Fin.snoc (α := fun _ : Fin (n + 1) ↦ A) u₁ b₁ j)
      (Fin.snoc (α := fun _ : Fin (n + 1) ↦ A) u₂ b₂ j) :=
  Fin.lastCases (by simpa only [Fin.snoc_last] using hb)
    (fun i ↦ by simpa only [Fin.snoc_castSucc] using hu i)
/-- Specialization of `congruenceClass_eq_image_theta` to a congruence on a
`ProtomodularAlgebra n A` regarded as a `(vnLanguage n)`-structure. -/
theorem vnCongruence_class_eq {n : ℕ} {A : Type w} [P : ProtomodularAlgebra n A]
    {e : A} (he : ∀ i : Fin n, P.const i = e) (R : @FirstOrder.Language.Congruence
      (vnLanguage n) A (vnStructureOfProtomodularAlgebra n A)) (a : A) :
    {x : A | R x a} = {y : A | ∃ b : Fin n → A, (∀ i, R (b i) e) ∧ P.theta b a = y} := by
  refine congruenceClass_eq_image_theta he R
    (fun x ↦ @FirstOrder.Language.Congruence.refl (vnLanguage n) A
      (vnStructureOfProtomodularAlgebra n A) R x)
    (fun {u₁ u₂ b₁ b₂} hu hb ↦ ?_) (fun i {a₁ a₂ b₁ b₂} ha hb ↦ ?_) a
  · have hfun := @FirstOrder.Language.Congruence.fun_equiv (vnLanguage n) A
      (vnStructureOfProtomodularAlgebra n A) R (n + 1) VnFunc.theta
      (Fin.snoc (α := fun _ : Fin (n + 1) ↦ A) u₁ b₁)
      (Fin.snoc (α := fun _ : Fin (n + 1) ↦ A) u₂ b₂) (snoc_rel_of_forall hu hb)
    simpa only [vnStructureOfProtomodularAlgebra_funMap_theta, Fin.init_snoc,
      Fin.snoc_last] using hfun
  · have hfun := @FirstOrder.Language.Congruence.fun_equiv (vnLanguage n) A
      (vnStructureOfProtomodularAlgebra n A) R 2 (VnFunc.alpha i) ![a₁, b₁] ![a₂, b₂]
      fun j ↦ by fin_cases j <;> assumption
    simpa only [vnStructureOfProtomodularAlgebra_funMap_alpha, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using hfun
/-- For any syntactic `pt : ProtomodularTerms L` holding in `M` whose realized constants all
equal `e`, the congruence class of `a` under `c : L.Congruence M` equals
`{y : M | ∃ b, (∀ i, c (b i) e) ∧ pt.theta.realize (Fin.snoc b a) = y}`. -/
theorem protomodularTerms_congruenceClass_eq {L : Language.{u, v}} {pt : ProtomodularTerms L}
    {M : Type w} [L.Structure M] (hpt : pt.HoldsIn M)
    {e : M} (he : ∀ i : Fin pt.arity, (pt.const i).realize Empty.elim = e)
    (c : L.Congruence M) (a : M) : {x : M | c x a} = {y : M | ∃ b : Fin pt.arity → M,
      (∀ i, c (b i) e) ∧ pt.theta.realize (Fin.snoc b a) = y} := by
  have hcls := @congruenceClass_eq_image_theta pt.arity M (pt.toProtomodularAlgebra M hpt)
    e (fun i ↦ by simpa only [ProtomodularTerms.toProtomodularAlgebra_const] using he i)
    c c.refl
    (fun {u₁ u₂ b₁ b₂} hu hb ↦ by
      simpa only [ProtomodularTerms.toProtomodularAlgebra_theta] using
        c.realize_term_equiv pt.theta (snoc_rel_of_forall hu hb))
    (fun i {a₁ a₂ b₁ b₂} ha hb ↦ by
      simpa only [ProtomodularTerms.toProtomodularAlgebra_alpha] using
        c.realize_term_equiv (pt.alpha i) fun j ↦ by fin_cases j <;> assumption) a
  simpa only [ProtomodularTerms.toProtomodularAlgebra_theta] using hcls
end CongruenceClass
end Papers.arxiv_2103_00278
