module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Halava, "Undecidability in Finite
   Transducers, Defense Systems and Finite Substitutions", arXiv:2111.15420,
   https://arxiv.org/abs/2111.15420. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FinCases

/-!
# Finite Substitutions and the Regular Language `b{0, 1}^*c` (`main.tex:767-810`)

This module formalizes the basic definitions of Section 4 (`main.tex:767-810`) of Vesa Halava,
*Undecidability in Finite Transducers, Defense Systems and Finite Substitutions*
(`arXiv:2111.15420`):

- General language substitutions `Substitution α β`, their homomorphic extension
  `Substitution.lift : List α → Language β` satisfying `φ(ε) = {ε}` and `φ(xy) = φ(x)φ(y)`,
  language image `φ(L) = ⋃_{w ∈ L} φ(w)`, `ε`-freeness, and finiteness (`main.tex:769-797`).
- Both notions of equivalence on a language `L`: literal set-image equivalence
  `ImageEquivOn φ ξ L` (`φ(L) = ξ(L)`, `main.tex:787-790`) and pointwise equivalence
  `PointwiseEquivOn φ ξ L` (`∀ w ∈ L, φ(w) = ξ(w)`, proved in `main.tex:854-1067` and
  originally studied in Lisovik 1997 / Halava–Harju 1999).
- The 4-letter alphabet `SubAlpha = {b, 0, 1, c}`, the regular language `langB01C = b{0, 1}^*c`
  with proof `isRegular_langB01C : langB01C.IsRegular`, and `Primcodable` presentations
  `FinSubstitution` and `EpsFreeFinSubstitution`.

## Main definitions

- `Papers.arxiv_2111_15420.Substitution`: general substitution `α → Language β` with `lift`,
  `applyLang`, `IsEpsFree`, `IsFinite`, `ImageEquivOn`, and `PointwiseEquivOn`.
- `Papers.arxiv_2111_15420.SubAlpha`, `Papers.arxiv_2111_15420.langB01C`: the alphabet
  `{b, 0, 1, c}` and regular language `b{0, 1}^*c`.
- `Papers.arxiv_2111_15420.FinSubstitution`, `Papers.arxiv_2111_15420.EpsFreeFinSubstitution`:
  finitely presented finite and `ε`-free finite substitutions on `{b, 0, 1, c} → 2^{{0, 1}^*}`.

## Main results

- `Papers.arxiv_2111_15420.isRegular_langB01C`: `langB01C` is regular.
- `Papers.arxiv_2111_15420.Substitution.PointwiseEquivOn.imageEquivOn`: pointwise equivalence
  implies set-image equivalence.
-/

public section

namespace Papers.arxiv_2111_15420

/-! ### General language substitutions (`main.tex:769-797`) -/

/-- A substitution `φ : Σ* → 2^{Δ*}` determined by its images on letters (`main.tex:772-781`). -/
@[ext]
structure Substitution (α : Type*) (β : Type*) where
  /-- Image `φ(a) ⊆ Δ*` of each letter `a ∈ Σ`. -/
  letter : α → Language β

namespace Substitution

variable {α β : Type*}

/-- Homomorphic extension `φ : Σ* → 2^{Δ*}` with `φ(ε) = {ε}` and `φ(xy) = φ(x)φ(y)`
(`main.tex:772-778`). -/
def lift (φ : Substitution α β) : List α → Language β
  | [] => 1
  | a :: w => φ.letter a * φ.lift w

/-- Condition 1: `φ(ε) = {ε}` (`main.tex:775`). -/
@[simp]
theorem lift_nil (φ : Substitution α β) : φ.lift [] = 1 := by rfl

/-- One-step expansion `φ(a :: w) = φ(a) * φ(w)`. -/
@[simp]
theorem lift_cons (φ : Substitution α β) (a : α) (w : List α) :
    φ.lift (a :: w) = φ.letter a * φ.lift w := by rfl

/-- On single-letter words, `φ([a]) = φ(a)`. -/
theorem lift_singleton (φ : Substitution α β) (a : α) :
    φ.lift [a] = φ.letter a := by
  rw [lift_cons, lift_nil, mul_one]

/-- Condition 2: `φ(xy) = φ(x)φ(y)` (`main.tex:777`). -/
theorem lift_append (φ : Substitution α β) (x y : List α) :
    φ.lift (x ++ y) = φ.lift x * φ.lift y := by
  induction x with
  | nil => simp
  | cons a x ih => simp [ih, mul_assoc]

/-- Membership in `φ.lift w` via letter-by-letter factorizations. -/
theorem mem_lift_iff (φ : Substitution α β) (w : List α) (u : List β) :
    u ∈ φ.lift w ↔ ∃ us : List (List β), List.Forall₂ (fun a v => v ∈ φ.letter a) w us ∧
      u = us.flatten := by
  induction w generalizing u with
  | nil =>
    simp only [lift_nil, Language.mem_one, List.forall₂_nil_left_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨_, rfl, rfl⟩; rfl
  | cons a w ih =>
    rw [lift_cons, Language.mem_mul]
    constructor
    · rintro ⟨v, hv, r, hr, rfl⟩
      rcases (ih r).mp hr with ⟨us, hfa, rfl⟩
      exact ⟨v :: us, List.Forall₂.cons hv hfa, rfl⟩
    · rintro ⟨us, hfa, rfl⟩
      cases hfa with
      | cons hv hrest =>
        exact ⟨_, hv, _, (ih _).mpr ⟨_, hrest, rfl⟩, rfl⟩

/-- Monotonicity of `lift` under pointwise inclusion on letters. -/
theorem lift_mono {φ ξ : Substitution α β} (h : ∀ a, φ.letter a ≤ ξ.letter a) (w : List α) :
    φ.lift w ≤ ξ.lift w := by
  intro u hu
  change u ∈ φ.lift w at hu
  change u ∈ ξ.lift w
  rw [mem_lift_iff] at hu ⊢
  rcases hu with ⟨us, hfa, rfl⟩
  exact ⟨us, hfa.imp fun _ _ hv => h _ hv, rfl⟩

/-- Image of a language `L ⊆ Σ*` under substitution `φ`: `φ(L) = ⋃_{w ∈ L} φ(w)`
(`main.tex:783-786`). -/
def applyLang (φ : Substitution α β) (L : Language α) : Language β :=
  { u | ∃ w ∈ L, u ∈ φ.lift w }

/-- Membership characterization of `φ.applyLang L`. -/
theorem mem_applyLang_iff (φ : Substitution α β) (L : Language α) (u : List β) :
    u ∈ φ.applyLang L ↔ ∃ w ∈ L, u ∈ φ.lift w :=
  Iff.rfl

/-- `φ` is `ε`-free iff `ε ∉ φ(a)` for every letter `a` (`main.tex:793-794`). -/
def IsEpsFree (φ : Substitution α β) : Prop :=
  ∀ a : α, [] ∉ φ.letter a

/-- `φ` is finite iff `φ(a)` is finite for every letter `a` (`main.tex:795-796`). -/
def IsFinite (φ : Substitution α β) : Prop :=
  ∀ a : α, (φ.letter a).Finite

/-- Literal set-image equivalence on `L`: `φ(L) = ξ(L)` (`main.tex:787-790`). -/
def ImageEquivOn (φ ξ : Substitution α β) (L : Language α) : Prop :=
  φ.applyLang L = ξ.applyLang L

/-- Characterization of `ImageEquivOn`. -/
theorem imageEquivOn_iff (φ ξ : Substitution α β) (L : Language α) :
    ImageEquivOn φ ξ L ↔ φ.applyLang L = ξ.applyLang L :=
  Iff.rfl

/-- Pointwise equivalence on `L`: `∀ w ∈ L, φ(w) = ξ(w)` (the notion proved in
`main.tex:854-1067` and originally studied by Lisovik 1997 / Halava–Harju 1999). -/
def PointwiseEquivOn (φ ξ : Substitution α β) (L : Language α) : Prop :=
  ∀ w ∈ L, φ.lift w = ξ.lift w

/-- Characterization of `PointwiseEquivOn`. -/
theorem pointwiseEquivOn_iff (φ ξ : Substitution α β) (L : Language α) :
    PointwiseEquivOn φ ξ L ↔ ∀ w ∈ L, φ.lift w = ξ.lift w :=
  Iff.rfl

/-- Pointwise equivalence on `L` implies set-image equivalence on `L`. -/
theorem PointwiseEquivOn.imageEquivOn {φ ξ : Substitution α β} {L : Language α}
    (h : PointwiseEquivOn φ ξ L) : ImageEquivOn φ ξ L := by
  apply Language.ext
  intro u
  simp only [mem_applyLang_iff]
  constructor
  · rintro ⟨w, hw, hu⟩; exact ⟨w, hw, h w hw ▸ hu⟩
  · rintro ⟨w, hw, hu⟩; exact ⟨w, hw, (h w hw).symm ▸ hu⟩

end Substitution

/-! ### Alphabet `{b, 0, 1, c}` and regular language `b{0, 1}^*c` (`main.tex:807-818`) -/

/-- The 4-letter domain alphabet `{b, 0, 1, c}` of Section 4 (`main.tex:808-817`). -/
inductive SubAlpha where
  /-- Left boundary marker `b`. -/
  | b
  /-- Bit `0`. -/
  | zero
  /-- Bit `1`. -/
  | one
  /-- Right boundary marker `c`. -/
  | c
  deriving DecidableEq

namespace SubAlpha

/-- Equivalence `SubAlpha ≃ Fin 4`. -/
def equivFin4 : SubAlpha ≃ Fin 4 where
  toFun
    | b => 0
    | zero => 1
    | one => 2
    | c => 3
  invFun i := match i.val with
    | 0 => b
    | 1 => zero
    | 2 => one
    | _ => c
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype SubAlpha :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

instance : Primcodable SubAlpha :=
  Primcodable.ofEquiv (Fin 4) equivFin4

end SubAlpha

/-- Map a bit `Bool` into `{0, 1} ⊆ SubAlpha`. -/
def bitToSubAlpha : Bool → SubAlpha
  | false => SubAlpha.zero
  | true => SubAlpha.one

/-- `bitToSubAlpha false = SubAlpha.zero`. -/
@[simp]
theorem bitToSubAlpha_false : bitToSubAlpha false = SubAlpha.zero := by rfl

/-- `bitToSubAlpha true = SubAlpha.one`. -/
@[simp]
theorem bitToSubAlpha_true : bitToSubAlpha true = SubAlpha.one := by rfl

/-- `bitToSubAlpha` is injective. -/
theorem bitToSubAlpha_injective : Function.Injective bitToSubAlpha := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitToSubAlpha]

/-- Word `b x c` in `b{0, 1}^*c` corresponding to bitstring `x : List Bool`. -/
def wrapB01C (x : List Bool) : List SubAlpha :=
  SubAlpha.b :: (x.map bitToSubAlpha ++ [SubAlpha.c])

/-- Expansion of `wrapB01C x`. -/
theorem wrapB01C_eq (x : List Bool) :
    wrapB01C x = SubAlpha.b :: (x.map bitToSubAlpha ++ [SubAlpha.c]) := by
  rfl

/-- The regular language `L = b{0, 1}^*c` (`main.tex:808-809`). -/
def langB01C : Language SubAlpha :=
  { w | ∃ x : List Bool, w = wrapB01C x }

/-- Membership characterization of `langB01C`. -/
theorem mem_langB01C_iff (w : List SubAlpha) :
    w ∈ langB01C ↔ ∃ x : List Bool, w = wrapB01C x :=
  Iff.rfl

/-- `wrapB01C x` always belongs to `langB01C`. -/
theorem wrapB01C_mem_langB01C (x : List Bool) : wrapB01C x ∈ langB01C :=
  ⟨x, rfl⟩

/-- 4-state DFA recognizing `b{0, 1}^*c`. -/
private def dfaB01C : DFA SubAlpha (Fin 4) where
  step q a := match q.val, a with
    | 0, SubAlpha.b => 1
    | 1, SubAlpha.zero => 1
    | 1, SubAlpha.one => 1
    | 1, SubAlpha.c => 2
    | _, _ => 3
  start := 0
  accept := {2}

private theorem dfaB01C_evalFrom_three (w : List SubAlpha) :
    dfaB01C.evalFrom 3 w = 3 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    have hs : dfaB01C.step 3 a = 3 := by cases a <;> rfl
    rw [hs, ih]

private theorem dfaB01C_evalFrom_two (w : List SubAlpha) (hw : w ≠ []) :
    dfaB01C.evalFrom 2 w = 3 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w =>
    rw [DFA.evalFrom_cons]
    have hs : dfaB01C.step 2 a = 3 := by cases a <;> rfl
    rw [hs, dfaB01C_evalFrom_three]

private theorem dfaB01C_evalFrom_one_iff (w : List SubAlpha) :
    dfaB01C.evalFrom 1 w = 2 ↔ ∃ x : List Bool, w = x.map bitToSubAlpha ++ [SubAlpha.c] := by
  induction w with
  | nil =>
    constructor
    · intro h; simp [DFA.evalFrom_nil] at h
    · rintro ⟨x, h⟩; cases x <;> simp at h
  | cons a w ih =>
    rw [DFA.evalFrom_cons]
    cases a with
    | b =>
      have hs : dfaB01C.step 1 SubAlpha.b = 3 := rfl
      rw [hs, dfaB01C_evalFrom_three]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨x, h⟩; cases x with
        | nil => simp at h
        | cons d x => cases d <;> simp [bitToSubAlpha] at h
    | zero =>
      have hs : dfaB01C.step 1 SubAlpha.zero = 1 := rfl
      rw [hs, ih]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨false :: x, rfl⟩
      · rintro ⟨x, h⟩; cases x with
        | nil => simp at h
        | cons d x =>
          cases d
          · simp only [List.map_cons, bitToSubAlpha, List.cons_append, List.cons.injEq,
              true_and] at h
            exact ⟨x, h⟩
          · simp [bitToSubAlpha] at h
    | one =>
      have hs : dfaB01C.step 1 SubAlpha.one = 1 := rfl
      rw [hs, ih]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨true :: x, rfl⟩
      · rintro ⟨x, h⟩; cases x with
        | nil => simp at h
        | cons d x =>
          cases d
          · simp [bitToSubAlpha] at h
          · simp only [List.map_cons, bitToSubAlpha, List.cons_append, List.cons.injEq,
              true_and] at h
            exact ⟨x, h⟩
    | c =>
      have hs : dfaB01C.step 1 SubAlpha.c = 2 := rfl
      rw [hs]
      constructor
      · intro h
        cases w with
        | nil => exact ⟨[], rfl⟩
        | cons d w' =>
          rw [dfaB01C_evalFrom_two _ (List.cons_ne_nil _ _)] at h
          exact absurd h (by decide)
      · rintro ⟨x, h⟩
        cases x with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at h
          subst h; rfl
        | cons d x => cases d <;> simp [bitToSubAlpha] at h

/-- `langB01C = b{0, 1}^*c` is a regular language (`main.tex:808-809`). -/
theorem isRegular_langB01C : langB01C.IsRegular := by
  rw [Language.isRegular_iff]
  refine ⟨Fin 4, inferInstance, dfaB01C, ?_⟩
  apply Language.ext
  intro w
  rw [DFA.mem_accepts, DFA.eval, mem_langB01C_iff]
  change dfaB01C.evalFrom 0 w = 2 ↔ _
  cases w with
  | nil =>
    simp [DFA.evalFrom_nil, wrapB01C]
  | cons a w =>
    rw [DFA.evalFrom_cons]
    cases a with
    | b =>
      have hs : dfaB01C.step 0 SubAlpha.b = 1 := rfl
      rw [hs, dfaB01C_evalFrom_one_iff]
      simp [wrapB01C]
    | zero =>
      have hs : dfaB01C.step 0 SubAlpha.zero = 3 := rfl
      rw [hs, dfaB01C_evalFrom_three]
      simp [wrapB01C]
    | one =>
      have hs : dfaB01C.step 0 SubAlpha.one = 3 := rfl
      rw [hs, dfaB01C_evalFrom_three]
      simp [wrapB01C]
    | c =>
      have hs : dfaB01C.step 0 SubAlpha.c = 3 := rfl
      rw [hs, dfaB01C_evalFrom_three]
      simp [wrapB01C]

/-! ### Finitely presented finite and `ε`-free substitutions (`main.tex:793-818`) -/

/-- Finitely presented finite substitution `{b, 0, 1, c} → 2^{{0, 1}^*}`. -/
@[ext]
structure FinSubstitution where
  /-- Finite list of words in `φ(b)`. -/
  imgB : List (List Bool)
  /-- Finite list of words in `φ(0)`. -/
  imgZero : List (List Bool)
  /-- Finite list of words in `φ(1)`. -/
  imgOne : List (List Bool)
  /-- Finite list of words in `φ(c)`. -/
  imgC : List (List Bool)
  deriving DecidableEq

namespace FinSubstitution

/-- Tuple equivalence for primitive-recursive coding of `FinSubstitution`. -/
def equivProd :
    FinSubstitution ≃
      List (List Bool) × List (List Bool) × List (List Bool) × List (List Bool) where
  toFun f := (f.imgB, f.imgZero, f.imgOne, f.imgC)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable FinSubstitution :=
  Primcodable.ofEquiv _ equivProd

/-- `FinSubstitution.imgB` is primitive recursive. -/
theorem primrec_imgB : Primrec FinSubstitution.imgB :=
  Primrec.fst.comp Primrec.of_equiv

/-- `FinSubstitution.imgZero` is primitive recursive. -/
theorem primrec_imgZero : Primrec FinSubstitution.imgZero :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

/-- `FinSubstitution.imgOne` is primitive recursive. -/
theorem primrec_imgOne : Primrec FinSubstitution.imgOne :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

/-- `FinSubstitution.imgC` is primitive recursive. -/
theorem primrec_imgC : Primrec FinSubstitution.imgC :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

/-- Constructing a `FinSubstitution` is primitive recursive. -/
theorem primrec_mk {ι : Type*} [Primcodable ι]
    {fb f0 f1 fc : ι → List (List Bool)}
    (hb : Primrec fb) (h0 : Primrec f0) (h1 : Primrec f1) (hc : Primrec fc) :
    Primrec fun x => (⟨fb x, f0 x, f1 x, fc x⟩ : FinSubstitution) :=
  (Primrec.of_equiv_symm.comp (hb.pair (h0.pair (h1.pair hc)))).of_eq fun _ => rfl

/-- Letter image list `f.letter a`. -/
def letter (f : FinSubstitution) : SubAlpha → List (List Bool)
  | SubAlpha.b => f.imgB
  | SubAlpha.zero => f.imgZero
  | SubAlpha.one => f.imgOne
  | SubAlpha.c => f.imgC

/-- Convert a finitely presented `FinSubstitution` into a general `Substitution SubAlpha Bool`. -/
def toSubstitution (f : FinSubstitution) : Substitution SubAlpha Bool where
  letter a := { u | u ∈ f.letter a }

/-- Membership in `f.toSubstitution.letter a` is list membership in `f.letter a`. -/
@[simp]
theorem mem_toSubstitution_letter (f : FinSubstitution) (a : SubAlpha) (u : List Bool) :
    u ∈ f.toSubstitution.letter a ↔ u ∈ f.letter a :=
  Iff.rfl

/-- Letter image of `SubAlpha.b`. -/
@[simp]
theorem letter_b (f : FinSubstitution) : f.letter SubAlpha.b = f.imgB := by rfl

/-- Letter image of `SubAlpha.zero`. -/
@[simp]
theorem letter_zero (f : FinSubstitution) : f.letter SubAlpha.zero = f.imgZero := by rfl

/-- Letter image of `SubAlpha.one`. -/
@[simp]
theorem letter_one (f : FinSubstitution) : f.letter SubAlpha.one = f.imgOne := by rfl

/-- Letter image of `SubAlpha.c`. -/
@[simp]
theorem letter_c (f : FinSubstitution) : f.letter SubAlpha.c = f.imgC := by rfl

/-- Every `FinSubstitution` defines a finite substitution. -/
theorem isFinite_toSubstitution (f : FinSubstitution) : f.toSubstitution.IsFinite := by
  intro a
  exact List.finite_toSet (f.letter a)

/-- `f` is `ε`-free iff `[]` does not appear in any of the four letter lists. -/
def IsEpsFree (f : FinSubstitution) : Prop :=
  [] ∉ f.imgB ∧ [] ∉ f.imgZero ∧ [] ∉ f.imgOne ∧ [] ∉ f.imgC

/-- `f.IsEpsFree` matches `f.toSubstitution.IsEpsFree`. -/
theorem isEpsFree_iff (f : FinSubstitution) :
    f.IsEpsFree ↔ f.toSubstitution.IsEpsFree := by
  constructor
  · rintro ⟨hb, h0, h1, hc⟩ a
    cases a <;> assumption
  · intro h
    exact ⟨h SubAlpha.b, h SubAlpha.zero, h SubAlpha.one, h SubAlpha.c⟩

/-- Characterization of `FinSubstitution.IsEpsFree`. -/
theorem isEpsFree_iff_lists (f : FinSubstitution) :
    f.IsEpsFree ↔ [] ∉ f.imgB ∧ [] ∉ f.imgZero ∧ [] ∉ f.imgOne ∧ [] ∉ f.imgC :=
  Iff.rfl

instance : DecidablePred IsEpsFree := fun f =>
  decidable_of_iff _ (isEpsFree_iff_lists f).symm

/-- Primitive recursiveness of testing membership of a constant element in a list. -/
private theorem primrecPred_mem_const {α β : Type*} [Primcodable α] [Primcodable β]
    (x : β) {g : α → List β} (hg : Primrec g) :
    PrimrecPred fun a => x ∈ g a := by
  have hrel : PrimrecRel fun (y : β) (_ : α) => y = x :=
    Primrec.eq.comp Primrec.fst (Primrec.const x)
  exact ((PrimrecRel.exists_mem_list hrel).comp hg Primrec.id).of_eq fun a => by
    simp

/-- `FinSubstitution.IsEpsFree` is a primitive-recursive predicate. -/
theorem primrecPred_isEpsFree : PrimrecPred IsEpsFree :=
  ((primrecPred_mem_const ([] : List Bool) primrec_imgB).not.and
    ((primrecPred_mem_const ([] : List Bool) primrec_imgZero).not.and
      ((primrecPred_mem_const ([] : List Bool) primrec_imgOne).not.and
        (primrecPred_mem_const ([] : List Bool) primrec_imgC).not))).of_eq fun _ => Iff.rfl

end FinSubstitution

/-- A finitely presented `ε`-free finite substitution `{b, 0, 1, c} → 2^{{0, 1}^+}`
(`main.tex:793-796, 807-809`). -/
@[ext]
structure EpsFreeFinSubstitution where
  /-- Underlying finite substitution. -/
  toFin : FinSubstitution
  /-- Proof that `ε ∉ φ(a)` for all letters `a`. -/
  epsFree : toFin.IsEpsFree

namespace EpsFreeFinSubstitution

/-- Equivalence with the subtype of `ε`-free `FinSubstitution`s. -/
def equivSubtype : EpsFreeFinSubstitution ≃ { f : FinSubstitution // f.IsEpsFree } where
  toFun g := ⟨g.toFin, g.epsFree⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable EpsFreeFinSubstitution :=
  let _ : Primcodable { f : FinSubstitution // f.IsEpsFree } :=
    Primcodable.subtype FinSubstitution.primrecPred_isEpsFree
  Primcodable.ofEquiv _ equivSubtype

/-- Underlying general substitution `Substitution SubAlpha Bool`. -/
def toSubstitution (g : EpsFreeFinSubstitution) : Substitution SubAlpha Bool :=
  g.toFin.toSubstitution

/-- `g.toSubstitution` equals `g.toFin.toSubstitution`. -/
@[simp]
theorem toSubstitution_eq (g : EpsFreeFinSubstitution) :
    g.toSubstitution = g.toFin.toSubstitution := by
  rfl

/-- Every `EpsFreeFinSubstitution` is `ε`-free. -/
theorem isEpsFree_toSubstitution (g : EpsFreeFinSubstitution) : g.toSubstitution.IsEpsFree :=
  (FinSubstitution.isEpsFree_iff g.toFin).mp g.epsFree

/-- Every `EpsFreeFinSubstitution` is finite. -/
theorem isFinite_toSubstitution (g : EpsFreeFinSubstitution) : g.toSubstitution.IsFinite :=
  g.toFin.isFinite_toSubstitution

/-- `EpsFreeFinSubstitution.toFin` is primitive recursive. -/
theorem primrec_toFin : Primrec EpsFreeFinSubstitution.toFin := by
  let _ : Primcodable { f : FinSubstitution // f.IsEpsFree } :=
    Primcodable.subtype FinSubstitution.primrecPred_isEpsFree
  exact Primrec.subtype_val.comp (Primrec.of_equiv (e := equivSubtype))

/-- Constructing an `EpsFreeFinSubstitution` is primitive recursive. -/
theorem primrec_mk {ι : Type*} [Primcodable ι]
    {f : ι → FinSubstitution} (hf : Primrec f) (heps : ∀ x, (f x).IsEpsFree) :
    Primrec fun x => (⟨f x, heps x⟩ : EpsFreeFinSubstitution) := by
  let _ : Primcodable { f : FinSubstitution // f.IsEpsFree } :=
    Primcodable.subtype FinSubstitution.primrecPred_isEpsFree
  exact (Primrec.of_equiv_symm (e := equivSubtype)).comp (Primrec.subtype_mk (h := heps) hf)

end EpsFreeFinSubstitution

end Papers.arxiv_2111_15420
