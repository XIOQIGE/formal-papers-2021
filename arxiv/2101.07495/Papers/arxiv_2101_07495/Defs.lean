module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.BranchingProgram.PolyLength
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Algebra.Group.WithOne.Basic
public import PaperLib.Computability.Automata.EilenbergVariety

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Vector

/-!
# Preliminaries and Core Definitions (`arXiv:2101.07495`, Sections 2–3)

Under standard Lean axioms, this module formalizes the core algebraic and program-over-monoid
definitions of Grosshans, McKenzie, and Segoufin (`arXiv:2101.07495`, Sections 2 and 3), building
directly on `Cslib.BranchingPrograms.{MonoidProgram, PolyLength}`,
`Cslib.Computability.Languages.{SyntacticMonoid, RegularLanguage, Slice, LanguageHom}`, and
`PaperLib.Computability.Automata.{GreensRelations, MonoidVariety, EilenbergVariety}`:

* Conditional unitization `SemigroupWithOne S` (`S¹`: `S` if `S` already has an identity, and
  `S ∪ {1}` otherwise) and evaluation morphism `SemigroupWithOne.evalMorph` (`η_S : S* → S¹`).
* Stamps (`Stamp α M`), stability index (`Stamp.stabilityIndex`), stable semigroup and stable
  monoid (`Stamp.stableSubsemigroup`, `Stamp.stableSubmonoid`), and stable stamp
  (`Stamp.stableStamp`).
* Languages p-recognized by programs over monoids (`ProgMonoid`, `ProgVariety`, `ProgLengthBound`),
  length-multiplying morphisms (`IsLmMorphism`), and Lemma 2.1 (`lemma_simple_closure_P`).
* Algebraic language operators `L(QV)` (`QuasiLang`), `L(LV)`, `L(V * Mod)` (`ModWreathLang`),
  `L(V * D)` (`DelayWreathLang`), `V * D` (`delaySemigroupVariety`), and locality (`IsLocal`).
* Definitions of p-varieties (`IsPVariety`, `IsPSemigroupVariety`), sp-varieties (`IsSpVariety`,
  `\label{def:sp-variety}`), essentially-`V` stamps (`Stamp.IsEssentially`, `EssentiallyLang`),
  tameness (`IsTame`, `\label{definition-tame}`), `L(QEV)` (`QuasiEssentiallyLang`), and Conjecture
  3.11 (`LocalityTamenessConjecture`, `\label{cjt:Locality_tameness}`).
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-! ### 1. Conditional Unitization `S¹` and Evaluation Morphisms -/

/-- Whether a semigroup `S` already possesses a two-sided multiplicative identity element. -/
@[expose]
def HasIdentity (S : Type*) [Semigroup S] : Prop :=
  ∃ e : S, ∀ x : S, e * x = x ∧ x * e = x

/-- Two-sided identity elements in a semigroup are unique. -/
theorem hasIdentity_unique {S : Type*} [Semigroup S] {e₁ e₂ : S}
    (h₁ : ∀ x : S, e₁ * x = x ∧ x * e₁ = x) (h₂ : ∀ x : S, e₂ * x = x ∧ x * e₂ = x) :
    e₁ = e₂ :=
  (h₂ e₁).2.symm.trans (h₁ e₂).1

/-- Conditional unitization `S¹` of a semigroup `S` (Section 2, p. 4): isomorphic to `S` if `S`
already has an identity element, and to `WithOne S` (`S ∪ {1}`) otherwise. -/
@[ext]
structure SemigroupWithOne (S : Type*) [Semigroup S] where
  /-- Underlying `Option S` representation (`none` is the external identity when
  `¬HasIdentity S`). -/
  val : Option S
  /-- When `S` already has an identity, the external `none` element is excluded. -/
  valid : HasIdentity S → val ≠ none

namespace SemigroupWithOne

section
variable {S : Type*} [Semigroup S]

/-- Multiplication on `Option S` with `none` acting as a two-sided identity. -/
@[expose]
def optMul : Option S → Option S → Option S
  | none, y => y
  | x, none => x
  | some a, some b => some (a * b)

/-- Associativity of `optMul`. -/
theorem optMul_assoc (a b c : Option S) : optMul (optMul a b) c = optMul a (optMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMul, mul_assoc]

instance instMul : Mul (SemigroupWithOne S) where
  mul a b :=
    { val := optMul a.val b.val
      valid := fun h ↦ by
        rcases Option.ne_none_iff_exists'.mp (a.valid h) with ⟨x, hx⟩
        rcases Option.ne_none_iff_exists'.mp (b.valid h) with ⟨y, hy⟩
        rw [hx, hy]
        exact Option.some_ne_none _ }

end

/-- Multiplicative identity element of `SemigroupWithOne S`. -/
@[expose]
noncomputable def oneElem (S : Type*) [Semigroup S] : SemigroupWithOne S :=
  @dite _ (HasIdentity S) (Classical.propDecidable _)
    (fun h ↦
      { val := some (Classical.choose h)
        valid := fun _ ↦ Option.some_ne_none _ })
    (fun h ↦
      { val := none
        valid := fun h' ↦ absurd h' h })

section
variable {S : Type*} [Semigroup S]

noncomputable instance instOne : One (SemigroupWithOne S) :=
  ⟨oneElem S⟩

@[simp]
theorem val_mul (a b : SemigroupWithOne S) : (a * b).val = optMul a.val b.val :=
  rfl

/-- When `¬HasIdentity S`, the identity of `S¹` has `val = none`. -/
theorem val_one_of_not_hasIdentity (h : ¬HasIdentity S) : (1 : SemigroupWithOne S).val = none := by
  classical
  change (oneElem S).val = none
  simp [oneElem, h]

noncomputable instance instMonoid : Monoid (SemigroupWithOne S) where
  mul_assoc a b c := SemigroupWithOne.ext (optMul_assoc a.val b.val c.val)
  one_mul a := by
    classical
    apply SemigroupWithOne.ext
    change optMul (oneElem S).val a.val = a.val
    dsimp [oneElem]
    split_ifs with h
    · rcases Option.ne_none_iff_exists'.mp (a.valid h) with ⟨x, hx⟩
      rw [hx]
      simp [optMul, (Classical.choose_spec h x).1]
    · rfl
  mul_one a := by
    classical
    apply SemigroupWithOne.ext
    change optMul a.val (oneElem S).val = a.val
    dsimp [oneElem]
    split_ifs with h
    · rcases Option.ne_none_iff_exists'.mp (a.valid h) with ⟨x, hx⟩
      rw [hx]
      simp [optMul, (Classical.choose_spec h x).2]
    · cases a.val <;> rfl

instance instFinite [Finite S] : Finite (SemigroupWithOne S) :=
  Finite.of_injective (fun x : SemigroupWithOne S ↦ x.val) fun _ _ h ↦ SemigroupWithOne.ext h

end

/-- Canonical injective semigroup homomorphism `S →ₙ* S¹`. -/
@[expose]
def coeHom (S : Type*) [Semigroup S] : S →ₙ* SemigroupWithOne S where
  toFun s := ⟨some s, fun _ ↦ Option.some_ne_none _⟩
  map_mul' _ _ := SemigroupWithOne.ext rfl

section
variable {S : Type*} [Semigroup S]

@[simp]
theorem val_coeHom (s : S) : (coeHom S s).val = some s :=
  rfl

/-- When `e : S` is a two-sided identity element of `S`, `1 : SemigroupWithOne S` equals
`coeHom S e`. -/
theorem one_eq_coeHom_of_isIdentity {e : S} (he : ∀ s : S, e * s = s ∧ s * e = s) :
    (1 : SemigroupWithOne S) = coeHom S e := by
  classical
  have hId : HasIdentity S := ⟨e, he⟩
  apply SemigroupWithOne.ext
  change (oneElem S).val = some e
  simp only [oneElem, hId, ↓reduceDIte]
  congr 1
  exact hasIdentity_unique (Classical.choose_spec hId) he

/-- `coeHom S` is injective. -/
theorem coeHom_injective : Function.Injective (coeHom S) := fun _ _ h ↦
  Option.some.inj (congrArg SemigroupWithOne.val h)

/-- Finiteness of `WithOne X` for any finite type `X`. -/
theorem finite_withOne (X : Type*) [Finite X] : Finite (WithOne X) :=
  Finite.of_equiv (Option X)
    { toFun := fun o ↦ o.elim 1 WithOne.coe
      invFun := WithOne.recOneCoe none some
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun x ↦ by induction x using WithOne.recOneCoe <;> rfl }

/-- When `M` is already a monoid, `M¹` is canonically isomorphic to `M` as a monoid. -/
@[expose]
noncomputable def mulEquivSelf (M : Type*) [Monoid M] : M ≃* SemigroupWithOne M where
  toFun m := coeHom M m
  invFun x :=
    have hId : HasIdentity M := ⟨1, fun y ↦ ⟨one_mul y, mul_one y⟩⟩
    Option.get x.val (Option.isSome_iff_ne_none.mpr (x.valid hId))
  left_inv _ := rfl
  right_inv x := by
    have hId : HasIdentity M := ⟨1, fun y ↦ ⟨one_mul y, mul_one y⟩⟩
    rcases Option.ne_none_iff_exists'.mp (x.valid hId) with ⟨m, hm⟩
    ext
    simp [hm]
  map_mul' _ _ := SemigroupWithOne.ext rfl

private def optToWithOne : Option S → WithOne S
  | none => 1
  | some s => WithOne.coe s

private lemma optToWithOne_optMul (a b : Option S) :
    optToWithOne (optMul a b) = optToWithOne a * optToWithOne b := by
  cases a <;> cases b <;> simp [optToWithOne, optMul, ← WithOne.coe_mul]

/-- When `S` has no identity element, `S¹` is canonically isomorphic to `WithOne S`. -/
noncomputable def mulEquivWithOne (h : ¬HasIdentity S) : SemigroupWithOne S ≃* WithOne S where
  toFun x := optToWithOne x.val
  invFun y :=
    WithOne.recOneCoe ⟨none, fun h' ↦ absurd h' h⟩ (fun s ↦ coeHom S s) y
  left_inv x := by
    rcases x with ⟨v, hv⟩
    cases v
    · ext; simp [optToWithOne, WithOne.recOneCoe_one]
    · ext; simp [optToWithOne, WithOne.recOneCoe_coe]
  right_inv y := by
    induction y using WithOne.recOneCoe with
    | one => simp [optToWithOne, WithOne.recOneCoe_one]
    | coe s => simp [optToWithOne, WithOne.recOneCoe_coe]
  map_mul' a b := optToWithOne_optMul a.val b.val

end

/-- The **evaluation morphism** `η_S : S* →* S¹` extending the canonical inclusion `S → S¹`
(Section 3.1, p. 6). -/
noncomputable def evalMorph (S : Type*) [Semigroup S] : FreeMonoid S →* SemigroupWithOne S :=
  FreeMonoid.lift (coeHom S)

section
variable {S : Type*} [Semigroup S]

@[simp]
theorem evalMorph_of (s : S) : evalMorph S (FreeMonoid.of s) = coeHom S s :=
  FreeMonoid.lift_eval_of _ s

/-- On any non-empty word `w : List S` (`w ≠ []`), `evalMorph S (ofList w)` lies in
`range (coeHom S)`. -/
theorem evalMorph_ofList_mem_range_of_ne_nil :
    ∀ {w : List S}, w ≠ [] → evalMorph S (FreeMonoid.ofList w) ∈ Set.range (coeHom S)
  | [], h => absurd rfl h
  | [s], _ => ⟨s, evalMorph_of s⟩
  | s :: t :: rest, _ => by
    obtain ⟨u, hu⟩ := evalMorph_ofList_mem_range_of_ne_nil (List.cons_ne_nil t rest)
    refine ⟨s * u, ?_⟩
    calc
      coeHom S (s * u) = coeHom S s * coeHom S u := map_mul (coeHom S) s u
      _ = evalMorph S (FreeMonoid.of s) * evalMorph S (FreeMonoid.ofList (t :: rest)) := by
        rw [evalMorph_of, hu]
      _ = evalMorph S (FreeMonoid.ofList ([s] ++ (t :: rest))) := by
        rw [FreeMonoid.ofList_append, map_mul]; rfl
      _ = evalMorph S (FreeMonoid.ofList (s :: t :: rest)) := rfl

end

end SemigroupWithOne

/-! ### 2. Stamps, Stability Index, Stable Monoid, and Stable Stamp -/

/-- Set of words over `α` of exact length `k` (`Σ^k`). -/
@[expose]
def wordsOfLength (α : Type*) (k : ℕ) : Set (List α) :=
  {w : List α | w.length = k}

/-- Type of words over `α` of exact length `s` (`Σ^s` viewed as a block alphabet). -/
@[expose]
def BlockAlphabet (α : Type*) (s : ℕ) : Type _ :=
  {w : List α // w.length = s}

instance instFiniteBlockAlphabet (α : Type*) [Finite α] (s : ℕ) : Finite (BlockAlphabet α s) := by
  let e : BlockAlphabet α s ≃ List.Vector α s :=
    { toFun := fun w ↦ ⟨w.1, w.2⟩
      invFun := fun v ↦ ⟨v.1, v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Finite.of_equiv (List.Vector α s) e.symm

instance instNonemptyBlockAlphabet (α : Type*) [Nonempty α] (s : ℕ) :
    Nonempty (BlockAlphabet α s) :=
  let ⟨a⟩ := ‹Nonempty α›
  ⟨⟨List.replicate s a, List.length_replicate⟩⟩

/-- Canonical length-multiplying language homomorphism `f : (Σ^s)* → Σ*` concatenating `s`-blocks
(Section 3.3, p. 10). -/
def blockFlattenHom (α : Type*) (s : ℕ) : _root_.Language.Hom (BlockAlphabet α s) α :=
  _root_.Language.Hom.lift Subtype.val

@[simp]
theorem blockFlattenHom_singleton (α : Type*) (s : ℕ) (u : BlockAlphabet α s) :
    blockFlattenHom α s [u] = u.1 :=
  List.append_nil u.1

/-- A **stamp** `φ : Σ* → M` is a surjective monoid homomorphism from `FreeMonoid α` onto a
monoid `M` (Section 2, p. 4). -/
@[ext]
structure Stamp (α M : Type*) [Monoid M] where
  /-- Underlying monoid homomorphism `FreeMonoid α →* M`. -/
  hom : FreeMonoid α →* M
  /-- Surjectivity of `hom`. -/
  surjective : Function.Surjective hom

namespace Stamp

variable {α M : Type*} [Monoid M]

/-- Evaluate a stamp `φ` on a word `w : List α`. -/
@[expose]
def evalList (φ : Stamp α M) (w : List α) : M :=
  φ.hom (FreeMonoid.ofList w)

@[simp]
theorem evalList_mk (hom : FreeMonoid α →* M) (h : Function.Surjective hom) (w : List α) :
    (Stamp.mk hom h).evalList w = hom (FreeMonoid.ofList w) :=
  rfl

@[simp]
theorem evalList_nil (φ : Stamp α M) : φ.evalList [] = 1 :=
  map_one φ.hom

/-- Evaluating a stamp on a single-letter list `[a]`. -/
theorem evalList_singleton (φ : Stamp α M) (a : α) :
    φ.evalList [a] = φ.hom (FreeMonoid.of a) :=
  rfl

@[simp]
theorem evalList_append (φ : Stamp α M) (u v : List α) :
    φ.evalList (u ++ v) = φ.evalList u * φ.evalList v := by
  simp [evalList, FreeMonoid.ofList_append]

/-- Image `φ(Σ^k)` of all words of length `k` under `φ`. -/
@[expose]
def imageLength (φ : Stamp α M) (k : ℕ) : Set M :=
  φ.evalList '' wordsOfLength α k

/-- Membership characterization for `φ.imageLength k`. -/
theorem mem_imageLength_iff (φ : Stamp α M) (k : ℕ) (m : M) :
    m ∈ φ.imageLength k ↔ ∃ w : List α, w.length = k ∧ φ.evalList w = m := by
  simp [imageLength, wordsOfLength]

@[simp]
theorem imageLength_zero (φ : Stamp α M) : φ.imageLength 0 = {1} := by
  ext m
  simp only [imageLength, Set.mem_image, wordsOfLength, Set.mem_ofPred_eq,
    List.length_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, rfl, h⟩ ↦ h.symm.trans φ.evalList_nil, fun h ↦ ⟨[], rfl, h ▸ φ.evalList_nil⟩⟩

/-- `φ(Σ^(k₁ + k₂)) = φ(Σ^k₁) · φ(Σ^k₂)`. -/
theorem imageLength_add (φ : Stamp α M) (k₁ k₂ : ℕ) :
    φ.imageLength (k₁ + k₂) = Set.image2 (· * ·) (φ.imageLength k₁) (φ.imageLength k₂) := by
  ext m
  simp only [imageLength, Set.mem_image, wordsOfLength, Set.mem_ofPred_eq, Set.mem_image2]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨_, ⟨w.take k₁, by rw [List.length_take, hw]; omega, rfl⟩, _,
      ⟨w.drop k₁, by rw [List.length_drop, hw]; omega, rfl⟩, ?_⟩
    rw [← φ.evalList_append, List.take_append_drop]
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ++ v, by simp [hu, hv], φ.evalList_append u v⟩

@[instance_reducible]
private def setMulSemigroup (N : Type*) [Semigroup N] : Semigroup (Set N) where
  mul A B := Set.image2 (· * ·) A B
  mul_assoc A B C := by
    ext x
    change x ∈ Set.image2 (· * ·) (Set.image2 (· * ·) A B) C ↔
      x ∈ Set.image2 (· * ·) A (Set.image2 (· * ·) B C)
    simp only [Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, (mul_assoc a b c).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, mul_assoc a b c⟩

private lemma imageLength_eq_powSucc (φ : Stamp α M) :
    ∀ n : ℕ, φ.imageLength (n + 1) =
      @Semigroup.powSucc (Set M) (setMulSemigroup M) (φ.imageLength 1) n
  | 0 => rfl
  | n + 1 => by
    rw [imageLength_add φ (n + 1) 1, imageLength_eq_powSucc φ n]
    rfl

private lemma exists_stabilityIndex (φ : Stamp α M) [Finite M] :
    ∃ k : ℕ, 0 < k ∧ φ.imageLength (2 * k) = φ.imageLength k := by
  let instSet : Semigroup (Set M) := setMulSemigroup M
  let ω := @Semigroup.idempotentPower (Set M) instSet inferInstance
  have hω : 0 < ω := @Semigroup.idempotentPower_pos (Set M) instSet inferInstance
  have hidem : IsIdempotentElem (@Semigroup.powSucc (Set M) instSet (φ.imageLength 1) (ω - 1)) :=
    @Semigroup.isIdempotentElem_powSucc_idempotentPower (Set M) instSet inferInstance
      (φ.imageLength 1)
  refine ⟨ω, hω, ?_⟩
  have h1 : φ.imageLength ω = @Semigroup.powSucc (Set M) instSet (φ.imageLength 1) (ω - 1) := by
    have := imageLength_eq_powSucc φ (ω - 1)
    rwa [Nat.sub_add_cancel hω] at this
  rw [show 2 * ω = ω + ω by omega, imageLength_add, h1]
  exact hidem

/-- The **stability index** `s ∈ ℕ_{>0}` of a stamp `φ : Σ* → M`: the smallest positive integer `k`
such that `φ(Σ^(2k)) = φ(Σ^k)` (Section 2, p. 4). -/
noncomputable def stabilityIndex (φ : Stamp α M) [Finite M] : ℕ := by
  classical
  exact Nat.find (exists_stabilityIndex φ)

/-- `φ.stabilityIndex` is strictly positive. -/
theorem stabilityIndex_pos (φ : Stamp α M) [Finite M] : 0 < φ.stabilityIndex := by
  classical
  unfold stabilityIndex
  exact (Nat.find_spec (exists_stabilityIndex φ)).1

/-- `φ(Σ^(2s)) = φ(Σ^s)` at `s = φ.stabilityIndex`. -/
theorem imageLength_two_mul_stabilityIndex (φ : Stamp α M) [Finite M] :
    φ.imageLength (2 * φ.stabilityIndex) = φ.imageLength φ.stabilityIndex := by
  classical
  unfold stabilityIndex
  exact (Nat.find_spec (exists_stabilityIndex φ)).2

/-- Minimality of `φ.stabilityIndex`. -/
theorem stabilityIndex_le (φ : Stamp α M) [Finite M] {k : ℕ} (hk : 0 < k)
    (h : φ.imageLength (2 * k) = φ.imageLength k) : φ.stabilityIndex ≤ k := by
  classical
  unfold stabilityIndex
  exact Nat.find_min' (exists_stabilityIndex φ) ⟨hk, h⟩

/-- A stamp `φ` is **stable** if `φ(Σ^2) = φ(Σ)` (Section 3.3, p. 9). -/
@[expose]
def IsStable (φ : Stamp α M) : Prop :=
  φ.imageLength 2 = φ.imageLength 1

/-- A stamp into a finite monoid is stable iff its stability index equals `1`. -/
theorem isStable_iff_stabilityIndex_eq_one (φ : Stamp α M) [Finite M] :
    φ.IsStable ↔ φ.stabilityIndex = 1 := by
  refine ⟨fun h ↦ le_antisymm (φ.stabilityIndex_le Nat.one_pos (by simpa [IsStable] using h))
    φ.stabilityIndex_pos, fun h ↦ ?_⟩
  have h2 := φ.imageLength_two_mul_stabilityIndex
  rwa [h] at h2

/-- For a stable stamp `φ`, `φ(Σ^k) = φ(Σ)` for every `k ≥ 1`. -/
theorem IsStable.imageLength_eq {φ : Stamp α M} (hφ : φ.IsStable) :
    ∀ {k : ℕ}, 0 < k → φ.imageLength k = φ.imageLength 1
  | 1, _ => rfl
  | k + 2, _ => by
    rw [show k + 2 = (k + 1) + 1 by omega, imageLength_add,
      hφ.imageLength_eq (Nat.succ_pos k), ← imageLength_add, hφ]

/-- The **stable semigroup** `S = φ(Σ^s)` of a stamp `φ` as a `Subsemigroup M` (Section 2, p. 4). -/
noncomputable def stableSubsemigroup (φ : Stamp α M) [Finite M] : Subsemigroup M where
  carrier := φ.imageLength φ.stabilityIndex
  mul_mem' {x y} hx hy := by
    rw [← φ.imageLength_two_mul_stabilityIndex, show 2 * φ.stabilityIndex =
      φ.stabilityIndex + φ.stabilityIndex by omega, imageLength_add]
    exact ⟨x, hx, y, hy, rfl⟩

instance instNonemptyStableSubsemigroup (φ : Stamp α M) [Finite M] [Nonempty α] :
    Nonempty φ.stableSubsemigroup := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨⟨φ.evalList (List.replicate φ.stabilityIndex a),
    List.replicate φ.stabilityIndex a, List.length_replicate, rfl⟩⟩

/-- The **stable monoid** `M' = φ(Σ^s) ∪ {1_M}` of a stamp `φ` as a `Submonoid M`
(Section 2, p. 4). -/
noncomputable def stableSubmonoid (φ : Stamp α M) [Finite M] : Submonoid M where
  carrier := φ.imageLength φ.stabilityIndex ∪ {1}
  one_mem' := Or.inr rfl
  mul_mem' {x y} hx hy := by
    rcases hx with hx | rfl
    · rcases hy with hy | rfl
      · exact Or.inl (φ.stableSubsemigroup.mul_mem hx hy)
      · rw [mul_one]; exact Or.inl hx
    · rw [one_mul]; exact hy

@[simp]
theorem mem_stableSubsemigroup_iff (φ : Stamp α M) [Finite M] (x : M) :
    x ∈ φ.stableSubsemigroup ↔ x ∈ φ.imageLength φ.stabilityIndex :=
  Iff.rfl

@[simp]
theorem mem_stableSubmonoid_iff (φ : Stamp α M) [Finite M] (x : M) :
    x ∈ φ.stableSubmonoid ↔ x ∈ φ.imageLength φ.stabilityIndex ∨ x = 1 :=
  Iff.rfl

/-- The **stable stamp** `φ' : (Σ^s)* → M'` of a stamp `φ` (Section 3.3, p. 10). -/
noncomputable def stableStamp (φ : Stamp α M) [Finite M] :
    Stamp (BlockAlphabet α φ.stabilityIndex) φ.stableSubmonoid where
  hom := FreeMonoid.lift fun u : BlockAlphabet α φ.stabilityIndex ↦
    (⟨φ.evalList u.1, Or.inl ⟨u.1, u.2, rfl⟩⟩ : φ.stableSubmonoid)
  surjective := by
    rintro ⟨m, hm | rfl⟩
    · rcases hm with ⟨w, hw, rfl⟩
      let b : BlockAlphabet α φ.stabilityIndex := ⟨w, hw⟩
      exact ⟨FreeMonoid.of b, FreeMonoid.lift_eval_of _ b⟩
    · exact ⟨1, map_one _⟩

/-- Evaluating `φ.stableStamp` on a list `W` of `s`-blocks agrees in `M` with evaluating `φ` on
`blockFlattenHom α s W`. -/
theorem val_stableStamp_evalList (φ : Stamp α M) [Finite M]
    (W : List (BlockAlphabet α φ.stabilityIndex)) :
    ((φ.stableStamp.evalList W : φ.stableSubmonoid) : M) =
      φ.evalList (blockFlattenHom α φ.stabilityIndex W) := by
  induction W with
  | nil =>
    rw [evalList_nil, _root_.Language.Hom.map_nil, evalList_nil]
    rfl
  | cons u W ih =>
    rw [← List.singleton_append, evalList_append, Submonoid.coe_mul, ih,
      _root_.Language.Hom.map_append, evalList_append, blockFlattenHom_singleton]
    rfl

/-- The stable stamp `φ.stableStamp` is always stable (`IsStable`). -/
theorem isStable_stableStamp (φ : Stamp α M) [Finite M] : φ.stableStamp.IsStable := by
  ext ⟨m, hm⟩
  simp only [imageLength, Set.mem_image, wordsOfLength, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨W, hW2, hEq⟩
    have hm_eq : φ.evalList (blockFlattenHom α φ.stabilityIndex W) = m :=
      (φ.val_stableStamp_evalList W).symm.trans (congrArg Subtype.val hEq)
    have hlen : (blockFlattenHom α φ.stabilityIndex W).length = 2 * φ.stabilityIndex := by
      rcases List.length_eq_two.mp hW2 with ⟨u₁, u₂, rfl⟩
      have hpair : ([u₁, u₂] : List _) = [u₁] ++ [u₂] := rfl
      rw [hpair, _root_.Language.Hom.map_append, blockFlattenHom_singleton,
        blockFlattenHom_singleton, List.length_append, u₁.2, u₂.2, Nat.two_mul]
    have hmem2 : m ∈ φ.imageLength (2 * φ.stabilityIndex) := ⟨_, hlen, hm_eq⟩
    rw [φ.imageLength_two_mul_stabilityIndex] at hmem2
    rcases hmem2 with ⟨u, hu, rfl⟩
    let b : BlockAlphabet α φ.stabilityIndex := ⟨u, hu⟩
    refine ⟨[b], rfl, ?_⟩
    ext
    rw [φ.val_stableStamp_evalList [b], blockFlattenHom_singleton]
  · rintro ⟨W, hW1, hEq⟩
    rcases List.length_eq_one_iff.mp hW1 with ⟨u, rfl⟩
    have hm_eq : φ.evalList u.1 = m := by
      have := (φ.val_stableStamp_evalList [u]).symm.trans (congrArg Subtype.val hEq)
      rwa [blockFlattenHom_singleton] at this
    have hmem1 : m ∈ φ.imageLength φ.stabilityIndex := ⟨u.1, u.2, hm_eq⟩
    rw [← φ.imageLength_two_mul_stabilityIndex,
      show 2 * φ.stabilityIndex = φ.stabilityIndex + φ.stabilityIndex by omega,
      imageLength_add] at hmem1
    rcases hmem1 with ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, hmul⟩
    dsimp only at hmul
    let b₁ : BlockAlphabet α φ.stabilityIndex := ⟨w₁, hw₁⟩
    let b₂ : BlockAlphabet α φ.stabilityIndex := ⟨w₂, hw₂⟩
    refine ⟨[b₁, b₂], rfl, ?_⟩
    ext
    have hpair : ([b₁, b₂] : List (BlockAlphabet α φ.stabilityIndex)) = [b₁] ++ [b₂] := rfl
    rw [φ.val_stableStamp_evalList, hpair, _root_.Language.Hom.map_append,
      blockFlattenHom_singleton, blockFlattenHom_singleton, evalList_append, hmul]

end Stamp

/-- The syntactic morphism of any language `L : Language α` as a `Stamp`. -/
@[expose]
def syntacticStamp {α : Type} (L : _root_.Language α) : Stamp α L.SyntacticMonoid where
  hom := L.homSyntacticMonoid
  surjective := Con.mk'_surjective

/-- The **syntactic subsemigroup** `Σ⁺ / ~_L` inside `L.SyntacticMonoid` (Section 2, p. 3). -/
@[expose]
def syntacticSubsemigroup {α : Type} (L : _root_.Language α) : Subsemigroup L.SyntacticMonoid where
  carrier := {q | ∃ w : List α, w ≠ [] ∧ L.homSyntacticMonoid (FreeMonoid.ofList w) = q}
  mul_mem' := by
    rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, _, rfl⟩
    exact ⟨w₁ ++ w₂, List.append_ne_nil_of_left_ne_nil hw₁ w₂,
      by simp [FreeMonoid.ofList_append]⟩

/-- Carrier type of the syntactic semigroup `Σ⁺ / ~_L`. -/
@[expose]
def SyntacticSemigroup {α : Type} (L : _root_.Language α) : Type :=
  ↥(syntacticSubsemigroup L)

instance instSemigroupSyntacticSemigroup {α : Type} (L : _root_.Language α) :
    Semigroup (SyntacticSemigroup L) :=
  inferInstanceAs (Semigroup ↥(syntacticSubsemigroup L))

instance instFiniteSyntacticSemigroup {α : Type} (L : _root_.Language α)
    [Finite L.SyntacticMonoid] : Finite (SyntacticSemigroup L) :=
  Subtype.finite

instance instNonemptySyntacticSemigroup {α : Type} [Nonempty α] (L : _root_.Language α) :
    Nonempty (SyntacticSemigroup L) :=
  let ⟨a⟩ := ‹Nonempty α›
  ⟨⟨L.homSyntacticMonoid (FreeMonoid.ofList [a]), [a], List.cons_ne_nil a [], rfl⟩⟩

/-! ### 3. Programs Over Monoids & Semigroups, Word Problems, and Lemma 2.1 -/

/-- Languages over `α` p-recognized by polynomial-length programs over a monoid `M` (`P(M)`,
Section 2, p. 5), directly reusing `Cslib.BranchingPrograms.PolyLength`. -/
public abbrev ProgMonoid (α M : Type*) [Monoid M] : Set (_root_.Language α) :=
  Cslib.BranchingPrograms.PolyLength α M

/-- Languages over `α` p-recognized by polynomial-length programs over monoids in a variety `V`
(`P(V)`, Section 2, p. 5). -/
@[expose]
def ProgVariety (α : Type*) (V : MonoidVariety) : Set (_root_.Language α) :=
  {L | ∃ (M : Type) (_ : Monoid M) (_ : Finite M), V.Contains M ∧ L ∈ ProgMonoid α M}

/-- Languages over `α` recognized by programs over some monoid `M ∈ V` of length `O(b(n))`
(`P(V, b(n))`, Section 5.2, p. 25): `∃ C > 0, ∀ n, length ≤ C * (b n + 1)` (matching `O(n^k)` for
`b = (· ^ k)`). -/
@[expose]
def ProgLengthBound (α : Type*) (V : MonoidVariety) (b : ℕ → ℕ) : Set (_root_.Language α) :=
  {L | ∃ (M : Type) (_ : Monoid M) (_ : Finite M), V.Contains M ∧
    ∃ c d : ℕ, ∀ n : ℕ, ∃ (P : MonoidProgram (Fin n) α M) (S : Set M),
      P.Decides S (L.slice n) ∧ P.toList.length ≤ c * b n + d}

/-- A language homomorphism `μ : Σ* → Γ*` is **length-multiplying** (an *lm*-morphism) if every
letter maps to a word of the same constant length `k` (Section 2, p. 5). -/
@[expose]
def IsLmMorphism {α β : Type*} (μ : _root_.Language.Hom α β) : Prop :=
  ∃ k : ℕ, ∀ a : α, (μ [a]).length = k

/-- For an *lm*-morphism `μ` with factor `k`, `(μ w).length = k * w.length` for all `w`. -/
theorem IsLmMorphism.length_apply {α β : Type*} {μ : _root_.Language.Hom α β} {k : ℕ}
    (hk : ∀ a : α, (μ [a]).length = k) : ∀ w : List α, (μ w).length = k * w.length
  | [] => by simp
  | a :: w => by
    rw [← List.singleton_append, _root_.Language.Hom.map_append, List.length_append, hk a,
      IsLmMorphism.length_apply hk w]
    simp only [List.singleton_append, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- `blockFlattenHom α s` is an *lm*-morphism with constant factor `s`. -/
theorem isLmMorphism_blockFlattenHom (α : Type*) (s : ℕ) :
    IsLmMorphism (blockFlattenHom α s) :=
  ⟨s, fun u ↦ by rw [blockFlattenHom_singleton, u.2]⟩

/-- Set `W(μ)` of languages over `α` recognized by a monoid homomorphism `μ : FreeMonoid α →* M`
(Section 3.1, p. 6). -/
@[expose]
def recognizedLanguages {α M : Type*} [Monoid M] (μ : FreeMonoid α →* M) :
    Set (_root_.Language α) :=
  {L | ∃ F : Set M, (μ ∘ FreeMonoid.ofList) ⁻¹' F = L}

/-- Word-problem languages `W(S) = W(η_S)` of a semigroup `S` via `η_S : S* → S¹`
(Section 3.1, p. 6). -/
@[expose]
noncomputable def semigroupWordProblems (S : Type*) [Semigroup S] : Set (_root_.Language S) :=
  recognizedLanguages (SemigroupWithOne.evalMorph S)

/-- Word-problem languages `W(M)` of a monoid `M` via `FreeMonoid.lift id : M* → M`
(Section 3.1, p. 6). -/
@[expose]
def monoidWordProblems (M : Type*) [Monoid M] : Set (_root_.Language M) :=
  recognizedLanguages (FreeMonoid.lift id)

section ProgClosure

private lemma polynomiallyBounded_add {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n ↦ f n + g n) := by
  rw [polynomiallyBounded_iff_le] at hf hg ⊢
  rcases hf with ⟨c₁, d₁, hf⟩
  rcases hg with ⟨c₂, d₂, hg⟩
  refine ⟨c₁ + c₂, max d₁ d₂, fun n ↦ ?_⟩
  have h1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left d₁ d₂)
  have h2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right d₁ d₂)
  calc
    f n + g n ≤ c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ := Nat.add_le_add (hf n) (hg n)
    _ ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ :=
      Nat.add_le_add (Nat.mul_le_mul_left c₁ h1) (Nat.mul_le_mul_left c₂ h2)
    _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := (Nat.add_mul c₁ c₂ _).symm

private lemma polynomiallyBounded_comp_linear {f : ℕ → ℕ} (hf : PolynomiallyBounded f)
    (k b : ℕ) : PolynomiallyBounded (fun n ↦ f (k * n + b)) := by
  rw [polynomiallyBounded_iff_le] at hf ⊢
  rcases hf with ⟨c, d, hf⟩
  refine ⟨c * (max k 1 + b + 1) ^ d, d, fun n ↦ ?_⟩
  have hlin : k * n + b + 1 ≤ (max k 1 + b + 1) * (n + 1) := by
    have hk : k * n ≤ max k 1 * n := Nat.mul_le_mul_right n (Nat.le_max_left k 1)
    calc
      k * n + b + 1 ≤ max k 1 * n + (b + 1) * 1 := by omega
      _ ≤ max k 1 * (n + 1) + (b + 1) * (n + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ n))
          (Nat.mul_le_mul_left _ (Nat.succ_pos n))
      _ = (max k 1 + b + 1) * (n + 1) := by rw [← Nat.add_mul, Nat.add_assoc]
  calc
    f (k * n + b) ≤ c * (k * n + b + 1) ^ d := hf _
    _ ≤ c * ((max k 1 + b + 1) * (n + 1)) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlin d)
    _ = c * (max k 1 + b + 1) ^ d * (n + 1) ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]

/-- `ProgMonoid α M` contains the empty language `0`. -/
theorem progMonoid_zero (α M : Type*) [Monoid M] : (0 : _root_.Language α) ∈ ProgMonoid α M :=
  ⟨fun _ ↦ 0, polynomiallyBounded_iff_le.mpr ⟨0, 0, fun _ ↦ Nat.zero_le _⟩, fun _ ↦
    ⟨1, ∅, fun x ↦ by simp, Nat.zero_le _⟩⟩

/-- `ProgMonoid α M` is closed under complement `Lᶜ`. -/
theorem progMonoid_compl {α M : Type*} [Monoid M] {L : _root_.Language α}
    (hL : L ∈ ProgMonoid α M) : Lᶜ ∈ ProgMonoid α M := by
  rcases hL with ⟨s, hs, hP⟩
  refine ⟨s, hs, fun n ↦ ?_⟩
  obtain ⟨P, S, hPS, hlen⟩ := hP n
  refine ⟨P, Sᶜ, fun x ↦ ?_, hlen⟩
  rw [Language.slice_compl, Bool.not_eq_true', ← Bool.not_eq_true, hPS x, Set.mem_compl_iff]

/-- If `L₁ ∈ ProgMonoid α M₁` and `L₂ ∈ ProgMonoid α M₂`, then
`L₁ + L₂ ∈ ProgMonoid α (M₁ × M₂)`. -/
theorem progMonoid_add {α M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] {L₁ L₂ : _root_.Language α}
    (h₁ : L₁ ∈ ProgMonoid α M₁) (h₂ : L₂ ∈ ProgMonoid α M₂) :
    L₁ + L₂ ∈ ProgMonoid α (M₁ × M₂) := by
  rcases h₁ with ⟨s₁, hs₁, hP₁⟩
  rcases h₂ with ⟨s₂, hs₂, hP₂⟩
  refine ⟨fun n ↦ s₁ n + s₂ n, polynomiallyBounded_add hs₁ hs₂, fun n ↦ ?_⟩
  obtain ⟨P₁, S₁, hPS₁, hlen₁⟩ := hP₁ n
  obtain ⟨P₂, S₂, hPS₂, hlen₂⟩ := hP₂ n
  let inl : M₁ →* M₁ × M₂ := MonoidHom.inl M₁ M₂
  let inr : M₂ →* M₁ × M₂ := MonoidHom.inr M₁ M₂
  refine ⟨P₁.map inl * P₂.map inr, {p | p.1 ∈ S₁ ∨ p.2 ∈ S₂}, fun x ↦ ?_, ?_⟩
  · change (L₁ ⊔ L₂).slice n x = true ↔ _
    rw [Language.slice_sup, Bool.or_eq_true, hPS₁ x, hPS₂ x, MonoidProgram.eval_mul,
      MonoidProgram.eval_map, MonoidProgram.eval_map]
    simp [inl, inr]
  · rw [FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_map,
      MonoidProgram.length_map]
    exact Nat.add_le_add hlen₁ hlen₂

/-- If `MonoidDivides M N`, then `ProgMonoid α M ⊆ ProgMonoid α N`. -/
theorem progMonoid_of_divides {α M N : Type*} [Monoid M] [Monoid N] (hdiv : MonoidDivides M N) :
    ProgMonoid α M ⊆ ProgMonoid α N := by
  rcases hdiv with ⟨U, f, hf⟩
  intro L ⟨s, hs, hP⟩
  classical
  refine ⟨s, hs, fun n ↦ ?_⟩
  obtain ⟨P, S, hPS, hlen⟩ := hP n
  let P' : MonoidProgram (Fin n) α U :=
    FreeMonoid.map (fun I ↦ ⟨I.var, fun a ↦ Classical.choose (hf (I.select a))⟩) P
  have hfP' : P'.map f = P := by
    apply FreeMonoid.toListEquiv.injective
    change (P'.map f).toList = P.toList
    simp only [MonoidProgram.map, P', FreeMonoid.toList_map, List.map_map]
    conv_rhs => rw [← List.map_id P.toList]
    refine List.map_congr_left fun I _ ↦ ?_
    cases I with
    | mk i sel =>
      dsimp [Instruction.map]
      congr 1
      funext a
      exact Classical.choose_spec (hf (sel a))
  refine ⟨P'.map U.subtype, {y : N | ∃ hy : y ∈ U, f ⟨y, hy⟩ ∈ S}, fun x ↦ ?_, ?_⟩
  · rw [hPS x, ← hfP', MonoidProgram.eval_map, MonoidProgram.eval_map, Submonoid.coe_subtype]
    exact ⟨fun hx ↦ ⟨(P'.eval x).2, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  · simp only [MonoidProgram.length_map, P', FreeMonoid.toList_map, List.length_map]
    exact hlen

/-- `ProgMonoid α M` is closed under two-sided quotients `u⁻¹ L v⁻¹`. -/
theorem progMonoid_twoSidedQuotient {α M : Type*} [Monoid M] (u v : List α)
    {L : _root_.Language α} (hL : L ∈ ProgMonoid α M) :
    PaperLib.Language.twoSidedQuotient u v L ∈ ProgMonoid α M := by
  rcases hL with ⟨s, hs, hP⟩
  refine ⟨fun n ↦ s (1 * n + (u.length + v.length)),
    polynomiallyBounded_comp_linear hs 1 (u.length + v.length), fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, {_m | (PaperLib.Language.twoSidedQuotient u v L).slice 0 isEmptyElim = true},
      MonoidProgram.decides_one _, Nat.zero_le _⟩
  · obtain ⟨P, S, hPS, hlen⟩ := hP (u.length + n + v.length)
    let i₀ : Fin n := ⟨0, hn⟩
    let tr : Instruction (Fin (u.length + n + v.length)) α M → Instruction (Fin n) α M := fun I ↦
      if h₁ : I.var.val < u.length then
        Instruction.const i₀ (I.select (u[I.var.val]'h₁))
      else if h₂ : I.var.val < u.length + n then
        ⟨⟨I.var.val - u.length, by omega⟩, I.select⟩
      else
        Instruction.const i₀ (I.select (v[I.var.val - (u.length + n)]'(by omega)))
    let P' : MonoidProgram (Fin n) α M := FreeMonoid.map tr P
    refine ⟨P', S, fun x ↦ ?_, ?_⟩
    · let y : Fin (u.length + n + v.length) → α := fun j ↦
        if h₁ : j.val < u.length then u[j.val]'h₁
        else if h₂ : j.val < u.length + n then x ⟨j.val - u.length, by omega⟩
        else v[j.val - (u.length + n)]'(by omega)
      have hofFn : List.ofFn y = u ++ List.ofFn x ++ v := by
        apply List.ext_getElem
        · simp [List.length_append, Nat.add_assoc]
        · intro j hj₁ hj₂
          rw [List.getElem_ofFn]
          dsimp [y]
          split_ifs with h₁ h₂
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h₁]
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (Nat.not_lt.mp h₁), List.getElem_ofFn]
          · rw [List.getElem_append_right (by simp; omega)]
            simp
      have heval : P'.eval x = P.eval y := by
        rw [MonoidProgram.eval_eq_prod, MonoidProgram.eval_eq_prod]
        simp only [P', FreeMonoid.toList_map, List.map_map]
        congr 1
        refine List.map_congr_left fun I _ ↦ ?_
        dsimp [Function.comp_def, tr, y, Instruction.eval]
        split_ifs <;> rfl
      rw [Language.slice_eq_true_iff, PaperLib.Language.mem_twoSidedQuotient, ← hofFn,
        ← Language.slice_eq_true_iff, hPS y, heval]
    · simp only [P', FreeMonoid.toList_map, List.length_map]
      simpa [Nat.one_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hlen

/-- `ProgMonoid` is closed under inverse images of *lm*-morphisms. -/
theorem progMonoid_preimage_lm {α β M : Type*} [Monoid M] {μ : _root_.Language.Hom α β}
    (hμ : IsLmMorphism μ) {L : _root_.Language β} (hL : L ∈ ProgMonoid β M) :
    L.preimage μ ∈ ProgMonoid α M := by
  classical
  rcases hμ with ⟨k, hk⟩
  rcases hL with ⟨s, hs, hP⟩
  refine ⟨fun n ↦ s (k * n + 0), polynomiallyBounded_comp_linear hs k 0, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, {_m | (L.preimage μ).slice 0 isEmptyElim = true},
      MonoidProgram.decides_one _, Nat.zero_le _⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨P, S, hPS, _⟩ := hP 0
      have hnil : ∀ x : Fin n → α, μ (List.ofFn x) = [] := fun x ↦
        List.length_eq_zero_iff.mp (by rw [IsLmMorphism.length_apply hk, Nat.zero_mul])
      let c : M := P.eval isEmptyElim
      refine ⟨1, if c ∈ S then Set.univ else ∅, fun x ↦ ?_, Nat.zero_le _⟩
      have h0_eq : L.slice 0 isEmptyElim = true ↔ c ∈ S := hPS isEmptyElim
      have hmem_nil : ([] : List β) ∈ L ↔ c ∈ S := by
        rw [← h0_eq, Language.slice_eq_true_iff]
        simp
      rw [Language.slice_eq_true_iff, _root_.Language.mem_preimage, hnil x, hmem_nil]
      split_ifs with hc <;> simp [hc]
    · obtain ⟨P, S, hPS, hlen⟩ := hP (k * n)
      let tr : Instruction (Fin (k * n)) β M → Instruction (Fin n) α M := fun I ↦
        ⟨⟨I.var.val / k, Nat.div_lt_of_lt_mul I.var.isLt⟩, fun a ↦
          I.select ((μ [a])[I.var.val % k]'(by rw [hk a]; exact Nat.mod_lt _ hk_pos))⟩
      let P' : MonoidProgram (Fin n) α M := FreeMonoid.map tr P
      refine ⟨P', S, fun x ↦ ?_, ?_⟩
      · let y : Fin (k * n) → β := fun j ↦
          (μ [x ⟨j.val / k, Nat.div_lt_of_lt_mul j.isLt⟩])[j.val % k]'(by
            rw [hk]; exact Nat.mod_lt _ hk_pos)
        have hofFn : List.ofFn y = μ (List.ofFn x) := by
          have hblock : ∀ (m : ℕ) (f : Fin m → α),
              List.ofFn (fun j : Fin (k * m) ↦
                (μ [f ⟨j.val / k, Nat.div_lt_of_lt_mul j.isLt⟩])[j.val % k]'(by
                  rw [hk]; exact Nat.mod_lt _ hk_pos)) = μ (List.ofFn f) := by
            intro m
            induction m with
            | zero => intro f; simp
            | succ m ih =>
              intro f
              rw [List.ofFn_succ, ← List.singleton_append, _root_.Language.Hom.map_append,
                ← ih (fun i ↦ f i.succ)]
              apply List.ext_getElem
              · simp [hk (f 0), Nat.mul_succ, Nat.add_comm]
              · intro j hj₁ hj₂
                rw [List.getElem_ofFn]
                by_cases hlt : j < k
                · have hdiv0 : j / k = 0 := Nat.div_eq_of_lt hlt
                  have hmod0 : j % k = j := Nat.mod_eq_of_lt hlt
                  rw [List.getElem_append_left (by rw [hk]; exact hlt)]
                  simp [hdiv0, hmod0]
                · have hge : k ≤ j := Nat.not_lt.mp hlt
                  rw [List.getElem_append_right (by rw [hk]; exact hge), List.getElem_ofFn]
                  have hdivS : j / k = (j - k) / k + 1 := by
                    conv_lhs => rw [← Nat.sub_add_cancel hge]
                    exact Nat.add_div_right (j - k) hk_pos
                  have hmodS : j % k = (j - k) % k := by
                    conv_lhs => rw [← Nat.sub_add_cancel hge]
                    exact Nat.add_mod_right (j - k) k
                  have hj_lt : j < k * (m + 1) := by
                    rwa [List.length_ofFn] at hj₁
                  have hfin : (⟨j / k, Nat.div_lt_of_lt_mul hj_lt⟩ : Fin (m + 1)) =
                      Fin.succ ⟨(j - k) / k, by
                        have := Nat.div_lt_of_lt_mul hj_lt
                        omega⟩ := by
                    ext; exact hdivS
                  simp [hfin, hk (f 0), hmodS]
          exact hblock n x
        have heval : P'.eval x = P.eval y := by
          rw [MonoidProgram.eval_eq_prod, MonoidProgram.eval_eq_prod]
          simp only [P', FreeMonoid.toList_map, List.map_map]
          rfl
        rw [Language.slice_eq_true_iff, _root_.Language.mem_preimage, ← hofFn,
          ← Language.slice_eq_true_iff, hPS y, heval]
      · simp only [P', FreeMonoid.toList_map, List.length_map, Nat.add_zero]
        exact hlen

/-- **Lemma 2.1 (`\label{lemma-simple-closure-P}`)**: for any variety of finite monoids `V`,
`ProgVariety _ V` (`P(V)`) is closed under Boolean operations (`0`, `ᶜ`, `+`, `⊓`), two-sided
quotients, and inverse images of *lm*-morphisms (McKenzie–Péladeau–Thérien, 1991, Corollary 3.5). -/
theorem lemma_simple_closure_P.{u} (V : MonoidVariety) :
    (∀ α : Type u, (0 : _root_.Language α) ∈ ProgVariety α V) ∧
    (∀ (α : Type u) {L : _root_.Language α}, L ∈ ProgVariety α V → Lᶜ ∈ ProgVariety α V) ∧
    (∀ (α : Type u) {L₁ L₂ : _root_.Language α},
      L₁ ∈ ProgVariety α V → L₂ ∈ ProgVariety α V → L₁ + L₂ ∈ ProgVariety α V) ∧
    (∀ (α : Type u) {L₁ L₂ : _root_.Language α},
      L₁ ∈ ProgVariety α V → L₂ ∈ ProgVariety α V → L₁ ⊓ L₂ ∈ ProgVariety α V) ∧
    (∀ (α : Type u) (u_w v_w : List α) {L : _root_.Language α},
      L ∈ ProgVariety α V → PaperLib.Language.twoSidedQuotient u_w v_w L ∈ ProgVariety α V) ∧
    (∀ (α β : Type u) {μ : _root_.Language.Hom α β}, IsLmMorphism μ →
      ∀ {L : _root_.Language β}, L ∈ ProgVariety β V → L.preimage μ ∈ ProgVariety α V) := by
  have hzero : ∀ α : Type u, (0 : _root_.Language α) ∈ ProgVariety α V := fun α ↦
    ⟨Unit, inferInstance, inferInstance, V.contains_of_subsingleton Unit, progMonoid_zero α Unit⟩
  have hcompl : ∀ (α : Type u) {L : _root_.Language α},
      L ∈ ProgVariety α V → Lᶜ ∈ ProgVariety α V := fun α _ ⟨M, _, _, hVM, hL⟩ ↦
    ⟨M, inferInstance, inferInstance, hVM, progMonoid_compl hL⟩
  have hadd : ∀ (α : Type u) {L₁ L₂ : _root_.Language α},
      L₁ ∈ ProgVariety α V → L₂ ∈ ProgVariety α V → L₁ + L₂ ∈ ProgVariety α V :=
    fun α _ _ ⟨M₁, _, _, hVM₁, h₁⟩ ⟨M₂, _, _, hVM₂, h₂⟩ ↦
      ⟨M₁ × M₂, inferInstance, Finite.instProd, V.contains_prod hVM₁ hVM₂, progMonoid_add h₁ h₂⟩
  have hinf : ∀ (α : Type u) {L₁ L₂ : _root_.Language α},
      L₁ ∈ ProgVariety α V → L₂ ∈ ProgVariety α V → L₁ ⊓ L₂ ∈ ProgVariety α V := by
    intro α L₁ L₂ h₁ h₂
    have hEq : (L₁ᶜ + L₂ᶜ)ᶜ = L₁ ⊓ L₂ :=
      Set.ext fun x ↦
        ⟨fun hx ↦ ⟨by_contra fun h ↦ hx ((_root_.Language.mem_add _ _ x).2 (.inl h)),
            by_contra fun h ↦ hx ((_root_.Language.mem_add _ _ x).2 (.inr h))⟩,
          fun ⟨ha, hb⟩ hx ↦ ((_root_.Language.mem_add _ _ x).1 hx).elim (· ha) (· hb)⟩
    exact hEq ▸ hcompl α (hadd α (hcompl α h₁) (hcompl α h₂))
  exact ⟨hzero, hcompl, hadd, hinf,
    fun α u_w v_w _ ⟨M, _, _, hVM, hL⟩ ↦
      ⟨M, inferInstance, inferInstance, hVM, progMonoid_twoSidedQuotient u_w v_w hL⟩,
    fun α β _ hμ _ ⟨M, _, _, hVM, hL⟩ ↦
      ⟨M, inferInstance, inferInstance, hVM, progMonoid_preimage_lm hμ hL⟩⟩

end ProgClosure

/-! ### 4. Semigroup Programs (for Proposition 3.1) -/

/-- A non-empty program over a semigroup `S` on inputs `ι → α`: a head instruction followed by a
list of tail instructions. -/
structure SemigroupProgram (ι α S : Type*) where
  /-- First instruction executed. -/
  head : Instruction ι α S
  /-- Remaining instructions executed left-to-right. -/
  tail : List (Instruction ι α S)

namespace SemigroupProgram

section
variable {ι α S : Type*}

/-- Underlying non-empty instruction list `P.head :: P.tail` of `P`. -/
@[expose]
def toList (P : SemigroupProgram ι α S) : List (Instruction ι α S) :=
  P.head :: P.tail

/-- Total number of instructions (`≥ 1`) of a `SemigroupProgram`. -/
@[expose]
def length (P : SemigroupProgram ι α S) : ℕ :=
  P.tail.length + 1

@[simp]
theorem length_mk (head : Instruction ι α S) (tail : List (Instruction ι α S)) :
    (SemigroupProgram.mk head tail).length = tail.length + 1 :=
  rfl

@[simp]
theorem length_toList (P : SemigroupProgram ι α S) : P.toList.length = P.length :=
  rfl

end

section
variable {ι α S : Type*} [Semigroup S]

/-- Evaluate a non-empty semigroup program `P` on `x : ι → α` in `S`. -/
@[expose]
def eval (P : SemigroupProgram ι α S) (x : ι → α) : S :=
  P.tail.foldl (fun acc I ↦ acc * I.eval x) (P.head.eval x)

@[simp]
theorem eval_singleton (I : Instruction ι α S) (x : ι → α) :
    (SemigroupProgram.mk I []).eval x = I.eval x :=
  rfl

/-- Evaluating `P.toList.map (·.eval x)` via `SemigroupWithOne.evalMorph S` agrees with
`SemigroupWithOne.coeHom S (P.eval x)`. -/
theorem evalMorph_toList (P : SemigroupProgram ι α S) (x : ι → α) :
    SemigroupWithOne.evalMorph S (FreeMonoid.ofList (P.toList.map (fun I ↦ I.eval x))) =
      SemigroupWithOne.coeHom S (P.eval x) := by
  dsimp [eval, toList]
  have hfold : ∀ (l : List (Instruction ι α S)) (acc : S),
      SemigroupWithOne.coeHom S acc *
          SemigroupWithOne.evalMorph S (FreeMonoid.ofList (l.map (fun I ↦ I.eval x))) =
        SemigroupWithOne.coeHom S (l.foldl (fun a I ↦ a * I.eval x) acc) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons I l ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      have h1 : FreeMonoid.ofList (I.eval x :: l.map (fun J ↦ J.eval x)) =
          FreeMonoid.of (I.eval x) * FreeMonoid.ofList (l.map (fun J ↦ J.eval x)) := rfl
      rw [h1, map_mul, ← mul_assoc, SemigroupWithOne.evalMorph_of, ← map_mul, ih]
  simp only [List.map_cons]
  have hcons : FreeMonoid.ofList (P.head.eval x :: P.tail.map (fun I ↦ I.eval x)) =
      FreeMonoid.of (P.head.eval x) * FreeMonoid.ofList (P.tail.map (fun I ↦ I.eval x)) := rfl
  rw [hcons, map_mul, SemigroupWithOne.evalMorph_of, hfold]

/-- Decide a Boolean slice `f : (ι → α) → Bool` with accepting subset `F ⊆ S`. -/
@[expose]
def Decides (P : SemigroupProgram ι α S) (F : Set S) (f : (ι → α) → Bool) : Prop :=
  ∀ x, f x = true ↔ P.eval x ∈ F

end

end SemigroupProgram

/-- Languages over `α` p-recognized by polynomial-length non-empty programs over a semigroup `S`
(Péladeau–Straubing–Thérien, 1997, Section 2; at length `0`, membership of `[]` is fixed by the
language itself). -/
@[expose]
def ProgSemigroup (α S : Type*) [Semigroup S] : Set (_root_.Language α) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n : ℕ, (h : 0 < n) →
    ∃ (P : SemigroupProgram (Fin n) α S) (F : Set S),
      P.Decides F (L.slice n) ∧ P.length ≤ s n}

/-- Languages over `α` p-recognized by polynomial-length programs over semigroups in a semigroup
variety `W` (`P(W)`, Section 3.1, Proposition 3.1). -/
@[expose]
def ProgSemigroupVariety (α : Type*) (W : SemigroupVariety) : Set (_root_.Language α) :=
  {L | ∃ (S : Type) (_ : Semigroup S) (_ : Nonempty S) (_ : Finite S),
    W.Contains S ∧ L ∈ ProgSemigroup α S}

/-- Non-empty word-problem languages `W⁺(S)` over a semigroup `S`: preimages under the semigroup
evaluation map `S⁺ → S` (subsets of `S⁺`, excluding `[]`). -/
@[expose]
noncomputable def semigroupPlusWordProblems (S : Type*) [Semigroup S] : Set (_root_.Language S) :=
  {L | ∃ F : Set S, L = {w : List S | w ≠ [] ∧
    SemigroupWithOne.evalMorph S (FreeMonoid.ofList w) ∈ SemigroupWithOne.coeHom S '' F}}

/-! ### 5. Algebraic Language Operators (`QV`, `LV`, `V * Mod`, `V * D`, `EV`,
  `QEV`) and Tameness -/

/-- A stamp `φ : Σ* → M` belongs to **`QV`** if its stable monoid `φ(Σ^s) ∪ {1}` belongs to `V`
(Section 2, p. 4). -/
@[expose]
def Stamp.IsQuasi {α M : Type*} [Monoid M] [Finite M] (V : MonoidVariety) (φ : Stamp α M) : Prop :=
  V.Contains φ.stableSubmonoid

/-- `L(QV)`: regular languages over `α` whose syntactic morphism belongs to `QV`
(Section 2, p. 4). -/
@[expose]
def QuasiLang (α : Type) (V : MonoidVariety) : Set (_root_.Language α) :=
  {L | ∃ hL : L.IsRegular,
    have _ : Finite L.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hL
    (syntacticStamp L).IsQuasi V}

/-- `L(W)` for a variety of finite semigroups `W`: regular languages over `α` whose syntactic
semigroup belongs to `W` (Section 2, p. 4). -/
@[expose]
def SemigroupVarietyLang (α : Type) (W : SemigroupVariety) : Set (_root_.Language α) :=
  {L | L.IsRegular ∧ W.Contains (SyntacticSemigroup L)}

/-- Annotate each letter of `w : List α` with its `0`-indexed position modulo `k > 0`
(`Σ* → (Σ × Fin k)*`, Section 2, p. 4). -/
@[expose]
def tagMod {α : Type*} (k : ℕ) (hk : 0 < k) (w : List α) : List (α × Fin k) :=
  List.ofFn fun i : Fin w.length ↦ (w[i], ⟨i.val % k, Nat.mod_lt _ hk⟩)

@[simp]
theorem tagMod_nil {α : Type*} (k : ℕ) (hk : 0 < k) :
    tagMod k hk ([] : List α) = [] :=
  rfl

@[simp]
theorem length_tagMod {α : Type*} (k : ℕ) (hk : 0 < k) (w : List α) :
    (tagMod k hk w).length = w.length :=
  List.length_ofFn

/-- Indexing into `tagMod k hk w`. -/
theorem getElem_tagMod {α : Type*} (k : ℕ) (hk : 0 < k) (u : List α)
    (i : ℕ) (hi : i < (tagMod k hk u).length) :
    (tagMod k hk u)[i]'hi =
      (u[i]'(by rwa [length_tagMod] at hi), ⟨i % k, Nat.mod_lt _ hk⟩) :=
  List.getElem_ofFn hi

@[simp]
theorem map_fst_tagMod {α : Type*} (k : ℕ) (hk : 0 < k) (w : List α) :
    (tagMod k hk w).map Prod.fst = w := by
  apply List.ext_getElem
  · simp
  · intro i _ _; simp [tagMod]

/-- Action of `tagMod k hk` on `List.ofFn x`. -/
theorem tagMod_ofFn {α : Type*} {n : ℕ} (k : ℕ) (hk : 0 < k) (x : Fin n → α) :
    tagMod k hk (List.ofFn x) =
      List.ofFn (fun i : Fin n ↦ (x i, ⟨i.val % k, Nat.mod_lt _ hk⟩)) := by
  apply List.ext_getElem
  · simp
  · intro i _ _; simp [tagMod]

/-- Appending a single letter under `tagMod k hk`. -/
theorem tagMod_append_singleton {α : Type*} (k : ℕ) (hk : 0 < k) (w : List α) (a : α) :
    tagMod k hk (w ++ [a]) = tagMod k hk w ++ [(a, ⟨w.length % k, Nat.mod_lt _ hk⟩)] := by
  dsimp only [tagMod]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    rw [List.getElem_ofFn]
    by_cases hlt : i < w.length
    · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt),
        List.getElem_ofFn]
      simp [List.getElem_append_left hlt]
    · have hEq : i = w.length := by simp at hi₁; omega
      subst hEq
      rw [List.getElem_append_right (by simp)]
      simp

/-- Words over `α` of length at most `k` (`Σ^{\le k}`, Section 2, p. 4). -/
@[expose]
def BoundedWord (α : Type*) (k : ℕ) : Type _ :=
  {u : List α // u.length ≤ k}

instance instFiniteBoundedWord (α : Type*) [Finite α] (k : ℕ) : Finite (BoundedWord α k) := by
  let f : (Σ j : Fin (k + 1), BlockAlphabet α j.val) → BoundedWord α k :=
    fun ⟨j, u⟩ ↦ ⟨u.1, u.2.trans_le (Nat.lt_succ_iff.mp j.isLt)⟩
  have hf : Function.Surjective f := fun ⟨u, hu⟩ ↦
    ⟨⟨⟨u.length, Nat.lt_succ_of_le hu⟩, ⟨u, rfl⟩⟩, rfl⟩
  exact Finite.of_surjective f hf

/-- The last `k` (or fewer if `w.length < k`) letters of `w : List α`. -/
@[expose]
def lastLetters {α : Type*} (k : ℕ) (w : List α) : BoundedWord α k :=
  ⟨w.drop (w.length - k), by simp; omega⟩

@[simp]
theorem val_lastLetters {α : Type*} (k : ℕ) (w : List α) :
    (lastLetters k w).1 = w.drop (w.length - k) :=
  rfl

/-- Annotate each letter `w[i]` of `w : List α` with the word of at most `k` letters preceding
position `i` (`Σ* → (Σ × Σ^{\le k})*`, Section 2, p. 4). -/
@[expose]
def tagPrev {α : Type*} (k : ℕ) (w : List α) : List (α × BoundedWord α k) :=
  List.ofFn fun i : Fin w.length ↦
    (w[i], ⟨(w.take i.val).drop (i.val - k), by simp; omega⟩)

@[simp]
theorem tagPrev_nil {α : Type*} (k : ℕ) :
    tagPrev k ([] : List α) = [] :=
  rfl

@[simp]
theorem length_tagPrev {α : Type*} (k : ℕ) (w : List α) :
    (tagPrev k w).length = w.length :=
  List.length_ofFn

/-- Indexing into `tagPrev k z`. -/
theorem getElem_tagPrev {γ : Type*} (k : ℕ) (z : List γ) (i : ℕ) (hi : i < (tagPrev k z).length) :
    (tagPrev k z)[i]'hi =
      (z[i]'(by simpa [length_tagPrev] using hi),
        ⟨(z.take i).drop (i - k), by simp; omega⟩) :=
  List.getElem_ofFn (f := fun j : Fin z.length ↦
    (z[j], (⟨(z.take j.val).drop (j.val - k), by simp; omega⟩ : BoundedWord γ k))) hi

/-- `L(V * Mod)` over alphabet `α`: finite combinations of unions and intersections of
length-modulo-`k` languages and `tagMod k`-preimages of regular languages over `α × Fin k` whose
syntactic monoids lie in `V` (Section 2, p. 4). -/
inductive ModWreathLang (α : Type) (V : MonoidVariety) : _root_.Language α → Prop
  /-- Membership depending only on `w.length % k` for `k > 0`. -/
  | of_length_mod {k : ℕ} (hk : 0 < k) (S : Set (Fin k)) :
      ModWreathLang α V {w | (⟨w.length % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S}
  /-- Preimage under `tagMod k` of `L' ∈ L(V)` over `α × Fin k`. -/
  | of_tagged {k : ℕ} (hk : 0 < k) {L' : _root_.Language (α × Fin k)}
      (hreg : L'.IsRegular) (hV : V.Contains L'.SyntacticMonoid) :
      ModWreathLang α V {w | tagMod k hk w ∈ L'}
  /-- Binary union. -/
  | union {L₁ L₂ : _root_.Language α} :
      ModWreathLang α V L₁ → ModWreathLang α V L₂ → ModWreathLang α V (L₁ + L₂)
  /-- Binary intersection. -/
  | inter {L₁ L₂ : _root_.Language α} :
      ModWreathLang α V L₁ → ModWreathLang α V L₂ → ModWreathLang α V (L₁ ⊓ L₂)

/-- `L(V * D)` over alphabet `α`: finite combinations of unions and intersections of `k`-suffix
definite languages and `tagPrev k`-preimages of regular languages over `α × α^{\le k}` whose
syntactic monoids lie in `V` (Section 2, p. 4). -/
inductive DelayWreathLang (α : Type) (V : MonoidVariety) : _root_.Language α → Prop
  /-- Membership depending only on the `k` last letters of `w`. -/
  | of_last_letters (k : ℕ) (S : Set (BoundedWord α k)) :
      DelayWreathLang α V {w | lastLetters k w ∈ S}
  /-- Preimage under `tagPrev k` of `L' ∈ L(V)` over `α × BoundedWord α k`. -/
  | of_tagged (k : ℕ) {L' : _root_.Language (α × BoundedWord α k)}
      (hreg : L'.IsRegular) (hV : V.Contains L'.SyntacticMonoid) :
      DelayWreathLang α V {w | tagPrev k w ∈ L'}
  /-- Binary union. -/
  | union {L₁ L₂ : _root_.Language α} :
      DelayWreathLang α V L₁ → DelayWreathLang α V L₂ → DelayWreathLang α V (L₁ + L₂)
  /-- Binary intersection. -/
  | inter {L₁ L₂ : _root_.Language α} :
      DelayWreathLang α V L₁ → DelayWreathLang α V L₂ → DelayWreathLang α V (L₁ ⊓ L₂)

/-- The semigroup variety `V * D` generated by the syntactic semigroups of all languages in
`L(V * D)` over finite non-empty alphabets (Section 2, p. 4). -/
@[expose]
def delaySemigroupVariety (V : MonoidVariety) : SemigroupVariety :=
  sInf {W : SemigroupVariety | ∀ (n : ℕ) (L : _root_.Language (Fin (n + 1))),
    DelayWreathLang (Fin (n + 1)) V L → W.Contains (SyntacticSemigroup L)}

/-- `L(W * Mod)` for a semigroup variety `W` (defined in the same way as `L(V * Mod)`, Section 3.1,
Proposition 3.1): finite combinations of unions and intersections of length-modulo-`k` languages
and `tagMod k`-preimages of languages in `L(W)` over `α × Fin k`. -/
inductive ModSemigroupWreathLang (α : Type) (W : SemigroupVariety) : _root_.Language α → Prop
  /-- Membership depending only on `w.length % k` for `k > 0`. -/
  | of_length_mod {k : ℕ} (hk : 0 < k) (S : Set (Fin k)) :
      ModSemigroupWreathLang α W {w | (⟨w.length % k, Nat.mod_lt _ hk⟩ : Fin k) ∈ S}
  /-- Preimage under `tagMod k` of `L' ∈ L(W)` over `α × Fin k`. -/
  | of_tagged {k : ℕ} (hk : 0 < k) {L' : _root_.Language (α × Fin k)}
      (hreg : L'.IsRegular) (hW : W.Contains (SyntacticSemigroup L')) :
      ModSemigroupWreathLang α W {w | tagMod k hk w ∈ L'}
  /-- Binary union. -/
  | union {L₁ L₂ : _root_.Language α} :
      ModSemigroupWreathLang α W L₁ → ModSemigroupWreathLang α W L₂ →
        ModSemigroupWreathLang α W (L₁ + L₂)
  /-- Binary intersection. -/
  | inter {L₁ L₂ : _root_.Language α} :
      ModSemigroupWreathLang α W L₁ → ModSemigroupWreathLang α W L₂ →
        ModSemigroupWreathLang α W (L₁ ⊓ L₂)

/-- A variety of finite monoids `V` is **local** if `L(V * D) = L(LV)` over every finite non-empty
alphabet (Section 2, p. 4). -/
@[expose]
def IsLocal (V : MonoidVariety) : Prop :=
  ∀ (α : Type) [Finite α] [Nonempty α],
    {L | DelayWreathLang α V L} = SemigroupVarietyLang α V.localSemigroupVariety

/-- **Definition 3.1 (p-variety of monoids, Section 3.1, p. 6)**: a variety `V` of finite monoids
such that for every finite monoid `M`, `W(M) ⊆ P(V) → M ∈ V`. -/
@[expose]
def IsPVariety (V : MonoidVariety) : Prop :=
  ∀ (M : Type) [Monoid M] [Finite M],
    monoidWordProblems M ⊆ ProgVariety M V → V.Contains M

/-- **p-variety of semigroups** (Péladeau–Straubing–Thérien, 1997; Section 3.1, Proposition 3.1):
a variety `W` of finite semigroups such that for every finite non-empty semigroup `S`,
`W⁺(S) ⊆ P(W) → S ∈ W`. -/
@[expose]
def IsPSemigroupVariety (W : SemigroupVariety) : Prop :=
  ∀ (S : Type) [Semigroup S] [Nonempty S] [Finite S],
    semigroupPlusWordProblems S ⊆ ProgSemigroupVariety S W → W.Contains S

/-- **Definition 3.2 (`\label{def:sp-variety}`, sp-variety of monoids, Section 3.1, p. 6)**:
a variety `V` of finite monoids such that for every finite non-empty semigroup `S`,
`W(S) ⊆ P(V) → S¹ ∈ V`. -/
@[expose]
def IsSpVariety (V : MonoidVariety) : Prop :=
  ∀ (S : Type) [Semigroup S] [Nonempty S] [Finite S],
    semigroupWordProblems S ⊆ ProgVariety S V → V.Contains (SemigroupWithOne S)

/-- **Definition 3.6 (Essentially-`V` stamp, Section 3.2, p. 8)**: a stamp `φ : Σ* → M` of
stability index `s` is **essentially-`V`** (`φ ∈ EV`) if there exists a finite monoid `N ∈ V` and a
stamp `μ : Σ* → N` such that whenever `μ(u) = μ(v)`, `φ(x u y) = φ(x v y)` for all
`x, y ∈ Σ^s`. -/
@[expose]
def Stamp.IsEssentially {α M : Type*} [Monoid M] [Finite M] (V : MonoidVariety)
    (φ : Stamp α M) : Prop :=
  ∃ (N : Type) (_ : Monoid N) (_ : Finite N), V.Contains N ∧
    ∃ μ : Stamp α N, ∀ u v : List α, μ.evalList u = μ.evalList v →
      ∀ x y : List α, x.length = φ.stabilityIndex → y.length = φ.stabilityIndex →
        φ.evalList (x ++ u ++ y) = φ.evalList (x ++ v ++ y)

/-- `L(EV)`: languages over `α` recognized by some essentially-`V` stamp `φ : α* → M`
(Section 3.2, p. 8). -/
@[expose]
def EssentiallyLang (α : Type) (V : MonoidVariety) : Set (_root_.Language α) :=
  {L | ∃ (M : Type) (_ : Monoid M) (_ : Finite M) (φ : Stamp α M),
    φ.IsEssentially V ∧ L ∈ recognizedLanguages φ.hom}

/-- **Definition 3.8 (`\label{definition-tame}`, Tame variety of monoids, Section 3.3, p. 9)**:
a variety of finite monoids `V` is **tame** if for every finite non-empty alphabet `α`, every
finite monoid `M`, and every stable stamp `φ : α* → M`, `W(φ) ⊆ P(V)` implies `φ ∈ EV`. -/
@[expose]
def IsTame (V : MonoidVariety) : Prop :=
  ∀ (α : Type) [Finite α] [Nonempty α] (M : Type) [Monoid M] [Finite M] (φ : Stamp α M),
    φ.IsStable → recognizedLanguages φ.hom ⊆ ProgVariety α V → φ.IsEssentially V

/-- A stamp `φ : Σ* → M` belongs to **`QEV`** if its stable stamp `φ' : (Σ^s)* → M'` is
essentially-`V` (Section 3.3, p. 10). -/
@[expose]
def Stamp.IsQuasiEssentially {α M : Type*} [Monoid M] [Finite M] (V : MonoidVariety)
    (φ : Stamp α M) : Prop :=
  φ.stableStamp.IsEssentially V

/-- `L(QEV)`: regular languages over `α` whose syntactic morphism belongs to `QEV`
(Section 3.3, p. 10). -/
@[expose]
def QuasiEssentiallyLang (α : Type) (V : MonoidVariety) : Set (_root_.Language α) :=
  {L | ∃ hL : L.IsRegular,
    have _ : Finite L.SyntacticMonoid :=
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mp hL
    (syntacticStamp L).IsQuasiEssentially V}

/-- **Conjecture 3.11 (`\label{cjt:Locality_tameness}`, Section 3.3, p. 11)**: for every local
tame (non-trivial) variety of finite monoids `V`, `P(V) ∩ Reg = L(QEV)`.
Note: lines 1308–1318 state this for non-trivial local tame varieties (`V ≠ I`); in fact every
local variety of monoids is automatically non-trivial (`IsLocal V → V ≠ MonoidVariety.trivial`),
so `LocalityTamenessConjecture` is stated literally as in `\label{cjt:Locality_tameness}` without
any extra hypothesis. -/
@[expose]
def LocalityTamenessConjecture : Prop :=
  ∀ (V : MonoidVariety), IsLocal V → IsTame V →
    ∀ (α : Type) [Finite α] [Nonempty α],
      ProgVariety α V ∩ {L | L.IsRegular} = QuasiEssentiallyLang α V

end Papers.arxiv_2101_07495
