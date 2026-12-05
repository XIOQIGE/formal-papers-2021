module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiromi Ishii, "Functional Pearl: Witness Me
   -- Constructive Arguments Must Be Guided with Concrete Witness", arXiv:2103.11751,
   https://arxiv.org/abs/2103.11751. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Equiv.Defs

/-!
# Constructive BHK Witnesses, Singletons, Implicit Configuration, and Deferrable Constraints

Formalizes the foundational constructive infrastructure of Hiromi Ishii,
*"Functional Pearl: Witness Me -- Constructive Arguments Must Be Guided with Concrete Witness"*
(`arXiv:2103.11751`, Sections 1, 1.1, 2, 3.1.2, and 4.2, `main.tex:179-299, 624-641, 921-925`).

## Main definitions

- `BhkDisj`: Brouwer--Heyting--Kolmogorov tagged disjunction witness `⟨i, B⟩` (`main.tex:189-197`).
- `SomeSing`, `HasSing`, `Known`, `withKnown`, `withPromoted`: the singleton promotion/demotion
  interface (`main.tex:220-237`).
- `SBool`, `SNat`, `SMaybe`, `SEither`, `SList`: inductive GADT singleton families together with
  singletonized arithmetic and functorial operations (`sAdd`, `sMod`, `sMap`, `sAlt`).
- `fromJust`: partial-option projection guarded by an explicit `isSome` witness
  (`main.tex:238-241`).
- `EqWitness`, `TestEquality`, `CompleteTestEquality`: propositional equality witness (`:~:`) and
  type-level equality testing (`main.tex:294-299, 429`).
- `Given`, `give`: implicit configuration (`reflection`) witness passing (`main.tex:637-640`).
- `Deferrable`: runtime constraint deferral (`main.tex:921-925`).

## Main results

- `bhkDisjEquivSum` and `nonempty_bhkDisj_iff`: constructive equivalence between tagged BHK
  disjunctions and disjoint sums.
- `demote_promote` and `promote_demote`: round-trip laws for singleton promotion and demotion.
- `fromJust_map` and `some_fromJust`: the two `FromJust` reduction laws noted in
  `main.tex:624-626`.
- `SNat.demote_sAdd` and `SNat.demote_sMod`: soundness of singletonized addition and modulo.
- `give_given`: recovery law for implicit configuration.
-/

public section

namespace Papers.arxiv_2103_11751

universe u v w

/-! ### Brouwer--Heyting--Kolmogorov Disjunction (`main.tex:189-197`, `482-494`) -/

/-- Constructive BHK witness `⟨i, B⟩` of a disjunction: `tag = false` pairs with a witness of `α`
and `tag = true` pairs with a witness of `β` (`main.tex:189-197`, `482-494`). -/
structure BhkDisj (α β : Type u) : Type u where
  /-- Branch selector (`false` for left disjunct `α`, `true` for right disjunct `β`). -/
  tag : Bool
  /-- Constructive witness for the branch selected by `tag`. -/
  witness : cond tag β α

/-- Construct a left BHK disjunction witness (`i = 0`, `B : α`). -/
@[expose] def BhkDisj.left {α β : Type u} (a : α) : BhkDisj α β :=
  ⟨false, a⟩

/-- Construct a right BHK disjunction witness (`i = 1`, `B : β`). -/
@[expose] def BhkDisj.right {α β : Type u} (b : β) : BhkDisj α β :=
  ⟨true, b⟩

/-- Equivalence between BHK tagged pairs `BhkDisj α β` and disjoint sums `α ⊕ β`. -/
def bhkDisjEquivSum (α β : Type u) : BhkDisj α β ≃ α ⊕ β where
  toFun d := match d with
    | ⟨false, a⟩ => .inl a
    | ⟨true, b⟩ => .inr b
  invFun s := match s with
    | .inl a => .left a
    | .inr b => .right b
  left_inv d := by cases d with | mk tag w => cases tag <;> rfl
  right_inv s := by cases s <;> rfl

/-- Applying `bhkDisjEquivSum` to a left witness yields `Sum.inl`. -/
@[simp]
theorem bhkDisjEquivSum_left {α β : Type u} (a : α) :
    bhkDisjEquivSum α β (.left a) = .inl a := by
  rfl

/-- Applying `bhkDisjEquivSum` to a right witness yields `Sum.inr`. -/
@[simp]
theorem bhkDisjEquivSum_right {α β : Type u} (b : β) :
    bhkDisjEquivSum α β (.right b) = .inr b := by
  rfl

/-- Applying `(bhkDisjEquivSum α β).symm` to `Sum.inl a` yields `.left a`. -/
@[simp]
theorem bhkDisjEquivSum_symm_inl {α β : Type u} (a : α) :
    (bhkDisjEquivSum α β).symm (.inl a) = .left a := by
  rfl

/-- Applying `(bhkDisjEquivSum α β).symm` to `Sum.inr b` yields `.right b`. -/
@[simp]
theorem bhkDisjEquivSum_symm_inr {α β : Type u} (b : β) :
    (bhkDisjEquivSum α β).symm (.inr b) = .right b := by
  rfl

/-- `BhkDisj α β` is inhabited if and only if at least one of `α` or `β` is inhabited. -/
theorem nonempty_bhkDisj_iff (α β : Type u) :
    Nonempty (BhkDisj α β) ↔ Nonempty α ∨ Nonempty β := by
  constructor
  · rintro ⟨⟨tag, w⟩⟩
    cases tag
    · exact Or.inl ⟨w⟩
    · exact Or.inr ⟨w⟩
  · intro h
    match h with
    | Or.inl ⟨a⟩ => exact ⟨.left a⟩
    | Or.inr ⟨b⟩ => exact ⟨.right b⟩

/-! ### Singleton Interface (`main.tex:220-237`) -/

/-- Existential wrapper around a singleton `Sing a` for an unknown index `a : k`
(`SomeSing` in `main.tex:227-228`). -/
structure SomeSing {k : Type u} (Sing : k → Type v) : Type (max u v) where
  /-- The underlying index value. -/
  val : k
  /-- The singleton witnessing `val`. -/
  sing : Sing val

/-- Singleton kind interface pairing each value `a : k` with a unique singleton `Sing a`,
together with `demote` and `promote` (`HasSing` in `main.tex:229-233`). -/
class HasSing (k : Type u) where
  /-- Singleton type family indexed by `k`. -/
  Sing : k → Type u
  /-- Demote a singleton to its underlying value. -/
  demote : ∀ {a : k}, Sing a → k
  /-- Demoting a singleton always recovers its index. -/
  demote_eq : ∀ {a : k} (s : Sing a), demote s = a
  /-- Each singleton fiber `Sing a` has at most one inhabitant. -/
  subsingleton_sing : ∀ a : k, Subsingleton (Sing a)
  /-- Promote a runtime value to an existentially wrapped singleton. -/
  promote : k → SomeSing Sing
  /-- Promoting `a` preserves the index `a`. -/
  promote_val : ∀ a : k, (promote a).val = a

/-- Typeclass providing a statically known singleton for `a : k` (`Known` in `main.tex:223-224`). -/
class Known {k : Type u} [HasSing k] (a : k) : Type u where
  /-- The statically known singleton witness for `a`. -/
  sing : HasSing.Sing a

/-- Introduce a local `Known a` instance from an explicit singleton witness
(`withKnown` in `main.tex:225`). -/
@[expose] def withKnown {k : Type u} [HasSing k] {a : k} {r : Sort v}
    (s : HasSing.Sing a) (f : [Known a] → r) : r :=
  @f ⟨s⟩

/-- Promote a runtime value `x : k` to a singleton and pass it to a polymorphic continuation
(`withPromoted` in `main.tex:234-236`). -/
@[expose] def withPromoted {k : Type u} [HasSing k] {r : Sort v}
    (x : k) (f : ∀ {a : k}, HasSing.Sing a → r) : r :=
  f (HasSing.promote x).sing

/-- Retrieve the canonical singleton of any `a : k` from `HasSing.promote`. -/
@[expose] def singOf {k : Type u} [HasSing k] (a : k) : HasSing.Sing a :=
  (HasSing.promote_val a) ▸ (HasSing.promote a).sing

/-- Any two inhabitants of the same singleton fiber `HasSing.Sing a` are equal. -/
theorem sing_eq {k : Type u} [HasSing k] {a : k} (s₁ s₂ : HasSing.Sing a) : s₁ = s₂ :=
  (HasSing.subsingleton_sing a).elim s₁ s₂

/-- Promoting `a` and demoting the resulting singleton recovers `a`. -/
@[simp]
theorem demote_promote {k : Type u} [HasSing k] (a : k) :
    HasSing.demote (HasSing.promote a).sing = a := by
  rw [HasSing.demote_eq, HasSing.promote_val]

/-- Demoting a singleton `s : HasSing.Sing a` and promoting it recovers `⟨a, s⟩`. -/
theorem promote_demote {k : Type u} [HasSing k] {a : k} (s : HasSing.Sing a) :
    HasSing.promote (HasSing.demote s) = ⟨a, s⟩ := by
  rw [HasSing.demote_eq s]
  cases h : HasSing.promote a with
  | mk v sv =>
    have hv : v = a := by
      have hp := HasSing.promote_val a
      rw [h] at hp
      exact hp
    subst hv
    congr 1
    exact sing_eq sv s

/-- Running `withKnown s` supplies `s` as `Known.sing`. -/
@[simp]
theorem withKnown_sing {k : Type u} [HasSing k] {a : k} (s : HasSing.Sing a) :
    withKnown s (fun [Known a] ↦ Known.sing) = s :=
  rfl

/-- Applying `withPromoted x` to `HasSing.demote` recovers `x`. -/
@[simp]
theorem withPromoted_demote {k : Type u} [HasSing k] (x : k) :
    withPromoted x (fun s ↦ HasSing.demote s) = x :=
  demote_promote x

/-- `withPromoted x f` applies `f` to `(HasSing.promote x).sing`. -/
theorem withPromoted_eq {k : Type u} [HasSing k] {r : Sort v}
    (x : k) (f : ∀ {a : k}, HasSing.Sing a → r) :
    withPromoted x f = f (HasSing.promote x).sing :=
  rfl

/-! ### `FromJust` and Its Reduction Laws (`main.tex:238-241`, `624-626`) -/

/-- Safe projection out of `Option α` guarded by an `isSome` witness, modeling the type-level
partial family `FromJust` (`main.tex:238-241`). -/
@[expose] def fromJust {α : Type u} : (m : Option α) → m.isSome = true → α
  | some a, _ => a

/-- `fromJust` extracts `a` from `some a`. -/
@[simp]
theorem fromJust_some {α : Type u} (a : α) (h : (some a).isSome = true := rfl) :
    fromJust (some a) h = a :=
  rfl

/-- Fact 1 of `main.tex:624`: `fromJust` commutes with `Option.map` (`<$>`). -/
theorem fromJust_map {α : Type u} {β : Type v} (f : α → β) (m : Option α)
    (h : m.isSome = true) :
    fromJust (m.map f) (by cases m <;> simp_all) = f (fromJust m h) := by
  cases m with
  | none => cases h
  | some a => rfl

/-- Fact 2 of `main.tex:625`: if `fromJust` applies to `m`, then `m = some (fromJust m h)`. -/
theorem some_fromJust {α : Type u} (m : Option α) (h : m.isSome = true) :
    some (fromJust m h) = m := by
  cases m with
  | none => cases h
  | some a => rfl

/-! ### Concrete Inductive Singleton Families -/

/-- Singleton type for booleans (`SBool` in `main.tex:365-368`). -/
inductive SBool : Bool → Type where
  /-- Singleton for `false`. -/
  | sFalse : SBool false
  /-- Singleton for `true`. -/
  | sTrue : SBool true
  deriving DecidableEq, Repr

/-- Demote `SBool b` to `Bool`. -/
@[expose] def SBool.demote : ∀ {b : Bool}, SBool b → Bool
  | _, .sFalse => false
  | _, .sTrue => true

/-- Promote `b : Bool` to `SBool b`. -/
@[expose] def SBool.ofBool : (b : Bool) → SBool b
  | false => .sFalse
  | true => .sTrue

/-- Demoting `SBool b` returns `b`. -/
@[simp]
theorem SBool.demote_eq {b : Bool} (s : SBool b) : s.demote = b := by
  cases s <;> rfl

/-- `SBool b` is a subsingleton. -/
theorem SBool.subsingleton (b : Bool) : Subsingleton (SBool b) :=
  ⟨fun x y ↦ by cases x <;> cases y <;> rfl⟩

instance instHasSingBool : HasSing Bool where
  Sing := SBool
  demote := SBool.demote
  demote_eq := SBool.demote_eq
  subsingleton_sing := SBool.subsingleton
  promote b := ⟨b, SBool.ofBool b⟩
  promote_val _ := rfl

instance instKnownBool (b : Bool) : Known b where
  sing := SBool.ofBool b

/-- Singleton type for natural numbers (`SNat` in `main.tex:243-248`). -/
inductive SNat : ℕ → Type where
  /-- Singleton for `0`. -/
  | sZero : SNat 0
  /-- Singleton for `n + 1`. -/
  | sSucc {n : ℕ} : SNat n → SNat (n + 1)
  deriving DecidableEq, Repr

/-- Demote `SNat n` to `ℕ`. -/
@[expose] def SNat.demote : ∀ {n : ℕ}, SNat n → ℕ
  | _, .sZero => 0
  | _, .sSucc s => s.demote + 1

/-- Construct `SNat n` from `n : ℕ` (`sNat` in `main.tex:244`). -/
@[expose] def SNat.ofNat : (n : ℕ) → SNat n
  | 0 => .sZero
  | n + 1 => .sSucc (SNat.ofNat n)

/-- Demoting `SNat n` returns `n`. -/
@[simp]
theorem SNat.demote_eq {n : ℕ} (s : SNat n) : s.demote = n := by
  induction s with
  | sZero => rfl
  | sSucc _ ih => simp [SNat.demote, ih]

/-- `SNat n` is a subsingleton. -/
theorem SNat.subsingleton (n : ℕ) : Subsingleton (SNat n) := by
  constructor
  intro x y
  induction x with
  | sZero => cases y; rfl
  | sSucc x ih =>
    cases y with
    | sSucc y => exact congrArg SNat.sSucc (ih y)

instance instHasSingNat : HasSing ℕ where
  Sing := SNat
  demote := SNat.demote
  demote_eq := SNat.demote_eq
  subsingleton_sing := SNat.subsingleton
  promote n := ⟨n, SNat.ofNat n⟩
  promote_val _ := rfl

instance instKnownNat (n : ℕ) : Known n where
  sing := SNat.ofNat n

/-- Singletonized addition on `SNat` (`%+` in `main.tex:247`). -/
@[expose] def SNat.sAdd {n m : ℕ} (sn : SNat n) : SNat m → SNat (n + m)
  | .sZero => sn
  | .sSucc sm => .sSucc (sn.sAdd sm)

/-- Singletonized modulo on `SNat` (`sMod` in `main.tex:248`). -/
@[expose] def SNat.sMod {n m : ℕ} (sn : SNat n) (sm : SNat m) : SNat (n % m) :=
  (SNat.demote_eq sn ▸ SNat.demote_eq sm ▸ SNat.ofNat (sn.demote % sm.demote))

/-- Demoting `sAdd` agrees with natural-number addition. -/
theorem SNat.demote_sAdd {n m : ℕ} (sn : SNat n) (sm : SNat m) :
    (sn.sAdd sm).demote = n + m :=
  SNat.demote_eq _

/-- Demoting `sMod` agrees with natural-number modulo. -/
theorem SNat.demote_sMod {n m : ℕ} (sn : SNat n) (sm : SNat m) :
    (sn.sMod sm).demote = n % m :=
  SNat.demote_eq _

/-- Singleton type family for `Option α` (`SMaybe` in `main.tex:929`). -/
inductive SMaybe {α : Type u} (S : α → Type v) : Option α → Type (max u v) where
  /-- Singleton for `none`. -/
  | sNothing : SMaybe S none
  /-- Singleton for `some a`. -/
  | sJust {a : α} : S a → SMaybe S (some a)

/-- Functorial map on `SMaybe` (`%<$>` in `main.tex:1010, 1112`). -/
@[expose] def SMaybe.sMap {α : Type u} {β : Type v}
    {SA : α → Type w} {SB : β → Type w} {f : α → β}
    (sf : ∀ {a : α}, SA a → SB (f a)) :
    ∀ {m : Option α}, SMaybe SA m → SMaybe SB (m.map f)
  | _, .sNothing => .sNothing
  | _, .sJust sa => .sJust (sf sa)

/-- Left-biased alternative choice on `SMaybe` (singletonized `<|>` from `main.tex:603-604`). -/
@[expose] def SMaybe.sAlt {α : Type u} {S : α → Type v} :
    ∀ {m₁ m₂ : Option α}, SMaybe S m₁ → SMaybe S m₂ → SMaybe S (m₁ <|> m₂)
  | _, _, .sJust sa, _ => .sJust sa
  | _, _, .sNothing, sm₂ => sm₂

/-- Demote `SMaybe` when `HasSing α` is available. -/
@[expose] def SMaybe.demote {α : Type u} [HasSing α] :
    ∀ {m : Option α}, SMaybe HasSing.Sing m → Option α
  | _, .sNothing => none
  | _, .sJust sa => some (HasSing.demote sa)

/-- Promote `Option α` to `SMaybe`. -/
@[expose] def SMaybe.ofOption {α : Type u} [HasSing α] :
    (m : Option α) → SMaybe HasSing.Sing m
  | none => .sNothing
  | some a => .sJust (singOf a)

/-- Demoting `SMaybe` recovers its `Option α` index. -/
@[simp]
theorem SMaybe.demote_eq {α : Type u} [HasSing α] {m : Option α}
    (sm : SMaybe HasSing.Sing m) : sm.demote = m := by
  cases sm with
  | sNothing => rfl
  | sJust sa => simp [SMaybe.demote, HasSing.demote_eq]

/-- `SMaybe` has at most one inhabitant per `Option α` index. -/
theorem SMaybe.subsingleton {α : Type u} [HasSing α] (m : Option α) :
    Subsingleton (SMaybe HasSing.Sing m) := by
  constructor
  intro x y
  cases x with
  | sNothing => cases y; rfl
  | sJust sx =>
    cases y with
    | sJust sy => exact congrArg SMaybe.sJust (sing_eq sx sy)

instance instHasSingOption (α : Type u) [HasSing α] : HasSing (Option α) where
  Sing := SMaybe HasSing.Sing
  demote := SMaybe.demote
  demote_eq := SMaybe.demote_eq
  subsingleton_sing := SMaybe.subsingleton
  promote m := ⟨m, SMaybe.ofOption m⟩
  promote_val _ := rfl

instance instKnownOption {α : Type u} [HasSing α] (m : Option α) : Known m where
  sing := SMaybe.ofOption m

/-- Singleton type family for sums `α ⊕ β` (`SLeft`/`SRight` in `main.tex:612-613`). -/
inductive SEither {α : Type u} {β : Type v} (SA : α → Type w) (SB : β → Type w) :
    α ⊕ β → Type (max u v w) where
  /-- Singleton for `Sum.inl a`. -/
  | sLeft {a : α} : SA a → SEither SA SB (.inl a)
  /-- Singleton for `Sum.inr b`. -/
  | sRight {b : β} : SB b → SEither SA SB (.inr b)

/-- Demote `SEither` to `α ⊕ β`. -/
@[expose] def SEither.demote {α β : Type u} [HasSing α] [HasSing β] :
    ∀ {e : α ⊕ β}, SEither HasSing.Sing HasSing.Sing e → α ⊕ β
  | _, .sLeft sa => .inl (HasSing.demote sa)
  | _, .sRight sb => .inr (HasSing.demote sb)

/-- Promote `α ⊕ β` to `SEither`. -/
@[expose] def SEither.ofSum {α β : Type u} [HasSing α] [HasSing β] :
    (e : α ⊕ β) → SEither HasSing.Sing HasSing.Sing e
  | .inl a => .sLeft (singOf a)
  | .inr b => .sRight (singOf b)

/-- Demoting `SEither` recovers its `α ⊕ β` index. -/
@[simp]
theorem SEither.demote_eq {α β : Type u} [HasSing α] [HasSing β] {e : α ⊕ β}
    (se : SEither HasSing.Sing HasSing.Sing e) : se.demote = e := by
  cases se with
  | sLeft sa => simp [SEither.demote, HasSing.demote_eq]
  | sRight sb => simp [SEither.demote, HasSing.demote_eq]

/-- `SEither` has at most one inhabitant per `α ⊕ β` index. -/
theorem SEither.subsingleton {α β : Type u} [HasSing α] [HasSing β] (e : α ⊕ β) :
    Subsingleton (SEither HasSing.Sing HasSing.Sing e) := by
  constructor
  intro x y
  cases x with
  | sLeft sx =>
    cases y with
    | sLeft sy => exact congrArg SEither.sLeft (sing_eq sx sy)
  | sRight sx =>
    cases y with
    | sRight sy => exact congrArg SEither.sRight (sing_eq sx sy)

instance instHasSingSum (α β : Type u) [HasSing α] [HasSing β] : HasSing (α ⊕ β) where
  Sing := SEither HasSing.Sing HasSing.Sing
  demote := SEither.demote
  demote_eq := SEither.demote_eq
  subsingleton_sing := SEither.subsingleton
  promote e := ⟨e, SEither.ofSum e⟩
  promote_val _ := rfl

instance instKnownSum {α β : Type u} [HasSing α] [HasSing β] (e : α ⊕ β) : Known e where
  sing := SEither.ofSum e

/-- Singleton type family for lists (`SList` in `main.tex:743, 796-801`). -/
inductive SList {α : Type u} (S : α → Type v) : List α → Type (max u v) where
  /-- Singleton for `[]`. -/
  | sNil : SList S []
  /-- Singleton for `x :: xs`. -/
  | sCons {x : α} {xs : List α} : S x → SList S xs → SList S (x :: xs)

/-- Demote `SList` to `List α`. -/
@[expose] def SList.demote {α : Type u} [HasSing α] :
    ∀ {xs : List α}, SList HasSing.Sing xs → List α
  | _, .sNil => []
  | _, .sCons sx sxs => HasSing.demote sx :: sxs.demote

/-- Promote `List α` to `SList`. -/
@[expose] def SList.ofList {α : Type u} [HasSing α] :
    (xs : List α) → SList HasSing.Sing xs
  | [] => .sNil
  | x :: xs => .sCons (singOf x) (SList.ofList xs)

/-- Demoting `SList` recovers its `List α` index. -/
@[simp]
theorem SList.demote_eq {α : Type u} [HasSing α] {xs : List α}
    (sxs : SList HasSing.Sing xs) : sxs.demote = xs := by
  induction sxs with
  | sNil => rfl
  | sCons sx _ ih => simp [SList.demote, HasSing.demote_eq, ih]

/-- `SList` has at most one inhabitant per `List α` index. -/
theorem SList.subsingleton {α : Type u} [HasSing α] (xs : List α) :
    Subsingleton (SList HasSing.Sing xs) := by
  constructor
  intro x y
  induction x with
  | sNil => cases y; rfl
  | sCons sx sxs ih =>
    cases y with
    | sCons sy sys =>
      rw [sing_eq sx sy, ih sys]

instance instHasSingList (α : Type u) [HasSing α] : HasSing (List α) where
  Sing := SList HasSing.Sing
  demote := SList.demote
  demote_eq := SList.demote_eq
  subsingleton_sing := SList.subsingleton
  promote xs := ⟨xs, SList.ofList xs⟩
  promote_val _ := rfl

instance instKnownList {α : Type u} [HasSing α] (xs : List α) : Known xs where
  sing := SList.ofList xs

/-! ### Propositional Equality Witness (`:~:`) and `TestEquality` (`main.tex:294-299`) -/

/-- Type-level propositional equality witness (`data (:~:) a b where Refl :: a :~: a` in
`main.tex:298`). -/
inductive EqWitness {k : Type u} : k → k → Type u where
  /-- Reflexivity witness proving `a = a`. -/
  | refl {a : k} : EqWitness a a

/-- Extract the underlying Lean equality `a = b` from an `EqWitness a b`. -/
theorem EqWitness.toEq {k : Type u} {a b : k} : EqWitness a b → a = b
  | .refl => rfl

/-- Decidable type-level equality test returning `some .refl` on equal indices
(`TestEquality` in `main.tex:295-296`). -/
class TestEquality {k : Type u} (f : k → Type v) where
  /-- Test whether two indexed values share the same index. -/
  testEquality : ∀ {a b : k}, f a → f b → Option (EqWitness a b)

/-- A `TestEquality` instance is complete ("implemented soundly", `main.tex:429`) when returning
`none` genuinely certifies non-equality `a ≠ b`. -/
class CompleteTestEquality {k : Type u} (f : k → Type v) extends TestEquality f where
  /-- Returning `none` implies the indices are distinct. -/
  ne_of_testEquality_none :
    ∀ {a b : k} (x : f a) (y : f b), testEquality x y = none → a ≠ b

/-- For a complete `TestEquality` instance, `testEquality x y` succeeds iff `a = b`. -/
theorem testEquality_isSome_iff {k : Type u} {f : k → Type v} [CompleteTestEquality f]
    {a b : k} (x : f a) (y : f b) :
    (TestEquality.testEquality x y).isSome = true ↔ a = b := by
  cases h : TestEquality.testEquality x y with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact CompleteTestEquality.ne_of_testEquality_none x y h
  | some w =>
    simp only [Option.isSome_some, true_iff]
    exact w.toEq

/-- Structural equality test on `SNat`. -/
@[expose] def SNat.testEq : ∀ {n m : ℕ}, SNat n → SNat m → Option (EqWitness n m)
  | _, _, .sZero, .sZero => some .refl
  | _, _, .sSucc sn, .sSucc sm =>
    match sn.testEq sm with
    | some .refl => some .refl
    | none => none
  | _, _, .sZero, .sSucc _ => none
  | _, _, .sSucc _, .sZero => none

instance instCompleteTestEqualitySNat : CompleteTestEquality SNat where
  testEquality := SNat.testEq
  ne_of_testEquality_none := by
    intro a b x y h
    induction x generalizing b with
    | sZero =>
      cases y with
      | sZero => simp [SNat.testEq] at h
      | sSucc _ => exact Nat.zero_ne_add_one _
    | sSucc x ih =>
      cases y with
      | sZero => exact (Nat.zero_ne_add_one _).symm
      | sSucc y =>
        intro hab
        have hxy : _ = _ := Nat.succ.inj hab
        cases htest : x.testEq y with
        | none => exact ih y htest hxy
        | some w =>
          cases w
          simp [SNat.testEq, htest] at h

/-- Structural equality test on `SBool`. -/
@[expose] def SBool.testEq : ∀ {a b : Bool}, SBool a → SBool b → Option (EqWitness a b)
  | _, _, .sFalse, .sFalse => some .refl
  | _, _, .sTrue, .sTrue => some .refl
  | _, _, .sFalse, .sTrue => none
  | _, _, .sTrue, .sFalse => none

instance instCompleteTestEqualitySBool : CompleteTestEquality SBool where
  testEquality := SBool.testEq
  ne_of_testEquality_none := by
    intro a b x y h
    cases x <;> cases y <;> simp [SBool.testEq] at h ⊢

/-! ### Implicit Configuration (`Given`/`give`) and `Deferrable` (`main.tex:637-642, 921-925`) -/

/-- Typeclass demanding at least one witness of type `α` (`Given` from `reflection`,
`main.tex:637-638`). -/
class Given (α : Type u) : Type u where
  /-- The implicitly provided witness. -/
  given : α

/-- Supply a concrete witness `x : α` to a computation expecting `[Given α]`, overriding any
default instance (`give` in `main.tex:640, 684-685`). -/
@[expose] def give {α : Type u} {r : Sort v} (x : α) (f : [Given α] → r) : r :=
  @f ⟨x⟩

/-- Inside `give x`, `Given.given` evaluates to `x`. -/
@[simp]
theorem give_given {α : Type u} (x : α) :
    give x (fun [Given α] ↦ Given.given) = x :=
  rfl

/-- Typeclass of constraints `P` whose witnesses can be resolved dynamically at runtime
(`Deferrable` in `main.tex:921-925`). -/
class Deferrable (P : Type u) where
  /-- Attempt to resolve a witness of `P` at runtime and pass it to the continuation. -/
  deferEither : ∀ {r : Type u}, (P → r) → Except String r

end Papers.arxiv_2103_11751
