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

public import Papers.arxiv_2103_11751.Singletons

/-!
# Type-Level Equalities, Closed Type Family Apartness, and the Unified `Equality` Witness

Formalizes the analysis of the three extensionally equivalent type-level equalities (`~`, `==`,
and `===`), closed type-family reduction and apartness, `(%===)` soundness, `fromFalseEq`,
`Equality`, `SEqual`, and `nestNonEqual` from Hiromi Ishii, *"Functional Pearl: Witness Me --
Constructive Arguments Must Be Guided with Concrete Witness"* (`arXiv:2103.11751`, Sections 2
and 4.2, `main.tex:364-433, 1030-1103`).

## Main definitions

- `TyExpr`, `TyExpr.subst`, `TyExpr.isGround`: syntactic type expressions with opaque variables,
  constructors, and applications.
- `ApartFromApp`, `ApartFromDiag`: closed type-family apartness predicates.
- `StructEqRed`, `ReflEqRed`: closed type-family reduction semantics for `(==)`
  (`main.tex:387-390`) and `(===)` (`main.tex:400-402`).
- `eqRefl`, `sEqRefl`: reflexive boolean equality and its demoted singleton operator `(%===)`
  constructed soundly from `CompleteTestEquality` (`main.tex:410-430`).
- `Equality`, `fromFalseEq`, `SEqual`, `nestNonEqual`: the unified equality witness packing
  positive and negative evidence across all three equalities (`main.tex:1041-1103`).

## Main results

- `reflEqRed_var_self` and `not_structEqRed_var_self`: `(===)` reduces `x === x` on opaque
  variables while `(==)` is stuck (`main.tex:374-405`).
- `structEqRed_app_con_eq` and `not_reflEqRed_app_vars`: `(==)` decomposes compound applications
  while `(===)` is stuck on distinct variable arguments (`main.tex:392, 1100-1102`).
- `ground_three_equalities_coincide`: on ground type expressions, `=`, `StructEqRed`, and
  `ReflEqRed` coincide extensionally (`main.tex:1037`).
- `exists_incomplete_testEquality_snat`: demonstrates why completeness of `TestEquality` is
  necessary for soundness of the `Nothing -> SFalse` branch (`main.tex:428-430`).
- `nestNonEqual`: sound construction of negative `Equality` evidence from `eqStruct a b = false`
  without `unsafeCoerce` (`main.tex:1097-1102`).
-/

public section

namespace Papers.arxiv_2103_11751

universe u v

/-! ### Closed Type Family Semantics of `(==)` vs `(===)` (`main.tex:384-406, 1030-1039, 1100`) -/

/-- Syntactic type-level expressions with opaque variables, concrete constructors, and
binary type application, modeling GHC type terms for closed type-family reduction. -/
inductive TyExpr (α : Type u) : Type u where
  /-- An opaque type variable `x`. -/
  | var (x : α) : TyExpr α
  /-- A concrete type constructor `c`. -/
  | con (c : α) : TyExpr α
  /-- A compound type application `f a`. -/
  | app (f a : TyExpr α) : TyExpr α
  deriving DecidableEq, Repr

/-- Apply a type-variable substitution `σ` throughout a `TyExpr`. -/
@[expose] def TyExpr.subst {α : Type u} (σ : α → TyExpr α) : TyExpr α → TyExpr α
  | .var x => σ x
  | .con c => .con c
  | .app f a => .app (f.subst σ) (a.subst σ)

/-- Predicate indicating that a `TyExpr` contains no opaque type variables. -/
@[expose] def TyExpr.isGround {α : Type u} : TyExpr α → Bool
  | .var _ => false
  | .con _ => true
  | .app f a => f.isGround && a.isGround

/-- Ground expressions are invariant under every substitution. -/
theorem TyExpr.subst_eq_self_of_isGround {α : Type u} {t : TyExpr α}
    (ht : t.isGround = true) (σ : α → TyExpr α) : t.subst σ = t := by
  induction t with
  | var _ => simp [TyExpr.isGround] at ht
  | con _ => rfl
  | app f a ihf iha =>
    simp only [TyExpr.isGround, Bool.and_eq_true] at ht
    simp only [TyExpr.subst, ihf ht.1, iha ht.2]

/-- Substitution by `.var` is the identity on `TyExpr`. -/
@[simp]
theorem TyExpr.subst_var {α : Type u} (t : TyExpr α) : t.subst TyExpr.var = t := by
  induction t with
  | var _ => rfl
  | con _ => rfl
  | app f a ihf iha => simp [TyExpr.subst, ihf, iha]

/-- `t` is apart from the application pattern `f a`: no substitution turns `t` into an
application `app _ _`. -/
def ApartFromApp {α : Type u} (t : TyExpr α) : Prop :=
  ∀ (σ : α → TyExpr α) (f a : TyExpr α), t.subst σ ≠ .app f a

/-- `t₁` and `t₂` are apart from the diagonal pattern `(a, a)`: no substitution unifies them. -/
def ApartFromDiag {α : Type u} (t₁ t₂ : TyExpr α) : Prop :=
  ∀ (σ : α → TyExpr α), t₁.subst σ ≠ t₂.subst σ

/-- Unfolding characterization of `ApartFromDiag`. -/
theorem apartFromDiag_iff {α : Type u} (t₁ t₂ : TyExpr α) :
    ApartFromDiag t₁ t₂ ↔ ∀ σ : α → TyExpr α, t₁.subst σ ≠ t₂.subst σ :=
  Iff.rfl

/-- Concrete constructors are apart from applications. -/
theorem apartFromApp_con {α : Type u} (c : α) : ApartFromApp (.con c) := by
  intro σ f a h
  cases h

/-- Opaque variables are not apart from applications (they can be instantiated to `app`). -/
theorem not_apartFromApp_var {α : Type u} (x : α) : ¬ ApartFromApp (.var x) := by
  intro h
  exact h (fun _ ↦ .app (.con x) (.con x)) (.con x) (.con x) rfl

/-- Applications are not apart from applications. -/
theorem not_apartFromApp_app {α : Type u} (f a : TyExpr α) : ¬ ApartFromApp (.app f a) := by
  intro h
  exact h TyExpr.var f a (by simp)

/-- `ApartFromApp t` holds iff `t` is a constructor `.con c`. -/
theorem apartFromApp_iff_exists_con {α : Type u} (t : TyExpr α) :
    ApartFromApp t ↔ ∃ c : α, t = .con c := by
  cases t with
  | var x =>
    constructor
    · intro h; exact False.elim (not_apartFromApp_var x h)
    · rintro ⟨c, hc⟩; cases hc
  | con c =>
    exact ⟨fun _ ↦ ⟨c, rfl⟩, fun _ ↦ apartFromApp_con c⟩
  | app f a =>
    constructor
    · intro h; exact False.elim (not_apartFromApp_app f a h)
    · rintro ⟨c, hc⟩; cases hc

/-- `ApartFromDiag` is symmetric. -/
theorem apartFromDiag_symm {α : Type u} {t₁ t₂ : TyExpr α}
    (h : ApartFromDiag t₁ t₂) : ApartFromDiag t₂ t₁ :=
  fun σ hEq ↦ h σ hEq.symm

/-- Any two expressions apart from the diagonal are syntactically distinct. -/
theorem ne_of_apartFromDiag {α : Type u} {t₁ t₂ : TyExpr α}
    (h : ApartFromDiag t₁ t₂) : t₁ ≠ t₂ := by
  intro hEq
  subst hEq
  exact h TyExpr.var rfl

/-- Distinct ground expressions are apart from the diagonal. -/
theorem apartFromDiag_of_isGround_ne {α : Type u} {t₁ t₂ : TyExpr α}
    (h₁ : t₁.isGround = true) (h₂ : t₂.isGround = true) (hne : t₁ ≠ t₂) :
    ApartFromDiag t₁ t₂ := by
  intro σ hEq
  rw [TyExpr.subst_eq_self_of_isGround h₁, TyExpr.subst_eq_self_of_isGround h₂] at hEq
  exact hne hEq

/-- Closed type-family reduction for `Data.Type.Equality.(==)` (`main.tex:387-390`):
1. `f a == g b = (f == g) && (a == b)`
2. `a == a = true` (when `a` is apart from clause 1)
3. `_ == _ = false` (when apart from clauses 1 and 2). -/
inductive StructEqRed {α : Type u} : TyExpr α → TyExpr α → Bool → Prop where
  /-- Clause 1: structural congruence on applications. -/
  | app {f g a b : TyExpr α} {bf ba : Bool} :
      StructEqRed f g bf → StructEqRed a b ba → StructEqRed (.app f a) (.app g b) (bf && ba)
  /-- Clause 2: reflexivity once apart from clause 1 (`app`). -/
  | refl {t : TyExpr α} : ApartFromApp t → StructEqRed t t true
  /-- Clause 3: fallback to `false` once apart from clauses 1 and 2. -/
  | neq {t₁ t₂ : TyExpr α} :
      (ApartFromApp t₁ ∨ ApartFromApp t₂) → ApartFromDiag t₁ t₂ → StructEqRed t₁ t₂ false

/-- Closed type-family reduction for reflexive-only `(===)` (`main.tex:400-402`):
1. `a === a = true`
2. `_ === _ = false` (when apart from clause 1). -/
inductive ReflEqRed {α : Type u} : TyExpr α → TyExpr α → Bool → Prop where
  /-- Clause 1: unconditional reflexivity, firing even on opaque variables. -/
  | refl (t : TyExpr α) : ReflEqRed t t true
  /-- Clause 2: fallback to `false` when apart from the diagonal. -/
  | neq {t₁ t₂ : TyExpr α} : ApartFromDiag t₁ t₂ → ReflEqRed t₁ t₂ false

/-- `(===)` reduces `x === x` to `true` even for an opaque variable `x` (`main.tex:400-405`). -/
theorem reflEqRed_var_self {α : Type u} (x : α) :
    ReflEqRed (.var x) (.var x) true :=
  .refl (.var x)

/-- `(==)` is stuck on `x == x` for any opaque variable `x` (`main.tex:374-396`): neither `true`
nor `false` is derivable because `.var x` is not apart from clause 1 `app _ _`. -/
theorem not_structEqRed_var_self {α : Type u} (x : α) (b : Bool) :
    ¬ StructEqRed (.var x) (.var x) b := by
  intro h
  cases h with
  | refl hApart => exact not_apartFromApp_var x hApart
  | neq hApart _ =>
    rcases hApart with hA | hA
    · exact not_apartFromApp_var x hA
    · exact not_apartFromApp_var x hA

/-- `(==)` reduces compound applications `c p == c q` structurally to the result of `p == q`
(`main.tex:392, 1101`). -/
theorem structEqRed_app_con {α : Type u} (c : α) {p q : TyExpr α} {b : Bool}
    (hpq : StructEqRed p q b) :
    StructEqRed (.app (.con c) p) (.app (.con c) q) b := by
  have hc : StructEqRed (.con c) (.con c) true := .refl (apartFromApp_con c)
  have h := StructEqRed.app hc hpq
  simpa using h

/-- `(===)` is stuck on compound applications `c x === c y` with distinct opaque variables `x ≠ y`
(`main.tex:1100`): the unifying substitution `σ _ = .con c` prevents clause 2 from firing. -/
theorem not_reflEqRed_app_vars {α : Type u} {c x y : α} (hxy : x ≠ y) (b : Bool) :
    ¬ ReflEqRed (.app (.con c) (.var x)) (.app (.con c) (.var y)) b := by
  intro h
  cases h with
  | refl => exact hxy rfl
  | neq hApart =>
    exact hApart (fun _ ↦ .con c) rfl

/-- Soundness of `StructEqRed`: `true` implies equality and `false` implies diagonal apartness. -/
theorem structEqRed_sound {α : Type u} {t₁ t₂ : TyExpr α} {b : Bool}
    (h : StructEqRed t₁ t₂ b) :
    (b = true → t₁ = t₂) ∧ (b = false → ApartFromDiag t₁ t₂) := by
  induction h with
  | app hf ha ihf iha =>
    rename_i f g a b bf ba
    constructor
    · intro htrue
      simp only [Bool.and_eq_true] at htrue
      rw [ihf.1 htrue.1, iha.1 htrue.2]
    · intro hfalse σ heq
      simp only [TyExpr.subst, TyExpr.app.injEq] at heq
      simp only [Bool.and_eq_false_iff] at hfalse
      rcases hfalse with hbf | hba
      · exact ihf.2 hbf σ heq.1
      · exact iha.2 hba σ heq.2
  | refl _ =>
    exact ⟨fun _ ↦ rfl, fun h ↦ (by cases h)⟩
  | neq _ hApart =>
    exact ⟨fun h ↦ (by cases h), fun _ ↦ hApart⟩

/-- Soundness of `ReflEqRed`: `true` implies equality and `false` implies diagonal apartness. -/
theorem reflEqRed_sound {α : Type u} {t₁ t₂ : TyExpr α} {b : Bool}
    (h : ReflEqRed t₁ t₂ b) :
    (b = true → t₁ = t₂) ∧ (b = false → ApartFromDiag t₁ t₂) := by
  cases h with
  | refl => exact ⟨fun _ ↦ rfl, fun h ↦ (by cases h)⟩
  | neq hApart => exact ⟨fun h ↦ (by cases h), fun _ ↦ hApart⟩

/-- Completeness of `StructEqRed` on ground type expressions. -/
theorem structEqRed_ground_complete {α : Type u} [DecidableEq α] {t₁ t₂ : TyExpr α}
    (h₁ : t₁.isGround = true) (h₂ : t₂.isGround = true) :
    StructEqRed t₁ t₂ (decide (t₁ = t₂)) := by
  induction t₁ generalizing t₂ with
  | var _ => simp [TyExpr.isGround] at h₁
  | con c₁ =>
    cases t₂ with
    | var _ => simp [TyExpr.isGround] at h₂
    | con c₂ =>
      by_cases hEq : c₁ = c₂
      · subst hEq
        simpa using StructEqRed.refl (apartFromApp_con c₁)
      · have hne : (TyExpr.con c₁ : TyExpr α) ≠ .con c₂ := fun h ↦ hEq (TyExpr.con.inj h)
        have hdec : decide ((TyExpr.con c₁ : TyExpr α) = .con c₂) = false :=
          decide_eq_false hne
        rw [hdec]
        exact .neq (Or.inl (apartFromApp_con c₁)) (apartFromDiag_of_isGround_ne h₁ h₂ hne)
    | app f₂ a₂ =>
      have hne : (TyExpr.con c₁ : TyExpr α) ≠ .app f₂ a₂ := fun h ↦ by cases h
      rw [decide_eq_false hne]
      exact .neq (Or.inl (apartFromApp_con c₁)) (apartFromDiag_of_isGround_ne h₁ h₂ hne)
  | app f₁ a₁ ihf iha =>
    simp only [TyExpr.isGround, Bool.and_eq_true] at h₁
    cases t₂ with
    | var _ => simp [TyExpr.isGround] at h₂
    | con c₂ =>
      have hne : (TyExpr.app f₁ a₁ : TyExpr α) ≠ .con c₂ := fun h ↦ by cases h
      rw [decide_eq_false hne]
      exact .neq (Or.inr (apartFromApp_con c₂))
        (apartFromDiag_of_isGround_ne (by simp [TyExpr.isGround, h₁.1, h₁.2]) h₂ hne)
    | app f₂ a₂ =>
      simp only [TyExpr.isGround, Bool.and_eq_true] at h₂
      have hf := ihf h₁.1 h₂.1
      have ha := iha h₁.2 h₂.2
      have hbool :
          (decide (f₁ = f₂) && decide (a₁ = a₂)) =
            decide (TyExpr.app f₁ a₁ = TyExpr.app f₂ a₂) := by
        by_cases hfe : f₁ = f₂ <;> by_cases hae : a₁ = a₂ <;> simp [hfe, hae]
      rw [← hbool]
      exact .app hf ha

/-- Completeness of `ReflEqRed` on ground type expressions. -/
theorem reflEqRed_ground_complete {α : Type u} [DecidableEq α] {t₁ t₂ : TyExpr α}
    (h₁ : t₁.isGround = true) (h₂ : t₂.isGround = true) :
    ReflEqRed t₁ t₂ (decide (t₁ = t₂)) := by
  by_cases hEq : t₁ = t₂
  · subst hEq
    simpa using ReflEqRed.refl t₁
  · rw [decide_eq_false hEq]
    exact .neq (apartFromDiag_of_isGround_ne h₁ h₂ hEq)

/-- Extensional coincidence of all three equalities (`=`, `==`, `===`) on ground type expressions
(`main.tex:1037`). -/
theorem ground_three_equalities_coincide {α : Type u} {t₁ t₂ : TyExpr α}
    (h₁ : t₁.isGround = true) (h₂ : t₂.isGround = true) :
    (t₁ = t₂ ↔ StructEqRed t₁ t₂ true) ∧ (t₁ = t₂ ↔ ReflEqRed t₁ t₂ true) := by
  classical
  constructor
  · constructor
    · intro hEq
      have h := structEqRed_ground_complete h₁ h₂
      simpa [hEq] using h
    · intro h
      exact (structEqRed_sound h).1 rfl
  · constructor
    · intro hEq
      subst hEq
      exact .refl t₁
    · intro h
      exact (reflEqRed_sound h).1 rfl

/-! ### Reflexive Equality `(%===)` and Completeness of `TestEquality` (`main.tex:410-432`) -/

/-- Decidable reflexive boolean equality modeling `(===)` on a decidable type. -/
@[expose] def eqRefl {k : Type u} [DecidableEq k] (a b : k) : Bool :=
  decide (a = b)

/-- Characterization of `eqRefl a b = true`. -/
@[simp]
theorem eqRefl_eq_true {k : Type u} [DecidableEq k] (a b : k) :
    eqRefl a b = true ↔ a = b := by
  simp [eqRefl]

/-- Characterization of `eqRefl a b = false`. -/
@[simp]
theorem eqRefl_eq_false {k : Type u} [DecidableEq k] (a b : k) :
    eqRefl a b = false ↔ a ≠ b := by
  simp [eqRefl]

/-- Reflexivity of `eqRefl`. -/
@[simp]
theorem eqRefl_self {k : Type u} [DecidableEq k] (a : k) : eqRefl a a = true := by
  simp [eqRefl]

/-- Constructive singletonized `(%===)` built from a complete `TestEquality` instance without
`unsafeCoerce`, formalizing Ishii's soundness remark (`main.tex:410-430`). -/
def sEqRefl {k : Type u} [DecidableEq k] {f : k → Type v} [CompleteTestEquality f]
    {a b : k} (x : f a) (y : f b) : SBool (eqRefl a b) := by
  cases h : TestEquality.testEquality x y with
  | some w =>
    cases w
    exact (eqRefl_self a).symm ▸ SBool.sTrue
  | none =>
    have hne : a ≠ b := CompleteTestEquality.ne_of_testEquality_none x y h
    have hf : eqRefl a b = false := (eqRefl_eq_false a b).2 hne
    exact hf.symm ▸ SBool.sFalse

/-- Demoting `sEqRefl x y` equals `eqRefl a b`. -/
theorem demote_sEqRefl {k : Type u} [DecidableEq k] {f : k → Type v} [CompleteTestEquality f]
    {a b : k} (x : f a) (y : f b) :
    (sEqRefl x y).demote = eqRefl a b :=
  SBool.demote_eq _

/-- Necessity of completeness for `TestEquality` (`main.tex:429`): there exists a valid
`TestEquality SNat` implementation that returns `none` on equal inputs `(0, 0)`, showing that
casting `Nothing` to `SFalse` is unsound unless `TestEquality` is complete. -/
theorem exists_incomplete_testEquality_snat :
    ∃ inst : TestEquality SNat,
      inst.testEquality SNat.sZero SNat.sZero = none ∧ eqRefl (0 : ℕ) 0 = true :=
  ⟨⟨fun _ _ ↦ none⟩, rfl, rfl⟩

/-! ### Unified `Equality`, `fromFalseEq`, `SEqual`, and `nestNonEqual` (`main.tex:1041-1103`) -/

/-- Unified positive/negative equality witness packing built-in equality `a = b`, structural
equality `eqStruct`, and reflexive equality `eqRefl` in both directions
(`data Equality a b` in `main.tex:1041-1048`). -/
inductive Equality {k : Type u} (eqStruct eqRefl : k → k → Bool) (a b : k) : Type u where
  /-- Positive witness certifying equality and both symmetric boolean predicates equal to `true`. -/
  | equal (heq : a = b)
      (hsab : eqStruct a b = true) (hsba : eqStruct b a = true)
      (hrab : eqRefl a b = true) (hrba : eqRefl b a = true) :
      Equality eqStruct eqRefl a b
  /-- Negative witness certifying both symmetric boolean predicates equal to `false`. -/
  | nonEqual
      (hrab : eqRefl a b = false) (hrba : eqRefl b a = false)
      (hsab : eqStruct a b = false) (hsba : eqStruct b a = false) :
      Equality eqStruct eqRefl a b

/-- Constructive refutation of `EqWitness a b` from `eqRefl a b = false` whenever `eqRefl` is
reflexive (`fromFalseEq` in `main.tex:1059-1061`). -/
def fromFalseEq {k : Type u} {eqRefl : k → k → Bool} (hrefl : ∀ x : k, eqRefl x x = true)
    {a b : k} (hfalse : eqRefl a b = false) (w : EqWitness a b) : Empty := by
  cases w
  have htrue := hrefl a
  rw [hfalse] at htrue
  cases htrue

/-- A negative `Equality` witness implies `a ≠ b` whenever `eqRefl` is reflexive. -/
theorem ne_of_eqRefl_false {k : Type u} {eqRefl : k → k → Bool}
    (hrefl : ∀ x : k, eqRefl x x = true) {a b : k} (hfalse : eqRefl a b = false) :
    a ≠ b :=
  fun hEq ↦ (fromFalseEq hrefl hfalse (hEq ▸ EqWitness.refl)).elim

/-- Typeclass providing unified singleton equality testing `(%~)` (`SEqual` in `main.tex:1065-1067`)
for a kind equipped with both structural `(==)` and reflexive `(===)` boolean equalities. -/
class SEqual (k : Type u) [HasSing k] where
  /-- Structural boolean equality `(==)` on `k`. -/
  eqStruct : k → k → Bool
  /-- Reflexive boolean equality `(===)` on `k`. -/
  eqRefl : k → k → Bool
  /-- Extensional agreement of `eqStruct` with propositional equality. -/
  eqStruct_iff : ∀ a b : k, eqStruct a b = true ↔ a = b
  /-- Extensional agreement of `eqRefl` with propositional equality. -/
  eqRefl_iff : ∀ a b : k, eqRefl a b = true ↔ a = b
  /-- Decision procedure returning a unified `Equality` witness (`%~` in `main.tex:1066`). -/
  sEq : ∀ {a b : k}, HasSing.Sing a → HasSing.Sing b → Equality eqStruct eqRefl a b

/-- Sound, `unsafeCoerce`-free construction of `nestNonEqual` (`main.tex:1097-1102`): whenever
`eqStruct` and `eqRefl` coincide extensionally with `=`, `eqStruct a b = false` yields a full
`Equality.nonEqual` witness. -/
def nestNonEqual {k : Type u} {eqStruct eqRefl : k → k → Bool}
    (hs : ∀ x y : k, eqStruct x y = true ↔ x = y)
    (hr : ∀ x y : k, eqRefl x y = true ↔ x = y)
    {a b : k} (hfalse : eqStruct a b = false) :
    Equality eqStruct eqRefl a b := by
  have hne : a ≠ b := by
    intro hEq
    have ht := (hs a b).2 hEq
    rw [hfalse] at ht
    cases ht
  have hne' : b ≠ a := hne.symm
  have hsba : eqStruct b a = false := by
    cases h : eqStruct b a with
    | false => rfl
    | true => exact False.elim (hne' ((hs b a).1 h))
  have hrab : eqRefl a b = false := by
    cases h : eqRefl a b with
    | false => rfl
    | true => exact False.elim (hne ((hr a b).1 h))
  have hrba : eqRefl b a = false := by
    cases h : eqRefl b a with
    | false => rfl
    | true => exact False.elim (hne' ((hr b a).1 h))
  exact .nonEqual hrab hrba hfalse hsba

/-- Derive an `SEqual k` instance from any `CompleteTestEquality (HasSing.Sing (k := k))`
instance (`main.tex:1074`). -/
@[instance_reducible]
def sEqualOfCompleteTestEquality (k : Type u) [HasSing k] [DecidableEq k]
    (hct : CompleteTestEquality (HasSing.Sing (k := k))) : SEqual k where
  eqStruct := eqRefl
  eqRefl := eqRefl
  eqStruct_iff := eqRefl_eq_true
  eqRefl_iff := eqRefl_eq_true
  sEq {a b} sa sb := by
    cases h : hct.testEquality sa sb with
    | some w =>
      cases w
      exact .equal rfl (eqRefl_self a) (eqRefl_self a) (eqRefl_self a) (eqRefl_self a)
    | none =>
      have hne : a ≠ b := hct.ne_of_testEquality_none sa sb h
      have hfab : eqRefl a b = false := (eqRefl_eq_false a b).2 hne
      have hfba : eqRefl b a = false := (eqRefl_eq_false b a).2 hne.symm
      exact .nonEqual hfab hfba hfab hfba

instance instSEqualNat : SEqual ℕ :=
  sEqualOfCompleteTestEquality ℕ instCompleteTestEqualitySNat

instance instSEqualBool : SEqual Bool :=
  sEqualOfCompleteTestEquality Bool instCompleteTestEqualitySBool

end Papers.arxiv_2103_11751
