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

public import Mathlib.Data.Int.Notation
public import Papers.arxiv_2103_11751.ExtensibleRecords

/-!
# Dependently-Typed Static and Dynamic Plugin System

Formalizes Section 4 of Hiromi Ishii, *"Functional Pearl: Witness Me -- Constructive Arguments
Must Be Guided with Concrete Witness"* (`arXiv:2103.11751`, `main.tex:734-1170`).

## Main definitions

- `Plugin`, `StoreKey`, `SPlugin`, `SStoreKey`: plugin identifiers, store keys, and their
  inductive singleton families (`main.tex:775-777`).
- `instSEqualPlugin`, `instSEqualStoreKey`: unified `SEqual` instances, using verified
  `nestNonEqual` on compound `pStore` constructors without `unsafeCoerce` (`main.tex:1078-1102`).
- `All`, `GreetEnv`, `makeGreet`, `PStoreType`, `POutput`, `StoreVal`, `StoreEntry`, `Store`,
  `Outputs`, `IsPlugin`, `RunsOn`, `Greetable`, `processStore`: the static plugin architecture
  and the `Doubler` and `Greeter` implementations (`main.tex:742-866`).
- `SomeRec`, `DynamicPlugin`, `PluginsOn`, `toSomeDyns`, `processStoreDynamic`: runtime
  constraint deferral and dynamic plugin execution (`main.tex:908-975, 1118-1146`).

## Main results

- `doubler_runnable_iff` and `greeter_always_runnable`: exact static runnability conditions.
- `greeter_fallback_pStore`, `greeter_fallback_name`, and `greeter_fallback_default`:
  verification of the three-tier fallback specification of `Greeter` (`main.tex:868-872`).
- `toSomeDyns_isOk_iff` and `processStoreDynamic_isOk_iff`: soundness and completeness of
  dynamic constraint resolution.
- `processStoreDynamic_coherent_of_nodup`: static--dynamic coherence under `keys.Nodup`
  (any statically valid plugin execution agrees with dynamic execution).
- `repl_static_doubler_greeter`, `repl_static_doubler_missing_intStore`,
  `repl_static_greeter_custom_env`, `repl_dynamic_doubler_greeter`, and
  `repl_dynamic_doubler_missing_intStore`: exact verification of all Section 4 REPL examples
  (`main.tex:880-900, 1151-1164`).
- `plugin_system_nonvacuous`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2103_11751

universe u v w

/-! ### `Plugin`, `StoreKey`, Singletons, and `SEqual` (`main.tex:775-777, 1078-1102`) -/

/-- Available plugins in the case study (`data Plugin = Doubler | Greeter`, `main.tex:775`). -/
inductive Plugin : Type where
  /-- Plugin doubling the `IntStore` field. -/
  | doubler : Plugin
  /-- Plugin producing a greeting with three-tier store-key fallback. -/
  | greeter : Plugin
  deriving DecidableEq, Repr

/-- Store keys (`data StoreKey = IntStore | Name | PStore Plugin`, `main.tex:776-777`). -/
inductive StoreKey : Type where
  /-- Integer payload key. -/
  | intStore : StoreKey
  /-- Name string payload key. -/
  | name : StoreKey
  /-- Plugin-specific configuration key. -/
  | pStore (p : Plugin) : StoreKey
  deriving DecidableEq, Repr

/-- Singleton type family for `Plugin`. -/
inductive SPlugin : Plugin → Type where
  /-- Singleton for `Plugin.doubler`. -/
  | sDoubler : SPlugin .doubler
  /-- Singleton for `Plugin.greeter`. -/
  | sGreeter : SPlugin .greeter
  deriving DecidableEq, Repr

/-- Demote `SPlugin p` to `Plugin`. -/
@[expose] def SPlugin.demote : ∀ {p : Plugin}, SPlugin p → Plugin
  | _, .sDoubler => .doubler
  | _, .sGreeter => .greeter

/-- Promote `p : Plugin` to `SPlugin p`. -/
@[expose] def SPlugin.ofPlugin : (p : Plugin) → SPlugin p
  | .doubler => .sDoubler
  | .greeter => .sGreeter

/-- Demoting `SPlugin p` recovers `p`. -/
@[simp]
theorem SPlugin.demote_eq {p : Plugin} (s : SPlugin p) : s.demote = p := by
  cases s <;> rfl

/-- `SPlugin p` is a subsingleton. -/
theorem SPlugin.subsingleton (p : Plugin) : Subsingleton (SPlugin p) :=
  ⟨fun x y ↦ by cases x <;> cases y <;> rfl⟩

instance instHasSingPlugin : HasSing Plugin where
  Sing := SPlugin
  demote := SPlugin.demote
  demote_eq := SPlugin.demote_eq
  subsingleton_sing := SPlugin.subsingleton
  promote p := ⟨p, SPlugin.ofPlugin p⟩
  promote_val _ := rfl

instance instKnownPlugin (p : Plugin) : Known p where
  sing := SPlugin.ofPlugin p

/-- Singleton type family for `StoreKey`. -/
inductive SStoreKey : StoreKey → Type where
  /-- Singleton for `StoreKey.intStore`. -/
  | sIntStore : SStoreKey .intStore
  /-- Singleton for `StoreKey.name`. -/
  | sName : SStoreKey .name
  /-- Singleton for `StoreKey.pStore p`. -/
  | sPStore {p : Plugin} : SPlugin p → SStoreKey (.pStore p)
  deriving DecidableEq, Repr

/-- Demote `SStoreKey k` to `StoreKey`. -/
@[expose] def SStoreKey.demote : ∀ {k : StoreKey}, SStoreKey k → StoreKey
  | _, .sIntStore => .intStore
  | _, .sName => .name
  | _, .sPStore sp => .pStore sp.demote

/-- Promote `k : StoreKey` to `SStoreKey k`. -/
@[expose] def SStoreKey.ofStoreKey : (k : StoreKey) → SStoreKey k
  | .intStore => .sIntStore
  | .name => .sName
  | .pStore p => .sPStore (SPlugin.ofPlugin p)

/-- Demoting `SStoreKey k` recovers `k`. -/
@[simp]
theorem SStoreKey.demote_eq {k : StoreKey} (s : SStoreKey k) : s.demote = k := by
  cases s with
  | sIntStore => rfl
  | sName => rfl
  | sPStore sp => simp [SStoreKey.demote, SPlugin.demote_eq]

/-- `SStoreKey k` is a subsingleton. -/
theorem SStoreKey.subsingleton (k : StoreKey) : Subsingleton (SStoreKey k) := by
  constructor
  intro x y
  cases x with
  | sIntStore => cases y; rfl
  | sName => cases y; rfl
  | sPStore sp₁ =>
    cases y with
    | sPStore sp₂ => exact congrArg SStoreKey.sPStore ((SPlugin.subsingleton _).elim sp₁ sp₂)

instance instHasSingStoreKey : HasSing StoreKey where
  Sing := SStoreKey
  demote := SStoreKey.demote
  demote_eq := SStoreKey.demote_eq
  subsingleton_sing := SStoreKey.subsingleton
  promote k := ⟨k, SStoreKey.ofStoreKey k⟩
  promote_val _ := rfl

instance instKnownStoreKey (k : StoreKey) : Known k where
  sing := SStoreKey.ofStoreKey k

/-- Structural boolean equality `(==)` on `Plugin`. -/
@[expose] def pluginStructEq : Plugin → Plugin → Bool
  | .doubler, .doubler => true
  | .greeter, .greeter => true
  | _, _ => false

/-- `pluginStructEq p q = true` iff `p = q`. -/
theorem pluginStructEq_iff (p q : Plugin) : pluginStructEq p q = true ↔ p = q := by
  cases p <;> cases q <;> decide

/-- `SEqual Plugin` matching `main.tex:1078-1083` directly by pattern matching. -/
instance instSEqualPlugin : SEqual Plugin where
  eqStruct := pluginStructEq
  eqRefl := eqRefl
  eqStruct_iff := pluginStructEq_iff
  eqRefl_iff := eqRefl_eq_true
  sEq sa sb :=
    match sa, sb with
    | .sDoubler, .sDoubler => .equal rfl rfl rfl rfl rfl
    | .sDoubler, .sGreeter => .nonEqual rfl rfl rfl rfl
    | .sGreeter, .sGreeter => .equal rfl rfl rfl rfl rfl
    | .sGreeter, .sDoubler => .nonEqual rfl rfl rfl rfl

/-- Structural boolean equality `(==)` on `StoreKey`, recursing into `pStore` arguments
(mirroring GHC's `f a == g b = (f == g) && (a == b)` at `main.tex:388, 1101`). -/
@[expose] def storeKeyStructEq : StoreKey → StoreKey → Bool
  | .intStore, .intStore => true
  | .name, .name => true
  | .pStore p, .pStore q => pluginStructEq p q
  | _, _ => false

/-- `storeKeyStructEq a b = true` iff `a = b`. -/
theorem storeKeyStructEq_iff (a b : StoreKey) : storeKeyStructEq a b = true ↔ a = b := by
  cases a with
  | intStore => cases b <;> simp [storeKeyStructEq]
  | name => cases b <;> simp [storeKeyStructEq]
  | pStore p =>
    cases b with
    | intStore => simp [storeKeyStructEq]
    | name => simp [storeKeyStructEq]
    | pStore q =>
      simp only [storeKeyStructEq, StoreKey.pStore.injEq]
      exact pluginStructEq_iff p q

/-- `SEqual StoreKey` matching `main.tex:1086-1099`: delegates the compound `sPStore p, sPStore q`
non-equal branch to the verified `nestNonEqual` combinator without `unsafeCoerce`. -/
instance instSEqualStoreKey : SEqual StoreKey where
  eqStruct := storeKeyStructEq
  eqRefl := eqRefl
  eqStruct_iff := storeKeyStructEq_iff
  eqRefl_iff := eqRefl_eq_true
  sEq sa sb :=
    match sa, sb with
    | .sIntStore, .sIntStore => .equal rfl rfl rfl (eqRefl_self _) (eqRefl_self _)
    | .sIntStore, .sName => nestNonEqual storeKeyStructEq_iff eqRefl_eq_true rfl
    | .sIntStore, .sPStore _ => nestNonEqual storeKeyStructEq_iff eqRefl_eq_true rfl
    | .sName, .sIntStore => nestNonEqual storeKeyStructEq_iff eqRefl_eq_true rfl
    | .sName, .sName => .equal rfl rfl rfl (eqRefl_self _) (eqRefl_self _)
    | .sName, .sPStore _ => nestNonEqual storeKeyStructEq_iff eqRefl_eq_true rfl
    | .sPStore _, .sIntStore => nestNonEqual storeKeyStructEq_iff eqRefl_eq_true rfl
    | .sPStore _, .sName => nestNonEqual storeKeyStructEq_iff eqRefl_eq_true rfl
    | .sPStore sp, .sPStore sq =>
      match SEqual.sEq (k := Plugin) sp sq with
      | .equal heq hsab hsba _ _ => by
        subst heq
        exact .equal rfl hsab hsba (eqRefl_self _) (eqRefl_self _)
      | .nonEqual _ _ hsab _ =>
        nestNonEqual storeKeyStructEq_iff eqRefl_eq_true hsab

/-! ### Static Plugin Architecture (Listings 1–3, `main.tex:742-901`) -/

/-- Heterogeneous witness list asserting that a type-level constraint `C` holds for every element
of a list `xs` (`All` in `main.tex:744, 797, 914`). -/
inductive All {α : Type u} (C : α → Type v) : List α → Type (max u v) where
  /-- Empty witness list. -/
  | nil : All C []
  /-- Prepend a witness `C x` to `All C xs`. -/
  | cons {x : α} {xs : List α} : C x → All C xs → All C (x :: xs)

/-- `All C xs` is a subsingleton whenever `C x` is a subsingleton for every `x ∈ xs`. -/
theorem All.subsingleton {α : Type u} {C : α → Type v} {xs : List α}
    (hC : ∀ x ∈ xs, Subsingleton (C x)) : Subsingleton (All C xs) := by
  constructor
  intro a b
  induction a with
  | nil => cases b; rfl
  | cons cx cxs ih =>
    cases b with
    | cons cy cys =>
      have h1 : cx = cy := (hC _ List.mem_cons_self).elim cx cy
      have h2 : cxs = cys := ih (fun x hx ↦ hC x (List.mem_cons_of_mem _ hx)) cys
      rw [h1, h2]

/-- Greeting configuration stored under `PStore Greeter` (`GreetEnv` in `main.tex:845-847`). -/
@[ext]
structure GreetEnv : Type where
  /-- Name of the greeting recipient. -/
  greetTarget : String
  /-- Number of `"Hi, "` repetitions. -/
  greetTimes : ℤ
  /-- Name of the greeting sender. -/
  greetOwner : String
  deriving DecidableEq, Repr

/-- Repeat `"Hi, "` `n` times. -/
@[expose] def repeatHi : ℕ → String
  | 0 => ""
  | n + 1 => "Hi, " ++ repeatHi n

/-- Render a greeting message from a `GreetEnv` (`makeGreet` in `main.tex:842, 886, 900`). -/
@[expose] def makeGreet (env : GreetEnv) : String :=
  repeatHi env.greetTimes.toNat ++ env.greetTarget ++ ", from " ++ env.greetOwner ++ "!"

/-- Associated plugin-specific store payload (`PStoreType` in `main.tex:780, 815, 845`). -/
inductive PStoreType : Plugin → Type where
  /-- Store payload for `Doubler` (`DoubleStore`). -/
  | doubleStore : PStoreType .doubler
  /-- Store payload for `Greeter` (`GreetEnv`). -/
  | greetEnv (env : GreetEnv) : PStoreType .greeter
  deriving DecidableEq, Repr

/-- Associated plugin output type (`POutput` in `main.tex:781, 816, 848-849`). -/
inductive POutput : Plugin → Type where
  /-- Output of `Doubler` (`OutputA Int`). -/
  | outputA (val : ℤ) : POutput .doubler
  /-- Output of `Greeter` (`GreetOutput String`). -/
  | greetOutput (msg : String) : POutput .greeter
  deriving DecidableEq, Repr

/-- Value type associated with each `StoreKey` (`StoreVal` in `main.tex:791-794`). -/
abbrev StoreVal : StoreKey → Type
  | .intStore => ℤ
  | .name => String
  | .pStore p => PStoreType p

/-- Newtype wrapper for store fields (`StoreEntry` in `main.tex:786-787`). -/
@[ext]
structure StoreEntry (k : StoreKey) : Type where
  /-- The underlying stored value of type `StoreVal k`. -/
  storeEntry : StoreVal k

/-- Extensible input store (`type Store = Record StoreEntry`, `main.tex:788`). -/
abbrev Store (keys : List StoreKey) : Type :=
  Record StoreEntry keys

/-- Extensible output record (`type Outputs = Record POutput`, `main.tex:789`). -/
abbrev Outputs (ps : List Plugin) : Type :=
  Record POutput ps

/-- Singleton list of plugins (`type SPlugins ps = SList (ps :: [Plugin])`, `main.tex:743, 796`). -/
abbrev SPlugins (ps : List Plugin) : Type :=
  SList SPlugin ps

/-- Plugin interface with per-plugin runnability constraint and static execution
(`IsPlugin` in `main.tex:779-784`). -/
class IsPlugin (p : Plugin) : Type 1 where
  /-- Constraint witnessing that plugin `p` can run on a store with keys `keys`. -/
  Runnable : List StoreKey → Type
  /-- Execute plugin `p` on a store satisfying `Runnable keys`. -/
  process : ∀ {keys : List StoreKey}, Runnable keys → Store keys → POutput p

/-- Fallback constraint helper `Greetable_` (`main.tex:837-840`): vacuous (`PUnit`) when
`PStore Greeter` is found, otherwise requires `Known (findIndex .name keys)`. -/
@[expose] def GreetableAux (keys : List StoreKey) :
    Option (Index (.pStore .greeter) keys) → Type
  | some _ => PUnit
  | none => Known (findIndex .name keys)

/-- Fallback constraint `Greetable keys` for `Greeter` (`main.tex:831-835`). -/
structure Greetable (keys : List StoreKey) : Type where
  /-- Known singleton of `findIndex (.pStore .greeter) keys`. -/
  greeterIdx : Known (findIndex (.pStore .greeter) keys)
  /-- Fallback witness required only when `PStore Greeter` is absent. -/
  fallback : GreetableAux keys (findIndex (.pStore .greeter) keys)

/-- `Greetable keys` is always a subsingleton (all fields are singletons or `PUnit`). -/
theorem Greetable.subsingleton (keys : List StoreKey) : Subsingleton (Greetable keys) := by
  constructor
  rintro ⟨g₁, f₁⟩ ⟨g₂, f₂⟩
  have hg : g₁ = g₂ := by
    cases g₁ with
    | mk s₁ =>
      cases g₂ with
      | mk s₂ => exact congrArg Known.mk (sing_eq s₁ s₂)
  have hf : f₁ = f₂ := by
    revert f₁ f₂
    cases h : findIndex (.pStore .greeter) keys with
    | some _ =>
      intro f₁ f₂
      cases f₁; cases f₂; rfl
    | none =>
      intro f₁ f₂
      cases f₁ with
      | mk s₁ =>
        cases f₂ with
        | mk s₂ => exact congrArg Known.mk (sing_eq s₁ s₂)
  rw [hg, hf]

/-- Helper dispatching the tier-2 / tier-3 `Name` fallback for `Greeter`. -/
@[expose] def greeterNameAux {keys : List StoreKey} (store : Store keys) :
    (m : Option (Index StoreKey.name keys)) → SMaybe SIndex m → POutput .greeter
  | _, .sJust sidx =>
    let target : String := (give sidx.demote (getRecField (k := StoreKey.name) store)).storeEntry
    .greetOutput (makeGreet ⟨target, 1, "Greeter"⟩)
  | _, .sNothing =>
    .greetOutput "Hi, someone!"

/-- Helper dispatching the `Greeter` fallback logic on `findIndex (.pStore .greeter) keys`
and `findIndex .name keys` (`main.tex:850-862`, with the `.name` lookup corrected from the
printed `@'IntStore` typo on `main.tex:860`). -/
@[expose] def greeterProcessAux {keys : List StoreKey} (store : Store keys) :
    (m : Option (Index (StoreKey.pStore Plugin.greeter) keys)) →
    SMaybe SIndex m → GreetableAux keys m → POutput .greeter
  | _, .sJust sidx, _ =>
    match (give sidx.demote
      (getRecField (k := StoreKey.pStore Plugin.greeter) store)).storeEntry with
    | .greetEnv env => .greetOutput (makeGreet env)
  | _, .sNothing, fb =>
    greeterNameAux store (findIndex StoreKey.name keys) fb.sing

/-- `IsPlugin` implementation for `Doubler` (Listing 2, `main.tex:814-821`). -/
@[expose, instance_reducible] def doublerPlugin : IsPlugin .doubler where
  Runnable keys := Member StoreKey.intStore keys
  process {_keys} r store :=
    .outputA (2 * (give r.given (getRecField (k := StoreKey.intStore) store)).storeEntry)

/-- `IsPlugin` implementation for `Greeter` (Listing 3, `main.tex:843-863`). -/
@[expose, instance_reducible] def greeterPlugin : IsPlugin .greeter where
  Runnable keys := Greetable keys
  process {keys} r store :=
    greeterProcessAux store (findIndex (StoreKey.pStore Plugin.greeter) keys)
      r.greeterIdx.sing r.fallback

instance instIsPlugin : (p : Plugin) → IsPlugin p
  | .doubler => doublerPlugin
  | .greeter => greeterPlugin

/-- Flipped alias `RunsOn keys p := IsPlugin.Runnable p keys` (`main.tex:754-755`). -/
abbrev RunsOn (keys : List StoreKey) (p : Plugin) : Type :=
  IsPlugin.Runnable p keys

/-- Static plugin runner (`processStore` in `main.tex:797-801`). -/
@[expose] def processStore {keys : List StoreKey} :
    {ps : List Plugin} → All (RunsOn keys) ps → Store keys → SPlugins ps → Outputs ps
  | [], .nil, _, .sNil => .empty
  | _ :: _, .cons r rs, store, .sCons _ ps =>
    IsPlugin.process r store :< processStore rs store ps

/-! ### Runnability and `Greeter` Three-Tier Fallback Specification (`main.tex:825-872`) -/

/-- `Doubler` is runnable on `keys` if and only if `.intStore ∈ keys` (`main.tex:825-826`). -/
theorem doubler_runnable_iff (keys : List StoreKey) :
    Nonempty (RunsOn keys .doubler) ↔ .intStore ∈ keys := by
  constructor
  · rintro ⟨⟨idx⟩⟩
    exact idx.toMem
  · intro hmem
    rcases (Index.nonempty_iff_mem).2 hmem with ⟨idx⟩
    exact ⟨⟨idx⟩⟩

/-- Canonical `Greetable keys` witness built via `sFindIndex` (always exists for any `keys`). -/
@[expose] def mkGreetableAux (keys : List StoreKey)
    [Known keys] :
    (m : Option (Index (.pStore .greeter) keys)) → SMaybe SIndex m → GreetableAux keys m
  | _, .sJust _ => PUnit.unit
  | _, .sNothing => ⟨sFindIndex SStoreKey.sName (Known.sing (a := keys))⟩

/-- `Greeter` is runnable on every store key list `keys`. -/
theorem greeter_always_runnable (keys : List StoreKey) :
    Nonempty (RunsOn keys .greeter) := by
  have hs := sFindIndex (SStoreKey.sPStore SPlugin.sGreeter) (Known.sing (a := keys))
  exact ⟨⟨⟨hs⟩, mkGreetableAux keys (findIndex (.pStore .greeter) keys) hs⟩⟩

/-- `Doubler` doubles the integer stored at its membership witness (`main.tex:819-820`). -/
theorem doubler_spec {keys : List StoreKey} (r : RunsOn keys .doubler) (store : Store keys) :
    IsPlugin.process (p := .doubler) r store =
      .outputA (2 * (walkIndex r.given store).storeEntry) :=
  rfl

private theorem greeterProcessAux_some {keys : List StoreKey} (store : Store keys)
    {m : Option (Index (StoreKey.pStore Plugin.greeter) keys)}
    {idx : Index (StoreKey.pStore Plugin.greeter) keys} (hm : m = some idx)
    (s : SMaybe SIndex m) (fb : GreetableAux keys m)
    {env : GreetEnv} (henv : (walkIndex idx store).storeEntry = PStoreType.greetEnv env) :
    greeterProcessAux store m s fb = .greetOutput (makeGreet env) := by
  subst hm
  cases s with
  | sJust sidx =>
    change (match (walkIndex sidx.demote store).storeEntry with
      | .greetEnv e => POutput.greetOutput (makeGreet e)) = .greetOutput (makeGreet env)
    rw [SIndex.demote_eq, henv]

private theorem greeterNameAux_some {keys : List StoreKey} (store : Store keys)
    {m : Option (Index StoreKey.name keys)} {idx : Index StoreKey.name keys}
    (hm : m = some idx) (s : SMaybe SIndex m) :
    greeterNameAux store m s =
      .greetOutput (makeGreet ⟨(walkIndex idx store).storeEntry, 1, "Greeter"⟩) := by
  subst hm
  cases s with
  | sJust sidx =>
    simp [greeterNameAux, getRecField_give, SIndex.demote_eq]

private theorem greeterNameAux_none {keys : List StoreKey} (store : Store keys)
    {m : Option (Index StoreKey.name keys)} (hm : m = none) (s : SMaybe SIndex m) :
    greeterNameAux store m s = .greetOutput "Hi, someone!" := by
  subst hm
  cases s with
  | sNothing => rfl

private theorem greeterProcessAux_none_name {keys : List StoreKey} (store : Store keys)
    {m : Option (Index (StoreKey.pStore Plugin.greeter) keys)} (hm : m = none)
    (s : SMaybe SIndex m) (fb : GreetableAux keys m)
    {idx : Index StoreKey.name keys} (hidx : findIndex StoreKey.name keys = some idx) :
    greeterProcessAux store m s fb =
      .greetOutput (makeGreet ⟨(walkIndex idx store).storeEntry, 1, "Greeter"⟩) := by
  subst hm
  cases s with
  | sNothing => exact greeterNameAux_some store hidx fb.sing

private theorem greeterProcessAux_none_default {keys : List StoreKey} (store : Store keys)
    {m : Option (Index (StoreKey.pStore Plugin.greeter) keys)} (hm : m = none)
    (s : SMaybe SIndex m) (fb : GreetableAux keys m)
    (hN : findIndex StoreKey.name keys = none) :
    greeterProcessAux store m s fb = .greetOutput "Hi, someone!" := by
  subst hm
  cases s with
  | sNothing => exact greeterNameAux_none store hN fb.sing

/-- Tier 1 of `Greeter` (`main.tex:869`): when `findIndex (.pStore .greeter) keys = some idx`,
`Greeter` formats the greeting from the `GreetEnv` at `idx`. -/
theorem greeter_fallback_pStore {keys : List StoreKey} (r : RunsOn keys .greeter)
    (store : Store keys) {idx : Index (StoreKey.pStore Plugin.greeter) keys}
    (hidx : findIndex (StoreKey.pStore Plugin.greeter) keys = some idx)
    {env : GreetEnv} (henv : (walkIndex idx store).storeEntry = PStoreType.greetEnv env) :
    IsPlugin.process (p := .greeter) r store = .greetOutput (makeGreet env) :=
  greeterProcessAux_some store hidx r.greeterIdx.sing r.fallback henv

/-- Tier 2 of `Greeter` (`main.tex:870`): when `.pStore .greeter ∉ keys` and
`findIndex .name keys = some idx`, `Greeter` greets that name once from `"Greeter"`. -/
theorem greeter_fallback_name {keys : List StoreKey} (r : RunsOn keys .greeter)
    (store : Store keys) (hnoG : StoreKey.pStore Plugin.greeter ∉ keys)
    {idx : Index StoreKey.name keys} (hidx : findIndex StoreKey.name keys = some idx) :
    IsPlugin.process (p := .greeter) r store =
      .greetOutput (makeGreet ⟨(walkIndex idx store).storeEntry, 1, "Greeter"⟩) :=
  greeterProcessAux_none_name store ((findIndex_eq_none_iff _ keys).2 hnoG)
    r.greeterIdx.sing r.fallback hidx

/-- Tier 3 of `Greeter` (`main.tex:871`): when neither `.pStore .greeter` nor `.name` is in
`keys`, `Greeter` returns `"Hi, someone!"`. -/
theorem greeter_fallback_default {keys : List StoreKey} (r : RunsOn keys .greeter)
    (store : Store keys) (hnoG : StoreKey.pStore Plugin.greeter ∉ keys)
    (hnoN : StoreKey.name ∉ keys) :
    IsPlugin.process (p := .greeter) r store = .greetOutput "Hi, someone!" :=
  greeterProcessAux_none_default store ((findIndex_eq_none_iff _ keys).2 hnoG)
    r.greeterIdx.sing r.fallback ((findIndex_eq_none_iff _ keys).2 hnoN)

/-! ### Dynamic Plugin System (Section 4.2, Listing 4, `main.tex:903-1166`) -/

/-- Existentially wrapped extensible record whose keys satisfy `All C keys`
(`SomeRec` in `main.tex:913-915`). -/
structure SomeRec {α : Type u} [HasSing α] (C : α → Type v) (f : α → Type w) :
    Type (max u v w) where
  /-- Dynamically determined list of keys. -/
  keys : List α
  /-- Witness that every key satisfies `C`. -/
  allC : All C keys
  /-- Singleton of `keys`. -/
  skeys : SList HasSing.Sing keys
  /-- Resulting extensible record. -/
  recVal : Record f keys

/-- Typeclass of plugins whose `Runnable p keys` constraint can be resolved at runtime
(`DynamicPlugin` in `main.tex:945-950`). -/
class DynamicPlugin (p : Plugin) [IsPlugin p] where
  /-- Attempt to resolve `IsPlugin.Runnable p keys` at runtime. -/
  deferDynamicPlugin :
    ∀ {keys : List StoreKey} [Known keys] {r : Type},
      (IsPlugin.Runnable p keys → r) → Except String r

/-- `DynamicPlugin` instance for `Doubler` (`main.tex:962-965`), delegating to
`Deferrable (Member .intStore keys)`. -/
@[expose, instance_reducible] def doublerDynamicPlugin : DynamicPlugin .doubler where
  deferDynamicPlugin {keys} _ _ act :=
    match Deferrable.deferEither (P := Member .intStore keys) act with
    | Except.ok v => Except.ok v
    | Except.error _ => Except.error "Doubler requires IntStore key"

/-- `DynamicPlugin` instance for `Greeter` (`main.tex:968-974`), resolving `Greetable keys`
using `sFindIndex`. -/
@[expose, instance_reducible] def greeterDynamicPlugin : DynamicPlugin .greeter where
  deferDynamicPlugin {keys} _ _ act :=
    let hs := sFindIndex (SStoreKey.sPStore SPlugin.sGreeter) (Known.sing (a := keys))
    Except.ok (act ⟨⟨hs⟩, mkGreetableAux keys (findIndex (.pStore .greeter) keys) hs⟩)

instance instDynamicPlugin : (p : Plugin) → DynamicPlugin p
  | .doubler => doublerDynamicPlugin
  | .greeter => greeterDynamicPlugin

/-- Existentially packaged list of plugins certified to run on `keys`
(`PluginsOn` in `main.tex:1118-1120`). -/
structure PluginsOn (keys : List StoreKey) : Type where
  /-- The validated list of plugins. -/
  ps : List Plugin
  /-- Proof that every plugin in `ps` runs on `keys`. -/
  allRuns : All (RunsOn keys) ps
  /-- Singleton list of `ps`. -/
  splugins : SPlugins ps

/-- Dynamically promote and validate a runtime `[Plugin]` list against `keys`
(`toSomeDyns` in `main.tex:1122-1135`). -/
@[expose] def toSomeDyns {keys : List StoreKey} [Known keys] :
    List Plugin → Except String (PluginsOn keys)
  | [] => Except.ok ⟨[], .nil, .sNil⟩
  | p :: rest => do
    let ⟨ps, allR, sps⟩ ← toSomeDyns (keys := keys) rest
    withPromoted p fun sp ↦
      match (sp : SPlugin _) with
      | .sDoubler =>
        DynamicPlugin.deferDynamicPlugin (p := .doubler) (keys := keys) fun r ↦
          ⟨.doubler :: ps, .cons r allR, .sCons .sDoubler sps⟩
      | .sGreeter =>
        DynamicPlugin.deferDynamicPlugin (p := .greeter) (keys := keys) fun r ↦
          ⟨.greeter :: ps, .cons r allR, .sCons .sGreeter sps⟩

/-- Dynamically type-check and execute a runtime plugin list on a typed `Store keys`
(`processStoreDynamic` in `main.tex:1137-1143`). -/
@[expose] def processStoreDynamic {keys : List StoreKey} [Known keys]
    (store : Store keys) (ps : List Plugin) :
    Except String (SomeRec (RunsOn keys) POutput) := do
  let ⟨ps', allR, sps⟩ ← toSomeDyns (keys := keys) ps
  pure ⟨ps', allR, sps, processStore allR store sps⟩

/-! ### Soundness, Completeness, and Static--Dynamic Coherence Theorems -/

/-- `toSomeDyns` preserves the exact plugin list `ps` whenever it succeeds. -/
theorem toSomeDyns_ps_eq {keys : List StoreKey} [Known keys] {ps : List Plugin}
    {res : PluginsOn keys} (h : toSomeDyns (keys := keys) ps = Except.ok res) :
    res.ps = ps := by
  induction ps generalizing res with
  | nil =>
    simp only [toSomeDyns, Except.ok.injEq] at h
    subst h
    rfl
  | cons p rest ih =>
    simp only [toSomeDyns] at h
    cases hrest : toSomeDyns (keys := keys) rest with
    | error e =>
      simp [hrest, bind, Except.bind] at h
    | ok rrest =>
      have hps := ih hrest
      rcases rrest with ⟨ps₀, allR, sps⟩
      simp only [hrest, bind, Except.bind, withPromoted_eq] at h
      cases p with
      | doubler =>
        dsimp only [HasSing.promote, instHasSingPlugin, SPlugin.ofPlugin,
          DynamicPlugin.deferDynamicPlugin, instDynamicPlugin, doublerDynamicPlugin] at h
        split at h
        · rename_i v hd
          cases h
          obtain ⟨idx, hv⟩ := deferMemberFromSMaybe_ok_eq _ _ hd
          rw [hv]
          exact congrArg (List.cons Plugin.doubler) hps
        · cases h
      | greeter =>
        dsimp only [HasSing.promote, instHasSingPlugin, SPlugin.ofPlugin,
          DynamicPlugin.deferDynamicPlugin, instDynamicPlugin, greeterDynamicPlugin] at h
        cases h
        exact congrArg (List.cons Plugin.greeter) hps

/-- Exact soundness and completeness of `toSomeDyns`: validation succeeds if and only if
`.doubler ∈ ps → .intStore ∈ keys`. -/
theorem toSomeDyns_isOk_iff {keys : List StoreKey} [Known keys] (ps : List Plugin) :
    (toSomeDyns (keys := keys) ps).isOk = true ↔ (.doubler ∈ ps → .intStore ∈ keys) := by
  induction ps with
  | nil =>
    constructor
    · intro _ h; cases h
    · intro _; rfl
  | cons p rest ih =>
    simp only [toSomeDyns]
    cases hrest : toSomeDyns (keys := keys) rest with
    | error e =>
      have hnot : ¬ (Plugin.doubler ∈ rest → StoreKey.intStore ∈ keys) := by
        intro h
        have hok := ih.2 h
        rw [hrest] at hok
        cases hok
      change (Except.error e : Except String (PluginsOn keys)).isOk = true ↔
        (Plugin.doubler ∈ p :: rest → StoreKey.intStore ∈ keys)
      constructor
      · intro h; cases h
      · intro hall
        exact False.elim (hnot (fun hm ↦ hall (List.mem_cons_of_mem p hm)))
    | ok rrest =>
      have hrest_ok : Plugin.doubler ∈ rest → StoreKey.intStore ∈ keys := ih.1 (by rw [hrest]; rfl)
      rcases rrest with ⟨ps₀, allR, sps⟩
      simp only [bind, Except.bind, withPromoted_eq]
      cases p with
      | doubler =>
        simp only [List.mem_cons, true_or, forall_const]
        dsimp only [HasSing.promote, instHasSingPlugin, SPlugin.ofPlugin,
          DynamicPlugin.deferDynamicPlugin, instDynamicPlugin, doublerDynamicPlugin]
        have hdef :=
          deferEither_member_isOk_iff (k := StoreKey.intStore) (ks := keys)
            (fun r ↦ (⟨Plugin.doubler :: ps₀, All.cons r allR,
              SList.sCons SPlugin.sDoubler sps⟩ : PluginsOn keys))
        cases hd : Deferrable.deferEither (P := Member StoreKey.intStore keys)
            (fun r ↦ (⟨Plugin.doubler :: ps₀, All.cons r allR,
              SList.sCons SPlugin.sDoubler sps⟩ : PluginsOn keys)) with
        | ok v =>
          rw [hd] at hdef
          exact hdef
        | error e =>
          rw [hd] at hdef
          exact hdef
      | greeter =>
        dsimp only [HasSing.promote, instHasSingPlugin, SPlugin.ofPlugin,
          DynamicPlugin.deferDynamicPlugin, instDynamicPlugin, greeterDynamicPlugin]
        simp only [List.mem_cons, reduceCtorEq, false_or]
        exact ⟨fun _ ↦ hrest_ok, fun _ ↦ rfl⟩

/-- Equivalently, `toSomeDyns` succeeds iff every plugin in `ps` is statically runnable on
`keys`. -/
theorem toSomeDyns_isOk_iff_all_runnable {keys : List StoreKey} [Known keys] (ps : List Plugin) :
    (toSomeDyns (keys := keys) ps).isOk = true ↔ ∀ p ∈ ps, Nonempty (RunsOn keys p) := by
  rw [toSomeDyns_isOk_iff]
  constructor
  · intro h p hp
    cases p with
    | doubler => exact (doubler_runnable_iff keys).2 (h hp)
    | greeter => exact greeter_always_runnable keys
  · intro h hmem
    exact (doubler_runnable_iff keys).1 (h .doubler hmem)

/-- `processStoreDynamic store ps` succeeds iff every plugin in `ps` is statically runnable on
`keys`. -/
theorem processStoreDynamic_isOk_iff {keys : List StoreKey} [Known keys]
    (store : Store keys) (ps : List Plugin) :
    (processStoreDynamic store ps).isOk = true ↔ ∀ p ∈ ps, Nonempty (RunsOn keys p) := by
  rw [← toSomeDyns_isOk_iff_all_runnable (keys := keys) ps]
  unfold processStoreDynamic
  cases toSomeDyns (keys := keys) ps <;> rfl

/-- Whenever `processStoreDynamic store ps = Except.ok sr`, `sr.keys = ps` and `sr.recVal`
equals `processStore sr.allC store sr.skeys`. -/
theorem processStoreDynamic_spec {keys : List StoreKey} [Known keys]
    (store : Store keys) (ps : List Plugin) {sr : SomeRec (RunsOn keys) POutput}
    (h : processStoreDynamic store ps = Except.ok sr) :
    sr.keys = ps ∧ sr.recVal = processStore sr.allC store sr.skeys := by
  unfold processStoreDynamic at h
  cases htd : toSomeDyns (keys := keys) ps with
  | error e => simp [htd, bind, Except.bind] at h
  | ok r =>
    have hps := toSomeDyns_ps_eq htd
    rcases r with ⟨ps', allR, sps⟩
    simp only [htd, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hps, rfl⟩

/-- When `keys.Nodup`, `RunsOn keys p` is a subsingleton for every plugin `p`. -/
theorem runsOn_subsingleton_of_nodup {keys : List StoreKey} (hnd : keys.Nodup) (p : Plugin) :
    Subsingleton (RunsOn keys p) := by
  cases p with
  | doubler =>
    constructor
    rintro ⟨i₁⟩ ⟨i₂⟩
    exact congrArg Given.mk ((Index.subsingleton_of_nodup hnd).elim i₁ i₂)
  | greeter =>
    exact Greetable.subsingleton keys

private theorem all_nonempty_of_all {α : Type u} {C : α → Type v} {xs : List α}
    (h : All C xs) : ∀ x ∈ xs, Nonempty (C x) := by
  induction h with
  | nil => intro x hx; cases hx
  | cons c _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | htail
    · exact ⟨c⟩
    · exact ih x htail

/-- Static--dynamic coherence theorem: on any duplicate-free store schema `keys.Nodup`, if `ps`
is statically runnable via ANY witness `allR : All (RunsOn keys) ps`, then `processStoreDynamic`
succeeds and produces the exact same output record (up to equality `sr.keys = ps`) as static
`processStore allR store sps`. -/
theorem processStoreDynamic_coherent_of_nodup {keys : List StoreKey} [Known keys]
    (hnd : keys.Nodup) (store : Store keys) {ps : List Plugin}
    (allR : All (RunsOn keys) ps) (sps : SPlugins ps) :
    ∃ (sr : SomeRec (RunsOn keys) POutput) (hkeys : sr.keys = ps),
      processStoreDynamic store ps = Except.ok sr ∧
      (hkeys ▸ sr.recVal) = processStore allR store sps := by
  have hall : ∀ p ∈ ps, Nonempty (RunsOn keys p) := all_nonempty_of_all allR
  have hok := (processStoreDynamic_isOk_iff store ps).2 hall
  cases hres : processStoreDynamic store ps with
  | error e =>
    rw [hres] at hok
    cases hok
  | ok sr =>
    obtain ⟨hkeys, hval⟩ := processStoreDynamic_spec store ps hres
    refine ⟨sr, hkeys, rfl, ?_⟩
    rcases sr with ⟨ps', allR', sps', recVal⟩
    dsimp only at hkeys hval
    subst hkeys
    have hallEq : allR' = allR :=
      (All.subsingleton (fun p _ ↦ runsOn_subsingleton_of_nodup hnd p)).elim allR' allR
    have hspsEq : sps' = sps := (SList.subsingleton ps').elim sps' sps
    rw [hval, hallEq, hspsEq]

/-! ### Section 4 Static and Dynamic REPL Examples (`main.tex:880-900, 1151-1164`) -/

/-- Sample store 1 (`main.tex:881-883, 1152-1154`): `Name = "Superman"`, `IntStore = 42`. -/
@[expose] def sampleStore1 : Store [.name, .intStore] :=
  ⟨"Superman"⟩ :< ⟨(42 : ℤ)⟩ :< .empty

/-- Sample store 2 (`main.tex:890-891, 1161-1162`): `Name = "anonymous"` only. -/
@[expose] def sampleStore2 : Store [.name] :=
  ⟨"anonymous"⟩ :< .empty

/-- Sample store 3 (`main.tex:896-899`): `Name = "Ignored"` and
`PStore Greeter = GreetEnv "You" 2 "me"`. -/
@[expose] def sampleStore3 : Store [.name, .pStore .greeter] :=
  ⟨"Ignored"⟩ :< ⟨PStoreType.greetEnv ⟨"You", 2, "me"⟩⟩ :< .empty

/-- Static REPL example 1 (`main.tex:880-887`): running `[Doubler, Greeter]` on `sampleStore1`
produces `OutputA 84 :< GreetOutput "Hi, Superman, from Greeter!" :< EmptyRecord`. -/
theorem repl_static_doubler_greeter :
    let rD : RunsOn [.name, .intStore] .doubler := ⟨Index.there Index.here⟩
    let hs := sFindIndex (SStoreKey.sPStore SPlugin.sGreeter)
      (Known.sing (a := ([.name, .intStore] : List StoreKey)))
    let rG : RunsOn [.name, .intStore] .greeter :=
      ⟨⟨hs⟩, mkGreetableAux [.name, .intStore] _ hs⟩
    processStore (.cons rD (.cons rG .nil)) sampleStore1
        (SList.ofList [Plugin.doubler, Plugin.greeter]) =
      POutput.outputA 84 :< POutput.greetOutput "Hi, Superman, from Greeter!" :< .empty := by
  intro rD hs rG
  change IsPlugin.process (p := .doubler) rD sampleStore1 :<
    IsPlugin.process (p := .greeter) rG sampleStore1 :< .empty = _
  have hG : IsPlugin.process (p := .greeter) rG sampleStore1 =
      POutput.greetOutput "Hi, Superman, from Greeter!" := by
    have hnoG : StoreKey.pStore Plugin.greeter ∉ ([.name, .intStore] : List StoreKey) := by decide
    have hidx : findIndex StoreKey.name [.name, .intStore] = some Index.here :=
      findIndex_cons_self StoreKey.name [.intStore]
    rw [greeter_fallback_name rG sampleStore1 hnoG hidx]
    rfl
  rw [hG]
  rfl

/-- Static REPL example 2 (`main.tex:889-893`): `Doubler` cannot run on `sampleStore2` because
`IntStore` is absent in `[Name]`. -/
theorem repl_static_doubler_missing_intStore :
    IsEmpty (RunsOn [.name] .doubler) :=
  ⟨fun ⟨idx⟩ ↦ by
    have hmem := idx.toMem
    simp at hmem⟩

/-- Static REPL example 3 (`main.tex:895-900`): running `[Greeter]` on `sampleStore3` prefers
`PStore Greeter` over `Name` and outputs `GreetOutput "Hi, Hi, You, from me!"`. -/
theorem repl_static_greeter_custom_env :
    let hs := sFindIndex (SStoreKey.sPStore SPlugin.sGreeter)
      (Known.sing (a := ([.name, .pStore .greeter] : List StoreKey)))
    let rG : RunsOn [.name, .pStore .greeter] .greeter :=
      ⟨⟨hs⟩, mkGreetableAux [.name, .pStore .greeter] _ hs⟩
    processStore (.cons rG .nil) sampleStore3 (SList.ofList [Plugin.greeter]) =
      POutput.greetOutput "Hi, Hi, You, from me!" :< .empty := by
  intro hs rG
  change IsPlugin.process (p := .greeter) rG sampleStore3 :< .empty = _
  have hidx : findIndex (StoreKey.pStore Plugin.greeter) [.name, .pStore .greeter] =
      some (Index.there Index.here) := by
    rw [findIndex_cons_ne (by decide), findIndex_cons_self]
    rfl
  have hG := greeter_fallback_pStore rG sampleStore3 hidx (env := ⟨"You", 2, "me"⟩) rfl
  rw [hG]
  rfl

/-- Dynamic REPL example 1 (`main.tex:1151-1158`): `processStoreDynamic sampleStore1
[Doubler, Greeter]` succeeds with `OutputA 84 :< GreetOutput "Hi, Superman, from Greeter!"`. -/
theorem repl_dynamic_doubler_greeter :
    ∃ (sr : SomeRec (RunsOn [.name, .intStore]) POutput)
      (hkeys : sr.keys = [.doubler, .greeter]),
      processStoreDynamic sampleStore1 [.doubler, .greeter] = Except.ok sr ∧
      (hkeys ▸ sr.recVal) =
        POutput.outputA 84 :< POutput.greetOutput "Hi, Superman, from Greeter!" :< .empty := by
  have hnd : ([StoreKey.name, StoreKey.intStore] : List StoreKey).Nodup := by decide
  let rD : RunsOn [.name, .intStore] .doubler := ⟨Index.there Index.here⟩
  let hs := sFindIndex (SStoreKey.sPStore SPlugin.sGreeter)
    (Known.sing (a := ([.name, .intStore] : List StoreKey)))
  let rG : RunsOn [.name, .intStore] .greeter :=
    ⟨⟨hs⟩, mkGreetableAux [.name, .intStore] _ hs⟩
  obtain ⟨sr, hkeys, hok, hval⟩ :=
    processStoreDynamic_coherent_of_nodup hnd sampleStore1
      (.cons rD (.cons rG .nil)) (SList.ofList [Plugin.doubler, Plugin.greeter])
  refine ⟨sr, hkeys, hok, ?_⟩
  rw [hval]
  exact repl_static_doubler_greeter

/-- Dynamic REPL example 2 (`main.tex:1160-1164`): `processStoreDynamic sampleStore2 [Doubler]`
fails with an `Except.error` reporting missing `IntStore`. -/
theorem repl_dynamic_doubler_missing_intStore :
    processStoreDynamic sampleStore2 [.doubler] = Except.error "Doubler requires IntStore key" := by
  simp only [processStoreDynamic, toSomeDyns, bind, Except.bind, withPromoted_eq]
  dsimp only [HasSing.promote, instHasSingPlugin, SPlugin.ofPlugin,
    DynamicPlugin.deferDynamicPlugin, instDynamicPlugin, doublerDynamicPlugin]
  cases hd : Deferrable.deferEither (P := Member StoreKey.intStore [.name])
      (fun r ↦ (⟨[Plugin.doubler], All.cons r All.nil,
        SList.sCons SPlugin.sDoubler SList.sNil⟩ : PluginsOn [.name])) with
  | error e => rfl
  | ok v =>
    have hok := (deferEither_member_isOk_iff (k := StoreKey.intStore) (ks := [.name])
      (fun r ↦ (⟨[Plugin.doubler], All.cons r All.nil,
        SList.sCons SPlugin.sDoubler SList.sNil⟩ : PluginsOn [.name]))).1 (by rw [hd]; rfl)
    simp at hok

/-- Joint non-vacuity witness: a non-degenerate duplicate-free 3-key store containing `.name`,
`.intStore`, and `.pStore .greeter` jointly satisfies all hypotheses of
`processStoreDynamic_coherent_of_nodup`, `doubler_spec`, and `greeter_fallback_pStore`. -/
theorem plugin_system_nonvacuous :
    ∃ (keys : List StoreKey) (store : Store keys),
      keys.Nodup ∧
      keys.length = 3 ∧
      ∃ (sr : SomeRec (RunsOn keys) POutput) (hkeys : sr.keys = [.doubler, .greeter]),
        processStoreDynamic store [.doubler, .greeter] = Except.ok sr ∧
        (hkeys ▸ sr.recVal) =
          POutput.outputA (-14) :< POutput.greetOutput "Hi, Hi, Alice, from Bob!" :< .empty := by
  let keys : List StoreKey := [.name, .intStore, .pStore .greeter]
  let store : Store keys :=
    ⟨"Ignored"⟩ :< ⟨(-7 : ℤ)⟩ :< ⟨PStoreType.greetEnv ⟨"Alice", 2, "Bob"⟩⟩ :< .empty
  refine ⟨keys, store, by decide, rfl, ?_⟩
  have hnd : keys.Nodup := by decide
  let rD : RunsOn keys .doubler := ⟨Index.there Index.here⟩
  let hs := sFindIndex (SStoreKey.sPStore SPlugin.sGreeter) (Known.sing (a := keys))
  let rG : RunsOn keys .greeter := ⟨⟨hs⟩, mkGreetableAux keys _ hs⟩
  obtain ⟨sr, hkeys, hok, hval⟩ :=
    processStoreDynamic_coherent_of_nodup hnd store
      (.cons rD (.cons rG .nil)) (SList.ofList [Plugin.doubler, Plugin.greeter])
  refine ⟨sr, hkeys, hok, ?_⟩
  rw [hval]
  change IsPlugin.process (p := .doubler) rD store :<
    IsPlugin.process (p := .greeter) rG store :< .empty = _
  have hidx : findIndex (StoreKey.pStore Plugin.greeter) keys =
      some (Index.there (Index.there Index.here)) := by
    change findIndex (StoreKey.pStore Plugin.greeter) [.name, .intStore, .pStore .greeter] = _
    rw [findIndex_cons_ne (by decide), findIndex_cons_ne (by decide), findIndex_cons_self]
    rfl
  have hG := greeter_fallback_pStore rG store hidx (env := ⟨"Alice", 2, "Bob"⟩) rfl
  rw [hG]
  rfl

end Papers.arxiv_2103_11751
