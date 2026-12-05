module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McAllester, "Dependent Type Theory as
   Related to the Bourbaki Notions of Structure and Isomorphism", arXiv:2104.08958,
   https://arxiv.org/abs/2104.08958. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08958.Syntax

/-!
# Bourbaki Type Theory: Stratified Semantics, Transport, and Minimum Well-Formedness

This module formalizes the Tarskian tagged-value semantics, Bourbaki transport, and
least-fixed-point ("minimum") well-formedness of Bourbaki Type Theory (Sections 3.1, 3.2, 3.7,
and 4.1, `main.tex:388-532, 740-749, 800-828, 883-920`) of David McAllester, *Dependent Type
Theory as Related to the Bourbaki Notions of Structure and Isomorphism* (`arXiv:2104.08958`).

## Main definitions

- `Env`, `Env.cons`, `Env.tail`, `Env.insertAt`: variable interpretations into `V = ZFSet.{u}`.
- `IsoTree`, `IsoEnv`, `isoProj`, `idSetPowSem`: structured sort-bijection trees and isomorphism
  environments.
- `eval`, `evalElem`, `evalTransport`: stratified Tarskian semantics (terminating by recursion
  on `isoDepth`) and semantic Bourbaki transport.
- `Sat`, `WfAt`, `Wf`, `WfCtx`, `WfExpr`, `HasType`, `IsClass`, `IsType`, `Valid`, `IsPoint`:
  context satisfaction, minimum well-formedness fixed point, semantic typing, and point
  judgments.

## Main results

- `eval_var`, `eval_setType`, `eval_boolType`, `eval_sigma`, `eval_pi`, `eval_sub`,
  `eval_isoEq`, `eval_forallE`, `eval_existsE`, `eval_theE`: semantic equations for all 14 BTT
  constructs.
- `eval_shift_one`, `eval_insertAt_shift`, `bttMem_of_lookupVar`: shifting invariance and
  context lookup soundness.
- `wfAt_mono`, `wf_least_fixed_point`, `wf_iff_wfStep`: minimality and fixed-point
  characterization of well-formedness.
-/

public section

namespace Papers.arxiv_2104_08958

universe u

section Semantics

/-- A variable interpretation mapping de Bruijn indices to elements of `V = ZFSet.{u}`. -/
abbrev Env : Type (u + 1) := ℕ → ZFSet.{u}

/-- Extends an environment `ρ` with a new binding at index `0`. -/
@[expose] def Env.cons (v : ZFSet.{u}) (ρ : Env.{u}) : Env.{u}
  | 0 => v
  | n + 1 => ρ n

/-- Environment tail dropping index `0`. -/
@[expose] def Env.tail (ρ : Env.{u}) : Env.{u} :=
  fun n ↦ ρ (n + 1)

/-- Inserts `v` at de Bruijn cutoff `c`, shifting indices `≥ c` up by `1`. -/
@[expose] def Env.insertAt (c : ℕ) (v : ZFSet.{u}) (ρ : Env.{u}) : Env.{u} :=
  fun i ↦ if i < c then ρ i else if i = c then v else ρ (i - 1)

/-- `Env.tail` of `Env.cons`. -/
@[simp] theorem Env.tail_cons (v : ZFSet.{u}) (ρ : Env.{u}) :
    (Env.cons v ρ).tail = ρ := by rfl

/-- `Env.cons` at index `0`. -/
@[simp] theorem Env.cons_zero (v : ZFSet.{u}) (ρ : Env.{u}) :
    Env.cons v ρ 0 = v := by rfl

/-- `Env.cons` at successor index. -/
@[simp] theorem Env.cons_succ (v : ZFSet.{u}) (ρ : Env.{u}) (n : ℕ) :
    Env.cons v ρ (n + 1) = ρ n := by rfl

/-- `Env.insertAt 0 v ρ = Env.cons v ρ`. -/
theorem Env.insertAt_zero (v : ZFSet.{u}) (ρ : Env.{u}) :
    Env.insertAt 0 v ρ = Env.cons v ρ := by
  funext i; cases i <;> simp [Env.insertAt]

/-- Commutation of `Env.cons` and `Env.insertAt`. -/
theorem Env.cons_insertAt (a v : ZFSet.{u}) (c : ℕ) (ρ : Env.{u}) :
    Env.cons a (Env.insertAt c v ρ) = Env.insertAt (c + 1) v (Env.cons a ρ) := by
  funext i
  cases i with
  | zero => simp [Env.insertAt]
  | succ i =>
    by_cases h1 : i < c
    · simp [Env.insertAt, h1]
    · by_cases h2 : i = c
      · subst h2; simp [Env.insertAt]
      · cases i with
        | zero => omega
        | succ j => simp [Env.insertAt, h1, h2]

/-- Encodes a classical `Prop` as a tagged Boolean value `valBool (decide P)`. -/
noncomputable def valProp (P : Prop) : ZFSet.{u} := by
  classical
  exact valBool (decide P)

/-- Extensional congruence for `valProp`. -/
theorem valProp_congr {P Q : Prop} (h : P ↔ Q) : valProp.{u} P = valProp.{u} Q := by
  classical
  simp [valProp, h]

/-- `valProp P = valBool true` iff `P` holds. -/
@[simp] theorem valProp_eq_true (P : Prop) :
    valProp.{u} P = valBool true ↔ P := by
  classical
  simp [valProp]

/-- `valProp P` always belongs to `semBoolSet`. -/
@[simp] theorem valProp_mem_semBoolSet (P : Prop) :
    valProp.{u} P ∈ semBoolSet.{u} := by
  classical
  exact valBool_mem_semBoolSet (decide P)

/-- Classical definite-description selector returning an element satisfying `P`, or `∅` if none. -/
noncomputable def theVal (P : ZFSet.{u} → Prop) : ZFSet.{u} := by
  classical
  exact if h : ∃ a, P a then h.choose else ∅

/-- Extensional congruence for `theVal`. -/
theorem theVal_congr {P Q : ZFSet.{u} → Prop} (h : ∀ a, P a ↔ Q a) :
    theVal P = theVal Q :=
  congrArg theVal (funext fun a ↦ propext (h a))

/-- If some element satisfies `P`, then `theVal P` satisfies `P`. -/
theorem theVal_spec {P : ZFSet.{u} → Prop} (h : ∃ a, P a) : P (theVal P) := by
  classical
  simp only [theVal, h, dite_true]
  exact h.choose_spec

/-- If `x` is the unique element satisfying `P`, then `theVal P = x`. -/
theorem theVal_eq_of_unique {P : ZFSet.{u} → Prop} {x : ZFSet.{u}}
    (hx : P x) (huniq : ∀ y, P y → y = x) : theVal P = x :=
  huniq _ (theVal_spec ⟨x, hx⟩)

/-- Tree of sort bijections witnessing an isomorphism between two values of a type or context
entry. -/
inductive IsoTree : Type (u + 1) where
  /-- Fixed/non-sort value pair `(v₁, v₂)` (for set elements or frozen outer sorts). -/
  | fixed (v₁ v₂ : ZFSet.{u}) : IsoTree
  /-- A sort bijection `f ∈ semBijSet A₁ A₂`. -/
  | sort (A₁ A₂ f : ZFSet.{u}) : IsoTree
  /-- Componentwise pair of isomorphism trees. -/
  | pair (t₁ t₂ : IsoTree) : IsoTree

/-- Left semantic value encoded by an `IsoTree`. -/
@[expose] def IsoTree.val₁ : IsoTree.{u} → ZFSet.{u}
  | .fixed v₁ _ => v₁
  | .sort A₁ _ _ => valSet A₁
  | .pair t₁ t₂ => valPair t₁.val₁ t₂.val₁

/-- Right semantic value encoded by an `IsoTree`. -/
@[expose] def IsoTree.val₂ : IsoTree.{u} → ZFSet.{u}
  | .fixed _ v₂ => v₂
  | .sort _ A₂ _ => valSet A₂
  | .pair t₁ t₂ => valPair t₁.val₂ t₂.val₂

/-- First projection on `IsoTree`. -/
@[expose, simp] noncomputable def IsoTree.fst : IsoTree.{u} → IsoTree.{u}
  | .pair t₁ _ => t₁
  | t => .fixed (fstVal t.val₁) (fstVal t.val₂)

/-- Second projection on `IsoTree`. -/
@[expose, simp] noncomputable def IsoTree.snd : IsoTree.{u} → IsoTree.{u}
  | .pair _ t₂ => t₂
  | t => .fixed (sndVal t.val₁) (sndVal t.val₂)

/-- Inverse of an `IsoTree`. -/
@[expose, simp] noncomputable def IsoTree.symm : IsoTree.{u} → IsoTree.{u}
  | .fixed v₁ v₂ => .fixed v₂ v₁
  | .sort A₁ A₂ f => .sort A₂ A₁ (invBij A₁ A₂ f)
  | .pair t₁ t₂ => .pair t₁.symm t₂.symm

/-- Composition of two `IsoTree`s of matching shape. -/
@[expose, simp] noncomputable def IsoTree.trans : IsoTree.{u} → IsoTree.{u} → IsoTree.{u}
  | .fixed v₁ _, .fixed _ v₃ => .fixed v₁ v₃
  | .sort A₁ _ f, .sort _ A₃ g => .sort A₁ A₃ (compBij A₁ f g)
  | .pair t₁ t₂, .pair s₁ s₂ => .pair (t₁.trans s₁) (t₂.trans s₂)
  | t, s => .fixed t.val₁ s.val₂

/-- Builds an `IsoTree` for a tuple of `n + 1` sort bijections `f ∈ idSetPowSem n A₁ A₂`. -/
@[expose, simp] noncomputable def IsoTree.ofSetPow :
    (n : ℕ) → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → IsoTree.{u}
  | 0, A₁, A₂, f => .sort (unSetVal A₁) (unSetVal A₂) f
  | n + 1, A₁, A₂, f =>
    .pair (.sort (unSetVal (fstVal A₁)) (unSetVal (fstVal A₂)) (fstVal f))
      (ofSetPow n (sndVal A₁) (sndVal A₂) (sndVal f))

/-- An isomorphism environment assigns an `IsoTree` to each de Bruijn variable. -/
abbrev IsoEnv : Type (u + 1) := ℕ → IsoTree.{u}

/-- Left variable interpretation of an `IsoEnv`. -/
@[expose] def IsoEnv.env₁ (θ : IsoEnv.{u}) : Env.{u} := fun k ↦ (θ k).val₁

/-- Right variable interpretation of an `IsoEnv`. -/
@[expose] def IsoEnv.env₂ (θ : IsoEnv.{u}) : Env.{u} := fun k ↦ (θ k).val₂

/-- Extends an `IsoEnv` with a binding at index `0`. -/
@[expose, simp] def IsoEnv.cons (t : IsoTree.{u}) (θ : IsoEnv.{u}) : IsoEnv.{u}
  | 0 => t
  | k + 1 => θ k

/-- Frozen `IsoEnv` fixing every variable of `ρ` with no sort bijections. -/
@[expose] def IsoEnv.ofEnv (ρ : Env.{u}) : IsoEnv.{u} := fun k ↦ .fixed (ρ k) (ρ k)

/-- Inverse of an `IsoEnv`. -/
@[expose] noncomputable def IsoEnv.symm (θ : IsoEnv.{u}) : IsoEnv.{u} := fun k ↦ (θ k).symm

/-- Composition of two `IsoEnv`s. -/
@[expose] noncomputable def IsoEnv.trans (θ₁ θ₂ : IsoEnv.{u}) : IsoEnv.{u} :=
  fun k ↦ (θ₁ k).trans (θ₂ k)

/-- `IsoEnv.env₁` of `IsoEnv.cons`. -/
@[simp] theorem IsoEnv.env₁_cons (t : IsoTree.{u}) (θ : IsoEnv.{u}) :
    (IsoEnv.cons t θ).env₁ = Env.cons t.val₁ θ.env₁ := by
  funext k; cases k <;> rfl

/-- `IsoEnv.env₂` of `IsoEnv.cons`. -/
@[simp] theorem IsoEnv.env₂_cons (t : IsoTree.{u}) (θ : IsoEnv.{u}) :
    (IsoEnv.cons t θ).env₂ = Env.cons t.val₂ θ.env₂ := by
  funext k; cases k <;> rfl

/-- `IsoEnv.env₁` of `IsoEnv.ofEnv`. -/
@[simp] theorem IsoEnv.env₁_ofEnv (ρ : Env.{u}) : (IsoEnv.ofEnv ρ).env₁ = ρ := by rfl

/-- `IsoEnv.env₂` of `IsoEnv.ofEnv`. -/
@[simp] theorem IsoEnv.env₂_ofEnv (ρ : Env.{u}) : (IsoEnv.ofEnv ρ).env₂ = ρ := by rfl

/-- Resolves the `IsoTree` of a projection-and-pair expression `e` in `θ`. -/
@[expose, simp] noncomputable def isoProj (θ : IsoEnv.{u}) : Expr → IsoTree.{u}
  | .var k => θ k
  | .pair a b => .pair (isoProj θ a) (isoProj θ b)
  | .fst e => (isoProj θ e).fst
  | .snd e => (isoProj θ e).snd
  | _ => .fixed ∅ ∅

/-- Semantic set `id(Set^(n+1), A₁, A₂)` of `(n + 1)`-tuples of bijections (`main.tex:823`). -/
@[expose, simp] noncomputable def idSetPowSem : (n : ℕ) → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
  | 0, A₁, A₂ => semBijSet (unSetVal A₁) (unSetVal A₂)
  | n + 1, A₁, A₂ =>
    semSigmaSet (semBijSet (unSetVal (fstVal A₁)) (unSetVal (fstVal A₂)))
      (fun _ ↦ idSetPowSem n (sndVal A₁) (sndVal A₂))

/-- Semantic inverse of a function `F` restricted to domain `S`. -/
noncomputable def invOnSet (S : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) (y : ZFSet.{u}) :
    ZFSet.{u} := by
  classical
  exact if h : ∃ x ∈ S, F x = y then h.choose else ∅

/-- `invOnSet` inverts `F` when `F` is injective on `S`. -/
theorem invOnSet_apply {S x : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}}
    (hx : x ∈ S) (hinj : ∀ a ∈ S, ∀ b ∈ S, F a = F b → a = b) :
    invOnSet S F (F x) = x := by
  classical
  have hex : ∃ a ∈ S, F a = F x := ⟨x, hx, rfl⟩
  simp only [invOnSet]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hinj hex.choose hex.choose_spec.1 x hx hex.choose_spec.2

/-- `F` applied to `invOnSet` recovers `y` when `y` is in the image of `S`. -/
theorem apply_invOnSet {S y : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}}
    (hsurj : ∃ x ∈ S, F x = y) :
    F (invOnSet S F y) = y := by
  classical
  simp only [invOnSet]
  rw [dite_eq_left_of_eq_true (eq_true hsurj)]
  exact hsurj.choose_spec.2

/-- `invOnSet S F y ∈ S` when `y` is in the image of `S`. -/
theorem invOnSet_mem {S y : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}}
    (hsurj : ∃ x ∈ S, F x = y) :
    invOnSet S F y ∈ S := by
  classical
  simp only [invOnSet]
  rw [dite_eq_left_of_eq_true (eq_true hsurj)]
  exact hsurj.choose_spec.1

/-- Applies a sort isomorphism from `isoProj θ e'` to `y`, or returns `y` if not a sort. -/
noncomputable def applyIsoProj (θ : IsoEnv.{u}) (e' : Expr) (y : ZFSet.{u}) : ZFSet.{u} :=
  match isoProj θ e' with
  | .sort _ _ f => appVal f y
  | _ => y

/-- Semantic transport parameterized by an evaluator `ev`, using explicit fuel `n`. -/
noncomputable def transportWithFuel (ev : Env.{u} → Expr → SemVal.{u}) :
    ℕ → IsoEnv.{u} → Expr → ZFSet.{u} → ZFSet.{u}
  | 0, _, _, y => y
  | n + 1, θ, s, y =>
    match projHead s with
    | .boolType => y
    | .setType => y
    | .sigma v w =>
      let x₁ := fstVal y
      let x₂ := transportWithFuel ev n θ v x₁
      valPair x₂ (transportWithFuel ev n (IsoEnv.cons (.fixed x₁ x₂) θ) w (sndVal y))
    | .pi v w =>
      let V₁ := unSetVal (ev θ.env₁ v).toElem
      let V₂ := unSetVal (ev θ.env₂ v).toElem
      let tv := transportWithFuel ev n θ v
      mkFunVal V₂ fun z' ↦
        let z := invOnSet V₁ tv z'
        transportWithFuel ev n (IsoEnv.cons (.fixed z z') θ) w (appVal y z)
    | e' => applyIsoProj θ e' y

/-- Semantic transport using evaluator `ev`. -/
noncomputable def transportWith (ev : Env.{u} → Expr → SemVal.{u})
    (θ : IsoEnv.{u}) (s : Expr) (y : ZFSet.{u}) : ZFSet.{u} :=
  transportWithFuel ev (exprSize s) θ s y

/-- One depth layer of Tarskian evaluation given the lower-depth evaluator `prev`. -/
noncomputable def evalLayer (prev : Env.{u} → Expr → SemVal.{u}) :
    Env.{u} → Expr → SemVal.{u}
  | ρ, .var i => .elem (ρ i)
  | _, .setType => semSett
  | _, .boolType => semBool
  | _, .boolLit b => .elem (valBool b)
  | ρ, .sigma σ τ =>
    semSigma (evalLayer prev ρ σ) (fun a ↦ evalLayer prev (Env.cons a ρ) τ)
  | ρ, .pair u w => .elem (valPair (evalLayer prev ρ u).toElem (evalLayer prev ρ w).toElem)
  | ρ, .fst e => .elem (fstVal (evalLayer prev ρ e).toElem)
  | ρ, .snd e => .elem (sndVal (evalLayer prev ρ e).toElem)
  | ρ, .pi s u =>
    let S := unSetVal (evalLayer prev ρ s).toElem
    .elem (valSet (semPiSet S (fun a ↦ unSetVal (evalLayer prev (Env.cons a ρ) u).toElem)))
  | ρ, .lam s e =>
    let S := unSetVal (evalLayer prev ρ s).toElem
    .elem (mkFunVal S (fun a ↦ (evalLayer prev (Env.cons a ρ) e).toElem))
  | ρ, .app f e => .elem (appVal (evalLayer prev ρ f).toElem (evalLayer prev ρ e).toElem)
  | ρ, .sub σ φ =>
    semSub (evalLayer prev ρ σ) (fun a ↦ evalLayer prev (Env.cons a ρ) φ = .elem (valBool true))
  | ρ, .eq u w =>
    .elem (valProp ((evalLayer prev ρ u).toElem = (evalLayer prev ρ w).toElem))
  | ρ, .isoEq σ n m =>
    let T := saTransform σ
    let nSA := (prev (Env.cons (prev ρ n).toElem ρ) T.toSA).toElem
    let mSA := (prev (Env.cons (prev ρ m).toElem ρ) T.toSA).toElem
    let A₁ := fstVal nSA
    let X₁ := sndVal nSA
    let A₂ := fstVal mSA
    let X₂ := sndVal mSA
    .elem (valProp (∃ f ∈ idSetPowSem T.sorts A₁ A₂,
      transportWith prev
        (IsoEnv.cons (IsoTree.ofSetPow T.sorts A₁ A₂ f) (IsoEnv.ofEnv ρ)) T.sig X₁ = X₂))
  | ρ, .forallE σ φ =>
    .elem (valProp (∀ a, bttMem a (evalLayer prev ρ σ) →
      evalLayer prev (Env.cons a ρ) φ = .elem (valBool true)))
  | ρ, .existsE σ φ =>
    .elem (valProp (∃ a, bttMem a (evalLayer prev ρ σ) ∧
      evalLayer prev (Env.cons a ρ) φ = .elem (valBool true)))
  | ρ, .notE φ =>
    .elem (valProp (¬ evalLayer prev ρ φ = .elem (valBool true)))
  | ρ, .orE φ ψ =>
    .elem (valProp (evalLayer prev ρ φ = .elem (valBool true) ∨
      evalLayer prev ρ ψ = .elem (valBool true)))
  | ρ, .andE φ ψ =>
    .elem (valProp (evalLayer prev ρ φ = .elem (valBool true) ∧
      evalLayer prev ρ ψ = .elem (valBool true)))
  | ρ, .impE φ ψ =>
    .elem (valProp (evalLayer prev ρ φ = .elem (valBool true) →
      evalLayer prev ρ ψ = .elem (valBool true)))
  | ρ, .iffE φ ψ =>
    .elem (valProp (evalLayer prev ρ φ = .elem (valBool true) ↔
      evalLayer prev ρ ψ = .elem (valBool true)))
  | ρ, .theE s φ =>
    let S := evalLayer prev ρ s
    .elem (theVal fun a ↦ bttMem a S ∧ evalLayer prev (Env.cons a ρ) φ = .elem (valBool true))

/-- Stratified Tarskian evaluator `evalAux d ρ e` valid for all expressions of `isoDepth ≤ d`. -/
noncomputable def evalAux : ℕ → Env.{u} → Expr → SemVal.{u}
  | 0 => evalLayer (fun _ _ ↦ .elem (valBool false))
  | d + 1 => evalLayer (evalAux d)

/-- Tarskian semantic denotation `⟦e⟧_ρ` of any BTT expression `e` (`main.tex:391-447`). -/
noncomputable def eval (ρ : Env.{u}) (e : Expr) : SemVal.{u} :=
  evalAux (isoDepth e) ρ e

/-- Element-level semantic value `(eval ρ e).toElem`. -/
@[expose] noncomputable def evalElem (ρ : Env.{u}) (e : Expr) : ZFSet.{u} :=
  (eval ρ e).toElem

/-- Semantic Bourbaki transport `evalTransport θ s y` of an element `y` along an isomorphism
environment `θ` (`main.tex:883-920`). -/
noncomputable def evalTransport (θ : IsoEnv.{u}) (s : Expr) (y : ZFSet.{u}) : ZFSet.{u} :=
  transportWith eval θ s y

/-- `transportWithFuel` stabilizes once fuel reaches `exprSize s`. -/
theorem transportWithFuel_eq_of_le (ev : Env.{u} → Expr → SemVal.{u}) :
    ∀ {n m : ℕ} {θ : IsoEnv.{u}} {s : Expr} {y : ZFSet.{u}},
      exprSize s ≤ n → exprSize s ≤ m →
      transportWithFuel ev n θ s y = transportWithFuel ev m θ s y := by
  intro n
  induction n with
  | zero =>
    intro m θ s y h1 _
    have hp := exprSize_pos s; omega
  | succ n ih =>
    intro m θ s y h1 h2
    cases m with
    | zero => have hp := exprSize_pos s; omega
    | succ m =>
      simp only [transportWithFuel]
      have hsz := exprSize_projHead_le s
      cases h : projHead s with
      | boolType | setType => rfl
      | sigma v w =>
        dsimp only
        rw [h] at hsz; change exprSize v + exprSize w + 1 ≤ _ at hsz
        have hv : transportWithFuel ev n θ v (fstVal y) =
            transportWithFuel ev m θ v (fstVal y) := ih (by omega) (by omega)
        rw [hv]; congr 1; exact ih (by omega) (by omega)
      | pi v w =>
        dsimp only
        rw [h] at hsz; change exprSize v + exprSize w + 1 ≤ _ at hsz
        apply mkFunVal_congr; intro z' _
        have htv : transportWithFuel ev n θ v = transportWithFuel ev m θ v := by
          funext x; exact ih (by omega) (by omega)
        rw [htv]; exact ih (by omega) (by omega)
      | _ => rfl

/-- Congruence of `transportWithFuel` in `ev` for expressions of bounded `isoDepth`. -/
private lemma transportWithFuel_congr_ev {ev₁ ev₂ : Env.{u} → Expr → SemVal.{u}} {d : ℕ}
    (hev : ∀ ρ e, isoDepth e ≤ d → ev₁ ρ e = ev₂ ρ e) :
    ∀ n θ s y, isoDepth s ≤ d →
      transportWithFuel ev₁ n θ s y = transportWithFuel ev₂ n θ s y := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro θ s y hs
    simp only [transportWithFuel]
    have hdp := le_trans (isoDepth_projHead_le s) hs
    cases h : projHead s with
    | boolType | setType => rfl
    | sigma v w =>
      dsimp only
      rw [h] at hdp; change max (isoDepth v) (isoDepth w) ≤ d at hdp
      have hv := ih θ v (fstVal y) (le_trans (le_max_left _ _) hdp)
      rw [hv]; congr 1; exact ih _ w (sndVal y) (le_trans (le_max_right _ _) hdp)
    | pi v w =>
      dsimp only
      rw [h] at hdp; change max (isoDepth v) (isoDepth w) ≤ d at hdp
      have hv_d : isoDepth v ≤ d := le_trans (le_max_left _ _) hdp
      have hw_d : isoDepth w ≤ d := le_trans (le_max_right _ _) hdp
      rw [hev θ.env₁ v hv_d, hev θ.env₂ v hv_d]
      apply mkFunVal_congr; intro z' _
      have htv : transportWithFuel ev₁ n θ v = transportWithFuel ev₂ n θ v := by
        funext x; exact ih θ v x hv_d
      rw [htv]; exact ih _ w _ hw_d
    | _ => rfl

/-- Congruence of `evalLayer` when the two lower-depth evaluators agree on all expressions of
`isoDepth < d`. -/
private lemma evalLayer_congr {prev₁ prev₂ : Env.{u} → Expr → SemVal.{u}} {d : ℕ}
    (hprev : ∀ ρ e, isoDepth e < d → prev₁ ρ e = prev₂ ρ e) :
    ∀ ρ e, isoDepth e ≤ d → evalLayer prev₁ ρ e = evalLayer prev₂ ρ e := by
  intro ρ e he
  induction e generalizing ρ with
  | var _ | setType | boolType | boolLit _ => rfl
  | sigma σ τ ihσ ihτ =>
    change max (isoDepth σ) (isoDepth τ) ≤ d at he
    simp only [evalLayer, ihσ ρ (le_trans (le_max_left _ _) he)]
    congr 1; funext a; exact ihτ (Env.cons a ρ) (le_trans (le_max_right _ _) he)
  | pair u w ihu ihw =>
    change max (isoDepth u) (isoDepth w) ≤ d at he
    simp only [evalLayer, ihu ρ (le_trans (le_max_left _ _) he),
      ihw ρ (le_trans (le_max_right _ _) he)]
  | fst e ihe => simp only [evalLayer, ihe ρ he]
  | snd e ihe => simp only [evalLayer, ihe ρ he]
  | pi s u ihs ihu =>
    change max (isoDepth s) (isoDepth u) ≤ d at he
    simp only [evalLayer, ihs ρ (le_trans (le_max_left _ _) he)]
    congr 2; apply congrArg (semPiSet _); funext a
    rw [ihu (Env.cons a ρ) (le_trans (le_max_right _ _) he)]
  | lam s e ihs ihe =>
    change max (isoDepth s) (isoDepth e) ≤ d at he
    simp only [evalLayer, ihs ρ (le_trans (le_max_left _ _) he)]
    congr 1; exact mkFunVal_congr fun a _ ↦ by
      rw [ihe (Env.cons a ρ) (le_trans (le_max_right _ _) he)]
  | app f e ihf ihe =>
    change max (isoDepth f) (isoDepth e) ≤ d at he
    simp only [evalLayer, ihf ρ (le_trans (le_max_left _ _) he),
      ihe ρ (le_trans (le_max_right _ _) he)]
  | sub σ φ ihσ ihφ =>
    change max (isoDepth σ) (isoDepth φ) ≤ d at he
    simp only [evalLayer, ihσ ρ (le_trans (le_max_left _ _) he)]
    congr 1; funext a; rw [ihφ (Env.cons a ρ) (le_trans (le_max_right _ _) he)]
  | eq u w ihu ihw =>
    change max (isoDepth u) (isoDepth w) ≤ d at he
    simp only [evalLayer, ihu ρ (le_trans (le_max_left _ _) he),
      ihw ρ (le_trans (le_max_right _ _) he)]
  | isoEq σ n m _ _ _ =>
    change max (isoDepth σ) (max (isoDepth n) (isoDepth m)) + 1 ≤ d at he
    have hT := isoDepth_saTransform σ
    have hn : prev₁ ρ n = prev₂ ρ n := hprev ρ n (by omega)
    have hm : prev₁ ρ m = prev₂ ρ m := hprev ρ m (by omega)
    have hto : ∀ v, prev₁ (Env.cons v ρ) (saTransform σ).toSA =
        prev₂ (Env.cons v ρ) (saTransform σ).toSA := fun v ↦ hprev _ _ (by omega)
    have htr : ∀ θ y, transportWith prev₁ θ (saTransform σ).sig y =
        transportWith prev₂ θ (saTransform σ).sig y := fun θ y ↦ by
      cases d with
      | zero => omega
      | succ d' =>
        exact transportWithFuel_congr_ev (d := d')
          (fun ρ' e' he' ↦ hprev ρ' e' (Nat.lt_succ_of_le he'))
          _ θ _ y (by omega)
    simp only [evalLayer, hn, hm, hto, htr]
  | forallE σ φ ihσ ihφ =>
    change max (isoDepth σ) (isoDepth φ) ≤ d at he
    simp only [evalLayer, ihσ ρ (le_trans (le_max_left _ _) he)]
    congr 1; apply valProp_congr
    exact forall_congr' fun a ↦ imp_congr_right fun _ ↦ by
      rw [ihφ (Env.cons a ρ) (le_trans (le_max_right _ _) he)]
  | existsE σ φ ihσ ihφ =>
    change max (isoDepth σ) (isoDepth φ) ≤ d at he
    simp only [evalLayer, ihσ ρ (le_trans (le_max_left _ _) he)]
    congr 1; apply valProp_congr
    exact exists_congr fun a ↦ and_congr_right fun _ ↦ by
      rw [ihφ (Env.cons a ρ) (le_trans (le_max_right _ _) he)]
  | notE φ ihφ => simp only [evalLayer, ihφ ρ he]
  | orE φ ψ ihφ ihψ =>
    change max (isoDepth φ) (isoDepth ψ) ≤ d at he
    simp only [evalLayer, ihφ ρ (le_trans (le_max_left _ _) he),
      ihψ ρ (le_trans (le_max_right _ _) he)]
  | andE φ ψ ihφ ihψ =>
    change max (isoDepth φ) (isoDepth ψ) ≤ d at he
    simp only [evalLayer, ihφ ρ (le_trans (le_max_left _ _) he),
      ihψ ρ (le_trans (le_max_right _ _) he)]
  | impE φ ψ ihφ ihψ =>
    change max (isoDepth φ) (isoDepth ψ) ≤ d at he
    simp only [evalLayer, ihφ ρ (le_trans (le_max_left _ _) he),
      ihψ ρ (le_trans (le_max_right _ _) he)]
  | iffE φ ψ ihφ ihψ =>
    change max (isoDepth φ) (isoDepth ψ) ≤ d at he
    simp only [evalLayer, ihφ ρ (le_trans (le_max_left _ _) he),
      ihψ ρ (le_trans (le_max_right _ _) he)]
  | theE s φ ihs ihφ =>
    change max (isoDepth s) (isoDepth φ) ≤ d at he
    simp only [evalLayer, ihs ρ (le_trans (le_max_left _ _) he)]
    congr 1; apply theVal_congr; intro a
    rw [ihφ (Env.cons a ρ) (le_trans (le_max_right _ _) he)]

/-- `evalAux` is independent of the depth index once `isoDepth e ≤ d`. -/
theorem evalAux_eq_of_le : ∀ {d₁ d₂ : ℕ} {ρ : Env.{u}} {e : Expr},
    isoDepth e ≤ d₁ → isoDepth e ≤ d₂ → evalAux d₁ ρ e = evalAux d₂ ρ e := by
  intro d₁
  induction d₁ with
  | zero =>
    intro d₂ ρ e h1 h2
    cases d₂ with
    | zero => rfl
    | succ d₂ =>
      exact evalLayer_congr (d := 0) (fun _ _ h ↦ absurd h (Nat.not_lt_zero _)) ρ e h1
  | succ d₁ ihd =>
    intro d₂ ρ e h1 h2
    cases d₂ with
    | zero =>
      exact (evalLayer_congr (d := 0) (fun _ _ h ↦ absurd h (Nat.not_lt_zero _)) ρ e h2).symm
    | succ d₂ =>
      exact evalLayer_congr (d := min d₁ d₂ + 1)
        (fun ρ' e' he' ↦ ihd (by omega) (by omega)) ρ e (by omega)

/-- `evalAux d` equals `eval` whenever `isoDepth e ≤ d`. -/
theorem evalAux_eq_eval {d : ℕ} {ρ : Env.{u}} {e : Expr} (h : isoDepth e ≤ d) :
    evalAux d ρ e = eval ρ e :=
  evalAux_eq_of_le h le_rfl

private noncomputable def evalPrev : ℕ → Env.{u} → Expr → SemVal.{u}
  | 0 => fun _ _ ↦ .elem (valBool false)
  | d + 1 => evalAux d

private lemma evalAux_eq_evalLayer (d : ℕ) (ρ : Env.{u}) (e : Expr) :
    evalAux d ρ e = evalLayer (evalPrev d) ρ e := by
  cases d <;> rfl

private lemma evalLayer_prev_eq_eval {d : ℕ} {ρ : Env.{u}} {e : Expr} (h : isoDepth e ≤ d) :
    evalLayer (evalPrev d) ρ e = eval ρ e := by
  rw [← evalAux_eq_evalLayer]; exact evalAux_eq_eval h

/-- Evaluation equation for variables. -/
@[simp] theorem eval_var (ρ : Env.{u}) (i : ℕ) : eval ρ (.var i) = .elem (ρ i) := by rfl

/-- Evaluation equation for `Set`. -/
@[simp] theorem eval_setType (ρ : Env.{u}) : eval ρ .setType = semSett := by rfl

/-- Evaluation equation for `Bool`. -/
@[simp] theorem eval_boolType (ρ : Env.{u}) : eval ρ .boolType = semBool := by rfl

/-- Evaluation equation for Boolean literals. -/
@[simp] theorem eval_boolLit (ρ : Env.{u}) (b : Bool) :
    eval ρ (.boolLit b) = .elem (valBool b) := by rfl

/-- Evaluation equation for `Σ`. -/
theorem eval_sigma (ρ : Env.{u}) (σ τ : Expr) :
    eval ρ (.sigma σ τ) = semSigma (eval ρ σ) (fun a ↦ eval (Env.cons a ρ) τ) := by
  have heq : eval ρ (.sigma σ τ) = evalAux (max (isoDepth σ) (isoDepth τ)) ρ (.sigma σ τ) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _)]
  congr 1; funext a; exact evalLayer_prev_eq_eval (le_max_right _ _)

/-- Evaluation equation for pairs. -/
@[simp] theorem eval_pair (ρ : Env.{u}) (u w : Expr) :
    eval ρ (.pair u w) = .elem (valPair (evalElem ρ u) (evalElem ρ w)) := by
  have heq : eval ρ (.pair u w) = evalAux (max (isoDepth u) (isoDepth w)) ρ (.pair u w) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _),
    evalLayer_prev_eq_eval (le_max_right _ _)]
  rfl

/-- Evaluation equation for `π₁`. -/
@[simp] theorem eval_fst (ρ : Env.{u}) (e : Expr) :
    eval ρ (.fst e) = .elem (fstVal (evalElem ρ e)) := by
  have heq : eval ρ (.fst e) = evalAux (isoDepth e) ρ (.fst e) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval le_rfl]; rfl

/-- Evaluation equation for `π₂`. -/
@[simp] theorem eval_snd (ρ : Env.{u}) (e : Expr) :
    eval ρ (.snd e) = .elem (sndVal (evalElem ρ e)) := by
  have heq : eval ρ (.snd e) = evalAux (isoDepth e) ρ (.snd e) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval le_rfl]; rfl

/-- Evaluation equation for `Π`. -/
theorem eval_pi (ρ : Env.{u}) (s u : Expr) :
    eval ρ (.pi s u) =
      .elem (valSet (semPiSet (unSetVal (evalElem ρ s))
        (fun a ↦ unSetVal (evalElem (Env.cons a ρ) u)))) := by
  have heq : eval ρ (.pi s u) = evalAux (max (isoDepth s) (isoDepth u)) ρ (.pi s u) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _)]
  unfold evalElem; congr 2; apply congrArg (semPiSet _); funext a
  rw [evalLayer_prev_eq_eval (le_max_right _ _)]

/-- Evaluation equation for `λ`. -/
theorem eval_lam (ρ : Env.{u}) (s e : Expr) :
    eval ρ (.lam s e) =
      .elem (mkFunVal (unSetVal (evalElem ρ s)) (fun a ↦ evalElem (Env.cons a ρ) e)) := by
  have heq : eval ρ (.lam s e) = evalAux (max (isoDepth s) (isoDepth e)) ρ (.lam s e) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _)]
  unfold evalElem; congr 1
  exact mkFunVal_congr fun a _ ↦ by rw [evalLayer_prev_eq_eval (le_max_right _ _)]

/-- Evaluation equation for application. -/
@[simp] theorem eval_app (ρ : Env.{u}) (f e : Expr) :
    eval ρ (.app f e) = .elem (appVal (evalElem ρ f) (evalElem ρ e)) := by
  have heq : eval ρ (.app f e) = evalAux (max (isoDepth f) (isoDepth e)) ρ (.app f e) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _),
    evalLayer_prev_eq_eval (le_max_right _ _)]
  rfl

/-- Evaluation equation for comprehension `S`. -/
theorem eval_sub (ρ : Env.{u}) (σ φ : Expr) :
    eval ρ (.sub σ φ) =
      semSub (eval ρ σ) (fun a ↦ eval (Env.cons a ρ) φ = .elem (valBool true)) := by
  have heq : eval ρ (.sub σ φ) = evalAux (max (isoDepth σ) (isoDepth φ)) ρ (.sub σ φ) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _)]
  congr 1; funext a; rw [evalLayer_prev_eq_eval (le_max_right _ _)]

/-- Evaluation equation for set-element equality `u = w`. -/
theorem eval_eq (ρ : Env.{u}) (u w : Expr) :
    eval ρ (.eq u w) = .elem (valProp (evalElem ρ u = evalElem ρ w)) := by
  have heq : eval ρ (.eq u w) = evalAux (max (isoDepth u) (isoDepth w)) ρ (.eq u w) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _),
    evalLayer_prev_eq_eval (le_max_right _ _)]
  rfl

/-- Evaluation equation for class-element isomorphism `n =_σ m` (`main.tex:805, 823, 826`). -/
theorem eval_isoEq (ρ : Env.{u}) (σ n m : Expr) :
    eval ρ (.isoEq σ n m) = .elem (valProp (
      let T := saTransform σ
      let nSA := evalElem (Env.cons (evalElem ρ n) ρ) T.toSA
      let mSA := evalElem (Env.cons (evalElem ρ m) ρ) T.toSA
      ∃ f ∈ idSetPowSem T.sorts (fstVal nSA) (fstVal mSA),
        evalTransport (IsoEnv.cons (IsoTree.ofSetPow T.sorts (fstVal nSA) (fstVal mSA) f)
          (IsoEnv.ofEnv ρ)) T.sig (sndVal nSA) = sndVal mSA)) := by
  let d := max (isoDepth σ) (max (isoDepth n) (isoDepth m))
  have hT := isoDepth_saTransform σ
  have hn : evalAux d ρ n = eval ρ n := evalAux_eq_eval (by omega)
  have hm : evalAux d ρ m = eval ρ m := evalAux_eq_eval (by omega)
  have hto : ∀ v, evalAux d (Env.cons v ρ) (saTransform σ).toSA =
      eval (Env.cons v ρ) (saTransform σ).toSA :=
    fun v ↦ evalAux_eq_eval (by omega)
  have htr : ∀ (θ : IsoEnv.{u}) (y : ZFSet.{u}), transportWith (evalAux d) θ (saTransform σ).sig y =
      evalTransport θ (saTransform σ).sig y := fun θ y ↦
    transportWithFuel_congr_ev (d := d)
      (fun ρ' e' he' ↦ evalAux_eq_eval he') _ θ _ y (by omega)
  change evalAux (d + 1) ρ (.isoEq σ n m) = _
  simp only [evalAux, evalLayer, evalElem, hn, hm, hto, htr]

/-- Evaluation equation for `∀`. -/
theorem eval_forallE (ρ : Env.{u}) (σ φ : Expr) :
    eval ρ (.forallE σ φ) = .elem (valProp (∀ a, bttMem a (eval ρ σ) →
      eval (Env.cons a ρ) φ = .elem (valBool true))) := by
  have heq : eval ρ (.forallE σ φ) = evalAux (max (isoDepth σ) (isoDepth φ)) ρ (.forallE σ φ) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _)]
  congr 1; apply valProp_congr
  exact forall_congr' fun a ↦ imp_congr_right fun _ ↦ by
    rw [evalLayer_prev_eq_eval (le_max_right _ _)]

/-- Evaluation equation for `∃`. -/
theorem eval_existsE (ρ : Env.{u}) (σ φ : Expr) :
    eval ρ (.existsE σ φ) = .elem (valProp (∃ a, bttMem a (eval ρ σ) ∧
      eval (Env.cons a ρ) φ = .elem (valBool true))) := by
  have heq : eval ρ (.existsE σ φ) = evalAux (max (isoDepth σ) (isoDepth φ)) ρ (.existsE σ φ) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _)]
  congr 1; apply valProp_congr
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ by
    rw [evalLayer_prev_eq_eval (le_max_right _ _)]

/-- Evaluation equation for `¬`. -/
theorem eval_notE (ρ : Env.{u}) (φ : Expr) :
    eval ρ (.notE φ) = .elem (valProp (¬ eval ρ φ = .elem (valBool true))) := by
  have heq : eval ρ (.notE φ) = evalAux (isoDepth φ) ρ (.notE φ) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval le_rfl]

/-- Evaluation equation for `∨`. -/
theorem eval_orE (ρ : Env.{u}) (φ ψ : Expr) :
    eval ρ (.orE φ ψ) = .elem (valProp (eval ρ φ = .elem (valBool true) ∨
      eval ρ ψ = .elem (valBool true))) := by
  have heq : eval ρ (.orE φ ψ) = evalAux (max (isoDepth φ) (isoDepth ψ)) ρ (.orE φ ψ) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _),
    evalLayer_prev_eq_eval (le_max_right _ _)]

/-- Evaluation equation for `∧`. -/
theorem eval_andE (ρ : Env.{u}) (φ ψ : Expr) :
    eval ρ (.andE φ ψ) = .elem (valProp (eval ρ φ = .elem (valBool true) ∧
      eval ρ ψ = .elem (valBool true))) := by
  have heq : eval ρ (.andE φ ψ) = evalAux (max (isoDepth φ) (isoDepth ψ)) ρ (.andE φ ψ) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _),
    evalLayer_prev_eq_eval (le_max_right _ _)]

/-- Evaluation equation for `⇒`. -/
theorem eval_impE (ρ : Env.{u}) (φ ψ : Expr) :
    eval ρ (.impE φ ψ) = .elem (valProp (eval ρ φ = .elem (valBool true) →
      eval ρ ψ = .elem (valBool true))) := by
  have heq : eval ρ (.impE φ ψ) = evalAux (max (isoDepth φ) (isoDepth ψ)) ρ (.impE φ ψ) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _),
    evalLayer_prev_eq_eval (le_max_right _ _)]

/-- Evaluation equation for `⇔`. -/
theorem eval_iffE (ρ : Env.{u}) (φ ψ : Expr) :
    eval ρ (.iffE φ ψ) = .elem (valProp (eval ρ φ = .elem (valBool true) ↔
      eval ρ ψ = .elem (valBool true))) := by
  have heq : eval ρ (.iffE φ ψ) = evalAux (max (isoDepth φ) (isoDepth ψ)) ρ (.iffE φ ψ) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _),
    evalLayer_prev_eq_eval (le_max_right _ _)]

/-- Evaluation equation for `The`. -/
theorem eval_theE (ρ : Env.{u}) (s φ : Expr) :
    eval ρ (.theE s φ) = .elem (theVal fun a ↦
      bttMem a (eval ρ s) ∧ eval (Env.cons a ρ) φ = .elem (valBool true)) := by
  have heq : eval ρ (.theE s φ) = evalAux (max (isoDepth s) (isoDepth φ)) ρ (.theE s φ) := rfl
  rw [heq, evalAux_eq_evalLayer, evalLayer, evalLayer_prev_eq_eval (le_max_left _ _)]
  congr 1; apply theVal_congr; intro a
  rw [evalLayer_prev_eq_eval (le_max_right _ _)]

/-- `evalTransport` when `projHead s = .boolType`. -/
theorem evalTransport_boolType (θ : IsoEnv.{u}) {s : Expr} (hs : projHead s = .boolType)
    (y : ZFSet.{u}) : evalTransport θ s y = y := by
  unfold evalTransport transportWith
  cases hn : exprSize s with
  | zero => have hp := exprSize_pos s; omega
  | succ n => simp [transportWithFuel, hs]

/-- `evalTransport` when `projHead s = .setType`. -/
theorem evalTransport_setType (θ : IsoEnv.{u}) {s : Expr} (hs : projHead s = .setType)
    (y : ZFSet.{u}) : evalTransport θ s y = y := by
  unfold evalTransport transportWith
  cases hn : exprSize s with
  | zero => have hp := exprSize_pos s; omega
  | succ n => simp [transportWithFuel, hs]

/-- `evalTransport` when `projHead s = .sigma v w`. -/
theorem evalTransport_sigma (θ : IsoEnv.{u}) {s v w : Expr} (hs : projHead s = .sigma v w)
    (y : ZFSet.{u}) :
    evalTransport θ s y =
      valPair (evalTransport θ v (fstVal y))
        (evalTransport (IsoEnv.cons (.fixed (fstVal y) (evalTransport θ v (fstVal y))) θ) w
          (sndVal y)) := by
  unfold evalTransport transportWith
  cases hn : exprSize s with
  | zero => have hp := exprSize_pos s; omega
  | succ n =>
    have hsz := exprSize_projHead_le s
    rw [hs, hn] at hsz; change exprSize v + exprSize w + 1 ≤ _ at hsz
    simp only [transportWithFuel, hs]
    have hv : transportWithFuel eval n θ v (fstVal y) =
        transportWithFuel eval (exprSize v) θ v (fstVal y) :=
      transportWithFuel_eq_of_le eval (by omega) le_rfl
    rw [hv]; congr 1; exact transportWithFuel_eq_of_le eval (by omega) le_rfl

/-- `evalTransport` when `projHead s = .pi v w`. -/
theorem evalTransport_pi (θ : IsoEnv.{u}) {s v w : Expr} (hs : projHead s = .pi v w)
    (y : ZFSet.{u}) :
    evalTransport θ s y =
      mkFunVal (unSetVal (evalElem θ.env₂ v)) fun z' ↦
        let z := invOnSet (unSetVal (evalElem θ.env₁ v)) (evalTransport θ v) z'
        evalTransport (IsoEnv.cons (.fixed z z') θ) w (appVal y z) := by
  unfold evalTransport transportWith
  cases hn : exprSize s with
  | zero => have hp := exprSize_pos s; omega
  | succ n =>
    have hsz := exprSize_projHead_le s
    rw [hs, hn] at hsz; change exprSize v + exprSize w + 1 ≤ _ at hsz
    simp only [transportWithFuel, hs, evalElem]
    apply mkFunVal_congr; intro z' _
    have htv : transportWithFuel eval n θ v = transportWithFuel eval (exprSize v) θ v := by
      funext x; exact transportWithFuel_eq_of_le eval (by omega) le_rfl
    rw [htv]; exact transportWithFuel_eq_of_le eval (by omega) le_rfl

/-- `evalTransport` ignores outer `S`-subsets. -/
theorem evalTransport_sub (θ : IsoEnv.{u}) (t φ : Expr) (y : ZFSet.{u}) :
    evalTransport θ (.sub t φ) y = evalTransport θ t y := by
  unfold evalTransport transportWith
  cases hnt : exprSize t with
  | zero => have hp := exprSize_pos t; omega
  | succ nt =>
    change transportWithFuel eval (exprSize t + exprSize φ + 1) _ _ _ = _
    simp only [transportWithFuel, projHead_sub]
    have hph := exprSize_projHead_le t
    rw [hnt] at hph
    cases h : projHead t with
    | boolType | setType => rfl
    | sigma v w =>
      dsimp only
      rw [h] at hph; change exprSize v + exprSize w + 1 ≤ _ at hph
      have hv := transportWithFuel_eq_of_le eval (n := exprSize t + exprSize φ) (m := nt)
        (θ := θ) (s := v) (y := fstVal y) (by omega) (by omega)
      rw [hv]; congr 1; exact transportWithFuel_eq_of_le eval (by omega) (by omega)
    | pi v w =>
      dsimp only
      rw [h] at hph; change exprSize v + exprSize w + 1 ≤ _ at hph
      apply mkFunVal_congr; intro z' _
      have htv : transportWithFuel eval (exprSize t + exprSize φ) θ v =
          transportWithFuel eval nt θ v := by
        funext x; exact transportWithFuel_eq_of_le eval (by omega) (by omega)
      rw [htv]; exact transportWithFuel_eq_of_le eval (by omega) (by omega)
    | _ => rfl

/-- `evalTransport` reduces to `applyIsoProj` whenever `projHead s` is not a type constructor. -/
theorem evalTransport_applyIsoProj (θ : IsoEnv.{u}) {s e' : Expr} (hs : projHead s = e')
    (hnot : e' ≠ .boolType ∧ e' ≠ .setType ∧ (∀ v w, e' ≠ .sigma v w) ∧ (∀ v w, e' ≠ .pi v w))
    (y : ZFSet.{u}) : evalTransport θ s y = applyIsoProj θ e' y := by
  unfold evalTransport transportWith
  cases hn : exprSize s with
  | zero => have hp' := exprSize_pos s; omega
  | succ n =>
    simp only [transportWithFuel, hs]
    cases e' with
    | boolType => exact absurd rfl hnot.1
    | setType => exact absurd rfl hnot.2.1
    | sigma v w => exact absurd rfl (hnot.2.2.1 v w)
    | pi v w => exact absurd rfl (hnot.2.2.2 v w)
    | _ => rfl

/-- `applyIsoProj` on `.sort`. -/
theorem applyIsoProj_sort {θ : IsoEnv.{u}} {e' : Expr} {A₁ A₂ f : ZFSet.{u}}
    (hp : isoProj θ e' = .sort A₁ A₂ f) (y : ZFSet.{u}) : applyIsoProj θ e' y = appVal f y := by
  simp [applyIsoProj, hp]

/-- `applyIsoProj` on `.fixed` or `.pair`. -/
theorem applyIsoProj_of_not_sort {θ : IsoEnv.{u}} {e' : Expr}
    (hp : ∀ A₁ A₂ f, isoProj θ e' ≠ .sort A₁ A₂ f) (y : ZFSet.{u}) :
    applyIsoProj θ e' y = y := by
  unfold applyIsoProj
  cases h : isoProj θ e' with
  | sort A₁ A₂ f => exact absurd h (hp A₁ A₂ f)
  | fixed _ _ => rfl
  | pair _ _ => rfl

/-- `evalTransport` on a sort projection expression resolving to `IsoTree.sort _ _ f`. -/
theorem evalTransport_sort (θ : IsoEnv.{u}) {s e' : Expr} {A₁ A₂ f : ZFSet.{u}}
    (hs : projHead s = e')
    (hnot : e' ≠ .boolType ∧ e' ≠ .setType ∧ (∀ v w, e' ≠ .sigma v w) ∧ (∀ v w, e' ≠ .pi v w))
    (hp : isoProj θ e' = .sort A₁ A₂ f) (y : ZFSet.{u}) :
    evalTransport θ s y = appVal f y := by
  rw [evalTransport_applyIsoProj θ hs hnot, applyIsoProj_sort hp]

/-- Shifting invariance for `transportWithFuel` given shifting invariance for `ev`. -/
private lemma transportWithFuel_shift_one {ev : Env.{u} → Expr → SemVal.{u}}
    (hev : ∀ c v (ρ : Env.{u}) e, ev (Env.insertAt c v ρ) (shift 1 c e) = ev ρ e) :
    ∀ n (c : ℕ) (t₀ : IsoTree.{u}) (θ : IsoEnv.{u}) (s : Expr) (y : ZFSet.{u}),
      transportWithFuel ev n
        (fun i ↦ if i < c then θ i else if i = c then t₀ else θ (i - 1))
        (shift 1 c s) y =
      transportWithFuel ev n θ s y := by
  have hip : ∀ c (t₀ : IsoTree.{u}) (θ : IsoEnv.{u}) e,
      isoProj (fun i ↦ if i < c then θ i else if i = c then t₀ else θ (i - 1))
        (shift 1 c e) = isoProj θ e := by
    intro c t₀ θ e
    induction e with
    | var i =>
      by_cases h : c ≤ i
      · have h1 : ¬ i + 1 < c := by omega
        have h2 : i + 1 ≠ c := by omega
        simp [h, h1, h2]
      · have h1 : i < c := by omega
        simp [h, h1]
    | pair a b iha ihb => simp [iha, ihb]
    | fst e ihe => simp [ihe]
    | snd e ihe => simp [ihe]
    | _ => rfl
  intro n; induction n with
  | zero => intros; rfl
  | succ n ihn =>
    intro c t₀ θ s y
    let θ' : IsoEnv.{u} := fun i ↦ if i < c then θ i else if i = c then t₀ else θ (i - 1)
    have he1 : θ'.env₁ = Env.insertAt c t₀.val₁ θ.env₁ := by
      funext i; simp only [IsoEnv.env₁, Env.insertAt, θ']; split_ifs <;> rfl
    have he2 : θ'.env₂ = Env.insertAt c t₀.val₂ θ.env₂ := by
      funext i; simp only [IsoEnv.env₂, Env.insertAt, θ']; split_ifs <;> rfl
    have hcons : ∀ t : IsoTree.{u},
        IsoEnv.cons t θ' =
        (fun i ↦ if i < c + 1 then IsoEnv.cons t θ i
          else if i = c + 1 then t₀ else IsoEnv.cons t θ (i - 1)) := by
      intro t; funext i; cases i with
      | zero => simp [IsoEnv.cons]
      | succ i =>
        by_cases h1 : i < c
        · simp [IsoEnv.cons, θ', h1]
        · by_cases h2 : i = c
          · subst h2; simp [IsoEnv.cons, θ']
          · cases i with
            | zero => omega
            | succ j => simp [IsoEnv.cons, θ', h1, h2]
    simp only [transportWithFuel, projHead_shift_one]
    cases hs : projHead s with
    | boolType | setType => rfl
    | sigma a b =>
      rw [shift_sigma]; dsimp only
      have ha := ihn c t₀ θ a (fstVal y)
      change transportWithFuel ev n θ' (shift 1 c a) (fstVal y) = _ at ha
      rw [ha]; congr 1; rw [hcons]
      exact ihn (c + 1) t₀ (IsoEnv.cons _ θ) b (sndVal y)
    | pi a b =>
      rw [show shift 1 c (.pi a b) = .pi (shift 1 c a) (shift 1 (c + 1) b) from rfl]; dsimp only
      have hV1 : ev θ'.env₁ (shift 1 c a) = ev θ.env₁ a := by
        rw [he1]; exact hev c t₀.val₁ θ.env₁ a
      have hV2 : ev θ'.env₂ (shift 1 c a) = ev θ.env₂ a := by
        rw [he2]; exact hev c t₀.val₂ θ.env₂ a
      rw [hV1, hV2]
      apply mkFunVal_congr; intro z' _
      have hta : transportWithFuel ev n θ' (shift 1 c a) = transportWithFuel ev n θ a := by
        funext x; exact ihn c t₀ θ a x
      rw [hta, hcons]
      exact ihn (c + 1) t₀ (IsoEnv.cons _ θ) b _
    | var i =>
      dsimp only [applyIsoProj]
      exact congrArg (fun t ↦ match t with | .sort _ _ f => appVal f y | _ => y)
        (hip c t₀ θ (.var i))
    | pair a b =>
      dsimp only [applyIsoProj]
      exact congrArg (fun t ↦ match t with | .sort _ _ f => appVal f y | _ => y)
        (hip c t₀ θ (.pair a b))
    | fst e =>
      dsimp only [applyIsoProj]
      exact congrArg (fun t ↦ match t with | .sort _ _ f => appVal f y | _ => y)
        (hip c t₀ θ (.fst e))
    | snd e =>
      dsimp only [applyIsoProj]
      exact congrArg (fun t ↦ match t with | .sort _ _ f => appVal f y | _ => y)
        (hip c t₀ θ (.snd e))
    | boolLit _ | lam _ _ | app _ _ | sub _ _ | eq _ _ | isoEq _ _ _ | forallE _ _
    | existsE _ _ | notE _ | orE _ _ | andE _ _ | impE _ _ | iffE _ _ | theE _ _ => rfl

/-- Shifting invariance for `evalLayer`. -/
private lemma evalLayer_shift_one {prev : Env.{u} → Expr → SemVal.{u}}
    (hprev : ∀ c v (ρ : Env.{u}) e, prev (Env.insertAt c v ρ) (shift 1 c e) = prev ρ e) :
    ∀ c v (ρ : Env.{u}) e,
      evalLayer prev (Env.insertAt c v ρ) (shift 1 c e) = evalLayer prev ρ e := by
  intro c v ρ e
  induction e generalizing c ρ with
  | var i =>
    by_cases h : c ≤ i
    · have h1 : ¬ i + 1 < c := by omega
      have h2 : i + 1 ≠ c := by omega
      simp [evalLayer, Env.insertAt, h, h1, h2]
    · have h1 : i < c := by omega
      simp [evalLayer, Env.insertAt, h, h1]
  | setType | boolType | boolLit _ => rfl
  | sigma σ τ ihσ ihτ =>
    change evalLayer prev _ (.sigma _ _) = _; simp only [evalLayer, ihσ]
    congr 1; funext a; rw [Env.cons_insertAt]; exact ihτ (c + 1) (Env.cons a ρ)
  | pair u w ihu ihw => simp [evalLayer, ihu, ihw]
  | fst e ihe => simp [evalLayer, ihe]
  | snd e ihe => simp [evalLayer, ihe]
  | pi s u ihs ihu =>
    change evalLayer prev _ (.pi _ _) = _; simp only [evalLayer, ihs]
    congr 2; apply congrArg (semPiSet _); funext a
    rw [Env.cons_insertAt, ihu (c + 1) (Env.cons a ρ)]
  | lam s e ihs ihe =>
    change evalLayer prev _ (.lam _ _) = _; simp only [evalLayer, ihs]
    congr 1; exact mkFunVal_congr fun a _ ↦ by
      rw [Env.cons_insertAt, ihe (c + 1) (Env.cons a ρ)]
  | app f e ihf ihe => simp [evalLayer, ihf, ihe]
  | sub σ φ ihσ ihφ =>
    change evalLayer prev _ (.sub _ _) = _; simp only [evalLayer, ihσ]
    congr 1; funext a; rw [Env.cons_insertAt, ihφ (c + 1) (Env.cons a ρ)]
  | eq u w ihu ihw => simp [evalLayer, ihu, ihw]
  | isoEq σ n m _ _ _ =>
    change evalLayer prev _ (.isoEq _ _ _) = _
    simp only [evalLayer, saTransform_shift_one σ c, hprev c v ρ n, hprev c v ρ m]
    have hto : ∀ x, prev (Env.cons x (Env.insertAt c v ρ))
        (shift 1 (c + 1) (saTransform σ).toSA) =
        prev (Env.cons x ρ) (saTransform σ).toSA := fun x ↦ by
      rw [Env.cons_insertAt]; exact hprev (c + 1) v (Env.cons x ρ) _
    simp only [hto]
    congr 1; apply valProp_congr
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
    have hθ : IsoEnv.cons (IsoTree.ofSetPow (saTransform σ).sorts
        (fstVal (prev (Env.cons (prev ρ n).toElem ρ) (saTransform σ).toSA).toElem)
        (fstVal (prev (Env.cons (prev ρ m).toElem ρ) (saTransform σ).toSA).toElem) f)
        (IsoEnv.ofEnv (Env.insertAt c v ρ)) =
      (fun i ↦ if i < c + 1 then
          IsoEnv.cons (IsoTree.ofSetPow (saTransform σ).sorts
            (fstVal (prev (Env.cons (prev ρ n).toElem ρ) (saTransform σ).toSA).toElem)
            (fstVal (prev (Env.cons (prev ρ m).toElem ρ) (saTransform σ).toSA).toElem) f)
            (IsoEnv.ofEnv ρ) i
        else if i = c + 1 then .fixed v v else
          IsoEnv.cons (IsoTree.ofSetPow (saTransform σ).sorts
            (fstVal (prev (Env.cons (prev ρ n).toElem ρ) (saTransform σ).toSA).toElem)
            (fstVal (prev (Env.cons (prev ρ m).toElem ρ) (saTransform σ).toSA).toElem) f)
            (IsoEnv.ofEnv ρ) (i - 1)) := by
      funext i; cases i with
      | zero => simp
      | succ i =>
        by_cases h1 : i < c
        · simp [IsoEnv.ofEnv, Env.insertAt, h1]
        · by_cases h2 : i = c
          · subst h2; simp [IsoEnv.ofEnv, Env.insertAt]
          · cases i with
            | zero => omega
            | succ j => simp [IsoEnv.ofEnv, Env.insertAt, h1, h2]
    unfold transportWith
    rw [exprSize_shift, hθ, transportWithFuel_shift_one hprev]
  | forallE σ φ ihσ ihφ =>
    change evalLayer prev _ (.forallE _ _) = _; simp only [evalLayer, ihσ]
    congr 1; apply valProp_congr
    exact forall_congr' fun a ↦ imp_congr_right fun _ ↦ by
      rw [Env.cons_insertAt, ihφ (c + 1) (Env.cons a ρ)]
  | existsE σ φ ihσ ihφ =>
    change evalLayer prev _ (.existsE _ _) = _; simp only [evalLayer, ihσ]
    congr 1; apply valProp_congr
    exact exists_congr fun a ↦ and_congr_right fun _ ↦ by
      rw [Env.cons_insertAt, ihφ (c + 1) (Env.cons a ρ)]
  | notE φ ihφ => simp [evalLayer, ihφ]
  | orE φ ψ ihφ ihψ => simp [evalLayer, ihφ, ihψ]
  | andE φ ψ ihφ ihψ => simp [evalLayer, ihφ, ihψ]
  | impE φ ψ ihφ ihψ => simp [evalLayer, ihφ, ihψ]
  | iffE φ ψ ihφ ihψ => simp [evalLayer, ihφ, ihψ]
  | theE s φ ihs ihφ =>
    change evalLayer prev _ (.theE _ _) = _; simp only [evalLayer, ihs]
    congr 1; apply theVal_congr; intro a
    rw [Env.cons_insertAt, ihφ (c + 1) (Env.cons a ρ)]

private lemma evalAux_shift_one : ∀ d c v (ρ : Env.{u}) (e : Expr),
    evalAux d (Env.insertAt c v ρ) (shift 1 c e) = evalAux d ρ e := by
  intro d; induction d with
  | zero => exact evalLayer_shift_one (fun _ _ _ _ ↦ rfl)
  | succ d ihd => exact evalLayer_shift_one ihd

/-- `eval` agrees with `eval_shift` at arbitrary cutoff `c`. -/
theorem eval_insertAt_shift (c : ℕ) (v : ZFSet.{u}) (ρ : Env.{u}) (e : Expr) :
    eval (Env.insertAt c v ρ) (shift 1 c e) = eval ρ e := by
  unfold eval; rw [isoDepth_shift]; exact evalAux_shift_one (isoDepth e) c v ρ e

/-- Evaluation of `shift 1 0 e` in `Env.cons v ρ` equals evaluation of `e` in `ρ`. -/
@[simp] theorem eval_shift_one (v : ZFSet.{u}) (ρ : Env.{u}) (e : Expr) :
    eval (Env.cons v ρ) (shift 1 0 e) = eval ρ e := by
  rw [← Env.insertAt_zero]; exact eval_insertAt_shift 0 v ρ e

/-- Element-level shifting law. -/
@[simp] theorem evalElem_shift_one (v : ZFSet.{u}) (ρ : Env.{u}) (e : Expr) :
    evalElem (Env.cons v ρ) (shift 1 0 e) = evalElem ρ e :=
  congrArg SemVal.toElem (eval_shift_one v ρ e)

/-- Shifting invariance of `evalTransport` at arbitrary cutoff `c` under any `IsoTree` `t₀`. -/
theorem evalTransport_insertAt_shift (c : ℕ) (t₀ : IsoTree.{u}) (θ : IsoEnv.{u}) (s : Expr)
    (y : ZFSet.{u}) :
    evalTransport (fun i ↦ if i < c then θ i else if i = c then t₀ else θ (i - 1))
      (shift 1 c s) y = evalTransport θ s y := by
  unfold evalTransport transportWith
  rw [exprSize_shift]
  exact transportWithFuel_shift_one eval_insertAt_shift (exprSize s) c t₀ θ s y

/-- Shifting invariance of `evalTransport` under `IsoEnv.cons t₀ θ`. -/
@[simp] theorem evalTransport_shift_one (t₀ : IsoTree.{u}) (θ : IsoEnv.{u}) (s : Expr)
    (y : ZFSet.{u}) :
    evalTransport (IsoEnv.cons t₀ θ) (shift 1 0 s) y = evalTransport θ s y := by
  have h0 : IsoEnv.cons t₀ θ =
      fun i ↦ if i < 0 then θ i else if i = 0 then t₀ else θ (i - 1) := by
    funext i; cases i <;> simp [IsoEnv.cons]
  rw [h0]
  exact evalTransport_insertAt_shift 0 t₀ θ s y

/-- Environment satisfaction of a typing context `Γ` (`main.tex:460`). -/
@[expose] def Sat : Ctx → Env.{u} → Prop
  | [], _ => True
  | .decl ty :: Γ, ρ => Sat Γ ρ.tail ∧ bttMem (ρ 0) (eval ρ.tail ty)
  | .assume φ :: Γ, ρ => Sat Γ ρ ∧ eval ρ φ = .elem (valBool true)

/-- Soundness of `lookupVar`: if `Sat Γ ρ` and `lookupVar Γ k = some ty`, then
`bttMem (ρ k) (eval ρ ty)`. -/
theorem bttMem_of_lookupVar {Γ : Ctx} {ρ : Env.{u}} {k : ℕ} {ty : Expr}
    (hρ : Sat Γ ρ) (hl : lookupVar Γ k = some ty) :
    bttMem (ρ k) (eval ρ ty) := by
  induction Γ generalizing ρ k ty with
  | nil => cases hl
  | cons entry Γ ih =>
    cases entry with
    | decl σ =>
      cases k with
      | zero =>
        change some (shift 1 0 σ) = some ty at hl
        injection hl with hl
        subst hl
        have hcons : Env.cons (ρ 0) ρ.tail = ρ := by funext i; cases i <;> rfl
        rw [← hcons, eval_shift_one]
        exact hρ.2
      | succ k =>
        change (lookupVar Γ k).map (shift 1 0) = some ty at hl
        rw [Option.map_eq_some_iff] at hl
        obtain ⟨ty₀, hty₀, rfl⟩ := hl
        have hcons : Env.cons (ρ 0) ρ.tail = ρ := by funext i; cases i <;> rfl
        rw [← hcons, eval_shift_one]
        exact ih hρ.1 hty₀
    | assume φ =>
      exact ih hρ.1 hl

end Semantics

section SemanticsAPI

/-- `IsoTree.val₁` on `.fixed`. -/
@[simp] theorem isoTree_val₁_fixed (a b : ZFSet.{u}) : (IsoTree.fixed a b).val₁ = a := rfl

/-- `IsoTree.val₂` on `.fixed`. -/
@[simp] theorem isoTree_val₂_fixed (a b : ZFSet.{u}) : (IsoTree.fixed a b).val₂ = b := rfl

/-- `IsoTree.val₁` on `.sort`. -/
@[simp] theorem isoTree_val₁_sort (A₁ A₂ f : ZFSet.{u}) :
    (IsoTree.sort A₁ A₂ f).val₁ = valSet A₁ := rfl

/-- `IsoTree.val₂` on `.sort`. -/
@[simp] theorem isoTree_val₂_sort (A₁ A₂ f : ZFSet.{u}) :
    (IsoTree.sort A₁ A₂ f).val₂ = valSet A₂ := rfl

/-- `IsoTree.val₁` on `.pair`. -/
@[simp] theorem isoTree_val₁_pair (a b : IsoTree.{u}) :
    (IsoTree.pair a b).val₁ = valPair a.val₁ b.val₁ := rfl

/-- `IsoTree.val₂` on `.pair`. -/
@[simp] theorem isoTree_val₂_pair (a b : IsoTree.{u}) :
    (IsoTree.pair a b).val₂ = valPair a.val₂ b.val₂ := rfl

/-- `IsoTree.fst` on `.pair`. -/
theorem isoTree_fst_pair (a b : IsoTree.{u}) : (IsoTree.pair a b).fst = a := rfl

/-- `IsoTree.fst` on `.fixed`. -/
theorem isoTree_fst_fixed (a b : ZFSet.{u}) :
    (IsoTree.fixed a b).fst = .fixed (fstVal a) (fstVal b) := rfl

/-- `IsoTree.snd` on `.pair`. -/
theorem isoTree_snd_pair (a b : IsoTree.{u}) : (IsoTree.pair a b).snd = b := rfl

/-- `IsoTree.snd` on `.fixed`. -/
theorem isoTree_snd_fixed (a b : ZFSet.{u}) :
    (IsoTree.fixed a b).snd = .fixed (sndVal a) (sndVal b) := rfl

/-- Pointwise evaluation of `Env.tail`. -/
theorem Env.tail_at (ρ : Env.{u}) (n : ℕ) : ρ.tail n = ρ (n + 1) := rfl

/-- Pointwise evaluation of `Env.insertAt`. -/
theorem Env.insertAt_at (c : ℕ) (v : ZFSet.{u}) (ρ : Env.{u}) (i : ℕ) :
    Env.insertAt c v ρ i = if i < c then ρ i else if i = c then v else ρ (i - 1) := rfl

/-- Pointwise evaluation of `IsoEnv.env₁`. -/
theorem IsoEnv.env₁_at (θ : IsoEnv.{u}) (k : ℕ) : θ.env₁ k = (θ k).val₁ := rfl

/-- Pointwise evaluation of `IsoEnv.env₂`. -/
theorem IsoEnv.env₂_at (θ : IsoEnv.{u}) (k : ℕ) : θ.env₂ k = (θ k).val₂ := rfl

/-- Pointwise evaluation of `IsoEnv.ofEnv`. -/
theorem IsoEnv.ofEnv_at (ρ : Env.{u}) (k : ℕ) : IsoEnv.ofEnv ρ k = .fixed (ρ k) (ρ k) := rfl

/-- Pointwise evaluation of `IsoEnv.symm`. -/
theorem IsoEnv.symm_at (θ : IsoEnv.{u}) (k : ℕ) : θ.symm k = (θ k).symm := rfl

/-- Pointwise evaluation of `IsoEnv.trans`. -/
theorem IsoEnv.trans_at (θ₁ θ₂ : IsoEnv.{u}) (k : ℕ) :
    (θ₁.trans θ₂) k = (θ₁ k).trans (θ₂ k) := rfl

/-- `IsoEnv.cons` at index `0`. -/
theorem IsoEnv.cons_zero (t : IsoTree.{u}) (θ : IsoEnv.{u}) : IsoEnv.cons t θ 0 = t := rfl

/-- `IsoEnv.cons` at successor index. -/
theorem IsoEnv.cons_succ (t : IsoTree.{u}) (θ : IsoEnv.{u}) (k : ℕ) :
    IsoEnv.cons t θ (k + 1) = θ k := rfl

/-- `isoProj` on `.var`. -/
theorem isoProj_var (θ : IsoEnv.{u}) (k : ℕ) : isoProj θ (.var k) = θ k := rfl

/-- `isoProj` on `.pair`. -/
theorem isoProj_pair (θ : IsoEnv.{u}) (a b : Expr) :
    isoProj θ (.pair a b) = .pair (isoProj θ a) (isoProj θ b) := rfl

/-- `isoProj` on `.fst`. -/
theorem isoProj_fst (θ : IsoEnv.{u}) (e : Expr) : isoProj θ (.fst e) = (isoProj θ e).fst := rfl

/-- `isoProj` on `.snd`. -/
theorem isoProj_snd (θ : IsoEnv.{u}) (e : Expr) : isoProj θ (.snd e) = (isoProj θ e).snd := rfl

/-- `idSetPowSem` at `0`. -/
theorem idSetPowSem_zero (A₁ A₂ : ZFSet.{u}) :
    idSetPowSem 0 A₁ A₂ = semBijSet (unSetVal A₁) (unSetVal A₂) := rfl

/-- `idSetPowSem` at `n + 1`. -/
theorem idSetPowSem_succ (n : ℕ) (A₁ A₂ : ZFSet.{u}) :
    idSetPowSem (n + 1) A₁ A₂ =
      semSigmaSet (semBijSet (unSetVal (fstVal A₁)) (unSetVal (fstVal A₂)))
        (fun _ ↦ idSetPowSem n (sndVal A₁) (sndVal A₂)) := rfl

/-- `IsoTree.ofSetPow` at `0`. -/
theorem isoTree_ofSetPow_zero (A₁ A₂ f : ZFSet.{u}) :
    IsoTree.ofSetPow 0 A₁ A₂ f = .sort (unSetVal A₁) (unSetVal A₂) f := rfl

/-- `IsoTree.ofSetPow` at `n + 1`. -/
theorem isoTree_ofSetPow_succ (n : ℕ) (A₁ A₂ f : ZFSet.{u}) :
    IsoTree.ofSetPow (n + 1) A₁ A₂ f =
      .pair (.sort (unSetVal (fstVal A₁)) (unSetVal (fstVal A₂)) (fstVal f))
        (IsoTree.ofSetPow n (sndVal A₁) (sndVal A₂) (sndVal f)) := rfl

/-- `evalElem` on `.var`. -/
@[simp] theorem evalElem_var (ρ : Env.{u}) (i : ℕ) : evalElem ρ (.var i) = ρ i := by
  simp [evalElem]

/-- `evalElem` on `.boolLit`. -/
@[simp] theorem evalElem_boolLit (ρ : Env.{u}) (b : Bool) :
    evalElem ρ (.boolLit b) = valBool b := by
  simp [evalElem]

/-- `evalElem` on `.pair`. -/
@[simp] theorem evalElem_pair (ρ : Env.{u}) (u w : Expr) :
    evalElem ρ (.pair u w) = valPair (evalElem ρ u) (evalElem ρ w) := by
  simp [evalElem]

/-- `evalElem` on `.fst`. -/
@[simp] theorem evalElem_fst (ρ : Env.{u}) (e : Expr) :
    evalElem ρ (.fst e) = fstVal (evalElem ρ e) := by
  simp [evalElem]

/-- `evalElem` on `.snd`. -/
@[simp] theorem evalElem_snd (ρ : Env.{u}) (e : Expr) :
    evalElem ρ (.snd e) = sndVal (evalElem ρ e) := by
  simp [evalElem]

/-- `evalElem` on `.app`. -/
@[simp] theorem evalElem_app (ρ : Env.{u}) (f e : Expr) :
    evalElem ρ (.app f e) = appVal (evalElem ρ f) (evalElem ρ e) := by
  simp [evalElem]

/-- `evalElem` on `.lam`. -/
theorem evalElem_lam (ρ : Env.{u}) (s e : Expr) :
    evalElem ρ (.lam s e) =
      mkFunVal (unSetVal (evalElem ρ s)) (fun a ↦ evalElem (Env.cons a ρ) e) := by
  simp [evalElem, eval_lam]

/-- `evalElem` on `.theE`. -/
theorem evalElem_theE (ρ : Env.{u}) (s φ : Expr) :
    evalElem ρ (.theE s φ) =
      theVal (fun a ↦ bttMem a (eval ρ s) ∧ eval (Env.cons a ρ) φ = .elem (valBool true)) := by
  simp [evalElem, eval_theE]

/-- `evalElem` equals `(eval ρ e).toElem`. -/
theorem evalElem_eq_toElem (ρ : Env.{u}) (e : Expr) : evalElem ρ e = (eval ρ e).toElem := rfl

/-- `evalElem` when `eval ρ e = .elem v`. -/
theorem evalElem_of_eval_elem {ρ : Env.{u}} {e : Expr} {v : ZFSet.{u}}
    (h : eval ρ e = .elem v) : evalElem ρ e = v := by
  rw [evalElem, h, SemVal.toElem_elem]

/-- `Sat` on an extended declaration context with `Env.cons`. -/
@[simp] theorem sat_cons_decl {Γ : Ctx} {σ : Expr} {a : ZFSet.{u}} {ρ : Env.{u}} :
    Sat (.decl σ :: Γ) (Env.cons a ρ) ↔ Sat Γ ρ ∧ bttMem a (eval ρ σ) := by
  simp [Sat]

/-- `Sat` on an assumed formula context. -/
theorem sat_cons_assume {Γ : Ctx} {φ : Expr} {ρ : Env.{u}} :
    Sat (.assume φ :: Γ) ρ ↔ Sat Γ ρ ∧ eval ρ φ = .elem (valBool true) := Iff.rfl

end SemanticsAPI

end Papers.arxiv_2104_08958
