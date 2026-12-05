module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Peñaloza, "An Upper Bound for
   Provenance in ELHr", arXiv:2108.12774, https://arxiv.org/abs/2108.12774. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12774.Normalization
public import Papers.arxiv_2108_12774.WeightedAutomaton
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
# Binary Encodings, Decision Problems, and Polynomial-Time Normalization for $\mathcal{ELH}^r$

This module defines standard binary encodings (`Turing.MultiTapeTM`) for normalized and arbitrary
annotated $\mathcal{ELH}^r$ TBoxes and provenance queries, states the decision problems of
Theorems 4 and 5 of `arXiv:2108.12774`, and proves that structural normalization (`normalizeTBox`)
yields polynomial-time many-one reductions (`Cslib.Complexity.PolyTimeReducible`) from arbitrary
annotated $\mathcal{ELH}^r$ TBoxes to normalized ones under both commutative Trio and
non-commutative left-absorbing semantics.

## Main definitions

* `encNormAxiom`, `encNormTBox`, `encConceptExpr`, `encAxiom`, `encAnnotatedTBox`: binary encodings
  of $\mathcal{ELH}^r$ syntax.
* `NormProvQuery`, `ProvQuery`, `encNormProvQuery`, `encProvQuery`: normalized and general
  provenance query instances `(T, (A₀, B₀), m)`.
* `CommProvenanceNorm`, `CommProvenance`: commutative Trio provenance decision problems
  (Theorem 4).
* `LAProvenanceNorm`, `LAProvenance`, `LAProvenanceMon`: non-commutative left-absorbing provenance
  decision problems (Theorem 5).
* `normalizeQuery`: normalization reduction from `ProvQuery` to `NormProvQuery`.
* `conceptsList`, `rolesList`, `orderStepAnn`: shared polynomial-time helpers for the provenance
  dynamic programs.

## Main results

* `computableInPolyTime_normalizeQuery`: `normalizeQuery` is computable in polynomial time.
* `polyTimeReducible_commProvenance`, `polyTimeReducible_laProvenance`: polynomial-time many-one
  reductions from arbitrary annotated $\mathcal{ELH}^r$ TBoxes to normalized ones.
* `orderStepAnn_eq_true_iff`: exact equivalence between `orderStepAnn` and `orderNFA` transitions
  on annotation words.
-/

public section

namespace Papers.arxiv_2108_12774

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Binary Encodings of $\mathcal{ELH}^r$ Syntax -/

/-- Reverse-Polish token alphabet for lossless encoding of arbitrary `ConceptExpr` trees. -/
inductive ConceptToken where
  | top : ConceptToken
  | name (A : ℕ) : ConceptToken
  | and : ConceptToken
  | existsRole (R : ℕ) : ConceptToken
  deriving DecidableEq

/-- Flat tagged-pair code for `ConceptToken` (tag in unary `0..3`, payload in binary `ℕ`). -/
@[expose] def ConceptToken.toCode : ConceptToken → ℕ × ℕ
  | .top => (0, 0)
  | .name A => (1, A)
  | .and => (2, 0)
  | .existsRole R => (3, R)

theorem ConceptToken.toCode_injective : Function.Injective ConceptToken.toCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [ConceptToken.toCode]

/-- Binary encoding of `ConceptToken`. -/
@[expose] def encConceptToken : ConceptToken ↪ List Bool :=
  ⟨fun t => encPair encUnary encNat t.toCode,
    (encPair encUnary encNat).injective.comp ConceptToken.toCode_injective⟩

/-- Reverse-Polish (postfix) serialization of a `ConceptExpr`. -/
@[expose] def ConceptExpr.toRPN : ConceptExpr → List ConceptToken
  | .top => [.top]
  | .name A => [.name A]
  | .and C₁ C₂ => C₁.toRPN ++ C₂.toRPN ++ [.and]
  | .existsRole R C => C.toRPN ++ [.existsRole R]

private def evalRPNStep (stk : List ConceptExpr) : ConceptToken → List ConceptExpr
  | .top => .top :: stk
  | .name A => .name A :: stk
  | .and =>
      match stk with
      | c₂ :: c₁ :: rest => .and c₁ c₂ :: rest
      | _ => stk
  | .existsRole R =>
      match stk with
      | c :: rest => .existsRole R c :: rest
      | _ => stk

private theorem evalRPN_toRPN (C : ConceptExpr) (stk : List ConceptExpr) :
    C.toRPN.foldl evalRPNStep stk = C :: stk := by
  induction C generalizing stk with
  | top => rfl
  | name A => rfl
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [ConceptExpr.toRPN, List.foldl_append, ih₁, ih₂, List.foldl_cons, List.foldl_nil,
      evalRPNStep]
  | existsRole R C ih =>
    simp only [ConceptExpr.toRPN, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      evalRPNStep]

theorem ConceptExpr.toRPN_injective : Function.Injective ConceptExpr.toRPN := by
  intro C₁ C₂ h
  have h1 := congrArg (fun l => l.foldl evalRPNStep []) h
  rw [evalRPN_toRPN, evalRPN_toRPN] at h1
  exact (List.cons.inj h1).1

/-- Binary encoding of `ConceptExpr` via Reverse-Polish token lists. -/
@[expose] def encConceptExpr : ConceptExpr ↪ List Bool :=
  ⟨fun C => encList encConceptToken C.toRPN,
    (encList encConceptToken).injective.comp ConceptExpr.toRPN_injective⟩

/-- Tagged-pair code for `RhsExpr` (`false` for concept name, `true` for existential). -/
@[expose] def RhsExpr.toCode : RhsExpr → Bool × ℕ
  | .name A => (false, A)
  | .existsSome R => (true, R)

theorem RhsExpr.toCode_injective : Function.Injective RhsExpr.toCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [RhsExpr.toCode]

/-- Binary encoding of `RhsExpr`. -/
@[expose] def encRhsExpr : RhsExpr ↪ List Bool :=
  ⟨fun D => encPair encBool encNat D.toCode,
    (encPair encBool encNat).injective.comp RhsExpr.toCode_injective⟩

/-- Flat tuple code for `NormAxiom`. -/
abbrev NormAxiomCode := (ℕ × OptConcept) × (OptConcept × ℕ)

/-- Encoding of `NormAxiomCode` using unary tag `0..5` and binary `ℕ` names. -/
abbrev encNormAxiomCode : NormAxiomCode ↪ List Bool :=
  encPair (encPair encUnary (encOption encNat)) (encPair (encOption encNat) encNat)

/-- Lossless tuple serialization of `NormAxiom`. -/
@[expose] def NormAxiom.toCode : NormAxiom → NormAxiomCode
  | .subConcept lhs rhs => ((0, lhs), (none, rhs))
  | .andSub l₁ l₂ rhs => ((1, l₁), (l₂, rhs))
  | .existsSub r f rhs => ((2, some r), (f, rhs))
  | .subExists lhs r => ((3, lhs), (none, r))
  | .roleSub r s => ((4, some r), (none, s))
  | .ranSub r a => ((5, some r), (none, a))

@[simp] theorem NormAxiom.toCode_subConcept (l : OptConcept) (r : ℕ) :
    (NormAxiom.subConcept l r).toCode = ((0, l), (none, r)) := rfl
@[simp] theorem NormAxiom.toCode_andSub (l₁ l₂ : OptConcept) (r : ℕ) :
    (NormAxiom.andSub l₁ l₂ r).toCode = ((1, l₁), (l₂, r)) := rfl
@[simp] theorem NormAxiom.toCode_existsSub (s : ℕ) (f : OptConcept) (r : ℕ) :
    (NormAxiom.existsSub s f r).toCode = ((2, some s), (f, r)) := rfl
@[simp] theorem NormAxiom.toCode_subExists (l : OptConcept) (s : ℕ) :
    (NormAxiom.subExists l s).toCode = ((3, l), (none, s)) := rfl
@[simp] theorem NormAxiom.toCode_roleSub (r s : ℕ) :
    (NormAxiom.roleSub r s).toCode = ((4, some r), (none, s)) := rfl
@[simp] theorem NormAxiom.toCode_ranSub (r a : ℕ) :
    (NormAxiom.ranSub r a).toCode = ((5, some r), (none, a)) := rfl

theorem NormAxiom.toCode_injective : Function.Injective NormAxiom.toCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [NormAxiom.toCode]

/-- Binary encoding of `NormAxiom`. -/
@[expose] def encNormAxiom : NormAxiom ↪ List Bool :=
  ⟨fun ax => encNormAxiomCode ax.toCode,
    encNormAxiomCode.injective.comp NormAxiom.toCode_injective⟩

/-- Binary encoding of `Annotation`. -/
abbrev encAnnotation : Annotation ↪ List Bool :=
  encOption encNat

/-- Binary encoding of `NormTBox`. -/
abbrev encNormTBox : NormTBox ↪ List Bool :=
  encList (encPair encNormAxiom encAnnotation)

/-- Flat code type for general `Axiom` (tag `0` = GCI, `1` = RI, `2` = RR). -/
abbrev AxiomCode := ℕ × (List ConceptToken × (Bool × ℕ))

/-- Encoding of `AxiomCode`. -/
abbrev encAxiomCode : AxiomCode ↪ List Bool :=
  encPair encUnary (encPair (encList encConceptToken) (encPair encBool encNat))

/-- Lossless serialization of a general $\mathcal{ELH}^r$ `Axiom`. -/
@[expose] def Axiom.toCode : Axiom → AxiomCode
  | .gci C D => (0, (C.toRPN, D.toCode))
  | .ri R S => (1, ([.name R], (false, S)))
  | .rr R A => (2, ([.name R], (false, A)))

theorem Axiom.toCode_injective : Function.Injective Axiom.toCode := by
  intro a b h
  cases a <;> cases b <;> simp only [Axiom.toCode, Prod.mk.injEq] at h
  · exact congrArg₂ Axiom.gci (ConceptExpr.toRPN_injective h.2.1) (RhsExpr.toCode_injective h.2.2)
  all_goals simp_all

/-- Binary encoding of general `Axiom`. -/
@[expose] def encAxiom : Axiom ↪ List Bool :=
  ⟨fun ax => encAxiomCode ax.toCode,
    encAxiomCode.injective.comp Axiom.toCode_injective⟩

/-- Binary encoding of general `AnnotatedTBox`. -/
abbrev encAnnotatedTBox : AnnotatedTBox ↪ List Bool :=
  encList (encPair encAxiom encAnnotation)

/-- Binary encoding of `LeftAbsorbMonomial` via its canonical duplicate-free word. -/
@[expose] def encLeftAbsorbMonomial : LeftAbsorbMonomial ↪ List Bool :=
  ⟨fun m => encList encNat m.word,
    (encList encNat).injective.comp fun _ _ h => LeftAbsorbMonomial.ext h⟩

/-! ### Provenance Decision Problems (Theorems 4 and 5) -/

/-- A provenance query `(T, (A₀, B₀), m)` on a normalized TBox `T`, where `m : List ℕ` lists the
variables of the queried monomial. -/
abbrev NormProvQuery := NormTBox × ((ℕ × ℕ) × List ℕ)

/-- A provenance query `(T, (A₀, B₀), m)` on an arbitrary annotated $\mathcal{ELH}^r$ TBox `T`. -/
abbrev ProvQuery := AnnotatedTBox × ((ℕ × ℕ) × List ℕ)

/-- Binary encoding of `NormProvQuery`. -/
abbrev encNormProvQuery : NormProvQuery ↪ List Bool :=
  encPair encNormTBox (encPair (encPair encNat encNat) (encList encNat))

theorem length_encList_le_encNormProvQuery (q : NormProvQuery) :
    (encList encNat q.2.2).length ≤ (encNormProvQuery q).length := by
  simp only [encNormProvQuery, length_encPair]; omega

/-- Binary encoding of `ProvQuery`. -/
abbrev encProvQuery : ProvQuery ↪ List Bool :=
  encPair encAnnotatedTBox (encPair (encPair encNat encNat) (encList encNat))

/-- Binary encoding of `AnnotatedTBox × ((ℕ × ℕ) × LeftAbsorbMonomial)`. -/
abbrev encProvQueryLA :
    (AnnotatedTBox × ((ℕ × ℕ) × LeftAbsorbMonomial)) ↪ List Bool :=
  encPair encAnnotatedTBox (encPair (encPair encNat encNat) encLeftAbsorbMonomial)

/-- Commutative Trio provenance decision problem on normalized $\mathcal{ELH}^r$ TBoxes
(Theorem 4, normalized form): `(T, (A₀, B₀), m)` such that `T ⊨ (A₀ ⊑ B₀, [m]_Trio)`. -/
@[expose] def CommProvenanceNorm : Set NormProvQuery :=
  { q | NormEntails q.1 (.gci (.name q.2.1.1) (.name q.2.1.2)) (trioRep q.2.2) }

/-- Commutative Trio provenance decision problem on arbitrary annotated $\mathcal{ELH}^r$ TBoxes
(Theorem 4, `main.tex:1159-1161`). -/
@[expose] def CommProvenance : Set ProvQuery :=
  { q | Entails q.1 (.gci (.name q.2.1.1) (.name q.2.1.2)) (trioRep q.2.2) }

/-- Non-commutative left-absorbing provenance decision problem on normalized $\mathcal{ELH}^r$
TBoxes (Theorem 5, normalized form): `(T, (A₀, B₀), m)` such that
`T ⊨_LA (A₀ ⊑ B₀, [m]_LA)`. -/
@[expose] def LAProvenanceNorm : Set NormProvQuery :=
  { q | NormEntailsLA q.1 (.gci (.name q.2.1.1) (.name q.2.1.2)) (leftAbsorbRep q.2.2) }

/-- Non-commutative left-absorbing provenance decision problem on arbitrary annotated
$\mathcal{ELH}^r$ TBoxes (Theorem 5, `main.tex:1195-1197`). -/
@[expose] def LAProvenance : Set ProvQuery :=
  { q | EntailsLA q.1 (.gci (.name q.2.1.1) (.name q.2.1.2)) (leftAbsorbRep q.2.2) }

/-- Equivalent formulation of Theorem 5 taking a canonical `LeftAbsorbMonomial` directly. -/
@[expose] def LAProvenanceMon : Set (AnnotatedTBox × ((ℕ × ℕ) × LeftAbsorbMonomial)) :=
  { q | EntailsLA q.1 (.gci (.name q.2.1.1) (.name q.2.1.2)) q.2.2 }

/-! ### Polynomial-Time Helpers for Code Encodings -/

theorem computableInPolyTime_of_enc_eq {α β γ : Type*} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime f encA encB) (h : ∀ a, encC (g a) = encB (f a)) :
    ComputableInPolyTime g encA encC := by
  rcases hf with ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩
  exact ⟨t, s, ht, hs, k, S, hfin, tm, fun a => by rw [h a]; exact htm a⟩

@[fun_prop]
theorem computableInPolyTime_normAxiom_toCode :
    ComputableInPolyTime NormAxiom.toCode encNormAxiom encNormAxiomCode :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_conceptToken_toCode :
    ComputableInPolyTime ConceptToken.toCode encConceptToken (encPair encUnary encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_axiom_toCode :
    ComputableInPolyTime Axiom.toCode encAxiom encAxiomCode :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_normAxiom_subConcept {γ : Type} {encIn : γ ↪ List Bool}
    {lhs : γ → OptConcept} {rhs : γ → ℕ}
    (hlhs : ComputableInPolyTime lhs encIn (encOption encNat))
    (hrhs : ComputableInPolyTime rhs encIn encNat) :
    ComputableInPolyTime (fun x => NormAxiom.subConcept (lhs x) (rhs x)) encIn encNormAxiom :=
  computableInPolyTime_of_enc_eq (encB := encNormAxiomCode)
    (f := fun x : γ => ((0, lhs x), (none, rhs x))) (by unfold encNormAxiomCode; fun_prop)
    (fun _ => rfl)

@[fun_prop]
theorem computableInPolyTime_normAxiom_andSub {γ : Type} {encIn : γ ↪ List Bool}
    {l₁ l₂ : γ → OptConcept} {rhs : γ → ℕ}
    (hl₁ : ComputableInPolyTime l₁ encIn (encOption encNat))
    (hl₂ : ComputableInPolyTime l₂ encIn (encOption encNat))
    (hrhs : ComputableInPolyTime rhs encIn encNat) :
    ComputableInPolyTime (fun x => NormAxiom.andSub (l₁ x) (l₂ x) (rhs x)) encIn encNormAxiom :=
  computableInPolyTime_of_enc_eq (encB := encNormAxiomCode)
    (f := fun x : γ => ((1, l₁ x), (l₂ x, rhs x))) (by unfold encNormAxiomCode; fun_prop)
    (fun _ => rfl)

@[fun_prop]
theorem computableInPolyTime_normAxiom_existsSub {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → ℕ} {f : γ → OptConcept} {rhs : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat)
    (hf : ComputableInPolyTime f encIn (encOption encNat))
    (hrhs : ComputableInPolyTime rhs encIn encNat) :
    ComputableInPolyTime (fun x => NormAxiom.existsSub (r x) (f x) (rhs x)) encIn encNormAxiom :=
  computableInPolyTime_of_enc_eq (encB := encNormAxiomCode)
    (f := fun x : γ => ((2, some (r x)), (f x, rhs x))) (by unfold encNormAxiomCode; fun_prop)
    (fun _ => rfl)

@[fun_prop]
theorem computableInPolyTime_normAxiom_subExists {γ : Type} {encIn : γ ↪ List Bool}
    {lhs : γ → OptConcept} {r : γ → ℕ}
    (hlhs : ComputableInPolyTime lhs encIn (encOption encNat))
    (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun x => NormAxiom.subExists (lhs x) (r x)) encIn encNormAxiom :=
  computableInPolyTime_of_enc_eq (encB := encNormAxiomCode)
    (f := fun x : γ => ((3, lhs x), (none, r x))) (by unfold encNormAxiomCode; fun_prop)
    (fun _ => rfl)

@[fun_prop]
theorem computableInPolyTime_normAxiom_roleSub {γ : Type} {encIn : γ ↪ List Bool}
    {r s : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat)
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun x => NormAxiom.roleSub (r x) (s x)) encIn encNormAxiom :=
  computableInPolyTime_of_enc_eq (encB := encNormAxiomCode)
    (f := fun x : γ => ((4, some (r x)), (none, s x))) (by unfold encNormAxiomCode; fun_prop)
    (fun _ => rfl)

@[fun_prop]
theorem computableInPolyTime_normAxiom_ranSub {γ : Type} {encIn : γ ↪ List Bool}
    {r a : γ → ℕ}
    (hr : ComputableInPolyTime r encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => NormAxiom.ranSub (r x) (a x)) encIn encNormAxiom :=
  computableInPolyTime_of_enc_eq (encB := encNormAxiomCode)
    (f := fun x : γ => ((5, some (r x)), (none, a x))) (by unfold encNormAxiomCode; fun_prop)
    (fun _ => rfl)

/-! ### Polynomial-Time Normalization Reduction (`ProvQuery → NormProvQuery`) -/

/-- Normalization map lifting a general `ProvQuery` to an equivalent `NormProvQuery`. -/
@[expose] def normalizeQuery (q : ProvQuery) : NormProvQuery :=
  (normalizeTBox q.1 q.2.1.1 q.2.1.2, q.2)

private def rpnConcepts (toks : List ConceptToken) : List ℕ :=
  toks.flatMap fun t =>
    let c := t.toCode
    if c.1 == 1 then [c.2] else []

private theorem rpnConcepts_toRPN (C : ConceptExpr) :
    rpnConcepts C.toRPN = C.concepts := by
  induction C with
  | top | name _ => rfl
  | and _ _ ih₁ ih₂ =>
    simp [ConceptExpr.toRPN, rpnConcepts, ConceptToken.toCode, List.flatMap_append, ← ih₁, ← ih₂]
  | existsRole _ _ ih =>
    simp [ConceptExpr.toRPN, rpnConcepts, ConceptToken.toCode, List.flatMap_append, ← ih]

private def axiomCodeConcepts (c : AxiomCode) : List ℕ :=
  if c.1 == 0 then
    rpnConcepts c.2.1 ++ (if c.2.2.1 then [] else [c.2.2.2])
  else if c.1 == 2 then
    [c.2.2.2]
  else []

private theorem axiomCodeConcepts_toCode (ax : Axiom) :
    axiomCodeConcepts ax.toCode = ax.concepts := by
  cases ax with
  | gci C D =>
    cases D <;> simp [Axiom.toCode, RhsExpr.toCode, axiomCodeConcepts, rpnConcepts_toRPN]
  | ri _ _ | rr _ _ => rfl

private theorem computableInPolyTime_binaryMax :
    ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat := by
  have h : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if decide (p.1 ≤ p.2) then p.2 else p.1 := by
    funext ⟨a, b⟩
    by_cases hab : a ≤ b
    · simp [hab]
    · simp [hab, Nat.le_of_not_le hab]
  rw [h]
  fun_prop

private theorem computableInPolyTime_freshAbove :
    ComputableInPolyTime freshAbove (encList encNat) encNat := by
  have hfold : ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
    apply ComputableInPolyTime.foldl' (encA := encNat) (encB := encNat) (encL := encList encNat)
      ComputableInPolyTime.id' (ComputableInPolyTime.const 0) computableInPolyTime_binaryMax
      (B := fun l => (encList encNat l).length) PolyBounded.self
    intro l i _
    have hstep : ∀ (xs : List ℕ) (acc : ℕ),
        (encNat acc).length ≤ (encList encNat l).length →
        (∀ x ∈ xs, (encNat x).length ≤ (encList encNat l).length) →
        (encNat (xs.foldl max acc)).length ≤ (encList encNat l).length := by
      intro xs
      induction xs with
      | nil => intro acc hacc _; exact hacc
      | cons a rest ih =>
        intro acc hacc hall
        apply ih
        · by_cases hle : acc ≤ a
          · rw [max_eq_right hle]; exact hall a List.mem_cons_self
          · rw [max_eq_left (Nat.le_of_not_le hle)]; exact hacc
        · intro x hx; exact hall x (List.mem_cons_of_mem a hx)
    refine hstep (l.take i) 0 (by simp) (fun x hx => ?_)
    exact SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
      l x (List.mem_of_mem_take hx)
  change ComputableInPolyTime (fun l : List ℕ => l.foldl max 0 + 1) (encList encNat) encNat
  exact ComputableInPolyTime.binary_add' hfold (ComputableInPolyTime.const 1)

private def rpnNormStep (st : (List OptConcept × NormTBox) × ℕ) (tok : ConceptToken) :
    (List OptConcept × NormTBox) × ℕ :=
  let c := tok.toCode
  let stk := st.1.1
  let acc := st.1.2
  let n := st.2
  if c.1 == 0 then
    ((none :: stk, acc), n)
  else if c.1 == 1 then
    ((some c.2 :: stk, acc), n)
  else if c.1 == 2 then
    let o₂ := stk.headD none
    let o₁ := stk.tail.headD none
    let rest := stk.tail.tail
    ((some n :: rest, acc ++ [(.andSub o₁ o₂ n, none)]), n + 1)
  else
    let o := stk.headD none
    let rest := stk.tail
    ((some n :: rest, acc ++ [(.existsSub c.2 o n, none)]), n + 1)

private theorem rpnNormStep_foldl_toRPN (C : ConceptExpr)
    (stk : List OptConcept) (acc : NormTBox) (n : ℕ) :
    let res := normalizeConcept n C
    C.toRPN.foldl rpnNormStep ((stk, acc), n) =
      ((res.1 :: stk, acc ++ res.2.1), res.2.2) := by
  induction C generalizing stk acc n with
  | top => simp [ConceptExpr.toRPN, rpnNormStep, ConceptToken.toCode]
  | name A => simp [ConceptExpr.toRPN, rpnNormStep, ConceptToken.toCode]
  | and C₁ C₂ ih₁ ih₂ =>
    simp only [ConceptExpr.toRPN, List.foldl_append, ih₁, ih₂, List.foldl_cons, List.foldl_nil,
      rpnNormStep, ConceptToken.toCode, beq_self_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, normalizeConcept_and, List.append_assoc]
    rfl
  | existsRole R C ih =>
    simp only [ConceptExpr.toRPN, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      rpnNormStep, ConceptToken.toCode, List.headD_cons, List.tail_cons,
      normalizeConcept_existsRole, List.append_assoc]
    rfl

private def rpnNormFold (p : List ConceptToken × ℕ) : (List OptConcept × NormTBox) × ℕ :=
  p.1.foldl rpnNormStep (([], []), p.2)

private def normAxiomGCIBranch
    (st : NormTBox × ℕ) (ann : Annotation) (rhs : Bool × ℕ) (lastCode : ℕ × ℕ)
    (sub : (List OptConcept × NormTBox) × ℕ) : NormTBox × ℕ :=
  let acc := st.1; let next := st.2
  let stk := sub.1.1; let emitted := sub.1.2; let n' := sub.2
  let o₂ := stk.headD none; let o₁ := stk.tail.headD none
  if !rhs.1 then
    if lastCode.1 == 0 then (acc ++ [(.subConcept none rhs.2, ann)], next)
    else if lastCode.1 == 1 then (acc ++ [(.subConcept (some lastCode.2) rhs.2, ann)], next)
    else if lastCode.1 == 2 then (acc ++ emitted ++ [(.andSub o₁ o₂ rhs.2, ann)], n')
    else (acc ++ emitted ++ [(.existsSub lastCode.2 o₂ rhs.2, ann)], n')
  else
    if lastCode.1 == 0 then (acc ++ [(.subExists none rhs.2, ann)], next)
    else if lastCode.1 == 1 then (acc ++ [(.subExists (some lastCode.2) rhs.2, ann)], next)
    else if lastCode.1 == 2 then
      (acc ++ emitted ++ [(.andSub o₁ o₂ n', ann), (.subExists (some n') rhs.2, none)], n' + 1)
    else
      (acc ++ emitted ++ [(.existsSub lastCode.2 o₂ n', ann), (.subExists (some n') rhs.2, none)],
        n' + 1)

private def normAxiomGCITuple
    (p : ((NormTBox × ℕ) × (Annotation × (Bool × ℕ))) ×
      ((ℕ × ℕ) × ((List OptConcept × NormTBox) × ℕ))) : NormTBox × ℕ :=
  normAxiomGCIBranch p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2

private def normAxiomRPNStep (st : NormTBox × ℕ) (p : Axiom × Annotation) : NormTBox × ℕ :=
  let code := p.1.toCode
  if code.1 == 0 then
    let toks := code.2.1
    let sub := rpnNormFold (toks.take (toks.length - 1), st.2)
    let lastCode := (toks.reverse.headD .top).toCode
    normAxiomGCITuple ((st, (p.2, code.2.2)), (lastCode, sub))
  else if code.1 == 1 then
    (st.1 ++ [(.roleSub (code.2.1.headD .top).toCode.2 code.2.2.2, p.2)], st.2)
  else
    (st.1 ++ [(.ranSub (code.2.1.headD .top).toCode.2 code.2.2.2, p.2)], st.2)

private theorem normAxiomRPNStep_eq (acc : NormTBox) (next : ℕ) (p : Axiom × Annotation) :
    normAxiomRPNStep (acc, next) p =
      (acc ++ (normalizeAxiom next p).1, (normalizeAxiom next p).2) := by
  have htake_snoc : ∀ (l : List ConceptToken) (t : ConceptToken),
      (l ++ [t]).take ((l ++ [t]).length - 1) = l := fun l t => by
    have hlen : (l ++ [t]).length - 1 = l.length := by simp
    rw [hlen, List.take_left]
  rcases p with ⟨ax, ann⟩
  cases ax with
  | ri R S => simp [normAxiomRPNStep, Axiom.toCode, ConceptToken.toCode]
  | rr R A => simp [normAxiomRPNStep, Axiom.toCode, ConceptToken.toCode]
  | gci C D =>
    cases D with
    | name B =>
      cases C with
      | top | name A =>
        simp [normAxiomRPNStep, normAxiomGCITuple, normAxiomGCIBranch, Axiom.toCode,
          ConceptExpr.toRPN, RhsExpr.toCode, ConceptToken.toCode]
      | and C₁ C₂ =>
        dsimp only [normAxiomRPNStep, normAxiomGCITuple, normAxiomGCIBranch, rpnNormFold,
          Axiom.toCode, ConceptExpr.toRPN, RhsExpr.toCode]
        rw [htake_snoc]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.headD_cons, ConceptToken.toCode, List.foldl_append,
          rpnNormStep_foldl_toRPN, List.nil_append, List.tail_cons, normalizeAxiom_gci_and_name,
          List.append_assoc]; rfl
      | existsRole R C₁ =>
        dsimp only [normAxiomRPNStep, normAxiomGCITuple, normAxiomGCIBranch, rpnNormFold,
          Axiom.toCode, ConceptExpr.toRPN, RhsExpr.toCode]
        rw [htake_snoc]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.headD_cons, ConceptToken.toCode, rpnNormStep_foldl_toRPN,
          normalizeAxiom_gci_exists_name, List.append_assoc]; rfl
    | existsSome R =>
      cases C with
      | top | name A =>
        simp [normAxiomRPNStep, normAxiomGCITuple, normAxiomGCIBranch, Axiom.toCode,
          ConceptExpr.toRPN, RhsExpr.toCode, ConceptToken.toCode]
      | and C₁ C₂ =>
        dsimp only [normAxiomRPNStep, normAxiomGCITuple, normAxiomGCIBranch, rpnNormFold,
          Axiom.toCode, ConceptExpr.toRPN, RhsExpr.toCode]
        rw [htake_snoc]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.headD_cons, ConceptToken.toCode, List.foldl_append,
          rpnNormStep_foldl_toRPN, List.nil_append, List.tail_cons, normalizeAxiom_gci_and_exists,
          List.append_assoc]; rfl
      | existsRole S C₁ =>
        dsimp only [normAxiomRPNStep, normAxiomGCITuple, normAxiomGCIBranch, rpnNormFold,
          Axiom.toCode, ConceptExpr.toRPN, RhsExpr.toCode]
        rw [htake_snoc]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.headD_cons, ConceptToken.toCode, rpnNormStep_foldl_toRPN,
          normalizeAxiom_gci_exists_exists, List.append_assoc]; rfl

private theorem foldl_normAxiomRPNStep_eq (T : AnnotatedTBox) (acc : NormTBox) (next : ℕ) :
    T.foldl normAxiomRPNStep (acc, next) =
      (acc ++ (normalizeTBoxFrom next T).1, (normalizeTBoxFrom next T).2) := by
  induction T generalizing acc next with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, normAxiomRPNStep_eq, ih, normalizeTBoxFrom_cons, List.append_assoc]

/-! ### Encoding-Length Bounds and `ComputableInPolyTime` for Normalization -/

private theorem length_encOption_nat_le (o : OptConcept) {b : ℕ}
    (h : ∀ x, o = some x → (encNat x).length ≤ b) : (encOption encNat o).length ≤ b + 1 := by
  cases o with
  | none => simp [encOption]
  | some x => have hx := h x rfl; simp only [encOption_some, List.length_cons]; omega

private theorem length_encNormAxiom_le (ax : NormAxiom) {b : ℕ}
    (h : ∀ x ∈ normAxiomConcepts ax ∪ normAxiomRoles ax, (encNat x).length ≤ b) :
    (encNormAxiom ax).length ≤ 8 * b + 35 := by
  have hb : ∀ o : OptConcept, optConceptNames o ⊆ normAxiomConcepts ax ∪ normAxiomRoles ax →
      (encOption encNat o).length ≤ b + 1 := fun o ho =>
    length_encOption_nat_le o fun x hx => by subst hx; exact h x (ho (by simp))
  have hcode : (encNormAxiom ax).length =
      2 * (2 * (encUnary ax.toCode.1.1).length + 1 + (encOption encNat ax.toCode.1.2).length) + 1 +
      (2 * (encOption encNat ax.toCode.2.1).length + 1 + (encNat ax.toCode.2.2).length) := by
    simp only [encNormAxiom, Function.Embedding.coeFn_mk, encNormAxiomCode, length_encPair]
  rw [hcode]
  cases ax with
  | subConcept lhs rhs =>
    have h1 := hb lhs (Finset.subset_union_left.trans Finset.subset_union_left)
    have h2 := h rhs (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)))
    simp only [NormAxiom.toCode, encUnary_apply, List.length_replicate, encOption_none,
      List.length_nil]; omega
  | andSub l₁ l₂ rhs =>
    have h1 := hb l₁ ((Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left)
    have h2 := hb l₂ ((Finset.subset_union_right.trans Finset.subset_union_left).trans
      Finset.subset_union_left)
    have h3 := h rhs (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)))
    simp only [NormAxiom.toCode, encUnary_apply, List.length_replicate]; omega
  | existsSub r f rhs =>
    have hr := h r (Finset.mem_union_right _ (by simp))
    have hf := hb f (Finset.subset_union_left.trans Finset.subset_union_left)
    have h3 := h rhs (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp)))
    simp only [NormAxiom.toCode, encUnary_apply, List.length_replicate, encOption_some,
      List.length_cons]; omega
  | subExists lhs r =>
    have h1 := hb lhs Finset.subset_union_left
    have hr := h r (Finset.mem_union_right _ (by simp))
    simp only [NormAxiom.toCode, encUnary_apply, List.length_replicate, encOption_none,
      List.length_nil]; omega
  | roleSub r s =>
    have hr := h r (Finset.mem_union_right _ (by simp))
    have hs := h s (Finset.mem_union_right _ (by simp))
    simp only [NormAxiom.toCode, encUnary_apply, List.length_replicate, encOption_some,
      List.length_cons, encOption_none, List.length_nil]; omega
  | ranSub r a =>
    have hr := h r (Finset.mem_union_right _ (by simp))
    have ha := h a (Finset.mem_union_left _ (by simp))
    simp only [NormAxiom.toCode, encUnary_apply, List.length_replicate, encOption_some,
      List.length_cons, encOption_none, List.length_nil]; omega

private theorem length_encNat_add_le (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_add_le a b

private theorem length_encNat_le_self (k : ℕ) : (encNat k).length ≤ k := by
  rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_self k

private theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size h

private theorem length_encNat_le_of_token_mem {toks : List ConceptToken} {t : ConceptToken}
    (ht : t ∈ toks) : (encNat t.toCode.2).length ≤ (encList encConceptToken toks).length := by
  have h1 := SizedListEncoding.length_elem_le (encA := encConceptToken)
    (encL := encList encConceptToken) toks t ht
  have h2 : (encConceptToken t).length =
      2 * (encUnary t.toCode.1).length + 1 + (encNat t.toCode.2).length := by
    simp [encConceptToken]
  omega

private theorem rpnNormStep_inv (n₀ B : ℕ) (hn₀ : (encNat n₀).length ≤ B) :
    ∀ (xs : List ConceptToken), (∀ t ∈ xs, (encNat t.toCode.2).length ≤ B) →
      let st := xs.foldl rpnNormStep (([], []), n₀)
      st.1.1.length ≤ xs.length ∧
      st.1.2.length ≤ xs.length ∧
      st.2 ≤ n₀ + xs.length ∧
      (∀ o ∈ st.1.1, ∀ x, o = some x → (encNat x).length ≤ B + xs.length + 1) ∧
      (∀ p ∈ st.1.2, p.2 = none ∧ ∀ x ∈ normAxiomConcepts p.1 ∪ normAxiomRoles p.1,
        (encNat x).length ≤ B + xs.length + 1) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton ys t ih =>
    intro hall
    have hys : ∀ u ∈ ys, (encNat u.toCode.2).length ≤ B :=
      fun u hu => hall u (List.mem_append_left _ hu)
    have ht : (encNat t.toCode.2).length ≤ B := hall t (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hstk, hacc, hn, ho, hp⟩ := ih hys
    set st := ys.foldl rpnNormStep (([], []), n₀)
    have hfold : (ys ++ [t]).foldl rpnNormStep (([], []), n₀) = rpnNormStep st t := by
      simp [st]
    rw [hfold, List.length_append, List.length_singleton]
    have hlen_n : (encNat st.2).length ≤ B + ys.length + 1 := by
      have h1 := length_encNat_le_of_le hn
      have h2 := length_encNat_add_le n₀ ys.length
      have h3 := length_encNat_le_self ys.length
      omega
    have hheadD : ∀ (l : List OptConcept), (∀ o ∈ l, ∀ x, o = some x →
        (encNat x).length ≤ B + ys.length + 1) →
        ∀ x, l.headD none = some x → (encNat x).length ≤ B + ys.length + 1 := by
      intro l hl x hx
      cases l with
      | nil => cases hx
      | cons a rest => exact hl a List.mem_cons_self x hx
    have htail_mem : ∀ {l : List OptConcept} {o : OptConcept}, o ∈ l.tail → o ∈ l := by
      intro l o ho
      cases l with
      | nil => cases ho
      | cons _ _ => exact List.mem_cons_of_mem _ ho
    have hlen_tail : ∀ (l : List OptConcept), l.tail.length ≤ l.length := fun l => by
      cases l <;> simp
    have hopt_hd : ∀ (l : List OptConcept), (∀ o ∈ l, ∀ x, o = some x →
        (encNat x).length ≤ B + ys.length + 1) →
        ∀ x ∈ optConceptNames (l.headD none), (encNat x).length ≤ B + (ys.length + 1) + 1 := by
      intro l hl x hx
      cases hhd : l.headD none with
      | none => rw [hhd] at hx; simp at hx
      | some a =>
        rw [hhd] at hx; simp only [optConceptNames_some, Finset.mem_singleton] at hx; subst hx
        exact (hheadD l hl x hhd).trans (by omega)
    cases t with
    | top =>
      simp only [rpnNormStep, ConceptToken.toCode, beq_self_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨by omega, by omega, by omega, fun o hmem x hx => ?_, fun p hmem => ?_⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · cases hx
        · exact (ho o hmem' x hx).trans (by omega)
      · exact ⟨(hp p hmem).1, fun x hx => ((hp p hmem).2 x hx).trans (by omega)⟩
    | name A =>
      simp only [rpnNormStep, ConceptToken.toCode, Nat.reduceBEq, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨by omega, by omega, by omega, fun o hmem x hx => ?_, fun p hmem => ?_⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · injection hx with hx'; subst hx'
          exact ht.trans (by omega)
        · exact (ho o hmem' x hx).trans (by omega)
      · exact ⟨(hp p hmem).1, fun x hx => ((hp p hmem).2 x hx).trans (by omega)⟩
    | and =>
      simp only [rpnNormStep, ConceptToken.toCode, Nat.reduceBEq, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, List.length_cons, List.length_append, List.length_nil]
      have hlen_tt : st.1.1.tail.tail.length ≤ st.1.1.length :=
        (hlen_tail _).trans (hlen_tail _)
      refine ⟨by omega, by omega, by omega, fun o hmem x hx => ?_, fun p hmem => ?_⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · injection hx with hx'; subst hx'; exact hlen_n.trans (by omega)
        · exact (ho o (htail_mem (htail_mem hmem')) x hx).trans (by omega)
      · rcases List.mem_append.mp hmem with hmem' | hmem'
        · exact ⟨(hp p hmem').1, fun x hx => ((hp p hmem').2 x hx).trans (by omega)⟩
        · rw [List.mem_singleton] at hmem'; subst hmem'
          refine ⟨rfl, fun x hx => ?_⟩
          simp only [normAxiomConcepts_andSub, normAxiomRoles_andSub, Finset.union_empty,
            Finset.mem_union, Finset.mem_singleton] at hx
          rcases hx with (hx | hx) | rfl
          · exact hopt_hd st.1.1.tail (fun o h => ho o (htail_mem h)) x hx
          · exact hopt_hd st.1.1 ho x hx
          · exact hlen_n.trans (by omega)
    | existsRole R =>
      simp only [rpnNormStep, ConceptToken.toCode, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_append, List.length_nil]
      have hlen_t' : st.1.1.tail.length ≤ st.1.1.length := hlen_tail _
      refine ⟨by omega, by omega, by omega, fun o hmem x hx => ?_, fun p hmem => ?_⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · injection hx with hx'; subst hx'; exact hlen_n.trans (by omega)
        · exact (ho o (htail_mem hmem') x hx).trans (by omega)
      · rcases List.mem_append.mp hmem with hmem' | hmem'
        · exact ⟨(hp p hmem').1, fun x hx => ((hp p hmem').2 x hx).trans (by omega)⟩
        · rw [List.mem_singleton] at hmem'; subst hmem'
          refine ⟨rfl, fun x hx => ?_⟩
          simp only [normAxiomConcepts_existsSub, normAxiomRoles_existsSub, Finset.mem_union,
            Finset.mem_singleton] at hx
          rcases hx with (hx | rfl) | rfl
          · exact hopt_hd st.1.1 ho x hx
          · exact hlen_n.trans (by omega)
          · exact ht.trans (by omega)

private theorem computableInPolyTime_rpnNormStep :
    ComputableInPolyTime
      (fun p : ((List OptConcept × NormTBox) × ℕ) × ConceptToken => rpnNormStep p.1 p.2)
      (encPair (encPair (encPair (encList (encOption encNat)) encNormTBox) encNat) encConceptToken)
      (encPair (encPair (encList (encOption encNat)) encNormTBox) encNat) := by
  unfold rpnNormStep
  fun_prop

private theorem computableInPolyTime_rpnNormFold :
    ComputableInPolyTime rpnNormFold
      (encPair (encList encConceptToken) encNat)
      (encPair (encPair (encList (encOption encNat)) encNormTBox) encNat) := by
  unfold rpnNormFold
  apply ComputableInPolyTime.foldl'
    (encA := encConceptToken)
    (encB := encPair (encPair (encList (encOption encNat)) encNormTBox) encNat)
    (encL := encList encConceptToken)
    (ComputableInPolyTime.fst _ _)
    (by fun_prop)
    computableInPolyTime_rpnNormStep
    (B := fun p =>
      let L := (encPair (encList encConceptToken) encNat p).length
      200 * (L + 2) ^ 2 + 500 * (L + 2) + 50)
    (by
      have h : PolynomiallyBounded (fun n => 200 * (n + 2) ^ 2 + 500 * (n + 2) + 50) := by fun_prop
      obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp h
      exact PolyBounded.of_forall_le c d fun p => hcd _)
  intro p i hi
  set L := (encPair (encList encConceptToken) encNat p).length
  have hL_toks : (encList encConceptToken p.1).length ≤ L := by
    simp only [L, length_encPair]; omega
  have hL_n : (encNat p.2).length ≤ L := by
    simp only [L, length_encPair]; omega
  have hlen_p1 : p.1.length ≤ L :=
    (SizedListEncoding.length_le (encA := encConceptToken) (encL := encList encConceptToken)
      p.1).trans hL_toks
  have htake_len : (p.1.take i).length ≤ L := by
    rw [List.length_take]; omega
  obtain ⟨hstk, hacc, hn, ho, hp⟩ := rpnNormStep_inv p.2 L hL_n (p.1.take i) (fun t ht =>
    (length_encNat_le_of_token_mem (List.mem_of_mem_take ht)).trans hL_toks)
  set st := (p.1.take i).foldl rpnNormStep (([], []), p.2)
  set B := 2 * L + 1
  have hB_o : ∀ o ∈ st.1.1, (encOption encNat o).length ≤ B + 1 := fun o hm =>
    length_encOption_nat_le o fun x hx => (ho o hm x hx).trans (by omega)
  have hstk_enc : (encList (encOption encNat) st.1.1).length ≤ L * (2 * (B + 1) + 1) :=
    (length_encList_le (encOption encNat) st.1.1 hB_o).trans
      (Nat.mul_le_mul_right _ (hstk.trans htake_len))
  have hB_p : ∀ q ∈ st.1.2, (encPair encNormAxiom encAnnotation q).length ≤ 16 * B + 72 := by
    intro q hq
    have h1 := length_encNormAxiom_le q.1 (b := B) fun x hx => ((hp q hq).2 x hx).trans (by omega)
    have h2 : (encAnnotation q.2).length = 0 := by rw [(hp q hq).1]; rfl
    simp only [length_encPair, h2]
    omega
  have hacc_enc : (encNormTBox st.1.2).length ≤ L * (2 * (16 * B + 72) + 1) :=
    (length_encList_le (encPair encNormAxiom encAnnotation) st.1.2 hB_p).trans
      (Nat.mul_le_mul_right _ (hacc.trans htake_len))
  have hn_enc : (encNat st.2).length ≤ B := by
    have h1 := length_encNat_le_of_le hn
    have h2 := length_encNat_add_le p.2 (p.1.take i).length
    have h3 := length_encNat_le_self (p.1.take i).length
    omega
  simp only [length_encPair]
  have hB_eq : B = 2 * L + 1 := rfl
  have hfinal :
      2 * (2 * (encList (encOption encNat) st.1.1).length + 1 + (encNormTBox st.1.2).length) + 1 +
        (encNat st.2).length ≤ 200 * (L + 2) ^ 2 + 500 * (L + 2) + 50 := by
    nlinarith
  exact hfinal

private theorem computableInPolyTime_normAxiomGCITuple :
    ComputableInPolyTime normAxiomGCITuple
      (encPair
        (encPair (encPair encNormTBox encNat) (encPair encAnnotation (encPair encBool encNat)))
        (encPair (encPair encUnary encNat)
          (encPair (encPair (encList (encOption encNat)) encNormTBox) encNat)))
      (encPair encNormTBox encNat) := by
  unfold normAxiomGCITuple normAxiomGCIBranch
  fun_prop

/-- Composition in explicit lambda form, avoiding kernel `Function.comp` height-unfolding. -/
theorem computableInPolyTime_comp_apply {α β γ : Type*} {encIn : α ↪ List Bool}
    {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool} {f : β → γ} {g : α → β}
    (hf : ComputableInPolyTime f encMid encOut) (hg : ComputableInPolyTime g encIn encMid) :
    ComputableInPolyTime (fun x => f (g x)) encIn encOut :=
  hf.comp hg

private abbrev encRPNStepIn :=
  encPair (encPair encNormTBox encNat) (encPair encAxiom encAnnotation)

private theorem computableInPolyTime_normAxiomRPNFold :
    ComputableInPolyTime
      (fun p : (NormTBox × ℕ) × (Axiom × Annotation) =>
        rpnNormFold (p.2.1.toCode.2.1.take (p.2.1.toCode.2.1.length - 1), p.1.2))
      encRPNStepIn (encPair (encPair (encList (encOption encNat)) encNormTBox) encNat) := by
  have hcode : ComputableInPolyTime (fun p => p.2.1.toCode) encRPNStepIn encAxiomCode :=
    computableInPolyTime_comp_apply computableInPolyTime_axiom_toCode
      (computableInPolyTime_comp_apply (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _))
  have htoks : ComputableInPolyTime (fun p => p.2.1.toCode.2.1) encRPNStepIn
      (encList encConceptToken) :=
    computableInPolyTime_comp_apply (ComputableInPolyTime.fst _ _)
      (computableInPolyTime_comp_apply (ComputableInPolyTime.snd _ _) hcode)
  have hlen : ComputableInPolyTime (fun p => p.2.1.toCode.2.1.length - 1) encRPNStepIn encUnary :=
    ComputableInPolyTime.unary_sub'
      (computableInPolyTime_comp_apply (ComputableInPolyTime.length_list encConceptToken) htoks)
      (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime
      (fun p => p.2.1.toCode.2.1.take (p.2.1.toCode.2.1.length - 1)) encRPNStepIn
      (encList encConceptToken) :=
    ComputableInPolyTime.listTakeWithInput htoks hlen
  have hnext : ComputableInPolyTime (fun p => p.1.2) encRPNStepIn encNat :=
    computableInPolyTime_comp_apply (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
  exact computableInPolyTime_comp_apply computableInPolyTime_rpnNormFold (hinit.prod hnext)

private theorem computableInPolyTime_normAxiomGCIStep :
    ComputableInPolyTime
      (fun p : (NormTBox × ℕ) × (Axiom × Annotation) =>
        normAxiomGCITuple ((p.1, (p.2.2, p.2.1.toCode.2.2)),
          ((p.2.1.toCode.2.1.reverse.headD .top).toCode,
            rpnNormFold (p.2.1.toCode.2.1.take (p.2.1.toCode.2.1.length - 1), p.1.2))))
      encRPNStepIn (encPair encNormTBox encNat) := by
  have hcode : ComputableInPolyTime (fun p => p.2.1.toCode) encRPNStepIn encAxiomCode :=
    computableInPolyTime_comp_apply computableInPolyTime_axiom_toCode
      (computableInPolyTime_comp_apply (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _))
  have htoks : ComputableInPolyTime (fun p => p.2.1.toCode.2.1) encRPNStepIn
      (encList encConceptToken) :=
    computableInPolyTime_comp_apply (ComputableInPolyTime.fst _ _)
      (computableInPolyTime_comp_apply (ComputableInPolyTime.snd _ _) hcode)
  have hp1 : ComputableInPolyTime (fun p => p.1) encRPNStepIn (encPair encNormTBox encNat) :=
    ComputableInPolyTime.fst _ _
  have hann : ComputableInPolyTime (fun p => p.2.2) encRPNStepIn encAnnotation :=
    computableInPolyTime_comp_apply (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.snd _ _)
  have hrhs : ComputableInPolyTime (fun p => p.2.1.toCode.2.2) encRPNStepIn
      (encPair encBool encNat) :=
    computableInPolyTime_comp_apply (ComputableInPolyTime.snd _ _)
      (computableInPolyTime_comp_apply (ComputableInPolyTime.snd _ _) hcode)
  have hlast : ComputableInPolyTime (fun p => (p.2.1.toCode.2.1.reverse.headD .top).toCode)
      encRPNStepIn (encPair encUnary encNat) :=
    computableInPolyTime_comp_apply computableInPolyTime_conceptToken_toCode
      (computableInPolyTime_comp_apply (ComputableInPolyTime.headD (encA := encConceptToken) .top)
        (computableInPolyTime_comp_apply (ComputableInPolyTime.listReverse encConceptToken) htoks))
  exact computableInPolyTime_comp_apply computableInPolyTime_normAxiomGCITuple
    ((hp1.prod (hann.prod hrhs)).prod (hlast.prod computableInPolyTime_normAxiomRPNFold))

private theorem computableInPolyTime_normAxiomRPNStep :
    ComputableInPolyTime
      (fun p : (NormTBox × ℕ) × (Axiom × Annotation) => normAxiomRPNStep p.1 p.2)
      encRPNStepIn (encPair encNormTBox encNat) := by
  have hcode : ComputableInPolyTime (fun p => p.2.1.toCode) encRPNStepIn encAxiomCode :=
    computableInPolyTime_axiom_toCode.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have htag : ComputableInPolyTime (fun p => p.2.1.toCode.1) encRPNStepIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hcode
  have htoks : ComputableInPolyTime (fun p => p.2.1.toCode.2.1) encRPNStepIn
      (encList encConceptToken) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcode)
  have hacc : ComputableInPolyTime (fun p => p.1.1) encRPNStepIn encNormTBox :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hnext : ComputableInPolyTime (fun p => p.1.2) encRPNStepIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hann : ComputableInPolyTime (fun p => p.2.2) encRPNStepIn encAnnotation :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hrhsVal : ComputableInPolyTime (fun p => p.2.1.toCode.2.2.2) encRPNStepIn encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcode))
  have hhead : ComputableInPolyTime (fun p => (p.2.1.toCode.2.1.headD .top).toCode.2)
      encRPNStepIn encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp
      (computableInPolyTime_conceptToken_toCode.comp
        ((ComputableInPolyTime.headD (encA := encConceptToken) .top).comp htoks))
  have hri : ComputableInPolyTime
      (fun p =>
        (p.1.1 ++ [(.roleSub (p.2.1.toCode.2.1.headD .top).toCode.2 p.2.1.toCode.2.2.2, p.2.2)],
          p.1.2))
      encRPNStepIn (encPair encNormTBox encNat) :=
    ((ComputableInPolyTime.listAppend (encPair encNormAxiom encAnnotation)).comp
      (hacc.prod ((ComputableInPolyTime.cons (encPair encNormAxiom encAnnotation)).comp
        (((computableInPolyTime_normAxiom_roleSub hhead hrhsVal).prod hann).prod
          (ComputableInPolyTime.const []))))).prod hnext
  have hrr : ComputableInPolyTime
      (fun p =>
        (p.1.1 ++ [(.ranSub (p.2.1.toCode.2.1.headD .top).toCode.2 p.2.1.toCode.2.2.2, p.2.2)],
          p.1.2))
      encRPNStepIn (encPair encNormTBox encNat) :=
    ((ComputableInPolyTime.listAppend (encPair encNormAxiom encAnnotation)).comp
      (hacc.prod ((ComputableInPolyTime.cons (encPair encNormAxiom encAnnotation)).comp
        (((computableInPolyTime_normAxiom_ranSub hhead hrhsVal).prod hann).prod
          (ComputableInPolyTime.const []))))).prod hnext
  have hc0 : ComputableInPolyTime (fun p => p.2.1.toCode.1 == 0) encRPNStepIn encBool :=
    ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 0)
  have hc1 : ComputableInPolyTime (fun p => p.2.1.toCode.1 == 1) encRPNStepIn encBool :=
    ComputableInPolyTime.unary_beq htag (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.ite hc0 computableInPolyTime_normAxiomGCIStep
    (ComputableInPolyTime.ite hc1 hri hrr)

private theorem normAxiomRPNStep_inv (n₀ B : ℕ) (hn₀ : (encNat n₀).length ≤ B) :
    ∀ (xs : AnnotatedTBox),
      (∀ p ∈ xs,
        (encNat p.1.toCode.2.2.2).length ≤ B ∧
        (∀ x, p.2 = some x → (encNat x).length ≤ B) ∧
        (∀ t ∈ p.1.toCode.2.1, (encNat t.toCode.2).length ≤ B)) →
      let S := (xs.map fun p => p.1.toCode.2.1.length + 2).sum
      let st := xs.foldl normAxiomRPNStep ([], n₀)
      st.1.length ≤ S ∧
      st.2 ≤ n₀ + S ∧
      (∀ q ∈ st.1,
        (∀ x, q.2 = some x → (encNat x).length ≤ B) ∧
        (∀ x ∈ normAxiomConcepts q.1 ∪ normAxiomRoles q.1, (encNat x).length ≤ B + S + 1)) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton ys p ih =>
    intro hall
    have hys : ∀ q ∈ ys,
        (encNat q.1.toCode.2.2.2).length ≤ B ∧
        (∀ x, q.2 = some x → (encNat x).length ≤ B) ∧
        (∀ t ∈ q.1.toCode.2.1, (encNat t.toCode.2).length ≤ B) :=
      fun q hq => hall q (List.mem_append_left _ hq)
    have hp_all := hall p (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hrhsB, hannB, htokB⟩ := hp_all
    obtain ⟨hacc, hn, hq⟩ := ih hys
    set S₀ := (ys.map fun q => q.1.toCode.2.1.length + 2).sum
    set st := ys.foldl normAxiomRPNStep ([], n₀)
    have hS : ((ys ++ [p]).map fun q => q.1.toCode.2.1.length + 2).sum =
        S₀ + (p.1.toCode.2.1.length + 2) := by
      simp [S₀]
    have hfold : (ys ++ [p]).foldl normAxiomRPNStep ([], n₀) = normAxiomRPNStep st p := by
      simp [st]
    rw [hfold, hS]
    set toks := p.1.toCode.2.1
    set initToks := toks.take (toks.length - 1)
    have hinit_len : initToks.length ≤ toks.length := by simp [initToks]
    have hn_len : (encNat st.2).length ≤ B + S₀ + 1 := by
      have h1 := length_encNat_le_of_le hn
      have h2 := length_encNat_add_le n₀ S₀
      have h3 := length_encNat_le_self S₀
      omega
    obtain ⟨_, hsub_acc, hsub_n, hsub_o, hsub_p⟩ :=
      rpnNormStep_inv st.2 (B + S₀ + 1) hn_len initToks
        (fun t ht => (htokB t (List.mem_of_mem_take ht)).trans (by omega))
    set sub := initToks.foldl rpnNormStep (([], []), st.2)
    have hsub_n_len : (encNat sub.2).length ≤ B + (S₀ + (toks.length + 2)) + 1 := by
      have h1 : sub.2 ≤ n₀ + (S₀ + toks.length) := by omega
      have h2 := length_encNat_le_of_le h1
      have h3 := length_encNat_add_le n₀ (S₀ + toks.length)
      have h4 := length_encNat_le_self (S₀ + toks.length)
      omega
    have hheadD_tok : ∀ l : List ConceptToken, (∀ t ∈ l, (encNat t.toCode.2).length ≤ B) →
        (encNat (l.headD .top).toCode.2).length ≤ B := by
      intro l hl
      cases l with
      | nil => simp [ConceptToken.toCode]
      | cons a _ => exact hl a List.mem_cons_self
    have hlast_len : (encNat (toks.reverse.headD .top).toCode.2).length ≤ B :=
      hheadD_tok toks.reverse fun t ht => htokB t (List.mem_reverse.mp ht)
    have hfirst_len : (encNat (toks.headD .top).toCode.2).length ≤ B :=
      hheadD_tok toks htokB
    have ho_len : ∀ (l : List OptConcept), (∀ o ∈ l, ∀ x, o = some x →
        (encNat x).length ≤ B + S₀ + 1 + initToks.length + 1) →
        ∀ x, l.headD none = some x → (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1 := by
      intro l hl x hx
      cases l with
      | nil => cases hx
      | cons a _ => exact (hl a List.mem_cons_self x hx).trans (by omega)
    have htail_mem : ∀ {l : List OptConcept} {o : OptConcept}, o ∈ l.tail → o ∈ l := by
      intro l o ho; cases l with | nil => cases ho | cons _ _ => exact List.mem_cons_of_mem _ ho
    have ho2 : ∀ x, sub.1.1.headD none = some x →
        (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1 := ho_len sub.1.1 hsub_o
    have ho1 : ∀ x, sub.1.1.tail.headD none = some x →
        (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1 :=
      ho_len sub.1.1.tail fun o hm => hsub_o o (htail_mem hm)
    have hsub_p' : ∀ q ∈ sub.1.2,
        (∀ x, q.2 = some x → (encNat x).length ≤ B) ∧
        (∀ x ∈ normAxiomConcepts q.1 ∪ normAxiomRoles q.1,
          (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1) := by
      intro q hqm
      refine ⟨(fun x hx => by rw [(hsub_p q hqm).1] at hx; cases hx), fun x hx => ?_⟩
      exact ((hsub_p q hqm).2 x hx).trans (by omega)
    have hst_q' : ∀ q ∈ st.1,
        (∀ x, q.2 = some x → (encNat x).length ≤ B) ∧
        (∀ x ∈ normAxiomConcepts q.1 ∪ normAxiomRoles q.1,
          (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1) :=
      fun q hqm => ⟨(hq q hqm).1, fun x hx => ((hq q hqm).2 x hx).trans (by omega)⟩
    have hopt_bound : ∀ (o : OptConcept), (∀ x, o = some x →
        (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1) →
        ∀ x ∈ optConceptNames o, (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1 := by
      intro o ho x hx
      cases o with
      | none => simp at hx
      | some a =>
        simp only [optConceptNames_some, Finset.mem_singleton] at hx; subst hx; exact ho x rfl
    have hlen_sub : sub.1.2.length ≤ toks.length := hsub_acc.trans hinit_len
    have hn_sub : sub.2 ≤ n₀ + S₀ + toks.length := by omega
    have hcheck1 : ∀ (ax : NormAxiom) (ann : Annotation),
        (∀ x, ann = some x → (encNat x).length ≤ B) →
        (∀ x ∈ normAxiomConcepts ax ∪ normAxiomRoles ax,
          (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1) →
        ∀ q ∈ st.1 ++ [(ax, ann)],
          (∀ x, q.2 = some x → (encNat x).length ≤ B) ∧
          (∀ x ∈ normAxiomConcepts q.1 ∪ normAxiomRoles q.1,
            (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1) := by
      intro ax ann ha hax q hqm
      rcases List.mem_append.mp hqm with h1 | h2
      · exact hst_q' q h1
      · rw [List.mem_singleton] at h2; subst h2; exact ⟨ha, hax⟩
    have hcheck2 : ∀ (extra : NormTBox),
        (∀ q ∈ extra, (∀ x, q.2 = some x → (encNat x).length ≤ B) ∧
          (∀ x ∈ normAxiomConcepts q.1 ∪ normAxiomRoles q.1,
            (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1)) →
        ∀ q ∈ st.1 ++ sub.1.2 ++ extra,
          (∀ x, q.2 = some x → (encNat x).length ≤ B) ∧
          (∀ x ∈ normAxiomConcepts q.1 ∪ normAxiomRoles q.1,
            (encNat x).length ≤ B + (S₀ + (toks.length + 2)) + 1) := by
      intro extra hex q hqm
      rcases List.mem_append.mp hqm with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · exact hst_q' q h1a
        · exact hsub_p' q h1b
      · exact hex q h2
    dsimp only [normAxiomRPNStep, normAxiomGCITuple, normAxiomGCIBranch, rpnNormFold]
    have htoks_eq : p.1.toCode.2.1 = toks := rfl
    have hinit_eq : toks.take (toks.length - 1) = initToks := rfl
    have hsub_eq : initToks.foldl rpnNormStep (([], []), st.2) = sub := rfl
    rw [htoks_eq, hinit_eq, hsub_eq]
    split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil]
    · exact ⟨by omega, by omega, hcheck1 _ _ hannB fun x hx => by
        simp only [normAxiomConcepts_subConcept, normAxiomRoles_subConcept, optConceptNames_none,
          Finset.empty_union, Finset.union_empty, Finset.mem_singleton] at hx; subst hx; omega⟩
    · exact ⟨by omega, by omega, hcheck1 _ _ hannB fun x hx => by
        simp only [normAxiomConcepts_subConcept, normAxiomRoles_subConcept, optConceptNames_some,
          Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega⟩
    · refine ⟨by omega, by omega, hcheck2 _ fun q hq => ?_⟩
      rw [List.mem_singleton] at hq; subst hq
      refine ⟨hannB, fun x hx => ?_⟩
      simp only [normAxiomConcepts_andSub, normAxiomRoles_andSub, Finset.union_empty,
        Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · exact hopt_bound _ ho1 x hx
      · exact hopt_bound _ ho2 x hx
      · omega
    · refine ⟨by omega, by omega, hcheck2 _ fun q hq => ?_⟩
      rw [List.mem_singleton] at hq; subst hq
      refine ⟨hannB, fun x hx => ?_⟩
      simp only [normAxiomConcepts_existsSub, normAxiomRoles_existsSub, Finset.mem_union,
        Finset.mem_singleton] at hx
      rcases hx with (hx | rfl) | rfl
      · exact hopt_bound _ ho2 x hx
      · omega
      · omega
    · exact ⟨by omega, by omega, hcheck1 _ _ hannB fun x hx => by
        simp only [normAxiomConcepts_subExists, normAxiomRoles_subExists, optConceptNames_none,
          Finset.empty_union, Finset.mem_singleton] at hx; subst hx; omega⟩
    · exact ⟨by omega, by omega, hcheck1 _ _ hannB fun x hx => by
        simp only [normAxiomConcepts_subExists, normAxiomRoles_subExists, optConceptNames_some,
          Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega⟩
    · refine ⟨by omega, by omega, hcheck2 _ fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine ⟨hannB, fun x hx => ?_⟩
        simp only [normAxiomConcepts_andSub, normAxiomRoles_andSub, Finset.union_empty,
          Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with (hx | hx) | rfl
        · exact hopt_bound _ ho1 x hx
        · exact hopt_bound _ ho2 x hx
        · exact hsub_n_len
      · refine ⟨(fun _ hx => by cases hx), fun x hx => ?_⟩
        simp only [normAxiomConcepts_subExists, normAxiomRoles_subExists, optConceptNames_some,
          Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
    · refine ⟨by omega, by omega, hcheck2 _ fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine ⟨hannB, fun x hx => ?_⟩
        simp only [normAxiomConcepts_existsSub, normAxiomRoles_existsSub, Finset.mem_union,
          Finset.mem_singleton] at hx
        rcases hx with (hx | rfl) | rfl
        · exact hopt_bound _ ho2 x hx
        · exact hsub_n_len
        · omega
      · refine ⟨(fun _ hx => by cases hx), fun x hx => ?_⟩
        simp only [normAxiomConcepts_subExists, normAxiomRoles_subExists, optConceptNames_some,
          Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega
    · exact ⟨by omega, by omega, hcheck1 _ _ hannB fun x hx => by
        simp only [normAxiomConcepts_roleSub, normAxiomRoles_roleSub, Finset.empty_union,
          Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega⟩
    · exact ⟨by omega, by omega, hcheck1 _ _ hannB fun x hx => by
        simp only [normAxiomConcepts_ranSub, normAxiomRoles_ranSub, Finset.mem_union,
          Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> omega⟩

private theorem sum_axiom_tokens_le (T : AnnotatedTBox) :
    (T.map fun p => p.1.toCode.2.1.length + 2).sum ≤ 2 * (encAnnotatedTBox T).length := by
  induction T with
  | nil => simp
  | cons p rest ih =>
    have htok : p.1.toCode.2.1.length ≤ (encList encConceptToken p.1.toCode.2.1).length :=
      SizedListEncoding.length_le (encA := encConceptToken) (encL := encList encConceptToken) _
    have hlen : (encAnnotatedTBox (p :: rest)).length =
        2 * (encPair encAxiom encAnnotation p).length + 1 + (encAnnotatedTBox rest).length := by
      simp [encAnnotatedTBox, encList_cons, length_frame]
    have hp_len :
        p.1.toCode.2.1.length + 2 ≤ 2 * (encPair encAxiom encAnnotation p).length + 1 := by
      simp only [length_encPair, encAxiom, Function.Embedding.coeFn_mk, encAxiomCode]
      omega
    simp only [List.map_cons, List.sum_cons, hlen]
    omega

private theorem computableInPolyTime_normalizeTBoxFrom :
    ComputableInPolyTime (fun p : AnnotatedTBox × ℕ => (normalizeTBoxFrom p.2 p.1).1)
      (encPair encAnnotatedTBox encNat) encNormTBox := by
  have heq : (fun p : AnnotatedTBox × ℕ => (normalizeTBoxFrom p.2 p.1).1) =
      fun p => (p.1.foldl normAxiomRPNStep ([], p.2)).1 := by
    funext ⟨T, n⟩
    simp [foldl_normAxiomRPNStep_eq]
  rw [heq]
  have hfold :
      ComputableInPolyTime (fun p : AnnotatedTBox × ℕ => p.1.foldl normAxiomRPNStep ([], p.2))
        (encPair encAnnotatedTBox encNat) (encPair encNormTBox encNat) := by
    apply ComputableInPolyTime.foldl'
      (encA := encPair encAxiom encAnnotation)
      (encB := encPair encNormTBox encNat)
      (encL := encAnnotatedTBox)
      (ComputableInPolyTime.fst _ _)
      (by fun_prop)
      computableInPolyTime_normAxiomRPNStep
      (B := fun p =>
        let L := (encPair encAnnotatedTBox encNat p).length
        600 * (L + 2) ^ 2 + 1000 * (L + 2) + 50)
      (by
        have h : PolynomiallyBounded (fun n => 600 * (n + 2) ^ 2 + 1000 * (n + 2) + 50) := by
          fun_prop
        obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp h
        exact PolyBounded.of_forall_le c d fun p => hcd _)
    intro p i hi
    set L := (encPair encAnnotatedTBox encNat p).length
    have hL_T : (encAnnotatedTBox p.1).length ≤ L := by simp only [L, length_encPair]; omega
    have hL_n : (encNat p.2).length ≤ L := by simp only [L, length_encPair]; omega
    have htake_all : ∀ q ∈ p.1.take i,
        (encNat q.1.toCode.2.2.2).length ≤ L ∧
        (∀ x, q.2 = some x → (encNat x).length ≤ L) ∧
        (∀ t ∈ q.1.toCode.2.1, (encNat t.toCode.2).length ≤ L) := by
      intro q hq
      have hqm := List.mem_of_mem_take hq
      have hqe := SizedListEncoding.length_elem_le (encA := encPair encAxiom encAnnotation)
        (encL := encAnnotatedTBox) p.1 q hqm
      have hq_le : (encPair encAxiom encAnnotation q).length ≤ L := hqe.trans hL_T
      refine ⟨?_, ?_, ?_⟩
      · simp only [length_encPair, encAxiom, Function.Embedding.coeFn_mk, encAxiomCode] at hq_le
        omega
      · intro x hx
        simp only [length_encPair, encAnnotation, hx, encOption_some, List.length_cons] at hq_le
        omega
      · intro t ht
        have h1 := length_encNat_le_of_token_mem ht
        simp only [length_encPair, encAxiom, Function.Embedding.coeFn_mk, encAxiomCode] at hq_le
        omega
    obtain ⟨hacc, hn, hq⟩ := normAxiomRPNStep_inv p.2 L hL_n (p.1.take i) htake_all
    set S := ((p.1.take i).map fun q => q.1.toCode.2.1.length + 2).sum
    have hS_le : S ≤ 2 * L := by
      have hsub : List.Sublist ((p.1.take i).map fun q => q.1.toCode.2.1.length + 2)
          (p.1.map fun q => q.1.toCode.2.1.length + 2) := (List.take_sublist i p.1).map _
      have h1 : S ≤ (p.1.map fun q => q.1.toCode.2.1.length + 2).sum :=
        hsub.sum_le_sum (fun _ _ => Nat.zero_le _)
      exact h1.trans ((sum_axiom_tokens_le p.1).trans (by omega))
    set st := (p.1.take i).foldl normAxiomRPNStep ([], p.2)
    set B := 3 * L + 1
    have hq_len : ∀ q ∈ st.1, (encPair encNormAxiom encAnnotation q).length ≤ 17 * B + 73 := by
      intro q hqm
      have h1 := length_encNormAxiom_le q.1 (b := B) fun x hx =>
        ((hq q hqm).2 x hx).trans (by omega)
      have h2 := length_encOption_nat_le q.2 (b := B) fun x hx =>
        ((hq q hqm).1 x hx).trans (by omega)
      simp only [length_encPair, encAnnotation]
      omega
    have hacc_enc : (encNormTBox st.1).length ≤ (2 * L) * (2 * (17 * B + 73) + 1) :=
      (length_encList_le (encPair encNormAxiom encAnnotation) st.1 hq_len).trans
        (Nat.mul_le_mul_right _ (hacc.trans hS_le))
    have hn_enc : (encNat st.2).length ≤ B := by
      have h1 := length_encNat_le_of_le hn
      have h2 := length_encNat_add_le p.2 S
      have h3 := length_encNat_le_self S
      omega
    simp only [length_encPair]
    have hB_eq : B = 3 * L + 1 := rfl
    nlinarith
  exact (ComputableInPolyTime.fst encNormTBox encNat).comp hfold

/-- Structural normalization `normalizeQuery` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_normalizeQuery :
    ComputableInPolyTime normalizeQuery encProvQuery encNormProvQuery := by
  have hconcepts :
      ComputableInPolyTime AnnotatedTBox.concepts encAnnotatedTBox (encList encNat) := by
    have heq :
        AnnotatedTBox.concepts = fun T => T.flatMap fun p => axiomCodeConcepts p.1.toCode := by
      funext T
      induction T with
      | nil => rfl
      | cons p rest ih => simp [axiomCodeConcepts_toCode, ih]
    rw [heq]
    unfold axiomCodeConcepts rpnConcepts
    fun_prop
  have hfresh : ComputableInPolyTime
      (fun q : ProvQuery => freshAbove (q.2.1.1 :: q.2.1.2 :: q.1.concepts))
      encProvQuery encNat :=
    computableInPolyTime_freshAbove.comp (by fun_prop)
  have hnorm : ComputableInPolyTime
      (fun q : ProvQuery => normalizeTBox q.1 q.2.1.1 q.2.1.2) encProvQuery encNormTBox :=
    computableInPolyTime_normalizeTBoxFrom.comp
      ((ComputableInPolyTime.fst _ _).prod hfresh)
  exact hnorm.prod (ComputableInPolyTime.snd _ _)

/-- Commutative Trio provenance for arbitrary annotated $\mathcal{ELH}^r$ TBoxes reduces in
polynomial time to the normalized problem `CommProvenanceNorm`. -/
theorem polyTimeReducible_commProvenance :
    PolyTimeReducible encProvQuery encNormProvQuery CommProvenance CommProvenanceNorm :=
  ⟨normalizeQuery, computableInPolyTime_normalizeQuery, fun q =>
    (normEntails_normalizeTBox_iff q.1 q.2.1.1 q.2.1.2 (trioRep q.2.2)).symm⟩

/-- Non-commutative left-absorbing provenance for arbitrary annotated $\mathcal{ELH}^r$ TBoxes
reduces in polynomial time to the normalized problem `LAProvenanceNorm`. -/
theorem polyTimeReducible_laProvenance :
    PolyTimeReducible encProvQuery encNormProvQuery LAProvenance LAProvenanceNorm :=
  ⟨normalizeQuery, computableInPolyTime_normalizeQuery, fun q =>
    (normEntailsLA_normalizeTBox_iff q.1 q.2.1.1 q.2.1.2 (leftAbsorbRep q.2.2)).symm⟩

/-- `LAProvenanceMon` reduces in polynomial time to `LAProvenance` by exposing `m.word`. -/
theorem polyTimeReducible_laProvenanceMon :
    PolyTimeReducible encProvQueryLA encProvQuery LAProvenanceMon LAProvenance := by
  refine ⟨fun q => (q.1, (q.2.1, q.2.2.word)),
    ComputableInPolyTime.of_eq fun _ => rfl, fun q => ?_⟩
  have hrep : leftAbsorbRep q.2.2.word = q.2.2 := by
    apply LeftAbsorbMonomial.ext
    exact firstOcc_eq_self_of_nodup q.2.2.nodup
  simp [LAProvenanceMon, LAProvenance, hrep]

/-! ### Shared Vocabulary Lists and `orderNFA` Step Helpers -/

/-- Concept names occurring in a `NormAxiom` as a list. -/
@[expose] def optToList (o : Option ℕ) : List ℕ := o.elim [] fun a => [a]

@[fun_prop]
private theorem computableInPolyTime_optToList {γ : Type} {encIn : γ ↪ List Bool}
    {o : γ → Option ℕ} (ho : ComputableInPolyTime o encIn (encOption encNat)) :
    ComputableInPolyTime (fun x => optToList (o x)) encIn (encList encNat) :=
  ComputableInPolyTime.optionElimWithInput ho (ComputableInPolyTime.const []) (by fun_prop)

/-- Executable list of concept names occurring in a normalized $\mathcal{ELH}^r$ axiom. -/
@[expose] def normAxiomConceptsList (ax : NormAxiom) : List ℕ :=
  if ax.toCode.1.1 == 0 then optToList ax.toCode.1.2 ++ [ax.toCode.2.2]
  else if ax.toCode.1.1 == 1 then
    optToList ax.toCode.1.2 ++ optToList ax.toCode.2.1 ++ [ax.toCode.2.2]
  else if ax.toCode.1.1 == 2 then optToList ax.toCode.2.1 ++ [ax.toCode.2.2]
  else if ax.toCode.1.1 == 3 then optToList ax.toCode.1.2
  else if ax.toCode.1.1 == 4 then []
  else [ax.toCode.2.2]

theorem mem_normAxiomConceptsList_iff (ax : NormAxiom) (a : ℕ) :
    a ∈ normAxiomConceptsList ax ↔ a ∈ normAxiomConcepts ax := by
  cases ax with
  | subConcept lhs _ => cases lhs <;> simp [normAxiomConceptsList, optToList]
  | andSub l₁ l₂ _ => cases l₁ <;> cases l₂ <;> simp [normAxiomConceptsList, optToList]
  | existsSub _ f _ => cases f <;> simp [normAxiomConceptsList, optToList]
  | subExists lhs _ => cases lhs <;> simp [normAxiomConceptsList, optToList]
  | roleSub _ _ => simp [normAxiomConceptsList]
  | ranSub _ _ => simp [normAxiomConceptsList]

/-- Role names occurring in a `NormAxiom` as a list. -/
@[expose] def normAxiomRolesList (ax : NormAxiom) : List ℕ :=
  if ax.toCode.1.1 == 2 then optToList ax.toCode.1.2
  else if ax.toCode.1.1 == 3 then [ax.toCode.2.2]
  else if ax.toCode.1.1 == 4 then optToList ax.toCode.1.2 ++ [ax.toCode.2.2]
  else if ax.toCode.1.1 == 5 then optToList ax.toCode.1.2
  else []

theorem mem_normAxiomRolesList_iff (ax : NormAxiom) (r : ℕ) :
    r ∈ normAxiomRolesList ax ↔ r ∈ normAxiomRoles ax := by
  cases ax <;> simp [normAxiomRolesList, optToList]

/-- Executable list of all concept names in `conceptsOf T A₀ B₀`. -/
@[expose] def conceptsList (T : NormTBox) (A₀ B₀ : ℕ) : List ℕ :=
  A₀ :: B₀ :: T.flatMap fun p => normAxiomConceptsList p.1

/-- Executable list of all optional concept names (`none` plus `some a` for `a ∈ conceptsList`). -/
@[expose] def optConceptsList (T : NormTBox) (A₀ B₀ : ℕ) : List OptConcept :=
  none :: (conceptsList T A₀ B₀).map some

/-- Executable list of all role names in `rolesOf T`. -/
@[expose] def rolesList (T : NormTBox) : List ℕ :=
  T.flatMap fun p => normAxiomRolesList p.1

theorem mem_conceptsList_iff (T : NormTBox) (A₀ B₀ a : ℕ) :
    a ∈ conceptsList T A₀ B₀ ↔ a ∈ conceptsOf T A₀ B₀ := by
  induction T with
  | nil => simp [conceptsList]
  | cons p rest ih =>
    simp only [conceptsList, conceptsOf_cons, List.flatMap_cons, List.mem_cons, List.mem_append,
      Finset.mem_union] at ih ⊢
    rw [mem_normAxiomConceptsList_iff]; tauto

theorem mem_optConceptsList_iff (T : NormTBox) (A₀ B₀ : ℕ) (X : OptConcept) :
    X ∈ optConceptsList T A₀ B₀ ↔ optConceptNames X ⊆ conceptsOf T A₀ B₀ := by
  cases X with
  | none => simp [optConceptsList]
  | some a => simp [optConceptsList, mem_conceptsList_iff]

@[simp] theorem none_mem_optConceptsList (T : NormTBox) (A₀ B₀ : ℕ) :
    none ∈ optConceptsList T A₀ B₀ := by simp [optConceptsList]

theorem some_mem_optConceptsList_of_mem {T : NormTBox} {A₀ B₀ a : ℕ}
    (h : a ∈ conceptsList T A₀ B₀) : some a ∈ optConceptsList T A₀ B₀ :=
  List.mem_cons_of_mem none (List.mem_map.mpr ⟨a, h, rfl⟩)

theorem mem_rolesList_iff (T : NormTBox) (r : ℕ) :
    r ∈ rolesList T ↔ r ∈ rolesOf T := by
  induction T with
  | nil => simp [rolesList]
  | cons p rest ih =>
    simp only [rolesList, rolesOf_cons, List.flatMap_cons, List.mem_append,
      Finset.mem_union] at ih ⊢
    rw [mem_normAxiomRolesList_iff, ih]

@[fun_prop] theorem computableInPolyTime_normAxiomConceptsList :
    ComputableInPolyTime normAxiomConceptsList encNormAxiom (encList encNat) := by
  unfold normAxiomConceptsList; fun_prop

@[fun_prop] theorem computableInPolyTime_normAxiomRolesList :
    ComputableInPolyTime normAxiomRolesList encNormAxiom (encList encNat) := by
  unfold normAxiomRolesList; fun_prop

@[fun_prop] theorem computableInPolyTime_conceptsList {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → NormTBox} {A₀ B₀ : γ → ℕ}
    (hT : ComputableInPolyTime T encIn encNormTBox)
    (hA : ComputableInPolyTime A₀ encIn encNat)
    (hB : ComputableInPolyTime B₀ encIn encNat) :
    ComputableInPolyTime (fun x => conceptsList (T x) (A₀ x) (B₀ x)) encIn (encList encNat) := by
  unfold conceptsList; fun_prop

@[fun_prop] theorem computableInPolyTime_optConceptsList {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → NormTBox} {A₀ B₀ : γ → ℕ}
    (hT : ComputableInPolyTime T encIn encNormTBox)
    (hA : ComputableInPolyTime A₀ encIn encNat)
    (hB : ComputableInPolyTime B₀ encIn encNat) :
    ComputableInPolyTime (fun x => optConceptsList (T x) (A₀ x) (B₀ x)) encIn
      (encList (encOption encNat)) := by
  unfold optConceptsList; fun_prop

@[fun_prop] theorem computableInPolyTime_rolesList {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → NormTBox} (hT : ComputableInPolyTime T encIn encNormTBox) :
    ComputableInPolyTime (fun x => rolesList (T x)) encIn (encList encNat) := by
  unfold rolesList; fun_prop

/-- Computable single-annotation transition predicate for `orderNFA σ` between states `i`, `j`. -/
@[expose] def orderStepAnn (σ : List ℕ) (ann : Annotation) (i j : ℕ) : Bool :=
  ann.elim (decide (i ≤ σ.length ∧ j = i)) fun a =>
    decide (i ≤ σ.length) &&
      (((σ.take i).contains a && decide (j = i)) ||
       (σ[i]? == some a && decide (j = i + 1)))

@[fun_prop] theorem computableInPolyTime_orderStepAnn {γ : Type} {encIn : γ ↪ List Bool}
    {σ : γ → List ℕ} {ann : γ → Annotation} {i j : γ → ℕ}
    (hσ : ComputableInPolyTime σ encIn (encList encNat))
    (hann : ComputableInPolyTime ann encIn encAnnotation)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => orderStepAnn (σ x) (ann x) (i x) (j x)) encIn encBool := by
  unfold orderStepAnn
  refine ComputableInPolyTime.optionElimWithInput hann (by fun_prop) ?_
  have hget : ComputableInPolyTime (fun p : γ × ℕ => (σ p.1)[i p.1]?)
      (encPair encIn encNat) (encOption encNat) :=
    ComputableInPolyTime.getElem? (hσ.comp (ComputableInPolyTime.fst _ _))
      (hi.comp (ComputableInPolyTime.fst _ _))
  fun_prop

/-- Exact correspondence between `orderStepAnn σ ann i j` and `orderNFA σ` evaluation on
`ann.toWord`. -/
theorem orderStepAnn_eq_true_iff (σ : List ℕ) (ann : Annotation)
    (i j : Fin (σ.length + 1)) :
    orderStepAnn σ ann i.val j.val = true ↔
      j ∈ (orderNFA σ).evalFrom {i} ann.toWord := by
  have hi : i.val ≤ σ.length := Nat.le_of_lt_succ i.isLt
  cases ann with
  | none =>
    simp only [orderStepAnn, Option.elim_none, decide_eq_true_eq, Annotation.toWord_none,
      NFA.evalFrom_nil, Set.mem_singleton_iff, hi, true_and]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  | some a =>
    simp only [orderStepAnn, Option.elim_some, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq, hi, true_and, Annotation.toWord_some,
      NFA.evalFrom_singleton, NFA.stepSet_singleton, mem_orderNFA_step_iff]
    constructor
    · rintro (⟨hmem, hji⟩ | ⟨hget, hji⟩)
      · exact Or.inr ⟨hmem, Fin.ext hji⟩
      · have hlt : i.val < σ.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hget; cases hget
        rw [List.getElem?_eq_getElem hlt] at hget
        injection hget with ha; exact Or.inl ⟨hlt, ha.symm, hji⟩
    · rintro (⟨hlt, rfl, hji⟩ | ⟨hmem, hji⟩)
      · exact Or.inr ⟨by rw [List.getElem?_eq_getElem hlt], hji⟩
      · exact Or.inl ⟨hmem, congrArg Fin.val hji⟩

/-- Concatenation splitting characterization for `orderNFA σ`. -/
theorem orderNFA_evalFrom_append_iff (σ : List ℕ) (i j : Fin (σ.length + 1))
    (w₁ w₂ : List ℕ) :
    j ∈ (orderNFA σ).evalFrom {i} (w₁ ++ w₂) ↔
      ∃ m : Fin (σ.length + 1),
        m ∈ (orderNFA σ).evalFrom {i} w₁ ∧ j ∈ (orderNFA σ).evalFrom {m} w₂ := by
  induction w₁ generalizing i with
  | nil => simp only [List.nil_append, NFA.evalFrom_nil, Set.mem_singleton_iff, exists_eq_left]
  | cons a rest ih =>
    rw [List.cons_append, NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists,
      NFA.evalFrom_cons, NFA.stepSet_singleton]
    exact ⟨fun ⟨s, hs, hmem⟩ => let ⟨m, hm₁, hm₂⟩ := (ih s).mp hmem;
        ⟨m, NFA.mem_evalFrom_iff_exists.mpr ⟨s, hs, hm₁⟩, hm₂⟩,
      fun ⟨m, hm₁, hm₂⟩ => let ⟨s, hs, hms⟩ := NFA.mem_evalFrom_iff_exists.mp hm₁;
        ⟨s, hs, (ih s).mpr ⟨m, hms, hm₂⟩⟩⟩

end Papers.arxiv_2108_12774
