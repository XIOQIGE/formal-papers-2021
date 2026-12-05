module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannick Chevalier, Michaël Rusinowitch,
   "Implementing Security Protocol Monitors", arXiv:2109.02802,
   https://arxiv.org/abs/2109.02802, DOI: https://doi.org/10.4204/EPTCS.342.3. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2109_02802.ProtocolMonitor

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.Fintype.Card
import Mathlib.ModelTheory.Encoding
import TauCeti.ModelTheory.Term.Substitution

/-!
# Static Equivalence and Polynomial-Time Reducibility (Appendix A & Theorem 3)

This module formalizes Appendix A ("Static Equivalence", `main.tex:1461-1571`) and Theorem 3
(`theo:decidability`, `main.tex:1100-1114` and `main.tex:1500-1571`) of Chevalier and Rusinowitch,
*Implementing Security Protocol Monitors* (`arXiv:2109.02802`).

## Main definitions

- `Frame`: a frame `ν ñ. s` consisting of a finite list of hidden constants `hidden` and a list of
  messages `msgs` representing a positive trace (Definition 17, `main.tex:1468-1472`).
- `Frame.evalWithSub`: evaluation `C θ σ_s` of a public `D`-context `C` under an assignment
  `θ : Fin k → Fin n ⊕ C` on a frame `φ`.
- `DeductionSystem.StaticallyEquivalent`, `DeductionSystem.StaticEquivalenceSet`: static
  equivalence of frames and the decision problem `StaticEquivalence_D` (`main.tex:1485-1495`).
- `embedNoNonceTrace`, `freeConstsOfTerm`, `freeConstsOfTrace`, `traceToFrame`,
  `attackToFramePair`: the polynomial-time reduction mapping traces without `N`-constants to
  frames `φ_s = ν Const(s). s`.
- `AttackDetectabilityNoNonceSet`: the decision problem `AttackDetectability_{D ∪ N}` restricted
  to strands containing no symbols of `C_N`.
- `encTerm`, `encTrace`, `encFrame`: canonical binary encodings of terms, traces, and frames over
  arbitrary base encodings `encC`, `encX`, `encF`.

## Main results

- `attackDetectability_withNonces_iff_not_staticallyEquivalent`: universe-polymorphic semantic
  equivalence of `AttackDetectability_{D ∪ N}` (on `N`-free strands of equal shape) and
  non-static-equivalence of `φ_{s₁}, φ_{s₂}` wrt `D` (`main.tex:1526-1532`).
- `attackDetectability_withNonces_noNonce_iff`: version for arbitrary `(D.withNonces N)` traces
  satisfying `NoNonceSymbols`.
- `computableInPolyTime_attackToFramePair`: the reduction map `attackToFramePair` is computable in
  polynomial time on multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`).
- `attackDetectability_polyTimeReducible_compl_staticEquivalence`: **Theorem 3
  (`theo:decidability`)**, establishing `Cslib.Complexity.PolyTimeReducible` from
  `AttackDetectability_{D ∪ N}` (on `N`-free strands) to `(StaticEquivalence_D)ᶜ`.
- `not_attackDetectability_polyTimeReducible_staticEquivalence`: equivalent complementary
  reduction from `(AttackDetectability_{D ∪ N})ᶜ` to `StaticEquivalence_D`.
- `attackDetectability_mem_P_of_staticEquivalence_mem_P`: if `StaticEquivalence_D ∈ P`, then
  `AttackDetectability_{D ∪ N}` (on `N`-free strands) is in `P`.
- `decidableAttackDetectabilityOfStaticEquivalence`: decidability transfer in arbitrary universes.
-/

public section

namespace Papers.arxiv_2109_02802

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Frames and Static Equivalence (Appendix A, Definition 17) -/

/-- A frame `φ = ν ñ. s` (Definition 17, `main.tex:1468-1472`), given by a finite list of hidden
constants `ñ` (`hidden`) and a sequence of messages `[s_1, ..., s_n]` representing the positive
trace `s` (equivalently the substitution `σ_s` on `{x_1, ..., x_n}`). -/
@[ext] structure Frame (D : DeductionSystem.{u}) (C : Type v) (X : Type w) :
    Type max u v w where
  /-- Finite list of hidden (restricted) constants `ñ`. -/
  hidden : List C
  /-- Sequence of messages `[s_1, ..., s_n]` representing the positive trace `s`. -/
  msgs : List (D.lang.Term (C ⊕ X))

namespace Frame

variable {D : DeductionSystem.{u}} {C : Type v} {X : Type w}

/-- The positive trace `!s_1, ..., !s_n` associated to a frame `φ = ν ñ. s`. -/
def trace (φ : Frame D C X) : Trace (D.lang.Term (C ⊕ X)) :=
  Trace.ofSent φ.msgs

/-- `φ.trace` is always a positive trace. -/
theorem isPositive_trace (φ : Frame D C X) : Trace.IsPositive φ.trace :=
  Trace.isPositive_ofSent φ.msgs

/-- Evaluates `C θ σ_s` on a frame `φ = ν ñ. s`, where `C` is a `D`-public context over `Fin k`
and `θ : Fin k → Fin |s| ⊕ C` maps each context variable either to a frame position `x_i`
(`Sum.inl i`, substituted by `s_i`) or to a free constant `c ∈ C` (`Sum.inr c`). -/
def evalWithSub (φ : Frame D C X) {k : ℕ} (c : D.Context k)
    (θ : Fin k → Fin φ.msgs.length ⊕ C) : D.lang.Term (C ⊕ X) :=
  D.evalContextOver c fun j =>
    match θ j with
    | Sum.inl i => φ.msgs.get i
    | Sum.inr a => Term.var (Sum.inl a)

/-- Semantic characterization of `Frame.evalWithSub`. -/
theorem evalWithSub_eq (φ : Frame D C X) {k : ℕ} (c : D.Context k)
    (θ : Fin k → Fin φ.msgs.length ⊕ C) :
    φ.evalWithSub c θ = D.evalContextOver c (fun j =>
      match θ j with
      | Sum.inl i => φ.msgs.get i
      | Sum.inr a => Term.var (Sum.inl a)) := by
  rfl

end Frame

namespace DeductionSystem

/-- Static equivalence of two frames `φ₁ = ν ñ₁. s₁` and `φ₂ = ν ñ₂. s₂` wrt a deduction system
`D` (Decision Problem `StaticEquivalence_D`, `main.tex:1485-1495`): the frames have equal length,
and for every pair of `D`-public contexts `C₁, C₂` and every assignment `θ` into
`{x_1, ..., x_n} ∪ (C \ (ñ₁ ∪ ñ₂))`, `C₁ θ σ_{s₁} =_{E} C₂ θ σ_{s₁}` iff
`C₁ θ σ_{s₂} =_{E} C₂ θ σ_{s₂}`. -/
structure StaticallyEquivalent (D : DeductionSystem.{u}) {C : Type v} {X : Type w}
    (φ₁ φ₂ : Frame D C X) : Prop where
  /-- The two frames have equal length (`|s₁| = |s₂|`). -/
  length_eq : φ₁.msgs.length = φ₂.msgs.length
  /-- Every public context pair `(C₁, C₂)` with assignment `θ` avoiding `ñ₁ ∪ ñ₂` agrees on both
  frames modulo `=_{E}`. -/
  equiv_iff :
    ∀ (k : ℕ) (c₁ c₂ : D.Context k) (θ : Fin k → Fin φ₁.msgs.length ⊕ C),
      (∀ j a, θ j = Sum.inr a → a ∉ φ₁.hidden ∧ a ∉ φ₂.hidden) →
      (D.EqRel (φ₁.evalWithSub c₁ θ) (φ₁.evalWithSub c₂ θ) ↔
       D.EqRel
         (φ₂.evalWithSub c₁ (Sum.map (Fin.cast length_eq) id ∘ θ))
         (φ₂.evalWithSub c₂ (Sum.map (Fin.cast length_eq) id ∘ θ)))

/-- Static equivalence is reflexive. -/
theorem StaticallyEquivalent.refl (D : DeductionSystem.{u}) {C : Type v} {X : Type w}
    (φ : Frame D C X) : D.StaticallyEquivalent φ φ where
  length_eq := rfl
  equiv_iff k c₁ c₂ θ _ := by
    have hθ : Sum.map (Fin.cast rfl) id ∘ θ = θ := by
      funext j
      cases h : θ j <;> simp [h]
    rw [hθ]

/-- Static equivalence is symmetric. -/
theorem StaticallyEquivalent.symm {D : DeductionSystem.{u}} {C : Type v} {X : Type w}
    {φ₁ φ₂ : Frame D C X} (h : D.StaticallyEquivalent φ₁ φ₂) :
    D.StaticallyEquivalent φ₂ φ₁ where
  length_eq := h.length_eq.symm
  equiv_iff k c₁ c₂ θ hθ := by
    let θ₁ : Fin k → Fin φ₁.msgs.length ⊕ C := Sum.map (Fin.cast h.length_eq.symm) id ∘ θ
    have hθ₁ : ∀ j a, θ₁ j = Sum.inr a → a ∉ φ₁.hidden ∧ a ∉ φ₂.hidden := by
      intro j a hj
      cases hval : θ j with
      | inl i => simp only [θ₁, Function.comp_apply, hval, Sum.map_inl, reduceCtorEq] at hj
      | inr b =>
        simp only [θ₁, Function.comp_apply, hval, Sum.map_inr, id_eq, Sum.inr.injEq] at hj
        subst hj
        exact ⟨(hθ j b hval).2, (hθ j b hval).1⟩
    have hcomp : Sum.map (Fin.cast h.length_eq) id ∘ θ₁ = θ := by
      funext j
      cases hval : θ j <;> simp [θ₁, hval]
    have hiff := h.equiv_iff k c₁ c₂ θ₁ hθ₁
    rw [hcomp] at hiff
    exact hiff.symm

/-- Decision Problem `StaticEquivalence_D` (`main.tex:1485-1495`): the set of statically
equivalent pairs of frames `(φ₁, φ₂)`. -/
def StaticEquivalenceSet (D : DeductionSystem.{u}) (C : Type v) (X : Type w) :
    Set (Frame D C X × Frame D C X) :=
  { p | D.StaticallyEquivalent p.1 p.2 }

/-- Membership characterization for `StaticEquivalenceSet`. -/
theorem mem_staticEquivalenceSet_iff (D : DeductionSystem.{u}) {C : Type v} {X : Type w}
    (p : Frame D C X × Frame D C X) :
    p ∈ D.StaticEquivalenceSet C X ↔ D.StaticallyEquivalent p.1 p.2 := by
  rfl

end DeductionSystem

/-! ### Atom encoding of terms, free-constant extraction, and trace-to-frame map -/

/-- A tagged atom in the prefix serialization of a `D`-term over `C ⊕ X`, separating free
constants `C`, variables `X`, and function symbols `Σ i, D.lang.Functions i`. -/
abbrev TermAtom (D : DeductionSystem.{u}) (C : Type v) (X : Type w) : Type max u v w :=
  Option C × Option X × Option (Σ i, D.lang.Functions i)

/-- Maps a token from `FirstOrder.Language.Term.listEncode` into `TermAtom`. -/
private def encodeTermAtom {D : DeductionSystem.{u}} {C : Type v} {X : Type w} :
    (C ⊕ X) ⊕ (Σ i, D.lang.Functions i) → TermAtom D C X
  | Sum.inl (Sum.inl c) => (some c, none, none)
  | Sum.inl (Sum.inr x) => (none, some x, none)
  | Sum.inr f => (none, none, some f)

/-- `encodeTermAtom` is injective. -/
private theorem encodeTermAtom_injective {D : DeductionSystem.{u}} {C : Type v} {X : Type w} :
    Function.Injective (encodeTermAtom (D := D) (C := C) (X := X)) := by
  intro a b h
  rcases a with (c₁ | x₁) | f₁ <;> rcases b with (c₂ | x₂) | f₂ <;>
    simp only [encodeTermAtom, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false,
      and_true, true_and] at h
  · rw [h]
  · rw [h]
  · rw [h]

/-- Prefix atom-list serialization of a `D`-term over `C ⊕ X`. -/
def termToAtoms {D : DeductionSystem.{u}} {C : Type v} {X : Type w}
    (t : D.lang.Term (C ⊕ X)) : List (TermAtom D C X) :=
  t.listEncode.map encodeTermAtom

/-- `termToAtoms` is injective (via `FirstOrder.Language.Term.encoding`). -/
theorem termToAtoms_injective {D : DeductionSystem.{u}} {C : Type v} {X : Type w} :
    Function.Injective (termToAtoms (D := D) (C := C) (X := X)) := by
  have hEnc : Function.Injective (Term.listEncode (L := D.lang) (α := C ⊕ X)) := by
    intro t₁ t₂ h
    have h' : (Term.encoding (L := D.lang) (α := C ⊕ X)).encode t₁ =
        (Term.encoding (L := D.lang) (α := C ⊕ X)).encode t₂ := h
    have hd := congrArg (Term.encoding (L := D.lang) (α := C ⊕ X)).decode h'
    rw [(Term.encoding (L := D.lang) (α := C ⊕ X)).decode_encode,
      (Term.encoding (L := D.lang) (α := C ⊕ X)).decode_encode] at hd
    exact Option.some.inj hd
  exact (List.map_injective_iff.mpr encodeTermAtom_injective).comp hEnc

/-- Extracts the list of all free constants `c ∈ C` occurring in a term `t : D.lang.Term (C ⊕ X)`
(`Const(t)`). -/
def freeConstsOfTerm {D : DeductionSystem.{u}} {C : Type v} {X : Type w}
    (t : D.lang.Term (C ⊕ X)) : List C :=
  (termToAtoms t).flatMap fun a => a.1.elim [] fun c => [c]

/-- Helper: `Sum.inl v ∈ t.listEncode ↔ v ∈ t.varFinset`. -/
private theorem mem_listEncode_inl_iff {L : FirstOrder.Language.{u, 0}} {α : Type v}
    [DecidableEq α] (t : L.Term α) (v : α) :
    Sum.inl v ∈ t.listEncode ↔ v ∈ t.varFinset := by
  induction t with
  | var a =>
    simp only [Term.listEncode, List.mem_singleton, Sum.inl.injEq, Term.varFinset,
      Finset.mem_singleton]
  | @func n f ts ih =>
    simp only [Term.listEncode, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap,
      List.mem_finRange, true_and, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ]
    exact exists_congr fun i => ih i

/-- A constant `c : C` appears in `freeConstsOfTerm t` iff `Sum.inl c ∈ t.varFinset`. -/
theorem mem_freeConstsOfTerm_iff {D : DeductionSystem.{u}} {C : Type v} {X : Type w}
    [DecidableEq C] [DecidableEq X] (t : D.lang.Term (C ⊕ X)) (c : C) :
    c ∈ freeConstsOfTerm t ↔ Sum.inl c ∈ t.varFinset := by
  rw [← mem_listEncode_inl_iff]
  simp only [freeConstsOfTerm, termToAtoms, List.flatMap_map, List.mem_flatMap]
  constructor
  · rintro ⟨tok, htok, hc⟩
    rcases tok with (c' | x) | f
    · simp only [encodeTermAtom, Option.elim_some, List.mem_singleton] at hc
      subst hc
      exact htok
    · simp only [encodeTermAtom, Option.elim_none, List.not_mem_nil] at hc
    · simp only [encodeTermAtom, Option.elim_none, List.not_mem_nil] at hc
  · intro h
    refine ⟨Sum.inl (Sum.inl c), h, ?_⟩
    simp only [encodeTermAtom, Option.elim_some, List.mem_singleton]

/-- Extracts the list of all free constants occurring in a trace `s` (`Const(s)`). -/
def freeConstsOfTrace {D : DeductionSystem.{u}} {C : Type v} {X : Type w}
    (s : Trace (D.lang.Term (C ⊕ X))) : List C :=
  s.flatMap fun e => freeConstsOfTerm e.msg

/-- Membership characterization for `freeConstsOfTrace`. -/
theorem mem_freeConstsOfTrace_iff {D : DeductionSystem.{u}} {C : Type v} {X : Type w}
    [DecidableEq C] [DecidableEq X] (s : Trace (D.lang.Term (C ⊕ X))) (c : C) :
    c ∈ freeConstsOfTrace s ↔ ∃ e ∈ s, Sum.inl c ∈ e.msg.varFinset := by
  simp only [freeConstsOfTrace, List.mem_flatMap, mem_freeConstsOfTerm_iff]

/-- Converts a trace `s` into the frame `φ_s = ν Const(s). [s_1, ..., s_n]` (`main.tex:1515`). -/
def traceToFrame {D : DeductionSystem.{u}} {C : Type v} {X : Type w}
    (s : Trace (D.lang.Term (C ⊕ X))) : Frame D C X where
  hidden := freeConstsOfTrace s
  msgs := s.map LabeledMsg.msg

/-- Length of `(traceToFrame s).msgs` equals `s.length`. -/
@[simp] theorem traceToFrame_msgs_length {D : DeductionSystem.{u}} {C : Type v} {X : Type w}
    (s : Trace (D.lang.Term (C ⊕ X))) :
    (traceToFrame s).msgs.length = s.length := by
  simp only [traceToFrame, List.length_map]

/-- The `i`-th message of `traceToFrame s` is `(s.get i).msg`. -/
theorem traceToFrame_msgs_get {D : DeductionSystem.{u}} {C : Type v} {X : Type w}
    (s : Trace (D.lang.Term (C ⊕ X))) (i : Fin (traceToFrame s).msgs.length) :
    (traceToFrame s).msgs.get i = (s.get (i.cast (traceToFrame_msgs_length s))).msg := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [traceToFrame, List.getElem_map]
  rfl

/-- Embeds a `D`-trace into a `(D.withNonces N)`-trace containing no nonce symbols. -/
def embedNoNonceTrace {D : DeductionSystem.{u}} (N : Type u) {α : Type w}
    (s : Trace (D.lang.Term α)) : Trace ((D.withNonces N).lang.Term α) :=
  s.map fun e => ⟨e.polarity, D.embedNoNonce N e.msg⟩

/-- Length of `embedNoNonceTrace N s` equals `s.length`. -/
@[simp] theorem embedNoNonceTrace_length {D : DeductionSystem.{u}} (N : Type u) {α : Type w}
    (s : Trace (D.lang.Term α)) :
    (embedNoNonceTrace N s).length = s.length := by
  simp only [embedNoNonceTrace, List.length_map]

/-- Polarities of `embedNoNonceTrace N s` match `s`. -/
@[simp] theorem embedNoNonceTrace_polarities {D : DeductionSystem.{u}} (N : Type u) {α : Type w}
    (s : Trace (D.lang.Term α)) :
    (embedNoNonceTrace N s).map LabeledMsg.polarity = s.map LabeledMsg.polarity := by
  simp only [embedNoNonceTrace, List.map_map]
  rfl

/-- Every message in `embedNoNonceTrace N s` contains no nonce symbols. -/
theorem embedNoNonceTrace_noNonceSymbols {D : DeductionSystem.{u}} (N : Type u) {α : Type w}
    (s : Trace (D.lang.Term α)) :
    ∀ e ∈ embedNoNonceTrace N s, D.NoNonceSymbols N e.msg := by
  intro e he
  simp only [embedNoNonceTrace, List.mem_map] at he
  obtain ⟨e₀, _, rfl⟩ := he
  exact (D.noNonceSymbols_iff_exists_embedNoNonce N _).mpr ⟨e₀.msg, rfl⟩

/-- The decision problem `AttackDetectability_{D ∪ N}` restricted to strands containing no
symbols of `C_N` (`main.tex:1506-1509`), parameterized by pairs of `D`-traces lifted via
`embedNoNonceTrace`. -/
def AttackDetectabilityNoNonceSet (D : DeductionSystem.{u}) (N : Type u)
    (C : Type v) (X : Type w) :
    Set (Trace (D.lang.Term (C ⊕ X)) × Trace (D.lang.Term (C ⊕ X))) :=
  { p | (D.withNonces N).IsDetectable (embedNoNonceTrace N p.1) (embedNoNonceTrace N p.2) }

/-- Membership characterization for `AttackDetectabilityNoNonceSet`. -/
theorem mem_attackDetectabilityNoNonceSet_iff (D : DeductionSystem.{u}) (N : Type u)
    {C : Type v} {X : Type w}
    (p : Trace (D.lang.Term (C ⊕ X)) × Trace (D.lang.Term (C ⊕ X))) :
    p ∈ AttackDetectabilityNoNonceSet D N C X ↔
      (D.withNonces N).IsDetectable (embedNoNonceTrace N p.1) (embedNoNonceTrace N p.2) := by
  rfl

/-- The reduction function of Theorem 3 (`theo:decidability`, `main.tex:1514-1525`):
on equal-shape traces `(s₁, s₂)` it outputs `(traceToFrame s₁, traceToFrame s₂)`; on mismatched
polarity/length traces it outputs a fixed unequal-length (hence non-statically-equivalent) pair
`(⟨[], []⟩, ⟨[], [c₀]⟩)`. -/
def attackToFramePair {D : DeductionSystem.{u}} {C : Type v} {X : Type w} (c₀ : C)
    (p : Trace (D.lang.Term (C ⊕ X)) × Trace (D.lang.Term (C ⊕ X))) :
    Frame D C X × Frame D C X :=
  if decide (p.1.map LabeledMsg.polarity = p.2.map LabeledMsg.polarity) then
    (traceToFrame p.1, traceToFrame p.2)
  else
    (⟨[], []⟩, ⟨[], [Term.var (Sum.inl c₀)]⟩)

/-! ### Semantic core of Theorem 3 (`theo:decidability`) -/

/-- Helper: two relabelings that agree on `t.varFinset` produce equal terms. -/
private theorem relabel_congr_of_varFinset {L : FirstOrder.Language.{u, 0}} {α : Type v}
    {β : Type w} [DecidableEq α] (t : L.Term α) {f g : α → β}
    (h : ∀ a ∈ t.varFinset, f a = g a) :
    t.relabel f = t.relabel g := by
  induction t with
  | var a =>
    simp only [Term.relabel]
    exact congrArg Term.var (h a (Finset.mem_singleton_self a))
  | func fn ts ih =>
    simp only [Term.relabel]
    congr 1
    funext i
    apply ih i
    intro a ha
    exact h a (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)

/-- Helper: if `g (f a) = a` for all `a` in `t₁.varFinset ∪ t₂.varFinset`, then relabeling by `f`
preserves and reflects `D.EqRel`. -/
private theorem eqRel_relabel_iff_of_leftInv {D : DeductionSystem.{u}} {α : Type v} {β : Type w}
    [DecidableEq α] {t₁ t₂ : D.lang.Term α} {f : α → β} {g : β → α}
    (h₁ : ∀ a ∈ t₁.varFinset, g (f a) = a) (h₂ : ∀ a ∈ t₂.varFinset, g (f a) = a) :
    D.EqRel (t₁.relabel f) (t₂.relabel f) ↔ D.EqRel t₁ t₂ := by
  constructor
  · intro h
    have h' := D.eqRel_relabel h g
    rw [Term.relabel_relabel, Term.relabel_relabel] at h'
    have ht₁ : t₁.relabel (g ∘ f) = t₁ := by
      rw [relabel_congr_of_varFinset t₁ (f := g ∘ f) (g := id) h₁, Term.relabel_id]
    have ht₂ : t₂.relabel (g ∘ f) = t₂ := by
      rw [relabel_congr_of_varFinset t₂ (f := g ∘ f) (g := id) h₂, Term.relabel_id]
    rwa [ht₁, ht₂] at h'
  · intro h
    exact D.eqRel_relabel h f

/-- Helper: variables of `D.evalContextOver c σ` come from `varFinset (σ i)` for
`i ∈ c.varFinset`. -/
private theorem mem_varFinset_evalContextOver_iff {D : DeductionSystem.{u}} {ι : Type v}
    {α : Type w} [DecidableEq ι] [DecidableEq α]
    (c : D.ContextOver ι) (σ : ι → D.lang.Term α) (a : α) :
    a ∈ (D.evalContextOver c σ).varFinset ↔ ∃ i ∈ c.varFinset, a ∈ (σ i).varFinset := by
  induction c with
  | var i =>
    simp only [DeductionSystem.evalContextOver_var, Term.varFinset, Finset.mem_singleton,
      exists_eq_left]
  | func fn ts ih =>
    simp only [DeductionSystem.evalContextOver_func, Term.varFinset, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi, ha⟩ := (ih j).mp hj
      exact ⟨i, ⟨j, hi⟩, ha⟩
    · rintro ⟨i, ⟨j, hi⟩, ha⟩
      exact ⟨j, (ih j).mpr ⟨i, hi, ha⟩⟩

/-- Helper: `D.evalContextOver c σ` depends only on the values of `σ` on `c.varFinset`. -/
private theorem evalContextOver_congr_of_varFinset {D : DeductionSystem.{u}} {ι : Type v}
    {α : Type w} [DecidableEq ι] (c : D.ContextOver ι) {σ₁ σ₂ : ι → D.lang.Term α}
    (h : ∀ i ∈ c.varFinset, σ₁ i = σ₂ i) :
    D.evalContextOver c σ₁ = D.evalContextOver c σ₂ := by
  induction c with
  | var i =>
    simp only [DeductionSystem.evalContextOver_var]
    exact h i (Finset.mem_singleton_self i)
  | func fn ts ih =>
    simp only [DeductionSystem.evalContextOver_func]
    congr 1
    funext j
    exact ih j fun i hi => h i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩)

/-- Helper: `Term.relabel` preserves `varFinset` via `Finset.image`. -/
private theorem mem_varFinset_relabel_iff {L : FirstOrder.Language.{u, 0}} {α : Type v}
    {β : Type w} [DecidableEq α] [DecidableEq β] (t : L.Term α) (f : α → β) (b : β) :
    b ∈ (t.relabel f).varFinset ↔ ∃ a ∈ t.varFinset, f a = b := by
  induction t with
  | var a =>
    simp only [Term.relabel, Term.varFinset, Finset.mem_singleton, exists_eq_left]
    exact eq_comm
  | func fn ts ih =>
    simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨a, ha, rfl⟩ := (ih i).mp hi
      exact ⟨a, ⟨i, ha⟩, rfl⟩
    · rintro ⟨a, ⟨i, ha⟩, rfl⟩
      exact ⟨i, (ih i).mpr ⟨a, ha, rfl⟩⟩

/-- Helper: given any finite set `S : Finset α` and finite forbidden set `H : Finset β` inside an
infinite type `β`, there exists a map `ι : α → β` that is injective on `S` and avoids `H`. -/
private theorem exists_injOn_disjoint_of_infinite {α : Type*} {β : Type*} [Infinite β]
    (S : Finset α) (H : Finset β) :
    ∃ ι : α → β, Set.InjOn ι (S : Set α) ∧ ∀ a ∈ S, ι a ∉ H := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hne : Nonempty β := inferInstance
    obtain ⟨b₀⟩ := hne
    exact ⟨fun _ => b₀, by simp, by simp⟩
  | @insert a S' ha ih =>
    obtain ⟨ι, hinj, hdisj⟩ := ih
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (H ∪ S'.image ι)
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hb
    refine ⟨Function.update ι a b, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
      · rfl
      · have hne : y ≠ x := fun h => ha (h ▸ hy')
        rw [Function.update_self, Function.update_of_ne hne] at hxy
        exact (hb.2 y hy' hxy.symm).elim
      · have hne : x ≠ y := fun h => ha (h ▸ hx')
        rw [Function.update_of_ne hne, Function.update_self] at hxy
        exact (hb.2 x hx' hxy).elim
      · have hnex : x ≠ a := fun h => ha (h ▸ hx')
        have hney : y ≠ a := fun h => ha (h ▸ hy')
        rw [Function.update_of_ne hnex, Function.update_of_ne hney] at hxy
        exact hinj hx' hy' hxy
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx'
      · simp only [Function.update_self]
        exact hb.1
      · have hne : x ≠ a := fun h => ha (h ▸ hx')
        rw [Function.update_of_ne hne]
        exact hdisj x hx'

/-- **Semantic core of Theorem 3 (`theo:decidability`, `main.tex:1526-1571`)**: for any deduction
system `D`, infinite supplies of nonces `N` and free constants `C`, and any two `D`-traces
`s₁, s₂` of equal shape (identical polarity sequence, hence equal length), their lifts into
`D ∪ N` are refinement-equivalent iff their frames `φ_{s₁} = ν Const(s₁). s₁` and
`φ_{s₂} = ν Const(s₂). s₂` are statically equivalent wrt `D`. -/
theorem refinementEquiv_withNonces_iff_staticallyEquivalent
    (D : DeductionSystem.{u}) (N : Type u) {C : Type v} {X : Type w}
    [Infinite N] [Infinite C]
    {s₁ s₂ : Trace (D.lang.Term (C ⊕ X))}
    (hpol : s₁.map LabeledMsg.polarity = s₂.map LabeledMsg.polarity) :
    (D.withNonces N).RefinementEquiv (embedNoNonceTrace N s₁) (embedNoNonceTrace N s₂) ↔
      D.StaticallyEquivalent (traceToFrame s₁) (traceToFrame s₂) := by
  classical
  have hlen : s₁.length = s₂.length := by
    have := congrArg List.length hpol
    simpa only [List.length_map] using this
  have hlenE : (embedNoNonceTrace N s₁).length = (embedNoNonceTrace N s₂).length := by
    simp only [embedNoNonceTrace_length, hlen]
  have hpolE : (embedNoNonceTrace N s₁).map LabeledMsg.polarity =
      (embedNoNonceTrace N s₂).map LabeledMsg.polarity := by
    simp only [embedNoNonceTrace_polarities, hpol]
  have hlenF : (traceToFrame s₁).msgs.length = (traceToFrame s₂).msgs.length := by
    simp only [traceToFrame_msgs_length, hlen]
  constructor
  -- Direction (→): `(D ∪ N)`-refinement equivalence implies `D`-static equivalence.
  · intro hRef
    refine ⟨hlenF, fun k c₁ c₂ θ hθ => ?_⟩
    -- Collect the finite set `T` of free constants introduced by `θ`.
    let T : Finset C :=
      Finset.univ.biUnion fun j : Fin k =>
        match θ j with
        | Sum.inl _ => ∅
        | Sum.inr a => {a}
    have hT_mem : ∀ j a, θ j = Sum.inr a → a ∈ T := by
      intro j a hj
      simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, by simp only [hj, Finset.mem_singleton]⟩
    have hT_disj : ∀ a ∈ T, a ∉ (traceToFrame s₁).hidden ∧ a ∉ (traceToFrame s₂).hidden := by
      intro a ha
      simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
      obtain ⟨j, hj⟩ := ha
      cases hval : θ j with
      | inl i => simp only [hval, Finset.notMem_empty] at hj
      | inr b =>
        simp only [hval, Finset.mem_singleton] at hj
        subst hj
        exact hθ j a hval
    -- Map `T` injectively into `N`.
    obtain ⟨κ, hκInj, _⟩ := exists_injOn_disjoint_of_infinite (β := N) T ∅
    let r : Fin k → N ⊕ Fin (embedNoNonceTrace N s₁).length := fun j =>
      match θ j with
      | Sum.inl i => Sum.inr (i.cast (by simp only [traceToFrame_msgs_length,
          embedNoNonceTrace_length]))
      | Sum.inr a => Sum.inl (κ a)
    let e₁ : (D.withNonces N).Context (embedNoNonceTrace N s₁).length :=
      (D.withNoncesContextEquiv N (Fin (embedNoNonceTrace N s₁).length)).symm (c₁.relabel r)
    let e₂ : (D.withNonces N).Context (embedNoNonceTrace N s₁).length :=
      (D.withNoncesContextEquiv N (Fin (embedNoNonceTrace N s₁).length)).symm (c₂.relabel r)
    -- Apply refinement equivalence to `(e₁, e₂)`.
    have hRefIff :
        Trace.SatisfiesEq (D.withNonces N) (embedNoNonceTrace N s₁) e₁ e₂ ↔
          Trace.SatisfiesEq (D.withNonces N) (embedNoNonceTrace N s₂)
            (e₁.relabel (Fin.cast hlenE)) (e₂.relabel (Fin.cast hlenE)) := by
      obtain ⟨h12, h21⟩ := (DeductionSystem.refinementEquiv_iff _ _ _).mp hRef
      constructor
      · intro h1
        exact h21.preserves_eq e₁ e₂ h1
      · intro h2
        have h1 := h12.preserves_eq (e₁.relabel (Fin.cast hlenE)) (e₂.relabel (Fin.cast hlenE)) h2
        have hcomp : Fin.cast hlenE.symm ∘ Fin.cast hlenE = id := by funext i; rfl
        simpa only [Term.relabel_relabel, hcomp, Term.relabel_id] using h1
    -- Define the left-invertible renaming `f : C ⊕ X → N ⊕ (C ⊕ X)` sending `a ∈ T` to `κ a`.
    let f : C ⊕ X → N ⊕ (C ⊕ X) := fun v =>
      match v with
      | Sum.inl a => if a ∈ T then Sum.inl (κ a) else Sum.inr (Sum.inl a)
      | Sum.inr x => Sum.inr (Sum.inr x)
    have hneC : Nonempty C := inferInstance
    obtain ⟨cDefault⟩ := hneC
    let g : N ⊕ (C ⊕ X) → C ⊕ X := fun w =>
      match w with
      | Sum.inr y => y
      | Sum.inl n =>
        if h : ∃ a ∈ T, κ a = n then Sum.inl (Classical.choose h) else Sum.inl cDefault
    have hgf : ∀ v : C ⊕ X, g (f v) = v := by
      intro v
      rcases v with a | x
      · by_cases ha : a ∈ T
        · simp only [f, g, ha, ↓reduceIte]
          have hex : ∃ a' ∈ T, κ a' = κ a := ⟨a, ha, rfl⟩
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          have hspec := Classical.choose_spec hex
          exact congrArg Sum.inl (hκInj hspec.1 ha hspec.2)
        · simp only [f, g, ha, ↓reduceIte]
      · rfl
    -- Show `f` maps `s₁` and `s₂` messages identically to `Sum.inr`.
    have hf_msg₁ : ∀ i : Fin s₁.length,
        (s₁.get i).msg.relabel f = (s₁.get i).msg.relabel Sum.inr := by
      intro i
      apply relabel_congr_of_varFinset
      intro v hv
      rcases v with a | x
      · have haH : a ∈ (traceToFrame s₁).hidden :=
          (mem_freeConstsOfTrace_iff s₁ a).mpr ⟨s₁.get i, List.get_mem s₁ i, hv⟩
        have haT : a ∉ T := fun h => (hT_disj a h).1 haH
        simp only [f, haT, ↓reduceIte]
      · rfl
    have hf_msg₂ : ∀ i : Fin s₂.length,
        (s₂.get i).msg.relabel f = (s₂.get i).msg.relabel Sum.inr := by
      intro i
      apply relabel_congr_of_varFinset
      intro v hv
      rcases v with a | x
      · have haH : a ∈ (traceToFrame s₂).hidden :=
          (mem_freeConstsOfTrace_iff s₂ a).mpr ⟨s₂.get i, List.get_mem s₂ i, hv⟩
        have haT : a ∉ T := fun h => (hT_disj a h).2 haH
        simp only [f, haT, ↓reduceIte]
      · rfl
    -- Rewrite `constantsToVars` of `e_m` on `embedNoNonceTrace N s₁` and `s₂`.
    have heval₁ : ∀ (c : D.Context k),
        Term.constantsToVars (Trace.evalContext (D.withNonces N) (embedNoNonceTrace N s₁)
          ((D.withNoncesContextEquiv N (Fin (embedNoNonceTrace N s₁).length)).symm
            (c.relabel r))) =
          ((traceToFrame s₁).evalWithSub c θ).relabel f := by
      intro c
      rw [Trace.evalContext_eq, (D.withNonces N).evalContext_eq_evalContextOver]
      have hmsg : (fun i : Fin (embedNoNonceTrace N s₁).length =>
          ((embedNoNonceTrace N s₁).get i).msg) =
          fun i => D.embedNoNonce N (s₁.get (i.cast (embedNoNonceTrace_length N s₁))).msg := by
        funext i
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp only [embedNoNonceTrace, List.getElem_map]
        rfl
      rw [hmsg, D.constantsToVars_evalContextOver_withNonces N, Equiv.apply_symm_apply,
        Frame.evalWithSub_eq, D.relabel_evalContextOver, D.evalContextOver_relabel]
      congr 1
      funext j
      cases hval : θ j with
      | inl i =>
        simp only [Function.comp_apply, r, hval, Sum.elim_inr, traceToFrame_msgs_get]
        exact (hf_msg₁ _).symm
      | inr a =>
        simp only [Function.comp_apply, r, hval, Sum.elim_inl, Term.relabel, f,
          hT_mem j a hval, ↓reduceIte]
    have heval₂ : ∀ (c : D.Context k),
        Term.constantsToVars (Trace.evalContext (D.withNonces N) (embedNoNonceTrace N s₂)
          (((D.withNoncesContextEquiv N (Fin (embedNoNonceTrace N s₁).length)).symm
            (c.relabel r)).relabel (Fin.cast hlenE))) =
          ((traceToFrame s₂).evalWithSub c (Sum.map (Fin.cast hlenF) id ∘ θ)).relabel f := by
      intro c
      rw [Trace.evalContext_eq, (D.withNonces N).evalContext_eq_evalContextOver]
      have hmsg : (fun i : Fin (embedNoNonceTrace N s₂).length =>
          ((embedNoNonceTrace N s₂).get i).msg) =
          fun i => D.embedNoNonce N (s₂.get (i.cast (embedNoNonceTrace_length N s₂))).msg := by
        funext i
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp only [embedNoNonceTrace, List.getElem_map]
        rfl
      rw [hmsg, (D.withNonces N).evalContextOver_relabel]
      have hcomp : (fun i : Fin (embedNoNonceTrace N s₂).length =>
            D.embedNoNonce N (s₂.get (i.cast (embedNoNonceTrace_length N s₂))).msg) ∘
            Fin.cast hlenE =
          fun i : Fin (embedNoNonceTrace N s₁).length =>
            D.embedNoNonce N
              (s₂.get (i.cast ((embedNoNonceTrace_length N s₁).trans hlen))).msg := by
        funext i
        rfl
      rw [hcomp, D.constantsToVars_evalContextOver_withNonces N, Equiv.apply_symm_apply,
        Frame.evalWithSub_eq, D.relabel_evalContextOver, D.evalContextOver_relabel]
      congr 1
      funext j
      cases hval : θ j with
      | inl i =>
        simp only [Function.comp_apply, r, hval, Sum.map_inl, Sum.elim_inr,
          traceToFrame_msgs_get]
        exact (hf_msg₂ _).symm
      | inr a =>
        simp only [Function.comp_apply, r, hval, Sum.map_inr, id_eq, Sum.elim_inl,
          Term.relabel, f, hT_mem j a hval, ↓reduceIte]
    rw [Trace.satisfiesEq_iff, Trace.satisfiesEq_iff,
      D.eqRel_withNonces_iff N, D.eqRel_withNonces_iff N,
      heval₁ c₁, heval₁ c₂, heval₂ c₁, heval₂ c₂] at hRefIff
    rw [eqRel_relabel_iff_of_leftInv (fun a _ => hgf a) (fun a _ => hgf a),
      eqRel_relabel_iff_of_leftInv (fun a _ => hgf a) (fun a _ => hgf a)] at hRefIff
    exact hRefIff
  -- Direction (←): `D`-static equivalence implies `(D ∪ N)`-refinement equivalence.
  · intro hSE
    suffices hEquiv : ∀ (c₁ c₂ : (D.withNonces N).Context (embedNoNonceTrace N s₁).length),
        Trace.SatisfiesEq (D.withNonces N) (embedNoNonceTrace N s₁) c₁ c₂ ↔
          Trace.SatisfiesEq (D.withNonces N) (embedNoNonceTrace N s₂)
            (c₁.relabel (Fin.cast hlenE)) (c₂.relabel (Fin.cast hlenE)) by
      rw [DeductionSystem.refinementEquiv_iff]
      refine ⟨⟨hlenE, hpolE, fun c₁ c₂ h2 => ?_⟩,
        ⟨hlenE.symm, hpolE.symm, fun c₁ c₂ h1 => (hEquiv c₁ c₂).mp h1⟩⟩
      have hcomp : Fin.cast hlenE ∘ Fin.cast hlenE.symm = id := by funext i; rfl
      have h1 := (hEquiv (c₁.relabel (Fin.cast hlenE.symm)) (c₂.relabel (Fin.cast hlenE.symm))).mpr
        (by simpa only [Term.relabel_relabel, hcomp, Term.relabel_id] using h2)
      exact h1
    intro c₁ c₂
    let d₁ : D.ContextOver (N ⊕ Fin (embedNoNonceTrace N s₁).length) :=
      D.withNoncesContextEquiv N _ c₁
    let d₂ : D.ContextOver (N ⊕ Fin (embedNoNonceTrace N s₁).length) :=
      D.withNoncesContextEquiv N _ c₂
    let V : Finset (N ⊕ Fin (embedNoNonceTrace N s₁).length) := d₁.varFinset ∪ d₂.varFinset
    let S : Finset N :=
      V.biUnion fun v =>
        match v with
        | Sum.inl n => {n}
        | Sum.inr _ => ∅
    have hS_mem : ∀ n, Sum.inl n ∈ V → n ∈ S := by
      intro n hn
      simp only [S, Finset.mem_biUnion]
      exact ⟨Sum.inl n, hn, Finset.mem_singleton_self n⟩
    let H : Finset C := ((traceToFrame s₁).hidden ++ (traceToFrame s₂).hidden).toFinset
    obtain ⟨ι, hιInj, hιDisj⟩ := exists_injOn_disjoint_of_infinite (β := C) S H
    have hιAvoid : ∀ n ∈ S,
        ι n ∉ (traceToFrame s₁).hidden ∧ ι n ∉ (traceToFrame s₂).hidden := by
      intro n hn
      have hnot := hιDisj n hn
      simp only [H, List.mem_toFinset, List.mem_append, not_or] at hnot
      exact hnot
    -- Enumerate `V` via `Fin V.card` and index with `Fin (V.card + 1)` to handle empty `V`.
    let eV : V ≃ Fin V.card := V.equivFin
    let k' := V.card + 1
    let toIdx : N ⊕ Fin (embedNoNonceTrace N s₁).length → Fin k' := fun v =>
      if hv : v ∈ V then (eV ⟨v, hv⟩).castSucc else Fin.last V.card
    let c₁' : D.Context k' := d₁.relabel toIdx
    let c₂' : D.Context k' := d₂.relabel toIdx
    -- Pick a fresh constant `cFresh ∉ H` for the dummy index `Fin.last V.card`.
    obtain ⟨cFresh, hcFresh⟩ := Infinite.exists_notMem_finset H
    let θ' : Fin k' → Fin (traceToFrame s₁).msgs.length ⊕ C := fun j =>
      if hj : j.val < V.card then
        match (eV.symm ⟨j.val, hj⟩).val with
        | Sum.inl n => Sum.inr (ι n)
        | Sum.inr i => Sum.inl (i.cast (by simp only [embedNoNonceTrace_length,
            traceToFrame_msgs_length]))
      else
        Sum.inr cFresh
    have hθ' : ∀ j a, θ' j = Sum.inr a →
        a ∉ (traceToFrame s₁).hidden ∧ a ∉ (traceToFrame s₂).hidden := by
      intro j a hj
      by_cases hlt : j.val < V.card
      · simp only [θ', dite_eq_left_of_eq_true (eq_true hlt)] at hj
        cases hv : (eV.symm ⟨j.val, hlt⟩).val with
        | inl n =>
          simp only [hv, Sum.inr.injEq] at hj
          subst hj
          have hmemV : Sum.inl n ∈ V := hv ▸ (eV.symm ⟨j.val, hlt⟩).property
          exact hιAvoid n (hS_mem n hmemV)
        | inr i =>
          simp only [hv, reduceCtorEq] at hj
      · simp only [θ', dite_eq_right_of_eq_false (eq_false hlt), Sum.inr.injEq] at hj
        subst hj
        simp only [H, List.mem_toFinset, List.mem_append, not_or] at hcFresh
        exact hcFresh
    -- Define the renaming `f : N ⊕ (C ⊕ X) → C ⊕ X` sending `n` to `ι n`, and its left inverse `g`.
    let f : N ⊕ (C ⊕ X) → C ⊕ X := fun w =>
      match w with
      | Sum.inl n => Sum.inl (ι n)
      | Sum.inr y => y
    let g : C ⊕ X → N ⊕ (C ⊕ X) := fun v =>
      match v with
      | Sum.inr x => Sum.inr (Sum.inr x)
      | Sum.inl c =>
        if h : ∃ n ∈ S, ι n = c then Sum.inl (Classical.choose h) else Sum.inr (Sum.inl c)
    have hgf_inl : ∀ n ∈ S, g (f (Sum.inl n)) = Sum.inl n := by
      intro n hn
      simp only [f, g]
      have hex : ∃ n' ∈ S, ι n' = ι n := ⟨n, hn, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hspec := Classical.choose_spec hex
      exact congrArg Sum.inl (hιInj hspec.1 hn hspec.2)
    have hgf_inr_c : ∀ c ∈ H, g (f (Sum.inr (Sum.inl c))) = Sum.inr (Sum.inl c) := by
      intro c hc
      simp only [f, g]
      have hno : ¬ ∃ n ∈ S, ι n = c := by
        rintro ⟨n, hn, rfl⟩
        exact hιDisj n hn hc
      rw [dite_eq_right_of_eq_false (eq_false hno)]
    -- Show `g (f w) = w` on every variable occurring in the evaluated terms.
    have hgf_eval : ∀ (d : D.ContextOver (N ⊕ Fin (embedNoNonceTrace N s₁).length))
        (hd : d.varFinset ⊆ V)
        (s : Trace (D.lang.Term (C ⊕ X))) (hs : s.length = (embedNoNonceTrace N s₁).length)
        (hH : ∀ c ∈ freeConstsOfTrace s, c ∈ H),
        ∀ w ∈ (D.evalContextOver d (Sum.elim (fun n => Term.var (Sum.inl n))
          (fun i => (s.get (i.cast hs.symm)).msg.relabel Sum.inr))).varFinset,
          g (f w) = w := by
      intro d hd s hs hH w hw
      rw [mem_varFinset_evalContextOver_iff] at hw
      obtain ⟨v, hv, hwv⟩ := hw
      rcases v with n | i
      · simp only [Sum.elim_inl, Term.varFinset, Finset.mem_singleton] at hwv
        subst hwv
        exact hgf_inl n (hS_mem n (hd hv))
      · simp only [Sum.elim_inr, mem_varFinset_relabel_iff] at hwv
        obtain ⟨y, hy, rfl⟩ := hwv
        rcases y with c | x
        · exact hgf_inr_c c (hH c ((mem_freeConstsOfTrace_iff s c).mpr
            ⟨s.get (i.cast hs.symm), List.get_mem _ _, hy⟩))
        · rfl
    -- Compute `(u₁).relabel f = φ₁.evalWithSub c₁' θ'` and similarly on `s₂`.
    have htoIdx_eq₁ : ∀ (d : D.ContextOver (N ⊕ Fin (embedNoNonceTrace N s₁).length))
        (hd : d.varFinset ⊆ V),
        (D.evalContextOver d (Sum.elim (fun n => Term.var (Sum.inl n))
          (fun i => (s₁.get (i.cast (embedNoNonceTrace_length N s₁))).msg.relabel Sum.inr))).relabel
          f = (traceToFrame s₁).evalWithSub (d.relabel toIdx) θ' := by
      intro d hd
      rw [D.relabel_evalContextOver, Frame.evalWithSub_eq, D.evalContextOver_relabel]
      apply evalContextOver_congr_of_varFinset d
      intro v hv
      have hvV : v ∈ V := hd hv
      simp only [Function.comp_apply, toIdx, dite_eq_left_of_eq_true (eq_true hvV), θ',
        Fin.val_castSucc, dite_eq_left_of_eq_true (eq_true (eV ⟨v, hvV⟩).isLt)]
      have hev : eV.symm ⟨(eV ⟨v, hvV⟩).val, (eV ⟨v, hvV⟩).isLt⟩ = ⟨v, hvV⟩ := by
        simpa only [Fin.eta] using eV.symm_apply_apply ⟨v, hvV⟩
      rw [hev]
      rcases v with n | i
      · rfl
      · simp only [Sum.elim_inr, Term.relabel_relabel, traceToFrame_msgs_get]
        have hf_inr : f ∘ Sum.inr = id := rfl
        rw [hf_inr, Term.relabel_id]
        rfl
    have htoIdx_eq₂ : ∀ (d : D.ContextOver (N ⊕ Fin (embedNoNonceTrace N s₁).length))
        (hd : d.varFinset ⊆ V),
        (D.evalContextOver d (Sum.elim (fun n => Term.var (Sum.inl n))
          (fun i => (s₂.get (i.cast ((embedNoNonceTrace_length N s₁).trans hlen))).msg.relabel
            Sum.inr))).relabel f =
          (traceToFrame s₂).evalWithSub (d.relabel toIdx)
            (Sum.map (Fin.cast hlenF) id ∘ θ') := by
      intro d hd
      rw [D.relabel_evalContextOver, Frame.evalWithSub_eq, D.evalContextOver_relabel]
      apply evalContextOver_congr_of_varFinset d
      intro v hv
      have hvV : v ∈ V := hd hv
      simp only [Function.comp_apply, toIdx, dite_eq_left_of_eq_true (eq_true hvV), θ',
        Fin.val_castSucc, dite_eq_left_of_eq_true (eq_true (eV ⟨v, hvV⟩).isLt)]
      have hev : eV.symm ⟨(eV ⟨v, hvV⟩).val, (eV ⟨v, hvV⟩).isLt⟩ = ⟨v, hvV⟩ := by
        simpa only [Fin.eta] using eV.symm_apply_apply ⟨v, hvV⟩
      rw [hev]
      rcases v with n | i
      · rfl
      · simp only [Sum.elim_inr, Term.relabel_relabel, Sum.map_inl, traceToFrame_msgs_get]
        have hf_inr : f ∘ Sum.inr = id := rfl
        rw [hf_inr, Term.relabel_id]
        rfl
    -- Now connect `SatisfiesEq` on `t₁` and `t₂` via `constantsToVars_evalContextOver_withNonces`.
    have hc_t₁ : ∀ (c : (D.withNonces N).Context (embedNoNonceTrace N s₁).length),
        Term.constantsToVars (Trace.evalContext (D.withNonces N) (embedNoNonceTrace N s₁) c) =
          D.evalContextOver (D.withNoncesContextEquiv N _ c)
            (Sum.elim (fun n => Term.var (Sum.inl n))
              (fun i => (s₁.get (i.cast (embedNoNonceTrace_length N s₁))).msg.relabel
                Sum.inr)) := by
      intro c
      rw [Trace.evalContext_eq, (D.withNonces N).evalContext_eq_evalContextOver]
      have hmsg : (fun i : Fin (embedNoNonceTrace N s₁).length =>
          ((embedNoNonceTrace N s₁).get i).msg) =
          fun i => D.embedNoNonce N (s₁.get (i.cast (embedNoNonceTrace_length N s₁))).msg := by
        funext i
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp only [embedNoNonceTrace, List.getElem_map]
        rfl
      rw [hmsg]
      exact D.constantsToVars_evalContextOver_withNonces N c _
    have hc_t₂ : ∀ (c : (D.withNonces N).Context (embedNoNonceTrace N s₁).length),
        Term.constantsToVars (Trace.evalContext (D.withNonces N) (embedNoNonceTrace N s₂)
          (c.relabel (Fin.cast hlenE))) =
          D.evalContextOver (D.withNoncesContextEquiv N _ c)
            (Sum.elim (fun n => Term.var (Sum.inl n))
              (fun i => (s₂.get (i.cast ((embedNoNonceTrace_length N s₁).trans hlen))).msg.relabel
                Sum.inr)) := by
      intro c
      rw [Trace.evalContext_eq, (D.withNonces N).evalContext_eq_evalContextOver]
      have hmsg : (fun i : Fin (embedNoNonceTrace N s₂).length =>
          ((embedNoNonceTrace N s₂).get i).msg) =
          fun i => D.embedNoNonce N (s₂.get (i.cast (embedNoNonceTrace_length N s₂))).msg := by
        funext i
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp only [embedNoNonceTrace, List.getElem_map]
        rfl
      rw [hmsg, (D.withNonces N).evalContextOver_relabel]
      have hcomp : (fun i : Fin (embedNoNonceTrace N s₂).length =>
            D.embedNoNonce N (s₂.get (i.cast (embedNoNonceTrace_length N s₂))).msg) ∘
            Fin.cast hlenE =
          fun i : Fin (embedNoNonceTrace N s₁).length =>
            D.embedNoNonce N
              (s₂.get (i.cast ((embedNoNonceTrace_length N s₁).trans hlen))).msg := by
        funext i
        rfl
      rw [hcomp]
      exact D.constantsToVars_evalContextOver_withNonces N c _
    rw [Trace.satisfiesEq_iff, Trace.satisfiesEq_iff,
      D.eqRel_withNonces_iff N, D.eqRel_withNonces_iff N,
      hc_t₁ c₁, hc_t₁ c₂, hc_t₂ c₁, hc_t₂ c₂]
    have hH₁ : ∀ c ∈ freeConstsOfTrace s₁, c ∈ H := fun c hc =>
      List.mem_toFinset.mpr (List.mem_append_left _ hc)
    have hH₂ : ∀ c ∈ freeConstsOfTrace s₂, c ∈ H := fun c hc =>
      List.mem_toFinset.mpr (List.mem_append_right _ hc)
    rw [← eqRel_relabel_iff_of_leftInv
        (hgf_eval d₁ Finset.subset_union_left s₁ (embedNoNonceTrace_length N s₁).symm hH₁)
        (hgf_eval d₂ Finset.subset_union_right s₁ (embedNoNonceTrace_length N s₁).symm hH₁),
      ← eqRel_relabel_iff_of_leftInv
        (hgf_eval d₁ Finset.subset_union_left s₂ ((embedNoNonceTrace_length N s₁).trans hlen).symm
          hH₂)
        (hgf_eval d₂ Finset.subset_union_right s₂ ((embedNoNonceTrace_length N s₁).trans hlen).symm
          hH₂)]
    rw [htoIdx_eq₁ d₁ Finset.subset_union_left, htoIdx_eq₁ d₂ Finset.subset_union_right,
      htoIdx_eq₂ d₁ Finset.subset_union_left, htoIdx_eq₂ d₂ Finset.subset_union_right]
    exact hSE.equiv_iff k' c₁' c₂' θ' hθ'

/-- Semantic correctness of `attackToFramePair` on arbitrary pairs of `D`-traces `(s₁, s₂)`
(covering both equal-shape and mismatched-shape cases, `main.tex:1520-1532`). -/
theorem mem_attackDetectabilityNoNonceSet_iff_not_mem_staticEquivalenceSet
    (D : DeductionSystem.{u}) (N : Type u) {C : Type v} {X : Type w}
    [Infinite N] [Infinite C] (c₀ : C)
    (p : Trace (D.lang.Term (C ⊕ X)) × Trace (D.lang.Term (C ⊕ X))) :
    p ∈ AttackDetectabilityNoNonceSet D N C X ↔
      attackToFramePair c₀ p ∉ D.StaticEquivalenceSet C X := by
  rw [mem_attackDetectabilityNoNonceSet_iff, DeductionSystem.isDetectable_iff,
    DeductionSystem.mem_staticEquivalenceSet_iff]
  simp only [attackToFramePair]
  by_cases hpol : p.1.map LabeledMsg.polarity = p.2.map LabeledMsg.polarity
  · simp only [decide_eq_true hpol, ↓reduceIte]
    exact not_congr (refinementEquiv_withNonces_iff_staticallyEquivalent D N hpol)
  · simp only [decide_eq_false hpol, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro _ hSE
      have hl := hSE.length_eq
      simp only [List.length_nil, List.length_singleton, zero_ne_one] at hl
    · intro _ hRef
      have hp := ((DeductionSystem.refinementEquiv_iff _ _ _).mp hRef).1.polarities_eq
      simp only [embedNoNonceTrace_polarities] at hp
      exact hpol hp

/-- Corollary for arbitrary `(D.withNonces N)`-traces whose messages satisfy `NoNonceSymbols`:
they are detectable wrt `D ∪ N` iff the frames obtained from their `D`-preimages are not
statically equivalent wrt `D`. -/
theorem attackDetectability_withNonces_noNonce_iff
    (D : DeductionSystem.{u}) (N : Type u) {C : Type v} {X : Type w}
    [Infinite N] [Infinite C]
    {t₁ t₂ : Trace ((D.withNonces N).lang.Term (C ⊕ X))}
    (h₁ : ∀ e ∈ t₁, D.NoNonceSymbols N e.msg)
    (h₂ : ∀ e ∈ t₂, D.NoNonceSymbols N e.msg) :
    ∃ (s₁ s₂ : Trace (D.lang.Term (C ⊕ X))),
      embedNoNonceTrace N s₁ = t₁ ∧ embedNoNonceTrace N s₂ = t₂ ∧
      ((D.withNonces N).IsDetectable t₁ t₂ ↔
        (s₁.map LabeledMsg.polarity ≠ s₂.map LabeledMsg.polarity ∨
          ¬ D.StaticallyEquivalent (traceToFrame s₁) (traceToFrame s₂))) := by
  have liftTrace : ∀ (t : Trace ((D.withNonces N).lang.Term (C ⊕ X))),
      (∀ e ∈ t, D.NoNonceSymbols N e.msg) →
      ∃ s : Trace (D.lang.Term (C ⊕ X)), embedNoNonceTrace N s = t := by
    intro t ht
    induction t with
    | nil => exact ⟨[], rfl⟩
    | cons e rest ih =>
      rcases e with ⟨pol, msg⟩
      obtain ⟨m, hm⟩ := (D.noNonceSymbols_iff_exists_embedNoNonce N msg).mp
        (ht ⟨pol, msg⟩ List.mem_cons_self)
      obtain ⟨s, hs⟩ := ih fun e' he' => ht e' (List.mem_cons_of_mem _ he')
      refine ⟨⟨pol, m⟩ :: s, ?_⟩
      simp only [embedNoNonceTrace, List.map_cons, hm]
      exact congrArg (LabeledMsg.mk pol msg :: ·) hs
  obtain ⟨s₁, hs₁⟩ := liftTrace t₁ h₁
  obtain ⟨s₂, hs₂⟩ := liftTrace t₂ h₂
  refine ⟨s₁, s₂, hs₁, hs₂, ?_⟩
  subst hs₁; subst hs₂
  by_cases hpol : s₁.map LabeledMsg.polarity = s₂.map LabeledMsg.polarity
  · simp only [hpol, ne_eq, not_true_eq_false, false_or, DeductionSystem.isDetectable_iff]
    exact not_congr (refinementEquiv_withNonces_iff_staticallyEquivalent D N hpol)
  · simp only [ne_eq, hpol, not_false_eq_true, true_or, iff_true, DeductionSystem.isDetectable_iff]
    intro hRef
    have hp := ((DeductionSystem.refinementEquiv_iff _ _ _).mp hRef).1.polarities_eq
    simp only [embedNoNonceTrace_polarities] at hp
    exact hpol hp

/-- Decidability transfer (arbitrary universes): if `StaticEquivalence_D` is decidable on
`Frame D C X`, then `AttackDetectability_{D ∪ N}` is decidable on `N`-free strands. -/
noncomputable def decidableAttackDetectabilityOfStaticEquivalence
    (D : DeductionSystem.{u}) (N : Type u) {C : Type v} {X : Type w}
    [Infinite N] [Infinite C]
    (decSE : ∀ φ₁ φ₂ : Frame D C X, Decidable (D.StaticallyEquivalent φ₁ φ₂))
    (s₁ s₂ : Trace (D.lang.Term (C ⊕ X))) :
    Decidable ((D.withNonces N).IsDetectable (embedNoNonceTrace N s₁) (embedNoNonceTrace N s₂)) :=
  let c₀ : C := Classical.choice (inferInstance : Nonempty C)
  let q := attackToFramePair c₀ (s₁, s₂)
  let _ : Decidable (D.StaticallyEquivalent q.1 q.2) := decSE q.1 q.2
  decidable_of_iff (¬ D.StaticallyEquivalent q.1 q.2)
    (by
      rw [← DeductionSystem.mem_staticEquivalenceSet_iff,
        ← mem_attackDetectabilityNoNonceSet_iff_not_mem_staticEquivalenceSet D N c₀ (s₁, s₂),
        mem_attackDetectabilityNoNonceSet_iff])

/-! ### Multi-tape Turing machine encodings and Theorem 3 (`Cslib.Complexity.PolyTimeReducible`) -/

section PolyTimeReduction

open Turing.MultiTapeTM Cslib.Complexity

variable {D : DeductionSystem.{0}} {N C X : Type}

/-- Binary encoding of `TermAtom D C X` from base encodings of `C`, `X`, and function symbols. -/
def encTermAtom (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    TermAtom D C X ↪ List Bool :=
  encPair (encOption encC) (encPair (encOption encX) (encOption encF))

/-- Canonical binary encoding of `D`-terms over `C ⊕ X` via Mathlib's prefix list encoding
`FirstOrder.Language.Term.listEncode`. -/
def encTerm (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    D.lang.Term (C ⊕ X) ↪ List Bool where
  toFun t := encList (encTermAtom encC encX encF) (termToAtoms t)
  inj' := (encList (encTermAtom encC encX encF)).injective.comp termToAtoms_injective

/-- Boolean encoding of message polarities (`!` ↦ `true`, `?` ↦ `false`). -/
private def polarityToBool : Polarity → Bool
  | Polarity.send => true
  | Polarity.recv => false

private theorem polarityToBool_injective : Function.Injective polarityToBool := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Canonical binary encoding of `Polarity`. -/
def encPolarity : Polarity ↪ List Bool where
  toFun p := encBool (polarityToBool p)
  inj' := encBool.injective.comp polarityToBool_injective

/-- Canonical binary encoding of labeled messages `LabeledMsg (D.lang.Term (C ⊕ X))`. -/
def encLabeledMsg (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    LabeledMsg (D.lang.Term (C ⊕ X)) ↪ List Bool where
  toFun e := encPair encPolarity (encTerm encC encX encF) (e.polarity, e.msg)
  inj' := by
    intro a b h
    have hp := (encPair encPolarity (encTerm encC encX encF)).injective h
    rcases a with ⟨pa, ma⟩
    rcases b with ⟨pb, mb⟩
    simp only [Prod.mk.injEq] at hp
    rw [hp.1, hp.2]

/-- Canonical binary encoding of traces `Trace (D.lang.Term (C ⊕ X))`. -/
def encTrace (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    Trace (D.lang.Term (C ⊕ X)) ↪ List Bool :=
  encList (encLabeledMsg encC encX encF)

/-- Canonical binary encoding of frames `Frame D C X`. -/
def encFrame (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    Frame D C X ↪ List Bool where
  toFun φ := encPair (encList encC) (encList (encTerm encC encX encF)) (φ.hidden, φ.msgs)
  inj' := by
    intro a b h
    have hp := (encPair (encList encC) (encList (encTerm encC encX encF))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at hp
    rw [hp.1, hp.2]

/-- Extracting the free constants of a term is computable in polynomial time. -/
theorem computableInPolyTime_freeConstsOfTerm (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    ComputableInPolyTime (freeConstsOfTerm (D := D) (C := C) (X := X))
      (encTerm encC encX encF) (encList encC) := by
  let eAtom := encTermAtom encC encX encF
  have hAtoms : ComputableInPolyTime (termToAtoms (D := D) (C := C) (X := X))
      (encTerm encC encX encF) (encList eAtom) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hOpt : ComputableInPolyTime
      (fun a : TermAtom D C X => a.1.elim ([] : List C) fun c => [c]) eAtom (encList encC) := by
    have hfst : ComputableInPolyTime (fun a : TermAtom D C X => a.1) eAtom (encOption encC) :=
      ComputableInPolyTime.fst (encOption encC) (encPair (encOption encX) (encOption encF))
    have hbody : ComputableInPolyTime
        (fun p : TermAtom D C X × C => ([p.2] : List C)) (encPair eAtom encC) (encList encC) := by
      have hsnd := ComputableInPolyTime.snd eAtom encC
      have hnil : ComputableInPolyTime (fun _ : TermAtom D C X × C => ([] : List C))
          (encPair eAtom encC) (encList encC) :=
        ComputableInPolyTime.const []
      exact (ComputableInPolyTime.cons encC).comp (hsnd.pair hnil)
    exact ComputableInPolyTime.optionElimWithInput hfst (ComputableInPolyTime.const []) hbody
  have hFlat : ComputableInPolyTime
      (fun p : D.lang.Term (C ⊕ X) × TermAtom D C X => p.2.1.elim ([] : List C) fun c => [c])
      (encPair (encTerm encC encX encF) eAtom) (encList encC) :=
    hOpt.comp (ComputableInPolyTime.snd (encTerm encC encX encF) eAtom)
  exact ComputableInPolyTime.flatMapWithInput hAtoms hFlat

/-- Projecting the polarity of a labeled message is computable in polynomial time. -/
private theorem computableInPolyTime_labeledMsg_polarity (encC : C ↪ List Bool)
    (encX : X ↪ List Bool) (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    ComputableInPolyTime (LabeledMsg.polarity (τ := D.lang.Term (C ⊕ X)))
      (encLabeledMsg encC encX encF) encPolarity := by
  have hpair : ComputableInPolyTime
      (fun e : LabeledMsg (D.lang.Term (C ⊕ X)) => (e.polarity, e.msg))
      (encLabeledMsg encC encX encF) (encPair encPolarity (encTerm encC encX encF)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst encPolarity (encTerm encC encX encF)).comp hpair

/-- Projecting the message term of a labeled message is computable in polynomial time. -/
private theorem computableInPolyTime_labeledMsg_msg (encC : C ↪ List Bool)
    (encX : X ↪ List Bool) (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    ComputableInPolyTime (LabeledMsg.msg (τ := D.lang.Term (C ⊕ X)))
      (encLabeledMsg encC encX encF) (encTerm encC encX encF) := by
  have hpair : ComputableInPolyTime
      (fun e : LabeledMsg (D.lang.Term (C ⊕ X)) => (e.polarity, e.msg))
      (encLabeledMsg encC encX encF) (encPair encPolarity (encTerm encC encX encF)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd encPolarity (encTerm encC encX encF)).comp hpair

/-- Constructing `traceToFrame s = ν Const(s). s` is computable in polynomial time
(`main.tex:1515-1516`). -/
theorem computableInPolyTime_traceToFrame (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    ComputableInPolyTime (traceToFrame (D := D) (C := C) (X := X))
      (encTrace encC encX encF) (encFrame encC encX encF) := by
  let eMsg := encLabeledMsg encC encX encF
  let eTr := encTrace encC encX encF
  let eTerm := encTerm encC encX encF
  have hConsts : ComputableInPolyTime (freeConstsOfTrace (D := D) (C := C) (X := X))
      eTr (encList encC) := by
    have hstep : ComputableInPolyTime
        (fun p : Trace (D.lang.Term (C ⊕ X)) × LabeledMsg (D.lang.Term (C ⊕ X)) =>
          freeConstsOfTerm p.2.msg)
        (encPair eTr eMsg) (encList encC) :=
      (computableInPolyTime_freeConstsOfTerm encC encX encF).comp
        ((computableInPolyTime_labeledMsg_msg encC encX encF).comp
          (ComputableInPolyTime.snd eTr eMsg))
    exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hstep
  have hMsgs : ComputableInPolyTime
      (fun s : Trace (D.lang.Term (C ⊕ X)) => s.map LabeledMsg.msg) eTr (encList eTerm) := by
    have hstep : ComputableInPolyTime
        (fun p : Trace (D.lang.Term (C ⊕ X)) × LabeledMsg (D.lang.Term (C ⊕ X)) => p.2.msg)
        (encPair eTr eMsg) eTerm :=
      (computableInPolyTime_labeledMsg_msg encC encX encF).comp
        (ComputableInPolyTime.snd eTr eMsg)
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' ComputableInPolyTime.id'
  have hPack : ComputableInPolyTime
      (fun p : List C × List (D.lang.Term (C ⊕ X)) => Frame.mk (D := D) p.1 p.2)
      (encPair (encList encC) (encList eTerm)) (encFrame encC encX encF) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact hPack.comp (hConsts.pair hMsgs)

/-- The reduction `attackToFramePair c₀` is computable in polynomial time on multi-tape Turing
machines. -/
theorem computableInPolyTime_attackToFramePair (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool) (c₀ : C) :
    ComputableInPolyTime (attackToFramePair (D := D) (C := C) (X := X) c₀)
      (encPair (encTrace encC encX encF) (encTrace encC encX encF))
      (encPair (encFrame encC encX encF) (encFrame encC encX encF)) := by
  let eMsg := encLabeledMsg encC encX encF
  let eTr := encTrace encC encX encF
  let eIn := encPair eTr eTr
  let eFr := encFrame encC encX encF
  let eOut := encPair eFr eFr
  have hMapPol : ComputableInPolyTime
      (fun s : Trace (D.lang.Term (C ⊕ X)) => s.map LabeledMsg.polarity)
      eTr (encList encPolarity) := by
    have hstep : ComputableInPolyTime
        (fun p : Trace (D.lang.Term (C ⊕ X)) × LabeledMsg (D.lang.Term (C ⊕ X)) => p.2.polarity)
        (encPair eTr eMsg) encPolarity :=
      (computableInPolyTime_labeledMsg_polarity encC encX encF).comp
        (ComputableInPolyTime.snd eTr eMsg)
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' ComputableInPolyTime.id'
  have hPol₁ : ComputableInPolyTime
      (fun p : Trace (D.lang.Term (C ⊕ X)) × Trace (D.lang.Term (C ⊕ X)) =>
        p.1.map LabeledMsg.polarity) eIn (encList encPolarity) :=
    hMapPol.comp (ComputableInPolyTime.fst eTr eTr)
  have hPol₂ : ComputableInPolyTime
      (fun p : Trace (D.lang.Term (C ⊕ X)) × Trace (D.lang.Term (C ⊕ X)) =>
        p.2.map LabeledMsg.polarity) eIn (encList encPolarity) :=
    hMapPol.comp (ComputableInPolyTime.snd eTr eTr)
  have hCond : ComputableInPolyTime
      (fun p : Trace (D.lang.Term (C ⊕ X)) × Trace (D.lang.Term (C ⊕ X)) =>
        decide (p.1.map LabeledMsg.polarity = p.2.map LabeledMsg.polarity)) eIn encBool :=
    ComputableInPolyTime.decide_eq' hPol₁ hPol₂
  have hThen : ComputableInPolyTime
      (fun p : Trace (D.lang.Term (C ⊕ X)) × Trace (D.lang.Term (C ⊕ X)) =>
        (traceToFrame p.1, traceToFrame p.2)) eIn eOut :=
    ((computableInPolyTime_traceToFrame encC encX encF).comp
      (ComputableInPolyTime.fst eTr eTr)).pair
      ((computableInPolyTime_traceToFrame encC encX encF).comp
        (ComputableInPolyTime.snd eTr eTr))
  have hElse : ComputableInPolyTime
      (fun _ : Trace (D.lang.Term (C ⊕ X)) × Trace (D.lang.Term (C ⊕ X)) =>
        ((⟨[], []⟩ : Frame D C X), (⟨[], [Term.var (Sum.inl c₀)]⟩ : Frame D C X))) eIn eOut :=
    ComputableInPolyTime.const _
  exact ComputableInPolyTime.ite hCond hThen hElse

/-- **Theorem 3 (`theo:decidability`, `main.tex:1100-1114` & `1500-1571`)**:
`AttackDetectability_{D ∪ N}` on strands containing no symbols of `C_N` is polynomial-time
many-one reducible to the complement `(StaticEquivalence_D)ᶜ` of `StaticEquivalence_D`. -/
theorem attackDetectability_polyTimeReducible_compl_staticEquivalence
    (D : DeductionSystem.{0}) (N C X : Type) [Infinite N] [Infinite C]
    (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    PolyTimeReducible
      (encPair (encTrace encC encX encF) (encTrace encC encX encF))
      (encPair (encFrame encC encX encF) (encFrame encC encX encF))
      (AttackDetectabilityNoNonceSet D N C X)
      (D.StaticEquivalenceSet C X)ᶜ := by
  have hneC : Nonempty C := inferInstance
  obtain ⟨c₀⟩ := hneC
  exact ⟨attackToFramePair c₀, computableInPolyTime_attackToFramePair encC encX encF c₀,
    mem_attackDetectabilityNoNonceSet_iff_not_mem_staticEquivalenceSet D N c₀⟩

/-- Complementary statement of Theorem 3 (`theo:decidability`): non-detectability
`(AttackDetectability_{D ∪ N})ᶜ` on `N`-free strands is polynomial-time many-one reducible to
`StaticEquivalence_D`. -/
theorem not_attackDetectability_polyTimeReducible_staticEquivalence
    (D : DeductionSystem.{0}) (N C X : Type) [Infinite N] [Infinite C]
    (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool) :
    PolyTimeReducible
      (encPair (encTrace encC encX encF) (encTrace encC encX encF))
      (encPair (encFrame encC encX encF) (encFrame encC encX encF))
      (AttackDetectabilityNoNonceSet D N C X)ᶜ
      (D.StaticEquivalenceSet C X) := by
  simpa only [compl_compl] using
    (attackDetectability_polyTimeReducible_compl_staticEquivalence D N C X encC encX encF).compl

/-- **Complexity-class corollary of Theorem 3 (`theo:decidability`)**: whenever
`StaticEquivalence_D` is in `P`, `AttackDetectability_{D ∪ N}` (on `N`-free strands) is also in
`P` (since `P` is closed under polynomial-time reductions and complements). -/
theorem attackDetectability_mem_P_of_staticEquivalence_mem_P
    (D : DeductionSystem.{0}) (N C X : Type) [Infinite N] [Infinite C]
    (encC : C ↪ List Bool) (encX : X ↪ List Bool)
    (encF : (Σ i, D.lang.Functions i) ↪ List Bool)
    (hSE : D.StaticEquivalenceSet C X ∈
      P (encPair (encFrame encC encX encF) (encFrame encC encX encF))) :
    AttackDetectabilityNoNonceSet D N C X ∈
      P (encPair (encTrace encC encX encF) (encTrace encC encX encF)) :=
  (attackDetectability_polyTimeReducible_compl_staticEquivalence D N C X encC encX encF).mem_P
    (compl_mem_P hSE)

end PolyTimeReduction

end Papers.arxiv_2109_02802
