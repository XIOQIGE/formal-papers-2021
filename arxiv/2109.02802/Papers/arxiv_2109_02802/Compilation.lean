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

public import Papers.arxiv_2109_02802.ActiveFrame

import TauCeti.ModelTheory.Term.Substitution

/-!
# Implementation Compilation, Trace Refinement, and Prudent Compilation

This module formalizes Sections 2.3–2.4 ("Computation of an implementation" and "Computation of a
prudent implementation") of Chevalier and Rusinowitch, *Implementing Security Protocol Monitors*
(`arXiv:2109.02802`, `main.tex:634-815`).

## Main definitions

- `DeductionSystem.ReachabilityAlgorithm`: `D`-reachability algorithms (Definition 6,
  `main.tex:647-654`).
- `DeductionSystem.computeImplementation`: compilation of a trace into an active frame
  implementation.
- `DeductionSystem.Refines`, `DeductionSystem.RefinementEquiv`: refinement preorder and static
  equivalence on traces (Definition 7, `def:refinement`).
- `ActiveFrame.IsPrudentImplementation`: prudent implementations (Definition 8, `def:eq:prudent`).
- `DeductionSystem.eqPairs`, `DeductionSystem.FiniteBasisProperty`: the finite basis property
  (Definition 9, `def:acceptable`).
- `DeductionSystem.computePrudentImplementation`,
  `DeductionSystem.prudentImplementationOfExecutable`: compilation of an executable trace into a
  prudent active frame implementation.

## Main results

- `DeductionSystem.computeImplementation_isSome_iff`,
  `DeductionSystem.computeImplementation_spec`,
  `DeductionSystem.decidableIsExecutable`: Theorem 1 (`theo:executable`).
- `DeductionSystem.FiniteBasisProperty.basis_subset_eqPairs`: soundness of any finite basis
  (`P_Λ^f ⊆ P_Λ`).
- `DeductionSystem.computePrudentImplementation_isSome_iff`,
  `DeductionSystem.computePrudentImplementation_spec`,
  `DeductionSystem.exists_prudentImplementation_of_executable`: Theorem 2 (`th:main`).
-/

public section

namespace Papers.arxiv_2109_02802

open FirstOrder FirstOrder.Language

universe u v w

/-- Composition of two `Fin.cast` maps. -/
private theorem fin_cast_cast {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (i : Fin a) :
    (i.cast h₁).cast h₂ = i.cast (h₁.trans h₂) :=
  rfl

namespace DeductionSystem

/-! ### Reachability algorithms and Theorem 1 (`theo:executable`, `main.tex:647-665`) -/

/-- A `D`-reachability algorithm `A_D` (Definition 6, `main.tex:647-654`) computes, for any
positive trace `Λ` of length `n` and term `t`, a `D`-context `C[v_1, ..., v_n]` with
`C · Λ =_{E} t` whenever one exists, and `none` (`⊥`) otherwise. -/
structure ReachabilityAlgorithm (D : DeductionSystem.{u}) (α : Type w) : Type max u w where
  /-- Search procedure `A_D(Λ, t)` returning `some C` or `none` (`⊥`). -/
  find : (Λ : Trace (D.lang.Term α)) → D.lang.Term α → Option (D.Context Λ.length)
  /-- Soundness: whenever `find Λ t = some c` on a positive trace `Λ`, `c · Λ =_{E} t`. -/
  spec_some : ∀ {Λ : Trace (D.lang.Term α)} {t : D.lang.Term α} {c : D.Context Λ.length},
    Trace.IsPositive Λ → find Λ t = some c → D.EqRel (Trace.evalContext D Λ c) t
  /-- Completeness: whenever `find Λ t = none` on a positive trace `Λ`, no context reaches `t`. -/
  spec_none : ∀ {Λ : Trace (D.lang.Term α)} {t : D.lang.Term α},
    Trace.IsPositive Λ → find Λ t = none →
      ∀ c : D.Context Λ.length, ¬ D.EqRel (Trace.evalContext D Λ c) t

/-- Internal reversed-trace builder for Theorem 1 (`theo:executable`). -/
private def buildImplRevAux {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) :
    ∀ (revΛ : Trace (D.lang.Term α)),
      Option { φ : ActiveFrame D revΛ.length // φ.numInputs = (Trace.input revΛ.reverse).length }
  | [] => some ⟨ActiveFrame.nil, by simp [ActiveFrame.numInputs]⟩
  | ⟨Polarity.recv, t⟩ :: rest =>
      match buildImplRevAux A rest with
      | none => none
      | some ⟨φ, hφ⟩ =>
          some ⟨ActiveFrame.recv φ [], by
            simp only [ActiveFrame.numInputs, List.reverse_cons, Trace.input_concat_recv,
              List.length_append, List.length_singleton, hφ]⟩
  | ⟨Polarity.send, t⟩ :: rest =>
      match buildImplRevAux A rest with
      | none => none
      | some ⟨φ, hφ⟩ =>
          match A.find (Trace.input rest.reverse) t with
          | none => none
          | some c =>
              some ⟨ActiveFrame.send φ ((c.relabel (Fin.cast hφ.symm)).relabel φ.inputStepIdx), by
                simp only [ActiveFrame.numInputs, List.reverse_cons, Trace.input_concat_send, hφ]⟩

/-- Computes an active frame implementation of `Λ` using a `D`-reachability algorithm `A`, or
returns `none` if `Λ` is not executable (Theorem 1, `theo:executable`). -/
def computeImplementation {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (Λ : Trace (D.lang.Term α)) :
    Option (ActiveFrame D Λ.length) :=
  (buildImplRevAux A Λ.reverse).map fun p => List.length_reverse ▸ p.val

/-- Every frame returned by `buildImplRevAux` has empty `allInputTests`. -/
private theorem buildImplRevAux_allInputTests {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (revΛ : Trace (D.lang.Term α))
    {p : { φ : ActiveFrame D revΛ.length // φ.numInputs = (Trace.input revΛ.reverse).length }}
    (hp : buildImplRevAux A revΛ = some p) :
    p.val.allInputTests = [] := by
  induction revΛ with
  | nil =>
    cases hp
    exact ActiveFrame.allInputTests_nil
  | cons e rest ih =>
    rcases e with ⟨pol, t⟩
    cases pol with
    | recv =>
      simp only [buildImplRevAux] at hp
      cases hq : buildImplRevAux A rest with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        rcases q with ⟨φ, hφ⟩
        cases hp
        rw [ActiveFrame.allInputTests_recv, ih hq]
        rfl
    | send =>
      simp only [buildImplRevAux] at hp
      cases hq : buildImplRevAux A rest with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        rcases q with ⟨φ, hφ⟩
        cases hc : A.find (Trace.input rest.reverse) t with
        | none => rw [hc] at hp; cases hp
        | some c =>
          rw [hc] at hp
          cases hp
          dsimp only
          rw [ActiveFrame.allInputTests_send]
          exact ih hq

/-- Soundness of `buildImplRevAux`: any produced frame implements `revΛ.reverse`. -/
private theorem buildImplRevAux_spec {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (revΛ : Trace (D.lang.Term α))
    {p : { φ : ActiveFrame D revΛ.length // φ.numInputs = (Trace.input revΛ.reverse).length }}
    (hp : buildImplRevAux A revΛ = some p) :
    p.val.IsImplementation revΛ.reverse := by
  induction revΛ with
  | nil =>
    cases hp
    rw [ActiveFrame.isImplementation_iff]
    simp only [List.reverse_nil, Trace.input_nil]
    refine ⟨⟨Trace.isPositive_nil, rfl,
      by rw [ActiveFrame.allInputTests_nil]; exact D.satisfiesTestSystem_nil _⟩, ?_⟩
    rw [ActiveFrame.eval_eq_evalRaw]
    exact (ActiveFrame.evalRaw_nil _).symm ▸ Trace.Equiv.nil D
  | cons e rest ih =>
    rcases e with ⟨pol, t⟩
    cases pol with
    | recv =>
      simp only [buildImplRevAux] at hp
      cases hq : buildImplRevAux A rest with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        rcases q with ⟨φ, hφ⟩
        cases hp
        obtain ⟨hAccPre, hEqPre⟩ := (ActiveFrame.isImplementation_iff _ _).mp (ih hq)
        have hlen : (Trace.input (LabeledMsg.mk Polarity.recv t :: rest).reverse).length =
            φ.numInputs + 1 := by
          simp only [List.reverse_cons, Trace.input_concat_recv, List.length_append,
            List.length_singleton, hφ]
        have htests : (ActiveFrame.recv φ []).allInputTests = [] := by
          rw [ActiveFrame.allInputTests_recv, buildImplRevAux_allInputTests A rest hq]
          rfl
        have hAcc : (ActiveFrame.recv φ []).Accepts
            (Trace.input (LabeledMsg.mk Polarity.recv t :: rest).reverse) :=
          ⟨Trace.isPositive_input _, hlen, by rw [htests]; exact D.satisfiesTestSystem_nil _⟩
        rw [ActiveFrame.isImplementation_iff]
        refine ⟨hAcc, ?_⟩
        rw [ActiveFrame.eval_eq_evalRaw]
        dsimp only
        conv_rhs => rw [List.reverse_cons]
        change Trace.Equiv D
          ((ActiveFrame.recv φ []).evalRaw (fun j : Fin (φ.numInputs + 1) =>
            ((Trace.input (LabeledMsg.mk Polarity.recv t :: rest).reverse).get
              (j.cast hlen.symm)).msg))
          (rest.reverse ++ [LabeledMsg.mk Polarity.recv t])
        rw [ActiveFrame.evalRaw_recv]
        have hfun : (fun j : Fin φ.numInputs =>
            ((Trace.input (LabeledMsg.mk Polarity.recv t :: rest).reverse).get
              (j.castSucc.cast hlen.symm)).msg) =
            fun j : Fin φ.numInputs =>
              ((Trace.input rest.reverse).get (j.cast hAccPre.length_eq.symm)).msg := by
          funext j
          have hj : j.val < (Trace.input rest.reverse).length := hφ ▸ j.isLt
          simp only [List.reverse_cons, Trace.input_concat_recv, List.get_eq_getElem,
            Fin.val_cast, Fin.val_castSucc]
          rw [List.getElem_append_left hj]
        have hlast : ((Trace.input (LabeledMsg.mk Polarity.recv t :: rest).reverse).get
            ((Fin.last φ.numInputs).cast hlen.symm)).msg = t := by
          simp only [List.reverse_cons, Trace.input_concat_recv, List.get_eq_getElem,
            Fin.val_cast, Fin.val_last]
          rw [List.getElem_append_right (by omega)]
          simp only [hφ, Nat.sub_self, List.getElem_singleton]
        change Trace.Equiv D
          (φ.evalRaw (fun j : Fin φ.numInputs =>
            ((Trace.input (LabeledMsg.mk Polarity.recv t :: rest).reverse).get
              (j.castSucc.cast hlen.symm)).msg) ++
            [LabeledMsg.mk Polarity.recv
              ((Trace.input (LabeledMsg.mk Polarity.recv t :: rest).reverse).get
                ((Fin.last φ.numInputs).cast hlen.symm)).msg])
          (rest.reverse ++ [LabeledMsg.mk Polarity.recv t])
        rw [hfun, hlast]
        rw [ActiveFrame.eval_eq_evalRaw] at hEqPre
        exact Trace.Equiv.append hEqPre (Trace.Equiv.cons rfl (EqRel.refl t) (Trace.Equiv.nil D))
    | send =>
      simp only [buildImplRevAux] at hp
      cases hq : buildImplRevAux A rest with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        rcases q with ⟨φ, hφ⟩
        cases hc : A.find (Trace.input rest.reverse) t with
        | none => rw [hc] at hp; cases hp
        | some c =>
          rw [hc] at hp
          cases hp
          obtain ⟨hAccPre, hEqPre⟩ := (ActiveFrame.isImplementation_iff _ _).mp (ih hq)
          let ctx := (c.relabel (Fin.cast hφ.symm)).relabel φ.inputStepIdx
          have hlen : (Trace.input (LabeledMsg.mk Polarity.send t :: rest).reverse).length =
              φ.numInputs := by
            simp only [List.reverse_cons, Trace.input_concat_send, hφ]
          have htests : (ActiveFrame.send φ ctx).allInputTests = [] := by
            rw [ActiveFrame.allInputTests_send]
            exact buildImplRevAux_allInputTests A rest hq
          have hAcc : (ActiveFrame.send φ ctx).Accepts
              (Trace.input (LabeledMsg.mk Polarity.send t :: rest).reverse) :=
            ⟨Trace.isPositive_input _, hlen, by rw [htests]; exact D.satisfiesTestSystem_nil _⟩
          rw [ActiveFrame.isImplementation_iff]
          refine ⟨hAcc, ?_⟩
          rw [ActiveFrame.eval_eq_evalRaw]
          dsimp only
          conv_rhs => rw [List.reverse_cons]
          change Trace.Equiv D
            ((ActiveFrame.send φ ctx).evalRaw (fun j : Fin φ.numInputs =>
              ((Trace.input (LabeledMsg.mk Polarity.send t :: rest).reverse).get
                (j.cast hlen.symm)).msg))
            (rest.reverse ++ [LabeledMsg.mk Polarity.send t])
          rw [ActiveFrame.evalRaw_send]
          have hctx : ctx.subst φ.stepContext = c.relabel (Fin.cast hφ.symm) := by
            simp only [ctx]
            rw [Term.subst_relabel, Term.subst_relabel]
            have hcomp : φ.stepContext ∘ φ.inputStepIdx = Term.var :=
              funext φ.stepContext_inputStepIdx
            rw [hcomp, ← Term.relabel_eq_subst]
          have hfun : (fun j : Fin φ.numInputs =>
              ((Trace.input (LabeledMsg.mk Polarity.send t :: rest).reverse).get
                (j.cast hlen.symm)).msg) =
              fun j : Fin φ.numInputs =>
                ((Trace.input rest.reverse).get (j.cast hAccPre.length_eq.symm)).msg := by
            funext j
            simp only [List.reverse_cons, Trace.input_concat_send, List.get_eq_getElem,
              Fin.val_cast]
          rw [hctx, hfun]
          have heval_c : D.EqRel (D.evalContext (c.relabel (Fin.cast hφ.symm))
              (fun j => ((Trace.input rest.reverse).get (j.cast hAccPre.length_eq.symm)).msg))
              t := by
            have hspec := A.spec_some (Trace.isPositive_input rest.reverse) hc
            rw [Trace.evalContext_eq] at hspec
            rw [D.evalContext_relabel]
            exact hspec
          rw [ActiveFrame.eval_eq_evalRaw] at hEqPre
          exact Trace.Equiv.append hEqPre (Trace.Equiv.cons rfl heval_c (Trace.Equiv.nil D))

/-- Completeness of `buildImplRevAux`: if `revΛ.reverse` is executable,
`buildImplRevAux` succeeds. -/
private theorem buildImplRevAux_isSome_of_executable {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (revΛ : Trace (D.lang.Term α))
    (hExec : D.IsExecutable revΛ.reverse) :
    (buildImplRevAux A revΛ).isSome := by
  induction revΛ with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨pol, t⟩
    obtain ⟨m, ψ, hψ⟩ := (D.isExecutable_iff _).mp hExec
    have hlenψ : m = rest.length + 1 := by
      have := hψ.length_eq
      simpa only [List.reverse_cons, List.length_append, List.length_reverse,
        List.length_singleton] using this
    subst hlenψ
    cases pol with
    | recv =>
      cases ψ with
      | send φ ctx =>
        have hp := hψ.polarities_eq
        rw [ActiveFrame.polarities_send, List.reverse_cons, List.map_append,
          List.map_singleton] at hp
        have hlast := List.append_inj_right' hp rfl
        simp only [List.cons.injEq, reduceCtorEq, and_true] at hlast
      | recv φ tests =>
        rw [List.reverse_cons] at hψ
        have hPre := hψ.of_recv_concat
        have hSome := ih ((D.isExecutable_iff _).mpr ⟨rest.length, φ, hPre⟩)
        rw [Option.isSome_iff_exists] at hSome ⊢
        obtain ⟨q, hq⟩ := hSome
        rw [buildImplRevAux, hq]
        exact ⟨_, rfl⟩
    | send =>
      cases ψ with
      | recv φ tests =>
        have hp := hψ.polarities_eq
        rw [ActiveFrame.polarities_recv, List.reverse_cons, List.map_append,
          List.map_singleton] at hp
        have hlast := List.append_inj_right' hp rfl
        simp only [List.cons.injEq, reduceCtorEq, and_true] at hlast
      | send φ ctx =>
        rw [List.reverse_cons] at hψ
        obtain ⟨hPre, hlenPre, hReach⟩ := hψ.of_send_concat
        have hSome := ih ((D.isExecutable_iff _).mpr ⟨rest.length, φ, hPre⟩)
        rw [Option.isSome_iff_exists] at hSome ⊢
        obtain ⟨q, hq⟩ := hSome
        cases hfind : A.find (Trace.input rest.reverse) t with
        | none =>
          exfalso
          exact A.spec_none (Trace.isPositive_input rest.reverse) hfind _ hReach
        | some c =>
          rw [buildImplRevAux, hq, hfind]
          exact ⟨_, rfl⟩

/-- Transporting `ActiveFrame.IsImplementation` across a length equality. -/
private theorem isImplementation_eqRec {D : DeductionSystem.{u}} {α : Type w} {m n : ℕ}
    (h : m = n) {φ : ActiveFrame D m} {Λ : Trace (D.lang.Term α)}
    (hImpl : φ.IsImplementation Λ) : (h ▸ φ).IsImplementation Λ := by
  subst h
  exact hImpl

/-- **Theorem 1 (`theo:executable`, Part 1)**: Given a `D`-reachability algorithm `A`,
`computeImplementation A Λ` succeeds iff `Λ` is executable. -/
theorem computeImplementation_isSome_iff {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (Λ : Trace (D.lang.Term α)) :
    (computeImplementation A Λ).isSome ↔ D.IsExecutable Λ := by
  constructor
  · intro h
    rw [computeImplementation, Option.isSome_map, Option.isSome_iff_exists] at h
    obtain ⟨⟨φ, hφ⟩, hp⟩ := h
    have hImpl : φ.IsImplementation Λ.reverse.reverse := buildImplRevAux_spec A Λ.reverse hp
    rw [List.reverse_reverse] at hImpl
    exact (D.isExecutable_iff _).mpr ⟨Λ.reverse.length, φ, hImpl⟩
  · intro h
    rw [computeImplementation, Option.isSome_map]
    exact buildImplRevAux_isSome_of_executable A Λ.reverse (by rwa [List.reverse_reverse])

/-- **Theorem 1 (`theo:executable`, Part 2)**: Whenever `computeImplementation A Λ = some φ`,
`φ` is an implementation of `Λ`. -/
theorem computeImplementation_spec {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) {Λ : Trace (D.lang.Term α)}
    {φ : ActiveFrame D Λ.length} (h : computeImplementation A Λ = some φ) :
    φ.IsImplementation Λ := by
  simp only [computeImplementation, Option.map_eq_some_iff] at h
  obtain ⟨⟨φ₀, hφ₀⟩, hp, rfl⟩ := h
  have hImpl : φ₀.IsImplementation Λ.reverse.reverse := buildImplRevAux_spec A Λ.reverse hp
  rw [List.reverse_reverse] at hImpl
  exact isImplementation_eqRec List.length_reverse hImpl

/-- **Theorem 1 (`theo:executable`, decidability)**: A `D`-reachability algorithm yields a
constructive `Decidable` instance for `D.IsExecutable Λ`. -/
def decidableIsExecutable {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (Λ : Trace (D.lang.Term α)) :
    Decidable (D.IsExecutable Λ) :=
  decidable_of_iff (computeImplementation A Λ).isSome (computeImplementation_isSome_iff A Λ)

/-! ### Refinement, prudent implementations, finite basis property, and Theorem 2 -/

/-- `Λ'` refines `Λ` (Definition 7, `def:refinement`, extended naturally to equal-shape traces
as used in Proposition 1): `Λ'` and `Λ` have identical length and polarity sequence, and every
`D`-context equality satisfied by `Λ` is also satisfied by `Λ'`. -/
structure Refines (D : DeductionSystem.{u}) {α : Type w}
    (Λ' Λ : Trace (D.lang.Term α)) : Prop where
  /-- Equal lengths. -/
  length_eq : Λ'.length = Λ.length
  /-- Identical polarity sequence. -/
  polarities_eq : Λ'.map LabeledMsg.polarity = Λ.map LabeledMsg.polarity
  /-- Every `D`-context equality satisfied by `Λ` is satisfied by `Λ'`. -/
  preserves_eq :
    ∀ (c₁ c₂ : D.Context Λ.length),
      Trace.SatisfiesEq D Λ c₁ c₂ →
      Trace.SatisfiesEq D Λ'
        (c₁.relabel (Fin.cast length_eq.symm)) (c₂.relabel (Fin.cast length_eq.symm))

/-- Two traces are equivalent wrt refinement (`main.tex:728-729`) iff they refine each other. -/
def RefinementEquiv (D : DeductionSystem.{u}) {α : Type w}
    (Λ₁ Λ₂ : Trace (D.lang.Term α)) : Prop :=
  D.Refines Λ₁ Λ₂ ∧ D.Refines Λ₂ Λ₁

/-- Semantic characterization of `RefinementEquiv`. -/
theorem refinementEquiv_iff (D : DeductionSystem.{u}) {α : Type w}
    (Λ₁ Λ₂ : Trace (D.lang.Term α)) :
    D.RefinementEquiv Λ₁ Λ₂ ↔ D.Refines Λ₁ Λ₂ ∧ D.Refines Λ₂ Λ₁ :=
  Iff.rfl

/-- `Refines` is reflexive. -/
theorem Refines.refl (D : DeductionSystem.{u}) {α : Type w} (Λ : Trace (D.lang.Term α)) :
    D.Refines Λ Λ :=
  ⟨rfl, rfl, fun _ _ h => by simpa only [Fin.cast_refl, Term.relabel_id_eq_id, id_eq] using h⟩

/-- `Refines` is transitive. -/
theorem Refines.trans {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ Λ₃ : Trace (D.lang.Term α)}
    (h₁₂ : D.Refines Λ₁ Λ₂) (h₂₃ : D.Refines Λ₂ Λ₃) : D.Refines Λ₁ Λ₃ := by
  refine ⟨h₁₂.length_eq.trans h₂₃.length_eq, h₁₂.polarities_eq.trans h₂₃.polarities_eq,
    fun c₁ c₂ h₃ => ?_⟩
  have h₂ := h₂₃.preserves_eq c₁ c₂ h₃
  have h₁ := h₁₂.preserves_eq _ _ h₂
  simpa only [Term.relabel_relabel, Function.comp_def, fin_cast_cast] using h₁

/-- `RefinementEquiv` is reflexive. -/
theorem RefinementEquiv.refl (D : DeductionSystem.{u}) {α : Type w} (Λ : Trace (D.lang.Term α)) :
    D.RefinementEquiv Λ Λ :=
  ⟨Refines.refl D Λ, Refines.refl D Λ⟩

/-- `RefinementEquiv` is symmetric. -/
theorem RefinementEquiv.symm {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ : Trace (D.lang.Term α)} (h : D.RefinementEquiv Λ₁ Λ₂) :
    D.RefinementEquiv Λ₂ Λ₁ :=
  ⟨h.2, h.1⟩

/-- `RefinementEquiv` is transitive. -/
theorem RefinementEquiv.trans {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ Λ₃ : Trace (D.lang.Term α)}
    (h₁₂ : D.RefinementEquiv Λ₁ Λ₂) (h₂₃ : D.RefinementEquiv Λ₂ Λ₃) :
    D.RefinementEquiv Λ₁ Λ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- `=_{E}`-equivalent traces refine one another. -/
theorem refines_of_trace_equiv {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ : Trace (D.lang.Term α)} (h : Trace.Equiv D Λ₁ Λ₂) :
    D.Refines Λ₁ Λ₂ := by
  refine ⟨h.length_eq, h.polarities_eq, fun c₁ c₂ h₂ => ?_⟩
  rw [Trace.satisfiesEq_iff] at h₂ ⊢
  have hsym := h.symm
  have hc₁ := hsym.evalContext c₁
  have hc₂ := hsym.evalContext c₂
  exact EqRel.trans (EqRel.symm hc₁) (EqRel.trans h₂ hc₂)

/-- `=_{E}`-equivalent traces are refinement-equivalent. -/
theorem refinementEquiv_of_trace_equiv {D : DeductionSystem.{u}} {α : Type w}
    {Λ₁ Λ₂ : Trace (D.lang.Term α)} (h : Trace.Equiv D Λ₁ Λ₂) :
    D.RefinementEquiv Λ₁ Λ₂ :=
  ⟨refines_of_trace_equiv h, refines_of_trace_equiv h.symm⟩

/-- On two positive traces of equal length, `Refines` reduces to context-equality preservation
(matching Definition 7, `def:refinement`). -/
theorem refines_iff_of_isPositive {D : DeductionSystem.{u}} {α : Type w}
    {Λ' Λ : Trace (D.lang.Term α)} (hpos' : Trace.IsPositive Λ') (hpos : Trace.IsPositive Λ)
    (hlen : Λ'.length = Λ.length) :
    D.Refines Λ' Λ ↔
      ∀ (c₁ c₂ : D.Context Λ.length),
        Trace.SatisfiesEq D Λ c₁ c₂ →
        Trace.SatisfiesEq D Λ'
          (c₁.relabel (Fin.cast hlen.symm)) (c₂.relabel (Fin.cast hlen.symm)) := by
  constructor
  · intro hr c₁ c₂ h
    exact hr.preserves_eq c₁ c₂ h
  · intro hr
    exact ⟨hlen, Trace.map_polarity_eq_of_isPositive hpos' hpos hlen, hr⟩

/-- If `Λ'` refines `Λ`, then every `D`-test system satisfied by `Λ` is satisfied by `Λ'`. -/
theorem Refines.satisfiesTestSystem {D : DeductionSystem.{u}} {α : Type w}
    {Λ' Λ : Trace (D.lang.Term α)} (href : D.Refines Λ' Λ)
    {S : D.TestSystem Λ.length} (hS : Trace.SatisfiesTestSystem D Λ S) :
    D.SatisfiesTestSystem S (fun i => (Λ'.get (i.cast href.length_eq.symm)).msg) := by
  rw [D.satisfiesTestSystem_iff]
  intro eq heq
  have hsat := href.preserves_eq eq.1 eq.2
    (by
      rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq]
      exact (D.satisfiesTestSystem_iff _ _).mp
        ((Trace.satisfiesTestSystem_iff D Λ S).mp hS) eq heq)
  rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq,
    D.evalContext_relabel, D.evalContext_relabel] at hsat
  exact hsat

end DeductionSystem

/-- An active frame `φ` is a prudent implementation of `Λ` (Definition 8, `def:eq:prudent`) if
`φ` implements `Λ` and every positive trace accepted by `φ` refines `input(Λ)`. -/
def ActiveFrame.IsPrudentImplementation
    {D : DeductionSystem.{u}} {n : ℕ} {α : Type w}
    (φ : ActiveFrame D n) (Λ : Trace (D.lang.Term α)) : Prop :=
  φ.IsImplementation Λ ∧ ∀ Λ', Trace.IsPositive Λ' → φ.Accepts Λ' → D.Refines Λ' (Trace.input Λ)

/-- Semantic characterization of `ActiveFrame.IsPrudentImplementation`. -/
theorem ActiveFrame.isPrudentImplementation_iff
    {D : DeductionSystem.{u}} {n : ℕ} {α : Type w}
    (φ : ActiveFrame D n) (Λ : Trace (D.lang.Term α)) :
    φ.IsPrudentImplementation Λ ↔
      φ.IsImplementation Λ ∧
        ∀ Λ', Trace.IsPositive Λ' → φ.Accepts Λ' → D.Refines Λ' (Trace.input Λ) :=
  Iff.rfl

namespace DeductionSystem

/-- The set `P_Λ` of all `D`-context pairs `(C_1, C_2)` satisfied by `Λ`
(`main.tex:767-768`). -/
def eqPairs (D : DeductionSystem.{u}) {α : Type w} (Λ : Trace (D.lang.Term α)) :
    Set (D.Context Λ.length × D.Context Λ.length) :=
  { p | Trace.SatisfiesEq D Λ p.1 p.2 }

/-- A deduction system `D` has the finite basis property (Definition 9, `def:acceptable`) if for
each positive trace `Λ` one can compute a finite test system `P_Λ^f` (`basis Λ`) such that for
every positive trace `Λ'` of the same length, `P_Λ ⊆ P_{Λ'}` iff `P_Λ^f ⊆ P_{Λ'}`. -/
structure FiniteBasisProperty (D : DeductionSystem.{u}) (α : Type w) : Type max u w where
  /-- Computes the finite basis `P_Λ^f` of context pairs for a positive trace `Λ`. -/
  basis : (Λ : Trace (D.lang.Term α)) → D.TestSystem Λ.length
  /-- Defining property: `P_Λ ⊆ P_{Λ'} ↔ P_Λ^f ⊆ P_{Λ'}` for all positive traces `Λ, Λ'` of
  equal length. -/
  basis_iff :
    ∀ {Λ Λ' : Trace (D.lang.Term α)},
      Trace.IsPositive Λ → Trace.IsPositive Λ' → (hlen : Λ'.length = Λ.length) →
      (D.Refines Λ' Λ ↔
        D.SatisfiesTestSystem (basis Λ) (fun i => (Λ'.get (i.cast hlen.symm)).msg))

/-- Every equation in the finite basis `P_Λ^f` holds on `Λ` itself (`P_Λ^f ⊆ P_Λ`), obtained by
setting `Λ' = Λ` in `basis_iff`. -/
theorem FiniteBasisProperty.basis_subset_eqPairs {D : DeductionSystem.{u}} {α : Type w}
    (FB : D.FiniteBasisProperty α) {Λ : Trace (D.lang.Term α)} (hpos : Trace.IsPositive Λ) :
    ∀ p ∈ FB.basis Λ, Trace.SatisfiesEq D Λ p.1 p.2 := by
  have h := (D.satisfiesTestSystem_iff _ _).mp ((FB.basis_iff hpos hpos rfl).mp (Refines.refl D Λ))
  intro p hp
  simpa [Trace.satisfiesEq_iff, Trace.evalContext_eq] using h p hp

/-- Internal reversed-trace builder for Theorem 2 (`th:main`). -/
private def buildPrudentRevAux {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (FB : D.FiniteBasisProperty α) :
    ∀ (revΛ : Trace (D.lang.Term α)),
      Option { φ : ActiveFrame D revΛ.length // φ.numInputs = (Trace.input revΛ.reverse).length }
  | [] => some ⟨ActiveFrame.nil, by simp [ActiveFrame.numInputs_nil]⟩
  | ⟨Polarity.recv, t⟩ :: rest =>
      match buildPrudentRevAux A FB rest with
      | none => none
      | some ⟨φ, hφ⟩ =>
          let inCur := Trace.input (LabeledMsg.mk Polarity.recv t :: rest).reverse
          have hlen : inCur.length = φ.numInputs + 1 := by
            simp only [inCur, List.reverse_cons, Trace.input_concat_recv, List.length_append,
              List.length_singleton, hφ]
          let g : Fin inCur.length → Fin (rest.length + 1) :=
            fun j => (ActiveFrame.recv φ []).inputStepIdx (j.cast hlen)
          let tests : D.TestSystem (rest.length + 1) :=
            (FB.basis inCur).map (fun p => (p.1.relabel g, p.2.relabel g))
          some ⟨ActiveFrame.recv φ tests, hlen.symm⟩
  | ⟨Polarity.send, t⟩ :: rest =>
      match buildPrudentRevAux A FB rest with
      | none => none
      | some ⟨φ, hφ⟩ =>
          match A.find (Trace.input rest.reverse) t with
          | none => none
          | some c =>
              some ⟨ActiveFrame.send φ ((c.relabel (Fin.cast hφ.symm)).relabel φ.inputStepIdx), by
                simp only [ActiveFrame.numInputs_send, List.reverse_cons, Trace.input_concat_send,
                  hφ]⟩

/-- Computes a prudent active frame implementation `φ_Λ` of an executable trace `Λ` using a
`D`-reachability algorithm `A` and finite basis algorithm `FB` (Theorem 2, `th:main`). -/
def computePrudentImplementation {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (FB : D.FiniteBasisProperty α)
    (Λ : Trace (D.lang.Term α)) : Option (ActiveFrame D Λ.length) :=
  (buildPrudentRevAux A FB Λ.reverse).map fun p => List.length_reverse ▸ p.val

/-- Soundness and prudence of `buildPrudentRevAux`. -/
private theorem buildPrudentRevAux_spec {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (FB : D.FiniteBasisProperty α)
    (revΛ : Trace (D.lang.Term α))
    {p : { φ : ActiveFrame D revΛ.length // φ.numInputs = (Trace.input revΛ.reverse).length }}
    (hp : buildPrudentRevAux A FB revΛ = some p) :
    p.val.IsPrudentImplementation revΛ.reverse := by
  induction revΛ with
  | nil =>
    cases hp
    rw [ActiveFrame.isPrudentImplementation_iff, ActiveFrame.isImplementation_iff]
    simp only [List.reverse_nil, Trace.input_nil]
    refine ⟨⟨⟨Trace.isPositive_nil, rfl,
      by rw [ActiveFrame.allInputTests_nil]; exact D.satisfiesTestSystem_nil _⟩, ?_⟩, ?_⟩
    · rw [ActiveFrame.eval_eq_evalRaw]
      exact (ActiveFrame.evalRaw_nil _).symm ▸ Trace.Equiv.nil D
    intro Λ' _ hAcc'
    have hnil : Λ' = [] := List.eq_nil_of_length_eq_zero hAcc'.length_eq
    subst hnil
    exact Refines.refl D []
  | cons e rest ih =>
    rcases e with ⟨pol, t⟩
    cases pol with
    | recv =>
      simp only [buildPrudentRevAux] at hp
      cases hq : buildPrudentRevAux A FB rest with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        rcases q with ⟨φ, hφ⟩
        cases hp
        obtain ⟨hImplPre, _⟩ := (ActiveFrame.isPrudentImplementation_iff _ _).mp (ih hq)
        obtain ⟨hAccPre, hEqPre⟩ := (ActiveFrame.isImplementation_iff _ _).mp hImplPre
        set inCur := Trace.input (LabeledMsg.mk Polarity.recv t :: rest).reverse
        have hlen : inCur.length = φ.numInputs + 1 := by
          simp only [inCur, List.reverse_cons, Trace.input_concat_recv, List.length_append,
            List.length_singleton, hφ]
        let g : Fin inCur.length → Fin (rest.length + 1) :=
          fun j => (ActiveFrame.recv φ []).inputStepIdx (j.cast hlen)
        let tests : D.TestSystem (rest.length + 1) :=
          (FB.basis inCur).map (fun p => (p.1.relabel g, p.2.relabel g))
        let sctx : Fin (rest.length + 1) → D.Context (φ.numInputs + 1) :=
          (ActiveFrame.recv φ tests).stepContext
        have heval_g : ∀ (c : D.Context inCur.length) (ms : Fin (φ.numInputs + 1) → D.lang.Term α),
            D.evalContext ((c.relabel g).subst sctx) ms =
              D.evalContext c (fun i => ms (i.cast hlen)) := by
          intro c ms
          have hsub : (c.relabel g).subst sctx = c.relabel (Fin.cast hlen) := by
            rw [Term.subst_relabel]
            have hcomp : sctx ∘ g = Term.var ∘ Fin.cast hlen := by
              funext j
              rw [Function.comp_apply]
              change (ActiveFrame.recv φ tests).stepContext (g j) = Term.var (j.cast hlen)
              rw [ActiveFrame.stepContext_recv_indep φ tests ([] : _)]
              exact (ActiveFrame.recv φ []).stepContext_inputStepIdx (j.cast hlen)
            rw [hcomp]
            exact (Term.relabel_eq_subst c (Fin.cast hlen)).symm
          rw [hsub, D.evalContext_relabel]
          rfl
        have hget_pre : ∀ j : Fin φ.numInputs,
            (inCur.get (j.castSucc.cast hlen.symm)).msg =
              ((Trace.input rest.reverse).get (j.cast hAccPre.length_eq.symm)).msg := by
          intro j
          have hj : j.val < (Trace.input rest.reverse).length := hφ ▸ j.isLt
          simp only [inCur, List.reverse_cons, Trace.input_concat_recv, List.get_eq_getElem,
            Fin.val_cast, Fin.val_castSucc]
          rw [List.getElem_append_left hj]
        have hAcc : (ActiveFrame.recv φ tests).Accepts inCur := by
          refine ⟨Trace.isPositive_input _, hlen, ?_⟩
          change D.SatisfiesTestSystem (ActiveFrame.recv φ tests).allInputTests
            (fun j : Fin (φ.numInputs + 1) => (inCur.get (j.cast hlen.symm)).msg)
          rw [ActiveFrame.allInputTests_recv]
          refine (D.satisfiesTestSystem_append _
            (tests.map (fun p => (p.1.subst sctx, p.2.subst sctx))) _).mpr ?_
          constructor
          · rw [D.satisfiesTestSystem_iff]
            intro eq heq
            simp only [List.mem_map] at heq
            obtain ⟨q, hqm, rfl⟩ := heq
            have hsat := (D.satisfiesTestSystem_iff _ _).mp hAccPre.satisfiesTests q hqm
            have hfun : (fun j : Fin φ.numInputs =>
                (inCur.get (j.castSucc.cast hlen.symm)).msg) =
                fun j : Fin φ.numInputs =>
                  ((Trace.input rest.reverse).get (j.cast hAccPre.length_eq.symm)).msg :=
              funext hget_pre
            rw [D.evalContext_relabel, D.evalContext_relabel]
            change D.EqRel
              (D.evalContext q.1 (fun j : Fin φ.numInputs =>
                (inCur.get (j.castSucc.cast hlen.symm)).msg))
              (D.evalContext q.2 (fun j : Fin φ.numInputs =>
                (inCur.get (j.castSucc.cast hlen.symm)).msg))
            rwa [hfun]
          · rw [D.satisfiesTestSystem_iff]
            intro eq heq
            simp only [List.mem_map] at heq
            obtain ⟨p, hpm, rfl⟩ := heq
            simp only [tests, List.mem_map] at hpm
            obtain ⟨q, hqm, rfl⟩ := hpm
            change D.EqRel
              (D.evalContext ((q.1.relabel g).subst sctx)
                (fun j : Fin (φ.numInputs + 1) => (inCur.get (j.cast hlen.symm)).msg))
              (D.evalContext ((q.2.relabel g).subst sctx)
                (fun j : Fin (φ.numInputs + 1) => (inCur.get (j.cast hlen.symm)).msg))
            rw [heval_g q.1, heval_g q.2]
            have hsat := FB.basis_subset_eqPairs (Trace.isPositive_input _) q hqm
            rw [Trace.satisfiesEq_iff, Trace.evalContext_eq, Trace.evalContext_eq] at hsat
            exact hsat
        rw [ActiveFrame.isPrudentImplementation_iff, ActiveFrame.isImplementation_iff]
        refine ⟨⟨hAcc, ?_⟩, ?_⟩
        · rw [ActiveFrame.eval_eq_evalRaw]
          dsimp only
          conv_rhs => rw [List.reverse_cons]
          change Trace.Equiv D
            ((ActiveFrame.recv φ tests).evalRaw (fun j : Fin (φ.numInputs + 1) =>
              (inCur.get (j.cast hlen.symm)).msg))
            (rest.reverse ++ [LabeledMsg.mk Polarity.recv t])
          rw [ActiveFrame.evalRaw_recv]
          have hfun : (fun j : Fin φ.numInputs => (inCur.get (j.castSucc.cast hlen.symm)).msg) =
              fun j : Fin φ.numInputs =>
                ((Trace.input rest.reverse).get (j.cast hAccPre.length_eq.symm)).msg :=
            funext hget_pre
          have hlast : (inCur.get ((Fin.last φ.numInputs).cast hlen.symm)).msg = t := by
            simp only [inCur, List.reverse_cons, Trace.input_concat_recv, List.get_eq_getElem,
              Fin.val_cast, Fin.val_last]
            rw [List.getElem_append_right (by omega)]
            simp only [hφ, Nat.sub_self, List.getElem_singleton]
          change Trace.Equiv D
            (φ.evalRaw (fun j : Fin φ.numInputs => (inCur.get (j.castSucc.cast hlen.symm)).msg) ++
              [LabeledMsg.mk Polarity.recv (inCur.get ((Fin.last φ.numInputs).cast hlen.symm)).msg])
            (rest.reverse ++ [LabeledMsg.mk Polarity.recv t])
          rw [hfun, hlast]
          rw [ActiveFrame.eval_eq_evalRaw] at hEqPre
          exact Trace.Equiv.append hEqPre (Trace.Equiv.cons rfl (EqRel.refl t) (Trace.Equiv.nil D))
        · intro Λ' hpos' hAcc'
          have hlen' : Λ'.length = inCur.length := hAcc'.length_eq.trans hlen.symm
          rw [FB.basis_iff (Trace.isPositive_input _) hpos' hlen', D.satisfiesTestSystem_iff]
          intro q hqm
          have hmem : ((q.1.relabel g).subst sctx, (q.2.relabel g).subst sctx) ∈
              (ActiveFrame.recv φ tests).allInputTests := by
            rw [ActiveFrame.allInputTests_recv]
            exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hqm))
          have hsat : D.EqRel
              (D.evalContext ((q.1.relabel g).subst sctx)
                (fun j : Fin (φ.numInputs + 1) => (Λ'.get (j.cast hAcc'.length_eq.symm)).msg))
              (D.evalContext ((q.2.relabel g).subst sctx)
                (fun j : Fin (φ.numInputs + 1) => (Λ'.get (j.cast hAcc'.length_eq.symm)).msg)) :=
            (D.satisfiesTestSystem_iff _ _).mp hAcc'.satisfiesTests _ hmem
          rw [heval_g q.1, heval_g q.2] at hsat
          exact hsat
    | send =>
      simp only [buildPrudentRevAux] at hp
      cases hq : buildPrudentRevAux A FB rest with
      | none => rw [hq] at hp; cases hp
      | some q =>
        rw [hq] at hp
        rcases q with ⟨φ, hφ⟩
        cases hc : A.find (Trace.input rest.reverse) t with
        | none => rw [hc] at hp; cases hp
        | some c =>
          rw [hc] at hp
          cases hp
          obtain ⟨hImplPre, hPrudPre⟩ := (ActiveFrame.isPrudentImplementation_iff _ _).mp (ih hq)
          obtain ⟨hAccPre, hEqPre⟩ := (ActiveFrame.isImplementation_iff _ _).mp hImplPre
          let ctx := (c.relabel (Fin.cast hφ.symm)).relabel φ.inputStepIdx
          have hlen : (Trace.input (LabeledMsg.mk Polarity.send t :: rest).reverse).length =
              φ.numInputs := by
            simp only [List.reverse_cons, Trace.input_concat_send, hφ]
          have hfun : (fun j : Fin φ.numInputs =>
              ((Trace.input (LabeledMsg.mk Polarity.send t :: rest).reverse).get
                (j.cast hlen.symm)).msg) =
              fun j : Fin φ.numInputs =>
                ((Trace.input rest.reverse).get (j.cast hAccPre.length_eq.symm)).msg := by
            funext j
            simp only [List.reverse_cons, Trace.input_concat_send, List.get_eq_getElem,
              Fin.val_cast]
          have hAcc : (ActiveFrame.send φ ctx).Accepts
              (Trace.input (LabeledMsg.mk Polarity.send t :: rest).reverse) := by
            refine ⟨Trace.isPositive_input _, hlen, ?_⟩
            change D.SatisfiesTestSystem (ActiveFrame.send φ ctx).allInputTests
              (fun j : Fin φ.numInputs =>
                ((Trace.input (LabeledMsg.mk Polarity.send t :: rest).reverse).get
                  (j.cast hlen.symm)).msg)
            rw [ActiveFrame.allInputTests_send, hfun]
            exact hAccPre.satisfiesTests
          rw [ActiveFrame.isPrudentImplementation_iff, ActiveFrame.isImplementation_iff]
          refine ⟨⟨hAcc, ?_⟩, ?_⟩
          · rw [ActiveFrame.eval_eq_evalRaw]
            dsimp only
            conv_rhs => rw [List.reverse_cons]
            change Trace.Equiv D
              ((ActiveFrame.send φ ctx).evalRaw (fun j : Fin φ.numInputs =>
                ((Trace.input (LabeledMsg.mk Polarity.send t :: rest).reverse).get
                  (j.cast hlen.symm)).msg))
              (rest.reverse ++ [LabeledMsg.mk Polarity.send t])
            rw [ActiveFrame.evalRaw_send]
            have hctx : ctx.subst φ.stepContext = c.relabel (Fin.cast hφ.symm) := by
              simp only [ctx]
              rw [Term.subst_relabel, Term.subst_relabel]
              have hcomp : φ.stepContext ∘ φ.inputStepIdx = Term.var :=
                funext φ.stepContext_inputStepIdx
              rw [hcomp, ← Term.relabel_eq_subst]
            rw [hctx, hfun]
            have heval_c : D.EqRel (D.evalContext (c.relabel (Fin.cast hφ.symm))
                (fun j => ((Trace.input rest.reverse).get (j.cast hAccPre.length_eq.symm)).msg))
                t := by
              have hspec := A.spec_some (Trace.isPositive_input rest.reverse) hc
              rw [Trace.evalContext_eq] at hspec
              rw [D.evalContext_relabel]
              exact hspec
            rw [ActiveFrame.eval_eq_evalRaw] at hEqPre
            exact Trace.Equiv.append hEqPre (Trace.Equiv.cons rfl heval_c (Trace.Equiv.nil D))
          · intro Λ' hpos' hAcc'
            rw [List.reverse_cons, Trace.input_concat_send]
            have hSat' : D.SatisfiesTestSystem φ.allInputTests
                (fun j => (Λ'.get (j.cast hAcc'.length_eq.symm)).msg) := by
              have h := hAcc'.satisfiesTests
              change D.SatisfiesTestSystem (ActiveFrame.send φ ctx).allInputTests
                (fun j : Fin φ.numInputs => (Λ'.get (j.cast hAcc'.length_eq.symm)).msg) at h
              rwa [ActiveFrame.allInputTests_send] at h
            exact hPrudPre Λ' hpos' ⟨hAcc'.isPositive, hAcc'.length_eq, hSat'⟩

/-- `buildPrudentRevAux` succeeds on the exact same traces as `buildImplRevAux`. -/
private theorem buildPrudentRevAux_isSome_iff_buildImplRevAux {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (FB : D.FiniteBasisProperty α)
    (revΛ : Trace (D.lang.Term α)) :
    (buildPrudentRevAux A FB revΛ).isSome ↔ (buildImplRevAux A revΛ).isSome := by
  induction revΛ with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨pol, t⟩
    cases pol with
    | recv =>
      simp only [buildPrudentRevAux, buildImplRevAux]
      cases hp : buildPrudentRevAux A FB rest <;> cases hi : buildImplRevAux A rest
      · rfl
      · exfalso
        have := ih.mpr (by rw [hi]; rfl)
        rw [hp] at this
        exact Bool.false_ne_true this
      · exfalso
        have := ih.mp (by rw [hp]; rfl)
        rw [hi] at this
        exact Bool.false_ne_true this
      · rfl
    | send =>
      simp only [buildPrudentRevAux, buildImplRevAux]
      cases hp : buildPrudentRevAux A FB rest <;> cases hi : buildImplRevAux A rest
      · rfl
      · exfalso
        have := ih.mpr (by rw [hi]; rfl)
        rw [hp] at this
        exact Bool.false_ne_true this
      · exfalso
        have := ih.mp (by rw [hp]; rfl)
        rw [hi] at this
        exact Bool.false_ne_true this
      · cases A.find (Trace.input rest.reverse) t <;> rfl

/-- **Theorem 2 (`th:main`, executability iff)**: `computePrudentImplementation A FB Λ` succeeds
iff `Λ` is executable. -/
theorem computePrudentImplementation_isSome_iff {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (FB : D.FiniteBasisProperty α)
    (Λ : Trace (D.lang.Term α)) :
    (computePrudentImplementation A FB Λ).isSome ↔ D.IsExecutable Λ := by
  rw [computePrudentImplementation, Option.isSome_map,
    buildPrudentRevAux_isSome_iff_buildImplRevAux, ← Option.isSome_map,
    ← computeImplementation_isSome_iff A Λ]
  rfl

/-- Transporting `ActiveFrame.IsPrudentImplementation` across a length equality. -/
private theorem isPrudentImplementation_eqRec {D : DeductionSystem.{u}} {α : Type w} {m n : ℕ}
    (h : m = n) {φ : ActiveFrame D m} {Λ : Trace (D.lang.Term α)}
    (hPrud : φ.IsPrudentImplementation Λ) : (h ▸ φ).IsPrudentImplementation Λ := by
  subst h
  exact hPrud

/-- **Theorem 2 (`th:main`, soundness and prudence)**: Whenever `computePrudentImplementation`
returns `some φ`, `φ` is a prudent implementation of `Λ`. -/
theorem computePrudentImplementation_spec {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (FB : D.FiniteBasisProperty α)
    {Λ : Trace (D.lang.Term α)} {φ : ActiveFrame D Λ.length}
    (h : computePrudentImplementation A FB Λ = some φ) :
    φ.IsPrudentImplementation Λ := by
  simp only [computePrudentImplementation, Option.map_eq_some_iff] at h
  obtain ⟨⟨φ₀, hφ₀⟩, hp, rfl⟩ := h
  have hPrud : φ₀.IsPrudentImplementation Λ.reverse.reverse :=
    buildPrudentRevAux_spec A FB Λ.reverse hp
  rw [List.reverse_reverse] at hPrud
  exact isPrudentImplementation_eqRec List.length_reverse hPrud

/-- **Theorem 2 (`th:main`)**: Given a `D`-reachability algorithm and the finite basis property,
for every executable trace `Λ` one can constructively compute a prudent implementation `φ_Λ`. -/
def prudentImplementationOfExecutable {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (FB : D.FiniteBasisProperty α)
    (Λ : Trace (D.lang.Term α)) (hExec : D.IsExecutable Λ) :
    { φ : ActiveFrame D Λ.length // φ.IsPrudentImplementation Λ } :=
  ⟨(computePrudentImplementation A FB Λ).get
      ((computePrudentImplementation_isSome_iff A FB Λ).mpr hExec),
   computePrudentImplementation_spec A FB (Option.some_get _).symm⟩

/-- Existential corollary of Theorem 2 (`th:main`): every executable trace admits a prudent
implementation. -/
theorem exists_prudentImplementation_of_executable {D : DeductionSystem.{u}} {α : Type w}
    (A : D.ReachabilityAlgorithm α) (FB : D.FiniteBasisProperty α)
    {Λ : Trace (D.lang.Term α)} (hExec : D.IsExecutable Λ) :
    ∃ φ : ActiveFrame D Λ.length, φ.IsPrudentImplementation Λ :=
  ⟨(prudentImplementationOfExecutable A FB Λ hExec).val,
    (prudentImplementationOfExecutable A FB Λ hExec).property⟩

end DeductionSystem

end Papers.arxiv_2109_02802
