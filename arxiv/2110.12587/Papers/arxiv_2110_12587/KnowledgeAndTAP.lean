module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saswata Paul, Stacy Patterson, Carlos
   Varela, "Formal Guarantees of Timely Progress for Distributed Knowledge Propagation",
   arXiv:2110.12587, https://arxiv.org/abs/2110.12587, DOI: https://doi.org/10.4204/EPTCS.348.5.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Modal.Unary.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators

/-!
# Epistemic Knowledge Logic and the Two-Phase Acknowledge Protocol (TAP)

Formalization of Section 2 (``) of Saswata Paul, Stacy Patterson, and Carlos
Varela, *Formal Guarantees of Timely Progress for Distributed Knowledge Propagation*
(`arXiv:2110.12587`, DOI `10.4204/EPTCS.348.5`):

1. **Multi-agent epistemic logic on `Cslib.Logics.Modal`**: builds the multi-agent knowledge
   operator $k_i \phi$, group knowledge $E \phi$, and second-order group knowledge $E^2 \phi$
   over `PFunctor.linear Agent` and `Cslib.Logic.Modal.Model`, proving that in any reflexive
   epistemic model $E^2 \phi$ implies both $E \phi$ and that every agent knows both $\phi$ and
   $E \phi$ (`main.tex`, lines 476–478).
2. **Two-Phase Acknowledge Protocol (TAP)**: formalizes the four message kinds (`learn`, `learnt`,
   `allKnow`, `ack`), the Phase 1 and Phase 2 protocol invariants (`main.tex`, lines 483–511),
   epistemic safety upon completion, and the deterministic message-count theorem $N_M = 4 \times R$
   for $R$ replicas (`main.tex`, lines 523–524).

## Main definitions

- `Papers.arxiv_2110_12587.epistemicKnows`, `Papers.arxiv_2110_12587.everyoneKnows`,
  `Papers.arxiv_2110_12587.everyoneKnowsTwice`.
- `Papers.arxiv_2110_12587.TAPMessageKind`, `Papers.arxiv_2110_12587.TAPMessage`,
  `Papers.arxiv_2110_12587.TAPState`, `Papers.arxiv_2110_12587.TAPState.IsValid`,
  `Papers.arxiv_2110_12587.TAPState.IsComplete`.

## Main results

- `Papers.arxiv_2110_12587.epistemic_E2_implies_knows_and_knows_E`: in a reflexive epistemic
  model, $E^2 \phi$ implies every agent knows both $\phi$ and $E \phi$.
- `Papers.arxiv_2110_12587.TAPState.IsValid.safe_knowledge_of_complete`: a valid completed TAP
  execution attains $E^2 \phi$ across all replicas and at the propagator.
- `Papers.arxiv_2110_12587.TAPState.IsValid.card_exchangedMessages_of_complete`: from the
  perspective of a propagator with $R$ replicas, successful TAP propagation exchanges exactly
  $N_M = 4 \times R$ messages.
-/

public section

universe u v w

namespace Papers.arxiv_2110_12587

open Cslib Cslib.Logic.Modal

/-! ### 1. Multi-Agent Epistemic Logic ($k_i \phi$, $E \phi$, $E^2 \phi$) -/

section EpistemicLogic

/-- Syntactic multi-agent knowledge modality $k_i \phi$ ("agent `i` knows `φ`") in the unary
multi-agent modal signature `PFunctor.linear Agent`. -/
@[expose] def epistemicKnows {Agent : Type u} {Atom : Type v} (i : Agent)
    (φ : Proposition (PFunctor.linear.{u, 0} Agent) Atom) :
    Proposition (PFunctor.linear.{u, 0} Agent) Atom :=
  Logic.HasDynamicBox.dynBox i φ

/-- Finite conjunction of propositions over a list of agents, used to form syntactic group
knowledge $E \phi$. -/
@[expose] def listConj {τ : PFunctor} {Atom : Type v} :
    List (Proposition τ Atom) → Proposition τ Atom
  | [] => Proposition.true
  | φ :: φs => Proposition.and φ (listConj φs)

/-- Satisfaction of a finite conjunction of modal propositions holds iff every member holds. -/
theorem satisfies_listConj_iff {World : Type w} {τ : PFunctor} {Atom : Type v}
    {m : Model World τ Atom} {w : World} {φs : List (Proposition τ Atom)} :
    Satisfies m w (listConj φs) ↔ ∀ φ ∈ φs, Satisfies m w φ := by
  induction φs with
  | nil =>
    exact ⟨fun _ _ h ↦ absurd h List.not_mem_nil, fun _ ↦ Satisfies.true⟩
  | cons φ rest ih =>
    have hand : Satisfies m w (Proposition.and φ (listConj rest)) ↔
        Satisfies m w φ ∧ Satisfies m w (listConj rest) :=
      Satisfies.and_iff_and
    rw [listConj, hand, ih, List.forall_mem_cons]

/-- Semantic satisfaction of individual agent knowledge $k_i \phi$ in a multi-agent Kripke model:
agent `i` knows `φ` at world `w` iff `φ` holds at all worlds `w'` accessible to `i` from `w`. -/
theorem satisfies_epistemicKnows_iff {World : Type w} {Agent : Type u} {Atom : Type v}
    {m : Model World (PFunctor.linear.{u, 0} Agent) Atom} {w : World} {i : Agent}
    {φ : Proposition (PFunctor.linear.{u, 0} Agent) Atom} :
    Satisfies m w (epistemicKnows i φ) ↔
      ∀ w', m.toFrame.diagonal i w w' → Satisfies m w' φ :=
  Satisfies.dynBox_iff_forall

/-- Syntactic group knowledge $E \phi$ ("all agents in the list `agents` know `φ`"). -/
@[expose] def everyoneKnows {Agent : Type u} {Atom : Type v} (agents : List Agent)
    (φ : Proposition (PFunctor.linear.{u, 0} Agent) Atom) :
    Proposition (PFunctor.linear.{u, 0} Agent) Atom :=
  listConj (agents.map fun i ↦ epistemicKnows i φ)

/-- Second-order group knowledge $E^2 \phi = E(E \phi)$ ("all agents know that all agents know
`φ`"). -/
@[expose] def everyoneKnowsTwice {Agent : Type u} {Atom : Type v} (agents : List Agent)
    (φ : Proposition (PFunctor.linear.{u, 0} Agent) Atom) :
    Proposition (PFunctor.linear.{u, 0} Agent) Atom :=
  everyoneKnows agents (everyoneKnows agents φ)

/-- Semantic characterization of $E \phi$: every agent in `agents` knows `φ` at world `w`. -/
theorem satisfies_everyoneKnows_iff {World : Type w} {Agent : Type u} {Atom : Type v}
    {m : Model World (PFunctor.linear.{u, 0} Agent) Atom} {w : World} {agents : List Agent}
    {φ : Proposition (PFunctor.linear.{u, 0} Agent) Atom} :
    Satisfies m w (everyoneKnows agents φ) ↔
      ∀ i ∈ agents, Satisfies m w (epistemicKnows i φ) := by
  simp only [everyoneKnows, satisfies_listConj_iff, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

/-- Semantic characterization of $E^2 \phi$: every agent in `agents` knows $E \phi$ at world `w`. -/
theorem satisfies_everyoneKnowsTwice_iff {World : Type w} {Agent : Type u} {Atom : Type v}
    {m : Model World (PFunctor.linear.{u, 0} Agent) Atom} {w : World} {agents : List Agent}
    {φ : Proposition (PFunctor.linear.{u, 0} Agent) Atom} :
    Satisfies m w (everyoneKnowsTwice agents φ) ↔
      ∀ i ∈ agents, Satisfies m w (epistemicKnows i (everyoneKnows agents φ)) :=
  satisfies_everyoneKnows_iff

/-- Epistemic truth axiom (veridicality): if agent `i`'s accessibility relation is reflexive at
`w`, then $k_i \phi$ implies $\phi$. -/
theorem satisfies_of_epistemicKnows {World : Type w} {Agent : Type u} {Atom : Type v}
    {m : Model World (PFunctor.linear.{u, 0} Agent) Atom} {w : World} {i : Agent}
    {φ : Proposition (PFunctor.linear.{u, 0} Agent) Atom}
    (hrefl : m.toFrame.diagonal i w w)
    (h : Satisfies m w (epistemicKnows i φ)) :
    Satisfies m w φ :=
  satisfies_epistemicKnows_iff.mp h w hrefl

/-- **Second-order knowledge hierarchy (`main.tex`, lines 476–478)**: in any reflexive multi-agent
epistemic model (`∀ i w', m.toFrame.diagonal i w' w'`), $E^2 \phi$ implies that every agent
`i ∈ agents` knows both $\phi$ and $E \phi$, and hence $E \phi$ also holds at `w`. -/
theorem epistemic_E2_implies_knows_and_knows_E {World : Type w} {Agent : Type u} {Atom : Type v}
    {m : Model World (PFunctor.linear.{u, 0} Agent) Atom} {w : World} {agents : List Agent}
    {φ : Proposition (PFunctor.linear.{u, 0} Agent) Atom}
    (hrefl : ∀ i ∈ agents, m.toFrame.diagonal i w w)
    (hE2 : Satisfies m w (everyoneKnowsTwice agents φ)) :
    (∀ i ∈ agents,
        Satisfies m w (epistemicKnows i φ) ∧
          Satisfies m w (epistemicKnows i (everyoneKnows agents φ))) ∧
      Satisfies m w (everyoneKnows agents φ) := by
  have hall : ∀ i ∈ agents, Satisfies m w (epistemicKnows i (everyoneKnows agents φ)) :=
    satisfies_everyoneKnowsTwice_iff.mp hE2
  have hboth : ∀ i ∈ agents,
      Satisfies m w (epistemicKnows i φ) ∧
        Satisfies m w (epistemicKnows i (everyoneKnows agents φ)) := by
    intro i hi
    have hiE := hall i hi
    have hE : Satisfies m w (everyoneKnows agents φ) :=
      satisfies_of_epistemicKnows (hrefl i hi) hiE
    exact ⟨satisfies_everyoneKnows_iff.mp hE i hi, hiE⟩
  exact ⟨hboth, satisfies_everyoneKnows_iff.mpr fun i hi ↦ (hboth i hi).1⟩

end EpistemicLogic

/-! ### 2. The Two-Phase Acknowledge Protocol (TAP) and Message Count $N_M = 4 \times R$ -/

section TAPProtocol

/-- The four message types exchanged between a propagator and each replica in the Two-Phase
Acknowledge Protocol (`main.tex`, Section 2.1, lines 493–511). -/
inductive TAPMessageKind : Type
  | /-- Phase 1(a): propagator sends a `learn` message with value $\phi$ to a replica. -/
    learn
  | /-- Phase 1(b): replica replies with a `learnt` message after learning $\phi$. -/
    learnt
  | /-- Phase 2(a): propagator sends an `all-know` message once all `learnt` replies arrive. -/
    allKnow
  | /-- Phase 2(b): replica replies with an `acknowledgment` message after learning $E \phi$. -/
    ack
  deriving DecidableEq, Repr

/-- Canonical equivalence `TAPMessageKind ≃ Fin 4`. -/
def tapMessageKindEquivFin4 : TAPMessageKind ≃ Fin 4 where
  toFun
    | .learn => 0
    | .learnt => 1
    | .allKnow => 2
    | .ack => 3
  invFun
    | ⟨0, _⟩ => .learn
    | ⟨1, _⟩ => .learnt
    | ⟨2, _⟩ => .allKnow
    | ⟨3, _⟩ => .ack
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

instance instFintypeTAPMessageKind : Fintype TAPMessageKind :=
  Fintype.ofEquiv (Fin 4) tapMessageKindEquivFin4.symm

/-- Every replica requires exactly `4` distinct TAP message kinds. -/
@[simp]
theorem card_tapMessageKind : Fintype.card TAPMessageKind = 4 := by
  rw [Fintype.card_congr tapMessageKindEquivFin4, Fintype.card_fin]

/-- A single message instance exchanged between the propagator and a specific replica during TAP. -/
@[ext]
structure TAPMessage (Replica : Type u) where
  /-- The replica participating in this message exchange. -/
  replica : Replica
  /-- Which of the four TAP protocol phases/messages this instance belongs to. -/
  kind : TAPMessageKind
  deriving DecidableEq

/-- Canonical equivalence `TAPMessage Replica ≃ Replica × TAPMessageKind`. -/
def tapMessageEquivProd (Replica : Type u) : TAPMessage Replica ≃ Replica × TAPMessageKind where
  toFun m := (m.replica, m.kind)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeTAPMessage {Replica : Type u} [Fintype Replica] :
    Fintype (TAPMessage Replica) :=
  Fintype.ofEquiv (Replica × TAPMessageKind) (tapMessageEquivProd Replica).symm

instance instNonemptyTAPMessage {Replica : Type u} [Nonempty Replica] :
    Nonempty (TAPMessage Replica) :=
  ⟨⟨Classical.arbitrary Replica, .learn⟩⟩

/-- **Deterministic TAP message space cardinality (`main.tex`, lines 523–524)**: for $R$ replicas,
the total number of TAP messages exchanged from the perspective of a propagator is $4 \times R$. -/
theorem card_tapMessage (Replica : Type u) [Fintype Replica] :
    Fintype.card (TAPMessage Replica) = 4 * Fintype.card Replica := by
  rw [Fintype.card_congr (tapMessageEquivProd Replica), Fintype.card_prod, card_tapMessageKind,
    mul_comm]

/-- Snapshot of a single-propagator Two-Phase Acknowledge Protocol execution over a replica set
`Replica` (`main.tex`, Section 2.1, lines 485–511). Each protocol event and replica knowledge
state is represented by the set of replicas where it holds, and the propagator's $E^2 \phi$
completion flag is a `Bool`. -/
@[ext]
structure TAPState (Replica : Type u) where
  /-- Phase 1(a): set of replicas to which the propagator has sent `learn(φ)`. -/
  sentLearn : Set Replica
  /-- Phase 1(b): set of replicas that have received `learn(φ)` from the propagator. -/
  recvLearn : Set Replica
  /-- Set of replicas that know the new value $\phi$ ($k_r \phi$). -/
  replicaKnowsPhi : Set Replica
  /-- Phase 1(b): set of replicas that have sent `learnt` to the propagator. -/
  sentLearnt : Set Replica
  /-- Phase 2(a): set of replicas from which the propagator has received `learnt`. -/
  recvLearnt : Set Replica
  /-- Phase 2(a): set of replicas to which the propagator has sent `all-know`. -/
  sentAllKnow : Set Replica
  /-- Phase 2(b): set of replicas that have received `all-know` from the propagator. -/
  recvAllKnow : Set Replica
  /-- Set of replicas that know that all replicas know $\phi$ ($k_r (E \phi)$). -/
  replicaKnowsEPhi : Set Replica
  /-- Phase 2(b): set of replicas that have sent `acknowledgment` to the propagator. -/
  sentAck : Set Replica
  /-- Phase 2(c): set of replicas from which the propagator has received `acknowledgment`. -/
  recvAck : Set Replica
  /-- Phase 2(c): whether the propagator knows that $E^2 \phi$ has been achieved. -/
  propagatorKnowsE2Phi : Bool

namespace TAPState

/-- Predicate capturing whether a given `TAPMessage` has been sent in state `s`. -/
def messageSent {Replica : Type u} (s : TAPState Replica) (m : TAPMessage Replica) : Prop :=
  match m.kind with
  | .learn => m.replica ∈ s.sentLearn
  | .learnt => m.replica ∈ s.sentLearnt
  | .allKnow => m.replica ∈ s.sentAllKnow
  | .ack => m.replica ∈ s.sentAck

/-- Predicate capturing whether a given `TAPMessage` has been delivered (received) in state `s`. -/
def messageReceived {Replica : Type u} (s : TAPState Replica) (m : TAPMessage Replica) : Prop :=
  match m.kind with
  | .learn => m.replica ∈ s.recvLearn
  | .learnt => m.replica ∈ s.recvLearnt
  | .allKnow => m.replica ∈ s.recvAllKnow
  | .ack => m.replica ∈ s.recvAck

/-- Exact Phase 1 and Phase 2 biconditional protocol invariants plus reliable non-forging message
delivery for a TAP execution state (`main.tex`, Section 2.1, lines 485–511). -/
structure IsValid {Replica : Type u} (s : TAPState Replica) : Prop where
  /-- Non-forging delivery: a `learn` message received by `r` was sent by the propagator. -/
  recvLearn_sub_sent : s.recvLearn ⊆ s.sentLearn
  /-- Non-forging delivery: a `learnt` message received by the propagator was sent by `r`. -/
  recvLearnt_sub_sent : s.recvLearnt ⊆ s.sentLearnt
  /-- Non-forging delivery: an `all-know` message received by `r` was sent by the propagator. -/
  recvAllKnow_sub_sent : s.recvAllKnow ⊆ s.sentAllKnow
  /-- Non-forging delivery: an `acknowledgment` received by the propagator was sent by `r`. -/
  recvAck_sub_sent : s.recvAck ⊆ s.sentAck
  /-- Phase 1(b)(i): replica `r` learns $\phi$ iff it receives `learn(φ)`. -/
  phase1b_learn : ∀ r, r ∈ s.replicaKnowsPhi ↔ r ∈ s.recvLearn
  /-- Phase 1(b)(ii): replica `r` sends `learnt` iff it has learned $\phi$. -/
  phase1b_reply : ∀ r, r ∈ s.sentLearnt ↔ r ∈ s.replicaKnowsPhi
  /-- Phase 2(a): propagator sends `all-know` to replica `r` iff it received `learnt` from all
  replicas. -/
  phase2a_send : ∀ r, r ∈ s.sentAllKnow ↔ ∀ r', r' ∈ s.recvLearnt
  /-- Phase 2(b)(i): replica `r` learns $E \phi$ iff it receives `all-know`. -/
  phase2b_learn : ∀ r, r ∈ s.replicaKnowsEPhi ↔ r ∈ s.recvAllKnow
  /-- Phase 2(b)(ii): replica `r` replies `acknowledgment` iff it has learned $E \phi$. -/
  phase2b_reply : ∀ r, r ∈ s.sentAck ↔ r ∈ s.replicaKnowsEPhi
  /-- Phase 2(c): propagator learns $E^2 \phi$ iff it received `acknowledgment` from all
  replicas. -/
  phase2c_done : s.propagatorKnowsE2Phi = true ↔ ∀ r, r ∈ s.recvAck

/-- A TAP execution has completed from the propagator's perspective when the propagator has
learned that $E^2 \phi$ is achieved (equivalently, received `acknowledgment` from all replicas). -/
def IsComplete {Replica : Type u} (s : TAPState Replica) : Prop :=
  s.propagatorKnowsE2Phi = true

/-- Characterization of TAP completion in terms of `propagatorKnowsE2Phi`. -/
theorem isComplete_iff {Replica : Type u} (s : TAPState Replica) :
    s.IsComplete ↔ s.propagatorKnowsE2Phi = true :=
  Iff.rfl

/-- Phase 2(a) epistemic invariant: if the propagator sends `all-know` to any replica, then every
replica already knows $\phi$ ($E \phi$ holds). -/
theorem IsValid.all_replicas_know_phi_of_sentAllKnow {Replica : Type u} {s : TAPState Replica}
    (hv : s.IsValid) {r : Replica} (hsend : r ∈ s.sentAllKnow) :
    ∀ r', r' ∈ s.replicaKnowsPhi := by
  intro r'
  have hrecvLearnt : r' ∈ s.recvLearnt := (hv.phase2a_send r).mp hsend r'
  exact (hv.phase1b_reply r').mp (hv.recvLearnt_sub_sent hrecvLearnt)

/-- **TAP completion epistemic guarantee (`main.tex`, Section 2.1, lines 488–511)**: in any valid
completed TAP execution over a nonempty replica set, every replica knows $\phi$, every replica
knows $E \phi$, and the propagator knows $E^2 \phi$. -/
theorem IsValid.safe_knowledge_of_complete {Replica : Type u} [Nonempty Replica]
    {s : TAPState Replica} (hv : s.IsValid) (hc : s.IsComplete) :
    (∀ r, r ∈ s.replicaKnowsPhi) ∧ (∀ r, r ∈ s.replicaKnowsEPhi) ∧
      s.propagatorKnowsE2Phi = true := by
  have hallAck : ∀ r, r ∈ s.recvAck := hv.phase2c_done.mp hc
  have hallKnowsE : ∀ r, r ∈ s.replicaKnowsEPhi := fun r ↦
    (hv.phase2b_reply r).mp (hv.recvAck_sub_sent (hallAck r))
  obtain ⟨r₀⟩ := ‹Nonempty Replica›
  have hsentAllKnow₀ : r₀ ∈ s.sentAllKnow :=
    hv.recvAllKnow_sub_sent ((hv.phase2b_learn r₀).mp (hallKnowsE r₀))
  exact ⟨hv.all_replicas_know_phi_of_sentAllKnow hsentAllKnow₀, hallKnowsE, hc⟩

/-- In any valid completed TAP execution over a nonempty replica set, every one of the four TAP
messages for every replica has been both sent and received. -/
theorem IsValid.all_messages_sent_and_received_of_complete {Replica : Type u} [Nonempty Replica]
    {s : TAPState Replica} (hv : s.IsValid) (hc : s.IsComplete) (m : TAPMessage Replica) :
    s.messageSent m ∧ s.messageReceived m := by
  have hallAck : ∀ r, r ∈ s.recvAck := hv.phase2c_done.mp hc
  have hallSentAck : ∀ r, r ∈ s.sentAck := fun r ↦ hv.recvAck_sub_sent (hallAck r)
  have hallKnowsE : ∀ r, r ∈ s.replicaKnowsEPhi := fun r ↦ (hv.phase2b_reply r).mp (hallSentAck r)
  have hallRecvAllKnow : ∀ r, r ∈ s.recvAllKnow := fun r ↦ (hv.phase2b_learn r).mp (hallKnowsE r)
  have hallSentAllKnow : ∀ r, r ∈ s.sentAllKnow := fun r ↦
    hv.recvAllKnow_sub_sent (hallRecvAllKnow r)
  obtain ⟨r₀⟩ := ‹Nonempty Replica›
  have hallRecvLearnt : ∀ r, r ∈ s.recvLearnt := (hv.phase2a_send r₀).mp (hallSentAllKnow r₀)
  have hallSentLearnt : ∀ r, r ∈ s.sentLearnt := fun r ↦ hv.recvLearnt_sub_sent (hallRecvLearnt r)
  have hallKnowsPhi : ∀ r, r ∈ s.replicaKnowsPhi := fun r ↦
    (hv.phase1b_reply r).mp (hallSentLearnt r)
  have hallRecvLearn : ∀ r, r ∈ s.recvLearn := fun r ↦ (hv.phase1b_learn r).mp (hallKnowsPhi r)
  have hallSentLearn : ∀ r, r ∈ s.sentLearn := fun r ↦ hv.recvLearn_sub_sent (hallRecvLearn r)
  cases hm : m.kind
  · exact ⟨by simpa [messageSent, hm] using hallSentLearn m.replica,
      by simpa [messageReceived, hm] using hallRecvLearn m.replica⟩
  · exact ⟨by simpa [messageSent, hm] using hallSentLearnt m.replica,
      by simpa [messageReceived, hm] using hallRecvLearnt m.replica⟩
  · exact ⟨by simpa [messageSent, hm] using hallSentAllKnow m.replica,
      by simpa [messageReceived, hm] using hallRecvAllKnow m.replica⟩
  · exact ⟨by simpa [messageSent, hm] using hallSentAck m.replica,
      by simpa [messageReceived, hm] using hallAck m.replica⟩

/-- The finite set of all TAP messages exchanged (sent and received) in a state `s` over a finite
replica set. -/
noncomputable def exchangedMessages {Replica : Type u} [Fintype Replica]
    (s : TAPState Replica) : Finset (TAPMessage Replica) := by
  classical
  exact Finset.univ.filter fun m ↦ s.messageSent m ∧ s.messageReceived m

/-- **Deterministic TAP message count theorem (`main.tex`, Section 2.2, lines 523–524)**: in any
valid completed TAP execution with $R$ replicas (`[Nonempty Replica]`), the set of exchanged
messages is the full set of $4$ messages per replica, with cardinality $N_M = 4 \times R$. -/
theorem IsValid.card_exchangedMessages_of_complete {Replica : Type u} [Fintype Replica]
    [Nonempty Replica] {s : TAPState Replica} (hv : s.IsValid) (hc : s.IsComplete) :
    s.exchangedMessages.card = 4 * Fintype.card Replica := by
  classical
  have hfull : s.exchangedMessages = Finset.univ := by
    ext m
    simp only [exchangedMessages, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hv.all_messages_sent_and_received_of_complete hc m
  rw [hfull, Finset.card_univ, card_tapMessage]

end TAPState

end TAPProtocol

end Papers.arxiv_2110_12587
