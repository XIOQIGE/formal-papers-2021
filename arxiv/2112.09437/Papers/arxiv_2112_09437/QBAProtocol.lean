module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Cholvi, "Detectable Quantum
   Byzantine Agreement for Any Arbitrary Number of Dishonest Parties", arXiv:2112.09437,
   https://arxiv.org/abs/2112.09437. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09437.QuantumDistribution
import Mathlib.Data.Finset.Card

/-!
# The $QBA(m)$ Protocol (Section 4, Figure 2)

Faithfully formalizes the synchronous `QBA(m)` protocol (`sec:QBA-algorithm`, `fig:qalgorithm`,
`main.tex:256-329`) and the Byzantine Agreement conditions `IC1` and `IC2` (`main.tex:65-70`) from
Vicent Cholvi, *"Detectable Quantum Byzantine Agreement for Any Arbitrary Number of Dishonest
Parties"* (`arXiv:2112.09437`).

## Model fidelity

* **Arbitrary minimum position-list threshold (`minLen : ℕ`):** `QBA(m)` requires distributed lists
  to be "sufficiently long" (`main.tex:263,271,356`). Parameterizing acceptance by an arbitrary
  threshold `minLen : ℕ` (rejecting any message with `msg.positions.card < minLen`) honors any
  lower-bound length check on `P`.
* **Strictly causal, non-rushing adversary (`HonestCmdAdv`, `DishonestCmdAdv`):**
  When the commander is honest (`c ∉ F`), an `HonestCmdAdv` receives *only* the private lists
  `S d` of faulty parties `d ∈ F` and the messages delivered to `F` in strictly earlier rounds;
  it is type-theoretically prevented from accessing `Q` or any honest party's unbroadcast list.
  When the commander is dishonest (`c ∈ F`), a `DishonestCmdAdv` additionally receives `Q` (known
  to the commander from Figure 1 Step 5) and selects the commander's Step 2 messages, still with
  zero access to unbroadcast honest lists and zero rushing.
* **Arbitrary decision rule (`decide : Finset (ZMod (w + 1)) → α`):** Step 3(c) (`main.tex:319`)
  leaves the deterministic map from `V_i` to a decision unspecified; we quantify universally over
  all decision functions `decide` and injective order embeddings `embed : ZMod (w + 1) → α`
  (covering both `α = ZMod (w + 1)` with `embed = id` and `α = Option (ZMod (w + 1))` with
  `embed = some`).

## Main definitions

* `Papers.arxiv_2112_09437.QBAMsg`: protocol tuple `(P, (v, ℒ))`.
* `Papers.arxiv_2112_09437.QBAState`: local state `(V_i, outbox)` of a non-commander party.
* `Papers.arxiv_2112_09437.step3a`, `Papers.arxiv_2112_09437.step3b`: exact local transition
  rules of Figure 2 Steps 3(a) and 3(b).
* `Papers.arxiv_2112_09437.HonestCmdAdv`, `Papers.arxiv_2112_09437.qbaRunHonestCmd`:
  causal non-rushing execution when the commander is honest.
* `Papers.arxiv_2112_09437.DishonestCmdAdv`, `Papers.arxiv_2112_09437.qbaRunDishonestCmd`:
  causal non-rushing execution when the commander is dishonest.
* `Papers.arxiv_2112_09437.SatisfiesIC1`, `Papers.arxiv_2112_09437.SatisfiesIC2`:
  Byzantine Agreement conditions IC1 and IC2 (`main.tex:65-70`).

## Main results

* `Papers.arxiv_2112_09437.qbaRunHonestCmd_zero_faults`: sanity verification that in fault-free
  runs (`F = ∅`), every non-commander terminates with `V_i = {v_c}`, satisfying both IC1 and IC2.
* `Papers.arxiv_2112_09437.qba_standing_hypotheses_nonvacuous`: concrete intended-domain
  non-vacuity witness in the support of `fig1FixedQPMF` with `n = 4, w = 4, minLen = 2`.
-/

public section

namespace Papers.arxiv_2112_09437

open Finset

/-! ### Protocol messages and local transitions (Figure 2, `main.tex:266-329`) -/

section ProtocolCore

/-- A message `(P, (v, ℒ))` transmitted in `QBA(m)` (`main.tex:281-316`). -/
@[ext]
structure QBAMsg (len w : ℕ) where
  /-- Set of list positions `P`. -/
  positions : Finset (Fin len)
  /-- Proposed order `v ∈ W = ZMod (w + 1)`. -/
  value : ZMod (w + 1)
  /-- Set of restricted lists `ℒ`. -/
  lists : Finset (List (ZMod (w + 1)))
  deriving @[expose] DecidableEq

/-- Local state of a non-commander party `i` during `QBA(m)`: its accepted order set `V_i` and
its outgoing broadcast set `outbox` queued for the next round. -/
@[ext]
structure QBAState (len w : ℕ) where
  /-- Accepted orders `V_i`. -/
  accepted : Finset (ZMod (w + 1))
  /-- Messages queued to send to all parties in the next round. -/
  outbox : Finset (QBAMsg len w)
  deriving @[expose] DecidableEq

/-- Step 3(a) acceptance condition (`main.tex:288-298`) with minimum position-set length `minLen`:
after adding `L_i^P` to `msg.lists`, `(msg.value, ℒ')` is consistent and `|P| ≥ minLen`. -/
@[expose]
def acceptsStep3a {len w : ℕ} (minLen : ℕ) (L_i : Fin len → ZMod (w + 1))
    (msg : QBAMsg len w) : Prop :=
  minLen ≤ msg.positions.card ∧
  IsConsistent msg.value (insert (restrictList L_i msg.positions) msg.lists)

/-- Decidability of `acceptsStep3a`. -/
instance instDecidableAcceptsStep3a {len w : ℕ} (minLen : ℕ) (L_i : Fin len → ZMod (w + 1))
    (msg : QBAMsg len w) : Decidable (acceptsStep3a minLen L_i msg) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Augmented message `(P, (v, insert L_i^P ℒ))` formed at Steps 3(a)i and 3(b)i. -/
@[expose]
def augmentMsg {len w : ℕ} (L_i : Fin len → ZMod (w + 1)) (msg : QBAMsg len w) : QBAMsg len w :=
  ⟨msg.positions, msg.value, insert (restrictList L_i msg.positions) msg.lists⟩

/-- Step 3(a) local transition (`main.tex:287-301`) for party `i ≠ c` upon receiving
`inboxFromCmd` from the commander. -/
@[expose]
def step3a {len w : ℕ} (minLen : ℕ) (L_i : Fin len → ZMod (w + 1))
    (inboxFromCmd : Finset (QBAMsg len w)) : QBAState len w :=
  let ok := inboxFromCmd.filter (acceptsStep3a minLen L_i)
  ⟨ok.image (·.value), ok.image (augmentMsg L_i)⟩

/-- Step 3(b) acceptance condition at round `r` (`1 ≤ r ≤ m + 1`, `main.tex:304-316`):
after adding `L_i^P` to `msg.lists`, we require `|P| ≥ minLen`, consistency of `(v, ℒ')`,
`v ∉ V_i`, and `|ℒ'| = r + 1`. -/
@[expose]
def acceptsStep3b {len w : ℕ} (minLen r : ℕ) (L_i : Fin len → ZMod (w + 1))
    (V_i : Finset (ZMod (w + 1))) (msg : QBAMsg len w) : Prop :=
  let ℒ' := insert (restrictList L_i msg.positions) msg.lists
  minLen ≤ msg.positions.card ∧ IsConsistent msg.value ℒ' ∧ msg.value ∉ V_i ∧ ℒ'.card = r + 1

/-- Decidability of `acceptsStep3b`. -/
instance instDecidableAcceptsStep3b {len w : ℕ} (minLen r : ℕ) (L_i : Fin len → ZMod (w + 1))
    (V_i : Finset (ZMod (w + 1))) (msg : QBAMsg len w) :
    Decidable (acceptsStep3b minLen r L_i V_i msg) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Step 3(b) local transition at round `r` (`main.tex:304-317`) for party `i ≠ c`. -/
@[expose]
def step3b {len w : ℕ} (minLen m r : ℕ) (L_i : Fin len → ZMod (w + 1))
    (st : QBAState len w) (inbox : Finset (QBAMsg len w)) : QBAState len w :=
  let ok := inbox.filter (acceptsStep3b minLen r L_i st.accepted)
  ⟨st.accepted ∪ ok.image (·.value), if r ≤ m then ok.image (augmentMsg L_i) else ∅⟩

/-- The Step 2 message sent by an honest commander holding order `v_c` and correlated position
subset `P_c` (`main.tex:281`). -/
@[expose]
def honestCmdMsg {len w : ℕ} (v_c : ZMod (w + 1)) (P_c : Finset (Fin len)) :
    Finset (QBAMsg len w) :=
  {⟨P_c, v_c, ∅⟩}

/-- Accepted sets never shrink in `step3b`. -/
theorem subset_step3b_accepted {len w : ℕ} (minLen m r : ℕ) (L_i : Fin len → ZMod (w + 1))
    (st : QBAState len w) (inbox : Finset (QBAMsg len w)) :
    st.accepted ⊆ (step3b minLen m r L_i st inbox).accepted :=
  subset_union_left

/-- Membership characterization for `(step3b ...).accepted`. -/
theorem mem_step3b_accepted_iff {len w : ℕ} (minLen m r : ℕ) (L_i : Fin len → ZMod (w + 1))
    (st : QBAState len w) (inbox : Finset (QBAMsg len w)) (v : ZMod (w + 1)) :
    v ∈ (step3b minLen m r L_i st inbox).accepted ↔
      v ∈ st.accepted ∨
        ∃ msg ∈ inbox, acceptsStep3b minLen r L_i st.accepted msg ∧ msg.value = v := by
  simp [step3b, and_assoc]

/-- Position set of `augmentMsg L_i msg`. -/
theorem augmentMsg_positions {len w : ℕ} (L_i : Fin len → ZMod (w + 1)) (msg : QBAMsg len w) :
    (augmentMsg L_i msg).positions = msg.positions :=
  rfl

/-- Proposed value of `augmentMsg L_i msg`. -/
theorem augmentMsg_value {len w : ℕ} (L_i : Fin len → ZMod (w + 1)) (msg : QBAMsg len w) :
    (augmentMsg L_i msg).value = msg.value :=
  rfl

/-- Restricted-list set of `augmentMsg L_i msg`. -/
theorem augmentMsg_lists {len w : ℕ} (L_i : Fin len → ZMod (w + 1)) (msg : QBAMsg len w) :
    (augmentMsg L_i msg).lists = insert (restrictList L_i msg.positions) msg.lists :=
  rfl

/-- Accepted value set produced by `step3a`. -/
theorem step3a_accepted {len w : ℕ} (minLen : ℕ) (L_i : Fin len → ZMod (w + 1))
    (inboxFromCmd : Finset (QBAMsg len w)) :
    (step3a minLen L_i inboxFromCmd).accepted =
      (inboxFromCmd.filter (acceptsStep3a minLen L_i)).image (·.value) :=
  rfl

/-- Outbox produced by `step3a`. -/
theorem step3a_outbox {len w : ℕ} (minLen : ℕ) (L_i : Fin len → ZMod (w + 1))
    (inboxFromCmd : Finset (QBAMsg len w)) :
    (step3a minLen L_i inboxFromCmd).outbox =
      (inboxFromCmd.filter (acceptsStep3a minLen L_i)).image (augmentMsg L_i) :=
  rfl

/-- Accepted value set produced by `step3b`. -/
theorem step3b_accepted {len w : ℕ} (minLen m r : ℕ) (L_i : Fin len → ZMod (w + 1))
    (st : QBAState len w) (inbox : Finset (QBAMsg len w)) :
    (step3b minLen m r L_i st inbox).accepted =
      st.accepted ∪ (inbox.filter (acceptsStep3b minLen r L_i st.accepted)).image (·.value) :=
  rfl

/-- Outbox produced by `step3b`. -/
theorem step3b_outbox {len w : ℕ} (minLen m r : ℕ) (L_i : Fin len → ZMod (w + 1))
    (st : QBAState len w) (inbox : Finset (QBAMsg len w)) :
    (step3b minLen m r L_i st inbox).outbox =
      if r ≤ m then (inbox.filter (acceptsStep3b minLen r L_i st.accepted)).image (augmentMsg L_i)
      else ∅ :=
  rfl

/-- Image of `honestCmdMsg v_c P_c` under any map `f`. -/
theorem image_honestCmdMsg {len w : ℕ} {β : Type*} [DecidableEq β]
    (v_c : ZMod (w + 1)) (P_c : Finset (Fin len)) (f : QBAMsg len w → β) :
    (honestCmdMsg v_c P_c).image f = {f ⟨P_c, v_c, ∅⟩} := by
  simp [honestCmdMsg]

/-- Exact Step 3(a) state upon receiving `honestCmdMsg v_c P_c` when acceptance holds. -/
theorem step3a_honestCmdMsg_of_accepts {len w : ℕ} {minLen : ℕ} {L_i : Fin len → ZMod (w + 1)}
    {v_c : ZMod (w + 1)} {P_c : Finset (Fin len)}
    (hacc : acceptsStep3a minLen L_i ⟨P_c, v_c, ∅⟩) :
    (step3a minLen L_i (honestCmdMsg v_c P_c)).accepted = {v_c} ∧
    (step3a minLen L_i (honestCmdMsg v_c P_c)).outbox = {⟨P_c, v_c, {restrictList L_i P_c}⟩} := by
  simp only [step3a, honestCmdMsg, filter_singleton, hacc, ↓reduceIte, image_singleton,
    augmentMsg, insert_empty_eq, and_self]

end ProtocolCore

/-! ### Causal Synchronous Executions (Honest and Dishonest Commander) -/

section Execution

/-- A strictly causal, non-rushing adversary strategy for faulty parties `F` when the commander is
honest (`c ∉ F`). It depends *only* on the faulty parties' own private lists `(S d)_{d ∈ F}` and
the messages delivered to `F` in strictly earlier rounds (never `Q`, never honest lists). -/
structure HonestCmdAdv (n len w : ℕ) (F : Finset (Fin n)) where
  /-- Messages sent by faulty party `d ∈ F` to `dst` at the end of Step 3(a) (delivered at round
  `r = 1`), given faulty parties' own lists and Step 2 messages received by `F` from `c`. -/
  sendInit :
    ({d : Fin n // d ∈ F} → Fin len → ZMod (w + 1)) →
    ({d : Fin n // d ∈ F} → Finset (QBAMsg len w)) →
    {d : Fin n // d ∈ F} → Fin n → Finset (QBAMsg len w)
  /-- Messages sent by faulty party `d ∈ F` to `dst` at the end of round `r + 1` (delivered at
  round `r + 2`), given faulty parties' own lists, Step 2 messages from `c`, and all messages
  delivered to `F` in rounds `1, ..., r + 1`. -/
  sendRound :
    (r : ℕ) →
    ({d : Fin n // d ∈ F} → Fin len → ZMod (w + 1)) →
    ({d : Fin n // d ∈ F} → Finset (QBAMsg len w)) →
    (Fin (r + 1) → {d : Fin n // d ∈ F} → Fin n → Finset (QBAMsg len w)) →
    {d : Fin n // d ∈ F} → Fin n → Finset (QBAMsg len w)

/-- Combined trace state after round `k` (`k = 0` is Step 3(a); `k = r + 1` is Step 3(b) round
`r + 1`): current local states of all parties, messages sent at the end of round `k`, and the
faulty coalition's delivery history through round `k`. -/
structure HonestCmdTrace (n len w : ℕ) (F : Finset (Fin n)) (k : ℕ) where
  /-- Local state of each party after round `k`. -/
  states : Fin n → QBAState len w
  /-- Messages emitted by `src` to `dst` at the end of round `k` (delivered in round `k + 1`). -/
  sent : Fin n → Fin n → Finset (QBAMsg len w)
  /-- Messages delivered to each faulty party `d ∈ F` from each sender `src` during rounds
  `1, ..., k`. -/
  faultyHistory : Fin k → {d : Fin n // d ∈ F} → Fin n → Finset (QBAMsg len w)

/-- Recursive synchronous execution of `QBA(m)` when the commander `c` is honest (`c ∉ F`).
- `k = 0`: Step 2 + Step 3(a).
- `k = r + 1` (`1 ≤ k ≤ m + 1`): Step 3(b) round `k`. -/
@[expose]
def qbaTraceHonestCmd {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (S : Fin n → Fin len → ZMod (w + 1)) (v_c : ZMod (w + 1)) (P_c : Finset (Fin len))
    (F : Finset (Fin n)) (adv : HonestCmdAdv n len w F) :
    (k : ℕ) → HonestCmdTrace n len w F k
  | 0 =>
    let cmdMsgs : Finset (QBAMsg len w) := honestCmdMsg v_c P_c
    let states₀ : Fin n → QBAState len w := fun i =>
      if i = c then ⟨{v_c}, ∅⟩ else step3a minLen (S i) cmdMsgs
    let sent₀ : Fin n → Fin n → Finset (QBAMsg len w) := fun src dst =>
      if h : src ∈ F then
        adv.sendInit (fun d => S d.1) (fun _ => cmdMsgs) ⟨src, h⟩ dst
      else if src = c then ∅
      else (states₀ src).outbox
    ⟨states₀, sent₀, fun j => Fin.elim0 j⟩
  | r + 1 =>
    let prev := qbaTraceHonestCmd minLen m c S v_c P_c F adv r
    let cmdMsgs : Finset (QBAMsg len w) := honestCmdMsg v_c P_c
    let inbox : Fin n → Finset (QBAMsg len w) := fun i =>
      univ.biUnion (fun src => prev.sent src i)
    let states' : Fin n → QBAState len w := fun i =>
      if i = c then ⟨{v_c}, ∅⟩ else step3b minLen m (r + 1) (S i) (prev.states i) (inbox i)
    let hist' : Fin (r + 1) → {d : Fin n // d ∈ F} → Fin n → Finset (QBAMsg len w) :=
      Fin.snoc prev.faultyHistory (fun d src => prev.sent src d.1)
    let sent' : Fin n → Fin n → Finset (QBAMsg len w) := fun src dst =>
      if h : src ∈ F then
        adv.sendRound r (fun d => S d.1) (fun _ => cmdMsgs) hist' ⟨src, h⟩ dst
      else if src = c then ∅
      else (states' src).outbox
    ⟨states', sent', hist'⟩

/-- Final accepted value set `V_i` of party `i` at Step 3(c) (after `m + 1` rounds of Step 3(b))
under an honest commander. -/
@[expose]
def qbaFinalHonestCmd {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (S : Fin n → Fin len → ZMod (w + 1)) (v_c : ZMod (w + 1)) (P_c : Finset (Fin len))
    (F : Finset (Fin n)) (adv : HonestCmdAdv n len w F) (i : Fin n) :
    Finset (ZMod (w + 1)) :=
  ((qbaTraceHonestCmd minLen m c S v_c P_c F adv (m + 1)).states i).accepted

/-- One-step equation for `(qbaTraceHonestCmd ... 0).states`. -/
theorem qbaTraceHonestCmd_zero_states {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (S : Fin n → Fin len → ZMod (w + 1)) (v_c : ZMod (w + 1)) (P_c : Finset (Fin len))
    (F : Finset (Fin n)) (adv : HonestCmdAdv n len w F) (i : Fin n) :
    (qbaTraceHonestCmd minLen m c S v_c P_c F adv 0).states i =
      if i = c then ⟨{v_c}, ∅⟩ else step3a minLen (S i) (honestCmdMsg v_c P_c) :=
  rfl

/-- Characterization of `qbaFinalHonestCmd` as the accepted set at round `m + 1`. -/
theorem qbaFinalHonestCmd_eq_accepted {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (S : Fin n → Fin len → ZMod (w + 1)) (v_c : ZMod (w + 1)) (P_c : Finset (Fin len))
    (F : Finset (Fin n)) (adv : HonestCmdAdv n len w F) (i : Fin n) :
    qbaFinalHonestCmd minLen m c S v_c P_c F adv i =
      ((qbaTraceHonestCmd minLen m c S v_c P_c F adv (m + 1)).states i).accepted :=
  rfl

/-- One-step equation for `(qbaTraceHonestCmd ... (r + 1)).states`. -/
theorem qbaTraceHonestCmd_succ_states {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (S : Fin n → Fin len → ZMod (w + 1)) (v_c : ZMod (w + 1)) (P_c : Finset (Fin len))
    (F : Finset (Fin n)) (adv : HonestCmdAdv n len w F) (r : ℕ) (i : Fin n) :
    (qbaTraceHonestCmd minLen m c S v_c P_c F adv (r + 1)).states i =
      if i = c then ⟨{v_c}, ∅⟩
      else step3b minLen m (r + 1) (S i)
        ((qbaTraceHonestCmd minLen m c S v_c P_c F adv r).states i)
        (univ.biUnion fun src => (qbaTraceHonestCmd minLen m c S v_c P_c F adv r).sent src i) :=
  rfl

/-- One-step equation for `(qbaTraceHonestCmd ... (r + 1)).sent`. -/
theorem qbaTraceHonestCmd_succ_sent {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (S : Fin n → Fin len → ZMod (w + 1)) (v_c : ZMod (w + 1)) (P_c : Finset (Fin len))
    (F : Finset (Fin n)) (adv : HonestCmdAdv n len w F) (r : ℕ) (src dst : Fin n) :
    (qbaTraceHonestCmd minLen m c S v_c P_c F adv (r + 1)).sent src dst =
      if h : src ∈ F then
        adv.sendRound r (fun d => S d.1) (fun _ => honestCmdMsg v_c P_c)
          (qbaTraceHonestCmd minLen m c S v_c P_c F adv (r + 1)).faultyHistory ⟨src, h⟩ dst
      else if src = c then ∅
      else ((qbaTraceHonestCmd minLen m c S v_c P_c F adv (r + 1)).states src).outbox :=
  rfl

/-- One-step equation for `(qbaTraceHonestCmd ... (r + 1)).faultyHistory`. -/
theorem qbaTraceHonestCmd_succ_faultyHistory {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (S : Fin n → Fin len → ZMod (w + 1)) (v_c : ZMod (w + 1)) (P_c : Finset (Fin len))
    (F : Finset (Fin n)) (adv : HonestCmdAdv n len w F) (r : ℕ) :
    (qbaTraceHonestCmd minLen m c S v_c P_c F adv (r + 1)).faultyHistory =
      Fin.snoc (qbaTraceHonestCmd minLen m c S v_c P_c F adv r).faultyHistory
        (fun d src => (qbaTraceHonestCmd minLen m c S v_c P_c F adv r).sent src d.1) :=
  rfl

/-- One-step equation for `(qbaTraceHonestCmd ... 0).sent`. -/
theorem qbaTraceHonestCmd_zero_sent {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (S : Fin n → Fin len → ZMod (w + 1)) (v_c : ZMod (w + 1)) (P_c : Finset (Fin len))
    (F : Finset (Fin n)) (adv : HonestCmdAdv n len w F) (src dst : Fin n) :
    (qbaTraceHonestCmd minLen m c S v_c P_c F adv 0).sent src dst =
      if h : src ∈ F then
        adv.sendInit (fun d => S d.1) (fun _ => honestCmdMsg v_c P_c) ⟨src, h⟩ dst
      else if src = c then ∅
      else ((qbaTraceHonestCmd minLen m c S v_c P_c F adv 0).states src).outbox :=
  rfl

/-- A strictly causal, non-rushing adversary strategy when the commander is dishonest (`c ∈ F`).
Because `c ∈ F`, the faulty coalition knows `Q` (from Figure 1 Step 5) and its own lists
`(S d)_{d ∈ F}`, chooses Step 2 messages `sendCmd`, and in each subsequent round uses only `Q`,
`(S d)_{d ∈ F}`, and previously delivered messages to `F`. -/
structure DishonestCmdAdv (n len w : ℕ) (F : Finset (Fin n)) where
  /-- Step 2 messages sent by the dishonest commander to each party `dst`. -/
  sendCmd :
    Finset (Fin len) →
    ({d : Fin n // d ∈ F} → Fin len → ZMod (w + 1)) →
    Fin n → Finset (QBAMsg len w)
  /-- Step 3(a) send by faulty party `d ∈ F` to `dst` (delivered at round `r = 1`). -/
  sendInit :
    Finset (Fin len) →
    ({d : Fin n // d ∈ F} → Fin len → ZMod (w + 1)) →
    {d : Fin n // d ∈ F} → Fin n → Finset (QBAMsg len w)
  /-- Step 3(b) round `r + 1` send by faulty party `d ∈ F` to `dst` (delivered at round `r + 2`),
  depending only on `Q`, faulty lists, and messages delivered to `F` in rounds `1, ..., r + 1`. -/
  sendRound :
    (r : ℕ) →
    Finset (Fin len) →
    ({d : Fin n // d ∈ F} → Fin len → ZMod (w + 1)) →
    (Fin (r + 1) → {d : Fin n // d ∈ F} → Fin n → Finset (QBAMsg len w)) →
    {d : Fin n // d ∈ F} → Fin n → Finset (QBAMsg len w)

/-- Recursive synchronous execution of `QBA(m)` when the commander `c` is dishonest (`c ∈ F`). -/
@[expose]
def qbaTraceDishonestCmd {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (Q : Finset (Fin len)) (S : Fin n → Fin len → ZMod (w + 1))
    (F : Finset (Fin n)) (adv : DishonestCmdAdv n len w F) :
    (k : ℕ) → HonestCmdTrace n len w F k
  | 0 =>
    let cmdMsgs : Fin n → Finset (QBAMsg len w) := adv.sendCmd Q (fun d => S d.1)
    let states₀ : Fin n → QBAState len w := fun i =>
      if i = c then ⟨∅, ∅⟩ else step3a minLen (S i) (cmdMsgs i)
    let sent₀ : Fin n → Fin n → Finset (QBAMsg len w) := fun src dst =>
      if h : src ∈ F then
        adv.sendInit Q (fun d => S d.1) ⟨src, h⟩ dst
      else if src = c then ∅
      else (states₀ src).outbox
    ⟨states₀, sent₀, fun j => Fin.elim0 j⟩
  | r + 1 =>
    let prev := qbaTraceDishonestCmd minLen m c Q S F adv r
    let inbox : Fin n → Finset (QBAMsg len w) := fun i =>
      univ.biUnion (fun src => prev.sent src i)
    let states' : Fin n → QBAState len w := fun i =>
      if i = c then ⟨∅, ∅⟩ else step3b minLen m (r + 1) (S i) (prev.states i) (inbox i)
    let hist' : Fin (r + 1) → {d : Fin n // d ∈ F} → Fin n → Finset (QBAMsg len w) :=
      Fin.snoc prev.faultyHistory (fun d src => prev.sent src d.1)
    let sent' : Fin n → Fin n → Finset (QBAMsg len w) := fun src dst =>
      if h : src ∈ F then
        adv.sendRound r Q (fun d => S d.1) hist' ⟨src, h⟩ dst
      else if src = c then ∅
      else (states' src).outbox
    ⟨states', sent', hist'⟩

/-- Final accepted value set `V_i` of party `i` at Step 3(c) under a dishonest commander. -/
@[expose]
def qbaFinalDishonestCmd {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (Q : Finset (Fin len)) (S : Fin n → Fin len → ZMod (w + 1))
    (F : Finset (Fin n)) (adv : DishonestCmdAdv n len w F) (i : Fin n) :
    Finset (ZMod (w + 1)) :=
  ((qbaTraceDishonestCmd minLen m c Q S F adv (m + 1)).states i).accepted

/-- One-step equation for `(qbaTraceDishonestCmd ... 0).states`. -/
theorem qbaTraceDishonestCmd_zero_states {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (Q : Finset (Fin len)) (S : Fin n → Fin len → ZMod (w + 1))
    (F : Finset (Fin n)) (adv : DishonestCmdAdv n len w F) (i : Fin n) :
    (qbaTraceDishonestCmd minLen m c Q S F adv 0).states i =
      if i = c then ⟨∅, ∅⟩ else step3a minLen (S i) (adv.sendCmd Q (fun d => S d.1) i) :=
  rfl

/-- Characterization of `qbaFinalDishonestCmd` as the accepted set at round `m + 1`. -/
theorem qbaFinalDishonestCmd_eq_accepted {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (Q : Finset (Fin len)) (S : Fin n → Fin len → ZMod (w + 1))
    (F : Finset (Fin n)) (adv : DishonestCmdAdv n len w F) (i : Fin n) :
    qbaFinalDishonestCmd minLen m c Q S F adv i =
      ((qbaTraceDishonestCmd minLen m c Q S F adv (m + 1)).states i).accepted :=
  rfl

/-- One-step equation for `(qbaTraceDishonestCmd ... (r + 1)).states`. -/
theorem qbaTraceDishonestCmd_succ_states {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (Q : Finset (Fin len)) (S : Fin n → Fin len → ZMod (w + 1))
    (F : Finset (Fin n)) (adv : DishonestCmdAdv n len w F) (r : ℕ) (i : Fin n) :
    (qbaTraceDishonestCmd minLen m c Q S F adv (r + 1)).states i =
      if i = c then ⟨∅, ∅⟩
      else step3b minLen m (r + 1) (S i)
        ((qbaTraceDishonestCmd minLen m c Q S F adv r).states i)
        (univ.biUnion fun src => (qbaTraceDishonestCmd minLen m c Q S F adv r).sent src i) :=
  rfl

/-- One-step equation for `(qbaTraceDishonestCmd ... (r + 1)).sent`. -/
theorem qbaTraceDishonestCmd_succ_sent {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (Q : Finset (Fin len)) (S : Fin n → Fin len → ZMod (w + 1))
    (F : Finset (Fin n)) (adv : DishonestCmdAdv n len w F) (r : ℕ) (src dst : Fin n) :
    (qbaTraceDishonestCmd minLen m c Q S F adv (r + 1)).sent src dst =
      if h : src ∈ F then
        adv.sendRound r Q (fun d => S d.1)
          (qbaTraceDishonestCmd minLen m c Q S F adv (r + 1)).faultyHistory ⟨src, h⟩ dst
      else if src = c then ∅
      else ((qbaTraceDishonestCmd minLen m c Q S F adv (r + 1)).states src).outbox :=
  rfl

/-- One-step equation for `(qbaTraceDishonestCmd ... (r + 1)).faultyHistory`. -/
theorem qbaTraceDishonestCmd_succ_faultyHistory {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (Q : Finset (Fin len)) (S : Fin n → Fin len → ZMod (w + 1))
    (F : Finset (Fin n)) (adv : DishonestCmdAdv n len w F) (r : ℕ) :
    (qbaTraceDishonestCmd minLen m c Q S F adv (r + 1)).faultyHistory =
      Fin.snoc (qbaTraceDishonestCmd minLen m c Q S F adv r).faultyHistory
        (fun d src => (qbaTraceDishonestCmd minLen m c Q S F adv r).sent src d.1) :=
  rfl

/-- One-step equation for `(qbaTraceDishonestCmd ... 0).sent`. -/
theorem qbaTraceDishonestCmd_zero_sent {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    (Q : Finset (Fin len)) (S : Fin n → Fin len → ZMod (w + 1))
    (F : Finset (Fin n)) (adv : DishonestCmdAdv n len w F) (src dst : Fin n) :
    (qbaTraceDishonestCmd minLen m c Q S F adv 0).sent src dst =
      if h : src ∈ F then
        adv.sendInit Q (fun d => S d.1) ⟨src, h⟩ dst
      else if src = c then ∅
      else ((qbaTraceDishonestCmd minLen m c Q S F adv 0).states src).outbox :=
  rfl

end Execution

/-! ### Byzantine Agreement Conditions IC1 and IC2 (`main.tex:65-70`) -/

section BASpec

/-- **IC1 (Agreement, `main.tex:66-67`)** for a given final accepted-set assignment `V` and
decision rule `decide : Finset (ZMod (w + 1)) → α`: all honest non-commander parties decide the
same value (and when the commander is honest, agree with the commander's embedded order). -/
@[expose]
def SatisfiesIC1 {n w : ℕ} {α : Type*} (c : Fin n) (F : Finset (Fin n))
    (V : Fin n → Finset (ZMod (w + 1))) (decide : Finset (ZMod (w + 1)) → α) : Prop :=
  ∀ i ∉ F, ∀ j ∉ F, i ≠ c → j ≠ c → decide (V i) = decide (V j)

/-- **IC2 (Validity, `main.tex:68-69`)** for an honest commander sending order `v_c`, final
accepted-set assignment `V`, decision rule `decide : Finset (ZMod (w + 1)) → α`, and order
embedding `embed : ZMod (w + 1) → α`: every honest non-commander obeys `v_c`. -/
@[expose]
def SatisfiesIC2 {n w : ℕ} {α : Type*} (c : Fin n) (F : Finset (Fin n))
    (v_c : ZMod (w + 1)) (V : Fin n → Finset (ZMod (w + 1)))
    (decide : Finset (ZMod (w + 1)) → α) (embed : ZMod (w + 1) → α) : Prop :=
  ∀ i ∉ F, i ≠ c → decide (V i) = embed v_c

end BASpec

/-! ### Fault-Free Soundness (`F = ∅`) and Standing-Hypothesis Non-Vacuity -/

section SanityAndNonVacuity

/-- The unique (vacuous) adversary strategy when `F = ∅`. -/
def emptyAdv (n len w : ℕ) : HonestCmdAdv n len w ∅ where
  sendInit _ _ d _ := absurd d.2 (notMem_empty _)
  sendRound _ _ _ _ d _ := absurd d.2 (notMem_empty _)

/-- **Fault-free soundness of `QBA(m)`**: when there are no dishonest parties (`F = ∅`),
`S` is `$Q$-correlated`, and the honest commander sends `P_c ⊆ Q` of size `≥ minLen` with
`∀ k ∈ P_c, S c k = v_c`, every non-commander `i ≠ c` holds `V_i = {v_c}` after every round `k`.
Hence `QBA(0)` (and fault-free `QBA(m)`) satisfies both IC1 and IC2 for any decision rule
respecting singletons. -/
theorem qbaRunHonestCmd_zero_faults {n len w : ℕ} (minLen m : ℕ) (c : Fin n)
    {Q P_c : Finset (Fin len)} {S : Fin n → Fin len → ZMod (w + 1)} {v_c : ZMod (w + 1)}
    (hS : IsQCorrelated S Q) (hPQ : P_c ⊆ Q) (hPcard : minLen ≤ P_c.card)
    (hPc : ∀ k ∈ P_c, S c k = v_c) :
    ∀ (k : ℕ) (i : Fin n), i ≠ c →
      ((qbaTraceHonestCmd minLen m c S v_c P_c ∅ (emptyAdv n len w) k).states i).accepted = {v_c} ∧
      (∀ msg ∈ (qbaTraceHonestCmd minLen m c S v_c P_c ∅ (emptyAdv n len w) k).states i |>.outbox,
        msg.value = v_c) := by
  intro k
  induction k with
  | zero =>
    intro i hic
    simp only [qbaTraceHonestCmd, hic, ↓reduceIte, step3a, honestCmdMsg]
    have hacc : acceptsStep3a minLen (S i) ⟨P_c, v_c, ∅⟩ := by
      refine ⟨hPcard, ?_⟩
      have hprop := property1_consistent hS hPQ hPc {i} (by simpa using hic.symm)
      simpa [image_singleton] using hprop
    constructor
    · simp only [filter_singleton, hacc, ↓reduceIte, image_singleton]
    · intro msg hmsg
      simp only [filter_singleton, hacc, ↓reduceIte, image_singleton, mem_singleton] at hmsg
      rw [hmsg]
      rfl
  | succ r ih =>
    intro i hic
    simp only [qbaTraceHonestCmd, hic, ↓reduceIte, step3b]
    have hprev := (ih i hic).1
    have hfilt_empty :
        (univ.biUnion (fun src =>
          (qbaTraceHonestCmd minLen m c S v_c P_c ∅ (emptyAdv n len w) r).sent src i)).filter
            (acceptsStep3b minLen (r + 1) (S i)
              ((qbaTraceHonestCmd minLen m c S v_c P_c ∅ (emptyAdv n len w) r).states i).accepted)
          = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro msg hmsg
      rw [mem_filter, mem_biUnion] at hmsg
      rcases hmsg with ⟨⟨src, _, hsrc⟩, hacc⟩
      have hval : msg.value = v_c := by
        cases r with
        | zero =>
          simp only [qbaTraceHonestCmd, notMem_empty, ↓reduceDIte] at hsrc
          by_cases hsc : src = c
          · simp [hsc] at hsrc
          · simp only [hsc, ↓reduceIte] at hsrc
            exact (ih src hsc).2 msg (by simpa [qbaTraceHonestCmd, hsc] using hsrc)
        | succ r' =>
          simp only [qbaTraceHonestCmd, notMem_empty, ↓reduceDIte] at hsrc
          by_cases hsc : src = c
          · simp [hsc] at hsrc
          · simp only [hsc, ↓reduceIte] at hsrc
            exact (ih src hsc).2 msg (by simpa [qbaTraceHonestCmd, hsc] using hsrc)
      rw [hprev] at hacc
      exact hacc.2.2.1 (by simp [hval])
    rw [hfilt_empty, hprev]
    constructor
    · simp
    · intro msg hmsg
      split_ifs at hmsg <;> simp at hmsg

/-- **Fault-free IC1 and IC2**: when `F = ∅` and `decide {v_c} = embed v_c`, `QBA(m)` satisfies
both IC1 and IC2. -/
theorem qba_zero_faults_ic1_ic2 {n len w : ℕ} {α : Type*} (minLen m : ℕ) (c : Fin n)
    {Q P_c : Finset (Fin len)} {S : Fin n → Fin len → ZMod (w + 1)} {v_c : ZMod (w + 1)}
    (hS : IsQCorrelated S Q) (hPQ : P_c ⊆ Q) (hPcard : minLen ≤ P_c.card)
    (hPc : ∀ k ∈ P_c, S c k = v_c)
    (decide : Finset (ZMod (w + 1)) → α) (embed : ZMod (w + 1) → α)
    (hsingle : decide {v_c} = embed v_c) :
    SatisfiesIC1 c ∅ (qbaFinalHonestCmd minLen m c S v_c P_c ∅ (emptyAdv n len w)) decide ∧
    SatisfiesIC2 c ∅ v_c (qbaFinalHonestCmd minLen m c S v_c P_c ∅ (emptyAdv n len w))
      decide embed := by
  have hfin : ∀ i, i ≠ c → qbaFinalHonestCmd minLen m c S v_c P_c ∅ (emptyAdv n len w) i = {v_c} :=
    fun i hic => (qbaRunHonestCmd_zero_faults minLen m c hS hPQ hPcard hPc (m + 1) i hic).1
  refine ⟨fun i _ j _ hic hjc => by rw [hfin i hic, hfin j hjc],
    fun i _ hic => by rw [hfin i hic, hsingle]⟩

/-- **Standing-hypothesis non-vacuity witness**: there exists a concrete non-degenerate
intended-domain instance (`n = 4`, `w = 4`, `len = 10`, `minLen = 2`, `Q` nonempty and proper)
strictly in the support of Figure 1's quantum distribution `fig1FixedQPMF` where `S` is
`$Q$-correlated`, the commander identifies `Q` exactly, `P_c ⊆ Q` has `2 ≤ P_c.card` with
`∀ k ∈ P_c, S 0 k = 0`, and fault-free `QBA(1)` delivers `V_i = {0}` to every non-commander
`i ≠ 0`. -/
theorem qba_standing_hypotheses_nonvacuous :
    let n := 4
    let w := 4
    let len := 10
    let c : Fin n := 0
    let Q : Finset (Fin len) := univ.filter (fun t : Fin len => t.val < 8)
    let offsets : Fin len → Fin w → ZMod (w + 1) := fun _ r => ((r.val + 1 : ℕ) : ZMod 5)
    ∃ (S : Fin n → Fin len → ZMod (w + 1)) (cmdCheck : Fin len → ZMod (w + 1))
      (P_c : Finset (Fin len)),
      (S, cmdCheck) ∈ (fig1FixedQPMF (by omega : n ≤ w) c Q offsets).support ∧
      Q.Nonempty ∧ Q ≠ univ ∧
      IsQCorrelated S Q ∧
      univ.filter (fun t : Fin len => S c t ≠ cmdCheck t) = Q ∧
      P_c ⊆ Q ∧ 2 ≤ P_c.card ∧ (∀ k ∈ P_c, S c k = 0) ∧
      ∀ i : Fin n, i ≠ c →
        qbaFinalHonestCmd 2 1 c S 0 P_c ∅ (emptyAdv n len w) i = {0} := by
  intro n w len c Q offsets
  have hoff : ∀ t ∈ Q, Function.Injective (offsets t) ∧ ∀ r : Fin w, offsets t r ≠ 0 := by
    intro _ _
    refine ⟨fun r₁ r₂ heq => ?_, fun r hr => ?_⟩
    · have h1 : r₁.val + 1 < w + 1 := by omega
      have h2 : r₂.val + 1 < w + 1 := by omega
      have hval : r₁.val + 1 = r₂.val + 1 := by
        have h := congrArg ZMod.val heq
        simpa only [offsets, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using h
      exact Fin.ext (by omega)
    · have h1 : r.val + 1 < w + 1 := by omega
      have h := congrArg ZMod.val hr
      simp only [offsets, ZMod.val_natCast, Nat.mod_eq_of_lt h1, ZMod.val_zero] at h
      omega
  -- Construct a concrete outcome in the support: at `t ∈ Q`, pick `j = 0` so `S 0 t = 0`;
  -- at `t ∉ Q`, pick all-zero column.
  let pos : Fin len → (Fin n → ZMod (w + 1)) × ZMod (w + 1) := fun t =>
    if t ∈ Q then
      extractParticles (by omega : n ≤ w) (shiftTuple (0 : ZMod 5) (offsets t))
    else (fun _ => 0, 0)
  let S : Fin n → Fin len → ZMod (w + 1) := fun i t => (pos t).1 i
  let cmdCheck : Fin len → ZMod (w + 1) := fun t => (pos t).2
  have hmem : (S, cmdCheck) ∈ (fig1FixedQPMF (by omega : n ≤ w) c Q offsets).support := by
    rw [mem_support_fig1FixedQPMF_iff]
    intro t
    by_cases ht : t ∈ Q
    · rw [ite_eq_left_iff.mpr (fun h => absurd ht h)]
      exact ⟨0, by ext i; simp only [S, pos, ht, ↓reduceIte, extractParticles_fst],
        by simp only [cmdCheck, pos, ht, ↓reduceIte, extractParticles_snd]⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ht)]
      simp [S, cmdCheck, pos, ht]
  have ⟨hcorr, hdet⟩ := fig1_produces_q_correlated_and_commander_detects
    (by omega : n ≤ w) c Q offsets hoff hmem
  refine ⟨S, cmdCheck, Q, hmem, ⟨0, by decide⟩, ?_, hcorr, hdet, Subset.rfl, ?_, ?_, ?_⟩
  · intro h
    have : (⟨9, by omega⟩ : Fin 10) ∈ Q := h ▸ mem_univ _
    exact absurd this (by decide)
  · decide
  · intro k hk
    simp only [S, pos, hk, ↓reduceIte, extractParticles_fst, c, partyParticle_zero, shiftTuple_zero]
  · intro i hic
    refine (qbaRunHonestCmd_zero_faults 2 1 c hcorr Subset.rfl (by decide) ?_ 2 i hic).1
    intro k hk
    simp only [S, pos, hk, ↓reduceIte, extractParticles_fst, c, partyParticle_zero, shiftTuple_zero]

end SanityAndNonVacuity

end Papers.arxiv_2112_09437
