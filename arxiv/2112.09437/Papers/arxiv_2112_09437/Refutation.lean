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

public import Papers.arxiv_2112_09437.QBAProtocol
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Theorem 1 ($QBA(m)$ Does Not Solve Byzantine Agreement)

Proves public, `0`-sorry disproofs under standard Lean axioms of Theorem 1 (`main.tex:335-362`)
of Vicent Cholvi, *"Detectable Quantum Byzantine Agreement for Any Arbitrary Number of Dishonest
Parties"* (`arXiv:2112.09437`).

## Root cause of the failure

In `QBA(m)` (Figure 2, `main.tex:266-329`), the commander reveals a correlated position subset
`P ⊆ Q` (with `L_c^k = v_c` for all `k ∈ P`) to every party in Step 2, and every honest party
`h ≠ c` immediately broadcasts its raw restricted list `L_h^P` to all parties in Step 3(a)iiB.
Because list entries `L_h^P` are neither cryptographically bound to the order `v_c` nor kept secret
from faulty parties, a single strictly causal, non-rushing dishonest party `d ≠ c` (with zero
prior knowledge of `Q` or honest lists) can select any `v' ≠ v_c`, form
`P' = {k ∈ P | L_d^k = v'} ⊆ Q`, and deterministically forge consistent tuples for `v'`:

1. **IC2 (Validity) failure at round `1` (`qba_refute_ic2_exact_sets`,
   `qba_refute_ic2_pigeonhole`, `qba_refute_ic2_any_decide`):** using only `L_d` and the Step 2
   message from the honest commander `c`, `d` sends `(P', (v', {L_c^{P'}}))` at the end of
   Step 3(a). Every honest party `i ≠ c` accepts `v'` at round `1` and ends with
   `V_i = {v_c, v'}` (contradicting the uniqueness claim in `main.tex:341`), refuting `IC2` for
   *every* decision function `decide` and injective order embedding `embed`.
2. **IC1 (Agreement) and IC2 failure at round `m + 1` (`qba_refute_ic1_honest_commander`):** for
   any `m ≥ 1` and `n ≥ m + 3`, after collecting `m` honest parties' Step 3(a) broadcasts `L_h^P`
   at round `1`, the single dishonest party `d` restricts each `L_h^P` to `P'` and sends
   `(P', (v', {L_c^{P'}, L_{h_1}^{P'}, ..., L_{h_m}^{P'}}))` only to a chosen honest victim `i`
   at round `m + 1`. Party `i` adds `L_i^{P'}`, obtains `m + 2 = (m + 1) + 1` consistent lists,
   accepts `v'` (`V_i = {v_c, v'}`), and does not relay (`r = m + 1 > m`), while every other
   honest party `j` ends with `V_j = {v_c}`.
3. **Dishonest-commander IC1 failure for `n ≥ 3, m = 1` (`qba_refute_ic1_dishonest_commander`):**
   even when *only* the commander `c` is dishonest (`F = {c}`), `c` collects `L_i^P, L_j^P` at
   round `1`, restricts to `P' = {k ∈ P | L_i^k ≠ v₁ ∧ L_j^k ≠ v₁}`, and sends
   `(P', (v₁, {L_c^{P'}, L_j^{P'}}))` only to `i` at round `2 = m + 1`, forcing
   `V_i = {v₀, v₁} ≠ {v₀} = V_j`.
4. **Probabilistic refutation under Figure 1 (`theorem1_refuted_probabilistic`):** under the
   exact i.i.d. quantum distribution `fig1RandomPMF` of Figure 1 (`0 < p < 1`, `n ≥ m + 3`,
   `w ≥ n`), for every `minLen ≥ 1`, every singleton-respecting decision rule `decide`, and every
   `ε > 0`, for all sufficiently long list lengths `len`, the probability that the single causal
   adversary `F = {d}` simultaneously breaks **both** `IC1` and `IC2` exceeds `1 - ε`.

## Main results

* `Papers.arxiv_2112_09437.qba_refute_ic2_exact_sets`
* `Papers.arxiv_2112_09437.qba_refute_ic2_pigeonhole`
* `Papers.arxiv_2112_09437.qba_refute_ic2_any_decide`
* `Papers.arxiv_2112_09437.qba_refute_ic1_honest_commander`
* `Papers.arxiv_2112_09437.qba_refute_ic1_dishonest_commander`
* `Papers.arxiv_2112_09437.theorem1_refuted_probabilistic`
-/

public section

namespace Papers.arxiv_2112_09437

open Finset

/-! ### Helpers for constructing valid offsets and decision-breaking value pairs -/

section Helpers

/-- Constructing an injective nonzero offset `offsets : Fin w → ZMod (w + 1)` with
`offsets 0 = δ` for any nonzero `δ : ZMod (w + 1)` when `1 ≤ w`. -/
private theorem exists_valid_offsets_zero_eq {w : ℕ} (hw : 1 ≤ w) {δ : ZMod (w + 1)}
    (hδ : δ ≠ 0) :
    ∃ offsets : Fin w → ZMod (w + 1),
      Function.Injective offsets ∧ (∀ r : Fin w, offsets r ≠ 0) ∧
      offsets ⟨0, hw⟩ = δ := by
  classical
  let e : ValidOffsets w := Classical.arbitrary (ValidOffsets w)
  let r₀ : Fin w := e.symm ⟨δ, hδ⟩
  let e' : ValidOffsets w := (Equiv.swap ⟨0, hw⟩ r₀).trans e
  refine ⟨e'.toFunZMod, e'.injective_and_ne_zero.1, e'.injective_and_ne_zero.2, ?_⟩
  rw [ValidOffsets.toFunZMod_eval]
  simp [e', r₀]

/-- For any `w ≥ 1`, any decision rule `decide`, and any injective `embed`, there exist distinct
values `v₀ ≠ v₁ : ZMod (w + 1)` such that `decide {v₀, v₁} ≠ embed v₀`. -/
private theorem exists_distinct_pair_decide_ne {w : ℕ} {α : Type*} (hw : 1 ≤ w)
    (decide : Finset (ZMod (w + 1)) → α) (embed : ZMod (w + 1) → α)
    (hembed : Function.Injective embed) :
    ∃ v₀ v₁ : ZMod (w + 1), v₁ ≠ v₀ ∧ decide {v₀, v₁} ≠ embed v₀ := by
  have : Fact (1 < w + 1) := ⟨by omega⟩
  have h01 : (0 : ZMod (w + 1)) ≠ 1 := by
    intro h
    have hval := congrArg ZMod.val h
    simp only [ZMod.val_zero, ZMod.val_one] at hval
    exact Nat.zero_ne_one hval
  by_cases h : decide {0, 1} = embed 0
  · refine ⟨1, 0, h01, ?_⟩
    rw [pair_comm, h]
    exact fun heq => h01 (hembed heq)
  · exact ⟨0, 1, h01.symm, h⟩

end Helpers

/-! ### Disproof 1: Honest-Commander Round-1 Forgery Attack Breaking IC2 -/

section DisproofIC2

/-- Strictly causal, non-rushing 1-party adversary `F = {d}` (`d ≠ c`) breaking **IC2** at
round `1`: upon receiving `(P_c, (v_c, ∅))` from the honest commander in Step 2, `d` forms
`P' = {k ∈ P_c | L_d^k = v'}` and `C = [v_c, ..., v_c]` (length `|P'|`) using *only* `L_d` and the
Step 2 message, sends `(P', (v', {C}))` to all parties at the end of Step 3(a), and stays silent
in all later rounds. -/
def ic2ForgeAdv {n len w : ℕ} (d : Fin n) (v' : ZMod (w + 1)) : HonestCmdAdv n len w {d} where
  sendInit faultyLists cmdView _ _dst :=
    let L_d := faultyLists ⟨d, mem_singleton_self d⟩
    (cmdView ⟨d, mem_singleton_self d⟩).image fun msg =>
      let P' := msg.positions.filter (fun k => L_d k = v')
      ⟨P', v', {List.replicate P'.card msg.value}⟩
  sendRound _ _ _ _ _ _ := ∅

/-- **Disproof 1a (exact set-level IC2 refutation)**: for any `m ≥ 1`, `minLen ≥ 1`, honest
commander `c`, single faulty party `d ≠ c` (`F = {d}`, `|F| = 1 ≤ m`), `$Q$-correlated` lists `S`,
`P_c ⊆ Q` with `minLen ≤ P_c.card` and `∀ k ∈ P_c, S c k = v_c`, and any `v' ≠ v_c` such that
`minLen ≤ (P_c.filter (fun k => S d k = v')).card`, the strictly causal adversary `ic2ForgeAdv d v'`
forces **every** honest non-commander `i` (`i ≠ c`, `i ≠ d`) to terminate with
`V_i = {v_c, v'}` (strictly refuting `main.tex:341`'s claim that `V_i = {v_c}`). -/
theorem qba_refute_ic2_exact_sets {n len w : ℕ} {minLen m : ℕ} (hmin : 1 ≤ minLen) (hm : 1 ≤ m)
    {c d : Fin n} (hcd : c ≠ d) {Q P_c : Finset (Fin len)}
    {S : Fin n → Fin len → ZMod (w + 1)} {v_c v' : ZMod (w + 1)}
    (hS : IsQCorrelated S Q) (hPQ : P_c ⊆ Q) (hPcard : minLen ≤ P_c.card)
    (hPc : ∀ k ∈ P_c, S c k = v_c) (hvne : v' ≠ v_c)
    (hP'card : minLen ≤ (P_c.filter (fun k => S d k = v')).card) :
    ∀ (k : ℕ), 1 ≤ k → ∀ i : Fin n, i ≠ c → i ≠ d →
      ((qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') k).states i).accepted =
        {v_c, v'} ∧
      (∀ msg ∈ ((qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') k).states i).outbox,
        msg.value = v') := by
  let P' := P_c.filter (fun k => S d k = v')
  have hP'sub : P' ⊆ P_c := filter_subset _ _
  have hP'Q : P' ⊆ Q := hP'sub.trans hPQ
  have hP'ne : P'.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hP'card)
  have hP'd : ∀ k ∈ P', S d k = v' := fun k hk => (mem_filter.mp hk).2
  have hP'c : ∀ k ∈ P', S c k = v_c := fun k hk => hPc k (hP'sub hk)
  have hrep : List.replicate P'.card v_c = restrictList (S c) P' :=
    (restrictList_eq_replicate_of_const hP'c).symm
  have h0 : ∀ i : Fin n, i ≠ c →
      ((qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') 0).states i).accepted =
        {v_c} ∧
      (∀ msg ∈ ((qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') 0).states i).outbox,
        msg.value = v_c) := by
    intro i hic
    rw [qbaTraceHonestCmd_zero_states]
    simp only [hic, ↓reduceIte]
    have hacc : acceptsStep3a minLen (S i) ⟨P_c, v_c, ∅⟩ := by
      refine ⟨hPcard, ?_⟩
      have hprop := property1_consistent hS hPQ hPc {i} (by simpa using hic.symm)
      simpa [image_singleton] using hprop
    have ⟨hacc_eq, hout_eq⟩ := step3a_honestCmdMsg_of_accepts hacc
    refine ⟨hacc_eq, fun msg hmsg => ?_⟩
    rw [hout_eq, mem_singleton] at hmsg
    rw [hmsg]
  have h1 : ∀ i : Fin n, i ≠ c → i ≠ d →
      ((qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') 1).states i).accepted =
        {v_c, v'} ∧
      (∀ msg ∈ ((qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') 1).states i).outbox,
        msg.value = v') := by
    intro i hic hid
    rw [qbaTraceHonestCmd_succ_states]
    simp only [hic, ↓reduceIte, step3b_accepted, step3b_outbox]
    have hprev :
        ((qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') 0).states i).accepted =
          {v_c} := (h0 i hic).1
    let forgeMsg : QBAMsg len w := ⟨P', v', {List.replicate P'.card v_c}⟩
    have hforge_in_sent :
        forgeMsg ∈ (qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') 0).sent d i := by
      rw [qbaTraceHonestCmd_zero_sent]
      simp [ic2ForgeAdv, image_honestCmdMsg, forgeMsg, P']
    have hforge_acc : acceptsStep3b minLen 1 (S i) {v_c} forgeMsg := by
      refine ⟨hP'card, ?_, by simp [forgeMsg, hvne], ?_⟩
      · have himg : insert (restrictList (S i) P') ({List.replicate P'.card v_c} :
            Finset (List (ZMod (w + 1)))) =
            ({i, c} : Finset (Fin n)).image (fun j => restrictList (S j) P') := by
          rw [hrep, image_insert, image_singleton]
        rw [show forgeMsg.positions = P' from rfl, show forgeMsg.value = v' from rfl,
          show forgeMsg.lists = {List.replicate P'.card v_c} from rfl, himg]
        refine property1_consistent hS hP'Q hP'd {i, c} ?_
        simp [hid.symm, hcd.symm]
      · have hne_lists : restrictList (S i) P' ≠ List.replicate P'.card v_c := by
          rw [hrep]
          intro heq
          exact hic (restrictList_injective_of_isQCorrelated hS hP'Q hP'ne heq)
        simp [forgeMsg, hne_lists]
    have hfilt :
        (univ.biUnion (fun src =>
          (qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') 0).sent src i)).filter
            (acceptsStep3b minLen 1 (S i)
              ((qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') 0).states i).accepted)
          = {forgeMsg} := by
      ext msg
      simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_singleton, hprev]
      constructor
      · rintro ⟨⟨src, hsrc⟩, hacc⟩
        rw [qbaTraceHonestCmd_zero_sent] at hsrc
        by_cases hsd : src = d
        · subst hsd
          simp only [mem_singleton_self, ↓reduceDIte, ic2ForgeAdv, image_honestCmdMsg,
            mem_singleton] at hsrc
          exact hsrc
        · have hval : msg.value = v_c := by
            simp only [mem_singleton, hsd, ↓reduceDIte] at hsrc
            by_cases hsc : src = c
            · simp [hsc] at hsrc
            · simp only [hsc, ↓reduceIte] at hsrc
              exact (h0 src hsc).2 msg hsrc
          exact absurd (by simp [hval]) hacc.2.2.1
      · rintro rfl
        exact ⟨⟨d, hforge_in_sent⟩, hforge_acc⟩
    rw [hfilt, hprev]
    constructor
    · ext x
      simp [forgeMsg]
    · intro msg hmsg
      split_ifs at hmsg with h1m
      · simp only [image_singleton, mem_singleton] at hmsg
        rw [hmsg]
        exact augmentMsg_value (S i) forgeMsg
      · exact absurd hm h1m
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h1
  | succ r hr ih =>
    intro i hic hid
    rw [qbaTraceHonestCmd_succ_states]
    simp only [hic, ↓reduceIte, step3b_accepted, step3b_outbox]
    have hprev := (ih i hic hid).1
    have hfilt_empty :
        (univ.biUnion (fun src =>
          (qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') r).sent src i)).filter
            (acceptsStep3b minLen (r + 1) (S i)
              ((qbaTraceHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') r).states i).accepted)
          = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro msg hmsg
      rw [mem_filter, mem_biUnion] at hmsg
      rcases hmsg with ⟨⟨src, _, hsrc⟩, hacc⟩
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [qbaTraceHonestCmd_succ_sent] at hsrc
      by_cases hsd : src = d
      · subst hsd
        simp [ic2ForgeAdv] at hsrc
      · have hval : msg.value = v' := by
          simp only [mem_singleton, hsd, ↓reduceDIte] at hsrc
          by_cases hsc : src = c
          · simp [hsc] at hsrc
          · simp only [hsc, ↓reduceIte] at hsrc
            exact (ih src hsc hsd).2 msg hsrc
        rw [hprev] at hacc
        exact hacc.2.2.1 (by simp [hval])
    rw [hfilt_empty, hprev]
    constructor
    · simp
    · intro msg hmsg
      split_ifs at hmsg <;> simp at hmsg

/-- **Disproof 1b (deterministic pigeonhole IC2 refutation)**: for *every* `$Q$-correlated` family
`S` and *every* honest commander position set `P_c ⊆ Q` with `w * minLen ≤ P_c.card` (`minLen ≥ 1`,
`m ≥ 1`, `c ≠ d`, `w ≥ 1`), by the pigeonhole principle on `W \ {v_c}` there exists a forged value
`v' ≠ v_c` such that the strictly causal 1-party adversary `ic2ForgeAdv d v'` forces every honest
non-commander `i ≠ c, d` to end with `V_i = {v_c, v'} ≠ {v_c}`. -/
theorem qba_refute_ic2_pigeonhole {n len w : ℕ} {minLen m : ℕ} (hmin : 1 ≤ minLen) (hm : 1 ≤ m)
    {c d : Fin n} (hcd : c ≠ d) {Q P_c : Finset (Fin len)}
    {S : Fin n → Fin len → ZMod (w + 1)} {v_c : ZMod (w + 1)}
    (hS : IsQCorrelated S Q) (hPQ : P_c ⊆ Q) (hPcard : w * minLen ≤ P_c.card)
    (hPc : ∀ k ∈ P_c, S c k = v_c) (hw : 1 ≤ w) :
    ∃ v' : ZMod (w + 1), v' ≠ v_c ∧
      ∀ i : Fin n, i ≠ c → i ≠ d →
        qbaFinalHonestCmd minLen m c S v_c P_c {d} (ic2ForgeAdv d v') i = {v_c, v'} := by
  have hmaps : ∀ k ∈ P_c, S d k ∈ univ.erase v_c := by
    intro k hk
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rw [← hPc k hk]
    exact hS hcd.symm k (hPQ hk)
  have hsum : ∑ v' ∈ univ.erase v_c, (P_c.filter (fun k => S d k = v')).card = P_c.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp only [mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, hk, _⟩ => hk, fun hk => ⟨S d k, hmaps k hk, hk, rfl⟩⟩
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun k ha hb => ?_
      exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hcard_er : (univ.erase v_c).card = w := by
    rw [card_erase_of_mem (mem_univ v_c), card_univ, ZMod.card]
    omega
  have hex : ∃ v' ∈ univ.erase v_c, minLen ≤ (P_c.filter (fun k => S d k = v')).card := by
    by_contra h
    push Not at h
    have hlt : ∑ v' ∈ univ.erase v_c, (P_c.filter (fun k => S d k = v')).card <
        ∑ _v' ∈ univ.erase v_c, minLen := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun v' hv' => h v' hv'
      rw [← card_pos, hcard_er]
      omega
    rw [hsum, Finset.sum_const, hcard_er, smul_eq_mul] at hlt
    omega
  rcases hex with ⟨v', hv'mem, hcard'⟩
  have hvne : v' ≠ v_c := (mem_erase.mp hv'mem).1
  have hPmin : minLen ≤ P_c.card := by
    calc
      minLen = 1 * minLen := (one_mul _).symm
      _ ≤ w * minLen := Nat.mul_le_mul_right minLen hw
      _ ≤ P_c.card := hPcard
  refine ⟨v', hvne, fun i hic hid => ?_⟩
  exact (qba_refute_ic2_exact_sets hmin hm hcd hS hPQ hPmin hPc hvne hcard'
    (m + 1) (by omega) i hic hid).1

/-- **Disproof 1c (universal IC2 refutation over all decision rules)**: for any `n ≥ 3`, `w ≥ n`,
`m ≥ 1`, `minLen ≥ 1`, *any* decision function `decide : Finset (ZMod (w + 1)) → α`, and *any*
injective order embedding `embed : ZMod (w + 1) → α`, there exist an order `v_c`, valid Figure 1
offsets, a `$Q$-correlated` family `S` in the support of `fig1FixedQPMF` (with exact commander
detection of `Q`), a valid `P_c = Q` with `minLen ≤ Q.card`, a single faulty party `F = {d}`
(`c ∉ F`, `|F| = 1 ≤ m`), and a strictly causal adversary `adv` for which **IC2 fails**. -/
theorem qba_refute_ic2_any_decide {n w m minLen : ℕ} {α : Type*}
    (hn : 3 ≤ n) (hnw : n ≤ w) (hm : 1 ≤ m) (hmin : 1 ≤ minLen)
    (decide : Finset (ZMod (w + 1)) → α) (embed : ZMod (w + 1) → α)
    (hembed : Function.Injective embed) :
    let c : Fin n := ⟨0, by omega⟩
    let d : Fin n := ⟨1, by omega⟩
    let len := minLen + 1
    let Q : Finset (Fin len) := univ.filter (fun t : Fin len => t.val < minLen)
    ∃ (v_c : ZMod (w + 1)) (offsets : Fin len → Fin w → ZMod (w + 1))
      (S : Fin n → Fin len → ZMod (w + 1)) (cmdCheck : Fin len → ZMod (w + 1))
      (adv : HonestCmdAdv n len w {d}),
      c ∉ ({d} : Finset (Fin n)) ∧ ({d} : Finset (Fin n)).card ≤ m ∧
      (∀ t ∈ Q, Function.Injective (offsets t) ∧ ∀ r : Fin w, offsets t r ≠ 0) ∧
      (S, cmdCheck) ∈ (fig1FixedQPMF hnw c Q offsets).support ∧
      IsQCorrelated S Q ∧
      univ.filter (fun t : Fin len => S c t ≠ cmdCheck t) = Q ∧
      minLen ≤ Q.card ∧ (∀ k ∈ Q, S c k = v_c) ∧
      ¬ SatisfiesIC2 c {d} v_c
        (qbaFinalHonestCmd minLen m c S v_c Q {d} adv) decide embed := by
  intro c d len Q
  obtain ⟨v_c, v', hvne, hdec_ne⟩ := exists_distinct_pair_decide_ne (by omega : 1 ≤ w)
    decide embed hembed
  obtain ⟨off, hoff_inj, hoff_nz, hoff0⟩ :=
    exists_valid_offsets_zero_eq (by omega : 1 ≤ w) (sub_ne_zero.mpr hvne)
  let offsets : Fin len → Fin w → ZMod (w + 1) := fun _ => off
  let S : Fin n → Fin len → ZMod (w + 1) := fun i t =>
    if t ∈ Q then shiftTuple v_c off (partyParticle hnw i) else 0
  let cmdCheck : Fin len → ZMod (w + 1) := fun t =>
    if t ∈ Q then shiftTuple v_c off (cmdCheckParticle hnw) else 0
  have hoff_all : ∀ t ∈ Q, Function.Injective (offsets t) ∧ ∀ r : Fin w, offsets t r ≠ 0 :=
    fun _ _ => ⟨hoff_inj, hoff_nz⟩
  have hmem : (S, cmdCheck) ∈ (fig1FixedQPMF hnw c Q offsets).support := by
    rw [mem_support_fig1FixedQPMF_iff]
    intro t
    by_cases ht : t ∈ Q
    · rw [ite_eq_left_iff.mpr (fun h => absurd ht h)]
      exact ⟨v_c, by ext i; simp [S, ht, offsets], by simp [cmdCheck, ht, offsets]⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h ht)]
      simp [S, cmdCheck, ht]
  have ⟨hcorr, hdet⟩ :=
    fig1_produces_q_correlated_and_commander_detects hnw c Q offsets hoff_all hmem
  have hQcard : Q.card = minLen := by
    have hbij : Q = (Finset.range minLen).attach.image
        (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin len)) := by
      ext t
      simp only [Q, mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
      constructor
      · intro ht
        exact ⟨⟨t.val, Finset.mem_range.mpr ht⟩, rfl⟩
      · rintro ⟨⟨k, hk⟩, hEq⟩
        rw [← hEq]
        exact Finset.mem_range.mp hk
    rw [hbij, card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      card_attach, card_range]
  have hPc : ∀ k ∈ Q, S c k = v_c := by
    intro k hk
    have h0 : partyParticle hnw c = 0 := Fin.ext rfl
    simp [S, hk, h0]
  have hPd : ∀ k ∈ Q, S d k = v' := by
    intro k hk
    have h1 : partyParticle hnw d = (⟨0, by omega⟩ : Fin w).succ := Fin.ext rfl
    simp only [S, hk, ↓reduceIte, h1, shiftTuple_succ, hoff0]
    ring
  have hfiltQ : Q.filter (fun k => S d k = v') = Q :=
    filter_true_of_mem hPd
  have hcd : c ≠ d := fun h => by
    have := congrArg Fin.val h
    simp [c, d] at this
  refine ⟨v_c, offsets, S, cmdCheck, ic2ForgeAdv d v', ?_, by simp [hm], hoff_all, hmem, hcorr,
    hdet, by omega, hPc, ?_⟩
  · simp [hcd]
  · intro hic2
    let i : Fin n := ⟨2, by omega⟩
    have hic : i ≠ c := fun h => by have := congrArg Fin.val h; simp [i, c] at this
    have hid : i ≠ d := fun h => by have := congrArg Fin.val h; simp [i, d] at this
    have hVi := (qba_refute_ic2_exact_sets hmin hm hcd hcorr Subset.rfl (by omega) hPc hvne
      (by rw [hfiltQ]; omega) (m + 1) (by omega) i hic hid).1
    have hobs := hic2 i (by simp [hid]) hic
    rw [qbaFinalHonestCmd_eq_accepted, hVi] at hobs
    exact hdec_ne hobs

end DisproofIC2

/-! ### Disproof 2: Honest-Commander Round-$(m + 1)$ Split Attack Breaking Both IC1 and IC2 -/

section DisproofIC1HonestCmd

/-- Strictly causal, non-rushing 1-party adversary `F = {d}` (`d ≠ c`) breaking **both IC1 and IC2**
at round `m + 1` (`m ≥ 1`):
- At Step 3(a) (`sendInit`) and rounds `1, ..., m - 1`: `d` stays completely silent (`∅`).
- At round `1`, `d` passively records the Step 3(a) broadcasts `L_h^{P_c}` of `m` honest helper
  parties `h ∈ helpers` (`history 0 ⟨d, _⟩ h`).
- At the end of round `m` (`r = m - 1`, delivered in round `m + 1`), `d` forms
  `P' = {k ∈ P_c | L_d^k = v'}`, restricts every received `L_h^{P_c}` to `P'` via
  `sublistOnSubset`, includes `List.replicate P'.card v_c = L_c^{P'}`, and sends this
  `(m + 1)`-list tuple **only** to `victim` (and `∅` to every other party). -/
def ic1SplitAdv {n len w : ℕ} (m : ℕ) (d victim : Fin n) (helpers : Finset (Fin n))
    (v' : ZMod (w + 1)) : HonestCmdAdv n len w {d} where
  sendInit _ _ _ _ := ∅
  sendRound r faultyLists cmdView history _ dst :=
    if r + 1 = m ∧ dst = victim then
      let L_d := faultyLists ⟨d, mem_singleton_self d⟩
      let round1 := history ⟨0, Nat.zero_lt_succ r⟩ ⟨d, mem_singleton_self d⟩
      (cmdView ⟨d, mem_singleton_self d⟩).image fun msg =>
        let P' := msg.positions.filter (fun k => L_d k = v')
        let cmdList := List.replicate P'.card msg.value
        let helperLists := helpers.biUnion fun h =>
          (round1 h).biUnion fun m' => m'.lists.image (sublistOnSubset msg.positions P')
        ⟨P', v', insert cmdList helperLists⟩
    else ∅

/-- **Disproof 2 (deterministic honest-commander IC1 + IC2 split refutation)**:
for any `m ≥ 1`, `minLen ≥ 1`, honest commander `c`, single faulty party `d ≠ c`, honest `victim`
(`victim ≠ c, victim ≠ d`), and `m` honest helper parties `helpers` (`helpers.card = m`,
`c, d, victim ∉ helpers` — requiring only `n ≥ m + 3`), whenever `S` is `$Q$-correlated`,
`P_c ⊆ Q`, `minLen ≤ P_c.card`, `∀ k ∈ P_c, S c k = v_c`, `v' ≠ v_c`, and
`minLen ≤ (P_c.filter (fun k => S d k = v')).card`, the strictly causal 1-party adversary
`ic1SplitAdv m d victim helpers v'` forces:
1. `V_victim = {v_c, v'}` at Step 3(c), and
2. `V_j = {v_c}` at Step 3(c) for **every** other honest non-commander `j ≠ c, d, victim`
   (in particular for every `j ∈ helpers`, which is nonempty since `m ≥ 1`). -/
theorem qba_refute_ic1_honest_commander {n len w : ℕ} {minLen m : ℕ}
    (hmin : 1 ≤ minLen) (hm : 1 ≤ m)
    {c d victim : Fin n} (hcd : c ≠ d) (hvc : victim ≠ c) (hvd : victim ≠ d)
    {helpers : Finset (Fin n)} (hcard : helpers.card = m)
    (hcH : c ∉ helpers) (hdH : d ∉ helpers) (hvH : victim ∉ helpers)
    {Q P_c : Finset (Fin len)} {S : Fin n → Fin len → ZMod (w + 1)} {v_c v' : ZMod (w + 1)}
    (hS : IsQCorrelated S Q) (hPQ : P_c ⊆ Q) (hPcard : minLen ≤ P_c.card)
    (hPc : ∀ k ∈ P_c, S c k = v_c) (hvne : v' ≠ v_c)
    (hP'card : minLen ≤ (P_c.filter (fun k => S d k = v')).card) :
    let adv := ic1SplitAdv m d victim helpers v'
    qbaFinalHonestCmd minLen m c S v_c P_c {d} adv victim = {v_c, v'} ∧
    ∀ j : Fin n, j ≠ c → j ≠ d → j ≠ victim →
      qbaFinalHonestCmd minLen m c S v_c P_c {d} adv j = {v_c} := by
  intro adv
  let P' := P_c.filter (fun k => S d k = v')
  have hP'sub : P' ⊆ P_c := filter_subset _ _
  have hP'Q : P' ⊆ Q := hP'sub.trans hPQ
  have hP'ne : P'.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hP'card)
  have hP'd : ∀ k ∈ P', S d k = v' := fun k hk => (mem_filter.mp hk).2
  have hP'c : ∀ k ∈ P', S c k = v_c := fun k hk => hPc k (hP'sub hk)
  have hrep : List.replicate P'.card v_c = restrictList (S c) P' :=
    (restrictList_eq_replicate_of_const hP'c).symm
  have h0 : ∀ i : Fin n, i ≠ c →
      ((qbaTraceHonestCmd minLen m c S v_c P_c {d} adv 0).states i).accepted = {v_c} ∧
      ((qbaTraceHonestCmd minLen m c S v_c P_c {d} adv 0).states i).outbox =
        {⟨P_c, v_c, {restrictList (S i) P_c}⟩} := by
    intro i hic
    rw [qbaTraceHonestCmd_zero_states]
    simp only [hic, ↓reduceIte]
    have hacc : acceptsStep3a minLen (S i) ⟨P_c, v_c, ∅⟩ := by
      refine ⟨hPcard, ?_⟩
      have hprop := property1_consistent hS hPQ hPc {i} (by simpa using hic.symm)
      simpa [image_singleton] using hprop
    exact step3a_honestCmdMsg_of_accepts hacc
  have hmid : ∀ k : ℕ, (hk1 : 1 ≤ k) → k ≤ m →
      (∀ i : Fin n, i ≠ c →
        ((qbaTraceHonestCmd minLen m c S v_c P_c {d} adv k).states i).accepted = {v_c} ∧
        ((qbaTraceHonestCmd minLen m c S v_c P_c {d} adv k).states i).outbox = ∅) ∧
      (∀ h : Fin n, h ≠ c → h ≠ d →
        (qbaTraceHonestCmd minLen m c S v_c P_c {d} adv k).faultyHistory
          ⟨0, hk1⟩ ⟨d, mem_singleton_self d⟩ h = {⟨P_c, v_c, {restrictList (S h) P_c}⟩}) := by
    intro k hk1 hkm
    induction k, hk1 using Nat.le_induction with
    | base =>
      constructor
      · intro i hic
        rw [qbaTraceHonestCmd_succ_states]
        simp only [hic, ↓reduceIte, step3b_accepted, step3b_outbox]
        have hprev := (h0 i hic).1
        have hfilt_empty :
            (univ.biUnion (fun src =>
              (qbaTraceHonestCmd minLen m c S v_c P_c {d} adv 0).sent src i)).filter
                (acceptsStep3b minLen 1 (S i)
                  ((qbaTraceHonestCmd minLen m c S v_c P_c {d} adv 0).states i).accepted) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro msg hmsg
          rw [mem_filter, mem_biUnion] at hmsg
          rcases hmsg with ⟨⟨src, _, hsrc⟩, hacc⟩
          rw [qbaTraceHonestCmd_zero_sent] at hsrc
          by_cases hsd : src = d
          · subst hsd
            simp [adv, ic1SplitAdv] at hsrc
          · simp only [mem_singleton, hsd, ↓reduceDIte] at hsrc
            by_cases hsc : src = c
            · simp [hsc] at hsrc
            · simp only [hsc, ↓reduceIte] at hsrc
              rw [(h0 src hsc).2, mem_singleton] at hsrc
              rw [hprev, hsrc] at hacc
              exact hacc.2.2.1 (mem_singleton_self v_c)
        rw [hfilt_empty, hprev]
        simp
      · intro h hhc hhd
        rw [qbaTraceHonestCmd_succ_faultyHistory]
        simp only [Fin.snoc_zero]
        rw [qbaTraceHonestCmd_zero_sent]
        simp only [mem_singleton, hhd, ↓reduceDIte, hhc, ↓reduceIte]
        exact (h0 h hhc).2
    | succ r hr ih =>
      have ⟨ih_st, ih_hist⟩ := ih (by omega)
      have hsent_r_empty : ∀ src dst : Fin n,
          (qbaTraceHonestCmd minLen m c S v_c P_c {d} adv r).sent src dst = ∅ := by
        intro src dst
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        rw [qbaTraceHonestCmd_succ_sent]
        by_cases hsd : src = d
        · subst hsd
          have hne_m : r' + 1 ≠ m := by omega
          simp [adv, ic1SplitAdv, hne_m]
        · simp only [mem_singleton, hsd, ↓reduceDIte]
          by_cases hsc : src = c
          · simp [hsc]
          · simp only [hsc, ↓reduceIte]
            exact (ih_st src hsc).2
      constructor
      · intro i hic
        rw [qbaTraceHonestCmd_succ_states]
        simp only [hic, ↓reduceIte, step3b_accepted, step3b_outbox]
        have hprev := (ih_st i hic).1
        have hinbox : (univ.biUnion (fun src =>
            (qbaTraceHonestCmd minLen m c S v_c P_c {d} adv r).sent src i)) = ∅ := by
          ext msg
          simp [hsent_r_empty]
        rw [hinbox, hprev]
        simp
      · intro h hhc hhd
        rw [qbaTraceHonestCmd_succ_faultyHistory]
        have hzero : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) = (⟨0, hr⟩ : Fin r).castSucc := rfl
        rw [hzero, Fin.snoc_castSucc]
        exact ih_hist h hhc hhd
  have hmid_m := hmid m hm le_rfl
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hm1 : m' + 1 = m := hm'.symm
  let targetLists : Finset (List (ZMod (w + 1))) :=
    (insert c helpers).image (fun h => restrictList (S h) P')
  let forgeMsg : QBAMsg len w := ⟨P', v', targetLists⟩
  have hsent_m_honest : ∀ src dst : Fin n, src ≠ d →
      (qbaTraceHonestCmd minLen m c S v_c P_c {d} adv m).sent src dst = ∅ := by
    intro src dst hsd
    rw [← hm1, qbaTraceHonestCmd_succ_sent]
    simp only [mem_singleton, hsd, ↓reduceDIte]
    by_cases hsc : src = c
    · simp [hsc]
    · simp only [hsc, ↓reduceIte]
      have hout := (hmid_m.1 src hsc).2
      rw [← hm1] at hout
      exact hout
  have hsent_m_d_other : ∀ dst : Fin n, dst ≠ victim →
      (qbaTraceHonestCmd minLen m c S v_c P_c {d} adv m).sent d dst = ∅ := by
    intro dst hdv
    rw [← hm1, qbaTraceHonestCmd_succ_sent]
    simp [adv, ic1SplitAdv, hdv]
  have hsent_m_d_victim :
      (qbaTraceHonestCmd minLen m c S v_c P_c {d} adv m).sent d victim = {forgeMsg} := by
    rw [← hm1, qbaTraceHonestCmd_succ_sent]
    simp only [mem_singleton_self, ↓reduceDIte]
    change (if m' + 1 = m ∧ victim = victim then _ else ∅) = {forgeMsg}
    simp only [hm1, and_self, ↓reduceIte, image_honestCmdMsg]
    congr 1
    refine QBAMsg.ext rfl rfl ?_
    simp only [forgeMsg, targetLists, image_insert]
    change insert (List.replicate P'.card v_c) _ =
      insert (restrictList (S c) P') (helpers.image fun h => restrictList (S h) P')
    rw [hrep]
    congr 1
    ext L
    simp only [mem_biUnion, mem_image]
    constructor
    · rintro ⟨h, hhH, msg', hmsg', L₀, hL₀, rfl⟩
      have hhc : h ≠ c := fun heq => hcH (heq ▸ hhH)
      have hhd : h ≠ d := fun heq => hdH (heq ▸ hhH)
      have hhist := hmid_m.2 h hhc hhd
      have hmsg'_eq : msg' = ⟨P_c, v_c, {restrictList (S h) P_c}⟩ := by
        have : msg' ∈ ({⟨P_c, v_c, {restrictList (S h) P_c}⟩} : Finset (QBAMsg len w)) := by
          rw [← hhist]
          convert hmsg'
        exact mem_singleton.mp this
      rw [hmsg'_eq] at hL₀
      have hL₀_eq : L₀ = restrictList (S h) P_c := mem_singleton.mp hL₀
      rw [hL₀_eq, sublistOnSubset_restrictList (S h) hP'sub]
      exact ⟨h, hhH, rfl⟩
    · rintro ⟨h, hhH, rfl⟩
      have hhc : h ≠ c := fun heq => hcH (heq ▸ hhH)
      have hhd : h ≠ d := fun heq => hdH (heq ▸ hhH)
      have hhist := hmid_m.2 h hhc hhd
      refine ⟨h, hhH, ⟨P_c, v_c, {restrictList (S h) P_c}⟩, ?_, restrictList (S h) P_c,
        mem_singleton_self _, sublistOnSubset_restrictList (S h) hP'sub⟩
      convert (hhist ▸ mem_singleton_self _)
  constructor
  · rw [qbaFinalHonestCmd_eq_accepted, qbaTraceHonestCmd_succ_states]
    simp only [hvc, ↓reduceIte, step3b_accepted]
    have hprev := (hmid_m.1 victim hvc).1
    have hinbox : (univ.biUnion (fun src =>
        (qbaTraceHonestCmd minLen m c S v_c P_c {d} adv m).sent src victim)) = {forgeMsg} := by
      ext msg
      simp only [mem_biUnion, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨src, hsrc⟩
        by_cases hsd : src = d
        · subst hsd
          rw [hsent_m_d_victim, mem_singleton] at hsrc
          exact hsrc
        · rw [hsent_m_honest src victim hsd] at hsrc
          exact absurd hsrc (notMem_empty _)
      · rintro rfl
        exact ⟨d, hsent_m_d_victim ▸ mem_singleton_self _⟩
    have hacc : acceptsStep3b minLen (m + 1) (S victim) {v_c} forgeMsg := by
      refine ⟨hP'card, ?_, by simp [forgeMsg, hvne], ?_⟩
      · have himg : insert (restrictList (S victim) P') targetLists =
            (insert victim (insert c helpers)).image (fun h => restrictList (S h) P') := by
          simp only [targetLists, image_insert]
        rw [show forgeMsg.positions = P' from rfl, show forgeMsg.value = v' from rfl,
          show forgeMsg.lists = targetLists from rfl, himg]
        refine property1_consistent hS hP'Q hP'd (insert victim (insert c helpers)) ?_
        simp [hvd.symm, hcd.symm, hdH]
      · have himg : insert (restrictList (S victim) P') targetLists =
            (insert victim (insert c helpers)).image (fun h => restrictList (S h) P') := by
          simp only [targetLists, image_insert]
        rw [show forgeMsg.positions = P' from rfl, show forgeMsg.lists = targetLists from rfl, himg,
          card_image_of_injective _ (restrictList_injective_of_isQCorrelated hS hP'Q hP'ne),
          card_insert_of_notMem (by simp [hvc, hvH]), card_insert_of_notMem hcH, hcard]
    rw [hinbox, hprev]
    ext x
    simp [hacc, forgeMsg, eq_comm]
  · intro j hjc hjd hjv
    rw [qbaFinalHonestCmd_eq_accepted, qbaTraceHonestCmd_succ_states]
    simp only [hjc, ↓reduceIte, step3b_accepted]
    have hprev := (hmid_m.1 j hjc).1
    have hinbox : (univ.biUnion (fun src =>
        (qbaTraceHonestCmd minLen m c S v_c P_c {d} adv m).sent src j)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro msg hmsg
      rw [mem_biUnion] at hmsg
      rcases hmsg with ⟨src, _, hsrc⟩
      by_cases hsd : src = d
      · subst hsd
        rw [hsent_m_d_other j hjv] at hsrc
        exact notMem_empty _ hsrc
      · rw [hsent_m_honest src j hsd] at hsrc
        exact notMem_empty _ hsrc
    rw [hinbox, hprev]
    simp

end DisproofIC1HonestCmd

/-! ### Disproof 3: Dishonest-Commander Round-2 Split Attack (`n ≥ 3, m = 1`) -/

section DisproofIC1DishonestCmd

/-- Strictly causal, non-rushing 1-party adversary `F = {c}` (only the commander is dishonest,
`m = 1`) breaking **IC1** at round `2 = m + 1` for any `n ≥ 3`:
- Step 2: `c` sends `(P₀, (v₀, ∅))` to all parties, where `P₀ = {k ∈ Q | L_c^k = v₀}`.
- Step 3(a): `c` stays silent (`∅`).
- Round `1`: `c` receives `L_victim^{P₀}` and `L_other^{P₀}` from honest parties `victim` and
  `other`, extracts `P' = {k ∈ P₀ | L_victim^k ≠ v₁ ∧ L_other^k ≠ v₁}` via `filterPosNe`, restricts
  `L_other^{P₀}` to `P'` via `sublistOnSubset`, and sends `(P', (v₁, {L_c^{P'}, L_other^{P'}}))`
  **only** to `victim` (delivered at round `2 = m + 1`). -/
def dishonestCmdSplitAdv {n len w : ℕ} (c victim other : Fin n)
    (v₀ v₁ : ZMod (w + 1)) : DishonestCmdAdv n len w {c} where
  sendCmd Q faultyLists _dst :=
    let P₀ := Q.filter (fun k => faultyLists ⟨c, mem_singleton_self c⟩ k = v₀)
    {⟨P₀, v₀, ∅⟩}
  sendInit _ _ _ _ := ∅
  sendRound r Q faultyLists history _ dst :=
    if r = 0 ∧ dst = victim then
      let P₀ := Q.filter (fun k => faultyLists ⟨c, mem_singleton_self c⟩ k = v₀)
      let round1 := history ⟨0, Nat.zero_lt_succ r⟩ ⟨c, mem_singleton_self c⟩
      (round1 victim).biUnion fun mv =>
        (round1 other).biUnion fun mo =>
          mv.lists.biUnion fun Lv =>
            mo.lists.image fun Lo =>
              let P' := filterPosNe P₀ Lv v₁ ∩ filterPosNe P₀ Lo v₁
              ⟨P', v₁, {List.replicate P'.card v₀, sublistOnSubset P₀ P' Lo}⟩
    else ∅

/-- **Disproof 3 (dishonest-commander IC1 refutation for `m = 1`, `n ≥ 3`, `w ≥ n`)**:
even when **only** the commander `c` is dishonest (`F = {c}`, `|F| = 1 = m`) and all other parties
are honest, for any `$Q$-correlated` `S`, distinct non-commanders `victim ≠ other`, distinct orders
`v₀ ≠ v₁`, `P₀ = {k ∈ Q | S c k = v₀}`, and `P' = {k ∈ P₀ | S victim k ≠ v₁ ∧ S other k ≠ v₁}`
with `minLen ≤ P'.card` (`minLen ≥ 1`), the strictly causal adversary `dishonestCmdSplitAdv`
forces `V_victim = {v₀, v₁}` while `V_other = {v₀}`, violating **IC1** for every singleton-
respecting decision rule (and for any `decide` with `decide {v₀, v₁} ≠ decide {v₀}`). -/
theorem qba_refute_ic1_dishonest_commander {n len w minLen : ℕ} (hmin : 1 ≤ minLen)
    {c victim other : Fin n} (hvc : victim ≠ c) (hoc : other ≠ c) (hvo : victim ≠ other)
    {Q : Finset (Fin len)} {S : Fin n → Fin len → ZMod (w + 1)} {v₀ v₁ : ZMod (w + 1)}
    (hS : IsQCorrelated S Q) (hvne : v₁ ≠ v₀)
    (hP'card : minLen ≤
      ((Q.filter (fun k => S c k = v₀)).filter
        (fun k => S victim k ≠ v₁ ∧ S other k ≠ v₁)).card) :
    let adv := dishonestCmdSplitAdv c victim other v₀ v₁
    qbaFinalDishonestCmd minLen 1 c Q S {c} adv victim = {v₀, v₁} ∧
    qbaFinalDishonestCmd minLen 1 c Q S {c} adv other = {v₀} := by
  intro adv
  let P₀ := Q.filter (fun k => S c k = v₀)
  let P' := P₀.filter (fun k => S victim k ≠ v₁ ∧ S other k ≠ v₁)
  have hP₀Q : P₀ ⊆ Q := filter_subset _ _
  have hP₀c : ∀ k ∈ P₀, S c k = v₀ := fun k hk => (mem_filter.mp hk).2
  have hP'sub : P' ⊆ P₀ := filter_subset _ _
  have hP'Q : P' ⊆ Q := hP'sub.trans hP₀Q
  have hP₀card : minLen ≤ P₀.card := hP'card.trans (card_le_card hP'sub)
  have hP'ne : P'.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hP'card)
  have hP'c : ∀ k ∈ P', S c k = v₀ := fun k hk => hP₀c k (hP'sub hk)
  have hrep : List.replicate P'.card v₀ = restrictList (S c) P' :=
    (restrictList_eq_replicate_of_const hP'c).symm
  have h0 : ∀ i : Fin n, i ≠ c →
      ((qbaTraceDishonestCmd minLen 1 c Q S {c} adv 0).states i).accepted = {v₀} ∧
      ((qbaTraceDishonestCmd minLen 1 c Q S {c} adv 0).states i).outbox =
        {⟨P₀, v₀, {restrictList (S i) P₀}⟩} := by
    intro i hic
    have hacc : acceptsStep3a minLen (S i) ⟨P₀, v₀, ∅⟩ := by
      refine ⟨hP₀card, ?_⟩
      have hprop := property1_consistent hS hP₀Q hP₀c {i} (by simpa using hic.symm)
      simpa [image_singleton] using hprop
    have hst : (qbaTraceDishonestCmd minLen 1 c Q S {c} adv 0).states i =
        step3a minLen (S i) {⟨P₀, v₀, ∅⟩} := by
      rw [qbaTraceDishonestCmd_zero_states]
      simp [hic, adv, dishonestCmdSplitAdv, P₀]
    rw [hst, step3a_accepted, step3a_outbox]
    constructor
    · simp only [filter_singleton, hacc, ↓reduceIte, image_singleton]
    · simp only [filter_singleton, hacc, ↓reduceIte, image_singleton]
      congr 1
  have h1_st : ∀ i : Fin n, i ≠ c →
      ((qbaTraceDishonestCmd minLen 1 c Q S {c} adv 1).states i).accepted = {v₀} ∧
      ((qbaTraceDishonestCmd minLen 1 c Q S {c} adv 1).states i).outbox = ∅ := by
    intro i hic
    rw [qbaTraceDishonestCmd_succ_states]
    simp only [hic, ↓reduceIte, step3b_accepted, step3b_outbox]
    have hprev := (h0 i hic).1
    have hfilt_empty :
        (univ.biUnion (fun src =>
          (qbaTraceDishonestCmd minLen 1 c Q S {c} adv 0).sent src i)).filter
            (acceptsStep3b minLen 1 (S i)
              ((qbaTraceDishonestCmd minLen 1 c Q S {c} adv 0).states i).accepted) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro msg hmsg
      rw [mem_filter, mem_biUnion] at hmsg
      rcases hmsg with ⟨⟨src, _, hsrc⟩, hacc⟩
      rw [qbaTraceDishonestCmd_zero_sent] at hsrc
      by_cases hsc : src = c
      · subst hsc
        simp [adv, dishonestCmdSplitAdv] at hsrc
      · simp only [mem_singleton, hsc, ↓reduceDIte, ↓reduceIte] at hsrc
        rw [(h0 src hsc).2, mem_singleton] at hsrc
        rw [hprev, hsrc] at hacc
        exact hacc.2.2.1 (mem_singleton_self v₀)
    rw [hfilt_empty, hprev]
    simp
  have h1_hist : ∀ h : Fin n, h ≠ c →
      (qbaTraceDishonestCmd minLen 1 c Q S {c} adv 1).faultyHistory
        ⟨0, Nat.zero_lt_one⟩ ⟨c, mem_singleton_self c⟩ h =
        {⟨P₀, v₀, {restrictList (S h) P₀}⟩} := by
    intro h hhc
    rw [qbaTraceDishonestCmd_succ_faultyHistory]
    simp only [Fin.snoc_zero]
    rw [qbaTraceDishonestCmd_zero_sent]
    simp only [mem_singleton, hhc, ↓reduceDIte, ↓reduceIte]
    exact (h0 h hhc).2
  have hP'_eq :
      filterPosNe P₀ (restrictList (S victim) P₀) v₁ ∩
        filterPosNe P₀ (restrictList (S other) P₀) v₁ = P' := by
    rw [filterPosNe_restrictList, filterPosNe_restrictList]
    ext k
    simp only [P', mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hk, hv⟩, ⟨_, ho⟩⟩
      exact ⟨hk, hv, ho⟩
    · rintro ⟨hk, hv, ho⟩
      exact ⟨⟨hk, hv⟩, ⟨hk, ho⟩⟩
  let forgeMsg : QBAMsg len w := ⟨P', v₁, {restrictList (S c) P', restrictList (S other) P'}⟩
  have hsent1_honest : ∀ src dst : Fin n, src ≠ c →
      (qbaTraceDishonestCmd minLen 1 c Q S {c} adv 1).sent src dst = ∅ := by
    intro src dst hsc
    rw [qbaTraceDishonestCmd_succ_sent]
    simp only [mem_singleton, hsc, ↓reduceDIte, ↓reduceIte]
    exact (h1_st src hsc).2
  have hsent1_c_other :
      (qbaTraceDishonestCmd minLen 1 c Q S {c} adv 1).sent c other = ∅ := by
    rw [qbaTraceDishonestCmd_succ_sent]
    simp [adv, dishonestCmdSplitAdv, hvo.symm]
  have hsent1_c_victim :
      (qbaTraceDishonestCmd minLen 1 c Q S {c} adv 1).sent c victim = {forgeMsg} := by
    rw [qbaTraceDishonestCmd_succ_sent]
    simp only [mem_singleton_self, ↓reduceDIte]
    change (if (0 : ℕ) = 0 ∧ victim = victim then _ else ∅) = {forgeMsg}
    simp only [and_self, ↓reduceIte]
    rw [h1_hist victim hvc, h1_hist other hoc]
    simp only [singleton_biUnion, image_singleton]
    change ({⟨filterPosNe P₀ (restrictList (S victim) P₀) v₁ ∩
        filterPosNe P₀ (restrictList (S other) P₀) v₁, v₁,
      {List.replicate (filterPosNe P₀ (restrictList (S victim) P₀) v₁ ∩
        filterPosNe P₀ (restrictList (S other) P₀) v₁).card v₀,
       sublistOnSubset P₀ (filterPosNe P₀ (restrictList (S victim) P₀) v₁ ∩
        filterPosNe P₀ (restrictList (S other) P₀) v₁) (restrictList (S other) P₀)}⟩} :
      Finset (QBAMsg len w)) = {forgeMsg}
    rw [hP'_eq, hrep, sublistOnSubset_restrictList (S other) hP'sub]
  constructor
  · rw [qbaFinalDishonestCmd_eq_accepted, qbaTraceDishonestCmd_succ_states]
    simp only [hvc, ↓reduceIte, step3b_accepted]
    have hprev := (h1_st victim hvc).1
    have hinbox : (univ.biUnion (fun src =>
        (qbaTraceDishonestCmd minLen 1 c Q S {c} adv 1).sent src victim)) = {forgeMsg} := by
      ext msg
      simp only [mem_biUnion, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨src, hsrc⟩
        by_cases hsc : src = c
        · subst hsc
          rw [hsent1_c_victim, mem_singleton] at hsrc
          exact hsrc
        · rw [hsent1_honest src victim hsc] at hsrc
          exact absurd hsrc (notMem_empty _)
      · rintro rfl
        exact ⟨c, hsent1_c_victim ▸ mem_singleton_self _⟩
    have hacc : acceptsStep3b minLen 2 (S victim) {v₀} forgeMsg := by
      refine ⟨hP'card, ?_, by simp [forgeMsg, hvne], ?_⟩
      · have himg : insert (restrictList (S victim) P')
            ({restrictList (S c) P', restrictList (S other) P'} : Finset (List (ZMod (w + 1)))) =
            ({victim, c, other} : Finset (Fin n)).image (fun h => restrictList (S h) P') := by
          simp only [image_insert, image_singleton]
        rw [show forgeMsg.positions = P' from rfl, show forgeMsg.value = v₁ from rfl,
          show forgeMsg.lists = {restrictList (S c) P', restrictList (S other) P'} from rfl, himg]
        refine ⟨?_, ?_, ?_⟩
        · intro L₁ h₁ L₂ h₂
          rcases mem_image.mp h₁ with ⟨j₁, _, rfl⟩
          rcases mem_image.mp h₂ with ⟨j₂, _, rfl⟩
          simp
        · intro L hL x hx
          rcases mem_image.mp hL with ⟨j, hj, rfl⟩
          rcases mem_restrictList_iff.mp hx with ⟨k, hk, rfl⟩
          have hk' := (mem_filter.mp hk).2
          simp only [mem_insert, mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · exact hk'.1
          · rw [hP'c k hk]; exact hvne.symm
          · exact hk'.2
        · intro L₁ h₁ L₂ h₂ hne k hk₁ hk₂
          rcases mem_image.mp h₁ with ⟨j₁, _, rfl⟩
          rcases mem_image.mp h₂ with ⟨j₂, _, rfl⟩
          have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
          rw [restrictList_getElem, restrictList_getElem]
          have hkt : k < (P'.sort (· ≤ ·)).length := by
            simpa only [restrictList_length, length_sort] using hk₁
          exact hS hjne _ (hP'Q (sort_getElem_mem P' k hkt))
      · have himg : insert (restrictList (S victim) P')
            ({restrictList (S c) P', restrictList (S other) P'} : Finset (List (ZMod (w + 1)))) =
            ({victim, c, other} : Finset (Fin n)).image (fun h => restrictList (S h) P') := by
          simp only [image_insert, image_singleton]
        rw [show forgeMsg.positions = P' from rfl,
          show forgeMsg.lists = {restrictList (S c) P', restrictList (S other) P'} from rfl, himg,
          card_image_of_injective _ (restrictList_injective_of_isQCorrelated hS hP'Q hP'ne),
          card_insert_of_notMem (by simp [hvc, hvo]), card_pair hoc.symm]
    rw [hinbox, hprev]
    ext x
    simp [hacc, forgeMsg, eq_comm]
  · rw [qbaFinalDishonestCmd_eq_accepted, qbaTraceDishonestCmd_succ_states]
    simp only [hoc, ↓reduceIte, step3b_accepted]
    have hprev := (h1_st other hoc).1
    have hinbox : (univ.biUnion (fun src =>
        (qbaTraceDishonestCmd minLen 1 c Q S {c} adv 1).sent src other)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro msg hmsg
      rw [mem_biUnion] at hmsg
      rcases hmsg with ⟨src, _, hsrc⟩
      by_cases hsc : src = c
      · subst hsc
        rw [hsent1_c_other] at hsrc
        exact notMem_empty _ hsrc
      · rw [hsent1_honest src other hsc] at hsrc
        exact notMem_empty _ hsrc
    rw [hinbox, hprev]
    simp

end DisproofIC1DishonestCmd

/-! ### Disproof 4: Probabilistic Refutation Under Figure 1's Quantum Distribution -/

section DisproofProbabilistic

/-- Elementary Chebyshev bound for i.i.d. finite-space Bernoulli indicators under a product
distribution `W f = ∏ t, wt (f t)`: whenever `K < len * q`, the lower-tail probability
`P(#{t | E (f t)} < K)` is at most `(len * q) / (len * q - K)^2`. -/
private theorem iid_indicator_chebyshev {β : Type*} [Fintype β] (wt : β → ℝ)
    (hwt_nonneg : ∀ b, 0 ≤ wt b) (hwt_sum : ∑ b : β, wt b = 1)
    (E : β → Prop) [DecidablePred E] (len K : ℕ) :
    let q : ℝ := ∑ b : β, if E b then wt b else 0
    (K : ℝ) < (len : ℝ) * q →
    ∑ f : Fin len → β,
      (if (univ.filter (fun t : Fin len => E (f t))).card < K
        then (∏ t : Fin len, wt (f t)) else 0) ≤
      ((len : ℝ) * q) / ((len : ℝ) * q - (K : ℝ)) ^ 2 := by
  classical
  intro q hKq
  let W : (Fin len → β) → ℝ := fun f => ∏ t : Fin len, wt (f t)
  have hW_nonneg : ∀ f, 0 ≤ W f := fun f => Finset.prod_nonneg fun t _ => hwt_nonneg (f t)
  have hW_sum_rest : ∀ t : Fin len,
      ∑ rest : {s : Fin len // s ≠ t} → β, ∏ s : {s : Fin len // s ≠ t}, wt (rest s) = 1 := by
    intro t
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => hwt_sum
  have hW_split : ∀ (t : Fin len) (b : β) (rest : {s : Fin len // s ≠ t} → β),
      W ((Equiv.piSplitAt t (fun _ : Fin len => β)).symm (b, rest)) =
        wt b * ∏ s : {s : Fin len // s ≠ t}, wt (rest s) := by
    intro t b rest
    dsimp only [W]
    rw [← Finset.mul_prod_erase univ
      (fun s : Fin len => wt ((Equiv.piSplitAt t (fun _ : Fin len => β)).symm (b, rest) s))
      (mem_univ t)]
    have h1 : (Equiv.piSplitAt t (fun _ : Fin len => β)).symm (b, rest) t = b := by simp
    rw [h1]
    congr 1
    refine Finset.prod_bij (fun s hs => ⟨s, (mem_erase.mp hs).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro s _; exact ⟨s.1, mem_erase.mpr ⟨s.2, mem_univ _⟩, rfl⟩
    · intro s hs
      have hst : s ≠ t := (mem_erase.mp hs).1
      simp [hst]
  let g : β → ℝ := fun b => (if E b then (1 : ℝ) else 0) - q
  have hg_mean : ∑ b : β, wt b * g b = 0 := by
    have h1 : ∑ b : β, wt b * g b =
        (∑ b : β, if E b then wt b else 0) - q * (∑ b : β, wt b) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : E b <;> simp [g, hb] <;> ring
    rw [h1, hwt_sum, mul_one, sub_self]
  have hg_var : ∑ b : β, wt b * (g b) ^ 2 ≤ q := by
    have h1 : ∑ b : β, wt b * (g b) ^ 2 =
        (1 - 2 * q) * (∑ b : β, if E b then wt b else 0) + q ^ 2 * (∑ b : β, wt b) := by
      calc
        ∑ b : β, wt b * (g b) ^ 2
          = ∑ b : β, ((1 - 2 * q) * (if E b then wt b else 0) + q ^ 2 * wt b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : E b <;> simp [g, hb] <;> ring
        _ = (∑ b : β, (1 - 2 * q) * (if E b then wt b else 0)) + ∑ b : β, q ^ 2 * wt b :=
            Finset.sum_add_distrib
        _ = (1 - 2 * q) * (∑ b : β, if E b then wt b else 0) + q ^ 2 * (∑ b : β, wt b) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [h1, hwt_sum, mul_one]
    have : (1 - 2 * q) * q + q ^ 2 = q - q ^ 2 := by ring
    rw [this]
    nlinarith
  have hcross : ∀ t₁ t₂ : Fin len, t₁ ≠ t₂ →
      ∑ f : Fin len → β, W f * (g (f t₁) * g (f t₂)) = 0 := by
    intro t₁ t₂ hne
    let e := (Equiv.piSplitAt t₁ (fun _ : Fin len => β)).symm
    rw [← Fintype.sum_equiv e (fun p => W (e p) * (g (e p t₁) * g (e p t₂)))
      (fun f => W f * (g (f t₁) * g (f t₂))) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (b : β) (rest : {s : Fin len // s ≠ t₁} → β),
        W (e (b, rest)) * (g (e (b, rest) t₁) * g (e (b, rest) t₂)) =
          (wt b * g b) * ((∏ s : {s : Fin len // s ≠ t₁}, wt (rest s)) *
            g (rest ⟨t₂, hne.symm⟩)) := by
      intro b rest
      have ht1 : e (b, rest) t₁ = b := by simp [e]
      have ht2 : e (b, rest) t₂ = rest ⟨t₂, hne.symm⟩ := by simp [e, hne.symm]
      rw [hW_split t₁ b rest, ht1, ht2]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, hg_mean, zero_mul]
  have hdiag : ∀ t : Fin len,
      ∑ f : Fin len → β, W f * (g (f t)) ^ 2 ≤ q := by
    intro t
    let e := (Equiv.piSplitAt t (fun _ : Fin len => β)).symm
    rw [← Fintype.sum_equiv e (fun p => W (e p) * (g (e p t)) ^ 2)
      (fun f => W f * (g (f t)) ^ 2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (b : β) (rest : {s : Fin len // s ≠ t} → β),
        W (e (b, rest)) * (g (e (b, rest) t)) ^ 2 =
          (wt b * (g b) ^ 2) * (∏ s : {s : Fin len // s ≠ t}, wt (rest s)) := by
      intro b rest
      have ht1 : e (b, rest) t = b := by simp [e]
      rw [hW_split t b rest, ht1]
      ring
    simp_rw [hsplit, ← Finset.mul_sum, hW_sum_rest t, mul_one]
    exact hg_var
  have hvar_total : ∑ f : Fin len → β, W f * (∑ t : Fin len, g (f t)) ^ 2 ≤ (len : ℝ) * q := by
    have hexpand : ∀ f : Fin len → β,
        W f * (∑ t : Fin len, g (f t)) ^ 2 =
          ∑ t₁ : Fin len, ∑ t₂ : Fin len, W f * (g (f t₁) * g (f t₂)) := by
      intro f
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ t₁ : Fin len,
        ∑ f : Fin len → β, ∑ t₂ : Fin len, W f * (g (f t₁) * g (f t₂)) =
          ∑ f : Fin len → β, W f * (g (f t₁)) ^ 2 := by
      intro t₁
      rw [Finset.sum_comm, Finset.sum_eq_single t₁]
      · refine Finset.sum_congr rfl fun f _ => by ring
      · intro t₂ _ hne
        exact hcross t₁ t₂ hne.symm
      · intro h
        exact absurd (mem_univ _) h
    simp_rw [hinner]
    calc
      ∑ t₁ : Fin len, ∑ f : Fin len → β, W f * (g (f t₁)) ^ 2
        ≤ ∑ _t₁ : Fin len, q := Finset.sum_le_sum fun t₁ _ => hdiag t₁
      _ = (len : ℝ) * q := by simp [Finset.sum_const]
  have hdiff_pos : 0 < (len : ℝ) * q - (K : ℝ) := sub_pos.mpr hKq
  have hmarkov :
      ((len : ℝ) * q - (K : ℝ)) ^ 2 *
        (∑ f : Fin len → β,
          if (univ.filter (fun t : Fin len => E (f t))).card < K then W f else 0) ≤
        ∑ f : Fin len → β, W f * (∑ t : Fin len, g (f t)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    by_cases hlt : (univ.filter (fun t : Fin len => E (f t))).card < K
    · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
      have hsum_g : ∑ t : Fin len, g (f t) =
          ((univ.filter (fun t : Fin len => E (f t))).card : ℝ) - (len : ℝ) * q := by
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_boole]
      have hcard_le : ((univ.filter (fun t : Fin len => E (f t))).card : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (le_of_lt hlt)
      have hsq : ((len : ℝ) * q - (K : ℝ)) ^ 2 ≤ (∑ t : Fin len, g (f t)) ^ 2 := by
        rw [hsum_g]
        nlinarith
      calc
        ((len : ℝ) * q - (K : ℝ)) ^ 2 * W f
          = W f * ((len : ℝ) * q - (K : ℝ)) ^ 2 := mul_comm _ _
        _ ≤ W f * (∑ t : Fin len, g (f t)) ^ 2 := mul_le_mul_of_nonneg_left hsq (hW_nonneg f)
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), mul_zero]
      exact mul_nonneg (hW_nonneg f) (sq_nonneg _)
  have hcombined : ((len : ℝ) * q - (K : ℝ)) ^ 2 *
      (∑ f : Fin len → β,
        if (univ.filter (fun t : Fin len => E (f t))).card < K then W f else 0) ≤
      (len : ℝ) * q := hmarkov.trans hvar_total
  exact (le_div_iff₀' (sq_pos_of_pos hdiff_pos)).mpr hcombined

/-- **Disproof 4 (probabilistic refutation of Theorem 1 under Figure 1's quantum distribution,
`main.tex:335-362`)**:
for every `m ≥ 1`, `n ≥ m + 3`, `w ≥ n`, minimum threshold `minLen ≥ 1`, correlation probability
`0 < p < 1`, singleton-respecting decision rule `decide : Finset (ZMod (w + 1)) → α` with injective
`embed : ZMod (w + 1) → α`, and every `ε > 0`, there exist an order `v₀`, a single faulty party
`d ≠ c` (`|F| = 1 ≤ m`), and a length `L₀` such that for **every** list length `len ≥ L₀`, under
the exact i.i.d. quantum distribution `fig1RandomPMF` of Figure 1, with probability strictly
greater than `1 - ε`:
1. the sampled lists `S` are `$Q$-correlated` with exact commander detection of `Q`,
2. the honest commander's correlated set `P_c = {t ∈ Q | S c t = v₀}` satisfies `minLen ≤ |P_c|`,
   and
3. the strictly causal 1-party adversary `F = {d}` simultaneously breaks **both IC1 (Agreement)
   and IC2 (Validity)** of `QBA(m)`. -/
theorem theorem1_refuted_probabilistic {n w m minLen : ℕ} {α : Type*}
    (hm : 1 ≤ m) (hn : m + 3 ≤ n) (hnw : n ≤ w) (hmin : 1 ≤ minLen)
    (p : NNReal) (hp0 : 0 < p) (hp1 : p < 1)
    (decide : Finset (ZMod (w + 1)) → α) (embed : ZMod (w + 1) → α)
    (hembed : Function.Injective embed) (hsingle : ∀ v, decide {v} = embed v)
    {ε : ℝ} (hε : 0 < ε) :
    let c : Fin n := ⟨0, by omega⟩
    let d : Fin n := ⟨1, by omega⟩
    ∃ (v₀ : ZMod (w + 1)) (L₀ : ℕ),
      c ∉ ({d} : Finset (Fin n)) ∧ ({d} : Finset (Fin n)).card ≤ m ∧
      ∀ len ≥ L₀,
        ∃ adv : HonestCmdAdv n len w {d},
          let μ := fig1RandomPMF (len := len) hnw c p hp1.le
          let attackSucceeds :
              (Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1))) → Prop := fun ω =>
            let Q := sampleQ ω
            let S := sampleLists ω
            let P_c := Q.filter (fun t => S c t = v₀)
            IsQCorrelated S Q ∧
            univ.filter (fun t : Fin len => S c t ≠ sampleCmdCheck ω t) = Q ∧
            minLen ≤ P_c.card ∧
            ¬ SatisfiesIC1 c {d} (qbaFinalHonestCmd minLen m c S v₀ P_c {d} adv) decide ∧
            ¬ SatisfiesIC2 c {d} v₀ (qbaFinalHonestCmd minLen m c S v₀ P_c {d} adv) decide embed
          1 - ε < (μ.toOuterMeasure {ω | attackSucceeds ω}).toReal := by
  classical
  intro c d
  let victim : Fin n := ⟨2, by omega⟩
  let helpers : Finset (Fin n) := univ.filter (fun x : Fin n => 3 ≤ x.val ∧ x.val < m + 3)
  have hcd : c ≠ d := fun h => by have := congrArg Fin.val h; simp [c, d] at this
  have hvc : victim ≠ c := fun h => by have := congrArg Fin.val h; simp [victim, c] at this
  have hvd : victim ≠ d := fun h => by have := congrArg Fin.val h; simp [victim, d] at this
  have hcH : c ∉ helpers := by simp [helpers, c]
  have hdH : d ∉ helpers := by simp [helpers, d]
  have hvH : victim ∉ helpers := by simp [helpers, victim]
  have hcardH : helpers.card = m := by
    have hbij : helpers = (Finset.range m).attach.image
        (fun x => (⟨x.1 + 3, by have := Finset.mem_range.mp x.2; omega⟩ : Fin n)) := by
      ext y
      simp only [helpers, mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨y.val - 3, Finset.mem_range.mpr (by omega)⟩, ?_⟩
        dsimp only
        omega
      · rintro ⟨⟨k, hk⟩, hEq⟩
        have hk' := Finset.mem_range.mp hk
        dsimp only at hEq
        omega
    rw [hbij, card_image_of_injective _ (fun a b h => Subtype.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), card_attach, card_range]
  obtain ⟨v₀, v₁, hvne, hdec_ne⟩ := exists_distinct_pair_decide_ne (by omega : 1 ≤ w)
    decide embed hembed
  let ν := fig1RandomPosPMF hnw c p hp1.le
  let wt : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)) → ℝ := fun res => (ν res).toReal
  let E : Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)) → Prop :=
    fun res => res.1 = true ∧ res.2.1 c = v₀ ∧ res.2.1 d = v₁
  have hν_ne_top : ∀ res, ν res ≠ ⊤ := fun res => PMF.apply_ne_top ν res
  have hwt_nonneg : ∀ res, 0 ≤ wt res := fun _ => ENNReal.toReal_nonneg
  have hwt_sum : ∑ res, wt res = 1 := by
    rw [← ENNReal.toReal_sum (fun res _ => hν_ne_top res)]
    have h1 : ∑ res, ν res = 1 := by simpa [tsum_fintype] using ν.tsum_coe
    rw [h1, ENNReal.toReal_one]
  let q : ℝ := ∑ res, if E res then wt res else 0
  have hq_eq : q = (p : ℝ) / (((w + 1) * w : ℕ) : ℝ) := by
    have hsum_enn := fig1RandomPosPMF_corr_pair_prob hnw c p hp1.le hcd hvne.symm
    have htoReal : q = (∑ res, if E res then ν res else 0).toReal := by
      rw [ENNReal.toReal_sum
        (fun res _ => by split_ifs <;> [exact hν_ne_top res; exact ENNReal.zero_ne_top])]
      refine Finset.sum_congr rfl fun res _ => ?_
      by_cases hE : E res <;> simp [wt, hE]
    rw [htoReal, hsum_enn, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv]
  have hq_pos : 0 < q := by
    rw [hq_eq]
    have hp_pos : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr hp0
    have hden_pos : (0 : ℝ) < (((w + 1) * w : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos w) (by omega)
    exact div_pos hp_pos hden_pos
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (max ((2 * (minLen : ℝ)) / q) (4 / (ε * q)))
  refine ⟨v₀, L₀, by simp [hcd], by simp [hm], fun len hlen => ?_⟩
  let adv := ic1SplitAdv (len := len) m d victim helpers v₁
  refine ⟨adv, ?_⟩
  intro μ attackSucceeds
  have hlen_real : (L₀ : ℝ) ≤ (len : ℝ) := by exact_mod_cast hlen
  have hlen_gt1 : (2 * (minLen : ℝ)) / q < (len : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hL₀ hlen_real)
  have hlen_gt2 : 4 / (ε * q) < (len : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hL₀ hlen_real)
  have hlen_q_ge : 2 * (minLen : ℝ) < (len : ℝ) * q := (div_lt_iff₀ hq_pos).mp hlen_gt1
  have hmin_pos : (0 : ℝ) < (minLen : ℝ) := by exact_mod_cast hmin
  have hlenq_pos : 0 < (len : ℝ) * q := by linarith
  have hKq : (minLen : ℝ) < (len : ℝ) * q := by linarith
  have htail_lt_eps : ((len : ℝ) * q) / ((len : ℝ) * q - (minLen : ℝ)) ^ 2 < ε := by
    have hhalf : (len : ℝ) * q / 2 ≤ (len : ℝ) * q - (minLen : ℝ) := by linarith
    have hhalf_pos : 0 < (len : ℝ) * q / 2 := by linarith
    have hsq_le : ((len : ℝ) * q / 2) ^ 2 ≤ ((len : ℝ) * q - (minLen : ℝ)) ^ 2 := by
      nlinarith
    have hbound1 : ((len : ℝ) * q) / ((len : ℝ) * q - (minLen : ℝ)) ^ 2 ≤
        ((len : ℝ) * q) / ((len : ℝ) * q / 2) ^ 2 :=
      div_le_div_of_nonneg_left hlenq_pos.le (sq_pos_of_pos hhalf_pos) hsq_le
    have hsimp : ((len : ℝ) * q) / ((len : ℝ) * q / 2) ^ 2 = 4 / ((len : ℝ) * q) := by
      have hne : (len : ℝ) * q ≠ 0 := hlenq_pos.ne'
      field_simp [hne]
      ring
    have h4 : 4 / ((len : ℝ) * q) < ε := by
      rw [div_lt_iff₀ hlenq_pos]
      have := (div_lt_iff₀ (mul_pos hε hq_pos)).mp hlen_gt2
      linarith
    exact lt_of_le_of_lt (hsimp ▸ hbound1) h4
  have hμ_toReal :
      ∀ ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
        (μ ω).toReal = ∏ t : Fin len, wt (ω t) := by
    intro ω
    rw [show μ ω = ∏ t : Fin len, ν (ω t) from fig1RandomPMF_apply hnw c p hp1.le ω,
      ENNReal.toReal_prod]
  have hμ_sum : ∑ ω, (μ ω).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun ω _ => PMF.apply_ne_top μ ω)]
    have h1 : ∑ ω, μ ω = 1 := by simpa [tsum_fintype] using μ.tsum_coe
    rw [h1, ENNReal.toReal_one]
  have hsuff : ∀ ω, ω ∈ μ.support →
      minLen ≤ (univ.filter (fun t : Fin len => E (ω t))).card → attackSucceeds ω := by
    intro ω hω hcardE
    have ⟨hcorr, hdet⟩ := fig1RandomPMF_support_sound hnw c p hp1.le hω
    let Q := sampleQ ω
    let S := sampleLists ω
    let P_c := Q.filter (fun t => S c t = v₀)
    have hP'_eq : P_c.filter (fun t => S d t = v₁) = univ.filter (fun t : Fin len => E (ω t)) := by
      ext t
      dsimp only [P_c, Q, S, E]
      rw [mem_filter, mem_filter, mem_filter, mem_sampleQ_iff]
      simp only [sampleLists_eval, mem_univ, true_and, and_assoc]
    have hP'card : minLen ≤ (P_c.filter (fun t => S d t = v₁)).card := by
      rw [hP'_eq]; exact hcardE
    have hPQ : P_c ⊆ Q := filter_subset _ _
    have hPcard : minLen ≤ P_c.card := hP'card.trans (card_le_card (filter_subset _ _))
    have hPc : ∀ k ∈ P_c, S c k = v₀ := fun k hk => (mem_filter.mp hk).2
    have ⟨hVvic, hVother⟩ := qba_refute_ic1_honest_commander hmin hm hcd hvc hvd hcardH
      hcH hdH hvH hcorr hPQ hPcard hPc hvne hP'card
    let j₀ : Fin n := ⟨3, by omega⟩
    have hj₀c : j₀ ≠ c := fun h => by have := congrArg Fin.val h; simp [j₀, c] at this
    have hj₀d : j₀ ≠ d := fun h => by have := congrArg Fin.val h; simp [j₀, d] at this
    have hj₀v : j₀ ≠ victim := fun h => by have := congrArg Fin.val h; simp [j₀, victim] at this
    have hVj₀ := hVother j₀ hj₀c hj₀d hj₀v
    refine ⟨hcorr, hdet, hPcard, ?_, ?_⟩
    · intro hic1
      have hEq := hic1 victim (by simp [hvd]) j₀ (by simp [hj₀d]) hvc hj₀c
      rw [hVvic, hVj₀, hsingle v₀] at hEq
      exact hdec_ne hEq
    · intro hic2
      have hEq := hic2 victim (by simp [hvd]) hvc
      rw [hVvic] at hEq
      exact hdec_ne hEq
  have hcompl_le :
      (∑ ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
          if ¬ attackSucceeds ω then (μ ω).toReal else 0) ≤
        ∑ ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
          if (univ.filter (fun t : Fin len => E (ω t))).card < minLen
            then (∏ t : Fin len, wt (ω t)) else 0 := by
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [hμ_toReal ω]
    by_cases hA : attackSucceeds ω
    · rw [ite_eq_right_iff.mpr (fun h => absurd hA h)]
      split_ifs
      · exact Finset.prod_nonneg fun t _ => hwt_nonneg (ω t)
      · exact le_rfl
    · rw [ite_eq_left_iff.mpr (fun h => absurd hA h)]
      by_cases hlt : (univ.filter (fun t : Fin len => E (ω t))).card < minLen
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
        have hnotmem : ω ∉ μ.support := fun hmem => hA (hsuff ω hmem (by omega))
        have hzero : μ ω = 0 := by simpa [PMF.mem_support_iff] using hnotmem
        rw [← hμ_toReal ω, hzero, ENNReal.toReal_zero]
  have hcheb := iid_indicator_chebyshev wt hwt_nonneg hwt_sum E len minLen hKq
  have hfail_lt :
      (∑ ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
        if ¬ attackSucceeds ω then (μ ω).toReal else 0) < ε :=
    lt_of_le_of_lt (hcompl_le.trans hcheb) htail_lt_eps
  have hsum_split :
      (∑ ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
          if attackSucceeds ω then (μ ω).toReal else 0) +
        (∑ ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
          if ¬ attackSucceeds ω then (μ ω).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hμ_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hA : attackSucceeds ω <;> simp [hA]
  have hmeas_eq :
      (μ.toOuterMeasure {ω | attackSucceeds ω}).toReal =
        ∑ ω : Fin len → Bool × ((Fin n → ZMod (w + 1)) × ZMod (w + 1)),
          if attackSucceeds ω then (μ ω).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun ω _ => by
        by_cases hA : attackSucceeds ω
        · simpa [Set.indicator, hA] using PMF.apply_ne_top μ ω
        · simp [Set.indicator, hA])]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hA : attackSucceeds ω <;> simp [Set.indicator, hA]
  rw [hmeas_eq]
  linarith

end DisproofProbabilistic

end Papers.arxiv_2112_09437
