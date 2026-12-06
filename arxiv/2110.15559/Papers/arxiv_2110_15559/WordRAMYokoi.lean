module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15559.WordRAMYokoiStep

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Yokoi Subroutine (`yokoiDAProg`, Section 3.1)

Assembles the full linear-time `yokoiDAProg` subroutine (`O(m + n + E)` instructions) from
`yokoiDAStep` (`WordRAMYokoiStep.lean`), proving its functional specification (`yokoiDAProg_spec`),
exact-basis Word-RAM realization (`yokoiDAProg_realizes`), and memory-safety history validity
(`validHistory_yokoiDAProg`).

## Main definitions

- `Papers.arxiv_2110_15559.yokoiDAProg`: linear-time `Memory.Prog ℕ` returning `1` iff
  `I \ B` admits an envy-free feasible matching, materializing one in `matchRes[0 .. m-1]`.

## Main results

- `Papers.arxiv_2110_15559.yokoiDAProg_spec`: soundness, completeness, memory preservation below
  `matchResBase`, and `O(m + n + E)` memory cost.
- `Papers.arxiv_2110_15559.yokoiDAProg_realizes`: exact-basis Word-RAM realization certificate.
- `Papers.arxiv_2110_15559.validHistory_yokoiDAProg`: memory-safety history validity.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] StateTransitionSpec.clientState
  runClient_read runClient_write runClient_allocDirty runClient_ite
  StateTransitionSpec.clientState_map

/-- Initialization loop step: set `ptr[h] := hospOff[h]` and push `h` if `lowers[h] > 0`. -/
@[expose] def yokoiInitHospStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((m, n), E), (h, sp)) => do
    let lo ← Memory.read (hospOffBase m n E + h)
    Memory.write (ptrBase m n E + h) lo
    let lh ← Memory.read (lowersBase + h)
    if 0 < lh then
      Memory.write (stackBase m n E + sp) h
      pure (h + 1, sp + 1)
    else
      pure (h + 1, sp)


/-- Linear-time Yokoi subroutine (`O(m + n + E)`): decides whether `I \ B` admits an envy-free
feasible matching (returning `1` and materializing one in `matchRes[0 .. m-1]`, or `0`). -/
@[expose] def yokoiDAProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let m := d.1.1
  let n := d.1.2
  let E := d.2
  hrlqFillRange ((matchResBase m n E, n), m)
  hrlqFillRange ((matchRankBase m n E, E + 1), m)
  hrlqFillRange ((heldBase m n E, 0), n)
  let init ← iterate yokoiInitHospStep ((m, n), E) n (0, 0)
  let res ← boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
    yokoiDAStep ((m, n), E) (E + 1) (init.2, 1)
  pure res.2



/-- Local rank-based `whileSafe` wrapper with implicit `Decidable` instance to avoid typeclass
search metavariables inside `realize`. -/
private theorem whileSafe_of_rank {α β : Type}
    {guard : α → β → Prop} {inst : ∀ d a, Decidable (guard d a)}
    {body : α × β → Memory.Prog β} {safe : ℕ → α × β → Memory.State → Prop}
    {w : ℕ} {d : α}
    (inv : β → Memory.State → Prop) (rank : β → Memory.State → ℕ)
    (h_zero : ∀ a s, inv a s → rank a s = 0 → ¬guard d a)
    (h_step : ∀ a s, inv a s → guard d a → 0 < rank a s →
      safe w (d, a) s ∧
      inv ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) ∧
      rank ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) < rank a s)
    {k : ℕ} {a : β} {s : Memory.State} (hinv : inv a s) (hrk : rank a s ≤ k) :
    @whileSafe α β guard inst body safe w d k a s := by
  induction k generalizing a s with
  | zero => exact h_zero a s hinv (by omega)
  | succ k ih =>
    by_cases hg : guard d a
    · have hpos : 0 < rank a s := Nat.pos_of_ne_zero (fun h0 ↦ h_zero a s hinv h0 hg)
      obtain ⟨hs, hinv', hlt⟩ := h_step a s hinv hg hpos
      simpa only [whileSafe, hg, ↓reduceIte] using ⟨hs, ih hinv' (by omega)⟩
    · simp [whileSafe, hg]

/-- Core 10-inequality linear layout chain for `WordRAMYokoi` proofs. -/
private structure HRLQYokoiOrder (m n E : ℕ) : Prop where
  pos_lo : 4 ≤ lowersBase
  lo_le : lowersBase + n ≤ hospOffBase m n E
  ho_le : hospOffBase m n E + n + 1 ≤ inputEnd m n E
  in_le : inputEnd m n E ≤ deletedBase m n E
  de_le : deletedBase m n E + E ≤ matchResBase m n E
  mr_eq : matchResBase m n E + m = matchRankBase m n E
  mk_eq : matchRankBase m n E + m = ptrBase m n E
  pt_eq : ptrBase m n E + n = heldBase m n E
  hd_eq : heldBase m n E + n = stackBase m n E
  st_le : stackBase m n E + n ≤ hrlqWorkspace m n E

private lemma hrlqYokoiOrder (m n E : ℕ) : HRLQYokoiOrder m n E := by
  obtain ⟨h_lo, h_ho, _, h_in, h_ie, h_de, h_ch, h_mr, h_mk, h_pt, h_hd, h_st, h_ws, _⟩ :=
    hrlqDALayout m n E
  exact ⟨le_rfl, by omega, by omega, by omega, by omega, rfl, rfl, rfl, rfl, by omega⟩

/-- Initialization invariant: after the three `hrlqFillRange` passes and the `yokoiInitHospStep`
loop, `DAStateInv` holds with `ok = 1`. -/
private theorem yokoiDA_init_inv {m n : ℕ} (I : HRLQInstance m n) (s : Memory.State)
    (hA : Annotated I s) :
    let E := I.edges.card
    let s1 := (Memory.spec 0).clientState s (hrlqFillRange ((matchResBase m n E, n), m))
    let s2 := (Memory.spec 0).clientState s1 (hrlqFillRange ((matchRankBase m n E, E + 1), m))
    let s3 := (Memory.spec 0).clientState s2 (hrlqFillRange ((heldBase m n E, 0), n))
    let initRes := (Memory.spec 0).clientResult s3 (iterate yokoiInitHospStep ((m, n), E) n (0, 0))
    let s4 := (Memory.spec 0).clientState s3 (iterate yokoiInitHospStep ((m, n), E) n (0, 0))
    DAStateInv I s initRes.2 1 s4 := by
  set E := I.edges.card
  obtain ⟨_, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, _⟩ := hrlqYokoiOrder m n E
  obtain ⟨hfr1, hf1, hp1⟩ := hrlqFillRange_spec (matchResBase m n E) n m s
  set s1 := (Memory.spec 0).clientState s (hrlqFillRange ((matchResBase m n E, n), m))
  obtain ⟨hfr2, hf2, hp2⟩ := hrlqFillRange_spec (matchRankBase m n E) (E + 1) m s1
  set s2 := (Memory.spec 0).clientState s1 (hrlqFillRange ((matchRankBase m n E, E + 1), m))
  obtain ⟨hfr3, hf3, hp3⟩ := hrlqFillRange_spec (heldBase m n E) 0 n s2
  set s3 := (Memory.spec 0).clientState s2 (hrlqFillRange ((heldBase m n E, 0), n))
  have hinit := iterate_invariant_of yokoiInitHospStep ((m, n), E)
    (fun rem (st : ℕ × ℕ) t ↦ st.1 + rem = n ∧ st.2 ≤ st.1 ∧ t.frontier = s.frontier ∧
      (∀ a < ptrBase m n E, t.mem a = s3.mem a) ∧
      (∀ h : Fin n, t.mem (heldBase m n E + h.1) = 0) ∧
      (∀ h : Fin n, h.1 < st.1 → t.mem (ptrBase m n E + h.1) = hospOffVal I h.1) ∧
      (∀ i < st.2, t.mem (stackBase m n E + i) < st.1) ∧
      (∀ i < st.2, ∀ j < st.2,
        t.mem (stackBase m n E + i) = t.mem (stackBase m n E + j) → i = j) ∧
      (∀ h : Fin n, h.1 < st.1 →
        ((∃ i < st.2, t.mem (stackBase m n E + i) = h.1) ↔ 0 < I.lower h)))
    (fun rem st t ⟨hsum, hsp_le, htfr, hpres, hheld, hptr, hst_lt, hst_inj, hst_iff⟩ ↦ by
      have hh : st.1 < n := by omega
      let hf : Fin n := ⟨st.1, hh⟩
      have hpres_in : ∀ a < inputEnd m n E, t.mem a = s.mem a := fun a ha ↦
        (hpres a (by omega)).trans ((hp3 a (Or.inl (by omega))).trans
          ((hp2 a (Or.inl (by omega))).trans (hp1 a (Or.inl (by omega)))))
      have hlo : t.mem (hospOffBase m n E + st.1) = hospOffVal I st.1 :=
        (hpres_in _ (by omega)).trans (hA.loaded.mem_hospOff st.1 (by omega))
      have hlh : t.mem (lowersBase + st.1) = I.lower hf :=
        (hpres_in _ (by omega)).trans (hA.loaded.mem_lowers hf)
      unfold yokoiInitHospStep
      simp only [client_simps, hlo,
        Function.update_of_ne (show lowersBase + st.1 ≠
          ptrBase m n E + st.1 by omega), hlh]
      by_cases hpos : 0 < I.lower hf
      · simp only [hpos, ↓reduceIte, client_simps]
        refine ⟨by omega, by omega, htfr, fun a ha ↦ ?_, fun h' ↦ ?_, fun h' hh' ↦ ?_,
          fun i hi ↦ ?_, fun i hi j hj hEq ↦ ?_, fun h' hh' ↦ ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hpres a ha
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hheld h'
        · rw [Function.update_of_ne (by omega)]
          by_cases hEq : h'.1 = st.1
          · rw [hEq, Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hptr h' (by omega)
        · by_cases hEq : i = st.2
          · subst hEq; simp
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            have := hst_lt i (by omega); omega
        · by_cases hi' : i = st.2 <;> by_cases hj' : j = st.2
          · omega
          · subst hi'
            rw [Function.update_self, Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)] at hEq
            have := hst_lt j (by omega); omega
          · subst hj'
            rw [Function.update_self, Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)] at hEq
            have := hst_lt i (by omega); omega
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at hEq
            exact hst_inj i (by omega) j (by omega) hEq
        · by_cases hEq : h' = hf
          · subst hEq
            simp only [hpos, iff_true]
            exact ⟨st.2, Nat.lt_succ_self _, by simp [hf]⟩
          · have hne' : h'.1 ≠ st.1 := fun heq ↦ hEq (Fin.ext heq)
            rw [← hst_iff h' (by omega)]
            constructor
            · rintro ⟨i, hi, hEq'⟩
              by_cases hi' : i = st.2
              · subst hi'; simp at hEq'; omega
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at hEq'
                exact ⟨i, by omega, hEq'⟩
            · rintro ⟨i, hi, hEq'⟩
              exact ⟨i, by omega, by
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hEq'⟩
      · simp only [hpos, ↓reduceIte, client_simps]
        refine ⟨by omega, by omega, htfr, fun a ha ↦ ?_, fun h' ↦ ?_, fun h' hh' ↦ ?_,
          fun i hi ↦ ?_, fun i hi j hj hEq ↦ ?_, fun h' hh' ↦ ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact hpres a ha
        · rw [Function.update_of_ne (by omega)]; exact hheld h'
        · by_cases hEq : h'.1 = st.1
          · rw [hEq, Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hptr h' (by omega)
        · rw [Function.update_of_ne (by omega)]; have := hst_lt i hi; omega
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at hEq
          exact hst_inj i hi j hj hEq
        · by_cases hEq : h' = hf
          · subst hEq
            simp only [hpos, iff_false, not_exists, not_and]
            intro i hi hEq'
            rw [Function.update_of_ne (by omega)] at hEq'
            have := hst_lt i hi; simp [hf] at hEq'; omega
          · have hne' : h'.1 ≠ st.1 := fun heq ↦ hEq (Fin.ext heq)
            rw [← hst_iff h' (by omega)]
            exact exists_congr fun i ↦ and_congr_right fun _ ↦ by
              rw [Function.update_of_ne (by omega)])
    (n := n) (a := (0, 0)) (s := s3)
    ⟨Nat.zero_add n, le_rfl, hfr3.trans (hfr2.trans hfr1), fun _ _ ↦ rfl,
     fun h ↦ hf3 h.1 h.2, fun _ h ↦ absurd h (Nat.not_lt_zero _),
     fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _),
     fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  set initRes := (Memory.spec 0).clientResult s3 (iterate yokoiInitHospStep ((m, n), E) n (0, 0))
  set s4 := (Memory.spec 0).clientState s3 (iterate yokoiInitHospStep ((m, n), E) n (0, 0))
  have hM4_none : ∀ r : Fin m, (extractMatching (m := m) (n := n) E s4).hospital r = none := by
    intro r
    rw [extractMatching_hospital]
    have hEq : s4.mem (matchResBase m n E + r.1) = n :=
      (hinit.2.2.2.1 _ (by omega)).trans ((hp3 _ (Or.inl (by omega))).trans
        ((hp2 _ (Or.inl (by omega))).trans (hf1 r.1 r.2)))
    simp [hEq]
  have hM4_res : ∀ h : Fin n, ((extractMatching (m := m) (n := n) E s4).residents h).card = 0 := by
    intro h
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rw [ManyToOneMatching.mem_residents, hM4_none r] at hr
    cases hr
  have hE_eq : E = I.edges.card := rfl
  change DAStateInv I s initRes.2 1 s4
  refine
    { pres_below := fun a ha ↦ ?_
      frontier_eq := hinit.2.2.1
      ok_le := le_rfl
      sp_le := by omega
      ptr_bounds := fun h ↦ by
        rw [← hE_eq, hinit.2.2.2.2.2.1 h (by omega)]
        exact ⟨le_rfl, by have := hospOffVal_succ I h; omega⟩
      matchRes_le := fun r ↦ by
        rw [← hE_eq, hinit.2.2.2.1 _ (by omega), hp3 _ (Or.inl (by omega)),
          hp2 _ (Or.inl (by omega)), hf1 r.1 r.2]
      matchRank_eq := fun r ↦ by
        rw [← hE_eq, hM4_none r, hinit.2.2.2.1 _ (by omega), hp3 _ (Or.inl (by omega)),
          hf2 r.1 r.2]
      held_eq := fun h ↦ by rw [← hE_eq, hM4_res h]; exact hinit.2.2.2.2.1 h
      hospInv :=
        { ir := fun r _ hMr ↦ by rw [← hE_eq, hM4_none r] at hMr; cases hMr
          cap := fun h ↦ by rw [← hE_eq, hM4_res h]; exact Nat.zero_le _
          ptr_le := fun h ↦ by
            rw [← hE_eq, hinit.2.2.2.2.2.1 h (by omega), Nat.sub_self]; exact Nat.zero_le _
          held_lt_ptr := fun _ r hMr ↦ by rw [← hE_eq, hM4_none r] at hMr; cases hMr
          proposed_le := fun h _ _ _ hrk ↦ by
            rw [← hE_eq, hinit.2.2.2.2.2.1 h (by omega), Nat.sub_self] at hrk; omega }
      stack_ok := fun _ ↦
        ⟨fun i hi ↦ by rw [← hE_eq]; have := hinit.2.2.2.2.2.2.1 i hi; omega,
         by rw [← hE_eq]; exact hinit.2.2.2.2.2.2.2.1,
         fun h ↦ by rw [← hE_eq, hM4_res h]; exact hinit.2.2.2.2.2.2.2.2 h (by omega)⟩
      abort_ok := fun h0 ↦ absurd h0 (by decide) }
  rw [← hE_eq] at ha
  exact (hinit.2.2.2.1 a (by omega)).trans ((hp3 a (Or.inl (by omega))).trans
    ((hp2 a (Or.inl (by omega))).trans (hp1 a (Or.inl (by omega)))))

/-- **Main Specification of `yokoiDAProg`**:
1. Returns `1` iff `I \ deletedEdgeSet I s` admits an envy-free feasible matching (else `0`).
2. When it returns `1`, `extractMatching E s'` is an envy-free feasible matching of
   `I \ deletedEdgeSet I s`.
3. Preserves all memory addresses below `matchResBase` and frontier `s.frontier`.
4. Runs in `memoryCost ≤ 2 * m + 5 * n + 19 * (E + 1)`. -/
theorem yokoiDAProg_spec {m n : ℕ} (I : HRLQInstance m n) (s : Memory.State)
    (hA : Annotated I s) :
    let E := I.edges.card
    let res := (Memory.spec 0).clientResult s (yokoiDAProg ((m, n), E))
    let s' := (Memory.spec 0).clientState s (yokoiDAProg ((m, n), E))
    res ≤ 1 ∧
    (res = 1 ↔ ∃ M, (I.deleteEdges (deletedEdgeSet I s)).IsFeasibleMatching M ∧
      (I.deleteEdges (deletedEdgeSet I s)).IsEnvyFree M) ∧
    (res = 1 → (I.deleteEdges (deletedEdgeSet I s)).IsFeasibleMatching (extractMatching E s') ∧
      (I.deleteEdges (deletedEdgeSet I s)).IsEnvyFree (extractMatching E s')) ∧
    s'.frontier = s.frontier ∧
    (∀ a < matchResBase m n E, s'.mem a = s.mem a) ∧
    memoryCost (yokoiDAProg ((m, n), E)) s ≤ 2 * m + 5 * n + 19 * (E + 1) := by
  set E := I.edges.card
  set s1 := (Memory.spec 0).clientState s (hrlqFillRange ((matchResBase m n E, n), m))
  set s2 := (Memory.spec 0).clientState s1 (hrlqFillRange ((matchRankBase m n E, E + 1), m))
  set s3 := (Memory.spec 0).clientState s2 (hrlqFillRange ((heldBase m n E, 0), n))
  set initRes := (Memory.spec 0).clientResult s3 (iterate yokoiInitHospStep ((m, n), E) n (0, 0))
  set s4 := (Memory.spec 0).clientState s3 (iterate yokoiInitHospStep ((m, n), E) n (0, 0))
  have hinv4 : DAStateInv I s initRes.2 1 s4 := yokoiDA_init_inv I s hA
  -- Step 3: Run `boundedWhile` for at most `E + 1` steps!
  have hwhile : ∀ rem sp ok (t : Memory.State),
      DAStateInv I s sp ok t →
      (if sp = 0 then 0 else daRemEdges I t + 1) ≤ rem →
      let p := boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
        yokoiDAStep ((m, n), E) rem (sp, ok)
      let res := (Memory.spec 0).clientResult t p
      let t' := (Memory.spec 0).clientState t p
      res.1 = 0 ∧ DAStateInv I s res.1 res.2 t' ∧ memoryCost p t ≤ 19 * rem := by
    intro rem
    induction rem with
    | zero =>
      intro sp ok t hIt hrank
      have hsp0 : sp = 0 := by split_ifs at hrank <;> omega
      simp only [boundedWhile, client_simps, hsp0, Nat.mul_zero]
      exact ⟨trivial, hsp0 ▸ hIt, le_rfl⟩
    | succ rem ih =>
      intro sp ok t hIt hrank
      by_cases hsp : 0 < sp
      · obtain ⟨hIt1, hdec⟩ := yokoiDAStep_spec I hA hIt hsp
        have hrec := ih _ _ _ hIt1 (by simp only [show sp ≠ 0 by omega, ↓reduceIte] at hrank; omega)
        simp only [boundedWhile, hsp, ↓reduceIte, client_simps]
        refine ⟨hrec.1, hrec.2.1, ?_⟩
        have hc1 := memoryCost_yokoiDAStep_le (((m, n), E), (sp, ok)) t
        have hc2 := hrec.2.2
        simp only [client_simps, Prod.mk.eta] at hc2
        dsimp only [E] at hc1 hc2 ⊢
        omega
      · have hsp0 : sp = 0 := by omega
        simp only [boundedWhile, hsp, ↓reduceIte, client_simps]
        exact ⟨hsp0, hIt, Nat.zero_le _⟩
  have hfinal := hwhile (E + 1) initRes.2 1 s4 hinv4 (by
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (daRemEdges_le I hinv4))
  -- Step 4: Bound initialization cost and assemble final postcondition!
  have hcost_init : memoryCost (iterate yokoiInitHospStep ((m, n), E) n (0, 0)) s3 ≤ 4 * n := by
    have := memoryCost_iterate_le_of yokoiInitHospStep 4 ((m, n), E)
      (fun _ t ↦ by
        unfold yokoiInitHospStep
        exact le_trans (memoryCost_bind_le (memoryCost_read _ t).le fun _ t1 ↦
          memoryCost_bind_le (memoryCost_write _ _ t1).le fun _ t2 ↦
            memoryCost_bind_le (memoryCost_read _ t2).le fun _ t3 ↦
              memoryCost_ite_le
                (memoryCost_bind_le (memoryCost_write _ _ t3).le fun _ t4 ↦
                  (memoryCost_pure _ t4).le)
                ((memoryCost_pure _ t3).le.trans (by decide))) (by decide))
      n (0, 0) s3
    omega
  have hcost_all : memoryCost (yokoiDAProg ((m, n), E)) s ≤ 2 * m + 5 * n + 19 * (E + 1) := by
    unfold yokoiDAProg
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_pure]
    have h1 := memoryCost_hrlqFillRange_le ((matchResBase m n E, n), m) s
    have h2 := memoryCost_hrlqFillRange_le ((matchRankBase m n E, E + 1), m) s1
    have h3 := memoryCost_hrlqFillRange_le ((heldBase m n E, 0), n) s2
    have h4 := hfinal.2.2
    dsimp only [s1, s2, s3, s4, initRes] at h1 h2 h3 hcost_init h4 ⊢
    omega
  set res := (Memory.spec 0).clientResult s (yokoiDAProg ((m, n), E))
  set s' := (Memory.spec 0).clientState s (yokoiDAProg ((m, n), E))
  have hres_eq : res = ((Memory.spec 0).clientResult s4
      (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
        yokoiDAStep ((m, n), E) (E + 1) (initRes.2, 1))).2 := by
    unfold res yokoiDAProg; simp only [client_simps, s1, s2, s3, s4, initRes]
  have hs'_eq : s' = (Memory.spec 0).clientState s4
      (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
        yokoiDAStep ((m, n), E) (E + 1) (initRes.2, 1)) := by
    unfold s' yokoiDAProg; simp only [client_simps, s1, s2, s3, s4, initRes]
  have hinv_fin : DAStateInv I s 0 res s' := by
    rw [hres_eq, hs'_eq]
    have h1 := hfinal.1
    simpa [h1] using hfinal.2.1
  have hok_succ : res = 1 →
      (I.deleteEdges (deletedEdgeSet I s)).IsFeasibleMatching (extractMatching E s') ∧
      (I.deleteEdges (deletedEdgeSet I s)).IsEnvyFree (extractMatching E s') := by
    intro h1
    have hfull : ∀ h : Fin n, ((extractMatching (m := m) (n := n) E s').residents h).card =
        I.lower h := by
      intro h
      have hnot_lt : ¬ ((extractMatching (m := m) (n := n) E s').residents h).card <
          I.lower h := by
        rw [← (hinv_fin.stack_ok h1).2.2 h]
        rintro ⟨i, hi, _⟩
        exact absurd hi (Nat.not_lt_zero _)
      have hle := hinv_fin.hospInv.cap h
      dsimp only [E] at hnot_lt ⊢
      omega
    exact HRLQInstance.HospDAInv.isFeasible_and_isEnvyFree_of_filled I hinv_fin.hospInv hfull
  refine ⟨hinv_fin.ok_le, ⟨fun h1 ↦ ⟨extractMatching E s', hok_succ h1⟩, fun hex ↦ ?_⟩,
    hok_succ, hinv_fin.frontier_eq, hinv_fin.pres_below, hcost_all⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hinv_fin.ok_le with h0 | h1
  · exfalso
    obtain ⟨_, h₀, hptr₀, hlt₀⟩ := hinv_fin.abort_ok h0
    have hptr_eq : s'.mem (ptrBase m n E + h₀.1) - hospOffVal I h₀.1 = (I.hospPref h₀).length := by
      rw [hptr₀]; have := hospOffVal_succ I h₀; omega
    exact HRLQInstance.HospDAInv.not_exists_envyFree_of_exhausted I hinv_fin.hospInv
      hptr_eq hlt₀ hex
  · exact h1

/-- Tail of `yokoiDAStep` accept branch (decrementing `oldH` and re-pushing if `ho = lo`). -/
private def yokoiDAAcceptOld : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((m, n), E), (oldH, sp2)) =>
    if oldH < n then do
      let ho ← Memory.read (heldBase m n E + oldH)
      let lo ← Memory.read (lowersBase + oldH)
      Memory.write (heldBase m n E + oldH) (ho - 1)
      if ho = lo then do
        Memory.write (stackBase m n E + sp2) oldH
        pure (sp2 + 1, 1)
      else
        pure (sp2, 1)
    else
      pure (sp2, 1)

/-- Accept branch of `yokoiDAStep`. -/
private def yokoiDAAccept : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((m, n), E), (sp1, h)), (r, rk)) => do
    let oldH ← Memory.read (matchResBase m n E + r)
    let hh ← Memory.read (heldBase m n E + h)
    let lh ← Memory.read (lowersBase + h)
    Memory.write (matchResBase m n E + r) h
    Memory.write (matchRankBase m n E + r) rk
    Memory.write (heldBase m n E + h) (hh + 1)
    let sp2 ←
      if hh + 1 < lh then do
        Memory.write (stackBase m n E + sp1) h
        pure (sp1 + 1)
      else
        pure sp1
    yokoiDAAcceptOld (((m, n), E), (oldH, sp2))

/-- Non-deleted edge proposal branch of `yokoiDAStep`. -/
private def yokoiDANonDel : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((((m, n), E), (sp1, h)), p) => do
    let r ← Memory.read (hospAdjBase m n E + p)
    let rk ← Memory.read (edgeResRankBase m n E + p)
    let curRk ← Memory.read (matchRankBase m n E + r)
    if rk < curRk then
      yokoiDAAccept ((((m, n), E), (sp1, h)), (r, rk))
    else
      Memory.write (stackBase m n E + sp1) h
      pure (sp1 + 1, 1)

/-- Non-exhausted edge branch of `yokoiDAStep`. -/
private def yokoiDANonEnd : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((((m, n), E), (sp1, h)), p) => do
    Memory.write (ptrBase m n E + h) (p + 1)
    let del ← Memory.read (deletedBase m n E + p)
    if 0 < del then
      Memory.write (stackBase m n E + sp1) h
      pure (sp1 + 1, 1)
    else
      yokoiDANonDel ((((m, n), E), (sp1, h)), p)

/-- Compositional form of `yokoiDAStep` definitionally equal to `yokoiDAStep`. -/
private def yokoiDAStepSplit : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((m, n), E), (sp, _)) => do
    let sp1 := sp - 1
    let h ← Memory.read (stackBase m n E + sp1)
    let p ← Memory.read (ptrBase m n E + h)
    let eEnd ← Memory.read (hospOffBase m n E + h + 1)
    if p = eEnd then
      pure (0, 0)
    else
      yokoiDANonEnd ((((m, n), E), (sp1, h)), p)

private theorem yokoiDAStep_eq_split : yokoiDAStep = yokoiDAStepSplit := by
  funext ⟨⟨⟨m, n⟩, E⟩, ⟨sp, ok⟩⟩; rfl

private theorem yokoiDAAcceptOld_realizes :
    Realizes .exact yokoiDAAcceptOld (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2
        let oldH := d.2.1; let sp2 := d.2.2
        Fits w (hrlqWorkspace m n E) ∧
        (oldH < n →
          0 < s.mem (heldBase m n E + oldH) ∧
          (s.mem (heldBase m n E + oldH) = s.mem (lowersBase + oldH) → sp2 < n)))
      (fun _ _ ↦ 0) := by
  unfold yokoiDAAcceptOld
  realize
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, ⟨oldH, sp2⟩⟩
    dsimp only at *
    obtain ⟨hw, hold⟩ := h
    obtain ⟨hO_pos, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
      hrlqYokoiOrder m n E
    first
    | exact hw.of_le (by omega)
    | exact (hold ‹oldH < n›).1

private theorem yokoiDAAccept_realizes :
    Realizes .exact yokoiDAAccept
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let m := d.1.1.1.1; let n := d.1.1.1.2; let E := d.1.1.2
        let sp1 := d.1.2.1; let h := d.1.2.2; let r := d.2.1
        Fits w (hrlqWorkspace m n E) ∧ h < n ∧ r < m ∧ sp1 < n ∧
        Fits w (s.mem (heldBase m n E + h) + 1) ∧
        let oldH := s.mem (matchResBase m n E + r)
        (oldH < n → 0 < s.mem (heldBase m n E + oldH)) ∧
        (oldH < n →
          s.mem (heldBase m n E + oldH) = s.mem (lowersBase + oldH) →
          (if s.mem (heldBase m n E + h) + 1 < s.mem (lowersBase + h) then sp1 + 1 else sp1) < n))
      (fun _ _ ↦ 0) := by
  unfold yokoiDAAccept
  realize [yokoiDAAcceptOld_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨m, n⟩, E⟩, ⟨sp1, hh⟩⟩, ⟨r, rk⟩⟩
    dsimp only at *
    obtain ⟨hw, hhh, hr, hsp1, hfit_hh, hold_pos, hold_sp⟩ := h
    obtain ⟨hO_pos, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
      hrlqYokoiOrder m n E
    try exact hw.of_le (by omega)
    try exact hfit_hh
    try omega
  · intro hold_lt
    by_cases hEq : s.mem (matchResBase m n E + r) = hh
    · rw [hEq, Function.update_of_ne (by omega), Function.update_self,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ⟨by omega, fun hEq' ↦ by omega⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      refine ⟨hold_pos hold_lt, fun hEq' ↦ ?_⟩
      have hsp := hold_sp hold_lt hEq'
      split_ifs at hsp; omega
  · intro hold_lt
    by_cases hEq : s.mem (matchResBase m n E + r) = hh
    · rw [hEq, Function.update_self]
      exact ⟨by omega, fun _ ↦ hsp1⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact ⟨hold_pos hold_lt, fun _ ↦ hsp1⟩

private lemma yokoi_edge_addrs_lt {m n E p : ℕ} (hp : p < E) :
    hospAdjBase m n E + p < inputEnd m n E ∧ edgeResRankBase m n E + p < deletedBase m n E := by
  obtain ⟨_, _, h_ha, h_in, _, h_de, _, _, _, _, _, _, _, _⟩ := hrlqDALayout m n E
  exact ⟨by omega, by omega⟩

private theorem yokoiDANonDel_realizes :
    Realizes .exact yokoiDANonDel
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let m := d.1.1.1.1; let n := d.1.1.1.2; let E := d.1.1.2
        let sp1 := d.1.2.1; let h := d.1.2.2; let p := d.2
        Fits w (hrlqWorkspace m n E) ∧ h < n ∧ sp1 < n ∧ p < E ∧
        let r := s.mem (hospAdjBase m n E + p)
        r < m ∧
        Fits w (s.mem (heldBase m n E + h) + 1) ∧
        let oldH := s.mem (matchResBase m n E + r)
        (oldH < n → 0 < s.mem (heldBase m n E + oldH)) ∧
        (oldH < n →
          s.mem (heldBase m n E + oldH) = s.mem (lowersBase + oldH) →
          (if s.mem (heldBase m n E + h) + 1 < s.mem (lowersBase + h) then sp1 + 1 else sp1) < n))
      (fun _ _ ↦ 0) := by
  unfold yokoiDANonDel
  realize [yokoiDAAccept_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨m, n⟩, E⟩, ⟨sp1, hh⟩⟩, p⟩
    dsimp only at *
    obtain ⟨hw, hhh, hsp1, hpE, hr, hfit_hh, hold_pos, hold_sp⟩ := h
    obtain ⟨hO_pos, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
      hrlqYokoiOrder m n E
    obtain ⟨hha_lt, herr_lt⟩ := yokoi_edge_addrs_lt (m := m) (n := n) hpE
    first
    | exact hw.of_le (by omega)
    | exact hhh
    | exact hsp1
    | exact hr
    | exact hfit_hh
    | exact hold_pos
    | exact hold_sp

private theorem yokoiDANonEnd_realizes :
    Realizes .exact yokoiDANonEnd
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let m := d.1.1.1.1; let n := d.1.1.1.2; let E := d.1.1.2
        let sp1 := d.1.2.1; let h := d.1.2.2; let p := d.2
        Fits w (hrlqWorkspace m n E) ∧ h < n ∧ sp1 < n ∧ p < E ∧
        let r := s.mem (hospAdjBase m n E + p)
        r < m ∧
        Fits w (s.mem (heldBase m n E + h) + 1) ∧
        let oldH := s.mem (matchResBase m n E + r)
        (oldH < n → 0 < s.mem (heldBase m n E + oldH)) ∧
        (oldH < n →
          s.mem (heldBase m n E + oldH) = s.mem (lowersBase + oldH) →
          (if s.mem (heldBase m n E + h) + 1 < s.mem (lowersBase + h) then sp1 + 1 else sp1) < n))
      (fun _ _ ↦ 0) := by
  unfold yokoiDANonEnd
  realize [yokoiDANonDel_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨m, n⟩, E⟩, ⟨sp1, hh⟩⟩, p⟩
    dsimp only at *
    obtain ⟨hw, hhh, hsp1, hpE, hr, hfit_hh, hold_pos, hold_sp⟩ := h
    obtain ⟨hO_pos, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
      hrlqYokoiOrder m n E
    have hha_lt : hospAdjBase m n E + p < inputEnd m n E :=
      (yokoi_edge_addrs_lt (m := m) (n := n) hpE).1
    have hha_eq : Function.update s.mem (ptrBase m n E + hh) (p + 1) (hospAdjBase m n E + p) =
        s.mem (hospAdjBase m n E + p) := Function.update_of_ne (by omega) _ _
    have hmr_eq : Function.update s.mem (ptrBase m n E + hh) (p + 1)
        (matchResBase m n E + s.mem (hospAdjBase m n E + p)) =
        s.mem (matchResBase m n E + s.mem (hospAdjBase m n E + p)) :=
      Function.update_of_ne (by omega) _ _
    first
    | exact hw.of_le (by omega)
    | omega
    | ( rw [Function.update_of_ne (by omega)]; exact hfit_hh )
    | ( intro hold_lt
        rw [hha_eq, hmr_eq] at hold_lt ⊢
        rw [Function.update_of_ne (by omega)]
        exact hold_pos hold_lt )
    | ( intro hold_lt hEq
        rw [hha_eq, hmr_eq] at hold_lt hEq
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at hEq
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hold_sp hold_lt hEq )

/-- Exact-basis Word-RAM realization certificate for `yokoiDAStep`. -/
theorem yokoiDAStep_realizes :
    Realizes .exact yokoiDAStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let sp := d.2.1
        Fits w (hrlqWorkspace m n E) ∧ 0 < sp ∧ sp ≤ n ∧
        let h := s.mem (stackBase m n E + (sp - 1))
        h < n ∧
        let p := s.mem (ptrBase m n E + h)
        let eEnd := s.mem (hospOffBase m n E + h + 1)
        p ≤ eEnd ∧ eEnd ≤ E ∧
        (p < eEnd →
          s.mem (hospAdjBase m n E + p) < m ∧
          let oldH := s.mem (matchResBase m n E + s.mem (hospAdjBase m n E + p))
          (oldH < n → 0 < s.mem (heldBase m n E + oldH)) ∧
          Fits w (s.mem (heldBase m n E + h) + 1) ∧
          (s.mem (heldBase m n E + h) + 1 < s.mem (lowersBase + h) → sp ≤ n) ∧
          (oldH < n →
            s.mem (heldBase m n E + oldH) = s.mem (lowersBase + oldH) →
              (if s.mem (heldBase m n E + h) + 1 < s.mem (lowersBase +
                h) then sp else sp - 1) < n)))
      (fun _ _ ↦ 0) := by
  rw [yokoiDAStep_eq_split]
  unfold yokoiDAStepSplit
  realize [yokoiDANonEnd_realizes]
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, ⟨sp, ok⟩⟩
    dsimp only at *
    obtain ⟨hw, hsp_pos, hsp_le, hh_lt, hp_le, heEnd_le, hrest⟩ := h
    obtain ⟨hO_pos, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
      hrlqYokoiOrder m n E
    try exact hw.of_le (by omega)
    try omega
  all_goals
    have hp_lt : s.mem (ptrBase m n E + s.mem (stackBase m n E + (sp - 1))) <
        s.mem (hospOffBase m n E + s.mem (stackBase m n E + (sp - 1)) + 1) := by omega
    obtain ⟨hr_lt, hold_pos, hhh_fit, _, hsp2_lt⟩ := hrest hp_lt
    first
    | exact hhh_fit
    | ( intro hold_lt hEq
        have := hsp2_lt hold_lt hEq
        split_ifs at this ⊢ <;> omega )

private theorem validHistory_yokoiDAAcceptOld {m n E w oldH sp2 : ℕ} {t : Memory.State}
    (hw_ws : Fits w (hrlqWorkspace m n E)) (hfr : hrlqWorkspace m n E ≤ t.frontier)
    (hwf : Memory.WellFormed w t)
    (hsp2 : oldH < n → t.mem (heldBase m n E + oldH) = t.mem (lowersBase + oldH) → sp2 < n) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (yokoiDAAcceptOld (((m, n), E), (oldH, sp2)))) := by
  obtain ⟨_, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
    hrlqYokoiOrder m n E
  unfold yokoiDAAcceptOld
  dsimp only
  split_ifs with hold_lt
  · refine validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega)
        (validHistory_write_bind (by omega) ((hwf.2 _).of_le (Nat.sub_le _ _)) ?_))
    split_ifs with hho
    · have hsp2_lt : sp2 < n := hsp2 hold_lt hho
      exact validHistory_write_bind (by dsimp only; omega) (hw_ws.of_le (by omega))
        (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_yokoiDAAccept {m n E w sp1 hh r rk : ℕ} {t : Memory.State}
    (hw_ws : Fits w (hrlqWorkspace m n E)) (hfr : hrlqWorkspace m n E ≤ t.frontier)
    (hwf : Memory.WellFormed w t)
    (hhh : hh < n) (hr : r < m) (hsp1 : sp1 < n)
    (hfit_rk : Fits w rk) (hfit_hh : Fits w (t.mem (heldBase m n E + hh) + 1))
    (hneq : t.mem (matchResBase m n E + r) ≠ hh)
    (hsp2 : t.mem (matchResBase m n E + r) < n →
      t.mem (heldBase m n E + t.mem (matchResBase m n E + r)) =
        t.mem (lowersBase + t.mem (matchResBase m n E + r)) →
      (if t.mem (heldBase m n E + hh) + 1 < t.mem (lowersBase + hh) then sp1 + 1 else sp1) < n) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (yokoiDAAccept ((((m, n), E), (sp1, hh)), (r, rk)))) := by
  obtain ⟨_, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
    hrlqYokoiOrder m n E
  have hwf_upd : ∀ {u : Memory.State} {a v : ℕ}, Memory.WellFormed w u → Fits w v →
      Memory.WellFormed w { u with mem := Function.update u.mem a v } :=
    fun {_ a _} hu hv ↦ ⟨hu.1, fun x ↦ by
      dsimp only
      by_cases hx : x = a
      · subst hx; simpa using hv
      · rw [Function.update_of_ne hx]; exact hu.2 x⟩
  unfold yokoiDAAccept
  refine validHistory_read_bind (by omega)
    (validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega)
        (validHistory_write_bind (by omega) (hw_ws.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) hfit_rk
            (validHistory_write_bind (by dsimp only; omega) hfit_hh ?_)))))
  set u3 : Memory.State :=
    { mem := Function.update
        (Function.update
          (Function.update t.mem (matchResBase m n E + r) hh)
          (matchRankBase m n E + r) rk)
        (heldBase m n E + hh) (t.mem (heldBase m n E + hh) + 1)
      frontier := t.frontier }
  have hwf3 : Memory.WellFormed w u3 :=
    hwf_upd (hwf_upd (hwf_upd hwf (hw_ws.of_le (by omega))) hfit_rk) hfit_hh
  have hpres_u3 : ∀ {a : ℕ}, a ≠ matchResBase m n E + r → a ≠ matchRankBase m n E + r →
      a ≠ heldBase m n E + hh → u3.mem a = t.mem a := fun h1 h2 h3 ↦ by
    dsimp only [u3]
    rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  split_ifs with hlt
  · refine validHistory_write_bind (by dsimp only [u3]; omega) (hw_ws.of_le (by omega))
      (validHistory_bind_step (validHistory_pure _ _ _) ?_)
    dsimp only [client_simps]
    refine validHistory_yokoiDAAcceptOld hw_ws (by dsimp only [u3]; exact hfr)
      (hwf_upd hwf3 (hw_ws.of_le (by omega))) fun hold_lt hho ↦ ?_
    dsimp only at hho
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hpres_u3 (by omega) (by omega) (by omega),
      hpres_u3 (by omega) (by omega) (by omega)] at hho
    have hsp' := hsp2 hold_lt hho
    simpa only [hlt, ↓reduceIte] using hsp'
  · refine validHistory_yokoiDAAcceptOld hw_ws (by dsimp only [u3]; exact hfr) hwf3
      fun hold_lt hho ↦ ?_
    rw [hpres_u3 (by omega) (by omega) (by omega),
      hpres_u3 (by omega) (by omega) (by omega)] at hho
    have hsp' := hsp2 hold_lt hho
    simpa only [hlt, ↓reduceIte] using hsp'

private theorem validHistory_yokoiDANonDel {m n E w sp1 hh p : ℕ} {t : Memory.State}
    (hw_ws : Fits w (hrlqWorkspace m n E)) (hfr : hrlqWorkspace m n E ≤ t.frontier)
    (hwf : Memory.WellFormed w t)
    (hhh : hh < n) (hsp1 : sp1 < n) (hp : p < E)
    (hr : t.mem (hospAdjBase m n E + p) < m)
    (hfit_hh : Fits w (t.mem (heldBase m n E + hh) + 1))
    (hneq : t.mem (edgeResRankBase m n E + p) <
      t.mem (matchRankBase m n E + t.mem (hospAdjBase m n E + p)) →
      t.mem (matchResBase m n E + t.mem (hospAdjBase m n E + p)) ≠ hh)
    (hsp2 : t.mem (matchResBase m n E + t.mem (hospAdjBase m n E + p)) < n →
      t.mem (heldBase m n E + t.mem (matchResBase m n E + t.mem (hospAdjBase m n E + p))) =
        t.mem (lowersBase + t.mem (matchResBase m n E + t.mem (hospAdjBase m n E + p))) →
      (if t.mem (heldBase m n E + hh) + 1 < t.mem (lowersBase + hh) then sp1 + 1 else sp1) < n) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (yokoiDANonDel ((((m, n), E), (sp1, hh)), p))) := by
  obtain ⟨_, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
    hrlqYokoiOrder m n E
  obtain ⟨hha_lt, herr_lt⟩ := yokoi_edge_addrs_lt (m := m) (n := n) hp
  unfold yokoiDANonDel
  refine validHistory_read_bind (by omega)
    (validHistory_read_bind (by omega)
      (validHistory_read_bind (by omega) ?_))
  split_ifs with hrk
  · exact validHistory_yokoiDAAccept hw_ws hfr hwf hhh hr hsp1 (hwf.2 _) hfit_hh (hneq hrk) hsp2
  · exact validHistory_write_bind (by omega) (hw_ws.of_le (by omega)) (validHistory_pure _ _ _)

private theorem validHistory_yokoiDANonEnd {m n E w sp1 hh p : ℕ} {t : Memory.State}
    (hw_ws : Fits w (hrlqWorkspace m n E)) (hfr : hrlqWorkspace m n E ≤ t.frontier)
    (hwf : Memory.WellFormed w t)
    (hhh : hh < n) (hsp1 : sp1 < n) (hp : p < E)
    (hr : t.mem (hospAdjBase m n E + p) < m)
    (hfit_hh : Fits w (t.mem (heldBase m n E + hh) + 1))
    (hneq : t.mem (edgeResRankBase m n E + p) <
      t.mem (matchRankBase m n E + t.mem (hospAdjBase m n E + p)) →
      t.mem (matchResBase m n E + t.mem (hospAdjBase m n E + p)) ≠ hh)
    (hsp2 : t.mem (matchResBase m n E + t.mem (hospAdjBase m n E + p)) < n →
      t.mem (heldBase m n E + t.mem (matchResBase m n E + t.mem (hospAdjBase m n E + p))) =
        t.mem (lowersBase + t.mem (matchResBase m n E + t.mem (hospAdjBase m n E + p))) →
      (if t.mem (heldBase m n E + hh) + 1 < t.mem (lowersBase + hh) then sp1 + 1 else sp1) < n) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (yokoiDANonEnd ((((m, n), E), (sp1, hh)), p))) := by
  obtain ⟨_, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
    hrlqYokoiOrder m n E
  obtain ⟨hha_lt, herr_lt⟩ := yokoi_edge_addrs_lt (m := m) (n := n) hp
  have hwf1 : Memory.WellFormed w
      { t with mem := Function.update t.mem (ptrBase m n E + hh) (p + 1) } :=
    ⟨hwf.1, fun x ↦ by
      dsimp only
      by_cases hx : x = ptrBase m n E + hh
      · subst hx; simpa using hw_ws.of_le (by omega)
      · rw [Function.update_of_ne hx]; exact hwf.2 x⟩
  unfold yokoiDANonEnd
  refine validHistory_write_bind (by omega) (hw_ws.of_le (by omega))
    (validHistory_read_bind (by dsimp only; omega) ?_)
  split_ifs
  · exact validHistory_write_bind (by dsimp only; omega) (hw_ws.of_le (by omega))
      (validHistory_pure _ _ _)
  · have hha_eq : Function.update t.mem (ptrBase m n E + hh) (p + 1) (hospAdjBase m n E + p) =
        t.mem (hospAdjBase m n E + p) := Function.update_of_ne (by omega) _ _
    have hmr_eq : Function.update t.mem (ptrBase m n E + hh) (p + 1)
        (matchResBase m n E + t.mem (hospAdjBase m n E + p)) =
        t.mem (matchResBase m n E + t.mem (hospAdjBase m n E + p)) :=
      Function.update_of_ne (by omega) _ _
    refine validHistory_yokoiDANonDel hw_ws (by dsimp only; exact hfr) hwf1 hhh hsp1 hp ?_ ?_ ?_ ?_
    · dsimp only; rw [hha_eq]; exact hr
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact hfit_hh
    · intro hrk
      dsimp only at hrk ⊢
      rw [hha_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at hrk
      rw [hha_eq, hmr_eq]
      exact hneq hrk
    · intro hold_lt hho
      dsimp only at hold_lt hho ⊢
      rw [hha_eq, hmr_eq] at hold_lt hho
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at hho
      have hhd_eq : Function.update t.mem (ptrBase m n E + hh) (p + 1) (heldBase m n E + hh) =
          t.mem (heldBase m n E + hh) := Function.update_of_ne (by omega) _ _
      have hlo_eq : Function.update t.mem (ptrBase m n E + hh) (p + 1) (lowersBase + hh) =
          t.mem (lowersBase + hh) := Function.update_of_ne (by omega) _ _
      simp only [hhd_eq, hlo_eq]
      exact hsp2 hold_lt hho

/-- Memory-safety history validity and `SpecWF` preservation for a single `yokoiDAStep`. -/
theorem validHistory_yokoiDAStep {m n w sp ok : ℕ} (I : HRLQInstance m n)
    {s t : Memory.State} (hw : Fits w (hrlqWordBound I)) (hA : Annotated I s)
    (hfr0 : hrlqWorkspace m n I.edges.card ≤ s.frontier)
    (hIt : DAStateInv I s sp ok t) (hsp : 0 < sp) (hwf : Memory.WellFormed w t) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (yokoiDAStep (((m, n), I.edges.card), (sp, ok)))) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState t
      (yokoiDAStep (((m, n), I.edges.card), (sp, ok)))) := by
  obtain ⟨_, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
    hrlqYokoiOrder m n I.edges.card
  have hw_ws : Fits w (hrlqWorkspace m n I.edges.card) := hw.of_le (Nat.le_max_left _ _)
  have hfr_t : hrlqWorkspace m n I.edges.card ≤ t.frontier := hIt.frontier_eq ▸ hfr0
  have hok1 : ok = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hIt.ok_le with h0 | h1
    · exfalso; have := (hIt.abort_ok h0).1; omega
    · exact h1
  obtain ⟨hst_lt, hst_inj, hst_iff⟩ := hIt.stack_ok hok1
  have hsp_le := hIt.sp_le
  have hh_lt : t.mem (stackBase m n I.edges.card + (sp - 1)) < n := hst_lt (sp - 1) (by omega)
  let h : Fin n := ⟨t.mem (stackBase m n I.edges.card + (sp - 1)), hh_lt⟩
  have hp_b := hIt.ptr_bounds h
  have hL_t : InputLoaded I t := hA.loaded.of_agree_lt fun a ha ↦ hIt.pres_below a (by omega)
  have heEnd : t.mem (hospOffBase m n I.edges.card + h.1 + 1) = hospOffVal I (h.1 + 1) := by
    simpa [Nat.add_assoc] using hL_t.mem_hospOff (h.1 + 1) (Nat.add_one_le_iff.2 h.2)
  have heEnd_le : hospOffVal I (h.1 + 1) ≤ I.edges.card := by
    have := hospOffVal_mono I (Nat.add_one_le_iff.2 h.2) le_rfl
    rwa [hospOffVal_last] at this
  have hvh_only : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (yokoiDAStep (((m, n), I.edges.card), (sp, ok)))) := by
    rw [yokoiDAStep_eq_split]
    unfold yokoiDAStepSplit
    have hh_val : t.mem (stackBase m n I.edges.card + (sp - 1)) = h.1 := rfl
    refine validHistory_read_bind (by omega) ?_
    rw [hh_val]
    refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
    rw [heEnd]
    split_ifs with hp_eq
    · exact validHistory_pure _ _ _
    · have hp_lt : t.mem (ptrBase m n I.edges.card + h.1) < hospOffVal I (h.1 + 1) :=
        lt_of_le_of_ne hp_b.2 hp_eq
      have hj : t.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1 <
          (I.hospPref h).length := by
        have := hospOffVal_succ I h; omega
      have hp_sum : hospOffVal I h.1 +
          (t.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1) =
          t.mem (ptrBase m n I.edges.card + h.1) := by omega
      have hr_val : t.mem (hospAdjBase m n I.edges.card +
          t.mem (ptrBase m n I.edges.card + h.1)) =
          ((I.hospPref h)[t.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1]'hj).1 := by
        have hma := hL_t.mem_hospAdj h
          (t.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1) hj
        rwa [Nat.add_assoc, hp_sum] at hma
      let r : Fin m :=
        (I.hospPref h)[t.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1]'hj
      have hhh_le : t.mem (heldBase m n I.edges.card + h.1) ≤ m := by
        rw [hIt.held_eq h]; exact (Finset.card_le_univ _).trans (by simp)
      refine validHistory_yokoiDANonEnd hw_ws hfr_t hwf h.2 (by omega) (by omega)
        (by rw [hr_val]; exact r.2) (hw_ws.of_le (by omega)) (fun hrk hEq ↦ ?_)
        (fun hold_lt hho ↦ ?_)
      · have hr_def : ((I.hospPref h)[t.mem (ptrBase m n I.edges.card + h.1) -
            hospOffVal I h.1]'hj).1 = r.1 := rfl
        rw [hr_val, hr_def] at hrk hEq
        have herr_lt : edgeResRankBase m n I.edges.card +
            t.mem (ptrBase m n I.edges.card + h.1) < deletedBase m n I.edges.card := by
          have := (hrlqDALayout m n I.edges.card).deleted_eq; omega
        have hrk_val : t.mem (edgeResRankBase m n I.edges.card +
            t.mem (ptrBase m n I.edges.card + h.1)) = I.resRank r (some h) := by
          rw [hIt.pres_below _ (by omega)]
          have her := hA.edge_resRank h
            (t.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1) hj
          rwa [hp_sum] at her
        have hMr : (extractMatching (m := m) (n := n) I.edges.card t).hospital r = some h := by
          rw [extractMatching_hospital]; simp [hEq, h.2]
        have hmk := hIt.matchRank_eq r
        rw [hMr] at hmk
        dsimp only at hmk
        omega
      · rw [hr_val] at hold_lt hho
        let oldHf : Fin n := ⟨t.mem (matchResBase m n I.edges.card + r.1), hold_lt⟩
        rw [hIt.held_eq oldHf, hL_t.mem_lowers oldHf] at hho
        have hnot_st : ∀ i < sp, t.mem (stackBase m n I.edges.card + i) ≠ oldHf.1 := by
          intro i hi hEq
          have hdef := (hst_iff oldHf).1 ⟨i, hi, hEq⟩
          omega
        have hsp_lt_n : sp < n := by
          let f : Fin sp → Fin n := fun i ↦
            ⟨t.mem (stackBase m n I.edges.card + i.1), hst_lt i.1 i.2⟩
          have hf_inj : Function.Injective f := fun i j hEq ↦
            Fin.ext (hst_inj i.1 i.2 j.1 j.2 (congrArg Fin.val hEq))
          have hsub : Finset.univ.image f ⊆ Finset.univ.erase oldHf := by
            intro x hx
            rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
            exact Finset.mem_erase.2
              ⟨fun hEq ↦ hnot_st i.1 i.2 (congrArg Fin.val hEq), Finset.mem_univ _⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin] at hle
          omega
        split_ifs <;> omega
  exact ⟨hvh_only, wellFormed_clientState hwf hvh_only⟩

private theorem yokoiInitHospStep_realizes :
    Realizes .exact yokoiInitHospStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let h := d.2.1; let sp := d.2.2
        Fits w (hrlqWorkspace m n E) ∧ h < n ∧ sp ≤ h)
      (fun _ _ ↦ 0) := by
  unfold yokoiInitHospStep
  realize
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, ⟨h', sp⟩⟩
    dsimp only at *
    obtain ⟨hw, hh, hsp⟩ := h
    obtain ⟨hO_pos, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
      hrlqYokoiOrder m n E
    first | omega | exact hw.of_le (by omega)

/-- Exact-basis Word-RAM realization certificate for `yokoiDAProg` (parameterized by an annotated
loaded HRLQ instance). -/
theorem yokoiDAProg_realizes :
    Realizes .exact yokoiDAProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        ∃ (I : HRLQInstance d.1.1 d.1.2), I.edges.card = d.2 ∧
          Fits w (hrlqWordBound I) ∧ Annotated I s)
      (fun _ _ ↦ 0) := by
  unfold yokoiDAProg
  realize [hrlqFillRange_realizes, yokoiInitHospStep_realizes, yokoiDAStep_realizes]
  all_goals
    rcases d with ⟨⟨m, n⟩, E⟩
    dsimp only at *
    rcases h with ⟨I, hE, hw, hA⟩
    subst hE
    have hw_ws : Fits w (hrlqWorkspace m n I.edges.card) := hw.of_le (Nat.le_max_left _ _)
    obtain ⟨hO_pos, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ :=
      hrlqYokoiOrder m n I.edges.card
    have hch_eq : choiceBase m n I.edges.card + I.edges.card = matchResBase m n I.edges.card := rfl
    try exact hw_ws.of_le (by omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ) _ ↦ st.1 + rem = n ∧ st.2 ≤ st.1) ?_ ?_
    · intro rem st t ⟨hsum, hsp⟩
      dsimp only
      refine ⟨⟨hw_ws, by omega, hsp⟩, ?_⟩
      unfold yokoiInitHospStep; simp only [client_simps]
      split_ifs <;> simp only [client_simps] <;> omega
    · exact ⟨Nat.zero_add _, le_rfl⟩
  · -- `boundedWhile` safety via `DAStateInv` and `whileSafe_of_rank`!
    intro _
    set s1 := (Memory.spec 0).clientState s
      (hrlqFillRange ((matchResBase m n I.edges.card, n), m))
    set s2 := (Memory.spec 0).clientState s1
      (hrlqFillRange ((matchRankBase m n I.edges.card, I.edges.card + 1), m))
    set s3 := (Memory.spec 0).clientState s2
      (hrlqFillRange ((heldBase m n I.edges.card, 0), n))
    set initRes := (Memory.spec 0).clientResult s3
      (iterate yokoiInitHospStep ((m, n), I.edges.card) n (0, 0))
    set s4 := (Memory.spec 0).clientState s3
      (iterate yokoiInitHospStep ((m, n), I.edges.card) n (0, 0))
    have hinv4 : DAStateInv I s initRes.2 1 s4 := yokoiDA_init_inv I s hA
    refine whileSafe_of_rank
      (fun (st : ℕ × ℕ) t ↦ DAStateInv I s st.1 st.2 t)
      (fun (st : ℕ × ℕ) t ↦ if st.1 = 0 then 0 else daRemEdges I t + 1)
      (fun st _ _ hrank ↦ by split_ifs at hrank; omega)
      (fun st t hIt hguard _ ↦ by
        dsimp only
        obtain ⟨hIt1, hdec⟩ := yokoiDAStep_spec I hA hIt hguard
        have hok1 : st.2 = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hIt.ok_le with h0 | h1
          · exfalso; have := (hIt.abort_ok h0).1; omega
          · exact h1
        obtain ⟨hst_lt, hst_inj, hst_iff⟩ := hIt.stack_ok hok1
        have hh_lt : t.mem (stackBase m n I.edges.card + (st.1 - 1)) < n :=
          hst_lt (st.1 - 1) (by omega)
        let h : Fin n := ⟨t.mem (stackBase m n I.edges.card + (st.1 - 1)), hh_lt⟩
        have hp_b := hIt.ptr_bounds h
        have hL_t : InputLoaded I t := hA.loaded.of_agree_lt fun a ha ↦ hIt.pres_below a (by omega)
        have heEnd : t.mem (hospOffBase m n I.edges.card + h.1 + 1) =
          hospOffVal I (h.1 + 1) := by
          simpa [Nat.add_assoc] using hL_t.mem_hospOff (h.1 + 1) (Nat.add_one_le_iff.2 h.2)
        have heEnd_le : hospOffVal I (h.1 + 1) ≤ I.edges.card := by
          have := hospOffVal_mono I (Nat.add_one_le_iff.2 h.2) le_rfl
          rwa [hospOffVal_last] at this
        refine ⟨⟨hw_ws, hguard, hIt.sp_le, hh_lt, by rw [heEnd]; exact hp_b.2,
          by rw [heEnd]; exact heEnd_le, fun hp_lt ↦ ?_⟩, hIt1, ?_⟩
        · have hh_val : t.mem (stackBase m n I.edges.card + (st.1 - 1)) = h.1 := rfl
          rw [hh_val, heEnd] at hp_lt
          have hj : t.mem (ptrBase m n I.edges.card +
            h.1) - hospOffVal I h.1 < (I.hospPref h).length := by
            have := hospOffVal_succ I h; omega
          have hp_eq : hospOffVal I h.1 + (t.mem (ptrBase m n I.edges.card +
            h.1) - hospOffVal I h.1) =
              t.mem (ptrBase m n I.edges.card + h.1) := by omega
          have hr_val : t.mem (hospAdjBase m n I.edges.card +
              t.mem (ptrBase m n I.edges.card + h.1)) =
              ((I.hospPref h)[t.mem (ptrBase m n I.edges.card +
                h.1) - hospOffVal I h.1]'hj).1 := by
            have hma := hL_t.mem_hospAdj h
              (t.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1) hj
            rwa [Nat.add_assoc, hp_eq] at hma
          let r : Fin m :=
            (I.hospPref h)[t.mem (ptrBase m n I.edges.card + h.1) - hospOffVal I h.1]'hj
          have hr_def : ((I.hospPref h)[t.mem (ptrBase m n I.edges.card + h.1) -
              hospOffVal I h.1]'hj).1 = r.1 := rfl
          have hhh_le : t.mem (heldBase m n I.edges.card + h.1) ≤ m := by
            rw [hIt.held_eq h]; exact (Finset.card_le_univ _).trans (by simp)
          refine ⟨by rw [hr_val]; exact r.2, fun hold_lt ↦ ?_,
            by change Fits w (t.mem (heldBase m n I.edges.card + h.1) + 1)
               exact hw_ws.of_le (by omega),
            fun _ ↦ hIt.sp_le, fun hold_lt hho_eq ↦ ?_⟩
          · rw [hr_val, hr_def] at hold_lt ⊢
            let oldHf : Fin n := ⟨t.mem (matchResBase m n I.edges.card + r.1), hold_lt⟩
            rw [hIt.held_eq oldHf]
            exact Finset.card_pos.2 ⟨r,
              ManyToOneMatching.mem_residents.2 (by
                rw [extractMatching_hospital]; simp [oldHf, hold_lt])⟩
          · -- If `held[oldH] = lowers[oldH]`, `oldH` is not on the stack, so `stack.length < n`.
            rw [hr_val] at hold_lt hho_eq
            let oldHf : Fin n := ⟨t.mem (matchResBase m n I.edges.card + r.1), hold_lt⟩
            have hnot_st : ∀ i < st.1, t.mem (stackBase m n I.edges.card + i) ≠
              oldHf.1 := by
              intro i hi hEq
              have hdef := (hst_iff oldHf).1 ⟨i, hi, hEq⟩
              rw [hIt.held_eq oldHf, hL_t.mem_lowers oldHf] at hho_eq
              omega
            have hst_lt_n : st.1 < n := by
              -- `stack[0 .. st.1 - 1]` injects into `Finset.univ.erase oldHf` of card `n - 1`!
              let f : Fin st.1 → Fin n := fun i ↦
                ⟨t.mem (stackBase m n I.edges.card + i.1), hst_lt i.1 i.2⟩
              have hf_inj : Function.Injective f := fun i j hEq ↦
                Fin.ext (hst_inj i.1 i.2 j.1 j.2 (congrArg Fin.val hEq))
              have hsub : Finset.univ.image f ⊆ Finset.univ.erase oldHf := by
                intro x hx
                rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
                exact Finset.mem_erase.2 ⟨fun hEq ↦ hnot_st i.1 i.2 (congrArg Fin.val hEq),
                  Finset.mem_univ _⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin] at hle
              omega
            split_ifs <;> omega
        · simp only [show st.1 ≠ 0 by omega, ↓reduceIte]
          exact hdec)
      hinv4
      (by split_ifs
          · exact Nat.zero_le _
          · exact Nat.succ_le_succ (daRemEdges_le I hinv4))


/-- Memory-safety history validity of `yokoiDAProg` on an annotated loaded HRLQ instance. -/
theorem validHistory_yokoiDAProg {m n w : ℕ} (I : HRLQInstance m n) {s : Memory.State}
    (hw : Fits w (hrlqWordBound I)) (hA : Annotated I s)
    (hready : MemReady w m n I.edges.card s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (yokoiDAProg ((m, n), I.edges.card))) := by
  set E := I.edges.card
  obtain ⟨_, hO_lo, hO_ho, hO_in, hO_de, hO_mr, hO_mk, hO_pt, hO_hd, hO_st⟩ := hrlqYokoiOrder m n E
  have hw_ws : Fits w (hrlqWorkspace m n E) := hw.of_le (Nat.le_max_left _ _)
  have hwf_upd : ∀ {t : Memory.State} {a v : ℕ},
      Memory.WellFormed w t → Fits w v →
      Memory.WellFormed w { t with mem := Function.update t.mem a v } :=
    fun {_ a _} hwf hv ↦ ⟨hwf.1, fun x ↦ by
      dsimp only
      by_cases h : x = a
      · subst h; simpa using hv
      · rw [Function.update_of_ne h]; exact hwf.2 x⟩
  have hwf_fill : ∀ {base val len : ℕ} {t : Memory.State},
      Memory.WellFormed w t → Fits w val →
      Memory.WellFormed w ((Memory.spec 0).clientState t (hrlqFillRange ((base, val), len))) := by
    intro base val len t hwf hv
    obtain ⟨hfr, hf, hp⟩ := hrlqFillRange_spec base val len t
    refine ⟨hfr ▸ hwf.1, fun a ↦ ?_⟩
    by_cases ha : base ≤ a ∧ a < base + len
    · have hEq : a = base + (a - base) := by omega
      rw [hEq, hf _ (by omega)]; exact hv
    · rw [hp a (by omega)]; exact hwf.2 a
  unfold yokoiDAProg
  dsimp only
  have hfr0 := hready.2
  refine validHistory_bind_step
    (validHistory_hrlqFillRange hready.1 (by omega) (hw_ws.of_le (by omega))) ?_
  set s1 := (Memory.spec 0).clientState s (hrlqFillRange ((matchResBase m n E, n), m))
  have hs1_sp := hrlqFillRange_spec (matchResBase m n E) n m s
  have hwf1 : Memory.WellFormed w s1 := hwf_fill hready.1 (hw_ws.of_le (by omega))
  refine validHistory_bind_step
    (validHistory_hrlqFillRange hwf1 (by rw [hs1_sp.1]; omega) (hw_ws.of_le (by omega))) ?_
  set s2 := (Memory.spec 0).clientState s1 (hrlqFillRange ((matchRankBase m n E, E + 1), m))
  have hs2_sp := hrlqFillRange_spec (matchRankBase m n E) (E + 1) m s1
  have hwf2 : Memory.WellFormed w s2 := hwf_fill hwf1 (hw_ws.of_le (by omega))
  refine validHistory_bind_step
    (validHistory_hrlqFillRange hwf2 (by rw [hs2_sp.1, hs1_sp.1]; omega) (fits_zero w)) ?_
  set s3 := (Memory.spec 0).clientState s2 (hrlqFillRange ((heldBase m n E, 0), n))
  have hs3_sp := hrlqFillRange_spec (heldBase m n E) 0 n s2
  have hwf3 : Memory.WellFormed w s3 := hwf_fill hwf2 (fits_zero w)
  have hfr3 : hrlqWorkspace m n E ≤ s3.frontier := by rw [hs3_sp.1, hs2_sp.1, hs1_sp.1]; exact hfr0
  -- ValidHistory for `iterate yokoiInitHospStep`.
  have hvh_init : ∀ rem st (t : Memory.State),
      st.1 + rem = n → st.2 ≤ st.1 → Memory.WellFormed w t → hrlqWorkspace m n E ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate yokoiInitHospStep ((m, n), E) rem st)) ∧
      Memory.WellFormed w ((Memory.spec 0).clientState t (iterate yokoiInitHospStep ((m, n),
        E) rem st)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ hwf _; exact ⟨validHistory_pure _ _ _, hwf⟩
    | succ rem ih =>
      intro st t hsum hsp hwf hfr_t
      have hvh_s : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (yokoiInitHospStep (((m, n), E), st))) := by
        unfold yokoiInitHospStep
        refine validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (hwf.2 _)
            (validHistory_read_bind (by dsimp only; omega) ?_))
        split_ifs
        · exact validHistory_write_bind (by dsimp only; omega) (hw_ws.of_le (by omega))
            (validHistory_pure _ _ _)
        · exact validHistory_pure _ _ _
      have hwf_s : Memory.WellFormed w
          ((Memory.spec 0).clientState t (yokoiInitHospStep (((m, n), E), st))) := by
        unfold yokoiInitHospStep; simp only [client_simps]
        split_ifs
        · exact hwf_upd (hwf_upd hwf (hwf.2 _)) (hw_ws.of_le (by omega))
        · exact hwf_upd hwf (hwf.2 _)
      have hfr_s : hrlqWorkspace m n E ≤
          ((Memory.spec 0).clientState t (yokoiInitHospStep (((m, n), E), st))).frontier := by
        unfold yokoiInitHospStep; simp only [client_simps]; split_ifs <;> exact hfr_t
      have hres_s : ((Memory.spec 0).clientResult t (yokoiInitHospStep (((m, n), E), st))).1 =
        st.1 + 1 ∧
          ((Memory.spec 0).clientResult t (yokoiInitHospStep (((m, n), E), st))).2 ≤ st.1 + 1 := by
        unfold yokoiInitHospStep; simp only [client_simps]; split_ifs <;> exact ⟨rfl, by omega⟩
      have hrec := ih ((Memory.spec 0).clientResult t (yokoiInitHospStep (((m, n), E), st)))
        ((Memory.spec 0).clientState t (yokoiInitHospStep (((m, n), E), st)))
        (by omega) (by omega) hwf_s hfr_s
      simp only [iterate]
      exact ⟨validHistory_bind_step hvh_s hrec.1, by simp only [client_simps]; exact hrec.2⟩
  have hinit_vh := hvh_init n (0, 0) s3 (Nat.zero_add n) le_rfl hwf3 hfr3
  refine validHistory_bind_step hinit_vh.1 ?_
  -- Establish `DAStateInv` on `s4` (reusing the same initialization invariant).
  set initRes := (Memory.spec 0).clientResult s3 (iterate yokoiInitHospStep ((m, n), E) n (0, 0))
  set s4 := (Memory.spec 0).clientState s3 (iterate yokoiInitHospStep ((m, n), E) n (0, 0))
  -- Build `ValidHistory` for `boundedWhile yokoiDAStep` from `DAStateInv`!
  have hvh_while : ∀ rem sp ok (t : Memory.State),
      DAStateInv I s sp ok t → Memory.WellFormed w t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
            yokoiDAStep ((m, n), E) rem (sp, ok))) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro sp ok t hIt hwf
      by_cases hsp : 0 < sp
      · have hvh_step := validHistory_yokoiDAStep I hw hA hfr0 hIt hsp hwf
        have hstep_inv := (yokoiDAStep_spec I hA hIt hsp).1
        simp only [boundedWhile, hsp, ↓reduceIte]
        exact validHistory_bind_step hvh_step.1 (ih _ _ _ hstep_inv hvh_step.2)
      · simp only [boundedWhile, hsp, ↓reduceIte]; exact validHistory_pure _ _ _
  have hinv4_ex : DAStateInv I s initRes.2 1 s4 := yokoiDA_init_inv I s hA
  exact validHistory_bind_step (hvh_while (E + 1) initRes.2 1 s4 hinv4_ex hinit_vh.2)
    (validHistory_pure _ _ _)

end Papers.arxiv_2110_15559
