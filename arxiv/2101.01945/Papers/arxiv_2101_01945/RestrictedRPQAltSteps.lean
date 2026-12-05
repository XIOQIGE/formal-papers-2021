module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.RestrictedRPQAltJoin

import Papers.arxiv_2101_01945.ThompsonRAM
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.3: Verification of `altJoinStep34Prog` and `altJoinStep1Prog`

Completes the subroutine specifications for `altJoinRAM E`: `AltSubState.prod_rem_eq_of_agree`,
`pigeonhole_X_nonempty`, `altJoinStep34Prog_spec`, and `altJoinStep1Prog_spec`.
-/

namespace Papers.arxiv_2101_01945
public section

/-- Two terminating `runTrace` executions from the same state produce identical output lists. -/
theorem RAMEnumerator.runTrace_items_eq_of_done (E : RAMEnumerator) (inp : RAMInput) :
    ∀ f₁ f₂ st, (E.runTrace inp f₁ st).2.2.2 = true → (E.runTrace inp f₂ st).2.2.2 = true →
      (E.runTrace inp f₁ st).1 = (E.runTrace inp f₂ st).1 := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ h; simp [RAMEnumerator.runTrace_zero] at h
  | succ f₁ ih =>
    intro f₂ st h1 h2
    cases f₂ with
    | zero => simp [RAMEnumerator.runTrace_zero] at h2
    | succ f₂ =>
      dsimp only [RAMEnumerator.runTrace_zero, RAMEnumerator.runTrace_succ] at h1 h2 ⊢
      rcases hnext : E.next.exec inp st with ⟨z1, s1, m1⟩
      rw [hnext] at h1 h2; dsimp only at h1 h2 ⊢
      split_ifs at h1 h2 ⊢
      · rfl
      · exact congrArg (fun l ↦ (z1.regs E.outFstReg, z1.regs E.outSndReg) :: l) (ih f₂ z1 h1 h2)
/-- Any two `AltSubState` witnesses for disjunct `i` whose host states agree on saved registers,
`L[i]`, and memory slice `m + 100 + i` have equal `subSt`, `rem`, and `prod`. -/
theorem AltSubState.prod_rem_eq_of_agree {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {E : RAMEnumerator} {D : AdjGraphDB Sym} {q : RE Sym} {dSubMax i : ℕ}
    {hi : i < q.splitAlt.length} {st₁ st₂ : RAMState} {t₁ t₂ : ℕ}
    (s₁ : AltSubState E D q dSubMax i hi st₁ t₁) (s₂ : AltSubState E D q dSubMax i hi st₂ t₂)
    (h10 : ∀ r < E.regBound, st₁.mem 10 (i * E.regBound + r) = st₂.mem 10 (i * E.regBound + r))
    (h12 : st₁.mem 12 i = st₂.mem 12 i)
    (hsl : ∀ b a, st₁.mem (Nat.pair (q.splitAlt.length + 100 + i) b) a =
      st₂.mem (Nat.pair (q.splitAlt.length + 100 + i) b) a) :
    s₁.subSt = s₂.subSt ∧ s₁.rem = s₂.rem ∧ s₁.prod = s₂.prod := by
  have hsub : s₁.subSt = s₂.subSt := by
    have hreg : ∀ r, s₁.subSt.regs r = s₂.subSt.regs r := fun r ↦ by
      by_cases hr : r < E.regBound
      · rw [← s₁.hregs_saved r hr, ← s₂.hregs_saved r hr, h10 r hr]
      · rw [s₁.hregs_zero r (by omega), s₂.hregs_zero r (by omega)]
    have hmem : s₁.subSt.mem = s₂.subSt.mem := by
      funext b a; rw [← s₁.hmem_slice b a, ← s₂.hmem_slice b a, hsl b a]
    cases hs1 : s₁.subSt; cases hs2 : s₂.subSt
    rw [hs1, hs2] at hreg hmem; dsimp only at hreg hmem; congr 1; exact funext hreg
  have hrem : s₁.rem = s₂.rem := by
    by_cases hdone : st₁.mem 12 i = D.numVerts + 1
    · rw [s₁.hdone_rem hdone, s₂.hdone_rem (by rwa [← h12])]
    · have hle1 : st₁.mem 12 i ≤ D.numVerts := by have := s₁.hL_le; omega
      have hle2 : st₂.mem 12 i ≤ D.numVerts := by rwa [← h12]
      rw [← s₁.htrace_items hle1, ← s₂.htrace_items hle2, hsub]
      exact E.runTrace_items_eq_of_done (encodeDBQuery (D, q.splitAlt[i]'hi))
        s₁.remFuel s₂.remFuel s₂.subSt
        (by rw [← hsub]; exact s₁.htrace_done hle1) (s₂.htrace_done hle2)
  have hprod : s₁.prod = s₂.prod := by
    have h1 := s₁.hsplit; have h2 := s₂.hsplit
    rw [hrem] at h1; exact List.append_cancel_right (h1.trans h2.symm)
  exact ⟨hsub, hrem, hprod⟩
/-- Pigeonhole lemma (Lemma 7.7 core): if `S : Finset ℕ` has `S.card = ℓ + 1`, `Y : Finset ℕ` has
`Y.card = ℓ`, and every `v ∈ S` lies in `X ∨ v ∈ Y`, then `X` is nonempty (`1 ≤ X.length`). -/
theorem pigeonhole_X_nonempty {X : List ℕ} {S Y : Finset ℕ} {ℓ : ℕ}
    (hS : S.card = ℓ + 1) (hY : Y.card = ℓ)
    (hsub : ∀ v ∈ S, v ∈ X ∨ v ∈ Y) : 1 ≤ X.length := by
  have h1 : S ⊆ X.toFinset ∪ Y := by
    intro v hv; rw [Finset.mem_union, List.mem_toFinset]; exact hsub v hv
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_union_le X.toFinset Y
  have h4 := List.toFinset_card_le X
  omega
/-- Specification of `altJoinStep34Prog` (Steps 3–4): inserts phase-`c` candidates, establishes
`X ≠ ∅` via pigeonhole, and emits one new pair `(c - 1, v)` in `O(m)` steps (`mode = 0`). -/
theorem altJoinStep34Prog_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (dSubMax : ℕ)
    (hFull : ∀ i (hi : i < q.splitAlt.length),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Nodup ∧ full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ p, p ∈ full ↔ p ∈ D.rpqEvalNat (q.splitAlt[i]'hi))
    (st : RAMState) (tHost : ℕ) (emitted : Finset (ℕ × ℕ))
    (hr0 : st.regs 0 = D.numVerts) (hr1 : st.regs 1 = Fintype.card Sym + 1)
    (hr2 : st.regs 2 = q.nodeCount) (hr3 : st.regs 3 = q.splitAlt.length)
    (hsubIn : ∀ i (hi : i < q.splitAlt.length),
      st.mem 11 i = (encodeDBQuery (D, q.splitAlt[i]'hi)).bankLen 3 ∧
      ∀ a, st.mem (100 + i) a = (encodeDBQuery (D, q.splitAlt[i]'hi)).read 3 a)
    (hhi_zero : ∀ r ≥ E.regBound, st.regs (60 + r) = 0)
    (hsubs : ∀ i (hi : i < q.splitAlt.length), Nonempty (AltSubState E D q dSubMax i hi st tHost))
    (hc1 : 1 ≤ st.regs 25) (hcN : st.regs 25 ≤ D.numVerts)
    (hxN : st.regs 26 ≤ D.numVerts) (hminL_le : st.regs 31 ≤ D.numVerts + 1)
    (hL_ge : ∀ i < q.splitAlt.length, st.regs 25 ≤ st.mem 12 i)
    (hL_ex : ∃ i < q.splitAlt.length, st.mem 12 i = st.regs 25)
    (hxNd : (bankSlice st 15 0 (st.regs 26)).Nodup)
    (hxLt : ∀ v ∈ bankSlice st 15 0 (st.regs 26), v < D.numVerts)
    (hxFlag : ∀ v, st.mem 14 v = if v ∈ bankSlice st 15 0 (st.regs 26) then 1 else 0)
    (hyLe : ∀ v, st.mem 16 v ≤ st.regs 25)
    (hemSub : emitted ⊆ D.rpqEvalNat q)
    (hem_lt : ∀ u v, u + 1 < st.regs 25 → ((u, v) ∈ emitted ↔ (u, v) ∈ D.rpqEvalNat q))
    (hem_gt : ∀ u v, st.regs 25 ≤ u → (u, v) ∉ emitted)
    (hem_eq : ∀ v, (st.regs 25 - 1, v) ∈ emitted ↔ st.mem 16 v = st.regs 25)
    (hxMem : ∀ v ∈ bankSlice st 15 0 (st.regs 26),
      (st.regs 25 - 1, v) ∈ D.rpqEvalNat q ∧ st.mem 16 v < st.regs 25)
    (hprod_pre : ∀ i (hi : i < q.splitAlt.length) (s : AltSubState E D q dSubMax i hi st tHost),
      (∀ v, (st.regs 25 - 1, v) ∈ s.prod →
        v ∈ bankSlice st 15 0 (st.regs 26) ∨ (st.regs 25 - 1, v) ∈ emitted ∨
        (st.mem 12 i = st.regs 25 ∧ v = st.mem 13 i)) ∧
      (st.mem 12 i = st.regs 25 →
        (s.prod.filter (fun p ↦ p.1 == st.regs 25 - 1)).length =
          (emitted.filter (fun p ↦ p.1 = st.regs 25 - 1)).card + 1)) :
    let inp := encodeDBQuery (D, q)
    let (st', s, mW) := altJoinStep34Prog.exec inp st
    let item := (st'.regs 28, st'.regs 29)
    st'.regs 27 = 1 ∧ item.1 = st.regs 25 - 1 ∧
    item ∈ D.rpqEvalNat q ∧ item ∉ emitted ∧
    (∀ p ∈ D.rpqEvalNat q, p ∉ insert item emitted → item.1 ≤ p.1) ∧
    AltJoinInv E D q dSubMax st' (tHost + 1 + s) (insert item emitted) ∧
    s ≤ 16 * q.splitAlt.length + 14 ∧
    mW ≤ max 16 (max (D.numVerts + 1) q.splitAlt.length) := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set m := q.splitAlt.length
  set c := st.regs 25
  set B := max 16 (max (N + 1) m)
  set body3 := RAMProg.seqList
    [ .load 37 (.lit 12) (.reg 32)
    , .ite (.binOp .eq (.reg 37) (.reg 25))
        (RAMProg.seqList
          [ .load 37 (.lit 13) (.reg 32)
          , .load 38 (.lit 16) (.reg 37)
          , .ite (.binOp .eq (.reg 38) (.reg 25))
              .skip
              (RAMProg.seqList
                [ .load 38 (.lit 14) (.reg 37)
                , .ite (.reg 38)
                    .skip
                    (RAMProg.seqList
                      [ .store (.lit 14) (.reg 37) (.lit 1)
                      , .store (.lit 15) (.reg 26) (.reg 37)
                      , .assign 26 (.binOp .add (.reg 26) (.lit 1)) ]) ]) ])
        .skip ]
  set Inv3 : ℕ → RAMState → Prop := fun k z ↦
    z.regs 0 = N ∧ z.regs 1 = Fintype.card Sym + 1 ∧ z.regs 2 = q.nodeCount ∧
    z.regs 3 = m ∧ z.regs 25 = c ∧ z.regs 26 ≤ N ∧ z.regs 31 = st.regs 31 ∧
    (∀ r ≥ E.regBound, z.regs (60 + r) = 0) ∧
    (∀ b, b ≠ 14 → b ≠ 15 → ∀ a, z.mem b a = st.mem b a) ∧
    (bankSlice z 15 0 (z.regs 26)).Nodup ∧
    (∀ v ∈ bankSlice z 15 0 (z.regs 26), v < N ∧ (c - 1, v) ∈ D.rpqEvalNat q ∧ st.mem 16 v < c) ∧
    (∀ v, z.mem 14 v = if v ∈ bankSlice z 15 0 (z.regs 26) then 1 else 0) ∧
    (∀ v ∈ bankSlice st 15 0 (st.regs 26), v ∈ bankSlice z 15 0 (z.regs 26)) ∧
    (∀ i < k, st.mem 12 i = c →
      st.mem 13 i ∈ bankSlice z 15 0 (z.regs 26) ∨ st.mem 16 (st.mem 13 i) = c)
  have hLoop := RAMProg.execFor_inv 32 (body3.exec inp) m Inv3 (fun _ ↦ 15) B
    (fun i hi z hz ↦ by
      rcases hz with ⟨hz0, hz1, hz2, hz3, hz25, hz26, hz31, hzhi, hzpres, hznd, hzXmem, hzflag,
        hzsup, hzdone⟩
      have hLi : z.mem 12 i = st.mem 12 i := hzpres 12 (by decide) (by decide) i
      have hRi : z.mem 13 i = st.mem 13 i := hzpres 13 (by decide) (by decide) i
      obtain ⟨s_i⟩ := hsubs i hi
      have hLi_le : st.mem 12 i ≤ N + 1 := s_i.hL_le
      have hRi_le : st.mem 13 i ≤ N := s_i.hR_le
      dsimp [-ne_eq, body3, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 37),
        RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 32),
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 37),
        hz25, hLi, hRi]
      by_cases hEq : st.mem 12 i = c
      · have hRi_ans : (c - 1, st.mem 13 i) ∈ D.rpqEvalNat q := by
          obtain ⟨init, hpeq, _⟩ := s_i.hpos_prod (by omega) (by omega)
          have hmem_s : (c - 1, st.mem 13 i) ∈ s_i.prod ++ s_i.rem := by
            rw [hpeq]; simp [hEq]
          rw [s_i.hsplit] at hmem_s
          have hsub_ans := (hFull i hi).2.2 _ |>.mp hmem_s
          exact (RE.mem_rpqEvalNat_splitAlt D q _).mpr ⟨_, List.getElem_mem hi, hsub_ans⟩
        have hRi_lt : st.mem 13 i < N := (AdjGraphDB.mem_rpqEvalNat_iff D q _ _).mp hRi_ans |>.2.1
        have hYi : z.mem 16 (st.mem 13 i) = st.mem 16 (st.mem 13 i) :=
          hzpres 16 (by decide) (by decide) _
        have hYi_le : st.mem 16 (st.mem 13 i) ≤ c := hyLe _
        simp only [hEq, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
          RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 38),
          RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 37),
          RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 32),
          RAMState.setReg_regs_ne _ (by decide : (37 : ℕ) ≠ 38), hz25, hYi]
        by_cases hY : st.mem 16 (st.mem 13 i) = c
        · simp only [hY, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
          refine ⟨⟨by simp [hz0], by simp [hz1], by simp [hz2], by simp [hz3], by simp [hz25],
            by simp [hz26], by simp [hz31],
            fun r hr ↦ by simp [show 60 + r ≠ 38 by omega, show 60 + r ≠ 37 by omega,
              show 60 + r ≠ 32 by omega, hzhi r hr],
            hzpres, by simpa [bankSlice_eq] using hznd,
            fun w hw ↦ hzXmem w (by simpa [bankSlice_eq] using hw),
            fun w ↦ by simpa [bankSlice_eq] using hzflag w,
            fun w hw ↦ by simpa [bankSlice_eq] using hzsup w hw,
            fun j hj hjc ↦ ?_⟩, by omega, by repeat' first | apply max_le | omega⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · simpa [bankSlice_eq] using hzdone j hlt hjc
          · exact Or.inr hY
        · simp only [hY, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
          by_cases hF : st.mem 13 i ∈ bankSlice z 15 0 (z.regs 26)
          · have hfl : z.mem 14 (st.mem 13 i) = 1 := by rw [hzflag]; simp [hF]
            simp only [hfl, show ((1 : ℕ) ≠ 0) = True by decide, ite_true]
            refine ⟨⟨by simp [hz0], by simp [hz1], by simp [hz2], by simp [hz3], by simp [hz25],
              by simp [hz26], by simp [hz31],
              fun r hr ↦ by simp [show 60 + r ≠ 38 by omega, show 60 + r ≠ 37 by omega,
                show 60 + r ≠ 32 by omega, hzhi r hr],
              hzpres, by simpa [bankSlice_eq] using hznd,
              fun w hw ↦ hzXmem w (by simpa [bankSlice_eq] using hw),
              fun w ↦ by simpa [bankSlice_eq] using hzflag w,
              fun w hw ↦ by simpa [bankSlice_eq] using hzsup w hw,
              fun j hj hjc ↦ ?_⟩, by omega, by repeat' first | apply max_le | omega⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · simpa [bankSlice_eq] using hzdone j hlt hjc
            · exact Or.inl (by simpa [bankSlice_eq] using hF)
          · have hfl : z.mem 14 (st.mem 13 i) = 0 := by rw [hzflag]; simp [hF]
            simp only [hfl, show ((0 : ℕ) ≠ 0) = False by decide, ite_false,
              RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 38),
              RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 37),
              RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 32)]
            set z' := (((((((z.setReg 32 i).setReg 37 c).setReg 37 (st.mem 13 i)).setReg 38
              (st.mem 16 (st.mem 13 i))).setReg 38 0).setMem 14 (st.mem 13 i) 1).setMem 15
              (z.regs 26) (st.mem 13 i)).setReg 26 (z.regs 26 + 1)
            have hslice : bankSlice z' 15 0 (z.regs 26 + 1) =
                bankSlice z 15 0 (z.regs 26) ++ [st.mem 13 i] := by
              rw [bankSlice_pop]
              congr 1
              · exact bankSlice_eq_of_agree fun a ha ↦ by
                  simp [z', RAMState.setMem_eq, show a ≠ z.regs 26 by omega]
              · simp [z', RAMState.setMem_eq]
            have hnd' : (bankSlice z' 15 0 (z.regs 26 + 1)).Nodup := by
              rw [hslice, List.nodup_append]
              exact ⟨hznd, List.nodup_singleton _, fun a ha b hb ↦ by
                simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact hF ha⟩
            have hz26_lt : z.regs 26 + 1 ≤ N := by
              have hsubN : (bankSlice z' 15 0 (z.regs 26 + 1)).toFinset ⊆ Finset.range N := by
                intro w hw
                rw [List.mem_toFinset, hslice, List.mem_append, List.mem_singleton] at hw
                rw [Finset.mem_range]
                rcases hw with hw | rfl
                · exact (hzXmem w hw).1
                · exact hRi_lt
              have hcard := Finset.card_le_card hsubN
              rw [Finset.card_range, List.toFinset_card_of_nodup hnd'] at hcard
              simpa [bankSlice_eq] using hcard
            refine ⟨⟨by simp [z', hz0], by simp [z', hz1], by simp [z', hz2], by simp [z', hz3],
              by simp [z', hz25], by simp [z', hz26_lt], by simp [z', hz31],
              fun r hr ↦ by simp [z', show 60 + r ≠ 26 by omega, show 60 + r ≠ 38 by omega,
                show 60 + r ≠ 37 by omega, show 60 + r ≠ 32 by omega, hzhi r hr],
              fun b hb14 hb15 a ↦ by simp [z', RAMState.setMem_eq, hb14, hb15,
                hzpres b hb14 hb15 a],
              by simpa [z'] using hnd',
              fun w hw ↦ by
                simp only [z', RAMState.setReg_regs_self] at hw
                rw [hslice, List.mem_append, List.mem_singleton] at hw
                rcases hw with hw | rfl
                · exact hzXmem w hw
                · exact ⟨hRi_lt, hRi_ans, by omega⟩,
              fun w ↦ by
                simp only [z', RAMState.setReg_regs_self, hslice, List.mem_append,
                  List.mem_singleton]
                simp only [RAMState.setReg_mem, RAMState.setMem_eq, show (14 : ℕ) ≠ 15 by decide,
                  false_and, ↓reduceIte, true_and]
                by_cases hw : w = st.mem 13 i
                · subst hw; simp
                · simp [hw, hzflag w],
              fun w hw ↦ by
                simp only [z', RAMState.setReg_regs_self]
                rw [hslice]; exact List.mem_append_left _ (hzsup w hw),
              fun j hj hjc ↦ by
                simp only [z', RAMState.setReg_regs_self]
                rw [hslice]
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                · rcases hzdone j hlt hjc with h1 | h2
                  · exact Or.inl (List.mem_append_left _ h1)
                  · exact Or.inr h2
                · exact Or.inl (by simp)⟩,
              by omega, by repeat' first | apply max_le | omega⟩
      · simp only [hEq, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
        refine ⟨⟨by simp [hz0], by simp [hz1], by simp [hz2], by simp [hz3], by simp [hz25],
          by simp [hz26], by simp [hz31],
          fun r hr ↦ by simp [show 60 + r ≠ 37 by omega, show 60 + r ≠ 32 by omega, hzhi r hr],
          hzpres, by simpa [bankSlice_eq] using hznd,
          fun w hw ↦ hzXmem w (by simpa [bankSlice_eq] using hw),
          fun w ↦ by simpa [bankSlice_eq] using hzflag w,
          fun w hw ↦ by simpa [bankSlice_eq] using hzsup w hw,
          fun j hj hjc ↦ ?_⟩, by omega, by repeat' first | apply max_le | omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · simpa [bankSlice_eq] using hzdone j hlt hjc
        · exact (hEq hjc).elim)
    st ⟨hr0, hr1, hr2, hr3, rfl, hxN, rfl, hhi_zero, fun _ _ _ _ ↦ rfl, hxNd,
      fun w hw ↦ ⟨hxLt w hw, (hxMem w hw).1, (hxMem w hw).2⟩, hxFlag, fun _ hw ↦ hw,
      fun _ h ↦ by omega⟩
  rcases hr3L : RAMProg.execFor 32 (body3.exec inp) m 0 st with ⟨st3, s3, m3⟩
  rw [hr3L] at hLoop; dsimp only at hLoop
  rcases hLoop with ⟨⟨h3_0, h3_1, h3_2, h3_3, h3_25, h3_26, h3_31, h3_hi, h3_pres, h3_nd,
    h3_Xmem, h3_flag, h3_sup, h3_done⟩, hs3, hm3⟩
  -- Pigeonhole: prove `1 ≤ st3.regs 26`
  have hx3_pos : 1 ≤ st3.regs 26 := by
    obtain ⟨j, hj, hLj⟩ := hL_ex
    obtain ⟨sj⟩ := hsubs j hj
    have hprod_j := hprod_pre j hj sj
    set L_j := sj.prod.filter (fun p ↦ p.1 == c - 1)
    have hLj_nd : L_j.Nodup := by
      have hfull_nd := (hFull j hj).1
      rw [← sj.hsplit] at hfull_nd
      exact (List.nodup_append.mp hfull_nd).1.filter _
    set S_j : Finset ℕ := (L_j.map Prod.snd).toFinset
    have hmap_nd : (L_j.map Prod.snd).Nodup := by
      rw [List.nodup_map_iff_inj_on hLj_nd]
      intro a ha b hb heq
      rw [List.mem_filter] at ha hb
      have ha1 : a.1 = c - 1 := by simpa using ha.2
      have hb1 : b.1 = c - 1 := by simpa using hb.2
      exact Prod.ext (by omega) heq
    have hScard : S_j.card = (emitted.filter (fun p ↦ p.1 = c - 1)).card + 1 := by
      rw [List.toFinset_card_of_nodup hmap_nd, List.length_map]
      exact hprod_j.2 hLj
    set Y_c : Finset ℕ := (emitted.filter (fun p ↦ p.1 = c - 1)).image Prod.snd
    have hYcard : Y_c.card = (emitted.filter (fun p ↦ p.1 = c - 1)).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact Prod.ext (by omega) heq
    have hsub_SY : ∀ w ∈ S_j, w ∈ bankSlice st3 15 0 (st3.regs 26) ∨ w ∈ Y_c := by
      intro w hw
      rw [List.mem_toFinset, List.mem_map] at hw
      rcases hw with ⟨⟨u, w'⟩, hmem, rfl⟩
      rw [List.mem_filter] at hmem
      have hu : u = c - 1 := by simpa using hmem.2
      subst hu
      rcases hprod_j.1 w' hmem.1 with hX | hEm | ⟨_, rfl⟩
      · exact Or.inl (h3_sup w' hX)
      · exact Or.inr (Finset.mem_image.mpr ⟨(c - 1, w'), Finset.mem_filter.mpr ⟨hEm, rfl⟩, rfl⟩)
      · rcases h3_done j hj hLj with hX' | hY'
        · exact Or.inl hX'
        · exact Or.inr (Finset.mem_image.mpr ⟨(c - 1, st.mem 13 j),
            Finset.mem_filter.mpr ⟨(hem_eq _).mpr hY', rfl⟩, rfl⟩)
    have hlen := pigeonhole_X_nonempty hScard hYcard hsub_SY
    simpa [bankSlice_eq] using hlen
  -- Step 4: pop one element `v` from `st3`'s `X`, stamp `Y[v] := c`, emit `(c - 1, v)`, `mode := 0`
  set k := st3.regs 26 - 1
  have hx3_eq : st3.regs 26 = k + 1 := by omega
  set v := st3.mem 15 k
  have hpop := bankSlice_pop st3 15 k
  rw [← hx3_eq] at hpop
  have hv_in : v ∈ bankSlice st3 15 0 (st3.regs 26) := by rw [hpop]; simp [v]
  have hnd_pop : (bankSlice st3 15 0 k ++ [v]).Nodup := by rw [← hpop]; exact h3_nd
  have ⟨hxNd', hv_notin⟩ := nodup_snoc_mem hnd_pop
  have ⟨hv_lt, hv_ans, hv_yLt⟩ := h3_Xmem v hv_in
  have hv_not_em : (c - 1, v) ∉ emitted := by rw [hem_eq v]; omega
  set stF := (((((((st3.setReg 26 k).setReg 39 v).setMem 14 v 0).setMem 16 v c).setReg 27 1).setReg
    28 (c - 1)).setReg 29 v).setReg 30 0
  have hsum3 : (Finset.range m).sum (fun _ ↦ 15) = 15 * m := by simp; ring
  rw [hsum3] at hs3
  have hm3' : m3 ≤ B := hm3.trans (max_le (by omega) le_rfl)
  have hExec : (altJoinStep34Prog.exec inp st).1 = stF ∧
      (altJoinStep34Prog.exec inp st).2.1 = 11 + s3 ∧
      (altJoinStep34Prog.exec inp st).2.2 ≤ B := by
    have hseq : ∀ (a b : RAMProg) (s : RAMState),
        (RAMProg.seq a b).exec inp s =
          let r1 := a.exec inp s; let r2 := b.exec inp r1.1
          (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
    have hprog : altJoinStep34Prog = RAMProg.seq (.forRange 32 (.reg 3) body3)
        (RAMProg.seqList
          [ .assign 26 (.binOp .sub (.reg 26) (.lit 1))
          , .load 39 (.lit 15) (.reg 26)
          , .store (.lit 14) (.reg 39) (.lit 0)
          , .store (.lit 16) (.reg 39) (.reg 25)
          , .assign 27 (.lit 1)
          , .assign 28 (.binOp .sub (.reg 25) (.lit 1))
          , .assign 29 (.reg 39)
          , .assign 30 (.lit 0) ]) := rfl
    rw [hprog, hseq]
    have hfor : (RAMProg.forRange 32 (.reg 3) body3).exec inp st = (st3, 1 + s3, max m m3) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hr3, hr3L]
    rw [hfor]; dsimp only
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 26),
      RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 27),
      RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 39),
      RAMState.setReg_regs_ne _ (by decide : (39 : ℕ) ≠ 27),
      RAMState.setReg_regs_ne _ (by decide : (39 : ℕ) ≠ 28), h3_25]
    rw [show st3.regs 26 - 1 = k from rfl, show st3.mem 15 k = v from rfl]
    exact ⟨rfl, by omega, by repeat' first | apply max_le | exact hm3' | omega⟩
  dsimp only; rw [hExec.1, hExec.2.1]
  have h25F : stF.regs 25 = c := by simp [stF, h3_25]
  have h16F : ∀ w, stF.mem 16 w = if w = v then c else st.mem 16 w := fun w ↦ by
    simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq, show (16 : ℕ) ≠ 14 by decide,
      false_and, ↓reduceIte, true_and, h3_pres 16 (by decide) (by decide) w]
  have hXeq : bankSlice stF 15 0 (stF.regs 26) = bankSlice st3 15 0 k := by
    simp only [stF, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 29),
      RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 28),
      RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 27),
      RAMState.setReg_regs_ne _ (by decide : (26 : ℕ) ≠ 39), RAMState.setMem_regs]
    exact bankSlice_eq_of_agree fun a _ ↦ by simp [RAMState.setMem_eq]
  have hstF_mem_other : ∀ b, b ≠ 14 → b ≠ 15 → b ≠ 16 → ∀ a, stF.mem b a = st.mem b a := by
    intro b hb14 hb15 hb16 a
    simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq, hb16, hb14, false_and, ↓reduceIte]
    exact h3_pres b hb14 hb15 a
  have hsubs' : ∀ i (hi : i < m),
      Nonempty (AltSubState E D q dSubMax i hi stF (tHost + 1 + (11 + s3))) := fun i hi ↦
    let ⟨s⟩ := hsubs i hi
    ⟨s.mono (by omega) (by rw [h25F])
      (fun r _ ↦ hstF_mem_other 10 (by decide) (by decide) (by decide) _)
      (hstF_mem_other 12 (by decide) (by decide) (by decide) _)
      (hstF_mem_other 13 (by decide) (by decide) (by decide) _)
      (fun b a ↦ hstF_mem_other _
        (by have := pair_slice_gt q.splitAlt.length i b; omega)
        (by have := pair_slice_gt q.splitAlt.length i b; omega)
        (by have := pair_slice_gt q.splitAlt.length i b; omega) a)⟩
  have hcard_ins : ((insert (c - 1, v) emitted).filter (fun p ↦ p.1 = c - 1)).card =
      (emitted.filter (fun p ↦ p.1 = c - 1)).card + 1 := by
    rw [Finset.filter_insert]; simp [hv_not_em]
  refine ⟨by simp [stF], by simp [stF], by simpa [stF] using hv_ans, by simpa [stF] using hv_not_em,
    fun ⟨u, w⟩ hp hnot ↦ ?_, ?_, by omega, hExec.2.2⟩
  · simp only [stF, RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 29),
      RAMState.setReg_regs_self] at hnot ⊢
    by_contra hlt
    exact hnot (Finset.mem_insert_of_mem ((hem_lt u w (by omega)).mpr hp))
  · simp only [stF, RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 29),
      RAMState.setReg_regs_ne _ (by decide : (29 : ℕ) ≠ 30), RAMState.setReg_regs_self]
    refine ⟨by simpa [stF] using h3_0, by simp [h3_1], by simp [h3_2],
      by simpa [stF] using h3_3,
      fun i hi ↦ ⟨by rw [hstF_mem_other 11 (by decide) (by decide) (by decide)]
                     exact (hsubIn i hi).1,
        fun a ↦ by rw [hstF_mem_other (100 + i) (by omega) (by omega) (by omega)]
                   exact (hsubIn i hi).2 a⟩,
      fun r hr ↦ by simp [show 60 + r ≠ 30 by omega, show 60 + r ≠ 29 by omega,
        show 60 + r ≠ 28 by omega, show 60 + r ≠ 27 by omega, show 60 + r ≠ 39 by omega,
        show 60 + r ≠ 26 by omega, h3_hi r hr],
      hsubs', by rw [h25F]; omega, by simp; omega, Or.inl (by simp),
      by simpa [stF, h3_31] using hminL_le,
      by rw [hXeq]; exact hxNd',
      fun w hw ↦ (h3_Xmem w (by rw [hpop]; exact List.mem_append_left _ (by rwa [← hXeq]))).1,
      fun w ↦ by
        rw [hXeq]
        simp only [RAMState.setReg_mem, RAMState.setMem_eq, show (14 : ℕ) ≠ 16 by decide,
          false_and, ↓reduceIte, true_and]
        by_cases hwv : w = v
        · subst hwv; simp [hv_notin]
        · simp only [hwv, ↓reduceIte, h3_flag w, hpop, List.mem_append, List.mem_singleton]
          dsimp only [v] at hwv; simp only [hwv, or_false],
      fun w ↦ by
        rw [h25F, h16F w]; split_ifs
        · exact le_rfl
        · exact hyLe w,
      Finset.insert_subset hv_ans hemSub,
      fun h0 ↦ by rw [h25F] at h0; omega,
      fun u w hu ↦ by
        rw [h25F] at hu
        have hne : (u, w) ≠ (c - 1, v) := by intro h; have := congrArg Prod.fst h; omega
        rw [Finset.mem_insert, eq_false hne, false_or]; exact hem_lt u w hu,
      fun u w hu ↦ by
        rw [h25F] at hu
        rw [Finset.mem_insert]; rintro (heq | hw)
        · have := congrArg Prod.fst heq; omega
        · exact hem_gt u w hu hw,
      fun _ _ w ↦ by
        rw [h25F, h16F w]
        by_cases hwv : w = v
        · subst hwv; simp
        · simp [hwv, hem_eq w],
      fun _ _ w hw ↦ by
        rw [hXeq] at hw
        have ⟨_, ha, hy⟩ := h3_Xmem w (by rw [hpop]; exact List.mem_append_left _ hw)
        have hne : w ≠ v := fun heq ↦ hv_notin (heq ▸ hw)
        rw [h25F, h16F w]; simp only [hne, ↓reduceIte]
        exact ⟨ha, hy⟩,
      fun _ ↦ Or.inr ⟨by rw [h25F]; exact hc1, by rw [h25F]; exact hcN,
        fun i hi ↦ by
          rw [hstF_mem_other 12 (by decide) (by decide) (by decide), h25F]; exact hL_ge i hi,
        fun i hi sF ↦ by
          have h12F : stF.mem 12 i = st.mem 12 i :=
            hstF_mem_other 12 (by decide) (by decide) (by decide) i
          obtain ⟨hs0⟩ := hsubs i hi
          have hprod_eq : sF.prod = hs0.prod :=
            (AltSubState.prod_rem_eq_of_agree sF hs0
              (fun r _ ↦ hstF_mem_other 10 (by decide) (by decide) (by decide) _)
              h12F
              (fun b a ↦ hstF_mem_other _
                (by have := pair_slice_gt q.splitAlt.length i b; omega)
                (by have := pair_slice_gt q.splitAlt.length i b; omega)
                (by have := pair_slice_gt q.splitAlt.length i b; omega) a)).2.2
          rw [h25F, h12F, hXeq, hprod_eq, hcard_ins]
          refine ⟨fun w hw ↦ ?_, (hprod_pre i hi hs0).2⟩
          rcases (hprod_pre i hi hs0).1 w hw with hX | hEm | ⟨hEq, rfl⟩
          · have hw3 := h3_sup w hX
            rw [hpop, List.mem_append, List.mem_singleton] at hw3
            rcases hw3 with hw' | heq
            · exact Or.inl hw'
            · rw [heq]; exact Or.inr (Finset.mem_insert_self _ _)
          · exact Or.inr (Finset.mem_insert_of_mem hEm)
          · rcases h3_done i hi hEq with hX' | hY'
            · rw [hpop, List.mem_append, List.mem_singleton] at hX'
              rcases hX' with hw' | heq
              · exact Or.inl hw'
              · rw [heq]; exact Or.inr (Finset.mem_insert_self _ _)
            · exact Or.inr (Finset.mem_insert_of_mem ((hem_eq _).mpr hY'))⟩,
      fun h1 ↦ by simp at h1,
      fun h2 ↦ by simp at h2,
      fun h3 ↦ by simp at h3⟩

/-! ### 3. Specification of `altJoinStep1Prog` -/
private def altJoinStep1_tail (E : RAMEnumerator) : RAMProg :=
  .ite (.reg (60 + E.hasItemReg))
    (RAMProg.seqList
      [ .store (.lit 12) (.reg 32) (.binOp .add (.reg (60 + E.outFstReg)) (.lit 1))
      , .store (.lit 13) (.reg 32) (.reg (60 + E.outSndReg)) ])
    (RAMProg.seqList
      [ .store (.lit 12) (.reg 32) (.binOp .add (.reg 0) (.lit 1))
      , .store (.lit 13) (.reg 32) (.lit 0) ])
private def altJoinStep1_body1 (E : RAMEnumerator) : RAMProg :=
  let R := E.regBound
  let embNext := E.next.embedSubBank3 60 (.reg 34) 36 (.reg 35)
  RAMProg.seqList
    [ .load 37 (.lit 12) (.reg 32)
    , .ite (.binOp .eq (.reg 37) (.reg 25))
        (RAMProg.seqList
          [ .assign 33 (.binOp .mul (.reg 32) (.lit R))
          , .assign 34 (.binOp .add (.binOp .add (.reg 3) (.lit 100)) (.reg 32))
          , .assign 35 (.binOp .add (.lit 100) (.reg 32))
          , .load 36 (.lit 11) (.reg 32)
          , loadRegsProg 60 33 10 R
          , embNext
          , saveRegsProg 60 33 10 R
          , altJoinStep1_tail E ])
        .skip ]
private theorem altJoin_wb (E : RAMEnumerator) {base' a : ℕ} (hb : 3 ≤ base')
    (ha : a ≤ 2 * base' + 105) : a ≤ base' ^ (altJoinRAM E).wExp := by
  have h35 : 3 ^ 5 ≤ base' ^ 5 := Nat.pow_le_pow_left hb 5
  have h2b : 2 * base' ≤ base' ^ 5 := (Nat.mul_le_mul_right base' (by omega)).trans
    ((pow_two base').symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have h6 : 2 * base' ^ 5 ≤ base' ^ 6 :=
    (Nat.mul_le_mul_right _ (by omega)).trans (pow_succ' base' 5).symm.le
  exact (ha.trans (by omega : 2 * base' + 105 ≤ base' ^ 6)).trans
    (Nat.pow_le_pow_right (by omega) (by dsimp [altJoinRAM_wExp, altJoinRAM_prep,
      altJoinRAM_next, altJoinRAM_hasItemReg,
      altJoinRAM_outFstReg, altJoinRAM_outSndReg]; omega))
private theorem nodeCount_le_baseBound {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) : q.nodeCount ≤ (encodeDBQuery (D, q)).baseBound := by
  have h := (encodeDBQuery (D, q)).bankLen_le_baseBound 3
  have h2 : (encodeDBQuery (D, q)).bankLen 3 = q.nodeCount := by
    simp [encodeDBQuery_eq, RE.length_toPrefixTokens]
  omega
private theorem numVerts_le_baseBound {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) : D.numVerts ≤ (encodeDBQuery (D, q)).baseBound := by
  have h := (encodeDBQuery (D, q)).read_le_baseBound 0 0
  have h2 : (encodeDBQuery (D, q)).read 0 0 = D.numVerts := by
    dsimp only [RAMInput.read_eq]; simp [encodeDBQuery_eq, encodeAdjGraph_eq]
  omega
private theorem altJoinStep1_active_pre {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (dSubMax : ℕ)
    (st z : RAMState) (tHost s1 k : ℕ) (hk_m : k < q.splitAlt.length)
    (hz0 : z.regs 0 = D.numVerts) (hz1 : z.regs 1 = Fintype.card Sym + 1)
    (hz2 : z.regs 2 = q.nodeCount) (hz3 : z.regs 3 = q.splitAlt.length)
    (hz25 : z.regs 25 = st.regs 25) (hz26 : z.regs 26 = st.regs 26)
    (hzhi : ∀ r ≥ E.regBound, z.regs (60 + r) = 0)
    (h11k : z.mem 11 k = (encodeDBQuery (D, q.splitAlt[k]'hk_m)).bankLen 3)
    (h100k : ∀ a, z.mem (100 + k) a = (encodeDBQuery (D, q.splitAlt[k]'hk_m)).read 3 a)
    (hLk : z.mem 12 k = st.mem 12 k) (hAct : st.mem 12 k = st.regs 25)
    (hc_le : st.regs 25 ≤ D.numVerts + 1)
    (sk : AltSubState E D q dSubMax k hk_m z (tHost + s1))
    (subSt' : RAMState) (sn mn : ℕ)
    (hnx : E.next.exec (encodeDBQuery (D, q.splitAlt[k]'hk_m)) sk.subSt = (subSt', sn, mn))
    (hsn_le : 1 + sn ≤ dSubMax)
    (hmn_le : mn ≤ ((encodeDBQuery (D, q.splitAlt[k]'hk_m)).baseBound +
      (sk.tSub + 1 + sn) + 2) ^ E.wExp) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts; let K := Fintype.card Sym + 1
    let L := q.nodeCount; let m := q.splitAlt.length
    let c := st.regs 25; let R := E.regBound
    ∃ (z3 : RAMState) (sPre mPre : ℕ),
      let sb_val := sPre + 4; let base' := inp.baseBound + (tHost + (s1 + sb_val)) + 2
      sb_val ≤ 3 * dSubMax + 4 * R + 27 ∧ 1 + sn ≤ sb_val ∧ mPre ≤ base' ^ (altJoinRAM E).wExp ∧
      ((altJoinStep1_body1 E).exec inp (z.setReg 32 k) =
        (let (t', st', mt') := (altJoinStep1_tail E).exec inp z3; (t', sPre + st', max mPre mt'))) ∧
      (z3.regs 0 = N ∧ z3.regs 1 = K ∧ z3.regs 2 = L ∧ z3.regs 3 = m ∧
       z3.regs 25 = c ∧ z3.regs 26 = st.regs 26 ∧ ∀ r ≥ R, z3.regs (60 + r) = 0) ∧
      z3.regs 32 = k ∧ (∀ r, z3.regs (60 + r) = subSt'.regs r) ∧
      (∀ r < R, z3.mem 10 (k * R + r) = subSt'.regs r) ∧
      (∀ b a, z3.mem (Nat.pair (m + 100 + k) b) a = subSt'.mem b a) ∧
      (∀ b, b ≠ 10 → (∀ b', b ≠ Nat.pair (m + 100 + k) b') → ∀ a, z3.mem b a = z.mem b a) ∧
      (∀ i < m, i ≠ k →
        z3.mem 12 i = z.mem 12 i ∧ z3.mem 13 i = z.mem 13 i ∧
        (∀ r < R, z3.mem 10 (i * R + r) = z.mem 10 (i * R + r)) ∧
        (∀ b a, z3.mem (Nat.pair (m + 100 + i) b) a = z.mem (Nat.pair (m + 100 + i) b) a)) ∧
      (∀ r ≥ R, subSt'.regs r = 0) ∧ (∀ r, subSt'.regs r ≤ max sk.bSub mn) ∧
      (∀ b a, subSt'.mem b a ≤ max sk.bSub mn) ∧ max sk.bSub mn ≤ base' ^ E.wExp := by
  dsimp only
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts; set K := Fintype.card Sym + 1
  set L := q.nodeCount; set m := q.splitAlt.length
  set c := st.regs 25; set R := E.regBound
  set inp_k := encodeDBQuery (D, q.splitAlt[k]'hk_m)
  set embNext := E.next.embedSubBank3 60 (.reg 34) 36 (.reg 35)
  have hm_le_L : m ≤ L := RE.splitAlt_length_le q
  have hL_le_B : L ≤ inp.baseBound := nodeCount_le_baseBound D q
  have hN_le_B : N ≤ inp.baseBound := numVerts_le_baseBound D q
  have hbb_k : inp_k.baseBound ≤ inp.baseBound :=
    encodeDBQuery_splitAlt_baseBound_le D (List.getElem_mem hk_m)
  set z0 := (((((z.setReg 32 k).setReg 37 c).setReg 33 (k * R)).setReg 34
    (m + 100 + k)).setReg 35 (100 + k)).setReg 36 (inp_k.bankLen 3)
  have hLoad : ∀ j ≤ R,
      let (t, sl, ml) := (loadRegsProg 60 33 10 j).exec inp z0
      t.mem = z0.mem ∧ (∀ r < j, t.regs (60 + r) = sk.subSt.regs r) ∧
      (∀ r, (r < 60 ∨ 60 + j ≤ r) → t.regs r = z0.regs r) ∧
      sl = 2 * j ∧ ml ≤ max 10 (max (k * R + j) sk.bSub) := by
    intro j; induction j with
    | zero => intro _; exact ⟨rfl, fun _ h ↦ by omega, fun _ _ ↦ rfl, rfl, Nat.zero_le _⟩
    | succ j ihj =>
      intro hj; obtain ⟨hmj, hlj, hpj, hsj, hmj'⟩ := ihj (by omega)
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rcases hrl : (loadRegsProg 60 33 10 j).exec inp z0 with ⟨t1, sl1, ml1⟩
      rw [hrl] at hmj hlj hpj hsj hmj'; dsimp only at hmj hlj hpj hsj hmj' ⊢
      have h33 : t1.regs 33 = k * R := by rw [hpj 33 (Or.inl (by omega))]; simp [z0]
      simp only [
        h33, hmj]
      have hmemj : z0.mem 10 (k * R + j) = sk.subSt.regs j := by
        simp only [z0, RAMState.setReg_mem]; exact sk.hregs_saved j (by omega)
      rw [hmemj]; have hle_j : sk.subSt.regs j ≤ sk.bSub := sk.hsub_regs_le j
      refine ⟨trivial, fun r hr ↦ ?_, fun r hr ↦ ?_, by omega, by omega⟩
      · by_cases hrj : r = j
        · subst hrj; simp
        · rw [RAMState.setReg_regs_ne _ (by omega)]; exact hlj r (by omega)
      · rw [RAMState.setReg_regs_ne _ (by omega)]; exact hpj r (by omega)
  have hLoadR := hLoad R le_rfl
  rcases hrL : (loadRegsProg 60 33 10 R).exec inp z0 with ⟨z1, sL, mL⟩
  rw [hrL] at hLoadR; dsimp only at hLoadR
  obtain ⟨hz1_mem, hz1_sub, hz1_pres, hsL, hmL⟩ := hLoadR
  have hz1_allRegs : ∀ r, z1.regs (60 + r) = sk.subSt.regs r := fun r ↦ by
    by_cases hr : r < R
    · exact hz1_sub r hr
    · rw [hz1_pres (60 + r) (Or.inr (by omega))]
      simp only [z0, RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 36),
        RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 35),
        RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 34),
        RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 33),
        RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 37),
        RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 32)]
      rw [hzhi r (by omega), sk.hregs_zero r (by omega)]
  have hEmb := RAMProg.exec_embedSubBank3 E.next 60 34 36 35
    (by decide) (by decide) (by decide) inp_k inp sk.subSt z1 hz1_allRegs
    (fun b a ↦ by
      rw [hz1_pres 34 (Or.inl (by omega)), hz1_mem]
      simp only [z0, RAMState.setReg_mem, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 36),
        RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35)]
      exact sk.hmem_slice b a)
    (by rw [hz1_pres 36 (Or.inl (by omega))]; simp [z0])
    (fun b hb ↦ by
      simp only [inp_k, inp, encodeDBQuery_eq, RAMInput.bankLen_eq]
      rcases b with _ | _ | _ | _ | _ <;> first | rfl | exact absurd rfl hb)
    (fun a ↦ by rw [hz1_pres 35 (Or.inl (by omega)), hz1_mem]; simp [z0, h100k a])
    (fun b hb a ↦ by
      simp only [inp_k, inp, encodeDBQuery_eq, RAMInput.read_eq]
      rcases b with _ | _ | _ | _ | _ <;> first | rfl | exact absurd rfl hb)
    (fun b' ↦ by
      rw [hz1_pres 35 (Or.inl (by omega)), hz1_pres 34 (Or.inl (by omega))]
      simp only [z0, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 36),
        RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 36),
        RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35)]
      have := pair_slice_gt m k b'; omega)
    (by
      rw [hz1_pres 35 (Or.inl (by omega)), hz1_pres 34 (Or.inl (by omega))]
      simp only [z0, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 36),
        RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 36),
        RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35)]
      omega)
  rcases hrE : embNext.exec inp z1 with ⟨z2, sE, mE⟩
  dsimp only at hEmb; rw [hnx, hrE] at hEmb; dsimp only at hEmb
  have hz1_34 : z1.regs 34 = m + 100 + k := by rw [hz1_pres 34 (Or.inl (by omega))]; simp [z0]
  rw [hz1_34] at hEmb
  obtain ⟨hz2_sub, hz2_lo, hz2_sl, hz2_other, hsE_lo, hsE_hi, hmE⟩ := hEmb
  have hsub'_bounds := RAMProg.state_le_max_exec E.next inp_k sk.subSt sk.bSub
    sk.hsub_regs_le sk.hsub_mem_le
  rw [hnx] at hsub'_bounds; dsimp only at hsub'_bounds
  set bSub' := max sk.bSub mn
  have hSave : ∀ j ≤ R,
      let (t, sv, mv) := (saveRegsProg 60 33 10 j).exec inp z2
      t.regs = z2.regs ∧ (∀ r < j, t.mem 10 (k * R + r) = subSt'.regs r) ∧
      (∀ b a, (b ≠ 10 ∨ a < k * R ∨ k * R + j ≤ a) → t.mem b a = z2.mem b a) ∧
      sv = 2 * j ∧ mv ≤ max 10 (max (k * R + j) bSub') := by
    intro j; induction j with
    | zero => intro _; exact ⟨rfl, fun _ h ↦ by omega, fun _ _ _ ↦ rfl, rfl, Nat.zero_le _⟩
    | succ j ihj =>
      intro hj; obtain ⟨hrj, hmj, hpj, hsj, hmvj⟩ := ihj (by omega)
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rcases hrs : (saveRegsProg 60 33 10 j).exec inp z2 with ⟨t1, sv1, mv1⟩
      rw [hrs] at hrj hmj hpj hsj hmvj; dsimp only at hrj hmj hpj hsj hmvj ⊢
      have h33 : t1.regs 33 = k * R := by
        rw [hrj, hz2_lo 33 (by omega), hz1_pres 33 (Or.inl (by omega))]; simp [z0]
      have h60j : t1.regs (60 + j) = subSt'.regs j := by rw [hrj]; exact hz2_sub j
      simp only [
        h33, h60j]
      have hle_j : subSt'.regs j ≤ bSub' := hsub'_bounds.1 j
      refine ⟨hrj, fun r hr ↦ ?_, fun b a hba ↦ ?_, by omega, by omega⟩
      · simp only [RAMState.setMem_eq]; by_cases hrj' : r = j
        · subst hrj'; simp
        · simp [hrj', hmj r (by omega)]
      · simp only [RAMState.setMem_eq, show ¬ (b = 10 ∧ a = k * R + j) by omega, ↓reduceIte]
        exact hpj b a (by omega)
  have hSaveR := hSave R le_rfl
  rcases hrS : (saveRegsProg 60 33 10 R).exec inp z2 with ⟨z3, sS, mS⟩
  rw [hrS] at hSaveR; dsimp only at hSaveR
  obtain ⟨hz3_regs, hz3_saved, hz3_other, hsS, hmS⟩ := hSaveR
  have hsub'_zero : ∀ r ≥ R, subSt'.regs r = 0 := fun r hr ↦ by
    have := E.next.exec_preserves_regs_ge inp_k sk.subSt R
      (le_trans (le_max_right _ _) (le_max_left _ _)) r hr
    rw [hnx] at this; exact this.trans (sk.hregs_zero r hr)
  have hz3_reg : ∀ r < 60, z3.regs r = z0.regs r := fun r hr ↦ by
    rw [hz3_regs, hz2_lo r hr, hz1_pres r (Or.inl hr)]
  have hz3_sub : ∀ r, z3.regs (60 + r) = subSt'.regs r := fun r ↦ by rw [hz3_regs]; exact hz2_sub r
  have hz3_pres : ∀ b, b ≠ 10 → (∀ b', b ≠ Nat.pair (m + 100 + k) b') →
      ∀ a, z3.mem b a = z.mem b a := fun b hb10 hbn a ↦ by
    rw [hz3_other b a (Or.inl hb10), hz2_other b a hbn, hz1_mem]; simp [z0]
  have hz3_other_i : ∀ i < m, i ≠ k →
      z3.mem 12 i = z.mem 12 i ∧ z3.mem 13 i = z.mem 13 i ∧
      (∀ r < R, z3.mem 10 (i * R + r) = z.mem 10 (i * R + r)) ∧
      (∀ b a, z3.mem (Nat.pair (m + 100 + i) b) a = z.mem (Nat.pair (m + 100 + i) b) a) :=
    fun i hi hne ↦
      ⟨hz3_pres 12 (by decide) (fun b' ↦ by have := pair_slice_gt m k b'; omega) i,
       hz3_pres 13 (by decide) (fun b' ↦ by have := pair_slice_gt m k b'; omega) i,
       fun r hr ↦ by
         have hdisj : i * R + r < k * R ∨ k * R + R ≤ i * R + r := by
           rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
           · left; have := Nat.mul_le_mul_right R (show i + 1 ≤ k by omega)
             have : (i + 1) * R = i * R + R := by ring
             omega
           · right; have := Nat.mul_le_mul_right R (show k + 1 ≤ i by omega)
             have : (k + 1) * R = k * R + R := by ring
             omega
         rw [hz3_other 10 (i * R + r) (Or.inr hdisj),
           hz2_other 10 (i * R + r) (fun b' ↦ by have := pair_slice_gt m k b'; omega),
           hz1_mem]; simp [z0],
       fun b a ↦ hz3_pres _ (by have := pair_slice_gt m i b; omega)
         (fun b' heq ↦ hne (by have := (Nat.pair_eq_pair.mp heq).1; omega)) a⟩
  set sPre := 11 + sL + sE + sS
  set sb_val := sPre + 4
  set base' := inp.baseBound + (tHost + (s1 + sb_val)) + 2
  have hbase'3 : 3 ≤ base' := by omega
  have hwb := fun a ha ↦ altJoin_wb E hbase'3 (a := a) ha
  have hkR : k * R + R ≤ base' ^ (altJoinRAM E).wExp := host_word_bound hbase'3 (by
    have := Nat.mul_le_mul (show k + 1 ≤ base' + 2 by omega) (show R ≤ E.regBound + 1 by omega)
    have : (k + 1) * R = k * R + R := by ring
    omega)
  have hkR0 : k * R ≤ base' ^ (altJoinRAM E).wExp := (Nat.le_add_right _ _).trans hkR
  have hR_le : R ≤ base' ^ (altJoinRAM E).wExp := (Nat.le_add_left R (k * R)).trans hkR
  have hbb_eq : (encodeDBQuery (D, q)).baseBound = inp.baseBound := rfl
  have hmn' : mn ≤ base' ^ E.wExp :=
    hmn_le.trans (Nat.pow_le_pow_left (by have := sk.htSub_le; omega) _)
  have hbSub_le' : sk.bSub ≤ base' ^ E.wExp :=
    sk.hbSub_le.trans (Nat.pow_le_pow_left (by have := sk.htSub_le; rw [hbb_eq] at *; omega) _)
  have hbSub'_le : bSub' ≤ base' ^ E.wExp := max_le hbSub_le' hmn'
  have hpow_mono : base' ^ E.wExp ≤ base' ^ (altJoinRAM E).wExp :=
    Nat.pow_le_pow_right (by omega) (by rw [altJoinRAM_wExp]; omega)
  have hmE' : mE ≤ base' ^ (altJoinRAM E).wExp :=
    hmE.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right (max_le_max_left _ (by omega)) 2)
      2).trans (embed_word_bound hbase'3 (by omega) hmn'))
  have hmL' : mL ≤ base' ^ (altJoinRAM E).wExp :=
    hmL.trans (max_le (hwb _ (by omega)) (max_le hkR (hbSub_le'.trans hpow_mono)))
  have hmS' : mS ≤ base' ^ (altJoinRAM E).wExp :=
    hmS.trans (max_le (hwb _ (by omega)) (max_le hkR (hbSub'_le.trans hpow_mono)))
  have hbl3 : inp_k.bankLen 3 ≤ base' := by have := inp_k.bankLen_le_baseBound 3; omega
  have hpre_z3 : ∃ mPre, mPre ≤ base' ^ (altJoinRAM E).wExp ∧
      (altJoinStep1_body1 E).exec inp (z.setReg 32 k) =
        let (t', st', mt') := (altJoinStep1_tail E).exec inp z3
        (t', sPre + st', max mPre mt') := by
    rcases hTail : (altJoinStep1_tail E).exec inp z3 with ⟨t', st', mt'⟩
    dsimp [-ne_eq, altJoinStep1_body1, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 37),
      RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 32), hz25, hLk, hAct, ite_true,
      show ((1 : ℕ) ≠ 0) = True by decide,
      RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 37),
      RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33),
      RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 34),
      RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 35),
      RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 33),
      RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 37),
      RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 32), hz3, h11k]
    rw [show (((((z.setReg 32 k).setReg 37 c).setReg 33 (k * R)).setReg 34
      (m + 100 + k)).setReg 35 (100 + k)).setReg 36 (inp_k.bankLen 3) = z0 from rfl,
      hrL]; dsimp only
    rw [show E.next.embedSubBank3 60 (.reg 34) 36 (.reg 35) = embNext from rfl, hrE]; dsimp only
    rw [hrS]; dsimp only; rw [hTail]; dsimp only
    refine ⟨max (max (max 12 k) c) (max (max 1 (max c c)) (max (max (k * R) (max k R))
      (max (max (m + 100 + k) (max (max (m + 100) (max m 100)) k))
        (max (max (100 + k) (max 100 k))
          (max (max (max 11 k) (inp_k.bankLen 3)) (max mL (max mE mS))))))), ?_, ?_⟩
    · repeat' first | exact hmE' | exact hmL' | exact hmS' | exact hkR0 | exact hR_le |
        apply max_le | exact hwb _ (by omega)
    · exact Prod.ext rfl (Prod.ext (by dsimp only [sPre]; omega) (by simp only [max_assoc]; rfl))
  rcases hpre_z3 with ⟨mPre, hmPre, hpre_z3⟩
  exact ⟨z3, sPre, mPre, by omega, by omega, hmPre, hpre_z3,
    ⟨by rw [hz3_reg 0 (by omega)]; simp [z0, hz0], by rw [hz3_reg 1 (by omega)]; simp [z0, hz1],
     by rw [hz3_reg 2 (by omega)]; simp [z0, hz2], by rw [hz3_reg 3 (by omega)]; simp [z0, hz3],
     by rw [hz3_reg 25 (by omega)]; simp [z0, hz25], by rw [hz3_reg 26 (by omega)]; simp [z0, hz26],
     fun r hr ↦ by rw [hz3_sub r]; exact hsub'_zero r hr⟩,
    by rw [hz3_reg 32 (by omega)]; simp [z0], hz3_sub, hz3_saved,
    fun b a ↦ by
      have hgt := pair_slice_gt m k b
      rw [hz3_other _ a (Or.inl (by omega)), hz2_sl b a],
    hz3_pres, hz3_other_i, hsub'_zero, hsub'_bounds.1, hsub'_bounds.2, hbSub'_le⟩
private theorem altJoinStep1_iter {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (dSubMax : ℕ)
    (hFull : ∀ i (hi : i < q.splitAlt.length),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Nodup ∧ full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ p, p ∈ full ↔ p ∈ D.rpqEvalNat (q.splitAlt[i]'hi))
    (st z : RAMState) (tHost s1 k : ℕ) (emitted : Finset (ℕ × ℕ))
    (hInv : AltJoinInv E D q dSubMax st tHost emitted) (hmode0 : st.regs 30 = 0)
    (hk_m : k < q.splitAlt.length)
    (hz0 : z.regs 0 = D.numVerts) (hz1 : z.regs 1 = Fintype.card Sym + 1)
    (hz2 : z.regs 2 = q.nodeCount) (hz3 : z.regs 3 = q.splitAlt.length)
    (hz25 : z.regs 25 = st.regs 25) (hz26 : z.regs 26 = st.regs 26)
    (hzhi : ∀ r ≥ E.regBound, z.regs (60 + r) = 0)
    (h11k : z.mem 11 k = (encodeDBQuery (D, q.splitAlt[k]'hk_m)).bankLen 3)
    (h100k : ∀ a, z.mem (100 + k) a = (encodeDBQuery (D, q.splitAlt[k]'hk_m)).read 3 a)
    (hzk_eq : z.mem 12 k = st.mem 12 k ∧ z.mem 13 k = st.mem 13 k ∧
      (∀ r < E.regBound, z.mem 10 (k * E.regBound + r) = st.mem 10 (k * E.regBound + r)) ∧
      (∀ b a, z.mem (Nat.pair (q.splitAlt.length + 100 + k) b) a =
        st.mem (Nat.pair (q.splitAlt.length + 100 + k) b) a))
    (sk : AltSubState E D q dSubMax k hk_m z (tHost + s1)) :
    let inp := encodeDBQuery (D, q)
    let N := D.numVerts; let K := Fintype.card Sym + 1
    let L := q.nodeCount; let m := q.splitAlt.length
    let c := st.regs 25; let R := E.regBound
    let (z', sb, mb) := (altJoinStep1_body1 E).exec inp (z.setReg 32 k)
    z'.regs 0 = N ∧ z'.regs 1 = K ∧ z'.regs 2 = L ∧ z'.regs 3 = m ∧
    z'.regs 25 = c ∧ z'.regs 26 = st.regs 26 ∧
    (∀ r ≥ R, z'.regs (60 + r) = 0) ∧
    (∀ b, b ≠ 10 → b ≠ 12 → b ≠ 13 → (∀ b', b ≠ Nat.pair (m + 100 + k) b') →
      ∀ a, z'.mem b a = z.mem b a) ∧
    (∀ i < m, i ≠ k → z'.mem 12 i = z.mem 12 i ∧ z'.mem 13 i = z.mem 13 i ∧
      (∀ r < R, z'.mem 10 (i * R + r) = z.mem 10 (i * R + r)) ∧
      (∀ b a, z'.mem (Nat.pair (m + 100 + i) b) a = z.mem (Nat.pair (m + 100 + i) b) a)) ∧
    Nonempty (AltSubState E D q dSubMax k hk_m z' (tHost + (s1 + sb))) ∧
    c ≤ z'.mem 12 k ∧ (c = 0 → 1 ≤ z'.mem 12 k) ∧
    (1 ≤ c → ∀ s' : AltSubState E D q dSubMax k hk_m z' (tHost + (s1 + sb)),
      (∀ v, (c - 1, v) ∈ s'.prod → v ∈ bankSlice st 15 0 (st.regs 26) ∨
        (c - 1, v) ∈ emitted ∨ (z'.mem 12 k = c ∧ v = z'.mem 13 k)) ∧
      (z'.mem 12 k = c → (s'.prod.filter (fun p ↦ p.1 == c - 1)).length =
        (emitted.filter (fun p ↦ p.1 = c - 1)).card + 1) ∧
      (c < z'.mem 12 k → ∀ v, (c - 1, v) ∈ s'.prod ++ s'.rem →
        v ∈ bankSlice st 15 0 (st.regs 26) ∨ (c - 1, v) ∈ emitted)) ∧
    (c = 0 → ∀ s' : AltSubState E D q dSubMax k hk_m z' (tHost + (s1 + sb)),
      (z'.mem 12 k = N + 1 → s'.prod = []) ∧
      (z'.mem 12 k ≤ N → s'.prod = [(z'.mem 12 k - 1, z'.mem 13 k)])) ∧
    sb ≤ 3 * dSubMax + 4 * R + 27 ∧
    mb ≤ (inp.baseBound + (tHost + (s1 + sb)) + 2) ^ (altJoinRAM E).wExp := by
  dsimp only
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts; set K := Fintype.card Sym + 1
  set L := q.nodeCount; set m := q.splitAlt.length
  set c := st.regs 25; set R := E.regBound
  have hm_le_L : m ≤ L := RE.splitAlt_length_le q
  have hL_le_B : L ≤ inp.baseBound := nodeCount_le_baseBound D q
  have hN_le_B : N ≤ inp.baseBound := numVerts_le_baseBound D q
  have hLk : z.mem 12 k = st.mem 12 k := hzk_eq.1
  obtain ⟨sk_inv⟩ := hInv.hsubs k hk_m
  have hLk_le : st.mem 12 k ≤ N + 1 := sk_inv.hL_le
  have hsk_agree : sk.prod = sk_inv.prod :=
    (AltSubState.prod_rem_eq_of_agree sk sk_inv hzk_eq.2.2.1 hzk_eq.1 hzk_eq.2.2.2).2.2
  by_cases hAct : st.mem 12 k = c
  · have hck_leN : st.mem 12 k ≤ N := by
      rcases hInv.hmode0 hmode0 with ⟨hc0, _⟩ | ⟨_, hcN, _⟩ <;> omega
    have hzk_leN : z.mem 12 k ≤ N := by rwa [hLk]
    have hfuel_pos : 1 ≤ sk.remFuel := sk.hfuel_pos hzk_leN
    set inp_k := encodeDBQuery (D, q.splitAlt[k]'hk_m)
    have hnx_spec := E.runTrace_step_spec inp_k sk.remFuel sk.tSub sk.subSt hfuel_pos
      (sk.htrace_wb hzk_leN)
    rcases htr : E.runTrace inp_k sk.remFuel sk.subSt with ⟨trItems, trDMax, trFst, trDone⟩
    rcases hnx : E.next.exec inp_k sk.subSt with ⟨subSt', sn, mn⟩
    have htr_items : trItems = sk.rem := by simpa [htr, inp_k] using sk.htrace_items hzk_leN
    have htr_done : trDone = true := by simpa [htr, inp_k] using sk.htrace_done hzk_leN
    rw [htr, hnx, htr_items] at hnx_spec; dsimp only at hnx_spec
    have hsn_le : 1 + sn ≤ dSubMax :=
      hnx_spec.1.trans (by simpa [htr, inp_k] using sk.htrace_delay hzk_leN)
    obtain ⟨z3, sPre, mPre, hsb_le, hsn_sb, hmPre, hpre_z3, hz3_core_regs, hz3_32, hz3_sub,
      hz3_saved, hz3_slice, hz3_pres, hz3_other_i, hsub'_zero, hsub'_regs, hsub'_mem, hbSub'_le⟩ :=
      altJoinStep1_active_pre E D q dSubMax st z tHost s1 k hk_m hz0 hz1 hz2 hz3 hz25 hz26 hzhi
        h11k h100k hLk hAct hInv.hc_le sk subSt' sn mn hnx hsn_le hnx_spec.2.1
    set sb_val := sPre + 4
    set base' := inp.baseBound + (tHost + (s1 + sb_val)) + 2
    have hwb := fun a ha ↦ altJoin_wb E (show 3 ≤ base' by omega) (a := a) ha
    -- Split on `sk.rem`
    cases hrem_eq : sk.rem with
    | nil =>
      have hhas0 : subSt'.regs E.hasItemReg = 0 := (hnx_spec.2.2 htr_done).1 hrem_eq
      set zF := (z3.setMem 12 k (N + 1)).setMem 13 k 0
      have hbody_eq : ((altJoinStep1_body1 E).exec inp (z.setReg 32 k)).1 = zF ∧
          ((altJoinStep1_body1 E).exec inp (z.setReg 32 k)).2.1 = sb_val ∧
          ((altJoinStep1_body1 E).exec inp (z.setReg 32 k)).2.2 ≤ base' ^ (altJoinRAM E).wExp := by
        rw [hpre_z3]
        dsimp [-ne_eq, altJoinStep1_tail, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        simp only [hz3_sub E.hasItemReg, hhas0, show ((0 : ℕ) ≠ 0) = False by decide, ite_false,
          hz3_32, hz3_core_regs.1]
        refine ⟨rfl, by omega, ?_⟩
        repeat' first | exact hmPre | apply max_le | exact hwb _ (by omega)
      rw [hbody_eq.1, hbody_eq.2.1]
      obtain ⟨hsubF, hsubF_prod, hsubF_rem⟩ :
          ∃ s : AltSubState E D q dSubMax k hk_m zF (tHost + (s1 + sb_val)),
            s.prod = sk.prod ∧ s.rem = [] :=
        ⟨{ subSt := subSt', prod := sk.prod, rem := [], remFuel := sk.remFuel,
           tSub := sk.tSub + 1 + sn, bSub := max sk.bSub mn,
           hsplit := by rw [← hrem_eq]; exact sk.hsplit,
           hregs_saved := fun r hr ↦ by
             simp only [zF, RAMState.setMem_eq, show (10 : ℕ) ≠ 13 by decide,
               show (10 : ℕ) ≠ 12 by decide, false_and, ↓reduceIte]; exact hz3_saved r hr,
           hregs_zero := hsub'_zero,
           hmem_slice := fun b a ↦ by
             change zF.mem (Nat.pair (m + 100 + k) b) a = subSt'.mem b a
             have hgt := pair_slice_gt m k b
             simp only [zF, RAMState.setMem_eq, show Nat.pair (m + 100 + k) b ≠ 13 by omega,
               show Nat.pair (m + 100 + k) b ≠ 12 by omega, false_and, ↓reduceIte]
             exact hz3_slice b a,
           hsub_regs_le := hsub'_regs, hsub_mem_le := hsub'_mem,
           hbSub_le := hbSub'_le, htSub_le := by have := sk.htSub_le; omega,
           htrace_items := fun h ↦ by simp [zF, RAMState.setMem_eq] at h; omega,
           htrace_done := fun h ↦ by simp [zF, RAMState.setMem_eq] at h; omega,
           htrace_delay := fun h ↦ by simp [zF, RAMState.setMem_eq] at h; omega,
           htrace_wb := fun h ↦ by simp [zF, RAMState.setMem_eq] at h; omega,
           hL_le := by simp [zF, RAMState.setMem_eq, N], hR_le := by simp [zF, RAMState.setMem_eq],
           hfuel_pos := fun h ↦ by simp [zF, RAMState.setMem_eq] at h; omega,
           hdone_rem := fun _ ↦ rfl, hzero_prod := fun h ↦ by simp [zF, RAMState.setMem_eq] at h,
           hpos_prod := fun _ h ↦ by simp [zF, RAMState.setMem_eq] at h; omega,
           hdone_prod := fun _ p hp ↦ by
             have h25zF : zF.regs 25 = c := hz3_core_regs.2.2.2.2.1
             rw [h25zF]; by_cases hc0 : c = 0
             · rw [sk.hzero_prod (by omega)] at hp; simp at hp
             · obtain ⟨init, hpeq, hlt⟩ := sk.hpos_prod (by omega) (by omega)
               rw [hpeq, List.mem_append, List.mem_singleton] at hp
               rcases hp with hi' | rfl
               · have := hlt p hi'; rw [hz25] at this; omega
               · simp only [hLk, hAct]; omega }, rfl, rfl⟩
      refine ⟨hz3_core_regs.1, hz3_core_regs.2.1, hz3_core_regs.2.2.1, hz3_core_regs.2.2.2.1,
        hz3_core_regs.2.2.2.2.1, hz3_core_regs.2.2.2.2.2.1, hz3_core_regs.2.2.2.2.2.2,
        fun b hb10 hb12 hb13 hbn a ↦ by
          simp only [zF, RAMState.setMem_eq, hb13, hb12, false_and, ↓reduceIte]
          exact hz3_pres b hb10 hbn a,
        fun i hi hne ↦ ⟨by simp [zF, RAMState.setMem_eq, hne, (hz3_other_i i hi hne).1],
          by simp [zF, RAMState.setMem_eq, hne, (hz3_other_i i hi hne).2.1],
          fun r hr ↦ by
            simp only [zF, RAMState.setMem_eq, show (10 : ℕ) ≠ 13 by decide,
              show (10 : ℕ) ≠ 12 by decide, false_and, ↓reduceIte]
            exact (hz3_other_i i hi hne).2.2.1 r hr,
          fun b a ↦ by
            have hgt := pair_slice_gt m i b
            simp only [zF, RAMState.setMem_eq, show Nat.pair (m + 100 + i) b ≠ 13 by omega,
              show Nat.pair (m + 100 + i) b ≠ 12 by omega, false_and, ↓reduceIte]
            exact (hz3_other_i i hi hne).2.2.2 b a⟩,
        ⟨hsubF⟩, by simp [zF, RAMState.setMem_eq]; omega, fun _ ↦ by simp [zF, RAMState.setMem_eq],
        fun hc1 s' ↦ ?_, fun hc0 s' ↦ ?_, hsb_le, hbody_eq.2.2⟩
      · have hagree := AltSubState.prod_rem_eq_of_agree s' hsubF
          (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl)
        have hprod' : s'.prod = sk_inv.prod := (hagree.2.2.trans hsubF_prod).trans hsk_agree
        have hrem' : s'.rem = [] := hagree.2.1.trans hsubF_rem
        rcases hInv.hmode0 hmode0 with ⟨hc0, _⟩ | ⟨_, _, _, hm0⟩
        · omega
        · have hmem_c := (hm0 k hk_m sk_inv).1
          refine ⟨fun v hv ↦ by
            rw [hprod'] at hv; rcases hmem_c v hv with hX | hEm
            · exact Or.inl hX
            · exact Or.inr (Or.inl hEm),
            fun heq ↦ by simp [zF, RAMState.setMem_eq] at heq; omega,
            fun _ v hv ↦ by rw [hprod', hrem', List.append_nil] at hv; exact hmem_c v hv⟩
      · have hagree := AltSubState.prod_rem_eq_of_agree s' hsubF
          (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl)
        have hprod0 : s'.prod = [] := (hagree.2.2.trans hsubF_prod).trans (sk.hzero_prod (by omega))
        exact ⟨fun _ ↦ hprod0, fun hle ↦ by simp [zF, RAMState.setMem_eq] at hle⟩
    | cons p rest =>
      obtain ⟨hhas_ne, hp_eq, hrest_items, hrest_delay, hrest_done, hrest_wb⟩ :=
        (hnx_spec.2.2 htr_done).2 p rest hrem_eq
      have hp_ans : p ∈ D.rpqEvalNat (q.splitAlt[k]'hk_m) := by
        have hmem_f : p ∈ sk.prod ++ sk.rem := by rw [hrem_eq]; simp
        rw [sk.hsplit] at hmem_f; exact (hFull k hk_m).2.2 p |>.mp hmem_f
      have hp_lt : p.1 < N ∧ p.2 < N :=
        ⟨(AdjGraphDB.mem_rpqEvalNat_iff D _ p.1 p.2).mp hp_ans |>.1,
         (AdjGraphDB.mem_rpqEvalNat_iff D _ p.1 p.2).mp hp_ans |>.2.1⟩
      have hp1_ge_c : c ≤ p.1 + 1 := by
        by_cases hc0 : c = 0
        · omega
        · obtain ⟨init, hpeq, _⟩ := sk.hpos_prod (by omega) hzk_leN
          have hpw : (sk.prod ++ sk.rem).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
            rw [sk.hsplit]; exact (hFull k hk_m).2.1
          have hge := (semiSorted_bounds_of_snoc hpw hpeq).1 p (by rw [hrem_eq]; simp)
          rw [hLk, hAct] at hge; omega
      set zF := (z3.setMem 12 k (p.1 + 1)).setMem 13 k p.2
      have hbody_eq : ((altJoinStep1_body1 E).exec inp (z.setReg 32 k)).1 = zF ∧
          ((altJoinStep1_body1 E).exec inp (z.setReg 32 k)).2.1 = sb_val ∧
          ((altJoinStep1_body1 E).exec inp (z.setReg 32 k)).2.2 ≤ base' ^ (altJoinRAM E).wExp := by
        rw [hpre_z3]
        dsimp [-ne_eq, altJoinStep1_tail, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]
        simp only [hz3_sub E.hasItemReg, eq_true hhas_ne, ite_true,
          hz3_32, hz3_sub E.outFstReg, hz3_sub E.outSndReg,
          show subSt'.regs E.outFstReg = p.1 from congrArg Prod.fst hp_eq,
          show subSt'.regs E.outSndReg = p.2 from congrArg Prod.snd hp_eq]
        have hhas_le : subSt'.regs E.hasItemReg ≤ base' ^ (altJoinRAM E).wExp :=
          (hsub'_regs E.hasItemReg).trans (hbSub'_le.trans
            (Nat.pow_le_pow_right (by omega) (by dsimp [altJoinRAM_wExp, altJoinRAM_prep,
              altJoinRAM_next, altJoinRAM_hasItemReg,
              altJoinRAM_outFstReg, altJoinRAM_outSndReg]; omega)))
        refine ⟨rfl, by omega, ?_⟩
        repeat' first | exact hmPre | exact hhas_le | apply max_le | exact hwb _ (by omega)
      rw [hbody_eq.1, hbody_eq.2.1]
      have hrf_pos : 1 ≤ sk.remFuel - 1 := by
        have := E.runTrace_length_lt inp_k (sk.remFuel - 1) subSt' hrest_done; omega
      obtain ⟨hsubF, hsubF_prod, hsubF_rem⟩ :
          ∃ s : AltSubState E D q dSubMax k hk_m zF (tHost + (s1 + sb_val)),
            s.prod = sk.prod ++ [p] ∧ s.rem = rest :=
        ⟨{ subSt := subSt', prod := sk.prod ++ [p], rem := rest, remFuel := sk.remFuel - 1,
           tSub := sk.tSub + 1 + sn, bSub := max sk.bSub mn,
           hsplit := by rw [List.append_assoc, List.singleton_append, ← hrem_eq]; exact sk.hsplit,
           hregs_saved := fun r hr ↦ by
             simp only [zF, RAMState.setMem_eq, show (10 : ℕ) ≠ 13 by decide,
               show (10 : ℕ) ≠ 12 by decide, false_and, ↓reduceIte]; exact hz3_saved r hr,
           hregs_zero := hsub'_zero,
           hmem_slice := fun b a ↦ by
             change zF.mem (Nat.pair (m + 100 + k) b) a = subSt'.mem b a
             have hgt := pair_slice_gt m k b
             simp only [zF, RAMState.setMem_eq, show Nat.pair (m + 100 + k) b ≠ 13 by omega,
               show Nat.pair (m + 100 + k) b ≠ 12 by omega, false_and, ↓reduceIte]
             exact hz3_slice b a,
           hsub_regs_le := hsub'_regs, hsub_mem_le := hsub'_mem,
           hbSub_le := hbSub'_le, htSub_le := by have := sk.htSub_le; omega,
           htrace_items := fun _ ↦ hrest_items, htrace_done := fun _ ↦ hrest_done,
           htrace_delay := fun _ ↦ by
             have htd := sk.htrace_delay hzk_leN; rw [htr] at htd; exact hrest_delay.trans htd,
           htrace_wb := fun _ ↦ hrest_wb,
           hL_le := by simp [zF, RAMState.setMem_eq]; omega,
           hR_le := by simp [zF, RAMState.setMem_eq]; omega, hfuel_pos := fun _ ↦ hrf_pos,
           hdone_rem := fun h ↦ by simp [zF, RAMState.setMem_eq] at h; omega,
           hzero_prod := fun h ↦ by simp [zF, RAMState.setMem_eq] at h,
           hpos_prod := fun _ _ ↦ by
             refine ⟨sk.prod, by simp [zF, RAMState.setMem_eq], fun x hx ↦ ?_⟩
             have h25zF : zF.regs 25 = c := hz3_core_regs.2.2.2.2.1
             rw [h25zF]; by_cases hc0 : c = 0
             · rw [sk.hzero_prod (by omega)] at hx; simp at hx
             · obtain ⟨init, hpeq, hlt⟩ := sk.hpos_prod (by omega) hzk_leN
               rw [hpeq, List.mem_append, List.mem_singleton] at hx
               rcases hx with hi' | rfl
               · have := hlt x hi'; rw [hz25] at this; omega
               · simp only [hLk, hAct]; omega,
           hdone_prod := fun h ↦ by simp [zF, RAMState.setMem_eq] at h; omega }, rfl, rfl⟩
      refine ⟨hz3_core_regs.1, hz3_core_regs.2.1, hz3_core_regs.2.2.1, hz3_core_regs.2.2.2.1,
        hz3_core_regs.2.2.2.2.1, hz3_core_regs.2.2.2.2.2.1, hz3_core_regs.2.2.2.2.2.2,
        fun b hb10 hb12 hb13 hbn a ↦ by
          simp only [zF, RAMState.setMem_eq, hb13, hb12, false_and, ↓reduceIte]
          exact hz3_pres b hb10 hbn a,
        fun i hi hne ↦ ⟨by simp [zF, RAMState.setMem_eq, hne, (hz3_other_i i hi hne).1],
          by simp [zF, RAMState.setMem_eq, hne, (hz3_other_i i hi hne).2.1],
          fun r hr ↦ by
            simp only [zF, RAMState.setMem_eq, show (10 : ℕ) ≠ 13 by decide,
              show (10 : ℕ) ≠ 12 by decide, false_and, ↓reduceIte]
            exact (hz3_other_i i hi hne).2.2.1 r hr,
          fun b a ↦ by
            have hgt := pair_slice_gt m i b
            simp only [zF, RAMState.setMem_eq, show Nat.pair (m + 100 + i) b ≠ 13 by omega,
              show Nat.pair (m + 100 + i) b ≠ 12 by omega, false_and, ↓reduceIte]
            exact (hz3_other_i i hi hne).2.2.2 b a⟩,
        ⟨hsubF⟩, by simp [zF, RAMState.setMem_eq]; omega, fun _ ↦ by simp [zF, RAMState.setMem_eq],
        fun hc1 s' ↦ ?_, fun hc0 s' ↦ ?_, hsb_le, hbody_eq.2.2⟩
      · have hagree := AltSubState.prod_rem_eq_of_agree s' hsubF
          (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl)
        have hprod' : s'.prod = sk_inv.prod ++ [p] := by
          rw [hagree.2.2, hsubF_prod, ← hsk_agree]
        have hrem' : s'.rem = rest := hagree.2.1.trans hsubF_rem
        rcases hInv.hmode0 hmode0 with ⟨hc0, _⟩ | ⟨_, _, _, hm0⟩
        · omega
        · have hm0k := hm0 k hk_m sk_inv
          refine ⟨fun v hv ↦ ?_, fun heq ↦ ?_, fun hgt v hv ↦ ?_⟩
          · rw [hprod', List.mem_append, List.mem_singleton] at hv
            rcases hv with hv | hpv
            · rcases hm0k.1 v hv with hX | hEm
              · exact Or.inl hX
              · exact Or.inr (Or.inl hEm)
            · right; right
              simp only [zF, RAMState.setMem_eq, true_and, ↓reduceIte,
                show (12 : ℕ) ≠ 13 by decide, false_and]
              exact ⟨by have := congrArg Prod.fst hpv; omega, congrArg Prod.snd hpv⟩
          · simp only [zF, RAMState.setMem_eq, show (12 : ℕ) ≠ 13 by decide, false_and,
              ↓reduceIte, true_and] at heq
            rw [hprod', List.filter_append, List.length_append,
              show ([p].filter (fun x ↦ x.1 == c - 1)).length = 1 by
                simp [show p.1 = c - 1 by omega], hm0k.2 hAct]
          · simp only [zF, RAMState.setMem_eq, show (12 : ℕ) ≠ 13 by decide, false_and,
              ↓reduceIte, true_and] at hgt
            rw [hprod', hrem', List.mem_append, List.mem_append, List.mem_singleton] at hv
            rcases hv with (hv | hpv) | hvr
            · exact hm0k.1 v hv
            · have : c - 1 = p.1 := congrArg Prod.fst hpv; omega
            · have hpw : ((sk.prod ++ [p]) ++ rest).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
                rw [← hsubF_prod, ← hsubF_rem, hsubF.hsplit]; exact (hFull k hk_m).2.1
              have := (semiSorted_bounds_of_snoc hpw rfl).1 (c - 1, v) hvr
              dsimp only at this; omega
      · have hagree := AltSubState.prod_rem_eq_of_agree s' hsubF
          (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl)
        have hprod0 : s'.prod = [p] := by
          rw [hagree.2.2, hsubF_prod, sk.hzero_prod (by omega), List.nil_append]
        exact ⟨fun h ↦ by simp [zF, RAMState.setMem_eq] at h; omega, fun _ ↦ by
          rw [hprod0]; simp only [zF, RAMState.setMem_eq, show (12 : ℕ) ≠ 13 by decide,
            false_and, ↓reduceIte, true_and, Nat.add_sub_cancel]⟩
  · -- Inactive sub-enumerator `k`: `st.mem 12 k ≠ c` (`1 ≤ c < st.mem 12 k`), skip
    have hc_pos_lt : 1 ≤ c ∧ c < st.mem 12 k := by
      rcases hInv.hmode0 hmode0 with ⟨hc0, _, hall0⟩ | ⟨hc1, _, hge, _⟩
      · exact absurd (hall0 k hk_m |>.trans hc0.symm) hAct
      · have := hge k hk_m; omega
    set zF := (z.setReg 32 k).setReg 37 (st.mem 12 k)
    have hbody_eq : (altJoinStep1_body1 E).exec inp (z.setReg 32 k) =
        (zF, 3, max (max 12 (max k (st.mem 12 k))) (max (max (st.mem 12 k) c) 0)) := by
      dsimp [-ne_eq, altJoinStep1_body1, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 37),
        RAMState.setReg_regs_ne _ (by decide : (25 : ℕ) ≠ 32), hz25, hLk, hAct,
        ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
      exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    rw [hbody_eq]; dsimp only
    set base' := inp.baseBound + (tHost + (s1 + 3)) + 2
    have hbase'3 : 3 ≤ base' := by omega
    have hsubF : AltSubState E D q dSubMax k hk_m zF (tHost + (s1 + 3)) :=
      sk.mono (by omega) (by simp [zF, hz25]) (fun _ _ ↦ rfl) rfl rfl (fun _ _ ↦ rfl)
    refine ⟨by simp [zF, hz0], by simp [zF, hz1], by simp [zF, hz2], by simp [zF, hz3],
      by simp [zF, hz25], by simp [zF, hz26],
      fun r hr ↦ by simp [zF, show 60 + r ≠ 37 by omega, show 60 + r ≠ 32 by omega, hzhi r hr],
      fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      ⟨hsubF⟩, by simp [zF, hLk]; omega, fun hc0 ↦ by omega,
      fun _ s' ↦ ?_, fun hc0 _ ↦ by omega, by omega, ?_⟩
    · have hagree := AltSubState.prod_rem_eq_of_agree s' sk_inv
        hzk_eq.2.2.1 hzk_eq.1 hzk_eq.2.2.2
      rcases hInv.hmode0 hmode0 with ⟨hc0, _⟩ | ⟨_, _, _, hm0⟩
      · omega
      · have hm0k := hm0 k hk_m sk_inv
        refine ⟨fun v hv ↦ by
          rw [hagree.2.2] at hv; rcases hm0k.1 v hv with hX | hEm
          · exact Or.inl hX
          · exact Or.inr (Or.inl hEm),
          fun heq ↦ by simp [zF, hLk] at heq; omega, fun _ v hv ↦ ?_⟩
        rw [List.mem_append] at hv
        rcases hv with hvp | hvr
        · rw [hagree.2.2] at hvp; exact hm0k.1 v hvp
        · by_cases hdone : st.mem 12 k = N + 1
          · rw [s'.hdone_rem (by simp [zF, hLk, hdone, N])] at hvr; simp at hvr
          · have hleN : zF.mem 12 k ≤ N := by simp [zF, hLk]; omega
            obtain ⟨init, hpeq, _⟩ := s'.hpos_prod (by simp [zF, hLk]; omega) hleN
            have hpw : (s'.prod ++ s'.rem).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
              rw [s'.hsplit]; exact (hFull k hk_m).2.1
            have hge := (semiSorted_bounds_of_snoc hpw hpeq).1 (c - 1, v) hvr
            simp only [zF, RAMState.setReg_mem, hLk] at hge; omega
    · have hc_le_b : c ≤ base' := by have := hInv.hc_le; omega
      repeat' first | apply max_le | exact altJoin_wb E hbase'3 (by omega)
private theorem execFor_succ_zero (r : ℕ) (f : RAMState → RAMState × ℕ × ℕ) (k : ℕ)
    (st z z' : RAMState) (s1 m1 sb mb : ℕ)
    (hrk : RAMProg.execFor r f k 0 st = (z, s1, m1)) (hbk : f (z.setReg r k) = (z', sb, mb)) :
    RAMProg.execFor r f (k + 1) 0 st = (z', s1 + (1 + sb + 0), max m1 (max k (max mb 0))) := by
  rw [RAMProg.execFor_add r f k 1 0 st, hrk, Nat.zero_add]; dsimp only [RAMProg.execFor_zero,
    RAMProg.execFor_succ]; rw [hbk]
/-- Specification of `altJoinStep1Prog E` (Step 1 + `minL` scan): advances every disjunct `i`
with `L[i] = c` by one call to `E.next`, updates `(L[i], R[i])`, computes `minL` in `reg 31`,
preserves all sub-invariants and word bounds, and runs in `O(m * (dSubMax + R))` steps. -/
theorem altJoinStep1Prog_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (dSubMax : ℕ)
    (hFull : ∀ i (hi : i < q.splitAlt.length),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Nodup ∧ full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ p, p ∈ full ↔ p ∈ D.rpqEvalNat (q.splitAlt[i]'hi))
    (st : RAMState) (tHost : ℕ) (emitted : Finset (ℕ × ℕ))
    (hInv : AltJoinInv E D q dSubMax st tHost emitted) (hmode0 : st.regs 30 = 0) :
    let inp := encodeDBQuery (D, q)
    let (st', s, mW) := (altJoinStep1Prog E).exec inp st
    let m := q.splitAlt.length; let c := st.regs 25; let minL := st'.regs 31
    st'.regs 0 = D.numVerts ∧ st'.regs 1 = Fintype.card Sym + 1 ∧
    st'.regs 2 = q.nodeCount ∧ st'.regs 3 = m ∧ st'.regs 25 = c ∧ st'.regs 26 = st.regs 26 ∧
    (∀ r ≥ E.regBound, st'.regs (60 + r) = 0) ∧
    (∀ i (hi : i < m),
      st'.mem 11 i = (encodeDBQuery (D, q.splitAlt[i]'hi)).bankLen 3 ∧
      ∀ a, st'.mem (100 + i) a = (encodeDBQuery (D, q.splitAlt[i]'hi)).read 3 a) ∧
    (∀ v, st'.mem 14 v = st.mem 14 v) ∧ (∀ a, st'.mem 15 a = st.mem 15 a) ∧
    (∀ v, st'.mem 16 v = st.mem 16 v) ∧
    (∀ i (hi : i < m), Nonempty (AltSubState E D q dSubMax i hi st' (tHost + s))) ∧
    c ≤ minL ∧ minL ≤ D.numVerts + 1 ∧ (c = 0 → 1 ≤ minL) ∧
    (∀ i < m, minL ≤ st'.mem 12 i) ∧ (minL ≤ D.numVerts → ∃ i < m, st'.mem 12 i = minL) ∧
    (1 ≤ c →
      (∀ i (hi : i < m) (s' : AltSubState E D q dSubMax i hi st' (tHost + s)),
        (∀ v, (c - 1, v) ∈ s'.prod →
          v ∈ bankSlice st 15 0 (st.regs 26) ∨ (c - 1, v) ∈ emitted ∨
          (st'.mem 12 i = c ∧ v = st'.mem 13 i)) ∧
        (st'.mem 12 i = c →
          (s'.prod.filter (fun p ↦ p.1 == c - 1)).length =
            (emitted.filter (fun p ↦ p.1 = c - 1)).card + 1)) ∧
      (c < minL → ∀ v, (c - 1, v) ∈ D.rpqEvalNat q →
        v ∈ bankSlice st 15 0 (st.regs 26) ∨ (c - 1, v) ∈ emitted)) ∧
    (c = 0 → ∀ i (hi : i < m) (s' : AltSubState E D q dSubMax i hi st' (tHost + s)),
      (∀ v, (minL - 1, v) ∈ s'.prod → st'.mem 12 i = minL ∧ v = st'.mem 13 i) ∧
      (minL ≤ D.numVerts → st'.mem 12 i = minL →
        (s'.prod.filter (fun p ↦ p.1 == minL - 1)).length = 1)) ∧
    s ≤ m * (3 * dSubMax + 4 * E.regBound + 34) + 5 ∧
    mW ≤ (inp.baseBound + (tHost + s) + 2) ^ (altJoinRAM E).wExp := by
  dsimp only
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts; set K := Fintype.card Sym + 1
  set L := q.nodeCount; set m := q.splitAlt.length
  set c := st.regs 25; set R := E.regBound
  have hm_le_L : m ≤ L := RE.splitAlt_length_le q
  have hL_le_B : L ≤ inp.baseBound := nodeCount_le_baseBound D q
  have hN_le_B : N ≤ inp.baseBound := numVerts_le_baseBound D q
  set body1 := altJoinStep1_body1 E
  -- Loop 1 induction over `k = 0 .. m`
  have hLoop1 : ∀ k (hk : k ≤ m),
      let (z, s1, m1) := RAMProg.execFor 32 (body1.exec inp) k 0 st
      z.regs 0 = N ∧ z.regs 1 = K ∧ z.regs 2 = L ∧ z.regs 3 = m ∧
      z.regs 25 = c ∧ z.regs 26 = st.regs 26 ∧
      (∀ r ≥ R, z.regs (60 + r) = 0) ∧
      (∀ b, b ≠ 10 → b ≠ 12 → b ≠ 13 → (∀ i < k, ∀ b', b ≠ Nat.pair (m + 100 + i) b') →
        ∀ a, z.mem b a = st.mem b a) ∧
      (∀ i (hi : i < m), i ≥ k →
        z.mem 12 i = st.mem 12 i ∧ z.mem 13 i = st.mem 13 i ∧
        (∀ r < R, z.mem 10 (i * R + r) = st.mem 10 (i * R + r)) ∧
        (∀ b a, z.mem (Nat.pair (m + 100 + i) b) a = st.mem (Nat.pair (m + 100 + i) b) a)) ∧
      (∀ i (hi : i < m), Nonempty (AltSubState E D q dSubMax i hi z (tHost + s1))) ∧
      (∀ i < k, c ≤ z.mem 12 i ∧ (c = 0 → 1 ≤ z.mem 12 i)) ∧
      (1 ≤ c → ∀ i (hi : i < k)
          (s' : AltSubState E D q dSubMax i (lt_of_lt_of_le hi hk) z (tHost + s1)),
        (∀ v, (c - 1, v) ∈ s'.prod →
          v ∈ bankSlice st 15 0 (st.regs 26) ∨ (c - 1, v) ∈ emitted ∨
          (z.mem 12 i = c ∧ v = z.mem 13 i)) ∧
        (z.mem 12 i = c →
          (s'.prod.filter (fun p ↦ p.1 == c - 1)).length =
            (emitted.filter (fun p ↦ p.1 = c - 1)).card + 1) ∧
        (c < z.mem 12 i → ∀ v, (c - 1, v) ∈ s'.prod ++ s'.rem →
          v ∈ bankSlice st 15 0 (st.regs 26) ∨ (c - 1, v) ∈ emitted)) ∧
      (c = 0 → ∀ i (hi : i < k)
          (s' : AltSubState E D q dSubMax i (lt_of_lt_of_le hi hk) z (tHost + s1)),
        (z.mem 12 i = N + 1 → s'.prod = []) ∧
        (z.mem 12 i ≤ N → s'.prod = [(z.mem 12 i - 1, z.mem 13 i)])) ∧
      s1 ≤ k * (3 * dSubMax + 4 * R + 28) ∧
      m1 ≤ (inp.baseBound + (tHost + s1) + 2) ^ (altJoinRAM E).wExp := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨hInv.hr0, hInv.hr1, hInv.hr2, hInv.hr3, rfl, rfl, hInv.hhi_zero,
        fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
        fun i hi ↦ let ⟨s⟩ := hInv.hsubs i hi; ⟨s.mono (by omega) le_rfl (fun _ _ ↦ rfl) rfl rfl
          (fun _ _ ↦ rfl)⟩,
        fun _ h ↦ by omega, fun _ _ h ↦ by omega, fun _ _ h ↦ by omega, by omega, Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rcases hrk : RAMProg.execFor 32 (body1.exec inp) k 0 st with ⟨z, s1, m1⟩
      rw [hrk] at hprev; dsimp only at hprev
      obtain ⟨hz0, hz1, hz2, hz3, hz25, hz26, hzhi, hzpres, hzge, hzsubs, hzL, hzPhase,
        hzC0, hs1, hm1⟩ := hprev
      have hk_m : k < m := by omega
      have hzk_eq := hzge k hk_m le_rfl
      have h11k : z.mem 11 k = (encodeDBQuery (D, q.splitAlt[k]'hk_m)).bankLen 3 := by
        rw [hzpres 11 (by decide) (by decide) (by decide)
          (fun j _ b' ↦ by have := pair_slice_gt m j b'; omega)]
        exact (hInv.hsubIn k hk_m).1
      have h100k : ∀ a, z.mem (100 + k) a = (encodeDBQuery (D, q.splitAlt[k]'hk_m)).read 3 a := by
        intro a
        rw [hzpres (100 + k) (by omega) (by omega) (by omega)
          (fun j _ b' ↦ by have := pair_slice_gt m j b'; omega)]
        exact (hInv.hsubIn k hk_m).2 a
      obtain ⟨sk⟩ := hzsubs k hk_m
      have hstep_k := altJoinStep1_iter E D q dSubMax hFull st z tHost s1 k emitted hInv hmode0
        hk_m hz0 hz1 hz2 hz3 hz25 hz26 hzhi h11k h100k hzk_eq sk
      rcases hbk : body1.exec inp (z.setReg 32 k) with ⟨z', sb, mb⟩
      dsimp only at hstep_k; rw [show altJoinStep1_body1 E = body1 from rfl, hbk] at hstep_k
      dsimp only at hstep_k
      rw [execFor_succ_zero 32 (body1.exec inp) k st z z' s1 m1 sb mb hrk hbk]; dsimp only
      obtain ⟨hz'0, hz'1, hz'2, hz'3, hz'25, hz'26, hz'hi, hz'pres, hz'oth, hsubK, hLk_ge, hLk_c0,
        hPhaseK, hC0K, hsb_le, hmb_le⟩ := hstep_k
      have hmul_succ : (k + 1) * (3 * dSubMax + 4 * R + 28) =
          k * (3 * dSubMax + 4 * R + 28) + (3 * dSubMax + 4 * R + 28) := by ring
      have hpres_all : ∀ b, b ≠ 10 → b ≠ 12 → b ≠ 13 →
          (∀ i < k + 1, ∀ b', b ≠ Nat.pair (m + 100 + i) b') → ∀ a, z'.mem b a = st.mem b a :=
        fun b hb10 hb12 hb13 hbn a ↦ by
          rw [hz'pres b hb10 hb12 hb13 (hbn k (by omega)) a,
            hzpres b hb10 hb12 hb13 (fun i hi ↦ hbn i (by omega)) a]
      refine ⟨hz'0, hz'1, hz'2, hz'3, hz'25, hz'26, hz'hi, hpres_all,
        fun i hi hge ↦
          ⟨(hz'oth i hi (by omega)).1.trans (hzge i hi (by omega)).1,
           (hz'oth i hi (by omega)).2.1.trans (hzge i hi (by omega)).2.1,
           fun r hr ↦ ((hz'oth i hi (by omega)).2.2.1 r hr).trans
             ((hzge i hi (by omega)).2.2.1 r hr),
           fun b a ↦ ((hz'oth i hi (by omega)).2.2.2 b a).trans
             ((hzge i hi (by omega)).2.2.2 b a)⟩,
        fun i hi ↦ by
          by_cases hik : i = k
          · subst hik; obtain ⟨hs⟩ := hsubK
            exact ⟨hs.mono (by omega) le_rfl (fun _ _ ↦ rfl) rfl rfl (fun _ _ ↦ rfl)⟩
          · obtain ⟨hs⟩ := hzsubs i hi
            exact ⟨hs.mono (by omega) (by rw [hz25, hz'25])
              (hz'oth i hi hik).2.2.1 (hz'oth i hi hik).1 (hz'oth i hi hik).2.1
              (hz'oth i hi hik).2.2.2⟩,
        fun i hi ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · rw [(hz'oth i (by omega) (by omega)).1]; exact hzL i hlt
          · exact ⟨hLk_ge, hLk_c0⟩,
        fun hc1 i hi s' ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · have hoth := hz'oth i (by omega) (by omega)
            obtain ⟨hsi⟩ := hzsubs i (by omega)
            have hagree := AltSubState.prod_rem_eq_of_agree s' hsi hoth.2.2.1 hoth.1 hoth.2.2.2
            rw [hoth.1, hoth.2.1, hagree.2.1, hagree.2.2]; exact hzPhase hc1 i hlt hsi
          · obtain ⟨hsk'⟩ := hsubK
            have hagree := AltSubState.prod_rem_eq_of_agree s' hsk' (fun _ _ ↦ rfl) rfl
              (fun _ _ ↦ rfl)
            rw [hagree.2.1, hagree.2.2]; exact hPhaseK hc1 hsk',
        fun hc0 i hi s' ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · have hoth := hz'oth i (by omega) (by omega)
            obtain ⟨hsi⟩ := hzsubs i (by omega)
            have hagree := AltSubState.prod_rem_eq_of_agree s' hsi hoth.2.2.1 hoth.1 hoth.2.2.2
            rw [hoth.1, hoth.2.1, hagree.2.2]; exact hzC0 hc0 i hlt hsi
          · obtain ⟨hsk'⟩ := hsubK
            have hagree := AltSubState.prod_rem_eq_of_agree s' hsk' (fun _ _ ↦ rfl) rfl
              (fun _ _ ↦ rfl)
            rw [hagree.2.2]; exact hC0K hc0 hsk',
        by omega, max_le (hm1.trans (Nat.pow_le_pow_left (by omega) _))
          (max_le (host_word_bound (by omega)
            ((show k ≤ (inp.baseBound + (tHost + (s1 + (1 + sb + 0))) + 2) + 105 by omega).trans
              (Nat.add_le_add_right (le_trans (by omega)
                (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) 105)))
            (max_le (hmb_le.trans (Nat.pow_le_pow_left
              (by rw [show (encodeDBQuery (D, q)).baseBound = inp.baseBound from rfl]; omega) _))
              (Nat.zero_le _)))⟩
  have hL1 := hLoop1 m le_rfl
  rcases hrL1 : RAMProg.execFor 32 (body1.exec inp) m 0 st with ⟨st1, s1, m1⟩
  rw [hrL1] at hL1; dsimp only at hL1
  obtain ⟨h1_0, h1_1, h1_2, h1_3, h1_25, h1_26, h1_hi, h1_pres, _, h1_subs, h1_L, h1_Phase,
    h1_C0, hs1_le, hm1_le⟩ := hL1
  -- Loop 2: scan `L[0..m-1]` to compute `reg 31 = minL`
  set st2a := st1.setReg 31 (N + 1)
  set body2 := RAMProg.seqList [.load 37 (.lit 12) (.reg 32),
    .ite (.binOp .lt (.reg 37) (.reg 31)) (.assign 31 (.reg 37)) .skip]
  set B2 := max 12 (max (N + 1) m)
  set Inv2 : ℕ → RAMState → Prop := fun k z ↦
    z.regs 0 = N ∧ z.regs 1 = K ∧ z.regs 2 = L ∧ z.regs 3 = m ∧ z.regs 25 = c ∧
    z.regs 26 = st.regs 26 ∧ (∀ r ≥ R, z.regs (60 + r) = 0) ∧ z.mem = st1.mem ∧
    c ≤ z.regs 31 ∧ z.regs 31 ≤ N + 1 ∧ (c = 0 → 1 ≤ z.regs 31) ∧
    (∀ i < k, z.regs 31 ≤ st1.mem 12 i) ∧ (z.regs 31 ≤ N → ∃ i < k, st1.mem 12 i = z.regs 31)
  have hLoop2 := RAMProg.execFor_inv 32 (body2.exec inp) m Inv2 (fun _ ↦ 5) B2
    (fun i hi z hz ↦ by
      rcases hz with ⟨z0, z1, z2, z3, z25, z26, zhi, zmem, zc_le, z31_le, zc0, zmin, zex⟩
      obtain ⟨hs1_i⟩ := h1_subs i hi
      have hLi_le : st1.mem 12 i ≤ N + 1 := hs1_i.hL_le
      have hLi_ge := h1_L i hi
      dsimp [-ne_eq, body2, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self, zmem,
        RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 37),
        RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 32)]
      by_cases hlt : st1.mem 12 i < z.regs 31
      · simp only [hlt, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
        refine ⟨⟨by simp [z0], by simp [z1], by simp [z2], by simp [z3], by simp [z25],
          by simp [z26], fun r hr ↦ by simp [show 60 + r ≠ 31 by omega,
            show 60 + r ≠ 37 by omega, show 60 + r ≠ 32 by omega, zhi r hr],
          zmem, by simp [hLi_ge.1], by simp [hLi_le], fun hc0 ↦ by simp [hLi_ge.2 hc0],
          fun j hj ↦ by
            simp only [RAMState.setReg_regs_self]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
            · exact (le_of_lt hlt).trans (zmin j hltj)
            · exact le_rfl,
          fun _ ↦ ⟨i, by omega, by simp⟩⟩, by omega, by repeat' first | apply max_le | omega⟩
      · simp only [hlt, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
        refine ⟨⟨by simp [z0], by simp [z1], by simp [z2], by simp [z3], by simp [z25],
          by simp [z26], fun r hr ↦ by simp [show 60 + r ≠ 37 by omega,
            show 60 + r ≠ 32 by omega, zhi r hr],
          zmem, by simp [zc_le], by simp [z31_le], fun hc0 ↦ by simp [zc0 hc0],
          fun j hj ↦ by
            simp only [RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 37),
              RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 32)]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
            · exact zmin j hltj
            · omega,
          fun hle ↦ by
            simp only [RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 37),
              RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 32)] at hle ⊢
            obtain ⟨j, hj, heq⟩ := zex hle; exact ⟨j, by omega, heq⟩⟩,
          by omega, by repeat' first | apply max_le | omega⟩)
    st2a ⟨by simp [st2a, h1_0], by simp [st2a, h1_1], by simp [st2a, h1_2], by simp [st2a, h1_3],
      by simp [st2a, h1_25], by simp [st2a, h1_26],
      fun r hr ↦ by simp [st2a, show 60 + r ≠ 31 by omega, h1_hi r hr],
      rfl, by simpa [st2a] using hInv.hc_le, by simp [st2a], fun _ ↦ by simp [st2a],
      fun _ h ↦ by omega, fun h ↦ by simp [st2a] at h⟩
  rcases hrL2 : RAMProg.execFor 32 (body2.exec inp) m 0 st2a with ⟨st2, s2, m2⟩
  rw [hrL2] at hLoop2; dsimp only at hLoop2
  obtain ⟨⟨h2_0, h2_1, h2_2, h2_3, h2_25, h2_26, h2_hi, h2_mem, hc_le_min, hmin_le, hc0_min,
    hmin_all, hmin_ex⟩, hs2_le, hm2_le⟩ := hLoop2
  rw [show (Finset.range m).sum (fun _ ↦ 5) = 5 * m by simp; ring] at hs2_le
  have hFullExec : (altJoinStep1Prog E).exec inp st = (st2, (1 + s1) + (2 + (1 + s2)),
      max (max m m1) (max (max (N + 1) (max N 1)) (max m m2))) := by
    have hseq : ∀ (a b : RAMProg) (s : RAMState), (RAMProg.seq a b).exec inp s =
        let r1 := a.exec inp s; let r2 := b.exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
    change (RAMProg.seq (.forRange 32 (.reg 3) body1)
      (RAMProg.seq (.assign 31 (.binOp .add (.reg 0) (.lit 1)))
        (.forRange 32 (.reg 3) body2))).exec inp st = _
    rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hInv.hr3, hrL1]; dsimp only [RAMBinOp.eval_def]
    rw [h1_0, show st1.setReg 31 (N + 1) = st2a from rfl]
    simp only [st2a, RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 31), h1_3, hrL2]; rfl
  rw [hFullExec]; dsimp only
  set sTot := (1 + s1) + (2 + (1 + s2))
  have hsubs2 : ∀ i (hi : i < m),
      Nonempty (AltSubState E D q dSubMax i hi st2 (tHost + sTot)) := fun i hi ↦
    let ⟨s⟩ := h1_subs i hi
    ⟨s.mono (by omega) (by rw [h1_25, h2_25])
      (fun _ _ ↦ by rw [h2_mem]) (by rw [h2_mem]) (by rw [h2_mem]) (fun _ _ ↦ by rw [h2_mem])⟩
  have hp0 : ∀ b, b ≠ 10 → b ≠ 12 → b ≠ 13 → b < m + 100 → ∀ a, st2.mem b a = st.mem b a :=
    fun b h1 h2 h3 hlt a ↦ by
      rw [h2_mem]
      exact h1_pres b h1 h2 h3 (fun j _ b' ↦ by have := pair_slice_gt m j b'; omega) a
  refine ⟨h2_0, h2_1, h2_2, h2_3, h2_25, h2_26, h2_hi, fun i hi ↦
      ⟨by rw [hp0 11 (by decide) (by decide) (by decide) (by omega)]; exact (hInv.hsubIn i hi).1,
       fun a ↦ by rw [hp0 (100 + i) (by omega) (by omega) (by omega) (by omega)]
                  exact (hInv.hsubIn i hi).2 a⟩,
    fun v ↦ hp0 14 (by decide) (by decide) (by decide) (by omega) v,
    fun a ↦ hp0 15 (by decide) (by decide) (by decide) (by omega) a,
    fun v ↦ hp0 16 (by decide) (by decide) (by decide) (by omega) v,
    hsubs2, hc_le_min, hmin_le, hc0_min, fun i hi ↦ by rw [h2_mem]; exact hmin_all i hi,
    fun hle ↦ by obtain ⟨i, hi, heq⟩ := hmin_ex hle; exact ⟨i, hi, by rw [h2_mem]; exact heq⟩,
    fun hc1 ↦ ⟨fun i hi s' ↦ ?_, fun hlt v hv ↦ ?_⟩, fun hc0 i hi s' ↦ ?_, ?_, ?_⟩
  · obtain ⟨hsi⟩ := h1_subs i hi
    have hagree := AltSubState.prod_rem_eq_of_agree s' hsi
      (fun _ _ ↦ by rw [h2_mem]) (by rw [h2_mem]) (fun _ _ ↦ by rw [h2_mem])
    rw [h2_mem, hagree.2.2]; exact ⟨(h1_Phase hc1 i hi hsi).1, (h1_Phase hc1 i hi hsi).2.1⟩
  · rw [RE.mem_rpqEvalNat_splitAlt] at hv; rcases hv with ⟨q', hq', hp⟩
    rcases List.mem_iff_getElem.mp hq' with ⟨i, hi, rfl⟩; obtain ⟨hsi⟩ := h1_subs i hi
    have hmem_f : (c - 1, v) ∈ hsi.prod ++ hsi.rem := by
      rw [hsi.hsplit]; exact (hFull i hi).2.2 _ |>.mpr hp
    exact (h1_Phase hc1 i hi hsi).2.2 (lt_of_lt_of_le hlt (hmin_all i hi)) v hmem_f
  · obtain ⟨hsi⟩ := h1_subs i hi
    have hagree := AltSubState.prod_rem_eq_of_agree s' hsi
      (fun _ _ ↦ by rw [h2_mem]) (by rw [h2_mem]) (fun _ _ ↦ by rw [h2_mem])
    have hc0i := h1_C0 hc0 i hi hsi; rw [h2_mem, hagree.2.2]
    refine ⟨fun v hv ↦ ?_, fun hminN hEq ↦ by rw [hc0i.2 (by omega), hEq]; simp⟩
    by_cases hdone : st1.mem 12 i = N + 1
    · rw [hc0i.1 hdone] at hv; simp at hv
    · have hleN : st1.mem 12 i ≤ N := by have := hsi.hL_le; omega
      rw [hc0i.2 hleN, List.mem_singleton] at hv
      have := congrArg Prod.fst hv; have := (h1_L i hi).2 hc0; have := hc0_min hc0
      exact ⟨by omega, congrArg Prod.snd hv⟩
  · have : m * (3 * dSubMax + 4 * R + 34) = m * (3 * dSubMax + 4 * R + 28) + 6 * m := by ring
    dsimp only [m, R] at this hs1_le hs2_le ⊢; omega
  · set base' := inp.baseBound + (tHost + sTot) + 2; have hbase'3 : 3 ≤ base' := by omega
    have hm1' : m1 ≤ base' ^ (altJoinRAM E).wExp := hm1_le.trans (Nat.pow_le_pow_left (by omega) _)
    have hm2' : m2 ≤ base' ^ (altJoinRAM E).wExp :=
      hm2_le.trans (by repeat' first | apply max_le | exact altJoin_wb E hbase'3 (by omega))
    repeat' first | apply max_le | exact hm1' | exact hm2' | exact altJoin_wb E hbase'3 (by omega)
end
end Papers.arxiv_2101_01945
