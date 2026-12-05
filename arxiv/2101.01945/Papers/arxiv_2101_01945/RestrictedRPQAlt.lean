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

public import Papers.arxiv_2101_01945.RestrictedRPQAltSteps

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.3: Alternation Construction (Lemma 7.7)

Completes the verification of `altJoinRAM E` and proves **Lemma 7.7**
(`alternationConstructionLemma`):
- `altJoinNextProg_spec`, `altJoinPrepProg_spec`, `altJoin_trace_ind`: full trace verification
  of `altJoinRAM E`.
- **Lemma 7.7 (`alternationConstructionLemma`)**: closure of semi-sorted RPQ enumeration under
  finite alternation `AltClosure Q`.
- **`srpqBtrpqEnumRAM`**: combined semi-sorted Word-RAM enumerator for `SRPQ ∪ BTRPQ`.
- **Theorem 7.10 (`restrictedRPQEnumTheorem`)**: semi-sorted `RPQ-Enum(AltClosure (SRPQ ∪ BTRPQ))`
  with preprocessing `O(|q| * (|D| + |q|))` and delay `O(|q| * max 1 Δ(D))`.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Full `next` and `prep` Specifications for `altJoinRAM` -/

private theorem AltJoinInv.mono_tHost {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {E : RAMEnumerator} {D : AdjGraphDB Sym} {q : RE Sym} {dSubMax : ℕ}
    {st : RAMState} {t₁ t₂ : ℕ} {emitted : Finset (ℕ × ℕ)}
    (h : AltJoinInv E D q dSubMax st t₁ emitted) (hle : t₁ ≤ t₂) :
    AltJoinInv E D q dSubMax st t₂ emitted where
  hr0 := h.hr0
  hr1 := h.hr1
  hr2 := h.hr2
  hr3 := h.hr3
  hsubIn := h.hsubIn
  hhi_zero := h.hhi_zero
  hsubs := fun i hi ↦
    let ⟨s⟩ := h.hsubs i hi
    ⟨s.mono hle le_rfl (fun _ _ ↦ rfl) rfl rfl (fun _ _ ↦ rfl)⟩
  hc_le := h.hc_le
  hxLen_le := h.hxLen_le
  hmode := h.hmode
  hminL_le := h.hminL_le
  hxNd := h.hxNd
  hxLt := h.hxLt
  hxFlag := h.hxFlag
  hyLe := h.hyLe
  hemSub := h.hemSub
  hem_c0 := h.hem_c0
  hem_lt := h.hem_lt
  hem_gt := h.hem_gt
  hem_eq := h.hem_eq
  hxMem := h.hxMem
  hmode0 := fun hm0 ↦ by
    rcases h.hmode0 hm0 with h0 | ⟨hc1, hcN, hL, hm⟩
    · exact Or.inl h0
    · refine Or.inr ⟨hc1, hcN, hL, fun i hi s' ↦ ?_⟩
      obtain ⟨s⟩ := h.hsubs i hi
      have heq := (AltSubState.prod_rem_eq_of_agree s' s (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl)).2.2
      rw [heq]; exact hm i hi s
  hmode1 := h.hmode1
  hmode2 := h.hmode2
  hmode3 := fun hm3 ↦ by
    obtain ⟨hc1, hcN, hx0, hyLt, hL_ge, hL_ex, hsub3⟩ := h.hmode3 hm3
    refine ⟨hc1, hcN, hx0, hyLt, hL_ge, hL_ex, fun i hi ↦ ?_⟩
    obtain ⟨s, hd, hp⟩ := hsub3 i hi
    exact ⟨s.mono hle le_rfl (fun _ _ ↦ rfl) rfl rfl (fun _ _ ↦ rfl), hd, hp⟩

private theorem altJoin_le_wb (E : RAMEnumerator) {base' a : ℕ}
    (h3 : 3 ≤ base') (ha : a ≤ 3 * base' + 105) : a ≤ base' ^ (altJoinRAM E).wExp := by
  have h5 : 5 ≤ (altJoinRAM E).wExp := by dsimp only [altJoinRAM_wExp, altJoinRAM_prep,
    altJoinRAM_next, altJoinRAM_hasItemReg,
    altJoinRAM_outFstReg, altJoinRAM_outSndReg]; omega
  have hp5 : 3 * base' + 105 ≤ base' ^ 5 := by
    have h2 : 9 ≤ base' * base' := by nlinarith
    have h3' : 27 ≤ base' * base' * base' := by nlinarith
    have h4 : 81 ≤ base' * base' * base' * base' := by nlinarith
    have h5e : base' ^ 5 = base' * base' * base' * base' * base' := by ring
    nlinarith
  exact ha.trans (hp5.trans (Nat.pow_le_pow_right (by omega) h5))

private theorem execFor_add (r : ℕ) (f : RAMState → RAMState × ℕ × ℕ)
    (n₁ n₂ i : ℕ) (s : RAMState) :
    RAMProg.execFor r f (n₁ + n₂) i s =
      let r1 := RAMProg.execFor r f n₁ i s
      let r2 := RAMProg.execFor r f n₂ (i + n₁) r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
  induction n₁ generalizing i s with
  | zero => simp [RAMProg.execFor_zero]
  | succ n₁ ih =>
    rw [Nat.succ_add]
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    rw [ih (i + 1) (f (s.setReg r i)).1, show i + 1 + n₁ = i + (n₁ + 1) by omega]
    rcases h1 : RAMProg.execFor r f n₁ (i + 1) (f (s.setReg r i)).1 with ⟨s1, t1, m1⟩
    dsimp only
    rcases h2 : RAMProg.execFor r f n₂ (i + (n₁ + 1)) s1 with ⟨s2, t2, m2⟩
    simp only [Prod.mk.injEq]
    exact ⟨trivial, by omega, by omega⟩

-- Mode 0 helper for `altJoinNextProg_spec`.
private theorem altJoinNextProg_spec_mode0 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (dSubMax : ℕ)
    (hFull : ∀ i (hi : i < q.splitAlt.length),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Nodup ∧ full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ p, p ∈ full ↔ p ∈ D.rpqEvalNat (q.splitAlt[i]'hi))
    (st : RAMState) (tHost : ℕ) (emitted : Finset (ℕ × ℕ))
    (hInv : AltJoinInv E D q dSubMax st tHost emitted)
    (hM0 : st.regs 30 = 0) :
    let inp := encodeDBQuery (D, q)
    let (st', s, mW) := (altJoinNextProg E).exec inp st
    let item := (st'.regs 28, st'.regs 29)
    ((st'.regs 27 = 0 ∧ emitted = D.rpqEvalNat q) ∨
     (st'.regs 27 = 1 ∧ item ∈ D.rpqEvalNat q ∧ item ∉ emitted ∧
      (∀ p ∈ D.rpqEvalNat q, p ∉ insert item emitted → item.1 ≤ p.1) ∧
      AltJoinInv E D q dSubMax st' (tHost + 1 + s) (insert item emitted))) ∧
    s ≤ q.splitAlt.length * (3 * dSubMax + 4 * E.regBound + 50) + 32 ∧
    mW ≤ (inp.baseBound + (tHost + 1 + s) + 2) ^ (altJoinRAM E).wExp := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set m := q.splitAlt.length
  set R := E.regBound
  have hm_le_B : m ≤ inp.baseBound := by
    have h1 := RE.splitAlt_length_le q
    have h2 := inp.bankLen_le_baseBound 3
    have h3 : inp.bankLen 3 = q.nodeCount := by
      simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens]
    omega
  have hN_le_B : N ≤ inp.baseBound := by
    have h1 := inp.read_le_baseBound 0 0
    have h2 : inp.read 0 0 = N := by
      dsimp only [RAMInput.read_eq]; simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, N]
    omega
  have hFull2 : ∀ i (hi : i < m),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ p, p ∈ full ↔ p ∈ D.rpqEvalNat (q.splitAlt[i]'hi) :=
    fun i hi ↦ ⟨(hFull i hi).2.1, (hFull i hi).2.2⟩
  focus
    have hS1 := altJoinStep1Prog_spec E D q dSubMax hFull st tHost emitted hInv hM0
    rcases hrS1 : (altJoinStep1Prog E).exec inp st with ⟨st1, s1, m1⟩
    dsimp only at hS1; rw [hrS1] at hS1; dsimp only at hS1
    obtain ⟨h1_0, h1_1, h1_2, h1_3, h1_25, h1_26, h1_hi, h1_subIn, h1_m14, h1_m15, h1_m16,
      h1_subs, hc_le_min, hmin_le, hc0_min, hmin_all, hmin_ex, hPhase1, hPhase0, hs1_le, hm1_le⟩ :=
      hS1
    have hbb_eq : (encodeDBQuery (D, q)).baseBound = inp.baseBound := rfl
    rw [hbb_eq] at hm1_le
    have hXeq1 : bankSlice st1 15 0 (st1.regs 26) = bankSlice st 15 0 (st.regs 26) := by
      rw [h1_26]; exact bankSlice_eq_of_agree fun a _ ↦ h1_m15 (0 + a)
    set pBranch : RAMProg := .ite (.binOp .lt (.reg 25) (.reg 31))
      (.ite (.reg 26)
        altJoinPopDrainProg
        (RAMProg.seqList
          [ .assign 25 (.reg 31)
          , .ite (.binOp .eq (.reg 25) (.binOp .add (.reg 0) (.lit 1)))
              (RAMProg.seqList [.assign 27 (.lit 0), .assign 30 (.lit 2)])
              altJoinStep34Prog ]))
      altJoinStep34Prog
    have hpeel0 : (altJoinNextProg E).exec inp st =
        let rB := pBranch.exec inp st1
        (rB.1, 6 + s1 + rB.2.1, max 3 (max m1 rB.2.2)) := by
      have hne : altJoinNextProg E =
          .ite (.binOp .eq (.reg 30) (.lit 2)) (.assign 27 (.lit 0))
            (.ite (.binOp .eq (.reg 30) (.lit 1)) altJoinPopDrainProg
              (.ite (.binOp .eq (.reg 30) (.lit 3)) altJoinStep34Prog
                (.seq (altJoinStep1Prog E) pBranch))) := rfl
      rw [hne]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hM0, show ¬ (0 : ℕ) = 2 by decide, show ¬ (0 : ℕ) = 1 by decide,
        show ¬ (0 : ℕ) = 3 by decide, ite_false, show ((0 : ℕ) ≠ 0) = False by decide, hrS1]
      rcases pBranch.exec inp st1 with ⟨sB, tB, mB⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega⟩
    dsimp only; rw [hpeel0]; dsimp only [pBranch]
    by_cases hlt : st.regs 25 < st1.regs 31
    · -- Case `c < minL`
      by_cases hx0 : st.regs 26 = 0
      · -- Subcase `xLen = 0`: advance `c := minL`
        set st2 := st1.setReg 25 (st1.regs 31)
        by_cases hEnd : st1.regs 31 = N + 1
        · -- Sub-subcase `minL = N + 1`: exhausted, return `hasItem = 0`!
          have hAllEm : emitted = D.rpqEvalNat q := by
            ext ⟨u, w⟩
            constructor
            · exact fun h ↦ hInv.hemSub h
            · intro h
              have hu_lt : u < N := (AdjGraphDB.mem_rpqEvalNat_iff D q u w).mp h |>.1
              by_cases hc0 : st.regs 25 = 0
              · exact (no_answers_in_gap hFull2 h1_subs hmin_all (u := u) (v := w)
                  (by omega) (by omega) h).elim
              · have hc1 : 1 ≤ st.regs 25 := by omega
                by_cases h1 : u + 1 < st.regs 25
                · exact (hInv.hem_lt u w h1).mpr h
                · by_cases h2 : u + 1 = st.regs 25
                  · have hu_eq : u = st.regs 25 - 1 := by omega
                    subst hu_eq
                    rcases (hPhase1 hc1).2 hlt w h with hX | hEm
                    · simp [hx0, bankSlice_eq] at hX
                    · exact hEm
                  · exact (no_answers_in_gap hFull2 h1_subs hmin_all (u := u) (v := w)
                      (by omega) (by omega) h).elim
          have hltN : st.regs 25 < D.numVerts + 1 := by omega
          have hN_eq : N + 1 = D.numVerts + 1 := rfl
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [h1_25, h1_26, hx0, hEnd, hN_eq, hltN, ite_true, ite_false,
            show ((1 : ℕ) ≠ 0) = True by decide, show ((0 : ℕ) ≠ 0) = False by decide,
            RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 25), h1_0]
          have hs1_le' : s1 ≤ m * (3 * dSubMax + 4 * R + 50) + 5 :=
            hs1_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega)) 5)
          have hs_eq : 6 + s1 + (1 + (1 + 0 + 0) + (1 + 0 + (1 + 0 +
              (1 + (1 + 0 + (1 + 0 + 0)) + (1 + 0 + (1 + 0)))))) = 15 + s1 := by omega
          rw [hs_eq]
          refine ⟨Or.inl ⟨by simp, hAllEm⟩, by omega, ?_⟩
          set base' := inp.baseBound + (tHost + 1 + (15 + s1)) + 2
          have hbase'3 : 3 ≤ base' := by omega
          have hm1' : m1 ≤ base' ^ (altJoinRAM E).wExp :=
            hm1_le.trans (Nat.pow_le_pow_left (by omega) _)
          have hc_le : st.regs 25 ≤ N + 1 := hInv.hc_le
          repeat' first | exact hm1' | exact altJoin_le_wb E hbase'3 (by omega) | apply max_le
        · -- Sub-subcase `minL ≤ N`: advance `c := minL` and run `altJoinStep34Prog`!
          have hmin_pos : 1 ≤ st1.regs 31 := by omega
          have hmin_leN : st1.regs 31 ≤ N := by omega
          have hsubs2 : ∀ i (hi : i < m),
              Nonempty (AltSubState E D q dSubMax i hi st2 (tHost + s1)) := fun i hi ↦
            let ⟨s⟩ := h1_subs i hi
            ⟨s.mono le_rfl (by simp [st2, h1_25]; omega)
              (fun _ _ ↦ rfl) rfl rfl (fun _ _ ↦ rfl)⟩
          have hXempty2 : bankSlice st2 15 0 (st2.regs 26) = [] := by
            simp [st2, h1_26, hx0, bankSlice_eq]
          have hlt2 : ∀ u w, u + 1 < st2.regs 25 →
            ((u, w) ∈ emitted ↔ (u, w) ∈ D.rpqEvalNat q) := by
            intro u w hu
            simp only [st2, RAMState.setReg_regs_self] at hu
            by_cases hc0 : st.regs 25 = 0
            · have hno := no_answers_in_gap hFull2 h1_subs hmin_all (u := u) (v := w)
                (by omega) hu
              rw [hInv.hem_c0 hc0]; exact ⟨by simp, fun h ↦ (hno h).elim⟩
            · by_cases h1 : u + 1 < st.regs 25
              · exact hInv.hem_lt u w h1
              · by_cases h2 : u + 1 = st.regs 25
                · have hu_eq : u = st.regs 25 - 1 := by omega
                  subst hu_eq
                  constructor
                  · exact fun h ↦ hInv.hemSub h
                  · intro h
                    rcases (hPhase1 (by omega)).2 hlt w h with hX | hEm
                    · simp [hx0, bankSlice_eq] at hX
                    · exact hEm
                · have hno := no_answers_in_gap hFull2 h1_subs hmin_all (u := u) (v := w)
                    (by omega) hu
                  exact ⟨fun h ↦ (hInv.hem_gt u w (by omega) h).elim, fun h ↦ (hno h).elim⟩
          have hem_min_empty : emitted.filter (fun p ↦ p.1 = st1.regs 31 - 1) = ∅ := by
            ext ⟨u, w⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hmem hu
            exact hInv.hem_gt u w (by omega) hmem
          have hS34 := altJoinStep34Prog_spec E D q dSubMax hFull st2 (tHost + s1) emitted
            (by simp [st2, h1_0]) (by simp [st2, h1_1]) (by simp [st2, h1_2]) (by simp [st2, h1_3])
            h1_subIn (fun r hr ↦ by simp [st2, show 60 + r ≠ 25 by omega, h1_hi r hr])
            hsubs2 (by simp [st2]; omega) (by simp [st2]; omega) (by simp [st2, h1_26, hx0])
            (by simpa [st2] using hmin_le)
            (fun i hi ↦ by simpa [st2] using hmin_all i hi)
            (by obtain ⟨i, hi, heq⟩ := hmin_ex hmin_leN; exact ⟨i, hi, by simp [st2, heq]⟩)
            (by rw [hXempty2]; exact List.nodup_nil)
            (fun _ hw ↦ by rw [hXempty2] at hw; simp at hw)
            (fun v ↦ by
              rw [hXempty2]; simp only [List.not_mem_nil, ↓reduceIte, st2, RAMState.setReg_mem,
                h1_m14 v, hInv.hxFlag v, hx0, bankSlice_eq, Nat.sub_zero,
                List.range_zero, List.map_nil])
            (fun v ↦ by simp only [st2, RAMState.setReg_mem, RAMState.setReg_regs_self, h1_m16 v]
                        exact (hInv.hyLe v).trans (le_of_lt hlt))
            hInv.hemSub hlt2
            (fun u w hu ↦ by simp only [st2, RAMState.setReg_regs_self] at hu
                             exact hInv.hem_gt u w (by omega))
            (fun w ↦ by
              simp only [st2, RAMState.setReg_mem, RAMState.setReg_regs_self, h1_m16 w]
              have h1 : (st1.regs 31 - 1, w) ∉ emitted := hInv.hem_gt (st1.regs 31 - 1) w (by omega)
              have h2 : st.mem 16 w ≠ st1.regs 31 := by have := hInv.hyLe w; omega
              exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩)
            (fun _ hw ↦ by rw [hXempty2] at hw; simp at hw)
            (fun i hi s' ↦ by
              simp only [st2, RAMState.setReg_regs_self, RAMState.setReg_mem, hem_min_empty,
                Finset.card_empty, zero_add]
              obtain ⟨hsi⟩ := h1_subs i hi
              by_cases hc0 : st.regs 25 = 0
              · have hagree := AltSubState.prod_rem_eq_of_agree s' hsi
                  (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl)
                have h0' := hPhase0 hc0 i hi hsi
                rw [hagree.2.2]
                exact ⟨fun v hv ↦ Or.inr (Or.inr (h0'.1 v hv)), h0'.2 hmin_leN⟩
              · have hagree := AltSubState.prod_rem_eq_of_agree s' hsi
                  (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl)
                rw [hagree.2.2]
                by_cases hdone : st1.mem 12 i = N + 1
                · refine ⟨fun v hv ↦ ?_, fun heq ↦ by omega⟩
                  have := hsi.hdone_prod hdone (st1.regs 31 - 1, v) hv
                  rw [h1_25] at this; omega
                · have hleN : st1.mem 12 i ≤ N := by have := hsi.hL_le; omega
                  have hge1 : 1 ≤ st1.mem 12 i := by have := hmin_all i hi; omega
                  obtain ⟨init, hpeq, hlt_init⟩ := hsi.hpos_prod hge1 hleN
                  refine ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
                  · rw [hpeq, List.mem_append, List.mem_singleton] at hv
                    rcases hv with hi' | hpair
                    · have := hlt_init _ hi'; rw [h1_25] at this; omega
                    · right; right
                      have h1 : st1.regs 31 - 1 = st1.mem 12 i - 1 := congrArg Prod.fst hpair
                      have h2 : v = st1.mem 13 i := congrArg Prod.snd hpair
                      exact ⟨by omega, h2⟩
                  · rw [hpeq, List.filter_append, List.length_append]
                    have hinit_flt : init.filter (fun p ↦ p.1 == st1.regs 31 - 1) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro p hp; have := hlt_init p hp; rw [h1_25] at this; simp; omega
                    rw [hinit_flt, List.length_nil, zero_add, heq]; simp)
          rcases hr34 : altJoinStep34Prog.exec inp st2 with ⟨stF, s34, m34⟩
          dsimp only at hS34; rw [hr34] at hS34; dsimp only at hS34
          dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [h1_25, h1_26, hlt, hx0, ite_true, ite_false,
            show ((1 : ℕ) ≠ 0) = True by decide, show ((0 : ℕ) ≠ 0) = False by decide,
            show st1.setReg 25 (st1.regs 31) = st2 from rfl,
            show st2.regs 25 = st1.regs 31 by simp [st2],
            show st2.regs 0 = N by simp [st2, h1_0, N], hEnd, hr34]
          have hs_eq : 6 + s1 + (1 + (1 + 0 + 0) + (1 + 0 + (1 + 0 +
              (1 + (1 + 0 + (1 + 0 + 0)) + s34)))) = 13 + s1 + s34 := by omega
          rw [hs_eq]
          have hinvF : AltJoinInv E D q dSubMax stF
              (tHost + 1 + (13 + s1 + s34))
              (insert (stF.regs 28, stF.regs 29) emitted) :=
            hS34.2.2.2.2.2.1.mono_tHost (by omega)
          refine ⟨Or.inr ⟨hS34.1, hS34.2.2.1, hS34.2.2.2.1, hS34.2.2.2.2.1, hinvF⟩, ?_, ?_⟩
          · have hmul : q.splitAlt.length * (3 * dSubMax + 4 * E.regBound + 50) =
                q.splitAlt.length * (3 * dSubMax + 4 * E.regBound + 34) + 16 * q.splitAlt.length :=
              by ring
            dsimp only [m, R]
            omega
          · set base' := inp.baseBound + (tHost + 1 + (13 + s1 + s34)) + 2
            have hbase'3 : 3 ≤ base' := by omega
            have hm1' : m1 ≤ base' ^ (altJoinRAM E).wExp :=
              hm1_le.trans (Nat.pow_le_pow_left (by omega) _)
            have hc_le : st.regs 25 ≤ N + 1 := hInv.hc_le
            repeat' first | exact hm1' | exact altJoin_le_wb E hbase'3 (by omega) | apply max_le
      · -- Subcase `1 ≤ xLen` and `c < minL`: run `altJoinPopDrainProg`!
        have hc1 : 1 ≤ st.regs 25 := by
          rcases hInv.hmode0 hM0 with ⟨_, hx0', _⟩ | ⟨hc1, _⟩
          · exact absurd hx0' hx0
          · exact hc1
        have hcN : st.regs 25 ≤ N := by
          rcases hInv.hmode0 hM0 with ⟨_, hx0', _⟩ | ⟨_, hcN, _⟩
          · exact absurd hx0' hx0
          · exact hcN
        have hPop := altJoinPopDrainProg_spec E D q dSubMax hFull2 st1 (tHost + s1) emitted
          h1_0 h1_1 h1_2 h1_3 h1_subIn h1_hi h1_subs
          (by rw [h1_25]; exact hc1) (by rw [h1_25]; exact hcN)
          (by rw [h1_26]; omega) (by rw [h1_26]; exact hInv.hxLen_le)
          (by rw [h1_25]; exact hlt) hmin_le hmin_all hmin_ex
          (by rw [hXeq1]; exact hInv.hxNd)
          (fun v hv ↦ hInv.hxLt v (by rwa [← hXeq1]))
          (fun v ↦ by rw [h1_m14 v, hXeq1]; exact hInv.hxFlag v)
          (fun v ↦ by rw [h1_m16 v, h1_25]; exact hInv.hyLe v)
          hInv.hemSub
          (fun u v hu ↦ hInv.hem_lt u v (by rwa [← h1_25]))
          (fun u v hu ↦ hInv.hem_gt u v (by rwa [← h1_25]))
          (fun v ↦ by rw [h1_25, h1_m16 v]; exact hInv.hem_eq hc1 hcN v)
          (fun v hv ↦ by
            rw [h1_25, h1_m16 v]; exact hInv.hxMem hc1 hcN v (by rwa [← hXeq1]))
          (fun v hv ↦ by
            rw [h1_25] at hv ⊢; rw [hXeq1]; exact (hPhase1 hc1).2 hlt v hv)
        rcases hrP : altJoinPopDrainProg.exec inp st1 with ⟨stF, sP, mP⟩
        dsimp only at hPop; rw [hrP] at hPop; dsimp only at hPop
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        have hxne : (st.regs 26 ≠ 0) = True := eq_true hx0
        simp only [h1_25, h1_26, hlt, hxne, ite_true,
          show ((1 : ℕ) ≠ 0) = True by decide, hrP]
        have hs_eq : 6 + s1 + (1 + (1 + 0 + 0) + (1 + 0 + sP)) = 9 + s1 + sP := by omega
        rw [hs_eq]
        have hinvF : AltJoinInv E D q dSubMax stF (tHost + 1 + (9 + s1 + sP))
            (insert (stF.regs 28, stF.regs 29) emitted) :=
          hPop.2.2.2.2.2.1.mono_tHost (by omega)
        refine ⟨Or.inr ⟨hPop.1, hPop.2.2.1, hPop.2.2.2.1, hPop.2.2.2.2.1, hinvF⟩, ?_, ?_⟩
        · have hmul : q.splitAlt.length * (3 * dSubMax + 4 * E.regBound + 50) =
              q.splitAlt.length * (3 * dSubMax + 4 * E.regBound + 34) + 16 * q.splitAlt.length :=
            by ring
          dsimp only [m, R]
          omega
        · set base' := inp.baseBound + (tHost + 1 + (9 + s1 + sP)) + 2
          have hbase'3 : 3 ≤ base' := by omega
          have hm1' : m1 ≤ base' ^ (altJoinRAM E).wExp :=
            hm1_le.trans (Nat.pow_le_pow_left (by omega) _)
          have hc_le : st.regs 25 ≤ N + 1 := hInv.hc_le
          have hx_le : st.regs 26 ≤ N := hInv.hxLen_le
          repeat' first | exact hm1' | exact altJoin_le_wb E hbase'3 (by omega) | apply max_le
    · -- Case `minL = c` (so `1 ≤ c ≤ N`): run `altJoinStep34Prog`!
      have hmin_eq : st1.regs 31 = st.regs 25 := by omega
      have hc1 : 1 ≤ st.regs 25 := by
        by_contra h0; have := hc0_min (by omega); omega
      have hcN : st.regs 25 ≤ N := by
        rcases hInv.hmode0 hM0 with ⟨hc0, _⟩ | ⟨_, hcN, _⟩ <;> omega
      have hS34 := altJoinStep34Prog_spec E D q dSubMax hFull st1 (tHost + s1) emitted
        h1_0 h1_1 h1_2 h1_3 h1_subIn h1_hi h1_subs
        (by rw [h1_25]; exact hc1) (by rw [h1_25]; exact hcN)
        (by rw [h1_26]; exact hInv.hxLen_le) hmin_le
        (fun i hi ↦ by rw [h1_25, ← hmin_eq]; exact hmin_all i hi)
        (by obtain ⟨i, hi, heq⟩ := hmin_ex (by omega); exact ⟨i, hi, by rw [h1_25, ← hmin_eq, heq]⟩)
        (by rw [hXeq1]; exact hInv.hxNd)
        (fun v hv ↦ hInv.hxLt v (by rwa [← hXeq1]))
        (fun v ↦ by rw [h1_m14 v, hXeq1]; exact hInv.hxFlag v)
        (fun v ↦ by rw [h1_m16 v, h1_25]; exact hInv.hyLe v)
        hInv.hemSub
        (fun u v hu ↦ hInv.hem_lt u v (by rwa [← h1_25]))
        (fun u v hu ↦ hInv.hem_gt u v (by rwa [← h1_25]))
        (fun v ↦ by rw [h1_25, h1_m16 v]; exact hInv.hem_eq hc1 hcN v)
        (fun v hv ↦ by
          rw [h1_25, h1_m16 v]; exact hInv.hxMem hc1 hcN v (by rwa [← hXeq1]))
        (fun i hi s' ↦ by
          rw [h1_25, hXeq1]; exact (hPhase1 hc1).1 i hi s')
      rcases hr34 : altJoinStep34Prog.exec inp st1 with ⟨stF, s34, m34⟩
      dsimp only at hS34; rw [hr34] at hS34; dsimp only at hS34
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [h1_25, hlt, ite_false, show ((0 : ℕ) ≠ 0) = False by decide, hr34]
      have hs_eq : 6 + s1 + (1 + (1 + 0 + 0) + s34) = 8 + s1 + s34 := by omega
      rw [hs_eq]
      have hinvF : AltJoinInv E D q dSubMax stF (tHost + 1 + (8 + s1 + s34))
          (insert (stF.regs 28, stF.regs 29) emitted) :=
        hS34.2.2.2.2.2.1.mono_tHost (by omega)
      refine ⟨Or.inr ⟨hS34.1, hS34.2.2.1, hS34.2.2.2.1, hS34.2.2.2.2.1, hinvF⟩, ?_, ?_⟩
      · have hmul : q.splitAlt.length * (3 * dSubMax + 4 * E.regBound + 50) =
            q.splitAlt.length * (3 * dSubMax + 4 * E.regBound + 34) + 16 * q.splitAlt.length :=
          by ring
        dsimp only [m, R]
        omega
      · set base' := inp.baseBound + (tHost + 1 + (8 + s1 + s34)) + 2
        have hbase'3 : 3 ≤ base' := by omega
        have hm1' : m1 ≤ base' ^ (altJoinRAM E).wExp :=
          hm1_le.trans (Nat.pow_le_pow_left (by omega) _)
        repeat' first | exact hm1' | exact altJoin_le_wb E hbase'3 (by omega) | apply max_le

/-- One-step specification of `(altJoinRAM E).next`: from any `AltJoinInv` state, either
terminates (`reg 27 = 0`) when `emitted = D.rpqEvalNat q`, or emits one new semi-sorted answer
(`reg 27 = 1`) and restores `AltJoinInv` for `insert item emitted`. -/
theorem altJoinNextProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (dSubMax : ℕ)
    (hFull : ∀ i (hi : i < q.splitAlt.length),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Nodup ∧ full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ p, p ∈ full ↔ p ∈ D.rpqEvalNat (q.splitAlt[i]'hi))
    (st : RAMState) (tHost : ℕ) (emitted : Finset (ℕ × ℕ))
    (hInv : AltJoinInv E D q dSubMax st tHost emitted) :
    let inp := encodeDBQuery (D, q)
    let (st', s, mW) := (altJoinNextProg E).exec inp st
    let item := (st'.regs 28, st'.regs 29)
    ((st'.regs 27 = 0 ∧ emitted = D.rpqEvalNat q) ∨
     (st'.regs 27 = 1 ∧ item ∈ D.rpqEvalNat q ∧ item ∉ emitted ∧
      (∀ p ∈ D.rpqEvalNat q, p ∉ insert item emitted → item.1 ≤ p.1) ∧
      AltJoinInv E D q dSubMax st' (tHost + 1 + s) (insert item emitted))) ∧
    s ≤ q.splitAlt.length * (3 * dSubMax + 4 * E.regBound + 50) + 32 ∧
    mW ≤ (inp.baseBound + (tHost + 1 + s) + 2) ^ (altJoinRAM E).wExp := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set m := q.splitAlt.length
  set R := E.regBound
  have hm_le_B : m ≤ inp.baseBound := by
    have h1 := RE.splitAlt_length_le q
    have h2 := inp.bankLen_le_baseBound 3
    have h3 : inp.bankLen 3 = q.nodeCount := by
      simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens]
    omega
  have hN_le_B : N ≤ inp.baseBound := by
    have h1 := inp.read_le_baseBound 0 0
    have h2 : inp.read 0 0 = N := by
      dsimp only [RAMInput.read_eq]; simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, N]
    omega
  have hFull2 : ∀ i (hi : i < m),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ p, p ∈ full ↔ p ∈ D.rpqEvalNat (q.splitAlt[i]'hi) :=
    fun i hi ↦ ⟨(hFull i hi).2.1, (hFull i hi).2.2⟩
  rcases hInv.hmode with hM0 | hM1 | hM2 | hM3
  · exact altJoinNextProg_spec_mode0 E D q dSubMax hFull st tHost emitted hInv hM0
  · -- Mode 1: drain `X` directly via `altJoinPopDrainProg`
    obtain ⟨hc1, hcN, hx1, hmin_gt, hmin_all, hmin_ex, hphaseDone⟩ := hInv.hmode1 hM1
    have hPop := altJoinPopDrainProg_spec E D q dSubMax hFull2 st tHost emitted
      hInv.hr0 hInv.hr1 hInv.hr2 hInv.hr3 hInv.hsubIn hInv.hhi_zero hInv.hsubs
      hc1 hcN hx1 hInv.hxLen_le hmin_gt hInv.hminL_le hmin_all hmin_ex
      hInv.hxNd hInv.hxLt hInv.hxFlag hInv.hyLe hInv.hemSub hInv.hem_lt hInv.hem_gt
      (hInv.hem_eq hc1 hcN) (hInv.hxMem hc1 hcN) hphaseDone
    rcases hrP : altJoinPopDrainProg.exec inp st with ⟨stF, sP, mP⟩
    dsimp only at hPop; rw [hrP] at hPop; dsimp only at hPop
    dsimp [-ne_eq, altJoinNextProg_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    simp only [hM1, show ¬ (1 : ℕ) = 2 by decide, ite_true, ite_false,
      show ((1 : ℕ) ≠ 0) = True by decide, show ((0 : ℕ) ≠ 0) = False by decide, hrP]
    have hinvF : AltJoinInv E D q dSubMax stF (tHost + 1 + (2 + (2 + sP)))
        (insert (stF.regs 28, stF.regs 29) emitted) :=
      hPop.2.2.2.2.2.1.mono_tHost (by omega)
    refine ⟨Or.inr ⟨hPop.1, hPop.2.2.1, hPop.2.2.2.1, hPop.2.2.2.2.1, hinvF⟩, by omega, ?_⟩
    set base' := inp.baseBound + (tHost + 1 + (2 + (2 + sP))) + 2
    have hbase'3 : 3 ≤ base' := by omega
    have hmP' : mP ≤ base' ^ (altJoinRAM E).wExp :=
      hPop.2.2.2.2.2.2.2.trans (max_le (altJoin_le_wb E hbase'3 (by omega))
        (max_le (altJoin_le_wb E hbase'3 (by change N + 1 ≤ 3 * base' + 105; omega))
          (altJoin_le_wb E hbase'3 (by omega))))
    repeat' first | apply max_le | exact hmP' | exact altJoin_le_wb E hbase'3 (by omega)
  · -- Mode 2: already exhausted, emit `hasItem = 0`
    obtain ⟨_, _, _, hemEq⟩ := hInv.hmode2 hM2
    dsimp [-ne_eq, altJoinNextProg_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    simp only [hM2, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
    refine ⟨Or.inl ⟨by simp, hemEq⟩, by omega, ?_⟩
    set base' := inp.baseBound + (tHost + 1 + (1 + (1 + 0 + 0) + (1 + 0))) + 2
    have hbase'3 : 3 ≤ base' := by omega
    repeat' first | apply max_le | exact altJoin_le_wb E hbase'3 (by omega)
  · -- Mode 3: fresh phase `c` ready for `altJoinStep34Prog`
    obtain ⟨hc1, hcN, hx0, hyLt, hL_ge, hL_ex, hsub3⟩ := hInv.hmode3 hM3
    have hem_c_empty : emitted.filter (fun p ↦ p.1 = st.regs 25 - 1) = ∅ := by
      ext ⟨u, w⟩; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hmem hu; subst hu
      have := (hInv.hem_eq hc1 hcN w).mp hmem
      have := hyLt w; omega
    have hS34 := altJoinStep34Prog_spec E D q dSubMax hFull st tHost emitted
      hInv.hr0 hInv.hr1 hInv.hr2 hInv.hr3 hInv.hsubIn hInv.hhi_zero hInv.hsubs
      hc1 hcN hInv.hxLen_le hInv.hminL_le hL_ge hL_ex
      hInv.hxNd hInv.hxLt hInv.hxFlag hInv.hyLe hInv.hemSub hInv.hem_lt hInv.hem_gt
      (hInv.hem_eq hc1 hcN) (hInv.hxMem hc1 hcN)
      (fun i hi s' ↦ by
        rw [hem_c_empty, Finset.card_empty, zero_add]
        obtain ⟨s0, hs0_done, hs0_pos⟩ := hsub3 i hi
        have hpeq0 : s'.prod = s0.prod :=
          (AltSubState.prod_rem_eq_of_agree s' s0 (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl)).2.2
        rw [hpeq0]
        by_cases hdone : st.mem 12 i = N + 1
        · refine ⟨fun v hv ↦ ?_, fun heq ↦ by omega⟩
          have := hs0_done hdone (st.regs 25 - 1, v) hv; dsimp only at this; omega
        · have hleN : st.mem 12 i ≤ N := by have := s0.hL_le; omega
          have hge1 : 1 ≤ st.mem 12 i := by have := hL_ge i hi; omega
          obtain ⟨init, hpeq, hlt_init⟩ := hs0_pos hge1 hleN
          refine ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
          · rw [hpeq, List.mem_append, List.mem_singleton] at hv
            rcases hv with hi' | hpair
            · have := hlt_init _ hi'; dsimp only at this; omega
            · right; right
              have h1 : st.regs 25 - 1 = st.mem 12 i - 1 := congrArg Prod.fst hpair
              have h2 : v = st.mem 13 i := congrArg Prod.snd hpair
              exact ⟨by omega, h2⟩
          · rw [hpeq, List.filter_append, List.length_append]
            have hinit_flt : init.filter (fun p ↦ p.1 == st.regs 25 - 1) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp; have := hlt_init p hp; simp only [beq_iff_eq]; omega
            rw [hinit_flt, List.length_nil, zero_add, heq]; simp)
    rcases hr34 : altJoinStep34Prog.exec inp st with ⟨stF, s34, m34⟩
    dsimp only at hS34; rw [hr34] at hS34; dsimp only at hS34
    dsimp [-ne_eq, altJoinNextProg_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    simp only [hM3, show ¬ (3 : ℕ) = 2 by decide, show ¬ (3 : ℕ) = 1 by decide,
      ite_true, ite_false, show ((1 : ℕ) ≠ 0) = True by decide,
      show ((0 : ℕ) ≠ 0) = False by decide, hr34]
    have hinvF : AltJoinInv E D q dSubMax stF (tHost + 1 + (2 + (2 + (2 + s34))))
        (insert (stF.regs 28, stF.regs 29) emitted) :=
      hS34.2.2.2.2.2.1.mono_tHost (by omega)
    refine ⟨Or.inr ⟨hS34.1, hS34.2.2.1, hS34.2.2.2.1, hS34.2.2.2.2.1, hinvF⟩, ?_, ?_⟩
    · have hmul : m * (3 * dSubMax + 4 * R + 50) =
          m * (3 * dSubMax + 4 * R + 34) + 16 * m := by ring
      omega
    · set base' := inp.baseBound + (tHost + 1 + (2 + (2 + (2 + s34)))) + 2
      have hbase'3 : 3 ≤ base' := by omega
      have hm34' : m34 ≤ base' ^ (altJoinRAM E).wExp :=
        hS34.2.2.2.2.2.2.2.trans (max_le (altJoin_le_wb E hbase'3 (by omega))
          (max_le (altJoin_le_wb E hbase'3 (by change N + 1 ≤ 3 * base' + 105; omega))
            (altJoin_le_wb E hbase'3 (by change m ≤ 3 * base' + 105; omega))))
      repeat' first | apply max_le | exact hm34' | exact altJoin_le_wb E hbase'3 (by omega)

private theorem altClearRegs_spec (inp : RAMInput) (z0 : RAMState) (j : ℕ) :
    let (t, sc, mc) := (clearRegsProg 60 j).exec inp z0
    t.mem = z0.mem ∧
    (∀ r < j, t.regs (60 + r) = 0) ∧
    (∀ r, (r < 60 ∨ 60 + j ≤ r) → t.regs r = z0.regs r) ∧
    sc = j ∧ mc = 0 := by
  induction j with
  | zero => exact ⟨rfl, fun _ h ↦ by omega, fun _ _ ↦ rfl, rfl, rfl⟩
  | succ j ihj =>
    obtain ⟨hmj, hcj, hpj, hsc, hmc⟩ := ihj
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rcases hrc : (clearRegsProg 60 j).exec inp z0 with ⟨t1, sc1, mc1⟩
    rw [hrc] at hmj hcj hpj hsc hmc; dsimp only at hmj hcj hpj hsc hmc ⊢
    refine ⟨hmj, fun r hr ↦ ?_, fun r hr ↦ ?_, by omega, by omega⟩
    · by_cases hrj : r = j
      · subst hrj; simp
      · rw [RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 60 + j)]; exact hcj r (by omega)
    · simp [show r ≠ 60 + j by omega, hpj r (by omega)]

private theorem altSaveRegs_spec (inp : RAMInput) (z2 subSt0 : RAMState) (base mpk j : ℕ)
    (h33 : z2.regs 33 = base) (hsub : ∀ r, z2.regs (60 + r) = subSt0.regs r)
    (hbd : ∀ r, subSt0.regs r ≤ mpk) :
    let (t, sv, mv) := (saveRegsProg 60 33 10 j).exec inp z2
    t.regs = z2.regs ∧
    (∀ r < j, t.mem 10 (base + r) = subSt0.regs r) ∧
    (∀ b a, (b ≠ 10 ∨ a < base ∨ base + j ≤ a) → t.mem b a = z2.mem b a) ∧
    sv = 2 * j ∧ mv ≤ max 10 (max (base + j) mpk) := by
  induction j with
  | zero => exact ⟨rfl, fun _ h ↦ by omega, fun _ _ _ ↦ rfl, rfl, Nat.zero_le _⟩
  | succ j ihj =>
    obtain ⟨hrj, hmj, hpj, hsj, hmvj⟩ := ihj
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rcases hrs : (saveRegsProg 60 33 10 j).exec inp z2 with ⟨t1, sv1, mv1⟩
    rw [hrs] at hrj hmj hpj hsj hmvj; dsimp only at hrj hmj hpj hsj hmvj ⊢
    have h33' : t1.regs 33 = base := by rw [hrj, h33]
    have h60j : t1.regs (60 + j) = subSt0.regs j := by rw [hrj, hsub j]
    simp only [
      h33', h60j]
    have hle_j : subSt0.regs j ≤ mpk := hbd j
    refine ⟨hrj, fun r hr ↦ ?_, fun b a hba ↦ ?_, by omega, by omega⟩
    · simp only [RAMState.setMem_eq]
      by_cases hrj' : r = j
      · subst hrj'; simp
      · simp [hrj', hmj r (by omega)]
    · simp only [RAMState.setMem_eq, show ¬ (b = 10 ∧ a = base + j) by omega, ↓reduceIte]
      exact hpj b a (by omega)

-- Verifies `altSplitProg`, register initialization, and the loop running embedded `E.prep` on all
-- `m` disjuncts.
/-- Preprocessing specification of `(altJoinRAM E).prep`: splits `q` into `m = q.splitAlt.length`
sub-queries, runs `E.prep` on each disjunct in a disjoint memory slice, and establishes
`AltJoinInv E D q dSubMax st0 (1 + sp) ∅` in `O(|q| * (pSubMax + R))` steps. -/
theorem altJoinPrepProg_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (pSubMax dSubMax : ℕ)
    (hSubSpec : ∀ i (hi : i < q.splitAlt.length),
      let inp_i := encodeDBQuery (D, q.splitAlt[i]'hi)
      let fuel_i := (D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1
      let (st0, sp, mp) := E.prep.exec inp_i .init
      let (_items, dMax, _, done) := E.runTrace inp_i fuel_i st0
      done = true ∧
      mp ≤ (inp_i.baseBound + (1 + sp) + 2) ^ E.wExp ∧
      E.TraceWordBounded inp_i fuel_i (1 + sp) st0 ∧
      1 + sp ≤ pSubMax ∧ dMax ≤ dSubMax) :
    let inp := encodeDBQuery (D, q)
    let (st0, sp, mp) := (altJoinPrepProg E).exec inp .init
    AltJoinInv E D q dSubMax st0 (1 + sp) ∅ ∧
    1 + sp ≤ 48 * q.nodeCount + q.splitAlt.length * (3 * pSubMax + 4 * E.regBound + 15) + 42 ∧
    mp ≤ (inp.baseBound + (1 + sp) + 2) ^ (altJoinRAM E).wExp := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set L := q.nodeCount
  set m := q.splitAlt.length
  set R := E.regBound
  have hm_le_L : m ≤ L := RE.splitAlt_length_le q
  have hL_le_B : L ≤ inp.baseBound := by
    have h1 := inp.bankLen_le_baseBound 3
    have h2 : inp.bankLen 3 = L := by
      simp [inp, encodeDBQuery_eq, RE.length_toPrefixTokens, L]
    omega
  have hN_le_B : N ≤ inp.baseBound := by
    have h1 := inp.read_le_baseBound 0 0
    have h2 : inp.read 0 0 = N := by
      dsimp only [RAMInput.read_eq]; simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, N]
    omega
  have hK_le_B : K ≤ inp.baseBound := by
    have h1 := inp.read_le_baseBound 0 1
    have h2 : inp.read 0 1 = K := by
      dsimp only [RAMInput.read_eq]; simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, K]
    omega
  -- Step 1: `altSplitProg`
  have hSplit := altSplitProg_spec D q
  rcases hrSplit : altSplitProg.exec inp .init with ⟨stSp, sSp, mSp⟩
  dsimp only at hSplit; rw [hrSplit] at hSplit; dsimp only at hSplit
  obtain ⟨hSp1, hSp2, hSp3, hSpIn, hSpZero, hsSp_le, hmSp_le⟩ := hSplit
  have hSp_hi : ∀ r ≥ 60, stSp.regs r = 0 := fun r hr ↦ by
    have := altSplitProg.exec_preserves_regs_ge inp .init 60 (by decide) r hr
    rw [hrSplit] at this; exact this
  -- Step 2: init registers 0, 25..31
  set stInit := (((((((stSp.setReg 0 N).setReg 25 0).setReg 26 0).setReg 27 0).setReg 28 0).setReg
    29 0).setReg 30 0).setReg 31 0
  -- Step 3: loop over `i = 0 .. m - 1` running `clearRegs`, `embPrep`, `saveRegs`
  set embPrep := E.prep.embedSubBank3 60 (.reg 34) 36 (.reg 35)
  set prepBody := RAMProg.seqList
    [ .assign 33 (.binOp .mul (.reg 32) (.lit R))
    , .assign 34 (.binOp .add (.binOp .add (.reg 3) (.lit 100)) (.reg 32))
    , .assign 35 (.binOp .add (.lit 100) (.reg 32))
    , .load 36 (.lit 11) (.reg 32)
    , clearRegsProg 60 R
    , embPrep
    , saveRegsProg 60 33 10 R ]
  have hLoop : ∀ k (hk : k ≤ m),
      let (z, sL, mL) := RAMProg.execFor 32 (prepBody.exec inp) k 0 stInit
      z.regs 0 = N ∧ z.regs 1 = K ∧ z.regs 2 = L ∧ z.regs 3 = m ∧
      z.regs 25 = 0 ∧ z.regs 26 = 0 ∧ z.regs 30 = 0 ∧ z.regs 31 = 0 ∧
      (∀ r ≥ R, z.regs (60 + r) = 0) ∧
      (∀ b, b ≠ 10 → (∀ i < k, ∀ b', b ≠ Nat.pair (m + 100 + i) b') →
        ∀ a, z.mem b a = stSp.mem b a) ∧
      (∀ i (hi : i < k),
        Nonempty (AltSubState E D q dSubMax i (by omega) z (1 + (sSp + 9 + sL)))) ∧
      sL ≤ k * (3 * pSubMax + 4 * R + 15) ∧
      mL ≤ (inp.baseBound + (1 + (sSp + 9 + sL)) + 2) ^ (altJoinRAM E).wExp := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp [stInit], by simp [stInit, hSp1, K], by simp [stInit, hSp2, L],
        by simp [stInit, hSp3, m], by simp [stInit], by simp [stInit], by simp [stInit],
        by simp [stInit],
        fun r hr ↦ by simp [stInit, show 60 + r ≠ 31 by omega, show 60 + r ≠ 30 by omega,
          show 60 + r ≠ 29 by omega, show 60 + r ≠ 28 by omega, show 60 + r ≠ 27 by omega,
          show 60 + r ≠ 26 by omega, show 60 + r ≠ 25 by omega,
          hSp_hi (60 + r) (by omega)],
        fun _ _ _ _ ↦ rfl, fun _ h ↦ by omega, by omega, Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rw [execFor_add 32 (prepBody.exec inp) k 1 0 stInit]
      rcases hrk : RAMProg.execFor 32 (prepBody.exec inp) k 0 stInit with ⟨z, sL, mL⟩
      rw [hrk] at hprev; dsimp only at hprev ⊢
      obtain ⟨hz0, hz1, hz2, hz3, hz25, hz26, hz30, hz31, hzhi, hzpres, hzsubs, hsL_le, hmL_le⟩ :=
        hprev
      have hk_m : k < m := by omega
      set inp_k := encodeDBQuery (D, q.splitAlt[k]'hk_m)
      set fuel_k := (D.rpqEvalNat (q.splitAlt[k]'hk_m)).card + 1
      have hbb_k : inp_k.baseBound ≤ inp.baseBound :=
        encodeDBQuery_splitAlt_baseBound_le D (List.getElem_mem hk_m)
      have hSk := hSubSpec k hk_m
      rcases hpK : E.prep.exec inp_k .init with ⟨subSt0, spk, mpk⟩
      rcases htK : E.runTrace inp_k fuel_k subSt0 with ⟨itemsK, dK, mK, doneK⟩
      dsimp only at hSk; rw [hpK] at hSk; dsimp only at hSk; rw [htK] at hSk; dsimp only at hSk
      obtain ⟨hdoneK, hmpk_le, htwbK, hspk_le, hdK_le⟩ := hSk
      have h11k : z.mem 11 k = inp_k.bankLen 3 := by
        rw [hzpres 11 (by decide) (fun j _ b' ↦ by have := pair_slice_gt m j b'; omega)]
        exact (hSpIn k hk_m).1
      have h100k : ∀ a, z.mem (100 + k) a = inp_k.read 3 a := fun a ↦ by
        rw [hzpres (100 + k) (by omega) (fun j _ b' ↦ by have := pair_slice_gt m j b'; omega)]
        exact (hSpIn k hk_m).2 a
      -- Execute `prepBody` at `reg 32 := k`
      dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
      set z0 := ((((z.setReg 32 k).setReg 33 (k * R)).setReg 34 (m + 100 + k)).setReg 35
        (100 + k)).setReg 36 (inp_k.bankLen 3)
      have hClrR := altClearRegs_spec inp z0 R
      rcases hrC : (clearRegsProg 60 R).exec inp z0 with ⟨z1, sC, mC⟩
      rw [hrC] at hClrR; dsimp only at hClrR
      obtain ⟨hz1_mem, hz1_clr, hz1_pres, hsC, hmC⟩ := hClrR
      have hz1_allRegs : ∀ r, z1.regs (60 + r) = RAMState.init.regs r := fun r ↦ by
        by_cases hr : r < R
        · exact hz1_clr r hr
        · rw [hz1_pres (60 + r) (Or.inr (by omega))]
          simp only [z0, RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 36),
            RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 35),
            RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 34),
            RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 33),
            RAMState.setReg_regs_ne _ (by omega : 60 + r ≠ 32)]
          exact hzhi r (by omega)
      have hz1_slice0 : ∀ b a, z1.mem (Nat.pair (m + 100 + k) b) a = RAMState.init.mem b a :=
        fun b a ↦ by
          rw [hz1_mem]; simp only [z0, RAMState.setReg_mem]
          have hgt := pair_slice_gt m k b
          rw [hzpres _ (by omega) (fun j hj b' heq ↦ by
            have := (Nat.pair_eq_pair.mp heq).1; omega)]
          exact hSpZero _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (fun i _ ↦ by omega) a
      have hEmb := RAMProg.exec_embedSubBank3 E.prep 60 34 36 35
        (by decide) (by decide) (by decide)
        inp_k inp .init z1
        hz1_allRegs
        (fun b a ↦ by
          rw [hz1_pres 34 (Or.inl (by omega))]
          simp only [z0, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 36),
            RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35)]
          exact hz1_slice0 b a)
        (by rw [hz1_pres 36 (Or.inl (by omega))]; simp [z0])
        (fun b hb ↦ by
          simp only [inp_k, inp, encodeDBQuery_eq, RAMInput.bankLen_eq]
          cases b with
          | zero => rfl
          | succ b => cases b with
            | zero => rfl
            | succ b => cases b with
              | zero => rfl
              | succ b => cases b with
                | zero => exact absurd rfl hb
                | succ _ => rfl)
        (fun a ↦ by rw [hz1_pres 35 (Or.inl (by omega)), hz1_mem]; simp [z0, h100k a])
        (fun b hb a ↦ by
          simp only [inp_k, inp, encodeDBQuery_eq, RAMInput.read_eq]
          cases b with
          | zero => rfl
          | succ b => cases b with
            | zero => rfl
            | succ b => cases b with
              | zero => rfl
              | succ b => cases b with
                | zero => exact absurd rfl hb
                | succ _ => rfl)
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
      rcases hrE : embPrep.exec inp z1 with ⟨z2, sE, mE⟩
      dsimp only at hEmb; rw [hpK, hrE] at hEmb; dsimp only at hEmb
      have hz1_34 : z1.regs 34 = m + 100 + k := by
        rw [hz1_pres 34 (Or.inl (by omega))]; simp [z0]
      rw [hz1_34] at hEmb
      obtain ⟨hz2_sub, hz2_lo, hz2_sl, hz2_other, hsE_lo, hsE_hi, hmE⟩ := hEmb
      have hsub0_bd := RAMProg.state_le_max_exec E.prep inp_k .init 0
        (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      rw [hpK] at hsub0_bd; dsimp only at hsub0_bd
      simp only [Nat.zero_max] at hsub0_bd
      have hSaveR := altSaveRegs_spec inp z2 subSt0 (k * R) mpk R
        (by rw [hz2_lo 33 (by omega), hz1_pres 33 (Or.inl (by omega))]; simp [z0])
        hz2_sub hsub0_bd.1
      rcases hrS : (saveRegsProg 60 33 10 R).exec inp z2 with ⟨z3, sS, mS⟩
      rw [hrS] at hSaveR; dsimp only at hSaveR
      obtain ⟨hz3_regs, hz3_saved, hz3_other, hsS, hmS⟩ := hSaveR
      have hbody_eq : prepBody.exec inp (z.setReg 32 k) =
          (z3, 8 + sC + sE + sS,
            max (max (k * R) (max k R))
              (max (max (m + 100 + k) (max (max (m + 100) (max m 100)) k))
                (max (max (100 + k) (max 100 k))
                  (max (max (max 11 k) (inp_k.bankLen 3))
                    (max mC (max mE mS)))))) := by
        dsimp [-ne_eq, prepBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33),
          RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 34),
          RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 35),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 33),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 32), hz3, h11k]
        rw [show ((((z.setReg 32 k).setReg 33 (k * R)).setReg 34 (m + 100 + k)).setReg 35
          (100 + k)).setReg 36 (inp_k.bankLen 3) = z0 from rfl, hrC]; dsimp only
        rw [hrE]; dsimp only; rw [hrS]; dsimp only
        simp only [Prod.mk.injEq]
        exact ⟨trivial, by omega, trivial⟩
      rw [Nat.zero_add, hbody_eq]; dsimp only
      have hz3_reg : ∀ r < 60, z3.regs r = z0.regs r := fun r hr ↦ by
        rw [hz3_regs, hz2_lo r hr, hz1_pres r (Or.inl hr)]
      have hsub0_zero : ∀ r ≥ R, subSt0.regs r = 0 := fun r hr ↦ by
        have := E.prep.exec_preserves_regs_ge inp_k .init R
          (le_trans (le_max_left _ _) (le_max_left _ _)) r hr
        rw [hpK] at this; exact this
      have hz3_pres : ∀ b, b ≠ 10 → (∀ i < k + 1, ∀ b', b ≠ Nat.pair (m + 100 + i) b') →
          ∀ a, z3.mem b a = stSp.mem b a := fun b hb10 hbn a ↦ by
        rw [hz3_other b a (Or.inl hb10), hz2_other b a (hbn k (by omega)), hz1_mem]
        simp only [z0, RAMState.setReg_mem]
        exact hzpres b hb10 (fun j hj ↦ hbn j (by omega)) a
      have hz3_m12_0 : z3.mem 12 k = 0 := by
        rw [hz3_pres 12 (by decide) (fun j _ b' ↦ by have := pair_slice_gt m j b'; omega)]
        exact hSpZero 12 (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun _ _ ↦ by omega) k
      have hz3_m13_0 : z3.mem 13 k = 0 := by
        rw [hz3_pres 13 (by decide) (fun j _ b' ↦ by have := pair_slice_gt m j b'; omega)]
        exact hSpZero 13 (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun _ _ ↦ by omega) k
      have hbb_k' : (encodeDBQuery (D, q.splitAlt[k])).baseBound ≤
          (encodeDBQuery (D, q)).baseBound := hbb_k
      have hsubK : AltSubState E D q dSubMax k hk_m z3
          (1 + (sSp + 9 + (sL + (1 + (8 + sC + sE + sS) + 0)))) :=
        { subSt := subSt0
          prod := []
          rem := itemsK
          remFuel := fuel_k
          tSub := 1 + spk
          bSub := mpk
          hsplit := by
            simp only [List.nil_append, RAMEnumerator.runAll_eq]
            rw [show encodeDBQuery (D, q.splitAlt[k]) = inp_k from rfl,
              show (D.rpqEvalNat q.splitAlt[k]).card + 1 = fuel_k from rfl, hpK, htK]
          hregs_saved := fun r hr ↦ hz3_saved r hr
          hregs_zero := hsub0_zero
          hmem_slice := fun b a ↦ by
            have hgt := pair_slice_gt q.splitAlt.length k b
            rw [hz3_other _ a (Or.inl (by omega)), hz2_sl b a]
          hsub_regs_le := hsub0_bd.1
          hsub_mem_le := hsub0_bd.2
          hbSub_le := hmpk_le.trans (Nat.pow_le_pow_left (by omega) _)
          htSub_le := by omega
          htrace_items := fun _ ↦ by rw [htK]
          htrace_done := fun _ ↦ by rw [htK]; exact hdoneK
          htrace_delay := fun _ ↦ by rw [htK]; exact hdK_le
          htrace_wb := fun _ ↦ htwbK
          hL_le := by rw [hz3_m12_0]; omega
          hR_le := by rw [hz3_m13_0]; omega
          hfuel_pos := fun _ ↦ by dsimp only [fuel_k]; omega
          hdone_rem := fun h ↦ by rw [hz3_m12_0] at h; omega
          hzero_prod := fun _ ↦ rfl
          hpos_prod := fun h _ ↦ by rw [hz3_m12_0] at h; omega
          hdone_prod := fun h ↦ by rw [hz3_m12_0] at h; omega }
      have hmul_s : (k + 1) * (3 * pSubMax + 4 * R + 15) =
          k * (3 * pSubMax + 4 * R + 15) + (3 * pSubMax + 4 * R + 15) := by ring
      refine ⟨by rw [hz3_reg 0 (by omega)]; simp [z0, hz0],
        by rw [hz3_reg 1 (by omega)]; simp [z0, hz1],
        by rw [hz3_reg 2 (by omega)]; simp [z0, hz2],
        by rw [hz3_reg 3 (by omega)]; simp [z0, hz3],
        by rw [hz3_reg 25 (by omega)]; simp [z0, hz25],
        by rw [hz3_reg 26 (by omega)]; simp [z0, hz26],
        by rw [hz3_reg 30 (by omega)]; simp [z0, hz30],
        by rw [hz3_reg 31 (by omega)]; simp [z0, hz31],
        fun r hr ↦ by rw [hz3_regs, hz2_sub r]; exact hsub0_zero r hr,
        hz3_pres,
        fun i hi ↦ ?_,
        by omega, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · obtain ⟨hs⟩ := hzsubs i hlt
          exact ⟨hs.mono (by omega) (by rw [hz3_reg 25 (by omega)]; simp [z0, hz25])
            (fun r hr ↦ by
              have hltR : i * R + r < k * R := by
                have h1 : (i + 1) * R ≤ k * R := Nat.mul_le_mul_right R (by omega)
                have h2 : (i + 1) * R = i * R + R := by ring
                omega
              rw [hz3_other 10 (i * R + r) (Or.inr (Or.inl hltR)),
                hz2_other 10 (i * R + r) (fun b' ↦ by have := pair_slice_gt m k b'; omega),
                hz1_mem]; rfl)
            (by rw [hz3_other 12 i (Or.inl (by decide)),
                hz2_other 12 i (fun b' ↦ by have := pair_slice_gt m k b'; omega),
                hz1_mem]; simp [z0])
            (by rw [hz3_other 13 i (Or.inl (by decide)),
                hz2_other 13 i (fun b' ↦ by have := pair_slice_gt m k b'; omega),
                hz1_mem]; simp [z0])
            (fun b a ↦ by
              have hgt := pair_slice_gt q.splitAlt.length i b
              rw [hz3_other _ a (Or.inl (by omega)),
                hz2_other _ a (fun b' heq ↦ by have := (Nat.pair_eq_pair.mp heq).1; omega),
                hz1_mem]; simp [z0])⟩
        · exact ⟨hsubK⟩
      · set base' := inp.baseBound + (1 + (sSp + 9 + (sL + (1 + (8 + sC + sE + sS) + 0)))) + 2
        have hbase'3 : 3 ≤ base' := by omega
        have hbb_eq : (encodeDBQuery (D, q)).baseBound = inp.baseBound := rfl
        have hmL' : mL ≤ base' ^ (altJoinRAM E).wExp :=
          hmL_le.trans (Nat.pow_le_pow_left (by omega) _)
        have hmpk' : mpk ≤ base' ^ E.wExp :=
          hmpk_le.trans (Nat.pow_le_pow_left (by rw [hbb_eq] at hbb_k'; omega) _)
        have hE_le : E.wExp ≤ (altJoinRAM E).wExp := by rw [altJoinRAM_wExp]; omega
        have hpow_mono : base' ^ E.wExp ≤ base' ^ (altJoinRAM E).wExp :=
          Nat.pow_le_pow_right (by omega) hE_le
        have hmE' : mE ≤ base' ^ (altJoinRAM E).wExp :=
          hmE.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right
            (max_le_max_left _ (by omega)) 2) 2).trans
            (embed_word_bound hbase'3 (show m + 100 + k ≤ 2 * base' + 100 by omega) hmpk'))
        have hkR : k * R + R ≤ base' ^ (altJoinRAM E).wExp := host_word_bound hbase'3 (by
          have := Nat.mul_le_mul (show k + 1 ≤ base' + 2 by omega)
            (show R ≤ E.regBound + 1 by omega)
          have : (k + 1) * R = k * R + R := by ring
          omega)
        have hkR0 : k * R ≤ base' ^ (altJoinRAM E).wExp := (Nat.le_add_right _ _).trans hkR
        have hmS' : mS ≤ base' ^ (altJoinRAM E).wExp :=
          hmS.trans (max_le (host_word_bound hbase'3 (by omega))
            (max_le hkR (hmpk'.trans hpow_mono)))
        have hbl3 : inp_k.bankLen 3 ≤ base' := by
          have := inp_k.bankLen_le_baseBound 3; omega
        repeat' first | exact hmL' | exact hmE' | exact hmS' | exact hkR0 |
          exact altJoin_le_wb E hbase'3 (by omega) | apply max_le
  -- Assemble full execution of `altJoinPrepProg E`
  have hLm := hLoop m le_rfl
  rcases hrLm : RAMProg.execFor 32 (prepBody.exec inp) m 0 stInit with ⟨stF, sF, mF⟩
  rw [hrLm] at hLm; dsimp only at hLm
  obtain ⟨hF0, hF1, hF2, hF3, hF25, hF26, hF30, hF31, hFhi, hFpres, hFsubs, hsF_le, hmF_le⟩ := hLm
  have hRead0 : inp.read 0 0 = N := by
    dsimp only [RAMInput.read_eq]; simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq, N]
  have hExec : (altJoinPrepProg E).exec inp .init =
      (stF, sSp + 9 + sF, max mSp (max N (max m mF))) := by
    set loopProg : RAMProg := .forRange 32 (.reg 3) prepBody
    have hpe : altJoinPrepProg E =
        .seq altSplitProg (.seq (.readIn 0 0 (.lit 0)) (.seq (.assign 25 (.lit 0))
          (.seq (.assign 26 (.lit 0)) (.seq (.assign 27 (.lit 0)) (.seq (.assign 28 (.lit 0))
            (.seq (.assign 29 (.lit 0)) (.seq (.assign 30 (.lit 0))
              (.seq (.assign 31 (.lit 0)) loopProg)))))))) := rfl
    rw [hpe]
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hrSplit]; dsimp only
    rw [hRead0]
    have hInit3 : stInit.regs 3 = m := by simp [stInit, hSp3, m]
    have hloop_exec : loopProg.exec inp stInit = (stF, 1 + sF, max m mF) := by
      dsimp [-ne_eq, loopProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hInit3, hrLm]
    rw [show (((((((stSp.setReg 0 N).setReg 25 0).setReg 26 0).setReg 27 0).setReg 28 0).setReg
      29 0).setReg 30 0).setReg 31 0 = stInit from rfl, hloop_exec]
    simp only [Prod.mk.injEq]
    exact ⟨trivial, by omega, by omega⟩
  dsimp only; rw [hExec]; dsimp only
  have hXempty : bankSlice stF 15 0 (stF.regs 26) = [] := by simp [hF26, bankSlice_eq]
  have hZeroB : ∀ b ∈ ([12, 14, 16] : List ℕ), ∀ a, stF.mem b a = 0 := fun b hb a ↦ by
    have hne : b = 12 ∨ b = 14 ∨ b = 16 := by simpa using hb
    rw [hFpres b (by rcases hne with rfl | rfl | rfl <;> decide)
      (fun j _ b' ↦ by have := pair_slice_gt m j b'; rcases hne with rfl | rfl | rfl <;> omega)]
    exact hSpZero b (by rcases hne with rfl | rfl | rfl <;> decide)
      (by rcases hne with rfl | rfl | rfl <;> decide)
      (by rcases hne with rfl | rfl | rfl <;> decide)
      (by rcases hne with rfl | rfl | rfl <;> decide)
      (by rcases hne with rfl | rfl | rfl <;> decide)
      (fun i _ ↦ by rcases hne with rfl | rfl | rfl <;> omega) a
  refine ⟨⟨hF0, hF1, hF2, hF3,
    fun i hi ↦
      ⟨by rw [hFpres 11 (by decide) (fun j _ b' ↦ by have := pair_slice_gt m j b'; omega)]
          exact (hSpIn i hi).1,
       fun a ↦ by
         rw [hFpres (100 + i) (by omega)
           (fun j _ b' ↦ by have := pair_slice_gt m j b'; omega)]
         exact (hSpIn i hi).2 a⟩,
    hFhi, hFsubs, by omega, by omega, Or.inl hF30, by omega,
    by rw [hXempty]; exact List.nodup_nil,
    fun _ hw ↦ by rw [hXempty] at hw; simp at hw,
    fun v ↦ by rw [hXempty]; simp [hZeroB 14 (by simp) v],
    fun v ↦ by simp [hZeroB 16 (by simp) v],
    Finset.empty_subset _, fun _ ↦ rfl, fun _ _ h ↦ by omega, fun _ _ _ h ↦ by simp at h,
    fun h ↦ by omega, fun h ↦ by omega,
    fun _ ↦ Or.inl ⟨hF25, hF26, fun i _ ↦ hZeroB 12 (by simp) i⟩,
    fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩,
    by omega, ?_⟩
  set base' := inp.baseBound + (1 + (sSp + 9 + sF)) + 2
  have hbase'3 : 3 ≤ base' := by omega
  have hmSp' : mSp ≤ base' ^ (altJoinRAM E).wExp :=
    hmSp_le.trans (max_le (altJoin_le_wb E hbase'3 (by change 100 + L ≤ 3 * base' + 105; omega))
      (max_le (altJoin_le_wb E hbase'3 (by change K + 3 ≤ 3 * base' + 105; omega))
        (max_le (altJoin_le_wb E hbase'3 (by change 2 * L + 3 ≤ 3 * base' + 105; omega))
          (altJoin_le_wb E hbase'3 (by change inp.baseBound ≤ 3 * base' + 105; omega)))))
  repeat' first | apply max_le | exact hmSp' | exact hmF_le |
    exact altJoin_le_wb E hbase'3 (by omega)

/-! ### 2. Full Trace Induction & Lemma 7.7 (`alternationConstructionLemma`) -/

/-- Full trace induction for `altJoinRAM E`: starting from any `AltJoinInv` state with
`(D.rpqEvalNat q \ emitted).card = k`, `runTrace` with fuel `k + 1` terminates cleanly,
emits every remaining pair once in semi-sorted order, obeys the delay bound, and is
`TraceWordBounded`. -/
theorem altJoin_trace_ind {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (E : RAMEnumerator) (D : AdjGraphDB Sym) (q : RE Sym) (dSubMax : ℕ)
    (hFull : ∀ i (hi : i < q.splitAlt.length),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Nodup ∧ full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ p, p ∈ full ↔ p ∈ D.rpqEvalNat (q.splitAlt[i]'hi)) :
    ∀ (k : ℕ) (st : RAMState) (tHost : ℕ) (emitted : Finset (ℕ × ℕ)),
      AltJoinInv E D q dSubMax st tHost emitted →
      (D.rpqEvalNat q \ emitted).card = k →
      let inp := encodeDBQuery (D, q)
      let (items, dMax, _, done) := (altJoinRAM E).runTrace inp (k + 1) st
      done = true ∧
      items.Nodup ∧
      (∀ p, p ∈ items ↔ p ∈ D.rpqEvalNat q ∧ p ∉ emitted) ∧
      items.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      dMax ≤ q.splitAlt.length * (3 * dSubMax + 4 * E.regBound + 50) + 33 ∧
      (altJoinRAM E).TraceWordBounded inp (k + 1) tHost st := by
  intro k
  induction k with
  | zero =>
    intro st tHost emitted hInv hcard
    have hemEq : emitted = D.rpqEvalNat q :=
      Finset.Subset.antisymm hInv.hemSub
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
    have hNx := altJoinNextProg_spec E D q dSubMax hFull st tHost emitted hInv
    have hrt : (altJoinRAM E).runTrace (encodeDBQuery (D, q)) 1 st =
        let (st', s, m) := (altJoinNextProg E).exec (encodeDBQuery (D, q)) st
        if st'.regs 27 = 0 then ([], 1 + s, m, true)
        else
          let (rest, dRest, mRest, done) := (altJoinRAM E).runTrace (encodeDBQuery (D, q)) 0 st'
          ((st'.regs 28, st'.regs 29) :: rest, max (1 + s) dRest, max m mRest, done) := rfl
    have htwb_eq : (altJoinRAM E).TraceWordBounded (encodeDBQuery (D, q)) 1 tHost st =
        let (st', s, m) := (altJoinNextProg E).exec (encodeDBQuery (D, q)) st
        m ≤ ((encodeDBQuery (D, q)).baseBound + (tHost + 1 + s) + 2) ^ (altJoinRAM E).wExp ∧
        (st'.regs 27 = 0 ∨
          (altJoinRAM E).TraceWordBounded (encodeDBQuery (D, q)) 0 (tHost + 1 + s) st') := rfl
    dsimp only; rw [hrt, htwb_eq]
    rcases hr : (altJoinNextProg E).exec (encodeDBQuery (D, q)) st with ⟨st1, s1, m1⟩
    dsimp only at hNx; rw [hr] at hNx; dsimp only at hNx ⊢
    obtain ⟨hcase, hs1, hm1⟩ := hNx
    have h0 : st1.regs 27 = 0 := by
      rcases hcase with ⟨h0, _⟩ | ⟨_, hmem, hnot, _⟩
      · exact h0
      · exact absurd (hemEq ▸ hmem) hnot
    simp only [h0, ↓reduceIte]
    exact ⟨trivial, List.nodup_nil, fun p ↦ by simp [hemEq], List.Pairwise.nil, by omega,
      ⟨hm1, Or.inl trivial⟩⟩
  | succ k ih =>
    intro st tHost emitted hInv hcard
    have hne : emitted ≠ D.rpqEvalNat q := by
      intro heq; rw [heq, Finset.sdiff_self, Finset.card_empty] at hcard; omega
    have hNx := altJoinNextProg_spec E D q dSubMax hFull st tHost emitted hInv
    have hrt : (altJoinRAM E).runTrace (encodeDBQuery (D, q)) (k + 1 + 1) st =
        let (st', s, m) := (altJoinNextProg E).exec (encodeDBQuery (D, q)) st
        if st'.regs 27 = 0 then ([], 1 + s, m, true)
        else
          let (rest, dRest, mRest, done) :=
            (altJoinRAM E).runTrace (encodeDBQuery (D, q)) (k + 1) st'
          ((st'.regs 28, st'.regs 29) :: rest, max (1 + s) dRest, max m mRest, done) := rfl
    have htwb_eq : (altJoinRAM E).TraceWordBounded (encodeDBQuery (D, q)) (k + 1 + 1) tHost st =
        let (st', s, m) := (altJoinNextProg E).exec (encodeDBQuery (D, q)) st
        m ≤ ((encodeDBQuery (D, q)).baseBound + (tHost + 1 + s) + 2) ^ (altJoinRAM E).wExp ∧
        (st'.regs 27 = 0 ∨
          (altJoinRAM E).TraceWordBounded (encodeDBQuery (D, q)) (k + 1) (tHost + 1 + s) st') :=
      rfl
    dsimp only; rw [hrt, htwb_eq]
    rcases hr : (altJoinNextProg E).exec (encodeDBQuery (D, q)) st with ⟨st1, s1, m1⟩
    dsimp only at hNx; rw [hr] at hNx; dsimp only at hNx ⊢
    obtain ⟨hcase, hs1, hm1⟩ := hNx
    rcases hcase with ⟨_, heq⟩ | ⟨h1, hmem, hnot, hsemi, hInv1⟩
    · exact absurd heq hne
    · set item := (st1.regs 28, st1.regs 29)
      have hne0 : st1.regs 27 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      have hcard' : (D.rpqEvalNat q \ insert item emitted).card = k := by
        have hsd : D.rpqEvalNat q \ insert item emitted =
          (D.rpqEvalNat q \ emitted).erase item := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hmem, hnot⟩), hcard]
        omega
      have hRec := ih st1 (tHost + 1 + s1) (insert item emitted) hInv1 hcard'
      rcases htr : (altJoinRAM E).runTrace (encodeDBQuery (D, q)) (k + 1) st1 with
        ⟨rest, dRest, mRest, doneR⟩
      dsimp only at hRec; rw [htr] at hRec; dsimp only at hRec
      obtain ⟨hdoneR, hndR, hmemR, hpwR, hdR, htwbR⟩ := hRec
      refine ⟨hdoneR,
        List.nodup_cons.mpr ⟨fun h ↦ (hmemR item).mp h |>.2 (Finset.mem_insert_self _ _),
        hndR⟩, fun p ↦ ?_, List.pairwise_cons.mpr ⟨fun p hp ↦ hsemi p ((hmemR p).mp hp).1
          ((hmemR p).mp hp).2, hpwR⟩, max_le (by omega) hdR, ⟨hm1, Or.inr htwbR⟩⟩
      rw [List.mem_cons, hmemR p, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨hp, hni⟩)
        · exact ⟨hmem, hnot⟩
        · exact ⟨hp, fun h ↦ hni (Or.inr h)⟩
      · rintro ⟨hp, hne'⟩
        by_cases hpi : p = item
        · exact Or.inl hpi
        · exact Or.inr ⟨hp, fun h' ↦ h'.elim hpi hne'⟩

private theorem altJoinRAM_core {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (Q : Set (RE Sym)) (E : RAMEnumerator)
    (hSplitQ : ∀ q, AltClosure Q q → ∀ q' ∈ q.splitAlt, q' ∈ Q)
    (hEnum : E.EnumeratesSemiSortedOn (fun x : AdjGraphDB Sym × RE Sym ↦ x.2 ∈ Q)
      encodeDBQuery (fun x ↦ x.1.rpqEvalNat x.2))
    (p d : AdjGraphDB Sym → ℕ → ℝ)
    (hp_mono : ∀ D m₁ m₂, m₁ ≤ m₂ → p D m₁ ≤ p D m₂)
    (hd_mono : ∀ D m₁ m₂, m₁ ≤ m₂ → d D m₁ ≤ d D m₂)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hBp : ∀ x : AdjGraphDB Sym × RE Sym, x.2 ∈ Q →
      ((E.runAll (encodeDBQuery x) ((x.1.rpqEvalNat x.2).card + 1)).2.1 : ℝ) ≤
        C₁ * max 1 (p x.1 x.2.size))
    (hBd : ∀ x : AdjGraphDB Sym × RE Sym, x.2 ∈ Q →
      ((E.runAll (encodeDBQuery x) ((x.1.rpqEvalNat x.2).card + 1)).2.2.1 : ℝ) ≤
        C₂ * max 1 (d x.1 x.2.size))
    (D : AdjGraphDB Sym) (q : RE Sym) (hq : AltClosure Q q)
    {st0 : RAMState} {sp mp : ℕ}
    (hrP : (altJoinRAM E).prep.exec (encodeDBQuery (D, q)) .init = (st0, sp, mp))
    {items : List (ℕ × ℕ)} {dMax mMax : ℕ} {done : Bool}
    (hrT : (altJoinRAM E).runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0 =
      (items, dMax, mMax, done)) :
    done = true ∧ items.Nodup ∧ (∀ x, x ∈ items ↔ x ∈ D.rpqEvalNat q) ∧
    items.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
    mp ≤ ((encodeDBQuery (D, q)).baseBound + (1 + sp) + 2) ^ (altJoinRAM E).wExp ∧
    (altJoinRAM E).TraceWordBounded (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1)
      (1 + sp) st0 ∧
    ((1 + sp : ℕ) : ℝ) ≤
      (3 * C₁ + 4 * (E.regBound : ℝ) + 105) * ((q.size : ℝ) * max 1 (p D q.size)) ∧
    (dMax : ℝ) ≤
      (3 * C₂ + 4 * (E.regBound : ℝ) + 83) * ((q.size : ℝ) * max 1 (d D q.size)) := by
  set m := q.splitAlt.length
  have hallQ : ∀ i (hi : i < m), q.splitAlt[i]'hi ∈ Q := fun i hi ↦
    hSplitQ q hq _ (List.getElem_mem hi)
  have hFull : ∀ i (hi : i < m),
      let full := (E.runAll (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1)).1
      full.Nodup ∧ full.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      ∀ x, x ∈ full ↔ x ∈ D.rpqEvalNat (q.splitAlt[i]'hi) := fun i hi ↦ by
    have h1 := hEnum.1 (D, q.splitAlt[i]'hi) (hallQ i hi)
    have h2 := hEnum.2 (D, q.splitAlt[i]'hi) (hallQ i hi)
    dsimp only [RAMEnumerator.runAll_eq] at h1 h2 ⊢
    rcases hP : E.prep.exec (encodeDBQuery (D, q.splitAlt[i]'hi)) .init with ⟨s0, sp0, mp0⟩
    rcases hT : E.runTrace (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1) s0 with ⟨it, dm, mm, dn⟩
    rw [hP] at h1 h2; dsimp only at h1 h2; rw [hT] at h1 h2; dsimp only at h1 h2 ⊢
    exact ⟨h1.2.1, h2, h1.2.2.1⟩
  set pSubMax := Nat.floor (C₁ * max 1 (p D q.size))
  set dSubMax := Nat.floor (C₂ * max 1 (d D q.size))
  have hSubSpec : ∀ i (hi : i < m),
      let inp_i := encodeDBQuery (D, q.splitAlt[i]'hi)
      let fuel_i := (D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1
      let (st0, sp, mp) := E.prep.exec inp_i .init
      let (items, dMax, _, done) := E.runTrace inp_i fuel_i st0
      done = true ∧ mp ≤ (inp_i.baseBound + (1 + sp) + 2) ^ E.wExp ∧
      E.TraceWordBounded inp_i fuel_i (1 + sp) st0 ∧
      1 + sp ≤ pSubMax ∧ dMax ≤ dSubMax := fun i hi ↦ by
    have h1 := hEnum.1 (D, q.splitAlt[i]'hi) (hallQ i hi)
    have h2 := hBp (D, q.splitAlt[i]'hi) (hallQ i hi)
    have h3 := hBd (D, q.splitAlt[i]'hi) (hallQ i hi)
    dsimp only [RAMEnumerator.runAll_eq] at h1 h2 h3 ⊢
    rcases hP : E.prep.exec (encodeDBQuery (D, q.splitAlt[i]'hi)) .init with ⟨s0, sp0, mp0⟩
    rcases hT : E.runTrace (encodeDBQuery (D, q.splitAlt[i]'hi))
        ((D.rpqEvalNat (q.splitAlt[i]'hi)).card + 1) s0 with ⟨it, dm, mm, dn⟩
    rw [hP] at h1 h2 h3; dsimp only at h1 h2 h3 ⊢; rw [hT] at h1 h3; dsimp only at h1 h2 h3 ⊢
    have hsz_le : (q.splitAlt[i]'hi).size ≤ q.size := RE.splitAlt_size_le (List.getElem_mem hi)
    have hp_le : ((1 + sp0 : ℕ) : ℝ) ≤ C₁ * max 1 (p D q.size) :=
      h2.trans (mul_le_mul_of_nonneg_left (max_le_max_left 1 (hp_mono D _ _ hsz_le)) hC₁.le)
    have hd_le : (dm : ℝ) ≤ C₂ * max 1 (d D q.size) :=
      h3.trans (mul_le_mul_of_nonneg_left (max_le_max_left 1 (hd_mono D _ _ hsz_le)) hC₂.le)
    exact ⟨h1.1, h1.2.2.2.1, h1.2.2.2.2, Nat.le_floor hp_le, Nat.le_floor hd_le⟩
  have hPrep := altJoinPrepProg_spec E D q pSubMax dSubMax hSubSpec
  have hprep_eq : (altJoinRAM E).prep = altJoinPrepProg E := rfl
  rw [hprep_eq] at hrP
  dsimp only at hPrep; rw [hrP] at hPrep; dsimp only at hPrep
  obtain ⟨hInv0, hsp_le, hmp_le⟩ := hPrep
  have hTr := altJoin_trace_ind E D q dSubMax hFull (D.rpqEvalNat q).card st0 (1 + sp) ∅ hInv0
    (by simp)
  dsimp only at hTr; rw [hrT] at hTr; dsimp only at hTr
  obtain ⟨hdone, hnd, hmem, hpw, hdMax, htwb⟩ := hTr
  have hqpos : (1 : ℝ) ≤ (q.size : ℝ) := by
    have : 1 ≤ q.size := by have := q.one_le_nodeCount; have := q.nodeCount_le_size; omega
    exact_mod_cast this
  have hnc_le : (q.nodeCount : ℝ) ≤ (q.size : ℝ) := Nat.cast_le.mpr q.nodeCount_le_size
  have hm_le : (m : ℝ) ≤ (q.size : ℝ) :=
    (Nat.cast_le.mpr (RE.splitAlt_length_le q)).trans hnc_le
  have hp1 : (1 : ℝ) ≤ max 1 (p D q.size) := le_max_left _ _
  have hd1 : (1 : ℝ) ≤ max 1 (d D q.size) := le_max_left _ _
  have hpfl : (pSubMax : ℝ) ≤ C₁ * max 1 (p D q.size) :=
    Nat.floor_le (mul_nonneg hC₁.le (by linarith))
  have hdfl : (dSubMax : ℝ) ≤ C₂ * max 1 (d D q.size) :=
    Nat.floor_le (mul_nonneg hC₂.le (by linarith))
  have hspR : ((1 + sp : ℕ) : ℝ) ≤
      48 * (q.nodeCount : ℝ) + (m : ℝ) * (3 * (pSubMax : ℝ) + 4 * (E.regBound : ℝ) + 15) +
        42 := by
    exact_mod_cast hsp_le
  have hdR : (dMax : ℝ) ≤
      (m : ℝ) * (3 * (dSubMax : ℝ) + 4 * (E.regBound : ℝ) + 50) + 33 := by
    exact_mod_cast hdMax
  have hRnn : (0 : ℝ) ≤ (E.regBound : ℝ) := Nat.cast_nonneg _
  have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  refine ⟨hdone, hnd, fun x ↦ by simpa using hmem x, hpw, hmp_le, htwb, ?_, ?_⟩
  · have h1 : 3 * (pSubMax : ℝ) + 4 * (E.regBound : ℝ) + 15 ≤
        (3 * C₁ + 4 * (E.regBound : ℝ) + 15) * max 1 (p D q.size) := by nlinarith
    have h2 : (m : ℝ) * (3 * (pSubMax : ℝ) + 4 * (E.regBound : ℝ) + 15) ≤
        (q.size : ℝ) * ((3 * C₁ + 4 * (E.regBound : ℝ) + 15) * max 1 (p D q.size)) :=
      (mul_le_mul_of_nonneg_left h1 hmnn).trans (mul_le_mul_of_nonneg_right hm_le (by positivity))
    have h3 : 48 * (q.nodeCount : ℝ) + 42 ≤ 90 * ((q.size : ℝ) * max 1 (p D q.size)) := by nlinarith
    linarith
  · have h1 : 3 * (dSubMax : ℝ) + 4 * (E.regBound : ℝ) + 50 ≤
        (3 * C₂ + 4 * (E.regBound : ℝ) + 50) * max 1 (d D q.size) := by nlinarith
    have h2 : (m : ℝ) * (3 * (dSubMax : ℝ) + 4 * (E.regBound : ℝ) + 50) ≤
        (q.size : ℝ) * ((3 * C₂ + 4 * (E.regBound : ℝ) + 50) * max 1 (d D q.size)) :=
      (mul_le_mul_of_nonneg_left h1 hmnn).trans (mul_le_mul_of_nonneg_right hm_le (by positivity))
    have h3 : (33 : ℝ) ≤ 33 * ((q.size : ℝ) * max 1 (d D q.size)) := by nlinarith
    linarith

/-- **Lemma 7.7 (`alternationConstructionLemma`)**: If `E` semi-sorted enumerates a query class
`Q` with preprocessing `O(max 1 (p D |q|))` and delay `O(max 1 (d D |q|))` (monotone in `|q|`),
then `altJoinRAM E` semi-sorted enumerates `AltClosure Q` with preprocessing
`O(|q| * max 1 (p D |q|))` and delay `O(|q| * max 1 (d D |q|))`. -/
theorem alternationConstructionLemma {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (Q : Set (RE Sym)) (E : RAMEnumerator)
    (hSplitQ : ∀ q, AltClosure Q q → ∀ q' ∈ q.splitAlt, q' ∈ Q)
    (hEnum : E.EnumeratesSemiSortedOn (fun x : AdjGraphDB Sym × RE Sym ↦ x.2 ∈ Q)
      encodeDBQuery (fun x ↦ x.1.rpqEvalNat x.2))
    (p d : AdjGraphDB Sym → ℕ → ℝ)
    (hp_mono : ∀ D m₁ m₂, m₁ ≤ m₂ → p D m₁ ≤ p D m₂)
    (hd_mono : ∀ D m₁ m₂, m₁ ≤ m₂ → d D m₁ ≤ d D m₂)
    (hBound : E.HasPrepAndDelayOn (fun x : AdjGraphDB Sym × RE Sym ↦ x.2 ∈ Q)
      encodeDBQuery (fun x ↦ x.1.rpqEvalNat x.2)
      (fun x ↦ p x.1 x.2.size) (fun x ↦ d x.1 x.2.size)) :
    (altJoinRAM E).EnumeratesSemiSortedOn
      (fun x : AdjGraphDB Sym × RE Sym ↦ AltClosure Q x.2)
      encodeDBQuery (fun x ↦ x.1.rpqEvalNat x.2) ∧
    (altJoinRAM E).HasPrepAndDelayOn
      (fun x : AdjGraphDB Sym × RE Sym ↦ AltClosure Q x.2)
      encodeDBQuery (fun x ↦ x.1.rpqEvalNat x.2)
      (fun x ↦ (x.2.size : ℝ) * max 1 (p x.1 x.2.size))
      (fun x ↦ (x.2.size : ℝ) * max 1 (d x.1 x.2.size)) := by
  obtain ⟨C₁, hC₁, hBp⟩ := hBound.1
  obtain ⟨C₂, hC₂, hBd⟩ := hBound.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨D, q⟩ hq
    rcases hP : (altJoinRAM E).prep.exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
    rcases hT : (altJoinRAM E).runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0
      with ⟨items, dMax, mMax, done⟩
    have h := altJoinRAM_core Q E hSplitQ hEnum p d hp_mono hd_mono hC₁ hC₂ hBp hBd D q hq hP hT
    dsimp only; rw [hP]; dsimp only; rw [hT]; dsimp only
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · rintro ⟨D, q⟩ hq
    dsimp only [RAMEnumerator.runAll_eq]
    rcases hP : (altJoinRAM E).prep.exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
    rcases hT : (altJoinRAM E).runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0
      with ⟨items, dMax, mMax, done⟩
    have h := altJoinRAM_core Q E hSplitQ hEnum p d hp_mono hd_mono hC₁ hC₂ hBp hBd D q hq hP hT
    exact h.2.2.2.1
  · refine ⟨3 * C₁ + 4 * (E.regBound : ℝ) + 105, by positivity, ?_⟩
    rintro ⟨D, q⟩ hq
    dsimp only [RAMEnumerator.runAll_eq]
    rcases hP : (altJoinRAM E).prep.exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
    rcases hT : (altJoinRAM E).runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0
      with ⟨items, dMax, mMax, done⟩
    have h := altJoinRAM_core Q E hSplitQ hEnum p d hp_mono hd_mono hC₁ hC₂ hBp hBd D q hq hP hT
    exact h.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  · refine ⟨3 * C₂ + 4 * (E.regBound : ℝ) + 83, by positivity, ?_⟩
    rintro ⟨D, q⟩ hq
    dsimp only [RAMEnumerator.runAll_eq]
    rcases hP : (altJoinRAM E).prep.exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
    rcases hT : (altJoinRAM E).runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0
      with ⟨items, dMax, mMax, done⟩
    have h := altJoinRAM_core Q E hSplitQ hEnum p d hp_mono hd_mono hC₁ hC₂ hBp hBd D q hq hP hT
    exact h.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

end

end Papers.arxiv_2101_01945
