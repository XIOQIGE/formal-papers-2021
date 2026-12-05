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

public import Papers.arxiv_2101_01945.RestrictedRPQSRPQNext
public import Papers.arxiv_2101_01945.EnumLowerSimple

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7.3 (`SRPQ`): Theorem 7.9 (`srpqTheorem`) & Theorem 7.11 (`shortRPQLowerBoundTheorem`)

Full trace verification of `srpqEnumRAM`, proving **Theorem 7.9** (`srpqTheorem`) and
**Theorem 7.11** (`shortRPQLowerBoundTheorem`).
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 5. Generic Trace Induction & Full Specification of `srpqEnumRAM` -/

private theorem with_triple {α β γ : Type*} {P : Prop} (x : α × β × γ)
    (h : ∀ a b c, x = (a, b, c) → P) : P := h x.1 x.2.1 x.2.2 rfl
private theorem with_quad {α β γ δ : Type*} {P : Prop} (x : α × β × γ × δ)
    (h : ∀ a b c d, x = (a, b, c, d) → P) : P := h x.1 x.2.1 x.2.2.1 x.2.2.2 rfl

private theorem srpqEnumRAM_prep : srpqEnumRAM.prep = srpqPrepProg := rfl
private theorem srpqEnumRAM_wExp : srpqEnumRAM.wExp = 4 := rfl

private theorem srpqEnumRAM_runTrace_succ (inp : RAMInput) (f : ℕ) (st : RAMState) :
    srpqEnumRAM.runTrace inp (f + 1) st =
      let (st', s, m) := srpqNextProg.exec inp st
      if st'.regs 11 = 0 then ([], 1 + s, m, true)
      else
        let (rest, dMax, mMax, done) := srpqEnumRAM.runTrace inp f st'
        ((st'.regs 12, st'.regs 13) :: rest, max (1 + s) dMax, max m mMax, done) := rfl

private theorem srpqEnumRAM_twb_succ (inp : RAMInput) (f t : ℕ) (st : RAMState) :
    srpqEnumRAM.TraceWordBounded inp (f + 1) t st =
      let (st', s, m) := srpqNextProg.exec inp st
      let t1 := t + 1 + s
      m ≤ (inp.baseBound + t1 + 2) ^ 4 ∧
        (st'.regs 11 = 0 ∨ srpqEnumRAM.TraceWordBounded inp f t1 st') := rfl

private theorem srpq_trace_ind {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym)
    (Inv : RAMState → Prop) (Em : RAMState → (ℕ × ℕ) → Prop) (dB mB : ℕ)
    (hstep : ∀ st, Inv st →
      let inp := encodeDBQuery (D, q)
      let (st', s, m) := srpqNextProg.exec inp st
      s ≤ dB ∧ m ≤ mB ∧
      (st'.regs 11 = 0 → ∀ p ∈ D.rpqEvalNat q, Em st p) ∧
      (st'.regs 11 ≠ 0 →
        let item := (st'.regs 12, st'.regs 13)
        item ∈ D.rpqEvalNat q ∧ ¬ Em st item ∧ Inv st' ∧
        (∀ p, Em st' p ↔ p = item ∨ Em st p) ∧
        (∀ p ∈ D.rpqEvalNat q, ¬ Em st' p → item.1 ≤ p.1))) :
    ∀ (k : ℕ) (st : RAMState) (rem : Finset (ℕ × ℕ)), Inv st →
      (∀ p, p ∈ rem ↔ p ∈ D.rpqEvalNat q ∧ ¬ Em st p) →
      rem.card = k →
      let (items, dMax, mMax, done) := srpqEnumRAM.runTrace (encodeDBQuery (D, q)) (k + 1) st
      done = true ∧ items.Nodup ∧
      (∀ p, p ∈ items ↔ p ∈ D.rpqEvalNat q ∧ ¬ Em st p) ∧
      items.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      dMax ≤ 1 + dB ∧ mMax ≤ mB := by
  intro k
  induction k with
  | zero =>
    intro st rem hinv hrem hcard
    have hstep0 := hstep st hinv
    dsimp only at hstep0
    apply with_triple (srpqNextProg.exec (encodeDBQuery (D, q)) st)
    intro st' s m hr
    rw [hr] at hstep0; dsimp only at hstep0
    rcases hstep0 with ⟨hs, hm, hdone0, hmore⟩
    have h11 : st'.regs 11 = 0 := by
      by_contra hne
      have ⟨hin, hnem, _, _, _⟩ := hmore hne
      have hpos : 0 < rem.card := Finset.card_pos.mpr ⟨_, (hrem _).mpr ⟨hin, hnem⟩⟩
      omega
    rw [srpqEnumRAM_runTrace_succ, hr]; dsimp only
    simp only [h11, ↓reduceIte]
    refine ⟨trivial, List.nodup_nil, fun p ↦ ?_, List.Pairwise.nil, by omega, hm⟩
    simp only [List.not_mem_nil, false_iff, not_and, Classical.not_not]
    exact hdone0 h11 p
  | succ k ih =>
    intro st rem hinv hrem hcard
    have hstep0 := hstep st hinv
    dsimp only at hstep0
    apply with_triple (srpqNextProg.exec (encodeDBQuery (D, q)) st)
    intro st' s m hr
    rw [hr] at hstep0; dsimp only at hstep0
    rcases hstep0 with ⟨hs, hm, hdone0, hmore⟩
    have h11 : st'.regs 11 ≠ 0 := by
      intro h0
      have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨p, hp⟩
      have hp' := (hrem p).mp hp
      exact hp'.2 (hdone0 h0 p hp'.1)
    obtain ⟨hin, hnem, hinv', hem', hsemi⟩ := hmore h11
    set item := (st'.regs 12, st'.regs 13)
    have hrem' : ∀ p, p ∈ rem.erase item ↔ p ∈ D.rpqEvalNat q ∧ ¬ Em st' p := fun p ↦ by
      rw [Finset.mem_erase, hrem p, hem' p, not_or]
      tauto
    have hcard' : (rem.erase item).card = k := by
      rw [Finset.card_erase_of_mem ((hrem item).mpr ⟨hin, hnem⟩), hcard]
      omega
    have hrec := ih st' (rem.erase item) hinv' hrem' hcard'
    rw [srpqEnumRAM_runTrace_succ, hr]; dsimp only
    simp only [h11, ↓reduceIte]
    apply with_quad (srpqEnumRAM.runTrace (encodeDBQuery (D, q)) (k + 1) st')
    intro rest dR mR doneR htr
    rw [htr] at hrec ⊢; dsimp only at hrec ⊢
    rcases hrec with ⟨hdR, hndR, hmemR, hpwR, hdMaxR, hmMaxR⟩
    refine ⟨hdR, List.nodup_cons.mpr
        ⟨fun hmem ↦ ((hmemR item).mp hmem).2 ((hem' item).mpr (Or.inl rfl)), hndR⟩,
      fun p ↦ ?_,
      List.pairwise_cons.mpr ⟨fun b hb ↦ hsemi b ((hmemR b).mp hb).1 ((hmemR b).mp hb).2, hpwR⟩,
      max_le (by omega) hdMaxR, max_le hm hmMaxR⟩
    rw [List.mem_cons, hmemR p, hem' p, not_or]
    constructor
    · rintro (rfl | ⟨hp, _, hnem'⟩)
      · exact ⟨hin, hnem⟩
      · exact ⟨hp, hnem'⟩
    · rintro ⟨hp, hnem'⟩
      by_cases hpeq : p = item
      · exact Or.inl hpeq
      · exact Or.inr ⟨hp, hpeq, hnem'⟩

/-- Explicit-output specification of `srpqEnumRAM` on any `(D, q)` with `q ∈ SRPQ`. -/
theorem srpqEnumRAM_spec_eq {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (hq : q ∈ SRPQ)
    (st0 : RAMState) (sp mp : ℕ)
    (hP : srpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init = (st0, sp, mp))
    (items : List (ℕ × ℕ)) (dMax mMax : ℕ) (done : Bool)
    (hT : srpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0 =
      (items, dMax, mMax, done)) :
    let inp := encodeDBQuery (D, q)
    let target := D.rpqEvalNat q
    done = true ∧ items.Nodup ∧ (∀ p, p ∈ items ↔ p ∈ target) ∧
    items.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
    mp ≤ (inp.baseBound + (1 + sp) + 2) ^ srpqEnumRAM.wExp ∧
    srpqEnumRAM.TraceWordBounded inp (target.card + 1) (1 + sp) st0 ∧
    1 + sp ≤ 46 * D.toGraphDB.edges.card + 24 * D.numVerts * (Fintype.card Sym + 1) +
      24 * D.numVerts + 12 * q.toPrefixTokens.length + 46 ∧
    dMax ≤ 27 * max 1 D.toGraphDB.maxDegree + 36 := by
  set inp := encodeDBQuery (D, q)
  set N := D.numVerts
  set K := Fintype.card Sym + 1
  set E := D.toGraphDB.edges.card
  set L := q.toPrefixTokens.length
  have hrP : srpqPrepProg.exec inp .init = (st0, sp, mp) := by
    rwa [srpqEnumRAM_prep] at hP
  have hprep := srpqPrepProg_spec D q hq
  dsimp only at hprep
  rw [hrP] at hprep; dsimp only at hprep
  have hpost := hprep.1; have hsp_le := hprep.2.1; have hmp_le := hprep.2.2
  have hbb_NK : N * K + 1 ≤ inp.baseBound := by
    have h1 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 = N * K + 1 :=
      (encodeAdjGraph_spec D.toAdjSigmaGraph).2.1
    have h2 : inp.bankLen 1 = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 := by
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
    rw [← h1, ← h2]; exact inp.bankLen_le_baseBound 1
  have hbb_E : E ≤ inp.baseBound := by
    have h1 : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 = E :=
      (encodeAdjGraph_spec D.toAdjSigmaGraph).2.2.1
    have h2 : inp.bankLen 2 = (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 := by
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
    rw [← h1, ← h2]; exact inp.bankLen_le_baseBound 2
  have hbb_L : L ≤ inp.baseBound := by
    have h1 : inp.bankLen 3 = L := by simp [inp, encodeDBQuery_eq, L]
    rw [← h1]; exact inp.bankLen_le_baseBound 3
  have hbb_K : K ≤ inp.baseBound := by
    have h1 : (encodeAdjGraph D.toAdjSigmaGraph).read 0 1 = K :=
      (encodeAdjGraph_spec D.toAdjSigmaGraph).2.2.2.2.1
    have h2 : inp.read 0 1 = (encodeAdjGraph D.toAdjSigmaGraph).read 0 1 := by
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
    rw [← h1, ← h2]; exact inp.read_le_baseBound 0 1
  have hbb_N : N ≤ inp.baseBound := by
    have h1 : (encodeAdjGraph D.toAdjSigmaGraph).read 0 0 = N :=
      (encodeAdjGraph_spec D.toAdjSigmaGraph).2.2.2.1
    have h2 : inp.read 0 0 = (encodeAdjGraph D.toAdjSigmaGraph).read 0 0 := by
      simp [inp, encodeDBQuery_eq, encodeAdjGraph_eq]
    rw [← h1, ← h2]; exact inp.read_le_baseBound 0 0
  have h2bb : 2 ≤ inp.baseBound := inp.two_le_baseBound
  have hmp_wb : mp ≤ (inp.baseBound + (1 + sp) + 2) ^ srpqEnumRAM.wExp := by
    rw [srpqEnumRAM_wExp]
    have hZ : 4 ≤ inp.baseBound + (1 + sp) + 2 := by omega
    have h1 : mp ≤ inp.baseBound + 32 := by
      dsimp only [N, K, E, L] at hbb_NK hbb_E hbb_L hbb_K
      exact hmp_le.trans (by repeat' first | apply max_le | omega)
    have h2 : inp.baseBound + 32 ≤ (inp.baseBound + (1 + sp) + 2) ^ 4 := by
      have : 32 ≤ (inp.baseBound + (1 + sp) + 2) ^ 3 :=
        (by decide : 32 ≤ 4 ^ 3).trans (Nat.pow_le_pow_left hZ 3)
      nlinarith
    exact h1.trans h2
  have hmB_wb : ∀ (t : ℕ), max N (max E (max (st0.regs 4) 30)) ≤
      (inp.baseBound + ((1 + sp) + t) + 2) ^ 4 := fun t ↦ by
    have h4_leN : st0.regs 4 ≤ max 1 N := hpost.2.2.2.2.2.1.trans (max_le_max_left 1
      (by have := D.toGraphDB.graph.maxDegree_le_card_verts
          simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq, GraphDB.maxDegree_eq,
            N] using this))
    have hZ : 4 ≤ inp.baseBound + ((1 + sp) + t) + 2 := by omega
    have h30 : 30 ≤ (inp.baseBound + ((1 + sp) + t) + 2) ^ 4 :=
      (by decide : 30 ≤ 4 ^ 4).trans (Nat.pow_le_pow_left hZ 4)
    have hbb_pow : inp.baseBound ≤ (inp.baseBound + ((1 + sp) + t) + 2) ^ 4 :=
      (by omega : inp.baseBound ≤ inp.baseBound + ((1 + sp) + t) + 2).trans
        (Nat.le_self_pow (by decide) _)
    exact max_le (hbb_N.trans hbb_pow) (max_le (hbb_E.trans hbb_pow)
      (max_le ((h4_leN.trans (max_le (by omega) hbb_N)).trans hbb_pow) h30))
  -- Helper: uniform `TraceWordBounded` from uniform per-step word bound `m ≤ mB`
  have htwb_of_inv : ∀ (Inv : RAMState → Prop), Inv st0 →
      (∀ st, Inv st →
        let r := srpqNextProg.exec inp st
        r.2.2 ≤ max N (max E (max (st0.regs 4) 30)) ∧ (r.1.regs 11 ≠ 0 → Inv r.1)) →
      ∀ f t st, Inv st → srpqEnumRAM.TraceWordBounded inp f ((1 + sp) + t) st := by
    intro Inv _ hstep f
    induction f with
    | zero => intro _ _ _; trivial
    | succ f ih =>
      intro t st hinv
      have hs := hstep st hinv
      rw [srpqEnumRAM_twb_succ]
      apply with_triple (srpqNextProg.exec inp st)
      intro st' s m hr
      rw [hr] at hs ⊢; dsimp only at hs ⊢
      have heq : (1 + sp) + t + 1 + s = (1 + sp) + (t + 1 + s) := by omega
      refine ⟨by rw [heq]; exact hs.1.trans (hmB_wb (t + 1 + s)), ?_⟩
      by_cases h0 : st'.regs 11 = 0
      · exact Or.inl h0
      · rw [heq]; exact Or.inr (ih (t + 1 + s) st' (hs.2 h0))
  -- Split on `st0.regs 3 = 0` vs `st0.regs 3 = 1`
  have hr0 := hpost.1; have hr2 := hpost.2.2.1; have hr3_le := hpost.2.2.2.1
  have h4ge := hpost.2.2.2.2.1; have h4le := hpost.2.2.2.2.2.1
  have h5le := hpost.2.2.2.2.2.2.1; have hr6 := hpost.2.2.2.2.2.2.2.1
  have hr7 := hpost.2.2.2.2.2.2.2.2.1; have hr8 := hpost.2.2.2.2.2.2.2.2.2.1
  have hr9 := hpost.2.2.2.2.2.2.2.2.2.2.1; have hr10 := hpost.2.2.2.2.2.2.2.2.2.2.2.1
  have h29_0 := hpost.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h22N := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpw := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hact := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcase0 := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcase1 := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only
  rcases (by omega : st0.regs 3 = 0 ∨ st0.regs 3 = 1) with hr3_0 | hr3_1
  · -- Case `r3 = 0` (`IsSymAlt q`)
    have hinv0 : SRPQInv0 D q st0 :=
      ⟨hr0, hr2, hr3_0, h4ge, h4le, h5le, by omega, h22N, hpw, hact, hcase0 hr3_0,
        fun h0lt ↦ by
          have := (hact (st0.mem 26 0)).mp (active_mem_of_lt st0 (by omega))
          rw [hr6, hr9]; omega,
        fun _ ↦ hr9⟩
    have hrem0 : ∀ p, p ∈ D.rpqEvalNat q ↔ p ∈ D.rpqEvalNat q ∧ ¬ srpqEmitted0 D q st0 p :=
      fun p ↦ ⟨fun hp ↦ ⟨hp, by
        rintro (⟨t, ht, _, _⟩ | ⟨_, _, hm⟩)
        · omega
        · simp [hr9, bankSlice_eq] at hm⟩, fun h ↦ h.1⟩
    have htr := srpq_trace_ind D q
      (fun st ↦ SRPQInv0 D q st ∧ st.regs 4 = st0.regs 4) (srpqEmitted0 D q) 25
      (max N (max E (max (st0.regs 4) 30)))
      (fun st ⟨hinv, h4eq⟩ ↦ by
        have hs := srpqNext0_step D q st hinv
        dsimp only at hs ⊢
        apply with_triple (srpqNextProg.exec inp st)
        intro st' s m hr
        rw [hr] at hs ⊢; dsimp only at hs ⊢
        by_cases h6 : st.regs 6 = st.regs 5
        · have hc := hs.2.2.1 h6
          exact ⟨hs.1, by rw [← h4eq]; exact hs.2.1, fun _ ↦ hc.2, fun hne ↦ absurd hc.1 hne⟩
        · have hm := hs.2.2.2 (by have := hinv.2.2.2.2.2.2.1; omega)
          have h11 := hm.1; have h12 := hm.2.1; have h13 := hm.2.2.1
          have hin := hm.2.2.2.1; have hnem := hm.2.2.2.2.1; have hinv' := hm.2.2.2.2.2.1
          have h4' := hm.2.2.2.2.2.2.1; have hem' := hm.2.2.2.2.2.2.2.1
          have hsemi := hm.2.2.2.2.2.2.2.2
          exact ⟨hs.1, by rw [← h4eq]; exact hs.2.1, fun h0 ↦ by omega,
            fun _ ↦ ⟨by rwa [h12, h13], by rwa [h12, h13], ⟨hinv', h4'.trans h4eq⟩,
              fun p ↦ by rw [h12, h13]; exact hem' p,
              fun p hp hn ↦ by rw [h12]; exact hsemi p hp hn⟩⟩)
      (D.rpqEvalNat q).card st0 (D.rpqEvalNat q) ⟨hinv0, rfl⟩ hrem0 rfl
    rw [hT] at htr; dsimp only at htr
    have hdMax := htr.2.2.2.2
    refine ⟨htr.1, htr.2.1, fun p ↦ (htr.2.2.1 p).trans (hrem0 p).symm,
      htr.2.2.2.1, hmp_wb, ?_, by dsimp only [K]; clear * - hsp_le; omega, by omega⟩
    have htwb := htwb_of_inv (fun st ↦ SRPQInv0 D q st ∧ st.regs 4 = st0.regs 4) ⟨hinv0, rfl⟩
      (fun st ⟨hinv, h4eq⟩ ↦ by
        have hs := srpqNext0_step D q st hinv
        dsimp only at hs ⊢
        apply with_triple (srpqNextProg.exec inp st)
        intro st' s m hr
        rw [hr] at hs ⊢; dsimp only at hs ⊢
        refine ⟨by rw [← h4eq]; exact hs.2.1, fun hne ↦ ?_⟩
        have h6lt : st.regs 6 < st.regs 5 := by
          by_contra hge
          have h6eq : st.regs 6 = st.regs 5 := by have := hinv.2.2.2.2.2.2.1; omega
          exact hne (hs.2.2.1 h6eq).1
        have hm := hs.2.2.2 h6lt
        exact ⟨hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1.trans h4eq⟩)
      ((D.rpqEvalNat q).card + 1) 0 st0 ⟨hinv0, rfl⟩
    simpa only [Nat.add_zero] using htwb
  · -- Case `r3 = 1` (`q = .concat r₁ r₂`)
    rcases hcase1 hr3_1 with ⟨r₁, r₂, h₁, h₂, hq_eq, h24N, hv_spec, hu_spec⟩
    subst hq_eq
    have hinv1 : SRPQInv1 D r₁ r₂ st0 :=
      ⟨hr0, hr2, hr3_1, h4ge, h4le, h5le, by omega, h22N, h24N, hpw, hact, hv_spec, hu_spec,
        fun h0lt ↦ by
          have hu0 := (hact (st0.mem 26 0)).mp (active_mem_of_lt st0 (by omega))
          rw [hr6, hr7, hr8, hr9, hr10]
          refine ⟨le_rfl, Nat.zero_le _, Nat.zero_le _,
            fun _ ↦ by
              simp only [Nat.add_zero]
              have hv_in : st0.mem 23 (st0.mem 22 (st0.mem 26 0)) ∈
                  bankSlice st0 23 (st0.mem 22 (st0.mem 26 0)) (st0.mem 22 (st0.mem 26 0 + 1)) :=
                (mem_bankSlice_iff ..).mpr ⟨0, by omega, by simp⟩
              obtain ⟨huv', w', hw'⟩ := (hu_spec _ hu0.1).2.2.2.2 _ |>.mp hv_in
              rcases (mem_bankSlice_iff ..).mp ((hv_spec _ huv'.2.1).2.2.2 w' |>.mpr hw') with
                ⟨p, hp, _⟩
              omega,
            fun h0 ↦ by omega, fun _ ↦ by simp, by simp [bankSlice_eq],
            fun x ↦ by
              simp only [bankSlice_eq, Nat.sub_zero, List.range_zero, List.map_nil,
                List.not_mem_nil, false_iff, scannedList_eq, List.flatMap_nil, List.nil_append]
              split_ifs <;> simp,
            fun x ↦ ⟨by simp [h29_0 x], by simp [h29_0 x, bankSlice_eq]⟩⟩,
        fun _ ↦ ⟨hr7, hr8, hr9, hr10, fun x ↦ by simp [h29_0 x]⟩⟩
    have hrem1 : ∀ p, p ∈ D.rpqEvalNat (.concat r₁ r₂) ↔
        p ∈ D.rpqEvalNat (.concat r₁ r₂) ∧ ¬ srpqEmitted1 D r₁ r₂ st0 p :=
      fun p ↦ ⟨fun hp ↦ ⟨hp, by
        rintro (⟨t, ht, _, _⟩ | ⟨_, _, hm⟩)
        · omega
        · simp [hr7, bankSlice_eq] at hm⟩, fun h ↦ h.1⟩
    have htr := srpq_trace_ind D (.concat r₁ r₂)
      (fun st ↦ SRPQInv1 D r₁ r₂ st ∧ st.regs 4 = st0.regs 4) (srpqEmitted1 D r₁ r₂)
      (27 * max 1 D.toGraphDB.maxDegree + 35) (max N (max E (max (st0.regs 4) 30)))
      (fun st ⟨hinv, h4eq⟩ ↦ by
        have hs := srpqNext1_step D r₁ r₂ h₁ h₂ st hinv
        dsimp only at hs ⊢
        apply with_triple (srpqNextProg.exec inp st)
        intro st' s m hr
        rw [hr] at hs ⊢; dsimp only at hs ⊢
        have h4le_st : st.regs 4 ≤ max 1 D.toGraphDB.maxDegree := hinv.2.2.2.2.1
        by_cases h6 : st.regs 6 = st.regs 5
        · have hc := hs.2.2.1 h6
          exact ⟨by omega, by rw [← h4eq]; exact hs.2.1, fun _ ↦ hc.2, fun hne ↦ absurd hc.1 hne⟩
        · have hm := hs.2.2.2 (by have := hinv.2.2.2.2.2.2.1; omega)
          rcases hm with ⟨u, w, h11, h12, h13, _, hin, hnem, hinv', h4', hem', hsemi⟩
          exact ⟨by omega, by rw [← h4eq]; exact hs.2.1, fun h0 ↦ by omega,
            fun _ ↦ ⟨by rwa [h12, h13], by rwa [h12, h13], ⟨hinv', h4'.trans h4eq⟩,
              fun p ↦ by rw [h12, h13]; exact hem' p,
              fun p hp hn ↦ by rw [h12]; exact hsemi p hp hn⟩⟩)
      (D.rpqEvalNat (.concat r₁ r₂)).card st0 (D.rpqEvalNat (.concat r₁ r₂)) ⟨hinv1, rfl⟩ hrem1 rfl
    rw [hT] at htr; dsimp only at htr
    have hdMax := htr.2.2.2.2
    refine ⟨htr.1, htr.2.1, fun p ↦ (htr.2.2.1 p).trans (hrem1 p).symm,
      htr.2.2.2.1, hmp_wb, ?_, by dsimp only [K]; clear * - hsp_le; omega, by omega⟩
    have htwb := htwb_of_inv (fun st ↦ SRPQInv1 D r₁ r₂ st ∧ st.regs 4 = st0.regs 4) ⟨hinv1, rfl⟩
      (fun st ⟨hinv, h4eq⟩ ↦ by
        have hs := srpqNext1_step D r₁ r₂ h₁ h₂ st hinv
        dsimp only at hs ⊢
        apply with_triple (srpqNextProg.exec inp st)
        intro st' s m hr
        rw [hr] at hs ⊢; dsimp only at hs ⊢
        refine ⟨by rw [← h4eq]; exact hs.2.1, fun hne ↦ ?_⟩
        have h6lt : st.regs 6 < st.regs 5 := by
          by_contra hge
          have h6eq : st.regs 6 = st.regs 5 := by have := hinv.2.2.2.2.2.2.1; omega
          exact hne (hs.2.2.1 h6eq).1
        rcases hs.2.2.2 h6lt with ⟨_, _, _, _, _, _, _, _, hinv', h4', _, _⟩
        exact ⟨hinv', h4'.trans h4eq⟩)
      ((D.rpqEvalNat (.concat r₁ r₂)).card + 1) 0 st0 ⟨hinv1, rfl⟩
    simpa only [Nat.add_zero] using htwb

/-- Full specification of `srpqEnumRAM` on any `(D, q)` with `q ∈ SRPQ`. -/
theorem srpqEnumRAM_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (hq : q ∈ SRPQ) :
    let inp := encodeDBQuery (D, q)
    let target := D.rpqEvalNat q
    ∃ st0 sp mp items dMax mMax done,
      srpqEnumRAM.prep.exec inp .init = (st0, sp, mp) ∧
      srpqEnumRAM.runTrace inp (target.card + 1) st0 = (items, dMax, mMax, done) ∧
      done = true ∧ items.Nodup ∧ (∀ p, p ∈ items ↔ p ∈ target) ∧
      items.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      mp ≤ (inp.baseBound + (1 + sp) + 2) ^ srpqEnumRAM.wExp ∧
      srpqEnumRAM.TraceWordBounded inp (target.card + 1) (1 + sp) st0 ∧
      1 + sp ≤ 46 * D.toGraphDB.edges.card + 24 * D.numVerts * (Fintype.card Sym + 1) +
        24 * D.numVerts + 12 * q.toPrefixTokens.length + 46 ∧
      dMax ≤ 27 * max 1 D.toGraphDB.maxDegree + 36 := by
  dsimp only
  rcases hP : srpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init with ⟨st0, sp, mp⟩
  rcases hT : srpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0 with
    ⟨items, dMax, mMax, done⟩
  exact ⟨st0, sp, mp, items, dMax, mMax, done, rfl, hT,
    srpqEnumRAM_spec_eq D q hq st0 sp mp hP items dMax mMax done hT⟩

/-! ### 6. Theorem 7.9 (`srpqTheorem`) -/

/-- **Theorem 7.9** (`SRPQTheorem`): Semi-sorted `RPQ-Enum(SRPQ)` can be solved on a Word-RAM with
`O(|D| + |q|)` preprocessing (in data complexity, `O(|D|)`) and `O(Δ(D))` worst-case delay. -/
theorem srpqTheorem (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    ∃ E : RAMEnumerator,
      E.EnumeratesSemiSortedOn (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ SRPQ)
        (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
      E.HasPrepAndDelayOn (fun p : AdjGraphDB Sym × RE Sym ↦ p.2 ∈ SRPQ)
        (encodeDBQuery (Sym := Sym)) (fun p ↦ p.1.rpqEvalNat p.2)
        (fun p ↦ (p.1.toGraphDB.graph.size : ℝ) + (p.2.size : ℝ))
        (fun p ↦ (p.1.toGraphDB.maxDegree : ℝ)) := by
  refine ⟨srpqEnumRAM, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨D, q⟩ hq
    dsimp only [RAMEnumerator.EnumeratesOn_iff]
    apply with_triple (srpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init)
    intro st0 sp mp hP
    rw [hP]; dsimp only
    apply with_quad (srpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0)
    intro items dMax mMax done hT
    rw [hT]; dsimp only
    have h := srpqEnumRAM_spec_eq D q hq st0 sp mp hP items dMax mMax done hT
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · rintro ⟨D, q⟩ hq
    dsimp only [RAMEnumerator.runAll_eq]
    apply with_triple (srpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init)
    intro st0 sp mp hP
    rw [hP]; dsimp only
    apply with_quad (srpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0)
    intro items dMax mMax done hT
    rw [hT]; dsimp only
    exact (srpqEnumRAM_spec_eq D q hq st0 sp mp hP items dMax mMax done hT).2.2.2.1
  · refine ⟨46 + 24 * (Fintype.card Sym + 1 : ℝ) + 24 + 12 + 46, by positivity, ?_⟩
    rintro ⟨D, q⟩ hq
    dsimp only [RAMEnumerator.runAll_eq]
    apply with_triple (srpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init)
    intro st0 sp mp hP
    rw [hP]; dsimp only
    apply with_quad (srpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0)
    intro items dMax mMax done hT
    have h := srpqEnumRAM_spec_eq D q hq st0 sp mp hP items dMax mMax done hT
    have h1 : ((1 + sp : ℕ) : ℝ) ≤
        46 * (D.toGraphDB.edges.card : ℝ) +
        24 * (D.numVerts : ℝ) * ((Fintype.card Sym + 1 : ℕ) : ℝ) +
        24 * (D.numVerts : ℝ) + 12 * (q.toPrefixTokens.length : ℝ) + 46 := by
      exact_mod_cast h.2.2.2.2.2.2.1
    have htok : (q.toPrefixTokens.length : ℝ) ≤ (q.size : ℝ) := by
      rw [q.length_toPrefixTokens]; exact Nat.cast_le.mpr q.nodeCount_le_size
    have hN_sz : (D.numVerts : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
      have : D.numVerts ≤ D.toGraphDB.graph.size := by
        simp [SigmaGraph.size_eq, AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq]
      exact_mod_cast this
    have hE_sz : (D.toGraphDB.edges.card : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := by
      have : D.toGraphDB.edges.card ≤ D.toGraphDB.graph.size := by
        simp [SigmaGraph.size_eq, AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq,
          GraphDB.edges_eq]
      exact_mod_cast this
    set M : ℝ := max 1 ((D.toGraphDB.graph.size : ℝ) + (q.size : ℝ))
    have hmax1 : (1 : ℝ) ≤ M := le_max_left _ _
    have hmax2 : (D.toGraphDB.graph.size : ℝ) + (q.size : ℝ) ≤ M := le_max_right _ _
    have hDnn : (0 : ℝ) ≤ (D.toGraphDB.graph.size : ℝ) := Nat.cast_nonneg _
    have hqnn : (0 : ℝ) ≤ (q.size : ℝ) := Nat.cast_nonneg _
    have hN_le : (D.numVerts : ℝ) ≤ M := by linarith
    have hE_le : (D.toGraphDB.edges.card : ℝ) ≤ M := by linarith
    have hq_le : (q.size : ℝ) ≤ M := by linarith
    have hNK : 24 * (D.numVerts : ℝ) * ((Fintype.card Sym : ℝ) + 1) ≤
        24 * ((Fintype.card Sym : ℝ) + 1) * M := by
      have hmul := mul_le_mul_of_nonneg_left hN_le
        (by positivity : (0 : ℝ) ≤ 24 * ((Fintype.card Sym : ℝ) + 1))
      linarith
    push_cast at h1 ⊢
    linarith
  · refine ⟨63, by positivity, ?_⟩
    rintro ⟨D, q⟩ hq
    dsimp only [RAMEnumerator.runAll_eq]
    apply with_triple (srpqEnumRAM.prep.exec (encodeDBQuery (D, q)) .init)
    intro st0 sp mp hP
    rw [hP]; dsimp only
    apply with_quad (srpqEnumRAM.runTrace (encodeDBQuery (D, q)) ((D.rpqEvalNat q).card + 1) st0)
    intro items dMax mMax done hT
    rw [hT]; dsimp only
    have h := srpqEnumRAM_spec_eq D q hq st0 sp mp hP items dMax mMax done hT
    have h1 : (dMax : ℝ) ≤ 27 * max 1 (D.toGraphDB.maxDegree : ℝ) + 36 := by
      have h0 : dMax ≤ 27 * max 1 D.toGraphDB.maxDegree + 36 := h.2.2.2.2.2.2.2
      have h0R : (dMax : ℝ) ≤ 27 * ((max 1 D.toGraphDB.maxDegree : ℕ) : ℝ) + 36 := by
        exact_mod_cast h0
      simpa only [Nat.cast_max, Nat.cast_one] using h0R
    have hmax1 : (1 : ℝ) ≤ max 1 (D.toGraphDB.maxDegree : ℝ) := le_max_left _ _
    linarith

/-! ### 7. Theorem 7.11 (`shortRPQLowerBoundTheorem`) -/

/-- The constant two-step query `qTwoA = a · a` belongs to `SRPQ`. -/
theorem qTwoA_mem_srpq : qTwoA ∈ SRPQ :=
  Or.inr ⟨.atom (some 0), .atom (some 0), .sym 0, .sym 0, rfl⟩

/-- **Theorem 7.11** (`shortRPQLowerBoundTheorem`): If `RPQ-Enum(SRPQ)` can be solved in a
combinatorial class `𝒞` (closed under `toFullEval` and `bmmOfRPQEval`) with preprocessing
`O(|V_D|^{3 - ε} f(|q|))` and delay `O(Δ(D)^{1 - ε} f(|q|))` for some `ε > 0` and `f : ℕ → ℝ`,
then `ComBMMHypothesis 𝒞` fails. -/
theorem shortRPQLowerBoundTheorem (𝒞 : Set WordRAM)
    (hClosedEvalBMM : ∀ E : RAMEnumerator, E.toFullEval rpqEnumFuelExpr ∈ 𝒞 →
      bmmOfRPQEval (E.toFullEval rpqEnumFuelExpr) ∈ 𝒞)
    (ε : ℝ) (hε : 0 < ε) (f : ℕ → ℝ)
    (hAlg : ∃ E : RAMEnumerator,
      E.toFullEval rpqEnumFuelExpr ∈ 𝒞 ∧
      E.EnumeratesOn (fun p : AdjGraphDB (Fin 1) × RE (Fin 1) ↦ p.2 ∈ SRPQ)
        (encodeDBQuery (Sym := Fin 1)) (fun p ↦ p.1.rpqEvalNat p.2) ∧
      E.HasPrepAndDelayOn (fun p : AdjGraphDB (Fin 1) × RE (Fin 1) ↦ p.2 ∈ SRPQ)
        (encodeDBQuery (Sym := Fin 1)) (fun p ↦ p.1.rpqEvalNat p.2)
        (fun p ↦ (p.1.numVerts : ℝ) ^ (3 - ε) * f p.2.size)
        (fun p ↦ (p.1.toGraphDB.maxDegree : ℝ) ^ (1 - ε) * f p.2.size)) :
    ¬ ComBMMHypothesis 𝒞 := by
  rcases hAlg with ⟨E, hE_mem, henum, ⟨C₁, hC₁, hp⟩, ⟨C₂, hC₂, hd⟩⟩
  have henum_bmm : E.Enumerates (fun I : BMMInst ↦ encodeDBQuery (bmmDB I, qTwoA))
      (fun I : BMMInst ↦ (bmmDB I).rpqEvalNat qTwoA) :=
    fun I ↦ henum (bmmDB I, qTwoA) qTwoA_mem_srpq
  obtain ⟨hComp, hTime⟩ := E.toFullEval_spec
    (fun I : BMMInst ↦ encodeDBQuery (bmmDB I, qTwoA))
    (fun I : BMMInst ↦ (bmmDB I).rpqEvalNat qTwoA)
    rpqEnumFuelExpr henum_bmm
    (fun I r ↦ rpqEnumFuelExpr_eval_ge (bmmDB I) qTwoA r)
    (fun I r ↦ rpqEnumFuelExpr_maxVal_le E (bmmDB I) qTwoA r)
  obtain ⟨hB_comp, hB_step⟩ := bmmOfRPQEval_spec_on (E.toFullEval rpqEnumFuelExpr) hComp
  let δ : ℝ := min 1 ε
  have hδ_pos : 0 < δ := lt_min zero_lt_one hε
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leε : δ ≤ ε := min_le_right _ _
  set fg : ℝ := max 1 (f qTwoA.size)
  have hfg1 : (1 : ℝ) ≤ fg := le_max_left _ _
  have hf_le : f qTwoA.size ≤ fg := le_max_right _ _
  intro hBMM
  apply hBMM δ hδ_pos
  refine ⟨bmmOfRPQEval (E.toFullEval rpqEnumFuelExpr), hClosedEvalBMM _ hE_mem, hB_comp,
    9 * C₁ * 27 * fg + 18 * C₂ * 27 * fg + 400, by positivity, fun I ↦ ?_⟩
  set D := bmmDB I
  have hstepR : ((bmmOfRPQEval (E.toFullEval rpqEnumFuelExpr)).time (encodeBMM I) : ℝ) ≤
      3 * ((E.toFullEval rpqEnumFuelExpr).time (encodeDBQuery (D, qTwoA)) : ℝ) +
      45 * (I.n : ℝ) * (I.n : ℝ) + 55 * (I.n : ℝ) + 80 := by exact_mod_cast hB_step I
  have ht : ((E.toFullEval rpqEnumFuelExpr).time (encodeDBQuery (D, qTwoA)) : ℝ) ≤
      3 * ((E.runAll (encodeDBQuery (D, qTwoA)) ((D.rpqEvalNat qTwoA).card + 1)).2.1 : ℝ) +
      (3 * ((E.runAll (encodeDBQuery (D, qTwoA)) ((D.rpqEvalNat qTwoA).card + 1)).2.2.1 : ℝ) + 6) *
        (((D.rpqEvalNat qTwoA).card : ℝ) + 1) + (rpqEnumFuelExpr.ops : ℝ) + 10 := by
    exact_mod_cast hTime I
  have hops : (rpqEnumFuelExpr.ops : ℝ) = 2 := by norm_num [rpqEnumFuelExpr_eq]
  rw [hops] at ht
  set n : ℝ := (I.n : ℝ)
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set S : ℝ := max 1 (n ^ (3 - δ))
  have h1S : (1 : ℝ) ≤ S := le_max_left _ _
  have hpowS : n ^ (3 - δ) ≤ S := le_max_right _ _
  have hN_eq : (D.numVerts : ℝ) = 3 * n := by
    have : D.numVerts = 3 * I.n := by
      dsimp [D, bmmDB_eq, threeLayerDB_numVerts]; omega
    dsimp only [n]; exact_mod_cast this
  have hΔ_leN : (D.toGraphDB.maxDegree : ℝ) ≤ 3 * n := by
    have h1 : D.toGraphDB.maxDegree ≤ D.numVerts := by
      have := D.toGraphDB.graph.maxDegree_le_card_verts
      simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq,
        GraphDB.maxDegree_eq] using this
    have h1R : (D.toGraphDB.maxDegree : ℝ) ≤ (D.numVerts : ℝ) := Nat.cast_le.mpr h1
    linarith
  have hcQ_le : ((D.rpqEvalNat qTwoA).card : ℝ) ≤ 9 * n * n := by
    have h1 : (D.rpqEvalNat qTwoA).card ≤ D.numVerts * D.numVerts := rpqEvalNat_card_le_sq D qTwoA
    have h1R : ((D.rpqEvalNat qTwoA).card : ℝ) ≤ (D.numVerts : ℝ) * (D.numVerts : ℝ) := by
      exact_mod_cast h1
    rw [hN_eq] at h1R; linarith
  have hp_raw := hp (D, qTwoA) qTwoA_mem_srpq
  have hd_raw := hd (D, qTwoA) qTwoA_mem_srpq
  dsimp only at hp_raw hd_raw
  have h0pow : ∀ r : ℝ, (0 : ℝ) ^ r ≤ 1 := fun r ↦ by
    by_cases hr : r = 0
    · rw [hr, Real.rpow_zero]
    · rw [Real.zero_rpow hr]; norm_num
  by_cases hn0 : I.n = 0
  · have hN0 : D.numVerts = 0 := by
      dsimp [D, bmmDB_eq, threeLayerDB_numVerts]; omega
    have hΔ0 : D.toGraphDB.maxDegree = 0 := by
      have := D.toGraphDB.graph.maxDegree_le_card_verts
      have h1 : D.toGraphDB.maxDegree ≤ D.numVerts := by
        simpa [AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.toSigmaGraph_eq,
          GraphDB.maxDegree_eq] using this
      omega
    have hc0 : (D.rpqEvalNat qTwoA).card = 0 := by
      have := rpqEvalNat_card_le_sq D qTwoA; rw [hN0] at this; omega
    have hp_b : max 1 ((D.numVerts : ℝ) ^ (3 - ε) * f qTwoA.size) ≤ fg := by
      rw [hN0, Nat.cast_zero]
      refine max_le hfg1 ((mul_le_mul_of_nonneg_left hf_le (by positivity)).trans ?_)
      have h1 : (0 : ℝ) ^ (3 - ε) * fg ≤ 1 * fg :=
        mul_le_mul_of_nonneg_right (h0pow _) (by positivity)
      linarith
    have hd_b : max 1 ((D.toGraphDB.maxDegree : ℝ) ^ (1 - ε) * f qTwoA.size) ≤ fg := by
      rw [hΔ0, Nat.cast_zero]
      refine max_le hfg1 ((mul_le_mul_of_nonneg_left hf_le (by positivity)).trans ?_)
      have h1 : (0 : ℝ) ^ (1 - ε) * fg ≤ 1 * fg :=
        mul_le_mul_of_nonneg_right (h0pow _) (by positivity)
      linarith
    have hn_zero : n = 0 := by dsimp only [n]; rw [hn0]; norm_num
    have hp_le : ((E.runAll (encodeDBQuery (D, qTwoA)) (0 + 1)).2.1 : ℝ) ≤ C₁ * fg := by
      rw [hc0] at hp_raw; exact hp_raw.trans (mul_le_mul_of_nonneg_left hp_b hC₁.le)
    have hd_le : ((E.runAll (encodeDBQuery (D, qTwoA)) (0 + 1)).2.2.1 : ℝ) ≤ C₂ * fg := by
      rw [hc0] at hd_raw; exact hd_raw.trans (mul_le_mul_of_nonneg_left hd_b hC₂.le)
    rw [hc0, Nat.cast_zero] at ht
    rw [hn_zero] at hstepR
    have hC1fg : 0 ≤ C₁ * fg := by positivity
    have hC2fg : 0 ≤ C₂ * fg := by positivity
    have hC_ge : 9 * C₁ * fg + 9 * C₂ * fg + 134 ≤ 9 * C₁ * 27 * fg + 18 * C₂ * 27 * fg + 400 := by
      linarith
    have hS_mul : (9 * C₁ * 27 * fg + 18 * C₂ * 27 * fg + 400) * 1 ≤
        (9 * C₁ * 27 * fg + 18 * C₂ * 27 * fg + 400) * S :=
      mul_le_mul_of_nonneg_left h1S (by positivity)
    linarith
  · have hn1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have h3n1 : (1 : ℝ) ≤ 3 * n := by linarith
    have h3n_3 : (3 * n) ^ (3 - ε) ≤ 27 * n ^ (3 - δ) := by
      have h1 : (3 * n) ^ (3 - ε) ≤ (3 : ℝ) ^ (3 - δ) * n ^ (3 - δ) := by
        rw [← Real.mul_rpow (by norm_num) hn_nn]
        exact Real.rpow_le_rpow_of_exponent_le h3n1 (by linarith)
      have h3p : (3 : ℝ) ^ (3 - δ) ≤ 27 := by
        calc (3 : ℝ) ^ (3 - δ) ≤ (3 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 27 := by norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right h3p (Real.rpow_nonneg hn_nn _))
    have hΔ_pow : (D.toGraphDB.maxDegree : ℝ) ^ (1 - ε) ≤ 3 * n ^ (1 - δ) := by
      have h1 : (D.toGraphDB.maxDegree : ℝ) ^ (1 - ε) ≤ (3 * n) ^ (1 - δ) := by
        by_cases hΔ0 : D.toGraphDB.maxDegree = 0
        · rw [hΔ0, Nat.cast_zero]
          exact (h0pow _).trans (Real.one_le_rpow h3n1 (by linarith))
        · have hΔ1 : (1 : ℝ) ≤ (D.toGraphDB.maxDegree : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hΔ0
          exact (Real.rpow_le_rpow_of_exponent_le hΔ1 (by linarith)).trans
            (Real.rpow_le_rpow (by positivity) hΔ_leN (by linarith))
      rw [Real.mul_rpow (by norm_num) hn_nn] at h1
      have h3p : (3 : ℝ) ^ (1 - δ) ≤ 3 := by
        calc (3 : ℝ) ^ (1 - δ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 3 := by norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right h3p (Real.rpow_nonneg hn_nn _))
    have hp_b : max 1 ((D.numVerts : ℝ) ^ (3 - ε) * f qTwoA.size) ≤ 27 * fg * S := by
      have h1le : (1 : ℝ) ≤ 27 * fg * S := by
        have hfgS : 1 ≤ fg * S := one_le_mul_of_one_le_of_one_le hfg1 h1S
        linarith
      refine max_le h1le ?_
      rw [hN_eq]
      calc (3 * n) ^ (3 - ε) * f qTwoA.size ≤ (3 * n) ^ (3 - ε) * fg :=
            mul_le_mul_of_nonneg_left hf_le (by positivity)
        _ ≤ (27 * n ^ (3 - δ)) * fg := mul_le_mul_of_nonneg_right h3n_3 (by positivity)
        _ ≤ (27 * S) * fg := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpowS (by norm_num)) (by positivity)
        _ = 27 * fg * S := by ring
    have hd_b : max 1 ((D.toGraphDB.maxDegree : ℝ) ^ (1 - ε) * f qTwoA.size) ≤
        3 * fg * n ^ (1 - δ) := by
      have hpow1 : (1 : ℝ) ≤ n ^ (1 - δ) := Real.one_le_rpow hn1 (by linarith)
      have h1le : (1 : ℝ) ≤ 3 * fg * n ^ (1 - δ) := by
        have hm := one_le_mul_of_one_le_of_one_le hfg1 hpow1
        linarith
      refine max_le h1le ?_
      calc (D.toGraphDB.maxDegree : ℝ) ^ (1 - ε) * f qTwoA.size
          ≤ (D.toGraphDB.maxDegree : ℝ) ^ (1 - ε) * fg :=
            mul_le_mul_of_nonneg_left hf_le (by positivity)
        _ ≤ (3 * n ^ (1 - δ)) * fg := mul_le_mul_of_nonneg_right hΔ_pow (by positivity)
        _ = 3 * fg * n ^ (1 - δ) := by ring
    have hp_le : ((E.runAll (encodeDBQuery (D, qTwoA))
        ((D.rpqEvalNat qTwoA).card + 1)).2.1 : ℝ) ≤ C₁ * (27 * fg * S) :=
      hp_raw.trans (mul_le_mul_of_nonneg_left hp_b hC₁.le)
    have hd_le : ((E.runAll (encodeDBQuery (D, qTwoA))
        ((D.rpqEvalNat qTwoA).card + 1)).2.2.1 : ℝ) ≤ C₂ * (3 * fg * n ^ (1 - δ)) :=
      hd_raw.trans (mul_le_mul_of_nonneg_left hd_b hC₂.le)
    have hnn_S : n * n ≤ S := by
      have hsq : n * n = n ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [hsq]
      exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : (2 : ℝ) ≤ 3 - δ)).trans hpowS
    have hprod_S : n ^ (1 - δ) * (n * n) = n ^ (3 - δ) := by
      have hsq : n * n = n ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [hsq, ← Real.rpow_add (by linarith : (0 : ℝ) < n)]
      congr 1; ring
    have h1_le_nn : (1 : ℝ) ≤ n * n := one_le_mul_of_one_le_of_one_le hn1 hn1
    have hcard_le10 : ((D.rpqEvalNat qTwoA).card : ℝ) + 1 ≤ 10 * (n * n) := by linarith
    have hmul_delay : (3 * ((E.runAll (encodeDBQuery (D, qTwoA))
        ((D.rpqEvalNat qTwoA).card + 1)).2.2.1 : ℝ) + 6) *
        (((D.rpqEvalNat qTwoA).card : ℝ) + 1) ≤ (90 * C₂ * fg + 60) * S := by
      have h1 : 3 * ((E.runAll (encodeDBQuery (D, qTwoA))
          ((D.rpqEvalNat qTwoA).card + 1)).2.2.1 : ℝ) + 6 ≤
          9 * C₂ * fg * n ^ (1 - δ) + 6 := by linarith
      have h2 := mul_le_mul h1 hcard_le10 (by positivity) (by positivity)
      calc _ ≤ (9 * C₂ * fg * n ^ (1 - δ) + 6) * (10 * (n * n)) := h2
        _ = 90 * C₂ * fg * (n ^ (1 - δ) * (n * n)) + 60 * (n * n) := by ring
        _ = 90 * C₂ * fg * n ^ (3 - δ) + 60 * (n * n) := by rw [hprod_S]
        _ ≤ 90 * C₂ * fg * S + 60 * S := by
            have ha := mul_le_mul_of_nonneg_left hpowS (by positivity : 0 ≤ 90 * C₂ * fg)
            have hb := mul_le_mul_of_nonneg_left hnn_S (by norm_num : (0 : ℝ) ≤ 60)
            linarith
        _ = (90 * C₂ * fg + 60) * S := by ring
    have hn_le_S : n ≤ S := by
      have hn_le_nn : n ≤ n * n := by
        have := mul_le_mul_of_nonneg_left hn1 (by linarith : (0 : ℝ) ≤ n)
        linarith
      exact hn_le_nn.trans hnn_S
    have hC2_le : 3 * (90 * C₂ * fg + 60) ≤ 18 * C₂ * 27 * fg + 180 := by
      have : 0 ≤ C₂ * fg := by positivity
      linarith
    calc ((bmmOfRPQEval (E.toFullEval rpqEnumFuelExpr)).time (encodeBMM I) : ℝ)
        ≤ 3 * (3 * (C₁ * (27 * fg * S)) + (90 * C₂ * fg + 60) * S + 2 + 10) +
          45 * (n * n) + 55 * n + 80 := by linarith
      _ ≤ (9 * C₁ * 27 * fg + 18 * C₂ * 27 * fg + 400) * S := by
          have hA : 3 * (90 * C₂ * fg + 60) * S ≤ (18 * C₂ * 27 * fg + 180) * S :=
            mul_le_mul_of_nonneg_right hC2_le (by positivity)
          have hB : 45 * (n * n) ≤ 45 * S := mul_le_mul_of_nonneg_left hnn_S (by norm_num)
          have hC : 55 * n ≤ 55 * S := mul_le_mul_of_nonneg_left hn_le_S (by norm_num)
          have hD : (116 : ℝ) ≤ 116 * S := by linarith
          linarith

end

end Papers.arxiv_2101_01945
