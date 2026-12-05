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

public import Papers.arxiv_2101_01945.NonEnumCheckLowerOVQuery

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1 (Theorem 5.5: OV-Based Combined-Complexity Lower Bounds)

Completes **Theorem 5.5** (`ccCheckLowerOVBoundsTheorem`):
- `ovChunkRAM (swap : Bool) (p : ℕ) (M : WordRAM)`: partitions `A` into `g = ⌈n^{1/p}⌉` chunks of
  size `⌈n / g⌉`, builds the sparse `RPQ-Test` instance `(ovDB, ovQuery, 0, 1)` for each chunk in
  freshly zeroed banks, invokes `M` via `RAMProg.embedSub`, and ORs the answers.
- `ovChunkRAM_spec`: exact correctness, word-boundedness, and per-chunk running-time bound assuming
  only that `M` decides `RPQ-Test` on sparse graph databases (`|E| ≤ 2 |V|`).
- `ccCheckLowerOVBoundsTheorem`: if any of `RPQ-Test`, `RPQ-Boole`, or `RPQ-Witness` can be solved
  in time `O(|D|^2 + |q|^{2 - ε})` or `O(|D|^{2 - ε} + |q|^2)` for some `ε > 0` (even when
  restricted to sparse graph databases `|E| ≤ 2 |V|`), then `OVHypothesis` fails.
-/

namespace Papers.arxiv_2101_01945

public section

private theorem read_encodeDBQuery_lt3 {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (b : ℕ) (hb : b < 3) (i : ℕ) :
    (encodeDBQuery (D, q)).read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i := by
  simp [encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]

/-! ### 1. Sparsity Predicate & Disjointness / Capped-Power Helpers -/

/-- A graph database is sparse (`|E| ≤ 2 |V|`). -/
@[expose] def IsSparseDB {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) : Prop :=
  D.toGraphDB.edges.card ≤ 2 * D.numVerts

theorem IsSparseDB_iff {Sym : Type*} [Fintype Sym] [DecidableEq Sym] (D : AdjGraphDB Sym) :
    IsSparseDB D ↔ D.toGraphDB.edges.card ≤ 2 * D.numVerts := Iff.rfl

/-- Iterated multiplication `cand ^ k` saturating once it reaches or exceeds `n`. -/
@[expose] def cappedPow (n cand : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => if cappedPow n cand k < n then cappedPow n cand k * cand else cappedPow n cand k

theorem cappedPow_spec (n cand : ℕ) (hn : 1 ≤ n) (hc : 1 ≤ cand) :
    ∀ k, (cand ^ k < n → cappedPow n cand k = cand ^ k) ∧
         (n ≤ cand ^ k → n ≤ cappedPow n cand k) ∧
         cappedPow n cand k ≤ max 1 (n * cand)
  | 0 => ⟨fun _ ↦ rfl, fun h ↦ by simpa [cappedPow] using h, le_max_left _ _⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := cappedPow_spec n cand hn hc k
    dsimp only [cappedPow]
    by_cases hlt : cand ^ k < n
    · have heq := h1 hlt
      rw [heq]; simp only [hlt, ↓reduceIte]
      have hpow : cand ^ (k + 1) = cand ^ k * cand := pow_succ cand k
      have hmul : cand ^ k * cand ≤ n * cand := Nat.mul_le_mul_right cand hlt.le
      exact ⟨fun _ ↦ hpow.symm, fun h ↦ by rw [← hpow]; exact h, hmul.trans (le_max_right _ _)⟩
    · have hge : n ≤ cand ^ k := by omega
      have hcp := h2 hge
      have hnot : ¬ cappedPow n cand k < n := by omega
      simp only [hnot, ↓reduceIte]
      have hpow : cand ^ k ≤ cand ^ (k + 1) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hc
      exact ⟨fun h ↦ by omega, fun _ ↦ hcp, h3⟩

/-- Even base coordinate `2 * c + 20` used to allocate banks for OV chunk `c`. -/
@[expose] def ovChunkA (c : ℕ) : ℕ := 2 * c + 20

theorem ovChunkA_eq (c : ℕ) :
    ovChunkA c = 2 * c + 20 := rfl
/-- Starting RAM bank index `Nat.pair (ovChunkA c) 0` for OV chunk `c`. -/
@[expose] def ovChunkBase (c : ℕ) : ℕ := ovChunkA c * ovChunkA c + ovChunkA c

theorem ovChunkBase_eq (c : ℕ) :
    ovChunkBase c = ovChunkA c * ovChunkA c + ovChunkA c := rfl
/-- Scratch RAM bank index for the sub-solver slice of OV chunk `c`. -/
@[expose] def ovChunkSlice (c : ℕ) : ℕ := ovChunkBase c + 5

theorem ovChunkSlice_eq (c : ℕ) :
    ovChunkSlice c = ovChunkBase c + 5 := rfl

theorem ovChunkBase_eq_pair (c k : ℕ) (hk : k < 5) :
    ovChunkBase c + k = Nat.pair (ovChunkA c) k := by
  dsimp only [ovChunkBase, ovChunkA]
  have hnot : ¬ 2 * c + 20 < k := by omega
  rw [Nat.pair]; simp only [hnot, ↓reduceIte]

theorem ovChunkSlice_odd (c : ℕ) : ovChunkSlice c % 2 = 1 := by
  have h : ovChunkSlice c = 2 * ((c + 10) * (2 * c + 20) + (c + 10) + 2) + 1 := by
    dsimp only [ovChunkSlice, ovChunkBase, ovChunkA]; ring
  omega

theorem ovChunkA_even (c : ℕ) : ovChunkA c % 2 = 0 := by
  dsimp only [ovChunkA]; omega

theorem ovChunkBase_ne_pair_slice (c₁ k c₂ b : ℕ) (hk : k < 5) :
    ovChunkBase c₁ + k ≠ Nat.pair (ovChunkSlice c₂) b := by
  rw [ovChunkBase_eq_pair c₁ k hk]
  intro h
  have h1 := congrArg (fun x ↦ (Nat.unpair x).1) h
  simp only [Nat.unpair_pair] at h1
  have he := ovChunkA_even c₁
  have ho := ovChunkSlice_odd c₂
  omega

theorem ovChunkSlice_inj (c₁ c₂ : ℕ) (h : ovChunkSlice c₁ = ovChunkSlice c₂) : c₁ = c₂ := by
  dsimp only [ovChunkSlice, ovChunkBase, ovChunkA] at h
  nlinarith

theorem ovChunkBase_ge (c : ℕ) : 420 ≤ ovChunkBase c := by
  dsimp only [ovChunkBase, ovChunkA]; nlinarith

theorem ovChunkSlice_ge (c : ℕ) : 425 ≤ ovChunkSlice c := by
  have := ovChunkBase_ge c; dsimp only [ovChunkSlice]; omega

theorem ovChunk_pair_slice_ge (c b : ℕ) : 425 ≤ Nat.pair (ovChunkSlice c) b := by
  have h1 := ovChunkSlice_ge c
  have h2 := nat_pair_ge_sq_left (ovChunkSlice c) b
  nlinarith

theorem execFor_inv_lower_aux {rIdx : ℕ} {run : RAMState → RAMState × ℕ × ℕ}
    (Inv : ℕ → RAMState → Prop) (fUp fLo : ℕ → ℕ) (B : ℕ) :
    ∀ rem i st, Inv i st →
      (∀ k, i ≤ k → k < i + rem → ∀ s, Inv k s →
        let res := run (s.setReg rIdx k)
        Inv (k + 1) res.1 ∧ fLo k ≤ res.2.1 ∧ res.2.1 ≤ fUp k ∧ res.2.2 ≤ B) →
      let res := RAMProg.execFor rIdx run rem i st
      Inv (i + rem) res.1 ∧
      (∀ k, i ≤ k → k < i + rem → fLo k ≤ res.2.1) ∧
      res.2.1 ≤ rem + ∑ k ∈ Finset.range rem, fUp (i + k) ∧
      res.2.2 ≤ max (i + rem) B
  | 0, i, st, h0, _ =>
      ⟨by simpa [RAMProg.execFor_zero, RAMProg.execFor_succ] using h0, fun _ h1 h2 ↦ by omega,
       by simp [RAMProg.execFor_zero], Nat.zero_le _⟩
  | rem + 1, i, st, h0, hstep => by
    have h1 := hstep i le_rfl (by omega) st h0
    rcases hr1 : run (st.setReg rIdx i) with ⟨st1, s1, m1⟩
    dsimp only at h1; rw [hr1] at h1; dsimp only at h1
    have ih := execFor_inv_lower_aux Inv fUp fLo B rem (i + 1) st1 h1.1
      (fun k hk1 hk2 s hs ↦ hstep k (by omega) (by omega) s hs)
    rcases hr2 : RAMProg.execFor rIdx run rem (i + 1) st1 with ⟨st2, s2, m2⟩
    dsimp only at ih; rw [hr2] at ih; dsimp only at ih
    dsimp only [RAMProg.execFor_zero,
      RAMProg.execFor_succ]; rw [hr1]; dsimp only; rw [hr2]; dsimp only
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using ih.1,
      fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
    · by_cases hki : k = i
      · subst hki; omega
      · have := ih.2.1 k (by omega) (by omega); omega
    · rw [Finset.sum_range_succ']
      have h0eq : fUp (i + 0) = fUp i := by rw [Nat.add_zero]
      have hsum : ∑ k ∈ Finset.range rem, fUp (i + (k + 1)) =
          ∑ k ∈ Finset.range rem, fUp (i + 1 + k) :=
        Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
      rw [h0eq, hsum]; omega
    · exact max_le (by omega) (max_le (h1.2.2.2.trans (le_max_right _ _))
        (ih.2.2.2.trans (max_le (by omega) (le_max_right _ _))))

theorem execFor_inv_lower {rIdx : ℕ} {run : RAMState → RAMState × ℕ × ℕ}
    (n : ℕ) (Inv : ℕ → RAMState → Prop) (fUp fLo : ℕ → ℕ) (B : ℕ)
    (hstep : ∀ k < n, ∀ s, Inv k s →
      let res := run (s.setReg rIdx k)
      Inv (k + 1) res.1 ∧ fLo k ≤ res.2.1 ∧ res.2.1 ≤ fUp k ∧ res.2.2 ≤ B)
    (st : RAMState) (h0 : Inv 0 st) :
    let res := RAMProg.execFor rIdx run n 0 st
    Inv n res.1 ∧ (∀ k < n, fLo k ≤ res.2.1) ∧
    res.2.1 ≤ n + ∑ k ∈ Finset.range n, fUp k ∧ res.2.2 ≤ max n B := by
  have h := execFor_inv_lower_aux Inv fUp fLo B n 0 st h0
    (fun k _ hk s hs ↦ hstep k (by omega) s hs)
  simpa using h

/-! ### 2. Chunked OV Reduction Machine `ovChunkRAM` -/

/-- Finds the smallest `g ∈ [1, n]` (`n = r 28`) with `g^p ≥ n` and stores it in `r 29`.
Modifies only registers `{1, 2, 3, 29, 34, 35}` and leaves all memory untouched. -/
@[expose] def ovFindGProg (p : ℕ) : RAMProg :=
  RAMProg.seqList
    [ .assign 29 (.reg 28)
    , .assign 35 (.lit 0)
    , .forRange 34 (.reg 28)
        (.ite (.binOp .eq (.reg 35) (.lit 0))
          (RAMProg.seqList
            [ .assign 1 (.binOp .add (.reg 34) (.lit 1))
            , .assign 2 (.lit 1)
            , .forRange 3 (.lit p)
                (.ite (.binOp .lt (.reg 2) (.reg 28))
                  (.assign 2 (.binOp .mul (.reg 2) (.reg 1))) .skip)
            , .ite (.binOp .le (.reg 28) (.reg 2))
                (RAMProg.seqList
                  [ .assign 29 (.reg 1)
                  , .assign 35 (.lit 1)
                  ]) .skip
            ]) .skip)
    ]

/-- Single chunk iteration `c = r 31` of `ovChunkRAM`: builds the sparse `RPQ-Test` instance for
chunk `c` in fresh banks `baseB..baseB+4`, invokes `M` in slice `baseB+5`, and ORs `(out == 1)`
into `r 32`. -/
@[expose] def ovChunkBody (swap : Bool) (M : WordRAM) : RAMProg :=
  let K := max M.prog.regBound (M.outLenReg 0 + 1)
  let dbBank := if swap then 2 else 1
  let qBank := if swap then 1 else 2
  let setSliceRegs : List RAMProg :=
    if swap then
      [ .assign 1 (.lit 0)
      , .assign 2 (.reg 28)
      , .assign 3 (.reg 34)
      , .assign 4 (.reg 35)
      ]
    else
      [ .assign 1 (.reg 34)
      , .assign 2 (.reg 35)
      , .assign 3 (.lit 0)
      , .assign 4 (.reg 28)
      ]
  RAMProg.seqList
    [ .assign 34 (.binOp .mul (.reg 31) (.reg 30))
    , .ite (.binOp .lt (.reg 34) (.reg 28))
        (RAMProg.seqList
          ([ .assign 35 (.binOp .sub (.reg 28) (.reg 34))
           , .ite (.binOp .lt (.reg 30) (.reg 35)) (.assign 35 (.reg 30)) .skip
           ] ++ setSliceRegs ++
           [ .assign 34 (.binOp .add (.binOp .mul (.lit 2) (.reg 31)) (.lit 20))
           , .assign 5 (.binOp .add (.binOp .mul (.reg 34) (.reg 34)) (.reg 34))
           , .assign 27 (.binOp .add (.reg 5) (.lit 5))
           , ovBuildInstProg dbBank qBank
           , RAMProg.resetRegs 36 K
           , M.prog.embedSub 36 (.reg 27) ovInstLenReg (fun b ↦ .reg (ovInstBankReg b))
           , .load 35 (.binOp .pair (.reg 27) (.lit (M.outBank 0))) (.lit 0)
           , .ite (.binOp .eq (.reg 35) (.lit 1)) (.assign 32 (.lit 1)) .skip
           ]))
        .skip
    ]

theorem ovChunkBody_eq (swap : Bool) (M : WordRAM) :
    ovChunkBody swap M =
      let K := max M.prog.regBound (M.outLenReg 0 + 1)
        let dbBank := if swap then 2 else 1
        let qBank := if swap then 1 else 2
        let setSliceRegs : List RAMProg :=
          if swap then
            [ .assign 1 (.lit 0)
            , .assign 2 (.reg 28)
            , .assign 3 (.reg 34)
            , .assign 4 (.reg 35)
            ]
          else
            [ .assign 1 (.reg 34)
            , .assign 2 (.reg 35)
            , .assign 3 (.lit 0)
            , .assign 4 (.reg 28)
            ]
        RAMProg.seqList
          [ .assign 34 (.binOp .mul (.reg 31) (.reg 30))
          , .ite (.binOp .lt (.reg 34) (.reg 28))
              (RAMProg.seqList
                ([ .assign 35 (.binOp .sub (.reg 28) (.reg 34))
                 , .ite (.binOp .lt (.reg 30) (.reg 35)) (.assign 35 (.reg 30)) .skip
                 ] ++ setSliceRegs ++
                 [ .assign 34 (.binOp .add (.binOp .mul (.lit 2) (.reg 31)) (.lit 20))
                 , .assign 5 (.binOp .add (.binOp .mul (.reg 34) (.reg 34)) (.reg 34))
                 , .assign 27 (.binOp .add (.reg 5) (.lit 5))
                 , ovBuildInstProg dbBank qBank
                 , RAMProg.resetRegs 36 K
                 , M.prog.embedSub 36 (.reg 27) ovInstLenReg (fun b ↦ .reg (ovInstBankReg b))
                 , .load 35 (.binOp .pair (.reg 27) (.lit (M.outBank 0))) (.lit 0)
                 , .ite (.binOp .eq (.reg 35) (.lit 1)) (.assign 32 (.lit 1)) .skip
                 ]))
              .skip
          ] := rfl

/-- Complete Word-RAM reduction `OV → RPQ-Test` splitting `A` into `g = ⌈n^{1/p}⌉` chunks.
When `swap = false`, chunks of `A` go to the database and `B` to the query; when `swap = true`,
`B` goes to the database and chunks of `A` go to the query. -/
@[expose] def ovChunkRAM (swap : Bool) (p : ℕ) (M : WordRAM) : WordRAM where
  wExp := 12 * M.wExp + 2 * M.outBank 0 + p + 18
  hwExp := by omega
  outBanks := 1
  outLenReg := fun _ ↦ 33
  outBank := fun _ ↦ 0
  prog := RAMProg.seqList
    [ .readIn 28 0 (.lit 0)
    , .readIn 0 0 (.lit 1)
    , .assign 32 (.lit 0)
    , .ite (.reg 28)
        (.ite (.reg 0)
          (RAMProg.seqList
            [ ovFindGProg p
            , .assign 30 (.binOp .div
                (.binOp .sub (.binOp .add (.reg 28) (.reg 29)) (.lit 1)) (.reg 29))
            , .forRange 31 (.reg 29) (ovChunkBody swap M)
            ])
          (.assign 32 (.lit 1)))
        .skip
    , .store (.lit 0) (.lit 0) (.reg 32)
    , .assign 33 (.lit 1)
    ]

theorem ovChunkRAM_wExp (swap : Bool) (p : ℕ) (M : WordRAM) :
    (ovChunkRAM swap p M).wExp = 12 * M.wExp + 2 * M.outBank 0 + p + 18 := rfl
theorem ovChunkRAM_outBanks (swap : Bool) (p : ℕ) (M : WordRAM) :
    (ovChunkRAM swap p M).outBanks = 1 := rfl
theorem ovChunkRAM_outLenReg (swap : Bool) (p : ℕ) (M : WordRAM) :
    (ovChunkRAM swap p M).outLenReg = fun _ ↦ 33 := rfl
theorem ovChunkRAM_outBank (swap : Bool) (p : ℕ) (M : WordRAM) :
    (ovChunkRAM swap p M).outBank = fun _ ↦ 0 := rfl
theorem ovChunkRAM_prog (swap : Bool) (p : ℕ) (M : WordRAM) :
    (ovChunkRAM swap p M).prog =
      RAMProg.seqList
        [ .readIn 28 0 (.lit 0)
        , .readIn 0 0 (.lit 1)
        , .assign 32 (.lit 0)
        , .ite (.reg 28)
            (.ite (.reg 0)
              (RAMProg.seqList
                [ ovFindGProg p
                , .assign 30 (.binOp .div
                    (.binOp .sub (.binOp .add (.reg 28) (.reg 29)) (.lit 1)) (.reg 29))
                , .forRange 31 (.reg 29) (ovChunkBody swap M)
                ])
              (.assign 32 (.lit 1)))
            .skip
        , .store (.lit 0) (.lit 0) (.reg 32)
        , .assign 33 (.lit 1)
        ] := rfl

/-! ### 3. Specification of `ovFindGProg` and `ovChunkRAM` -/

theorem ovFindGProg_spec (p : ℕ) (hp : 1 ≤ p) (inp : RAMInput) (st : RAMState) (n : ℕ)
    (hn : 1 ≤ n) (hr28 : st.regs 28 = n) :
    let res := (ovFindGProg p).exec inp st
    (∀ r, r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 29 → r ≠ 34 → r ≠ 35 → res.1.regs r = st.regs r) ∧
    res.1.mem = st.mem ∧
    1 ≤ res.1.regs 29 ∧ res.1.regs 29 ≤ n ∧
    n ≤ (res.1.regs 29) ^ p ∧ (res.1.regs 29 - 1) ^ p < n ∧
    res.2.1 ≤ n * (5 * p + 15) + 5 ∧
    res.2.2 ≤ max 1 (max p (n * n + n + 1)) := by
  set B := max 1 (max p (n * n + n + 1))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBp : p ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBn2 : n * n + n + 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hn_le_n2 : n ≤ n * n := Nat.le_mul_self n
  let powBody : RAMProg := .ite (.binOp .lt (.reg 2) (.reg 28))
    (.assign 2 (.binOp .mul (.reg 2) (.reg 1))) .skip
  let findBody : RAMProg := .ite (.binOp .eq (.reg 35) (.lit 0))
    (RAMProg.seqList
      [ .assign 1 (.binOp .add (.reg 34) (.lit 1))
      , .assign 2 (.lit 1)
      , .forRange 3 (.lit p) powBody
      , .ite (.binOp .le (.reg 28) (.reg 2))
          (RAMProg.seqList [.assign 29 (.reg 1), .assign 35 (.lit 1)]) .skip
      ]) .skip
  let Inv : ℕ → RAMState → Prop := fun k s ↦
    (∀ r, r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 29 → r ≠ 34 → r ≠ 35 → s.regs r = st.regs r) ∧
    s.mem = st.mem ∧
    ((s.regs 35 = 0 ∧ s.regs 29 = n ∧ ∀ j, 1 ≤ j → j ≤ k → j ^ p < n) ∨
     (s.regs 35 = 1 ∧ 1 ≤ s.regs 29 ∧ s.regs 29 ≤ k ∧ n ≤ (s.regs 29) ^ p ∧
       (s.regs 29 - 1) ^ p < n))
  have hloop := RAMProg.execFor_inv 34 (findBody.exec inp) n Inv (fun _ ↦ 5 * p + 13) B
    (fun k hk s0 hs0 ↦ by
      rcases hs0 with ⟨hreg, hmem, hcase⟩
      have hr28' : s0.regs 28 = n := (hreg 28 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hr28
      rcases hcase with ⟨h35, h29, hlt_prev⟩ | ⟨h35, hg1, hgk, hgep, hltp⟩
      · set cand := k + 1
        have hcand_le : cand ≤ n := by omega
        have hncand : n * cand ≤ n * n := Nat.mul_le_mul_left n hcand_le
        let s1 := ((s0.setReg 34 k).setReg 1 cand).setReg 2 1
        let PInv : ℕ → RAMState → Prop := fun t s ↦
          (∀ r, r ≠ 2 → r ≠ 3 → s.regs r = s1.regs r) ∧ s.mem = st.mem ∧
          s.regs 2 = cappedPow n cand t
        have hpow := RAMProg.execFor_inv 3 (powBody.exec inp) p PInv (fun _ ↦ 4) B
          (fun t ht s hs ↦ by
            rcases hs with ⟨hsreg, hsmem, hs2⟩
            have hsr28 : s.regs 28 = n := by
              rw [hsreg 28 (by decide) (by decide)]; simp [s1, hr28']
            have hsr1 : s.regs 1 = cand := by
              rw [hsreg 1 (by decide) (by decide)]; simp [s1]
            have hcp_le : cappedPow n cand t ≤ max 1 (n * cand) :=
              (cappedPow_spec n cand hn (by omega) t).2.2
            dsimp [-ne_eq, powBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3),
              RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 3),
              RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3), hs2, hsr28, hsr1]
            by_cases hlt : cappedPow n cand t < n
            · simp only [hlt, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
              have hmul_le : cappedPow n cand t * cand ≤ n * cand :=
                Nat.mul_le_mul_right cand hlt.le
              refine ⟨⟨fun r h2 h3 ↦ by
                  rw [RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h3, hsreg r h2 h3],
                by simpa using hsmem, by simp [cappedPow, hlt]⟩, by omega,
                by repeat first | apply max_le | omega⟩
            · simp only [hlt, ↓reduceIte, ne_eq, not_true_eq_false]
              refine ⟨⟨fun r h2 h3 ↦ by
                  rw [RAMState.setReg_regs_ne _ h3, hsreg r h2 h3],
                by simpa using hsmem, by simp [hs2, cappedPow, hlt]⟩, by omega,
                by repeat first | apply max_le | omega⟩)
          s1 ⟨fun _ _ _ ↦ rfl, by simpa [s1] using hmem, rfl⟩
        rcases hpP : RAMProg.execFor 3 (powBody.exec inp) p 0 s1 with ⟨sP, sS, mS⟩
        rw [hpP] at hpow; dsimp only at hpow
        rcases hpow with ⟨⟨hPreg, hPmem, hP2⟩, hsS, hmS⟩
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsS
        have hmS' : mS ≤ B := hmS.trans (max_le (by omega) le_rfl)
        have hP28 : sP.regs 28 = n := by rw [hPreg 28 (by decide) (by decide)]; simp [s1, hr28']
        have hP1 : sP.regs 1 = cand := by rw [hPreg 1 (by decide) (by decide)]; simp [s1]
        have hP29 : sP.regs 29 = n := by
          rw [hPreg 29 (by decide) (by decide)]; simp [s1, h29]
        have hP35 : sP.regs 35 = 0 := by
          rw [hPreg 35 (by decide) (by decide)]; simp [s1, h35]
        have hcpSpec := cappedPow_spec n cand hn (by omega) p
        have hcpB : cappedPow n cand p ≤ B := by
          have := hcpSpec.2.2; omega
        have hrunF : ∃ sF_s sF_m,
            findBody.exec inp (s0.setReg 34 k) =
              ((if n ≤ cappedPow n cand p then (sP.setReg 29 cand).setReg 35 1 else sP),
                sF_s, sF_m) ∧
            sF_s ≤ 10 + sS ∧ sF_m ≤ B := by
          dsimp [-ne_eq, findBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 34), h35, ↓reduceIte, ne_eq,
            one_ne_zero, not_false_eq_true, show ((s0.setReg 34 k).setReg 1 (k + 1)).setReg 2 1 =
              s1 from rfl, hpP, hP28, hP2, hP1]
          by_cases hle : n ≤ cappedPow n cand p
          · simp only [hle, ↓reduceIte, one_ne_zero, not_false_eq_true]
            refine ⟨_, _, rfl, by omega, ?_⟩
            repeat first | apply max_le | exact hmS' | omega
          · simp only [hle, ↓reduceIte, not_true_eq_false]
            refine ⟨_, _, rfl, by omega, ?_⟩
            repeat first | apply max_le | exact hmS' | omega
        rcases hrunF with ⟨sF_s, sF_m, hrunF_eq, hsFs, hmFm⟩
        rw [hrunF_eq]; dsimp only
        by_cases hle : n ≤ cappedPow n cand p
        · simp only [hle, ↓reduceIte]
          have hcand_ge : n ≤ cand ^ p := by
            by_contra hlt'
            have := hcpSpec.1 (by omega); omega
          have hprev_lt : (cand - 1) ^ p < n := by
            by_cases hk0 : k = 0
            · rw [show cand - 1 = 0 by omega, Nat.zero_pow (by omega : 0 < p)]; omega
            · exact hlt_prev k (by omega) le_rfl
          refine ⟨⟨fun r h1 h2 h3 h29' h34 h35' ↦ by
              rw [RAMState.setReg_regs_ne _ h35', RAMState.setReg_regs_ne _ h29',
                hPreg r h2 h3]; simp [s1, h1, h2, h34, hreg r h1 h2 h3 h29' h34 h35'],
            by simpa using hPmem,
            Or.inr ⟨by simp, by simp [cand], by simp [cand], by simpa using hcand_ge,
              by simpa using hprev_lt⟩⟩, by omega, hmFm⟩
        · simp only [hle, ↓reduceIte]
          have hcand_lt : cand ^ p < n := by
            by_contra hge'; exact hle (hcpSpec.2.1 (by omega))
          refine ⟨⟨fun r h1 h2 h3 h29' h34 h35' ↦ by
              rw [hPreg r h2 h3]; simp [s1, h1, h2, h34, hreg r h1 h2 h3 h29' h34 h35'],
            hPmem,
            Or.inl ⟨hP35, hP29, fun j hj1 hjk ↦ by
              rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
              · exact hlt_prev j hj1 (by omega)
              · exact hcand_lt⟩⟩, by omega, hmFm⟩
      · dsimp [-ne_eq, findBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 34), h35, one_ne_zero,
          ↓reduceIte, ne_eq, not_true_eq_false]
        refine ⟨⟨fun r h1 h2 h3 h29' h34 h35' ↦ by
            rw [RAMState.setReg_regs_ne _ h34]; exact hreg r h1 h2 h3 h29' h34 h35',
          by simpa using hmem,
          Or.inr ⟨by simp [h35], by simp [hg1], by simp; omega, by simp [hgep], by simp [hltp]⟩⟩,
          by omega, by repeat first | apply max_le | omega⟩)
    ((st.setReg 29 n).setReg 35 0)
    ⟨fun r _ _ _ h29 _ h35 ↦ by simp [h29, h35], rfl,
     Or.inl ⟨by simp, by simp, fun j hj1 hj0 ↦ by omega⟩⟩
  rcases hpL : RAMProg.execFor 34 (findBody.exec inp) n 0 ((st.setReg 29 n).setReg 35 0) with
    ⟨stF, sF, mF⟩
  rw [hpL] at hloop; dsimp only at hloop
  rcases hloop with ⟨⟨hFreg, hFmem, hFcase⟩, hsF, hmF⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsF
  have hmF' : mF ≤ B := hmF.trans (max_le (by omega) le_rfl)
  have hFfound : 1 ≤ stF.regs 29 ∧ stF.regs 29 ≤ n ∧ n ≤ (stF.regs 29) ^ p ∧
      (stF.regs 29 - 1) ^ p < n := by
    rcases hFcase with ⟨_, _, hall⟩ | ⟨_, h1, h2, h3, h4⟩
    · have := hall n hn le_rfl
      have hnp : n ≤ n ^ p := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ p := Nat.pow_le_pow_right hn hp
      omega
    · exact ⟨h1, h2, h3, h4⟩
  have hexec : (ovFindGProg p).exec inp st =
      (stF, 3 + sF, max n (max 0 (max n mF))) := by
    have hstep : ∀ body : RAMProg,
        (RAMProg.seqList [.assign 29 (.reg 28), .assign 35 (.lit 0),
          .forRange 34 (.reg 28) body]).exec inp st =
        let s0 := (st.setReg 29 (st.regs 28)).setReg 35 0
        let x := RAMProg.execFor 34 (body.exec inp) (s0.regs 28) 0 s0
        (x.1, 1 + (1 + (1 + x.2.1)), max (st.regs 28) (max 0 (max (s0.regs 28) x.2.2))) :=
      fun _ ↦ rfl
    change (RAMProg.seqList [.assign 29 (.reg 28), .assign 35 (.lit 0),
      .forRange 34 (.reg 28) findBody]).exec inp st = _
    rw [hstep]
    simp only [RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 29),
      RAMState.setReg_regs_ne _ (by decide : (28 : ℕ) ≠ 35), hr28, hpL]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  rw [hexec]; dsimp only
  have hsF_le : n + n * (5 * p + 13) ≤ n * (5 * p + 15) := by
    have : n * (5 * p + 15) = n * (5 * p + 13) + 2 * n := by ring
    omega
  refine ⟨hFreg, hFmem, hFfound.1, hFfound.2.1, hFfound.2.2.1, hFfound.2.2.2, by omega,
    by repeat first | apply max_le | exact hmF' | omega⟩

theorem ovChunk_inst_baseBound {m n d : ℕ} (X : Fin m → Fin d → Bool)
    (Y : Fin n → Fin d → Bool) (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (encodeTestInst (ovDB X hm hd, ovQuery Y hn hd, 0, 1)).baseBound ≤
      12 * max m n * (d + 1) + 40 := by
  set inst := encodeTestInst (ovDB X hm hd, ovQuery Y hn hd, 0, 1)
  have hspec := encodeAdjGraph_spec (ovDB X hm hd).toAdjSigmaGraph
  dsimp only at hspec
  have hN : (ovDB X hm hd).toAdjSigmaGraph.numVerts = 2 + m * (d + 1) := rfl
  have hK : Fintype.card (Fin 3) + 1 = 4 := by decide
  have hE : (ovDB X hm hd).toAdjSigmaGraph.toSigmaGraph.edges.card ≤ 2 * (2 + m * (d + 1)) :=
    (ovDB_sparse X hm hd).1
  have htl : (ovQuery Y hn hd).toPrefixTokens.length = 2 * n * d + 3 := by
    rw [RE.length_toPrefixTokens, ovQuery_nodeCount]
  have hmd : m * (d + 1) ≤ max m n * (d + 1) := Nat.mul_le_mul_right _ (le_max_left m n)
  have hnd : n * d ≤ max m n * (d + 1) := Nat.mul_le_mul (le_max_right m n) (by omega)
  have h12 : 12 * max m n * (d + 1) = 12 * (max m n * (d + 1)) := by ring
  have h2nd : 2 * n * d = 2 * (n * d) := by ring
  have hbl0 : (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).len 0 =
      (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).bankLen 0 := rfl
  have hbl1 : (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).len 1 =
      (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).bankLen 1 := rfl
  have hbl2 : (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).len 2 =
      (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).bankLen 2 := rfl
  have htot : inst.totalWords ≤ 8 * (max m n * (d + 1)) + 25 := by
    simp only [inst, RAMInput.totalWords_eq, encodeTestInst_eq, encodeDBQuery_eq,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [show (0 : ℕ) < 4 by omega, show (1 : ℕ) < 4 by omega, show (2 : ℕ) < 4 by omega,
      show (3 : ℕ) < 4 by omega, show ¬ (4 : ℕ) < 4 by omega, show (0 : ℕ) < 3 by omega,
      show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega, show ¬ (3 : ℕ) < 3 by omega,
      ↓reduceIte, htl, hbl0, hbl1, hbl2, hspec.1, hspec.2.1, hspec.2.2.1, hN, hK]
    omega
  have hmax : inst.maxWord ≤ 2 * (max m n * (d + 1)) + 10 := by
    apply Finset.sup_le; intro b hb
    apply Finset.sup_le; intro a ha
    have hread : inst.data b a = inst.read b a := by
      simp only [RAMInput.read_eq, Finset.mem_range.mp hb, Finset.mem_range.mp ha, and_self,
        ↓reduceIte]
    rw [hread]
    have hb5 : b < 5 := by simpa [inst, encodeTestInst_eq] using Finset.mem_range.mp hb
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl
    · have h0 : inst.read 0 a = (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).read 0 a := by
        simp [inst, encodeTestInst_read_lt4, read_encodeDBQuery_lt3]
      rw [h0]
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | ha3
      · rw [hspec.2.2.2.1, hN]; omega
      · rw [hspec.2.2.2.2.1, hK]; omega
      · rw [hspec.2.2.2.2.2.1]; omega
      · simp only [RAMInput.read_eq, hbl0, hspec.1, show ¬ a < 3 by omega, and_false, ↓reduceIte]
        omega
    · have h1 : inst.read 1 a = (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).read 1 a := by
        simp [inst, encodeTestInst_read_lt4, read_encodeDBQuery_lt3]
      rw [h1]
      have ha1 : a < (ovDB X hm hd).toAdjSigmaGraph.numVerts * 4 + 1 := by
        have ha' := Finset.mem_range.mp ha
        simp only [inst, encodeTestInst_eq, encodeDBQuery_eq, show (1 : ℕ) < 4 by decide,
          show (1 : ℕ) < 3 by decide, ↓reduceIte, hbl1, hspec.2.1, hK] at ha'
        exact ha'
      have hleE : (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).read 1 a ≤
          (ovDB X hm hd).toAdjSigmaGraph.toSigmaGraph.edges.card := by
        have hm' := hspec.2.2.2.2.2.2.2.2.1
        have hend := hspec.2.2.2.2.2.2.2.1
        rw [hK] at hm' hend
        have hstep : ∀ k ≤ (ovDB X hm hd).toAdjSigmaGraph.numVerts * 4,
            (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).read 1 k ≤
            (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).read 1
              ((ovDB X hm hd).toAdjSigmaGraph.numVerts * 4) := by
          intro k hk
          induction hdiff : (ovDB X hm hd).toAdjSigmaGraph.numVerts * 4 - k generalizing k with
          | zero =>
            have : k = (ovDB X hm hd).toAdjSigmaGraph.numVerts * 4 := by omega
            subst this; exact le_rfl
          | succ d' ih =>
            exact (hm' k (by omega)).trans (ih (k + 1) (by omega) (by omega))
        exact (hstep a (by omega)).trans (le_of_eq hend)
      omega
    · have h2 : inst.read 2 a = (encodeAdjGraph (ovDB X hm hd).toAdjSigmaGraph).read 2 a := by
        simp [inst, encodeTestInst_read_lt4, read_encodeDBQuery_lt3]
      rw [h2]
      have ha2 : a < (ovDB X hm hd).toAdjSigmaGraph.toSigmaGraph.edges.card := by
        have ha' := Finset.mem_range.mp ha
        simp only [inst, encodeTestInst_eq, encodeDBQuery_eq, show (2 : ℕ) < 4 by decide,
          show (2 : ℕ) < 3 by decide, ↓reduceIte, hbl2, hspec.2.2.1] at ha'
        exact ha'
      have hltN := hspec.2.2.2.2.2.2.2.2.2.1 a ha2
      rw [hN] at hltN; omega
    · have h3 : inst.read 3 a ≤ 6 := by
        have h3eq : inst.read 3 a = (ovQuery Y hn hd).toPrefixTokens.getD a 0 := by
          by_cases ha3 : a < (ovQuery Y hn hd).toPrefixTokens.length
          · simp [inst, encodeTestInst_eq, encodeDBQuery_eq, ha3]
          · simp only [inst, encodeTestInst_eq, encodeDBQuery_eq, RAMInput.read_eq,
              show (3 : ℕ) < 5 by decide, show (3 : ℕ) < 4 by decide,
              show ¬ (3 : ℕ) < 3 by decide, ↓reduceIte, ha3]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [h3eq, ovQuery_toPrefixTokens_getD]
        have hword_le : ∀ (v : Fin d → Bool) (r : ℕ),
            (ovWordRE v hd).toPrefixTokens.getD r 0 ≤ 6 := by
          intro v r
          rw [ovWordRE_eq, ovWordAux_toPrefixTokens_getD]
          split_ifs <;> omega
        split_ifs
        · omega
        · omega
        · omega
        · rw [ovAltAux_toPrefixTokens_getD]
          split_ifs
          · dsimp only; split_ifs
            · omega
            · exact hword_le _ _
          · exact hword_le _ _
          · omega
        · omega
        · omega
      omega
    · simp only [inst, encodeTestInst_eq, RAMInput.read_eq, show (4 : ℕ) < 5 by decide,
        show ¬ (4 : ℕ) < 4 by decide, ↓reduceIte]
      split_ifs <;> omega
  simp only [RAMInput.baseBound_eq]; omega

theorem ramProg_exec_mem_le_maxWord (q : RAMProg) (inp0 : RAMInput) :
    ∀ (s : RAMState) (B0 : ℕ), (∀ bk addr, s.mem bk addr ≤ B0) →
      ∀ bk addr, (q.exec inp0 s).1.mem bk addr ≤ max B0 (q.exec inp0 s).2.2 := by
  induction q with
  | skip => intro s B0 hB bk addr; exact (hB bk addr).trans (le_max_left _ _)
  | assign _ _ => intro s B0 hB bk addr; exact (hB bk addr).trans (le_max_left _ _)
  | readIn _ _ _ => intro s B0 hB bk addr; exact (hB bk addr).trans (le_max_left _ _)
  | load _ _ _ => intro s B0 hB bk addr; exact (hB bk addr).trans (le_max_left _ _)
  | store bkE addrE valE =>
    intro s B0 hB bk addr
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel,
      RAMState.setMem_eq]
    split_ifs
    · have hv : valE.eval inp0 s.regs ≤ valE.maxVal inp0 s.regs :=
        RAMExpr.eval_le_maxVal valE inp0 s.regs
      have h1 : valE.maxVal inp0 s.regs ≤
          max (bkE.maxVal inp0 s.regs) (max (addrE.maxVal inp0 s.regs) (valE.maxVal inp0 s.regs)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      exact (hv.trans h1).trans (le_max_right _ _)
    · exact (hB bk addr).trans (le_max_left _ _)
  | seq p₁ p₂ ih₁ ih₂ =>
    intro s B0 hB bk addr
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    have h1 := ih₁ s B0 hB
    have h2 := ih₂ (p₁.exec inp0 s).1 (max B0 (p₁.exec inp0 s).2.2) h1 bk addr
    exact h2.trans (max_le (max_le (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans (le_max_right _ _)))
  | ite c p₁ p₂ ih₁ ih₂ =>
    intro s B0 hB bk addr
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    split_ifs
    · exact (ih₁ s B0 hB bk addr).trans (max_le (le_max_left _ _)
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (ih₂ s B0 hB bk addr).trans (max_le (le_max_left _ _)
        ((le_max_right _ _).trans (le_max_right _ _)))
  | forRange r bE body ih =>
    intro s B0 hB bk addr
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    suffices hfor : ∀ rem i s1 B1, (∀ bk' a', s1.mem bk' a' ≤ B1) →
        ∀ bk' a', (RAMProg.execFor r (body.exec inp0) rem i s1).1.mem bk' a' ≤
          max B1 (RAMProg.execFor r (body.exec inp0) rem i s1).2.2 by
      exact (hfor _ 0 s B0 hB bk addr).trans (max_le (le_max_left _ _)
        ((le_max_right _ _).trans (le_max_right _ _)))
    intro rem
    induction rem with
    | zero => intro i s1 B1 hB1 bk' a'; exact (hB1 bk' a').trans (le_max_left _ _)
    | succ rem ihR =>
      intro i s1 B1 hB1 bk' a'
      dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
      have h1 := ih (s1.setReg r i) B1 (fun bk'' a'' ↦ by simpa using hB1 bk'' a'')
      have h2 := ihR (i + 1) (body.exec inp0 (s1.setReg r i)).1
        (max B1 (body.exec inp0 (s1.setReg r i)).2.2) h1 bk' a'
      exact h2.trans (max_le
        (max_le (le_max_left _ _)
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  | whileFuel fE cE body ih =>
    intro s B0 hB bk addr
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    suffices hwh : ∀ fuel s1 B1, (∀ bk' a', s1.mem bk' a' ≤ B1) →
        ∀ bk' a', (RAMProg.execWhile cE inp0 (body.exec inp0) fuel s1).1.mem bk' a' ≤
          max B1 (RAMProg.execWhile cE inp0 (body.exec inp0) fuel s1).2.2 by
      exact (hwh _ s B0 hB bk addr).trans (max_le (le_max_left _ _)
        ((le_max_right _ _).trans (le_max_right _ _)))
    intro fuel
    induction fuel with
    | zero => intro s1 B1 hB1 bk' a'; exact (hB1 bk' a').trans (le_max_left _ _)
    | succ fuel ihW =>
      intro s1 B1 hB1 bk' a'
      dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
      split_ifs
      · exact (hB1 bk' a').trans (le_max_left _ _)
      · have h1 := ih s1 B1 hB1
        have h2 := ihW (body.exec inp0 s1).1 (max B1 (body.exec inp0 s1).2.2) h1 bk' a'
        exact h2.trans (max_le
          (max_le (le_max_left _ _)
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))


end

end Papers.arxiv_2101_01945
