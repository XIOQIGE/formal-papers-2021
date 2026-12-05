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

public import Papers.arxiv_2101_01945.WilliamsWilliams
public import Papers.arxiv_2101_01945.RAMCompose


import Mathlib.Tactic.Ring

/-!
# Section 4: Williams–Williams `Triangle → BMM` Reduction & Subcubic Equivalence

Completes the Williams & Williams (2010) subcubic equivalence between Boolean Matrix Multiplication
(`BMM`) and Triangle Detection (`Triangle`) cited in Section 4 of Casel & Schmid:
- `bmmOfTriangle`: uniform Word-RAM reduction from `BMM` to `Triangle` using block size
  `b = ⌈n^{1/4}⌉`, partitioning `A, B, C` into `s = ⌈n / b⌉` blocks and testing `s³` tripartite
  `3b`-vertex graphs via `T`, falling back to `O(b³)` verification on each positive triangle hit
  (at most `n²` hits across the entire run).
- `bmmOfTriangle_spec`: exact correctness and amortized step bound
  `O(n + s³ (b² + R + max_G T(G)) + n² b³)`.
- `combBMM_iff_triangle`: `ComBMMHypothesis 𝒞 ↔ TriangleHypothesis 𝒞` for any algorithm class
  `𝒞 : Set WordRAM` closed under `triangleOfBMM` and `bmmOfTriangle`.
-/

namespace Papers.arxiv_2101_01945
public section
/-- Amortized loop invariant for `RAMProg.execFor` with monotone potential `Φ : RAMState → ℕ`:
if each iteration increases steps by at most `A + W * (Φ s' - Φ s)`, then the whole loop adds
at most `bound * (A + 1) + W * (Φ stF - Φ st0)` steps. -/
theorem RAMProg.execFor_inv_amortized (rIdx : ℕ) (run : RAMState → RAMState × ℕ × ℕ)
    (bound : ℕ) (Inv : ℕ → RAMState → Prop) (Φ : RAMState → ℕ) (A W B : ℕ)
    (hstep : ∀ i < bound, ∀ st, Inv i st →
      let r := run (st.setReg rIdx i)
      Inv (i + 1) r.1 ∧ Φ st ≤ Φ r.1 ∧ r.2.1 + W * Φ st ≤ A + W * Φ r.1 ∧ r.2.2 ≤ B)
    (st0 : RAMState) (h0 : Inv 0 st0) :
    let r := RAMProg.execFor rIdx run bound 0 st0
    Inv bound r.1 ∧ Φ st0 ≤ Φ r.1 ∧
      r.2.1 + W * Φ st0 ≤ bound * (A + 1) + W * Φ r.1 ∧ r.2.2 ≤ max bound B := by
  suffices h : ∀ rem cur st, cur + rem = bound → Inv cur st →
      let r := RAMProg.execFor rIdx run rem cur st
      Inv bound r.1 ∧ Φ st ≤ Φ r.1 ∧
        r.2.1 + W * Φ st ≤ rem * (A + 1) + W * Φ r.1 ∧ r.2.2 ≤ max bound B by
    exact h bound 0 st0 (Nat.zero_add bound) h0
  intro rem
  induction rem with
  | zero =>
    intro cur st hEq hInv
    rw [Nat.add_zero] at hEq; subst hEq
    exact ⟨hInv, le_rfl, by simp [RAMProg.execFor_zero],
      by simp [RAMProg.execFor_zero]⟩
  | succ rem ih =>
    intro cur st hEq hInv
    have hcur : cur < bound := by omega
    have hs := hstep cur hcur st hInv
    rcases hr1 : run (st.setReg rIdx cur) with ⟨st1, s1, m1⟩
    rw [hr1] at hs; dsimp only at hs
    rcases hs with ⟨hInv1, hPhi1, hs1, hm1⟩
    have hrem := ih (cur + 1) st1 (by omega) hInv1
    rcases hr2 : RAMProg.execFor rIdx run rem (cur + 1) st1 with ⟨st2, s2, m2⟩
    rw [hr2] at hrem; dsimp only at hrem
    rcases hrem with ⟨hInv2, hPhi2, hs2, hm2⟩
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    rw [hr1, hr2]; dsimp only
    refine ⟨hInv2, hPhi1.trans hPhi2, ?_, ?_⟩
    · have : (rem + 1) * (A + 1) = (A + 1) + rem * (A + 1) := by ring
      omega
    · exact max_le (le_max_of_le_left hcur.le) (max_le (hm1.trans (le_max_right _ _)) hm2)
/-- Re-calling an embedded program after `RAMProg.resetRegs rOff p.regBound` produces the exact
same register results (on `< p.regBound`), memory (in slice `st₂.regs rSlice`), step count, and
maxWord bound as executing `p` from `RAMState.init`. -/
theorem RAMProg.exec_embedSub_reset (p : RAMProg) (rOff rSlice : ℕ) (hrSlice : rSlice < rOff)
    (lenReg : ℕ → ℕ) (hlenReg : ∀ b, lenReg b < rOff)
    (inBankReg : ℕ → ℕ) (hinBankReg : ∀ b, inBankReg b < rOff)
    (inp₁ inp₂ : RAMInput) (st₂ : RAMState)
    (hregs : ∀ r < p.regBound, st₂.regs (rOff + r) = 0)
    (hmem : ∀ b a, st₂.mem (Nat.pair (st₂.regs rSlice) b) a = 0)
    (hlen : ∀ b, st₂.regs (lenReg b) = inp₁.bankLen b)
    (hinData : ∀ b a, st₂.mem (st₂.regs (inBankReg b)) a = inp₁.read b a)
    (hdisj : ∀ b b', st₂.regs (inBankReg b) ≠ Nat.pair (st₂.regs rSlice) b')
    (hinBankBound : ∀ b, st₂.regs (inBankReg b) ≤ st₂.regs rSlice + inp₁.baseBound) :
    let res₁ := p.exec inp₁ .init
    let res₂ := (p.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).exec inp₂ st₂
    (∀ r < p.regBound, res₂.1.regs (rOff + r) = res₁.1.regs r) ∧
    (∀ r < rOff, res₂.1.regs r = st₂.regs r) ∧
    (∀ b a, res₂.1.mem (Nat.pair (st₂.regs rSlice) b) a = res₁.1.mem b a) ∧
    (∀ b a, (∀ b', b ≠ Nat.pair (st₂.regs rSlice) b') → res₂.1.mem b a = st₂.mem b a) ∧
    res₁.2.1 ≤ res₂.2.1 ∧
    res₂.2.1 ≤ 3 * res₁.2.1 ∧
    res₂.2.2 ≤ (max (max (st₂.regs rSlice) res₁.2.2) (inp₁.baseBound + 1) + 2) ^ 2 := by
  let st₁ : RAMState := { regs := fun r ↦ st₂.regs (rOff + r), mem := RAMState.init.mem }
  have hcongr := RAMProg.exec_congr_regs_lt p inp₁ le_rfl st₁ .init
    (fun r hr ↦ hregs r hr) rfl
  have hsim := RAMProg.exec_embedSub p rOff rSlice hrSlice lenReg hlenReg inBankReg hinBankReg
    inp₁ inp₂ st₁ st₂ (fun _ ↦ rfl) hmem hlen hinData hdisj hinBankBound
  have hge := RAMProg.embedSub_steps_ge p rOff rSlice hrSlice lenReg hlenReg inBankReg hinBankReg
    inp₁ inp₂ st₁ st₂ (fun _ ↦ rfl) hmem hlen hinData hdisj hinBankBound
  dsimp only at hsim hge ⊢
  have hs_eq : (p.exec inp₁ st₁).2.1 = (p.exec inp₁ .init).2.1 := congrArg Prod.fst hcongr.2.2
  have hm_eq : (p.exec inp₁ st₁).2.2 = (p.exec inp₁ .init).2.2 := congrArg Prod.snd hcongr.2.2
  refine ⟨fun r hr ↦ (hsim.1 r).trans (hcongr.1 r hr), hsim.2.1,
    fun b a ↦ by rw [hsim.2.2.1 b a, hcongr.2.1],
    hsim.2.2.2.1, hs_eq ▸ hge, hs_eq ▸ hsim.2.2.2.2.1, hm_eq ▸ hsim.2.2.2.2.2⟩
/-- Helper subprogram: fills the `3b × 3b` tripartite adjacency matrix `G_{p, q, r}` in bank `11`
(of length `9 * b * b`, stored in register `5` = `3 * b` and register `6` = `9 * b * b`), given
`r0 = n`, `r2 = b`, `r4 = 3*b`, `r5 = 9*b*b`, `r7 = p`, `r8 = q`, `r9 = r`, scratch regs
`10..17`, using input banks `1` (`A`), `2` (`B`), and workspace bank `0` (`C`). -/
@[expose] def fillTripartiteProg : RAMProg :=
  RAMProg.seqList
    [ .forRange 10 (.reg 5) (.store (.lit 11) (.reg 10) (.lit 0))
    , .forRange 10 (.reg 2)
        (.forRange 11 (.reg 2)
          (RAMProg.seqList
            [ .assign 12 (.binOp .add (.binOp .mul (.reg 7) (.reg 2)) (.reg 10))
            , .assign 13 (.binOp .add (.binOp .mul (.reg 8) (.reg 2)) (.reg 11))
            , .ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0)) (.binOp .lt (.reg 13) (.reg 0)))
                (RAMProg.seqList
                  [ .readIn 14 1 (.binOp .add (.binOp .mul (.reg 12) (.reg 0)) (.reg 13))
                  , .ite (.reg 14)
                      (RAMProg.seqList
                        [ .assign 15 (.binOp .add (.reg 2) (.reg 11))
                        , .store (.lit 11)
                            (.binOp .add (.binOp .mul (.reg 10) (.reg 4)) (.reg 15)) (.lit 1)
                        , .store (.lit 11)
                            (.binOp .add (.binOp .mul (.reg 15) (.reg 4)) (.reg 10)) (.lit 1)
                        ]) .skip
                  ]) .skip
            ]))
    , .forRange 10 (.reg 2)
        (.forRange 11 (.reg 2)
          (RAMProg.seqList
            [ .assign 12 (.binOp .add (.binOp .mul (.reg 8) (.reg 2)) (.reg 10))
            , .assign 13 (.binOp .add (.binOp .mul (.reg 9) (.reg 2)) (.reg 11))
            , .ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0)) (.binOp .lt (.reg 13) (.reg 0)))
                (RAMProg.seqList
                  [ .readIn 14 2 (.binOp .add (.binOp .mul (.reg 12) (.reg 0)) (.reg 13))
                  , .ite (.reg 14)
                      (RAMProg.seqList
                        [ .assign 15 (.binOp .add (.reg 2) (.reg 10))
                        , .assign 16 (.binOp .add (.binOp .mul (.lit 2) (.reg 2)) (.reg 11))
                        , .store (.lit 11)
                            (.binOp .add (.binOp .mul (.reg 15) (.reg 4)) (.reg 16)) (.lit 1)
                        , .store (.lit 11)
                            (.binOp .add (.binOp .mul (.reg 16) (.reg 4)) (.reg 15)) (.lit 1)
                        ]) .skip
                  ]) .skip
            ]))
    , .forRange 10 (.reg 2)
        (.forRange 11 (.reg 2)
          (RAMProg.seqList
            [ .assign 12 (.binOp .add (.binOp .mul (.reg 7) (.reg 2)) (.reg 10))
            , .assign 13 (.binOp .add (.binOp .mul (.reg 9) (.reg 2)) (.reg 11))
            , .ite (.binOp .and (.binOp .lt (.reg 12) (.reg 0)) (.binOp .lt (.reg 13) (.reg 0)))
                (RAMProg.seqList
                  [ .load 14 (.lit 0) (.binOp .add (.binOp .mul (.reg 12) (.reg 0)) (.reg 13))
                  , .ite (.binOp .eq (.reg 14) (.lit 0))
                      (RAMProg.seqList
                        [ .assign 16 (.binOp .add (.binOp .mul (.lit 2) (.reg 2)) (.reg 11))
                        , .store (.lit 11)
                            (.binOp .add (.binOp .mul (.reg 10) (.reg 4)) (.reg 16)) (.lit 1)
                        , .store (.lit 11)
                            (.binOp .add (.binOp .mul (.reg 16) (.reg 4)) (.reg 10)) (.lit 1)
                        ]) .skip
                  ]) .skip
            ]))
    ]
/-- Helper subprogram: brute-force `O(b³)` verification for block `(p, q, r)` (`r7, r8, r9`),
setting `C[p*b + u, r*b + w] := 1` whenever `A[p*b + u, q*b + v] = 1` and
`B[q*b + v, r*b + w] = 1`. -/
@[expose] def verifyBlockProg : RAMProg :=
  .forRange 10 (.reg 2)
    (.forRange 11 (.reg 2)
      (.forRange 12 (.reg 2)
        (RAMProg.seqList
          [ .assign 13 (.binOp .add (.binOp .mul (.reg 7) (.reg 2)) (.reg 10))
          , .assign 14 (.binOp .add (.binOp .mul (.reg 8) (.reg 2)) (.reg 11))
          , .assign 15 (.binOp .add (.binOp .mul (.reg 9) (.reg 2)) (.reg 12))
          , .ite (.binOp .and (.binOp .lt (.reg 13) (.reg 0))
              (.binOp .and (.binOp .lt (.reg 14) (.reg 0)) (.binOp .lt (.reg 15) (.reg 0))))
              (RAMProg.seqList
                [ .readIn 16 1 (.binOp .add (.binOp .mul (.reg 13) (.reg 0)) (.reg 14))
                , .readIn 17 2 (.binOp .add (.binOp .mul (.reg 14) (.reg 0)) (.reg 15))
                , .ite (.binOp .mul (.reg 16) (.reg 17))
                    (.store (.lit 0)
                      (.binOp .add (.binOp .mul (.reg 13) (.reg 0)) (.reg 15)) (.lit 1))
                    .skip
                ]) .skip
          ])))
/-- **Williams–Williams (2010) uniform Word-RAM reduction `Triangle → BMM`**:
given any `T : WordRAM` deciding `Triangle`, computes `A × B` by blocking into `b = ⌈n^{1/4}⌉`,
running `T` once per block triple `(p, q, r) ∈ [s]³` on a `3b`-vertex tripartite graph, and
running `verifyBlockProg` (`O(b³)`) only on positive hits (at most `n²` total). -/
@[expose] def bmmOfTriangle (T : WordRAM) : WordRAM where
  wExp := max (2 * T.wExp * 5 + 12) (T.outBank 0 + T.prog.regBound + 12)
  hwExp := by omega
  outBanks := 1
  outLenReg := fun _ ↦ 1
  outBank := fun _ ↦ 0
  prog := RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , .assign 1 (.binOp .mul (.reg 0) (.reg 0))
    , .assign 2 (.lit 0)
    , .whileFuel (.reg 0)
        (.binOp .lt (.binOp .mul (.binOp .mul (.reg 2) (.reg 2))
          (.binOp .mul (.reg 2) (.reg 2))) (.reg 0))
        (.assign 2 (.binOp .add (.reg 2) (.lit 1)))
    , .ite (.reg 2)
        (RAMProg.seqList
          [ .assign 3 (.binOp .div (.binOp .sub (.binOp .add (.reg 0) (.reg 2)) (.lit 1)) (.reg 2))
          , .assign 4 (.binOp .mul (.lit 3) (.reg 2))
          , .assign 5 (.binOp .mul (.reg 4) (.reg 4))
          , .assign 6 (.lit 1)
          , .assign 18 (.lit 0)
          , .assign 19 (.lit 10)
          , .assign 20 (.lit 11)
          , .assign 21 (.lit 12)
          , .assign 22 (.lit 20)
          , .store (.lit 10) (.lit 0) (.reg 4)
          , .forRange 7 (.reg 3)
              (.forRange 8 (.reg 3)
                (.forRange 9 (.reg 3)
                  (RAMProg.seqList
                    [ fillTripartiteProg
                    , RAMProg.resetRegs 30 T.prog.regBound
                    , T.prog.embedSub 30 (.reg 22)
                        (fun b ↦ if b = 0 then 6 else if b = 1 then 5 else 18)
                        (fun b ↦ if b = 0 then .reg 19 else if b = 1 then .reg 20 else .reg 21)
                    , .load 23 (.binOp .pair (.reg 22) (.lit (T.outBank 0))) (.lit 0)
                    , .assign 22 (.binOp .add (.reg 22) (.lit 1))
                    , .ite (.binOp .eq (.reg 23) (.lit 1)) verifyBlockProg .skip
                    ])))
          ])
        .skip
    ]
theorem bmmOfTriangle_wExp (T : WordRAM) :
    (bmmOfTriangle T).wExp = max (2 * T.wExp * 5 + 12) (T.outBank 0 + T.prog.regBound + 12) := rfl
theorem bmmOfTriangle_outBanks (T : WordRAM) :
    (bmmOfTriangle T).outBanks = 1 := rfl
theorem bmmOfTriangle_outLenReg (T : WordRAM) :
    (bmmOfTriangle T).outLenReg = fun _ ↦ 1 := rfl
theorem bmmOfTriangle_outBank (T : WordRAM) :
    (bmmOfTriangle T).outBank = fun _ ↦ 0 := rfl
/-- Semantic tripartite `3b`-vertex undirected simple graph constructed for block `(p, q, r)`
and current partial output matrix `C : Fin n → Fin n → Bool`. -/
@[expose] def blockTripartiteGraph (I : BMMInst) (C : Fin I.n → Fin I.n → Bool)
    (b p q r : ℕ) : TriangleInst where
  n := 3 * b
  adj := fun x y ↦
    if x.val < b then
      if b ≤ y.val ∧ y.val < 2 * b then
        if h1 : p * b + x.val < I.n ∧ q * b + (y.val - b) < I.n then
          I.A ⟨p * b + x.val, h1.1⟩ ⟨q * b + (y.val - b), h1.2⟩
        else false
      else if 2 * b ≤ y.val then
        if h2 : p * b + x.val < I.n ∧ r * b + (y.val - 2 * b) < I.n then
          !C ⟨p * b + x.val, h2.1⟩ ⟨r * b + (y.val - 2 * b), h2.2⟩
        else false
      else false
    else if x.val < 2 * b then
      if y.val < b then
        if h1 : p * b + y.val < I.n ∧ q * b + (x.val - b) < I.n then
          I.A ⟨p * b + y.val, h1.1⟩ ⟨q * b + (x.val - b), h1.2⟩
        else false
      else if 2 * b ≤ y.val then
        if h2 : q * b + (x.val - b) < I.n ∧ r * b + (y.val - 2 * b) < I.n then
          I.B ⟨q * b + (x.val - b), h2.1⟩ ⟨r * b + (y.val - 2 * b), h2.2⟩
        else false
      else false
    else
      if y.val < b then
        if h2 : p * b + y.val < I.n ∧ r * b + (x.val - 2 * b) < I.n then
          !C ⟨p * b + y.val, h2.1⟩ ⟨r * b + (x.val - 2 * b), h2.2⟩
        else false
      else if b ≤ y.val ∧ y.val < 2 * b then
        if h2 : q * b + (y.val - b) < I.n ∧ r * b + (x.val - 2 * b) < I.n then
          I.B ⟨q * b + (y.val - b), h2.1⟩ ⟨r * b + (x.val - 2 * b), h2.2⟩
        else false
      else false
  symm := by
    intro x y
    split_ifs <;> first | rfl | omega
  irrefl := by
    intro x
    split_ifs <;> first | rfl | omega
theorem blockTripartiteGraph_n (I : BMMInst) (C : Fin I.n → Fin I.n → Bool) (b p q r : ℕ) :
    (blockTripartiteGraph I C b p q r).n = 3 * b := rfl
theorem blockTripartiteGraph_adj (I : BMMInst) (C : Fin I.n → Fin I.n → Bool) (b p q r : ℕ) :
    (blockTripartiteGraph I C b p q r).adj =
      fun x y ↦
        if x.val < b then
          if b ≤ y.val ∧ y.val < 2 * b then
            if h1 : p * b + x.val < I.n ∧ q * b + (y.val - b) < I.n then
              I.A ⟨p * b + x.val, h1.1⟩ ⟨q * b + (y.val - b), h1.2⟩
            else false
          else if 2 * b ≤ y.val then
            if h2 : p * b + x.val < I.n ∧ r * b + (y.val - 2 * b) < I.n then
              !C ⟨p * b + x.val, h2.1⟩ ⟨r * b + (y.val - 2 * b), h2.2⟩
            else false
          else false
        else if x.val < 2 * b then
          if y.val < b then
            if h1 : p * b + y.val < I.n ∧ q * b + (x.val - b) < I.n then
              I.A ⟨p * b + y.val, h1.1⟩ ⟨q * b + (x.val - b), h1.2⟩
            else false
          else if 2 * b ≤ y.val then
            if h2 : q * b + (x.val - b) < I.n ∧ r * b + (y.val - 2 * b) < I.n then
              I.B ⟨q * b + (x.val - b), h2.1⟩ ⟨r * b + (y.val - 2 * b), h2.2⟩
            else false
          else false
        else
          if y.val < b then
            if h2 : p * b + y.val < I.n ∧ r * b + (x.val - 2 * b) < I.n then
              !C ⟨p * b + y.val, h2.1⟩ ⟨r * b + (x.val - 2 * b), h2.2⟩
            else false
          else if b ≤ y.val ∧ y.val < 2 * b then
            if h2 : q * b + (y.val - b) < I.n ∧ r * b + (x.val - 2 * b) < I.n then
              I.B ⟨q * b + (y.val - b), h2.1⟩ ⟨r * b + (x.val - 2 * b), h2.2⟩
            else false
          else false := rfl
/-- `blockTripartiteGraph I C b p q r` has a triangle iff there is an unfound witness `(u, v, w)`
in block `(p, q, r)` with `A[p*b+u, q*b+v] = 1`, `B[q*b+v, r*b+w] = 1`, and `C[p*b+u, r*b+w] =
  0`. -/
theorem blockTripartiteGraph_hasTriangle_iff (I : BMMInst) (C : Fin I.n → Fin I.n → Bool)
    (b p q r : ℕ) :
    (blockTripartiteGraph I C b p q r).HasTriangle ↔
      ∃ (u v w : Fin b) (hu : p * b + u.val < I.n) (hv : q * b + v.val < I.n)
        (hw : r * b + w.val < I.n),
        I.A ⟨p * b + u.val, hu⟩ ⟨q * b + v.val, hv⟩ = true ∧
        I.B ⟨q * b + v.val, hv⟩ ⟨r * b + w.val, hw⟩ = true ∧
        C ⟨p * b + u.val, hu⟩ ⟨r * b + w.val, hw⟩ = false := by
  let G := blockTripartiteGraph I C b p q r
  have hadj_part : ∀ (x y : Fin (3 * b)), G.adj x y = true →
      ((x.val < b ∧ b ≤ y.val ∧ y.val < 2 * b) ∨
       (x.val < b ∧ 2 * b ≤ y.val) ∨
       (b ≤ x.val ∧ x.val < 2 * b ∧ y.val < b) ∨
       (b ≤ x.val ∧ x.val < 2 * b ∧ 2 * b ≤ y.val) ∨
       (2 * b ≤ x.val ∧ y.val < b) ∨
       (2 * b ≤ x.val ∧ b ≤ y.val ∧ y.val < 2 * b)) := by
    intro x y h
    simp only [G, blockTripartiteGraph] at h
    split_ifs at h <;> omega
  have hUV : ∀ (x y : Fin (3 * b)), x.val < b → b ≤ y.val → y.val < 2 * b →
      G.adj x y = true →
      ∃ (hu : p * b + x.val < I.n) (hv : q * b + (y.val - b) < I.n),
        I.A ⟨p * b + x.val, hu⟩ ⟨q * b + (y.val - b), hv⟩ = true := by
    intro x y hx hy1 hy2 h
    simp only [G, blockTripartiteGraph, hx, hy1, hy2, and_self, ↓reduceIte] at h
    split_ifs at h with h1
    · exact ⟨h1.1, h1.2, h⟩
  have hVW : ∀ (x y : Fin (3 * b)), b ≤ x.val → x.val < 2 * b → 2 * b ≤ y.val →
      G.adj x y = true →
      ∃ (hv : q * b + (x.val - b) < I.n) (hw : r * b + (y.val - 2 * b) < I.n),
        I.B ⟨q * b + (x.val - b), hv⟩ ⟨r * b + (y.val - 2 * b), hw⟩ = true := by
    intro x y hx1 hx2 hy h
    simp only [G, blockTripartiteGraph, show ¬(x.val < b) by omega, hx2,
      show ¬(y.val < b) by omega, hy, ↓reduceIte] at h
    split_ifs at h with h2
    · exact ⟨h2.1, h2.2, h⟩
  have hUW : ∀ (x y : Fin (3 * b)), x.val < b → 2 * b ≤ y.val →
      G.adj x y = true →
      ∃ (hu : p * b + x.val < I.n) (hw : r * b + (y.val - 2 * b) < I.n),
        C ⟨p * b + x.val, hu⟩ ⟨r * b + (y.val - 2 * b), hw⟩ = false := by
    intro x y hx hy h
    simp only [G, blockTripartiteGraph, hx, show ¬(b ≤ y.val ∧ y.val < 2 * b) by omega,
      hy, ↓reduceIte] at h
    split_ifs at h with h3
    · exact ⟨h3.1, h3.2, by simpa using h⟩
  have hextract : ∀ (x y z : Fin (3 * b)),
      x.val < b → b ≤ y.val → y.val < 2 * b → 2 * b ≤ z.val →
      G.adj x y = true → G.adj y z = true → G.adj x z = true →
      ∃ (u v w : Fin b) (hu : p * b + u.val < I.n) (hv : q * b + v.val < I.n)
        (hw : r * b + w.val < I.n),
        I.A ⟨p * b + u.val, hu⟩ ⟨q * b + v.val, hv⟩ = true ∧
        I.B ⟨q * b + v.val, hv⟩ ⟨r * b + w.val, hw⟩ = true ∧
        C ⟨p * b + u.val, hu⟩ ⟨r * b + w.val, hw⟩ = false := by
    intro x y z hx hy1 hy2 hz hxy hyz hxz
    obtain ⟨hu, hv, hA⟩ := hUV x y hx hy1 hy2 hxy
    obtain ⟨_, hw, hB⟩ := hVW y z hy1 hy2 hz hyz
    obtain ⟨_, _, hC⟩ := hUW x z hx hz hxz
    exact ⟨⟨x.val, hx⟩, ⟨y.val - b, by omega⟩, ⟨z.val - 2 * b, by omega⟩, hu, hv, hw, hA, hB, hC⟩
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz⟩
    have h1 := hadj_part x y hxy
    have h2 := hadj_part y z hyz
    have h3 := hadj_part x z hxz
    by_cases hx0 : x.val < b <;> by_cases hx1 : x.val < 2 * b <;>
    by_cases hy0 : y.val < b <;> by_cases hy1 : y.val < 2 * b <;>
    by_cases hz0 : z.val < b <;> by_cases hz1 : z.val < 2 * b
    all_goals
      first
      | omega
      | exact hextract x y z (by omega) (by omega) (by omega) (by omega) hxy hyz hxz
      | exact hextract x z y (by omega) (by omega) (by omega) (by omega)
          hxz (G.symm y z ▸ hyz) hxy
      | exact hextract y x z (by omega) (by omega) (by omega) (by omega)
          (G.symm x y ▸ hxy) hxz hyz
      | exact hextract y z x (by omega) (by omega) (by omega) (by omega)
          hyz (G.symm x z ▸ hxz) (G.symm x y ▸ hxy)
      | exact hextract z x y (by omega) (by omega) (by omega) (by omega)
          (G.symm x z ▸ hxz) hxy (G.symm y z ▸ hyz)
      | exact hextract z y x (by omega) (by omega) (by omega) (by omega)
          (G.symm y z ▸ hyz) (G.symm x y ▸ hxy) (G.symm x z ▸ hxz)
  · rintro ⟨u, v, w, hu, hv, hw, hA, hB, hC⟩
    let x : Fin (3 * b) := ⟨u.val, by omega⟩
    let y : Fin (3 * b) := ⟨b + v.val, by omega⟩
    let z : Fin (3 * b) := ⟨2 * b + w.val, by omega⟩
    refine ⟨x, y, z, ?_, ?_, ?_⟩
    · simp only [blockTripartiteGraph, x, y, u.isLt, show b ≤ b + v.val ∧ b + v.val < 2 * b by
        omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, hu, hv, and_self, hA]
    · simp only [blockTripartiteGraph, y, z, show ¬(b + v.val < b) by omega,
        show b + v.val < 2 * b by omega, show ¬(2 * b + w.val < b) by omega,
        show 2 * b ≤ 2 * b + w.val by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left,
        hv, hw, and_self, hB]
    · simp only [blockTripartiteGraph, x, z, u.isLt,
        show ¬(b ≤ 2 * b + w.val ∧ 2 * b + w.val < 2 * b) by omega,
        show 2 * b ≤ 2 * b + w.val by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left,
        hu, hw, and_self, hC, Bool.not_false]

end
end Papers.arxiv_2101_01945
