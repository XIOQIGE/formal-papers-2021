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

public import Papers.arxiv_2101_01945.NonEnumEvalBMMCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Stack Engine: Explicit-Stack Fischer–Meyer Transitive Closure on Word-RAM

Implements and verifies the iterative explicit-stack engine `tcStepBody M` that computes the
reflexive-transitive closure `R^*` of any reflexive `2^d × 2^d` Boolean matrix `R` using black-box
`BMM` machine `M`, proved by structural induction on the subtree height `d`
(`execWhile_frame_spec`).
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Binary Heap Subtree Addressing (`IsDesc`) -/
-- `tcPhase1Prog_spec` chains 3 quadrant extractions, 2 embedded BMM calls, and 1 matrix OR.
/-- Base slice offset for machine `M`, ensuring every node slice exceeds `26` and `M.outBank 0`. -/
@[expose] def tcBaseOff (M : WordRAM) : ℕ := max 26 (M.outBank 0 + 1)
theorem tcBaseOff_eq (M : WordRAM) :
    tcBaseOff M = max 26 (M.outBank 0 + 1) := rfl
/-- Slice `slot ∈ [0, 15]` of recursion tree node `id`. -/
@[expose] def tcSlice (M : WordRAM) (id slot : ℕ) : ℕ := tcBaseOff M + 16 * id + slot
theorem tcSlice_eq (M : WordRAM) (id slot : ℕ) :
    tcSlice M id slot = tcBaseOff M + 16 * id + slot := rfl
/-- Matrix bank `(id, slot)` = `Nat.pair (tcSlice M id slot) 0`. -/
@[expose] def tcBank (M : WordRAM) (id slot : ℕ) : ℕ := Nat.pair (tcSlice M id slot) 0
/-- Binary-heap descendant predicate: `b` is in the subtree rooted at `a`. -/
@[expose] def IsDesc (a b : ℕ) : Prop :=
  ∃ k : ℕ, a * 2 ^ k ≤ b ∧ b < (a + 1) * 2 ^ k
theorem isDesc_refl (a : ℕ) : IsDesc a a := ⟨0, by simp, by simp⟩
theorem isDesc_le {a b : ℕ} (h : IsDesc a b) : a ≤ b := by
  rcases h with ⟨k, h1, _⟩
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  calc a = a * 1 := (Nat.mul_one a).symm
    _ ≤ a * 2 ^ k := Nat.mul_le_mul_left a h2
    _ ≤ b := h1
theorem isDesc_of_left {a b : ℕ} (h : IsDesc (2 * a) b) : IsDesc a b := by
  rcases h with ⟨k, h1, h2⟩
  refine ⟨k + 1, ?_, ?_⟩
  · have : a * 2 ^ (k + 1) = 2 * a * 2 ^ k := by ring
    omega
  · have : (a + 1) * 2 ^ (k + 1) = (2 * a + 1) * 2 ^ k + 2 ^ k := by ring
    rw [this]; exact Nat.lt_add_right _ h2
theorem isDesc_of_right {a b : ℕ} (h : IsDesc (2 * a + 1) b) : IsDesc a b := by
  rcases h with ⟨k, h1, h2⟩
  refine ⟨k + 1, ?_, ?_⟩
  · calc a * 2 ^ (k + 1) = 2 * a * 2 ^ k := by ring
      _ ≤ 2 * a * 2 ^ k + 2 ^ k := Nat.le_add_right _ _
      _ = (2 * a + 1) * 2 ^ k := by ring
      _ ≤ b := h1
  · have : (a + 1) * 2 ^ (k + 1) = (2 * a + 1 + 1) * 2 ^ k := by ring
    omega
theorem not_isDesc_left_self {a : ℕ} (ha : 1 ≤ a) : ¬ IsDesc (2 * a) a := fun h ↦ by
  have := isDesc_le h; omega
theorem not_isDesc_right_self {a : ℕ} (ha : 1 ≤ a) : ¬ IsDesc (2 * a + 1) a := fun h ↦ by
  have := isDesc_le h; omega
theorem isDesc_left_right_disj {a x : ℕ} (ha : 1 ≤ a)
    (hl : IsDesc (2 * a) x) (hr : IsDesc (2 * a + 1) x) : False := by
  rcases hl with ⟨k1, hl1, hl2⟩
  rcases hr with ⟨k2, hr1, hr2⟩
  rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
  · have hpow : 2 ^ k1 < 2 ^ k2 := Nat.pow_lt_pow_right (by omega) hlt
    have : (2 * a + 1) * 2 ^ k1 < (2 * a + 1) * 2 ^ k2 :=
      Nat.mul_lt_mul_of_pos_left hpow (by omega)
    omega
  · omega
  · have hle : k2 + 1 ≤ k1 := hgt
    have hpow : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by omega) hle
    have h1 : (2 * a + 1 + 1) * 2 ^ k2 = (a + 1) * 2 ^ (k2 + 1) := by ring
    have h2 : (a + 1) * 2 ^ (k2 + 1) ≤ (a + 1) * 2 ^ k1 := Nat.mul_le_mul_left _ hpow
    have h3 : (a + 1) * 2 ^ k1 ≤ 2 * a * 2 ^ k1 := Nat.mul_le_mul_right _ (by omega)
    omega
theorem tcSlice_inj {M : WordRAM} {id1 s1 id2 s2 : ℕ} (hs1 : s1 < 16) (hs2 : s2 < 16)
    (h : tcSlice M id1 s1 = tcSlice M id2 s2) : id1 = id2 ∧ s1 = s2 := by
  dsimp only [tcSlice] at h; omega
theorem tcBank_ne_of_ne_slice {M : WordRAM} {id1 s1 id2 s2 b2 : ℕ}
    (hs1 : s1 < 16) (hs2 : s2 < 16) (hne : id1 ≠ id2 ∨ s1 ≠ s2) :
    tcBank M id1 s1 ≠ Nat.pair (tcSlice M id2 s2) b2 := fun heq ↦ by
  have hp := Nat.pair_eq_pair.mp heq
  have := tcSlice_inj hs1 hs2 hp.1
  rcases hne with h | h <;> exact h (by tauto)
theorem tcBank_ge_100 (M : WordRAM) (id slot : ℕ) : 100 ≤ tcBank M id slot := by
  have h1 : 26 ≤ tcSlice M id slot := by dsimp [tcSlice, tcBaseOff]; omega
  have h2 := nat_pair_ge_sq_left (tcSlice M id slot) 0
  have h3 : 26 * 26 ≤ tcSlice M id slot * tcSlice M id slot := Nat.mul_le_mul h1 h1
  dsimp [tcBank]; omega
theorem tcPair_ge_100 (M : WordRAM) (id slot b : ℕ) : 100 ≤ Nat.pair (tcSlice M id slot) b := by
  have h1 : 26 ≤ tcSlice M id slot := by dsimp [tcSlice, tcBaseOff]; omega
  have h2 := nat_pair_ge_sq_left (tcSlice M id slot) b
  have h3 : 26 * 26 ≤ tcSlice M id slot * tcSlice M id slot := Nat.mul_le_mul h1 h1
  omega
/-- Any bank `b` belongs to the subtree of `id` iff it is `Nat.pair (tcSlice M id' slot) b'` for
some `IsDesc id id'` and `slot < 16`. -/
@[expose] def InSubtreeBank (M : WordRAM) (id b : ℕ) : Prop :=
  ∃ id' slot b', IsDesc id id' ∧ slot < 16 ∧ b = Nat.pair (tcSlice M id' slot) b'
theorem not_inSubtreeBank_lt100 (M : WordRAM) (id b : ℕ) (hb : b < 100) :
    ¬ InSubtreeBank M id b := by
  rintro ⟨id', slot, b', _, _, rfl⟩
  have := tcPair_ge_100 M id' slot b'; omega
theorem inSubtreeBank_mono {M : WordRAM} {a b bk : ℕ}
    (hab : ∀ x, IsDesc b x → IsDesc a x) (h : InSubtreeBank M b bk) : InSubtreeBank M a bk := by
  rcases h with ⟨id', slot, b', hd, hs, rfl⟩
  exact ⟨id', slot, b', hab id' hd, hs, rfl⟩
theorem tcBank_not_inSubtree_child {M : WordRAM} {id slot : ℕ} (hid : 1 ≤ id) (hs : slot < 16) :
    ¬ InSubtreeBank M (2 * id) (tcBank M id slot) ∧
    ¬ InSubtreeBank M (2 * id + 1) (tcBank M id slot) := by
  constructor
  · rintro ⟨id', s', b', hd, hs', heq⟩
    have hp := Nat.pair_eq_pair.mp heq
    have hEq := tcSlice_inj hs hs' hp.1
    rw [← hEq.1] at hd
    exact not_isDesc_left_self hid hd
  · rintro ⟨id', s', b', hd, hs', heq⟩
    have hp := Nat.pair_eq_pair.mp heq
    have hEq := tcSlice_inj hs hs' hp.1
    rw [← hEq.1] at hd
    exact not_isDesc_right_self hid hd
theorem inSubtree_left_right_disj {M : WordRAM} {id bk : ℕ} (hid : 1 ≤ id)
    (hl : InSubtreeBank M (2 * id) bk) (hr : InSubtreeBank M (2 * id + 1) bk) : False := by
  rcases hl with ⟨id1, s1, b1, hd1, hs1, rfl⟩
  rcases hr with ⟨id2, s2, b2, hd2, hs2, heq⟩
  have hp := Nat.pair_eq_pair.mp heq
  have hEq := tcSlice_inj hs1 hs2 hp.1
  rw [← hEq.1] at hd2
  exact isDesc_left_right_disj hid hd1 hd2

/-! ### 2. Explicit-Stack Step Program (`tcStepBody`) -/
/-- Phase 0 body: extract `D` from `inBank id` (`r6`) into `inBank (2*id+1)` (`r13`), set
`phase[top] := 1`, push `(2*id+1, h, 0)`, increment `sp` (`r4`). -/
@[expose] def tcPhase0Prog : RAMProg :=
  RAMProg.seqList
    [ .assign 13 (matBankExpr 11 0)
    , .assign 35 (.reg 8)
    , .assign 36 (.reg 8)
    , extractQuadProg 6 13 2 8 35 36 32 33 34
    , .store (.lit 12) (.reg 0) (.lit 1)
    , .store (.lit 10) (.reg 4) (.binOp .add (.binOp .mul (.lit 2) (.reg 1)) (.lit 1))
    , .store (.lit 11) (.reg 4) (.reg 8)
    , .store (.lit 12) (.reg 4) (.lit 0)
    , .assign 4 (.binOp .add (.reg 4) (.lit 1))
    ]
/-- Phase 1 body: extract `B, C, A`, call `M` for `P1 = B D^*` and `P2 = P1 C`, compute
`S = A ∨ P2` into `inBank (2*id)`, set `phase[top] := 2`, push `(2*id, h, 0)`, increment `sp`. -/
@[expose] def tcPhase1Prog (M : WordRAM) : RAMProg :=
  RAMProg.seqList
    [ .assign 13 (matBankExpr 5 2)
    , .assign 14 (matBankExpr 5 3)
    , .assign 15 (matBankExpr 11 1)
    , .assign 16 (matBankExpr 5 4)
    , .assign 17 (matBankExpr 5 5)
    , .assign 18 (matBankExpr 5 6)
    , .assign 19 (matBankExpr 12 0)
    , .assign 35 (.lit 0)
    , .assign 36 (.reg 8)
    , extractQuadProg 6 13 2 8 35 36 32 33 34
    , .assign 35 (.reg 8)
    , .assign 36 (.lit 0)
    , extractQuadProg 6 14 2 8 35 36 32 33 34
    , .assign 35 (.lit 0)
    , .assign 36 (.lit 0)
    , extractQuadProg 6 18 2 8 35 36 32 33 34
    , callBMMProg M 8 9 13 15 16 5 10
    , callBMMProg M 8 9 16 14 17 5 11
    , orMatProg 18 17 19 9 32 33 34
    , .store (.lit 12) (.reg 0) (.lit 2)
    , .store (.lit 10) (.reg 4) (.binOp .mul (.lit 2) (.reg 1))
    , .store (.lit 11) (.reg 4) (.reg 8)
    , .store (.lit 12) (.reg 4) (.lit 0)
    , .assign 4 (.binOp .add (.reg 4) (.lit 1))
    ]
/-- Phase 2 body: call `M` for `P3 = E P1`, `P4 = D^* C`, `P5 = P4 E`, `P6 = P5 P1`, compute
`F = D^* ∨ P6`, assemble `[[E, P3], [P5, F]]` into `outBank id`, and pop (`r4 := r0`). -/
@[expose] def tcPhase2Prog (M : WordRAM) : RAMProg :=
  RAMProg.seqList
    [ .assign 13 (matBankExpr 12 1)
    , .assign 14 (matBankExpr 5 4)
    , .assign 15 (matBankExpr 11 1)
    , .assign 16 (matBankExpr 5 3)
    , .assign 17 (matBankExpr 5 6)
    , .assign 18 (matBankExpr 5 5)
    , .assign 19 (matBankExpr 5 7)
    , callBMMProg M 8 9 13 14 17 5 12
    , callBMMProg M 8 9 15 16 18 5 13
    , callBMMProg M 8 9 18 13 19 5 14
    , .assign 16 (matBankExpr 5 8)
    , callBMMProg M 8 9 19 14 16 5 15
    , .assign 18 (matBankExpr 5 9)
    , orMatProg 15 16 18 9 32 33 34
    , .assign 35 (.lit 0)
    , .assign 36 (.lit 0)
    , writeQuadProg 13 7 2 8 35 36 32 33 34
    , .assign 35 (.lit 0)
    , .assign 36 (.reg 8)
    , writeQuadProg 17 7 2 8 35 36 32 33 34
    , .assign 35 (.reg 8)
    , .assign 36 (.lit 0)
    , writeQuadProg 19 7 2 8 35 36 32 33 34
    , .assign 35 (.reg 8)
    , .assign 36 (.reg 8)
    , writeQuadProg 18 7 2 8 35 36 32 33 34
    , .assign 4 (.reg 0)
    ]
/-- Single iteration of the explicit-stack Fischer–Meyer transitive closure `whileFuel` loop.
Stack pointer is in register `4`; stack arrays are banks `10` (`id`), `11` (`m`), `12` (`ph`). -/
@[expose] def tcStepBody (M : WordRAM) : RAMProg :=
  RAMProg.seqList
    [ .assign 0 (.binOp .sub (.reg 4) (.lit 1))
    , .load 1 (.lit 10) (.reg 0)
    , .load 2 (.lit 11) (.reg 0)
    , .load 3 (.lit 12) (.reg 0)
    , .assign 5 (.binOp .add (.lit (tcBaseOff M)) (.binOp .mul (.lit 16) (.reg 1)))
    , .assign 6 (matBankExpr 5 0)
    , .assign 7 (matBankExpr 5 1)
    , .ite (.binOp .eq (.reg 2) (.lit 1))
        (RAMProg.seqList
          [ .store (.reg 7) (.lit 0) (.lit 1)
          , .assign 4 (.reg 0)
          ])
        (RAMProg.seqList
          [ .assign 8 (.binOp .div (.reg 2) (.lit 2))
          , .assign 9 (.binOp .mul (.reg 8) (.reg 8))
          , .assign 11 (.binOp .add (.lit (tcBaseOff M))
              (.binOp .mul (.lit 16) (.binOp .add (.binOp .mul (.lit 2) (.reg 1)) (.lit 1))))
          , .assign 12 (.binOp .add (.lit (tcBaseOff M))
              (.binOp .mul (.lit 16) (.binOp .mul (.lit 2) (.reg 1))))
          , .ite (.binOp .eq (.reg 3) (.lit 0))
              tcPhase0Prog
              (.ite (.binOp .eq (.reg 3) (.lit 1))
                (tcPhase1Prog M)
                (tcPhase2Prog M))
          ])
    ]
/-- Exact number of `whileFuel` iterations required to process a subtree of height `d`:
`1` for `d = 0`, `2 * tcIters d + 3` for `d + 1` (`= 4 * 2^d - 3`). -/
@[expose] def tcIters : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 * tcIters d + 3
theorem tcIters_zero : tcIters 0 = 1 := rfl
theorem tcIters_succ (d : ℕ) : tcIters (d + 1) = 2 * tcIters d + 3 := rfl

theorem tcIters_lt (d : ℕ) : tcIters d < 4 * 2 ^ d := by
  have h : ∀ k, tcIters k + 3 = 4 * 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      simp only [tcIters, pow_succ']
      have : 4 * (2 * 2 ^ k) = 2 * (4 * 2 ^ k) := by ring
      omega
  have := h d; omega

/-! ### 3. Clean-State & Subtree Execution Specification -/

/-- Auxiliary invariant on fixed scratch banks `13, 20, 21, 22` preserved across all iterations. -/
@[expose] def ScratchClean (st : RAMState) : Prop :=
  (∀ a, 1 ≤ a → st.mem 13 a = 0) ∧
  (∀ a, st.mem 20 a = 0) ∧
  (∀ a, st.mem 21 a = 0) ∧
  (∀ a, st.mem 22 a = 0)

/-- A matrix bank `bk` holds exact `0/1` entries for `X : Fin m → Fin m → Bool`. -/
@[expose] def MatEq {m : ℕ} (st : RAMState) (bk : ℕ) (X : Fin m → Fin m → Bool) : Prop :=
  ∀ i j : Fin m, st.mem bk (i.val * m + j.val) = if X i j then 1 else 0

theorem matEq_le_one {m : ℕ} {st : RAMState} {bk : ℕ} {X : Fin m → Fin m → Bool}
    (h : MatEq st bk X) : ∀ a < m * m, st.mem bk a ≤ 1 := fun a ha ↦ by
  have hm : 0 < m := by
    rcases eq_or_ne m 0 with rfl | hne; · simp at ha
    · exact Nat.pos_of_ne_zero hne
  let i : Fin m := ⟨a / m, Nat.div_lt_of_lt_mul ha⟩
  let j : Fin m := ⟨a % m, Nat.mod_lt a hm⟩
  have ha_eq : i.val * m + j.val = a := by
    dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod a m
  rw [← ha_eq, h i j]; split_ifs <;> omega

/-- Per-call time bound parameter for `M`: `BMMTimeBound M T` says every `BMMInst` of size `h`
runs in `M.time (encodeBMM I) ≤ T h`. -/
@[expose] def BMMTimeBound (M : WordRAM) (T : ℕ → ℕ) : Prop :=
  ∀ I : BMMInst, M.time (encodeBMM I) ≤ T I.n

/-- Worst-case total steps for processing a subtree of height `d` given per-size `BMM` bound `T`. -/
@[expose] def tcStepBound (M : WordRAM) (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 40
  | d + 1 =>
      2 * tcStepBound M T d +
      18 * T (2 ^ d) + 450 * (2 ^ d * 2 ^ d) + 6 * M.prog.regBound + 600

theorem tcStepBound_zero (M : WordRAM) (T : ℕ → ℕ) : tcStepBound M T 0 = 40 := rfl
theorem tcStepBound_succ (M : WordRAM) (T : ℕ → ℕ) (d : ℕ) :
    tcStepBound M T (d + 1) =
      2 * tcStepBound M T d +
      18 * T (2 ^ d) + 450 * (2 ^ d * 2 ^ d) + 6 * M.prog.regBound + 600 := rfl

/-- Monotone word-bound function for embedded `BMM` calls of dimension `≤ maxM`, slice `≤ maxSl`,
and step count `≤ S`. -/
@[expose] def tcWordBound (M : WordRAM) (maxM maxSl maxSp S : ℕ) : ℕ :=
  let maxBase := 2 * maxM * maxM + maxM + 4
  let bmmW := (max (max maxSl ((maxBase + S + 2) ^ M.wExp)) (maxBase + 1) + 2) ^ 2
  max bmmW (max (Nat.pair maxSl (M.outBank 0) + 1)
    (max (maxM * maxM + 20) (max (maxSl + 20) (maxSp + 20))))

theorem tcWordBound_eq (M : WordRAM) (maxM maxSl maxSp S : ℕ) :
    tcWordBound M maxM maxSl maxSp S =
      let maxBase := 2 * maxM * maxM + maxM + 4
        let bmmW := (max (max maxSl ((maxBase + S + 2) ^ M.wExp)) (maxBase + 1) + 2) ^ 2
        max bmmW (max (Nat.pair maxSl (M.outBank 0) + 1)
          (max (maxM * maxM + 20) (max (maxSl + 20) (maxSp + 20)))) := rfl

theorem tcWordBound_mono (M : WordRAM) (maxM maxSl maxSp : ℕ) {S₁ S₂ : ℕ} (h : S₁ ≤ S₂) :
    tcWordBound M maxM maxSl maxSp S₁ ≤ tcWordBound M maxM maxSl maxSp S₂ := by
  unfold tcWordBound
  dsimp only
  apply max_le_max_right
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply max_le_max_right
  apply max_le_max_left
  exact Nat.pow_le_pow_left (by omega) M.wExp

theorem encodeBMM_baseBound_le (I : BMMInst) {maxM : ℕ} (hn : I.n ≤ maxM) :
    (encodeBMM I).baseBound ≤ 2 * maxM * maxM + maxM + 4 := by
  have hnn : I.n * I.n ≤ maxM * maxM := Nat.mul_le_mul hn hn
  have htot : (encodeBMM I).totalWords = 1 + I.n * I.n + I.n * I.n := by
    simp only [RAMInput.totalWords_eq, encodeBMM_eq, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 0 by decide]
  have hmax : (encodeBMM I).maxWord ≤ maxM + 1 := by
    apply Finset.sup_le; intro b hb
    apply Finset.sup_le; intro i _
    have hb3 : b < 3 := by simpa [encodeBMM_eq] using Finset.mem_range.mp hb
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · simp only [encodeBMM_eq, ↓reduceIte]; omega
    · simp only [encodeBMM_eq, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; split_ifs <;> omega
    · simp only [encodeBMM_eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      split_ifs <;> omega
  have h2m : 2 * maxM * maxM = 2 * (maxM * maxM) := by ring
  simp only [RAMInput.baseBound_eq]
  omega

theorem callBMM_word_le (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (I : BMMInst) (sl maxM maxSl maxSp S : ℕ)
    (hn : I.n ≤ maxM) (hsl : sl ≤ maxSl) (ht : M.time (encodeBMM I) ≤ S) :
    (max (max sl (M.maxWord (encodeBMM I))) ((encodeBMM I).baseBound + 1) + 2) ^ 2 ≤
      tcWordBound M maxM maxSl maxSp S := by
  have hwb := (hM I).1
  rw [WordRAM.wordBounded_iff] at hwb
  have hbase := encodeBMM_baseBound_le I hn
  set maxBase := 2 * maxM * maxM + maxM + 4
  have hmw : M.maxWord (encodeBMM I) ≤ (maxBase + S + 2) ^ M.wExp :=
    hwb.trans (Nat.pow_le_pow_left (by omega) M.wExp)
  refine le_trans ?_ (le_max_left _ _)
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  exact max_le
    ((max_le (hsl.trans (le_max_left _ _)) (hmw.trans (le_max_right _ _))).trans (le_max_left _ _))
    ((by omega : (encodeBMM I).baseBound + 1 ≤ maxBase + 1).trans (le_max_right _ _))

theorem matBankExpr_maxVal_le (rBase slot : ℕ) (inp : RAMInput) (regs : ℕ → ℕ) :
    (matBankExpr rBase slot).maxVal inp regs ≤
      max (Nat.pair (regs rBase + slot) 0) (max (regs rBase) slot) := by
  dsimp [-ne_eq, matBankExpr_eq]
  set s := regs rBase + slot
  have hp : Nat.pair s 0 = s * s + s := nat_pair_zero s
  rw [hp]
  repeat first | apply max_le | omega

/-- Cast a square Boolean matrix along `a = b`. -/
@[expose] def castMat {a b : ℕ} (hab : a = b) (R : Fin a → Fin a → Bool)
    (x y : Fin b) : Bool :=
  R (x.cast hab.symm) (y.cast hab.symm)

theorem matEq_castMat {a b : ℕ} (hab : a = b) {st : RAMState} {bk : ℕ}
    {R : Fin a → Fin a → Bool} :
    MatEq st bk (castMat hab R) ↔ MatEq st bk R := by
  subst hab; rfl

theorem boolMatTC_castMat {a b : ℕ} (hab : a = b) (R : Fin a → Fin a → Bool)
    (x y : Fin b) :
    boolMatTC (castMat hab R) x y = boolMatTC R (x.cast hab.symm) (y.cast hab.symm) := by
  subst hab; rfl

theorem tcBank_le_maxPair (M : WordRAM) {id slot maxId : ℕ} (hid : id ≤ maxId) (hs : slot < 16) :
    tcBank M id slot ≤ Nat.pair (tcSlice M maxId 15) (M.outBank 0) := by
  dsimp only [tcBank, tcSlice]
  rw [nat_pair_zero, nat_pair_eq_of_ge (by dsimp [tcBaseOff]; omega)]
  have hle : tcBaseOff M + 16 * id + slot ≤ tcBaseOff M + 16 * maxId + 15 := by omega
  have hsq := Nat.mul_le_mul hle hle
  omega

theorem tcBank_le_wordBound (M : WordRAM) {id slot maxId maxM maxSp S : ℕ}
    (hid : id ≤ maxId) (hs : slot < 16) :
    tcBank M id slot ≤ tcWordBound M maxM (tcSlice M maxId 15) maxSp S := by
  have h1 := tcBank_le_maxPair M hid hs
  dsimp only [tcWordBound]; omega

theorem tcPair_le_wordBound (M : WordRAM) {id slot maxId maxM maxSp S : ℕ}
    (hid : id ≤ maxId) (hs : slot < 16) :
    Nat.pair (tcSlice M id slot) (M.outBank 0) + 1 ≤
      tcWordBound M maxM (tcSlice M maxId 15) maxSp S := by
  have hle : tcSlice M id slot ≤ tcSlice M maxId 15 := by dsimp [tcSlice]; omega
  have h1 : Nat.pair (tcSlice M id slot) (M.outBank 0) ≤
      Nat.pair (tcSlice M maxId 15) (M.outBank 0) := by
    rw [nat_pair_eq_of_ge (by dsimp [tcSlice, tcBaseOff]; omega),
      nat_pair_eq_of_ge (by dsimp [tcSlice, tcBaseOff]; omega)]
    have hsq := Nat.mul_le_mul hle hle
    omega
  dsimp only [tcWordBound]; omega

/-- Helper: `whileFuel` unfolds one step when `cond ≠ 0`. -/
theorem execWhile_succ_ne (cond : RAMExpr) (inp : RAMInput)
    (run : RAMState → RAMState × ℕ × ℕ) (f : ℕ) (st : RAMState)
    (hc : cond.eval inp st.regs ≠ 0) :
    RAMProg.execWhile cond inp run (f + 1) st =
      let (st₁, s₁, m₁) := run st
      let (st₂, s₂, m₂) := RAMProg.execWhile cond inp run f st₁
      (st₂, cond.ops + 1 + s₁ + s₂, max (cond.maxVal inp st.regs) (max m₁ m₂)) := by
  dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
  simp only [hc, ↓reduceIte, Nat.add_comm 1 cond.ops]

/-- Helper: `execWhile` terminates immediately on `f + 1` when `cond = 0`. -/
theorem execWhile_succ_eq (cond : RAMExpr) (inp : RAMInput)
    (run : RAMState → RAMState × ℕ × ℕ) (f : ℕ) (st : RAMState)
    (hc : cond.eval inp st.regs = 0) :
    RAMProg.execWhile cond inp run (f + 1) st =
      (st, cond.ops + 1, cond.maxVal inp st.regs) := by
  dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
  simp only [hc, ↓reduceIte, Nat.add_comm 1 cond.ops]

private theorem tcStepBody_exec_gen (M : WordRAM) (inp : RAMInput) (st : RAMState)
    (id sp h ph : ℕ) (hh : 1 ≤ h) (hr4 : st.regs 4 = sp)
    (hstkId : st.mem 10 (sp - 1) = id) (hstkM : st.mem 11 (sp - 1) = 2 * h)
    (hstkPh : st.mem 12 (sp - 1) = ph) (p0 p1 p2 : RAMProg) :
    (RAMProg.seq (.assign 0 (.binOp .sub (.reg 4) (.lit 1)))
    (RAMProg.seq (.load 1 (.lit 10) (.reg 0))
    (RAMProg.seq (.load 2 (.lit 11) (.reg 0))
    (RAMProg.seq (.load 3 (.lit 12) (.reg 0))
    (RAMProg.seq (.assign 5 (.binOp .add (.lit (tcBaseOff M)) (.binOp .mul (.lit 16) (.reg 1))))
    (RAMProg.seq (.assign 6 (matBankExpr 5 0))
    (RAMProg.seq (.assign 7 (matBankExpr 5 1))
      (.ite (.binOp .eq (.reg 2) (.lit 1))
        (RAMProg.seq (.store (.reg 7) (.lit 0) (.lit 1))
          (.assign 4 (.reg 0)))
        (RAMProg.seq (.assign 8 (.binOp .div (.reg 2) (.lit 2)))
        (RAMProg.seq (.assign 9 (.binOp .mul (.reg 8) (.reg 8)))
        (RAMProg.seq (.assign 11 (.binOp .add (.lit (tcBaseOff M))
          (.binOp .mul (.lit 16) (.binOp .add (.binOp .mul (.lit 2) (.reg 1)) (.lit 1)))))
        (RAMProg.seq (.assign 12 (.binOp .add (.lit (tcBaseOff M))
          (.binOp .mul (.lit 16) (.binOp .mul (.lit 2) (.reg 1)))))
          (.ite (.binOp .eq (.reg 3) (.lit 0)) p0
            (.ite (.binOp .eq (.reg 3) (.lit 1)) p1 p2)))))))))))))).exec inp st =
    (let (stF, sF, mF) := (if ph = 0 then p0 else if ph = 1 then p1 else p2).exec inp
      (((((((((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 (2 * h)).setReg 3 ph).setReg
        5 (tcBaseOff M + 16 * id)).setReg 6 (tcBank M id 0)).setReg 7 (tcBank M id 1)).setReg
        8 h).setReg 9 (h * h)).setReg 11 (tcBaseOff M + 16 * (2 * id + 1))).setReg
        12 (tcBaseOff M + 16 * (2 * id)))
     (stF, (if ph = 0 then 37 else 39) + sF,
      max (max (max (sp - 1) (max sp 1))
        (max (max 10 (max (sp - 1) id))
          (max (max 11 (max (sp - 1) (2 * h)))
            (max (max 12 (max (sp - 1) ph))
              (max (max (tcBaseOff M + 16 * id)
                (max (tcBaseOff M) (max (16 * id) (max 16 id))))
                (max ((matBankExpr 5 0).maxVal inp
                  (((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 (2 * h)).setReg 3 ph).setReg
                    5 (tcBaseOff M + 16 * id)).regs)
                  (max ((matBankExpr 5 1).maxVal inp
                    ((((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 (2 * h)).setReg 3 ph).setReg
                      5 (tcBaseOff M + 16 * id)).setReg 6 (tcBank M id 0)).regs)
                    (max (max 0 (max (2 * h) 1))
                      (max (max h (max (2 * h) 2))
                        (max (max (h * h) (max h h))
                          (max (max (tcBaseOff M + 16 * (2 * id + 1)) (max (tcBaseOff M)
                            (max (16 * (2 * id + 1))
                              (max 16 (max (2 * id + 1) (max (max (2 * id) (max 2 id)) 1))))))
                            (max (max (tcBaseOff M + 16 * (2 * id)) (max (tcBaseOff M)
                              (max (16 * (2 * id))
                                (max 16 (max (2 * id) (max 2 id))))))
                              (if ph = 0 then max 1 (max ph 0)
                               else max (max 0 (max ph 0))
                                 (max (if ph = 1 then 1 else 0)
                                   (max ph 1))))))))))))))) mF)) := by
  set base := tcBaseOff M + 16 * id
  set baseR := tcBaseOff M + 16 * (2 * id + 1)
  set baseL := tcBaseOff M + 16 * (2 * id)
  set st5 := ((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 (2 * h)).setReg 3 ph).setReg 5 base
  set st6 := st5.setReg 6 (tcBank M id 0)
  set stP : RAMState :=
    ((((st6.setReg 7 (tcBank M id 1)).setReg 8 h).setReg 9 (h * h)).setReg 11 baseR).setReg 12 baseL
  have h2hne1 : 2 * h ≠ 1 := by have := hh; omega
  have hdiv : (2 * h) / 2 = h := by omega
  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 1),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
    RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 2),
    RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 3),
    RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 5),
    RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 6),
    RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 3),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 5),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 6),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 5),
    RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 6),
    RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
    hr4, hstkId, hstkM, hstkPh, h2hne1, hdiv, ↓reduceIte, ne_eq, not_true_eq_false,
    matBankExpr_eval]
  have hops0 : (matBankExpr 5 0).ops = 5 := rfl
  have hops1 : (matBankExpr 5 1).ops = 5 := rfl
  simp only [hops0, hops1]
  have hst5_eq : ((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 (2 * h)).setReg
      3 ph).setReg 5 (tcBaseOff M + 16 * id) = st5 := rfl
  have hst6_eq : st5.setReg 6 (Nat.pair (tcBaseOff M + 16 * id + 0) 0) = st6 := rfl
  have hstP_eq : (((((st6.setReg 7 (Nat.pair (tcBaseOff M + 16 * id + 1) 0)).setReg
      8 h).setReg 9 (h * h)).setReg 11 (tcBaseOff M + 16 * (2 * id + 1))).setReg
      12 (tcBaseOff M + 16 * (2 * id))) = stP := rfl
  rw [hst5_eq, hst6_eq, hstP_eq]
  by_cases hph0 : ph = 0
  · simp only [hph0, ↓reduceIte, one_ne_zero, not_false_eq_true]
    rcases p0.exec inp stP with ⟨stF, sF, mF⟩
    refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
    dsimp only [base, baseR, baseL]; simp only [max_assoc]
  · by_cases hph1 : ph = 1
    · simp only [hph1, ↓reduceIte, one_ne_zero, not_false_eq_true, not_true_eq_false]
      rcases p1.exec inp stP with ⟨stF, sF, mF⟩
      refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
      dsimp only [base, baseR, baseL]; simp only [max_assoc]
    · simp only [hph0, hph1, ↓reduceIte, not_true_eq_false]
      rcases p2.exec inp stP with ⟨stF, sF, mF⟩
      refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
      dsimp only [base, baseR, baseL]; simp only [max_assoc]

private theorem tcStepBody_eq (M : WordRAM) :
    tcStepBody M =
    (RAMProg.seq (.assign 0 (.binOp .sub (.reg 4) (.lit 1)))
    (RAMProg.seq (.load 1 (.lit 10) (.reg 0))
    (RAMProg.seq (.load 2 (.lit 11) (.reg 0))
    (RAMProg.seq (.load 3 (.lit 12) (.reg 0))
    (RAMProg.seq (.assign 5 (.binOp .add (.lit (tcBaseOff M)) (.binOp .mul (.lit 16) (.reg 1))))
    (RAMProg.seq (.assign 6 (matBankExpr 5 0))
    (RAMProg.seq (.assign 7 (matBankExpr 5 1))
      (.ite (.binOp .eq (.reg 2) (.lit 1))
        (RAMProg.seq (.store (.reg 7) (.lit 0) (.lit 1))
          (.assign 4 (.reg 0)))
        (RAMProg.seq (.assign 8 (.binOp .div (.reg 2) (.lit 2)))
        (RAMProg.seq (.assign 9 (.binOp .mul (.reg 8) (.reg 8)))
        (RAMProg.seq (.assign 11 (.binOp .add (.lit (tcBaseOff M))
          (.binOp .mul (.lit 16) (.binOp .add (.binOp .mul (.lit 2) (.reg 1)) (.lit 1)))))
        (RAMProg.seq (.assign 12 (.binOp .add (.lit (tcBaseOff M))
          (.binOp .mul (.lit 16) (.binOp .mul (.lit 2) (.reg 1)))))
          (.ite (.binOp .eq (.reg 3) (.lit 0)) tcPhase0Prog
            (.ite (.binOp .eq (.reg 3) (.lit 1)) (tcPhase1Prog M)
              (tcPhase2Prog M))))))))))))))) := rfl

/-- Preamble dispatch for `tcStepBody M` when `m = 2 * h` (`h ≥ 1`) and `ph ≤ 2`. -/
theorem tcStepBody_dispatch (M : WordRAM) (inp : RAMInput) (st : RAMState)
    (id sp h ph maxId maxSp maxM S : ℕ)
    (hh : 1 ≤ h) (hsp : 1 ≤ sp) (hph : ph ≤ 2) (hid_le : 2 * id + 1 ≤ maxId)
    (hsp_le : sp ≤ maxSp) (hm_le : 2 * h ≤ maxM) (hr4 : st.regs 4 = sp)
    (hstkId : st.mem 10 (sp - 1) = id) (hstkM : st.mem 11 (sp - 1) = 2 * h)
    (hstkPh : st.mem 12 (sp - 1) = ph) :
    let maxSl := tcSlice M maxId 15
    let stP : RAMState :=
      ((((((((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 (2 * h)).setReg 3 ph).setReg
        5 (tcBaseOff M + 16 * id)).setReg 6 (tcBank M id 0)).setReg 7 (tcBank M id 1)).setReg
        8 h).setReg 9 (h * h)).setReg 11 (tcBaseOff M + 16 * (2 * id + 1))).setReg
        12 (tcBaseOff M + 16 * (2 * id))
    let branch : RAMProg :=
      if ph = 0 then tcPhase0Prog else if ph = 1 then tcPhase1Prog M else tcPhase2Prog M
    ∃ s0 m0,
      (tcStepBody M).exec inp st =
        (let (stF, sF, mF) := branch.exec inp stP
         (stF, s0 + sF, max m0 mF)) ∧
      s0 ≤ 50 ∧ m0 ≤ tcWordBound M maxM maxSl maxSp S := by
  intro maxSl stP branch
  set Btot := tcWordBound M maxM maxSl maxSp S
  set base := tcBaseOff M + 16 * id
  set baseR := tcBaseOff M + 16 * (2 * id + 1)
  set baseL := tcBaseOff M + 16 * (2 * id)
  set inB := tcBank M id 0
  set outB := tcBank M id 1
  have hhh_le : h * h ≤ maxM * maxM := Nat.mul_le_mul (by omega) (by omega)
  have hbaseR_le : baseR ≤ maxSl := by dsimp [baseR, maxSl, tcSlice]; omega
  have hbaseL_le : baseL ≤ maxSl := by dsimp [baseL, maxSl, tcSlice]; omega
  have hbase_le : base ≤ maxSl := by dsimp [base, maxSl, tcSlice]; omega
  have hinB_le : inB ≤ Btot := tcBank_le_wordBound M (by omega) (by omega)
  have houtB_le : outB ≤ Btot := tcBank_le_wordBound M (by omega) (by omega)
  have hBtot_mm : maxM * maxM + 20 ≤ Btot := by dsimp [Btot, tcWordBound]; omega
  have hBtot_sl : maxSl + 20 ≤ Btot := by dsimp [Btot, tcWordBound]; omega
  have hBtot_sp : maxSp + 20 ≤ Btot := by dsimp [Btot, tcWordBound]; omega
  have hboff_le : tcBaseOff M ≤ Btot := by
    have : tcBaseOff M ≤ base := Nat.le_add_right _ _
    omega
  set st5 := ((((st.setReg 0 (sp - 1)).setReg 1 id).setReg 2 (2 * h)).setReg 3 ph).setReg 5 base
  set st6 := st5.setReg 6 inB
  have hstep_eq := tcStepBody_exec_gen M inp st id sp h ph hh hr4 hstkId hstkM hstkPh
    tcPhase0Prog (tcPhase1Prog M) (tcPhase2Prog M)
  rw [← tcStepBody_eq] at hstep_eq
  refine ⟨if ph = 0 then 37 else 39, _, hstep_eq, by split_ifs <;> omega, ?_⟩
  have hmax0 : (matBankExpr 5 0).maxVal inp st5.regs ≤ Btot := by
    refine (matBankExpr_maxVal_le 5 0 inp _).trans ?_
    simp only [st5, RAMState.setReg_regs_self]
    have : Nat.pair (base + 0) 0 = inB := rfl
    rw [this]; exact max_le hinB_le (max_le (by omega) (by omega))
  have hmax1 : (matBankExpr 5 1).maxVal inp st6.regs ≤ Btot := by
    refine (matBankExpr_maxVal_le 5 1 inp _).trans ?_
    simp only [st6, st5, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 6),
      RAMState.setReg_regs_self]
    have : Nat.pair (base + 1) 0 = outB := rfl
    rw [this]; exact max_le houtB_le (max_le (by omega) (by omega))
  have h2hm : 2 * h ≤ maxM * maxM := (hm_le).trans (Nat.le_mul_self maxM)
  have hph_bd : (if ph = 0 then max 1 (max ph 0)
      else max (max 0 (max ph 0)) (max (if ph = 1 then 1 else 0) (max ph 1))) ≤ Btot := by
    split_ifs <;> repeat first | apply max_le | omega
  have hbase_B : tcBaseOff M + 16 * id ≤ Btot := by
    have : tcBaseOff M + 16 * id = base := rfl; omega
  have hstep_le : ∀ a b, a ≤ Btot → b ≤ Btot → max a b ≤ Btot := fun _ _ ↦ max_le
  refine hstep_le _ _ (by repeat first | apply max_le | omega) ?_
  refine hstep_le _ _ (by repeat first | apply max_le | omega) ?_
  refine hstep_le _ _ (by repeat first | apply max_le | omega) ?_
  refine hstep_le _ _ (by repeat first | apply max_le | omega) ?_
  refine hstep_le _ _ (by repeat first | exact hbase_B | exact hboff_le | apply max_le | omega) ?_
  refine hstep_le _ _ hmax0 ?_
  refine hstep_le _ _ hmax1 ?_
  repeat first
    | exact hboff_le
    | exact hph_bd
    | apply max_le
    | omega

/-- Specification of `tcPhase0Prog`: extracts `quadD R` into `inBank (2*id+1)`,
sets `phase[top] := 1`,
and pushes `(2*id+1, h, 0)` onto the stack. -/
theorem tcPhase0Prog_spec (M : WordRAM) (inp : RAMInput) (st : RAMState)
    (id sp h maxId maxSp maxM S : ℕ) (R : Fin (2 * h) → Fin (2 * h) → Bool)
    (hid : 1 ≤ id) (hsp : 1 ≤ sp) (hid_le : 2 * id + 1 ≤ maxId) (hsp_le : sp + 1 ≤ maxSp)
    (hm_le : 2 * h ≤ maxM)
    (hr0 : st.regs 0 = sp - 1) (hr1 : st.regs 1 = id) (hr2 : st.regs 2 = 2 * h)
    (hr4 : st.regs 4 = sp) (hr6 : st.regs 6 = tcBank M id 0) (hr8 : st.regs 8 = h)
    (hr11 : st.regs 11 = tcBaseOff M + 16 * (2 * id + 1))
    (hInEq : MatEq st (tcBank M id 0) R) (hClean : ScratchClean st) :
    let maxSl := tcSlice M maxId 15
    let (st', s, m) := tcPhase0Prog.exec inp st
    st'.regs 4 = sp + 1 ∧
    st'.mem 10 sp = 2 * id + 1 ∧
    st'.mem 11 sp = h ∧
    st'.mem 12 sp = 0 ∧
    st'.mem 12 (sp - 1) = 1 ∧
    (∀ t < sp, st'.mem 10 t = st.mem 10 t ∧ st'.mem 11 t = st.mem 11 t) ∧
    (∀ t < sp - 1, st'.mem 12 t = st.mem 12 t) ∧
    (∀ b, b ≠ 10 → b ≠ 11 → b ≠ 12 → b ≠ tcBank M (2 * id + 1) 0 →
      ∀ a, st'.mem b a = st.mem b a) ∧
    MatEq st' (tcBank M (2 * id + 1) 0) (quadD R) ∧
    ScratchClean st' ∧
    s ≤ 16 * (h * h) + 4 * h + 20 ∧
    m ≤ tcWordBound M maxM maxSl maxSp S := by
  set maxSl := tcSlice M maxId 15
  set Btot := tcWordBound M maxM maxSl maxSp S
  set inB := tcBank M id 0
  set inBR := tcBank M (2 * id + 1) 0
  have hinBR_ge : 100 ≤ inBR := tcBank_ge_100 M (2 * id + 1) 0
  have hinB_le : inB ≤ Btot := tcBank_le_wordBound M (by omega) (by omega)
  have hinBR_le : inBR ≤ Btot := tcBank_le_wordBound M (by omega) (by omega)
  have hBtot_mm : maxM * maxM + 20 ≤ Btot := by dsimp [Btot, tcWordBound]; omega
  have hBtot_sl : maxSl + 20 ≤ Btot := by dsimp [Btot, tcWordBound]; omega
  have hBtot_sp : maxSp + 20 ≤ Btot := by dsimp [Btot, tcWordBound]; omega
  have hne : inB ≠ inBR := tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega))
  set st1 := ((st.setReg 13 inBR).setReg 35 h).setReg 36 h
  have hEx := extractQuadProg_spec 6 13 2 8 35 36 32 33 34 (by decide) inp st1
    inB inBR (2 * h) h h h
    (by simp [st1, hr6]) (by simp [st1]) (by simp [st1, hr2]) (by simp [st1, hr8])
    (by simp [st1]) (by simp [st1]) hne (by omega) (by omega)
    (fun a ha ↦ by simpa [st1] using matEq_le_one hInEq a ha)
  rcases hpEx : (extractQuadProg 6 13 2 8 35 36 32 33 34).exec inp st1 with ⟨st2, sEx, mEx⟩
  rw [hpEx] at hEx; dsimp only at hEx
  rcases hEx with ⟨h2_reg, h2_oth, _, h2_val, hsEx, hmEx⟩
  have h2_r0 : st2.regs 0 = sp - 1 :=
    (h2_reg 0 (by decide) (by decide) (by decide)).trans (by simp [st1, hr0])
  have h2_r1 : st2.regs 1 = id :=
    (h2_reg 1 (by decide) (by decide) (by decide)).trans (by simp [st1, hr1])
  have h2_r4 : st2.regs 4 = sp :=
    (h2_reg 4 (by decide) (by decide) (by decide)).trans (by simp [st1, hr4])
  have h2_r8 : st2.regs 8 = h :=
    (h2_reg 8 (by decide) (by decide) (by decide)).trans (by simp [st1, hr8])
  set stF := ((((st2.setMem 12 (sp - 1) 1).setMem 10 sp (2 * id + 1)).setMem 11 sp h).setMem
    12 sp 0).setReg 4 (sp + 1)
  have hrun : tcPhase0Prog.exec inp st =
      (stF, 5 + 1 + 1 + 1 + sEx + 8,
        max ((matBankExpr 11 0).maxVal inp st.regs)
          (max h (max h (max mEx (max (max 12 (max (sp - 1) 1))
            (max (max 10 (max sp (max (2 * id + 1) (max (max (2 * id) (max 2 id)) 1))))
              (max (max 11 (max sp h))
                (max (max 12 (max sp 0)) (max (sp + 1) (max sp 1)))))))))) := by
    change (RAMProg.seq (.assign 13 _) (RAMProg.seq (.assign 35 _) (RAMProg.seq (.assign 36 _)
      (RAMProg.seq (extractQuadProg 6 13 2 8 35 36 32 33 34)
      (RAMProg.seq (.store (.lit 12) (.reg 0) (.lit 1))
      (RAMProg.seq (.store (.lit 10) (.reg 4) _)
      (RAMProg.seq (.store (.lit 11) (.reg 4) (.reg 8))
      (RAMProg.seq (.store (.lit 12) (.reg 4) (.lit 0))
        (.assign 4 (.binOp .add (.reg 4) (.lit 1))))))))))).exec inp st = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [
      RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 13),
      RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 35),
      matBankExpr_eval, hr11, hr8]
    have h1 : Nat.pair (tcBaseOff M + 16 * (2 * id + 1) + 0) 0 = inBR := rfl
    have hops : (matBankExpr 11 0).ops = 5 := rfl
    rw [h1, hops, show ((st.setReg 13 inBR).setReg 35 h).setReg 36 h = st1 from rfl, hpEx]
    dsimp only
    simp only [h2_r0, h2_r1, h2_r4, h2_r8]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  rw [hrun]; dsimp only
  have hmax11 : (matBankExpr 11 0).maxVal inp st.regs ≤ Btot := by
    refine (matBankExpr_maxVal_le 11 0 inp st.regs).trans ?_
    rw [hr11]
    have h1 : Nat.pair (tcBaseOff M + 16 * (2 * id + 1) + 0) 0 = inBR := rfl
    have h2 : tcBaseOff M + 16 * (2 * id + 1) ≤ maxSl := by dsimp [maxSl, tcSlice]; omega
    rw [h1]; exact max_le hinBR_le (max_le (by omega) (by omega))
  have hmEx_le : mEx ≤ Btot := hmEx.trans (by
    have h2hm : (2 * h) * (2 * h) ≤ maxM * maxM := Nat.mul_le_mul hm_le hm_le
    have h2h_le : 2 * h ≤ maxM * maxM := hm_le.trans (Nat.le_mul_self maxM)
    repeat first | apply max_le | exact hinB_le | exact hinBR_le | omega)
  have h16hh : 16 * h * h = 16 * (h * h) := by ring
  refine ⟨by simp [stF], by simp [stF, RAMState.setMem_eq], by simp [stF, RAMState.setMem_eq],
    by simp [stF, RAMState.setMem_eq],
    by simp [stF, RAMState.setMem_eq, show sp - 1 ≠ sp by omega],
    fun t ht ↦ by
      simp [stF, RAMState.setMem_eq, show t ≠ sp by omega, h2_oth 10 (by omega) t,
        h2_oth 11 (by omega) t, st1],
    fun t ht ↦ by
      simp [stF, RAMState.setMem_eq, show t ≠ sp by omega, show t ≠ sp - 1 by omega,
        h2_oth 12 (by omega) t, st1],
    fun b hb10 hb11 hb12 hbR a ↦ by
      simp [stF, RAMState.setMem_eq, hb10, hb11, hb12, h2_oth b hbR a, st1],
    fun i j ↦ ?_, ?_, by omega, ?_⟩
  · simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq, show inBR ≠ 12 by omega,
      show inBR ≠ 11 by omega, show inBR ≠ 10 by omega, false_and, ↓reduceIte]
    rw [h2_val i.val i.isLt j.val j.isLt]
    simp only [st1, RAMState.setReg_mem, quadD_eq]
    exact hInEq ⟨h + i.val, by omega⟩ ⟨h + j.val, by omega⟩
  · rcases hClean with ⟨c13, c20, c21, c22⟩
    refine ⟨fun a ha ↦ by simp [stF, RAMState.setMem_eq, h2_oth 13 (by omega) a, st1, c13 a ha],
      fun a ↦ by simp [stF, RAMState.setMem_eq, h2_oth 20 (by omega) a, st1, c20 a],
      fun a ↦ by simp [stF, RAMState.setMem_eq, h2_oth 21 (by omega) a, st1, c21 a],
      fun a ↦ by simp [stF, RAMState.setMem_eq, h2_oth 22 (by omega) a, st1, c22 a]⟩
  · have hh_mm : h ≤ maxM * maxM := (by omega : h ≤ maxM).trans (Nat.le_mul_self maxM)
    have h2id_sl : 2 * id + 1 ≤ maxSl := by dsimp [maxSl, tcSlice]; omega
    exact max_le hmax11 (by repeat first | apply max_le | exact hmEx_le | omega)

private theorem seq_assign_matBankExpr_exec (dst r sl : ℕ) (p : RAMProg) (inp : RAMInput)
    (st : RAMState) :
    (RAMProg.seq (.assign dst (matBankExpr r sl)) p).exec inp st =
      let (st', s', m') := p.exec inp (st.setReg dst (Nat.pair (st.regs r + sl) 0))
      (st', 6 + s', max ((matBankExpr r sl).maxVal inp st.regs) m') :=
  rfl

private theorem tcPhase1Prog_exec_gen (M : WordRAM) (inp : RAMInput) (st : RAMState)
    (id sp h : ℕ)
    (hr0 : st.regs 0 = sp - 1) (hr1 : st.regs 1 = id)
    (hr4 : st.regs 4 = sp) (hr5 : st.regs 5 = tcBaseOff M + 16 * id)
    (hr8 : st.regs 8 = h) (hr11 : st.regs 11 = tcBaseOff M + 16 * (2 * id + 1))
    (hr12 : st.regs 12 = tcBaseOff M + 16 * (2 * id))
    (pB pC pA pM1 pM2 pOr : RAMProg)
    (st1 st2 st3 st4 st5 st6 : RAMState) (sB mB sC mC sA mA sM1 mM1 sM2 mM2 sOr mOr : ℕ)
    (h1_lt20 : ∀ r < 20, st1.regs r =
      (((((((st.setReg 13 (tcBank M id 2)).setReg 14 (tcBank M id 3)).setReg
        15 (tcBank M (2 * id + 1) 1)).setReg 16 (tcBank M id 4)).setReg
        17 (tcBank M id 5)).setReg 18 (tcBank M id 6)).setReg 19 (tcBank M (2 * id) 0)).regs r)
    (h6_lt20 : ∀ r < 20, st6.regs r =
      (((((((st.setReg 13 (tcBank M id 2)).setReg 14 (tcBank M id 3)).setReg
        15 (tcBank M (2 * id + 1) 1)).setReg 16 (tcBank M id 4)).setReg
        17 (tcBank M id 5)).setReg 18 (tcBank M id 6)).setReg 19 (tcBank M (2 * id) 0)).regs r)
    (hB' : pB.exec inp (((((((((st.setReg 13 (tcBank M id 2)).setReg 14 (tcBank M id 3)).setReg
        15 (tcBank M (2 * id + 1) 1)).setReg 16 (tcBank M id 4)).setReg
        17 (tcBank M id 5)).setReg 18 (tcBank M id 6)).setReg
        19 (tcBank M (2 * id) 0)).setReg 35 0).setReg 36 h) = (st1, sB, mB))
    (hC' : pC.exec inp ((st1.setReg 35 h).setReg 36 0) = (st2, sC, mC))
    (hA' : pA.exec inp ((st2.setReg 35 0).setReg 36 0) = (st3, sA, mA))
    (hM1' : pM1.exec inp st3 = (st4, sM1, mM1))
    (hM2' : pM2.exec inp st4 = (st5, sM2, mM2))
    (hOr' : pOr.exec inp st5 = (st6, sOr, mOr)) :
    let bB := tcBank M id 2
    let cB := tcBank M id 3
    let dsB := tcBank M (2 * id + 1) 1
    let p1B := tcBank M id 4
    let p2B := tcBank M id 5
    let aB := tcBank M id 6
    let stF := ((((st6.setMem 12 (sp - 1) 2).setMem 10 sp (2 * id)).setMem 11 sp h).setMem
      12 sp 0).setReg 4 (sp + 1)
    (RAMProg.seq (.assign 13 (matBankExpr 5 2)) (RAMProg.seq (.assign 14 (matBankExpr 5 3))
    (RAMProg.seq (.assign 15 (matBankExpr 11 1)) (RAMProg.seq (.assign 16 (matBankExpr 5 4))
    (RAMProg.seq (.assign 17 (matBankExpr 5 5)) (RAMProg.seq (.assign 18 (matBankExpr 5 6))
    (RAMProg.seq (.assign 19 (matBankExpr 12 0)) (RAMProg.seq (.assign 35 (.lit 0))
    (RAMProg.seq (.assign 36 (.reg 8)) (RAMProg.seq pB
    (RAMProg.seq (.assign 35 (.reg 8)) (RAMProg.seq (.assign 36 (.lit 0))
    (RAMProg.seq pC (RAMProg.seq (.assign 35 (.lit 0)) (RAMProg.seq (.assign 36 (.lit 0))
    (RAMProg.seq pA (RAMProg.seq pM1 (RAMProg.seq pM2 (RAMProg.seq pOr
    (RAMProg.seq (.store (.lit 12) (.reg 0) (.lit 2))
    (RAMProg.seq (.store (.lit 10) (.reg 4) (.binOp .mul (.lit 2) (.reg 1)))
    (RAMProg.seq (.store (.lit 11) (.reg 4) (.reg 8))
    (RAMProg.seq (.store (.lit 12) (.reg 4) (.lit 0))
      (.assign 4 (.binOp .add (.reg 4) (.lit 1)))))))))))))))))))))))))).exec inp st =
    (stF,
      55 + sB + sC + sA + sM1 + sM2 + sOr,
      max ((matBankExpr 5 2).maxVal inp st.regs)
        (max ((matBankExpr 5 3).maxVal inp (st.setReg 13 bB).regs)
        (max ((matBankExpr 11 1).maxVal inp ((st.setReg 13 bB).setReg 14 cB).regs)
        (max ((matBankExpr 5 4).maxVal inp
          (((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).regs)
        (max ((matBankExpr 5 5).maxVal inp
          ((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).regs)
        (max ((matBankExpr 5 6).maxVal inp
          (((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).setReg
            17 p2B).regs)
        (max ((matBankExpr 12 0).maxVal inp
          ((((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).setReg
            17 p2B).setReg 18 aB).regs)
        (max 0 (max h (max mB (max h (max 0 (max mC (max 0 (max 0 (max mA
        (max mM1 (max mM2 (max mOr (max (max 12 (max (sp - 1) 2))
        (max (max 10 (max sp (max (2 * id) (max 2 id))))
        (max (max 11 (max sp h))
          (max (max 12 (max sp 0))
            (max (sp + 1) (max sp 1))))))))))))))))))))))))) := by
  intro bB cB dsB p1B p2B aB stF
  set inBL := tcBank M (2 * id) 0
  set st0 := ((((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).setReg
    17 p2B).setReg 18 aB).setReg 19 inBL
  rw [seq_assign_matBankExpr_exec, hr5, show Nat.pair (tcBaseOff M + 16 * id + 2) 0 = bB from rfl]
  dsimp only
  rw [seq_assign_matBankExpr_exec, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 13), hr5,
    show Nat.pair (tcBaseOff M + 16 * id + 3) 0 = cB from rfl]
  dsimp only
  rw [seq_assign_matBankExpr_exec, RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13), hr11,
    show Nat.pair (tcBaseOff M + 16 * (2 * id + 1) + 1) 0 = dsB from rfl]
  dsimp only
  rw [seq_assign_matBankExpr_exec, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 13), hr5,
    show Nat.pair (tcBaseOff M + 16 * id + 4) 0 = p1B from rfl]
  dsimp only
  rw [seq_assign_matBankExpr_exec, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 16),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 13), hr5,
    show Nat.pair (tcBaseOff M + 16 * id + 5) 0 = p2B from rfl]
  dsimp only
  rw [seq_assign_matBankExpr_exec, RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 17),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 16),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 13), hr5,
    show Nat.pair (tcBaseOff M + 16 * id + 6) 0 = aB from rfl]
  dsimp only
  rw [seq_assign_matBankExpr_exec, RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 18),
    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 17),
    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 16),
    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 15),
    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 14),
    RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 13), hr12,
    show Nat.pair (tcBaseOff M + 16 * (2 * id) + 0) 0 = inBL from rfl]
  dsimp only
  have hst0_lt : ∀ r < 13, st0.regs r = st.regs r := fun r hr ↦ by
    simp only [st0, RAMState.setReg_regs_ne _ (by omega : r ≠ 19),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 18),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 17),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 16),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 15),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 14),
      RAMState.setReg_regs_ne _ (by omega : r ≠ 13)]
  have hst0_eq : ((((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).setReg
      17 p2B).setReg 18 aB).setReg 19 inBL = st0 := rfl
  rw [hst0_eq]
  dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  rw [RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 35), hst0_lt 8 (by omega), hr8, hB']
  dsimp only
  rw [h1_lt20 8 (by omega), hst0_lt 8 (by omega), hr8, hC']; dsimp only
  rw [hA']; dsimp only; rw [hM1']; dsimp only; rw [hM2']; dsimp only; rw [hOr']; dsimp only
  have hs0 : st6.regs 0 = sp - 1 := (h6_lt20 0 (by omega)).trans ((hst0_lt 0 (by omega)).trans hr0)
  have hs1 : st6.regs 1 = id := (h6_lt20 1 (by omega)).trans ((hst0_lt 1 (by omega)).trans hr1)
  have hs4 : st6.regs 4 = sp := (h6_lt20 4 (by omega)).trans ((hst0_lt 4 (by omega)).trans hr4)
  have hs8 : st6.regs 8 = h := (h6_lt20 8 (by omega)).trans ((hst0_lt 8 (by omega)).trans hr8)
  rw [hs0, hs1, hs4, hs8]
  exact Prod.ext rfl (Prod.ext (by ring) rfl)

private theorem tcPhase1Prog_eq (M : WordRAM) :
    tcPhase1Prog M =
    (RAMProg.seq (.assign 13 (matBankExpr 5 2)) (RAMProg.seq (.assign 14 (matBankExpr 5 3))
    (RAMProg.seq (.assign 15 (matBankExpr 11 1)) (RAMProg.seq (.assign 16 (matBankExpr 5 4))
    (RAMProg.seq (.assign 17 (matBankExpr 5 5)) (RAMProg.seq (.assign 18 (matBankExpr 5 6))
    (RAMProg.seq (.assign 19 (matBankExpr 12 0)) (RAMProg.seq (.assign 35 (.lit 0))
    (RAMProg.seq (.assign 36 (.reg 8)) (RAMProg.seq (extractQuadProg 6 13 2 8 35 36 32 33 34)
    (RAMProg.seq (.assign 35 (.reg 8)) (RAMProg.seq (.assign 36 (.lit 0))
    (RAMProg.seq (extractQuadProg 6 14 2 8 35 36 32 33 34)
    (RAMProg.seq (.assign 35 (.lit 0)) (RAMProg.seq (.assign 36 (.lit 0))
    (RAMProg.seq (extractQuadProg 6 18 2 8 35 36 32 33 34)
    (RAMProg.seq (callBMMProg M 8 9 13 15 16 5 10)
    (RAMProg.seq (callBMMProg M 8 9 16 14 17 5 11)
    (RAMProg.seq (orMatProg 18 17 19 9 32 33 34)
    (RAMProg.seq (.store (.lit 12) (.reg 0) (.lit 2))
    (RAMProg.seq (.store (.lit 10) (.reg 4) (.binOp .mul (.lit 2) (.reg 1)))
    (RAMProg.seq (.store (.lit 11) (.reg 4) (.reg 8))
    (RAMProg.seq (.store (.lit 12) (.reg 4) (.lit 0))
      (.assign 4 (.binOp .add (.reg 4) (.lit 1)))))))))))))))))))))))))) := rfl

private theorem tcPhase1Prog_wordBound (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (inp : RAMInput) (st : RAMState) (id sp h maxId maxSp maxM sTot : ℕ)
    (R : Fin (2 * h) → Fin (2 * h) → Bool) (Dstar : Fin h → Fin h → Bool)
    (P1 : Fin h → Fin h → Bool)
    (hid : 1 ≤ id) (hsp : 1 ≤ sp) (hid_le : 2 * id + 1 ≤ maxId) (hsp_le : sp + 1 ≤ maxSp)
    (hm_le : 2 * h ≤ maxM) (hr5 : st.regs 5 = tcBaseOff M + 16 * id)
    (hr11 : st.regs 11 = tcBaseOff M + 16 * (2 * id + 1))
    (hr12 : st.regs 12 = tcBaseOff M + 16 * (2 * id))
    (mB mC mA mM1 mM2 mOr : ℕ)
    (hM1_ge : M.time (encodeBMM { n := h, A := quadB R, B := Dstar }) ≤ sTot + 1)
    (hM2_ge : M.time (encodeBMM { n := h, A := P1, B := quadC R }) ≤ sTot + 1)
    (hmB : mB ≤ max (max (tcBank M id 0) (tcBank M id 2))
      (max (2 * h * (2 * h) + 1) (max (2 * h) (max h 2))))
    (hmC : mC ≤ max (max (tcBank M id 0) (tcBank M id 3))
      (max (2 * h * (2 * h) + 1) (max (2 * h) (max h 2))))
    (hmA : mA ≤ max (max (tcBank M id 0) (tcBank M id 6))
      (max (2 * h * (2 * h) + 1) (max (2 * h) (max h 2))))
    (hmM1 : mM1 ≤ max (max (tcBank M id 2) (max (tcBank M (2 * id + 1) 1) (tcBank M id 4)))
      (max (Nat.pair (tcSlice M id 10) (M.outBank 0) + 1)
        ((max (max (tcSlice M id 10) (M.maxWord (encodeBMM { n := h, A := quadB R, B := Dstar })))
          ((encodeBMM { n := h, A := quadB R, B := Dstar }).baseBound + 1) + 2) ^ 2)))
    (hmM2 : mM2 ≤ max (max (tcBank M id 4) (max (tcBank M id 3) (tcBank M id 5)))
      (max (Nat.pair (tcSlice M id 11) (M.outBank 0) + 1)
        ((max (max (tcSlice M id 11) (M.maxWord (encodeBMM { n := h, A := P1, B := quadC R })))
          ((encodeBMM { n := h, A := P1, B := quadC R }).baseBound + 1) + 2) ^ 2)))
    (hmOr : mOr ≤ max (max (tcBank M id 6) (max (tcBank M id 5) (tcBank M (2 * id) 0)))
      (max (h * h) 2)) :
    let maxSl := tcSlice M maxId 15
    let bB := tcBank M id 2
    let cB := tcBank M id 3
    let dsB := tcBank M (2 * id + 1) 1
    let p1B := tcBank M id 4
    let p2B := tcBank M id 5
    let aB := tcBank M id 6
    max ((matBankExpr 5 2).maxVal inp st.regs)
      (max ((matBankExpr 5 3).maxVal inp (st.setReg 13 bB).regs)
      (max ((matBankExpr 11 1).maxVal inp ((st.setReg 13 bB).setReg 14 cB).regs)
      (max ((matBankExpr 5 4).maxVal inp
        (((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).regs)
      (max ((matBankExpr 5 5).maxVal inp
        ((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).regs)
      (max ((matBankExpr 5 6).maxVal inp
        (((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).setReg
          17 p2B).regs)
      (max ((matBankExpr 12 0).maxVal inp
        ((((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).setReg
          17 p2B).setReg 18 aB).regs)
      (max 0 (max h (max mB (max h (max 0 (max mC (max 0 (max 0 (max mA
      (max mM1 (max mM2 (max mOr (max (max 12 (max (sp - 1) 2))
      (max (max 10 (max sp (max (2 * id) (max 2 id))))
      (max (max 11 (max sp h))
        (max (max 12 (max sp 0))
          (max (sp + 1) (max sp 1)))))))))))))))))))))))) ≤
      tcWordBound M maxM maxSl maxSp (sTot + 1) := by
  intro maxSl bB cB dsB p1B p2B aB
  set Btot := tcWordBound M maxM maxSl maxSp (sTot + 1)
  have hBtot_mm : maxM * maxM + 20 ≤ Btot := by dsimp [Btot, tcWordBound]; omega
  have hBtot_sl : maxSl + 20 ≤ Btot := by dsimp [Btot, tcWordBound]; omega
  have hBtot_sp : maxSp + 20 ≤ Btot := by dsimp [Btot, tcWordBound]; omega
  have h2hm : (2 * h) * (2 * h) ≤ maxM * maxM := Nat.mul_le_mul hm_le hm_le
  have hhh_mm : h * h ≤ maxM * maxM := Nat.mul_le_mul (by omega) (by omega)
  have h2h_le : 2 * h ≤ maxM * maxM := hm_le.trans (Nat.le_mul_self maxM)
  have hmb_le : ∀ id' slot, id' ≤ maxId → slot < 16 →
      tcBank M id' slot ≤ Btot := fun id' slot h1 h2 ↦ tcBank_le_wordBound M h1 h2
  have hM1_bd : mM1 ≤ Btot := hmM1.trans (max_le
    (max_le (hmb_le id 2 (by omega) (by omega))
      (max_le (hmb_le (2 * id + 1) 1 (by omega) (by omega)) (hmb_le id 4 (by omega) (by omega))))
    (max_le (tcPair_le_wordBound M (by omega) (by omega))
      (callBMM_word_le M hM { n := h, A := quadB R, B := Dstar } (tcSlice M id 10)
        maxM maxSl maxSp (sTot + 1) (by dsimp only; omega)
        (by dsimp [maxSl, tcSlice]; omega) hM1_ge)))
  have hM2_bd : mM2 ≤ Btot := hmM2.trans (max_le
    (max_le (hmb_le id 4 (by omega) (by omega))
      (max_le (hmb_le id 3 (by omega) (by omega)) (hmb_le id 5 (by omega) (by omega))))
    (max_le (tcPair_le_wordBound M (by omega) (by omega))
      (callBMM_word_le M hM { n := h, A := P1, B := quadC R } (tcSlice M id 11)
        maxM maxSl maxSp (sTot + 1) (by dsimp only; omega)
        (by dsimp [maxSl, tcSlice]; omega) hM2_ge)))
  have hmB_bd : mB ≤ Btot := hmB.trans (max_le
    (max_le (hmb_le id 0 (by omega) (by omega)) (hmb_le id 2 (by omega) (by omega)))
    (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))))
  have hmC_bd : mC ≤ Btot := hmC.trans (max_le
    (max_le (hmb_le id 0 (by omega) (by omega)) (hmb_le id 3 (by omega) (by omega)))
    (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))))
  have hmA_bd : mA ≤ Btot := hmA.trans (max_le
    (max_le (hmb_le id 0 (by omega) (by omega)) (hmb_le id 6 (by omega) (by omega)))
    (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))))
  have hmOr_bd : mOr ≤ Btot := hmOr.trans (max_le
    (max_le (hmb_le id 6 (by omega) (by omega))
      (max_le (hmb_le id 5 (by omega) (by omega)) (hmb_le (2 * id) 0 (by omega) (by omega))))
    (max_le (by omega) (by omega)))
  have hme : ∀ r sl regs id', regs r = tcBaseOff M + 16 * id' → id' ≤ maxId → sl < 16 →
      (matBankExpr r sl).maxVal inp regs ≤ Btot := fun r sl regs id' hr hi hs ↦
    (matBankExpr_maxVal_le r sl inp regs).trans (by
      rw [hr]
      exact max_le (hmb_le id' sl hi hs)
        (max_le (by dsimp [maxSl, tcSlice] at hBtot_sl; omega) (by omega)))
  have hme0 := hme 5 2 _ id hr5 (by omega) (by omega)
  have hme1 := hme 5 3 (st.setReg 13 bB).regs id (by simp [hr5]) (by omega) (by omega)
  have hme2 := hme 11 1 ((st.setReg 13 bB).setReg 14 cB).regs (2 * id + 1)
    (by simp [hr11]) (by omega) (by omega)
  have hme3 := hme 5 4 (((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).regs id
    (by simp [hr5]) (by omega) (by omega)
  have hme4 := hme 5 5 ((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).regs id
    (by simp [hr5]) (by omega) (by omega)
  have hme5 := hme 5 6
    (((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).setReg 17 p2B).regs id
    (by simp [hr5]) (by omega) (by omega)
  have hme6 := hme 12 0
    ((((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).setReg 17 p2B).setReg
      18 aB).regs (2 * id) (by simp [hr12]) (by omega) (by omega)
  have h2id_sl : 2 * id ≤ maxSl := by dsimp [maxSl, tcSlice]; omega
  refine max_le hme0 (max_le hme1 (max_le hme2 (max_le hme3
    (max_le hme4 (max_le hme5 (max_le hme6 ?_))))))
  repeat first
    | apply max_le
    | exact hmB_bd | exact hmC_bd | exact hmA_bd | exact hM1_bd | exact hM2_bd | exact hmOr_bd
    | omega

private theorem tcPhase1_extractBCA (M : WordRAM) (inp : RAMInput) (st st1 st2 st3 : RAMState)
    (id h sB mB sC mC sA mA : ℕ) (R : Fin (2 * h) → Fin (2 * h) → Bool)
    (hr2 : st.regs 2 = 2 * h) (hr6 : st.regs 6 = tcBank M id 0) (hr8 : st.regs 8 = h)
    (hInEq : MatEq st (tcBank M id 0) R)
    (hpB : (extractQuadProg 6 13 2 8 35 36 32 33 34).exec inp
      (((((((((st.setReg 13 (tcBank M id 2)).setReg 14 (tcBank M id 3)).setReg 15
        (tcBank M (2 * id + 1) 1)).setReg 16 (tcBank M id 4)).setReg 17 (tcBank M id 5)).setReg
        18 (tcBank M id 6)).setReg 19 (tcBank M (2 * id) 0)).setReg 35 0).setReg 36 h) =
        (st1, sB, mB))
    (hpC : (extractQuadProg 6 14 2 8 35 36 32 33 34).exec inp ((st1.setReg 35 h).setReg 36 0) =
      (st2, sC, mC))
    (hpA : (extractQuadProg 6 18 2 8 35 36 32 33 34).exec inp ((st2.setReg 35 0).setReg 36 0) =
      (st3, sA, mA)) :
    (∀ r < 20, st1.regs r =
      (((((((st.setReg 13 (tcBank M id 2)).setReg 14 (tcBank M id 3)).setReg 15
        (tcBank M (2 * id + 1) 1)).setReg 16 (tcBank M id 4)).setReg 17 (tcBank M id 5)).setReg
        18 (tcBank M id 6)).setReg 19 (tcBank M (2 * id) 0)).regs r) ∧
    (∀ r < 20, st3.regs r =
      (((((((st.setReg 13 (tcBank M id 2)).setReg 14 (tcBank M id 3)).setReg 15
        (tcBank M (2 * id + 1) 1)).setReg 16 (tcBank M id 4)).setReg 17 (tcBank M id 5)).setReg
        18 (tcBank M id 6)).setReg 19 (tcBank M (2 * id) 0)).regs r) ∧
    (∀ b, b ≠ tcBank M id 2 → b ≠ tcBank M id 3 → b ≠ tcBank M id 6 →
      ∀ a, st3.mem b a = st.mem b a) ∧
    MatEq st3 (tcBank M id 2) (quadB R) ∧
    MatEq st3 (tcBank M id 3) (quadC R) ∧
    MatEq st3 (tcBank M id 6) (quadA R) ∧
    sB ≤ 16 * h * h + 4 * h + 2 ∧ sC ≤ 16 * h * h + 4 * h + 2 ∧
    sA ≤ 16 * h * h + 4 * h + 2 ∧
    mB ≤ max (max (tcBank M id 0) (tcBank M id 2))
      (max (2 * h * (2 * h) + 1) (max (2 * h) (max h 2))) ∧
    mC ≤ max (max (tcBank M id 0) (tcBank M id 3))
      (max (2 * h * (2 * h) + 1) (max (2 * h) (max h 2))) ∧
    mA ≤ max (max (tcBank M id 0) (tcBank M id 6))
      (max (2 * h * (2 * h) + 1) (max (2 * h) (max h 2))) := by
  set inB := tcBank M id 0; set bB := tcBank M id 2
  set cB := tcBank M id 3; set aB := tcBank M id 6
  set st0 := ((((((st.setReg 13 bB).setReg 14 cB).setReg 15 (tcBank M (2 * id + 1) 1)).setReg
    16 (tcBank M id 4)).setReg 17 (tcBank M id 5)).setReg 18 aB).setReg 19 (tcBank M (2 * id) 0)
  set st0B := (st0.setReg 35 0).setReg 36 h
  have hExB := extractQuadProg_spec 6 13 2 8 35 36 32 33 34 (by decide) inp st0B
    inB bB (2 * h) h 0 h
    (by simp [st0B, st0, hr6, inB]) (by simp [st0B, st0]) (by simp [st0B, st0, hr2])
    (by simp [st0B, st0, hr8]) (by simp [st0B]) (by simp [st0B])
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))) (by omega) (by omega)
    (fun a ha ↦ by simpa [st0B, st0, inB] using matEq_le_one hInEq a ha)
  rw [hpB] at hExB; dsimp only at hExB
  rcases hExB with ⟨h1_reg, h1_oth, _, h1_val, hsB, hmB⟩
  have h1_lt20 : ∀ r < 20, st1.regs r = st0.regs r := fun r hr ↦
    (h1_reg r (by omega) (by omega) (by omega)).trans (by
      simp [st0B, RAMState.setReg_regs_ne _ (by omega : r ≠ 36),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 35)])
  set st1C := (st1.setReg 35 h).setReg 36 0
  have hExC := extractQuadProg_spec 6 14 2 8 35 36 32 33 34 (by decide) inp st1C
    inB cB (2 * h) h h 0
    (by simp [st1C, h1_lt20 6 (by omega), st0, hr6, inB])
    (by simp [st1C, h1_lt20 14 (by omega), st0])
    (by simp [st1C, h1_lt20 2 (by omega), st0, hr2])
    (by simp [st1C, h1_lt20 8 (by omega), st0, hr8])
    (by simp [st1C]) (by simp [st1C])
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))) (by omega) (by omega)
    (fun a ha ↦ by
      simp only [st1C, RAMState.setReg_mem]
      rw [h1_oth inB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
      simpa [st0B, st0, inB] using matEq_le_one hInEq a ha)
  rw [hpC] at hExC; dsimp only at hExC
  rcases hExC with ⟨h2_reg, h2_oth, _, h2_val, hsC, hmC⟩
  have h2_lt20 : ∀ r < 20, st2.regs r = st0.regs r := fun r hr ↦
    (h2_reg r (by omega) (by omega) (by omega)).trans (by
      simp [st1C, RAMState.setReg_regs_ne _ (by omega : r ≠ 36),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 35), h1_lt20 r hr])
  set st2A := (st2.setReg 35 0).setReg 36 0
  have hExA := extractQuadProg_spec 6 18 2 8 35 36 32 33 34 (by decide) inp st2A
    inB aB (2 * h) h 0 0
    (by simp [st2A, h2_lt20 6 (by omega), st0, hr6, inB])
    (by simp [st2A, h2_lt20 18 (by omega), st0])
    (by simp [st2A, h2_lt20 2 (by omega), st0, hr2])
    (by simp [st2A, h2_lt20 8 (by omega), st0, hr8])
    (by simp [st2A]) (by simp [st2A])
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))) (by omega) (by omega)
    (fun a ha ↦ by
      simp only [st2A, RAMState.setReg_mem]
      rw [h2_oth inB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
        show st1C.mem inB a = st1.mem inB a from rfl,
        h1_oth inB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
      simpa [st0B, st0, inB] using matEq_le_one hInEq a ha)
  rw [hpA] at hExA; dsimp only at hExA
  rcases hExA with ⟨h3_reg, h3_oth, _, h3_val, hsA, hmA⟩
  have h3_lt20 : ∀ r < 20, st3.regs r = st0.regs r := fun r hr ↦
    (h3_reg r (by omega) (by omega) (by omega)).trans (by
      simp [st2A, RAMState.setReg_regs_ne _ (by omega : r ≠ 36),
        RAMState.setReg_regs_ne _ (by omega : r ≠ 35), h2_lt20 r hr])
  refine ⟨h1_lt20, h3_lt20,
    fun b h1 h2 h3 a ↦ by
      rw [h3_oth b h3, show st2A.mem b a = st2.mem b a from rfl,
        h2_oth b h2, show st1C.mem b a = st1.mem b a from rfl, h1_oth b h1]; rfl,
    ?_, ?_, ?_, hsB, hsC, hsA, hmB, hmC, hmA⟩
  · intro i j
    rw [h3_oth bB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      show st2A.mem bB _ = st2.mem bB _ from rfl,
      h2_oth bB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      show st1C.mem bB _ = st1.mem bB _ from rfl, h1_val i.val i.isLt j.val j.isLt]
    change st.mem (tcBank M id 0) ((0 + i.val) * (2 * h) + (h + j.val)) =
      if quadB R i j then 1 else 0
    rw [Nat.zero_add]; exact hInEq ⟨i.val, by omega⟩ ⟨h + j.val, by omega⟩
  · intro i j
    rw [h3_oth cB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      show st2A.mem cB _ = st2.mem cB _ from rfl, h2_val i.val i.isLt j.val j.isLt,
      show st1C.mem inB _ = st1.mem inB _ from rfl,
      h1_oth inB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
    change st.mem (tcBank M id 0) ((h + i.val) * (2 * h) + (0 + j.val)) =
      if quadC R i j then 1 else 0
    rw [Nat.zero_add]; exact hInEq ⟨h + i.val, by omega⟩ ⟨j.val, by omega⟩
  · intro i j
    rw [h3_val i.val i.isLt j.val j.isLt, show st2A.mem inB _ = st2.mem inB _ from rfl,
      h2_oth inB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      show st1C.mem inB _ = st1.mem inB _ from rfl,
      h1_oth inB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
    change st.mem (tcBank M id 0) ((0 + i.val) * (2 * h) + (0 + j.val)) =
      if quadA R i j then 1 else 0
    rw [Nat.zero_add, Nat.zero_add]; exact hInEq ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

private theorem tcPhase1_bmmAndOr (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (inp : RAMInput) (st st3 st4 st5 st6 : RAMState) (id h sM1 mM1 sM2 mM2 sOr mOr : ℕ)
    (R : Fin (2 * h) → Fin (2 * h) → Bool) (Dstar : Fin h → Fin h → Bool) (hid : 1 ≤ id)
    (hr5 : st.regs 5 = tcBaseOff M + 16 * id) (hr8 : st.regs 8 = h) (hr9 : st.regs 9 = h * h)
    (h3_lt20 : ∀ r < 20, st3.regs r =
      (((((((st.setReg 13 (tcBank M id 2)).setReg 14 (tcBank M id 3)).setReg 15
        (tcBank M (2 * id + 1) 1)).setReg 16 (tcBank M id 4)).setReg 17 (tcBank M id 5)).setReg
        18 (tcBank M id 6)).setReg 19 (tcBank M (2 * id) 0)).regs r)
    (h3_B : MatEq st3 (tcBank M id 2) (quadB R)) (h3_C : MatEq st3 (tcBank M id 3) (quadC R))
    (h3_A : MatEq st3 (tcBank M id 6) (quadA R))
    (h3_Ds : MatEq st3 (tcBank M (2 * id + 1) 1) Dstar) (h3_clean : ScratchClean st3)
    (h3_Sl10 : ∀ b a, st3.mem (Nat.pair (tcSlice M id 10) b) a = 0)
    (h3_Sl11 : ∀ b a, st3.mem (Nat.pair (tcSlice M id 11) b) a = 0)
    (hpM1 : (callBMMProg M 8 9 13 15 16 5 10).exec inp st3 = (st4, sM1, mM1))
    (hpM2 : (callBMMProg M 8 9 16 14 17 5 11).exec inp st4 = (st5, sM2, mM2))
    (hpOr : (orMatProg 18 17 19 9 32 33 34).exec inp st5 = (st6, sOr, mOr)) :
    (∀ r < 20, st6.regs r =
      (((((((st.setReg 13 (tcBank M id 2)).setReg 14 (tcBank M id 3)).setReg 15
        (tcBank M (2 * id + 1) 1)).setReg 16 (tcBank M id 4)).setReg 17 (tcBank M id 5)).setReg
        18 (tcBank M id 6)).setReg 19 (tcBank M (2 * id) 0)).regs r) ∧
    (∀ b, b ≠ 13 → b ≠ 20 → b ≠ 21 → b ≠ tcBank M id 4 → b ≠ tcBank M id 5 →
      b ≠ tcBank M (2 * id) 0 → (∀ b', b ≠ Nat.pair (tcSlice M id 10) b') →
      (∀ b', b ≠ Nat.pair (tcSlice M id 11) b') → ∀ a, st6.mem b a = st3.mem b a) ∧
    MatEq st6 (tcBank M id 3) (quadC R) ∧ MatEq st6 (tcBank M id 4) (boolMatMul (quadB R) Dstar) ∧
    MatEq st6 (tcBank M (2 * id) 0)
      (boolMatOr (quadA R) (boolMatMul (boolMatMul (quadB R) Dstar) (quadC R))) ∧
    ScratchClean st6 ∧
    M.time (encodeBMM { n := h, A := quadB R, B := Dstar }) ≤ sM1 + 1 ∧
    M.time (encodeBMM { n := h, A := boolMatMul (quadB R) Dstar, B := quadC R }) ≤ sM2 + 1 ∧
    sM1 ≤ 3 * M.time (encodeBMM { n := h, A := quadB R, B := Dstar }) +
      37 * (h * h) + M.prog.regBound + 35 ∧
    sM2 ≤ 3 * M.time (encodeBMM { n := h, A := boolMatMul (quadB R) Dstar, B := quadC R }) +
      37 * (h * h) + M.prog.regBound + 35 ∧
    sOr ≤ 12 * (h * h) + 2 ∧
    mM1 ≤ max (max (tcBank M id 2) (max (tcBank M (2 * id + 1) 1) (tcBank M id 4)))
      (max (Nat.pair (tcSlice M id 10) (M.outBank 0) + 1)
        ((max (max (tcSlice M id 10)
          (M.maxWord (encodeBMM { n := h, A := quadB R, B := Dstar })))
          ((encodeBMM { n := h, A := quadB R, B := Dstar }).baseBound + 1) + 2) ^ 2)) ∧
    mM2 ≤ max (max (tcBank M id 4) (max (tcBank M id 3) (tcBank M id 5)))
      (max (Nat.pair (tcSlice M id 11) (M.outBank 0) + 1)
        ((max (max (tcSlice M id 11)
          (M.maxWord (encodeBMM { n := h, A := boolMatMul (quadB R) Dstar, B := quadC R })))
          ((encodeBMM { n := h, A := boolMatMul (quadB R) Dstar, B := quadC R }).baseBound + 1) +
          2) ^ 2)) ∧
    mOr ≤ max (max (tcBank M id 6) (max (tcBank M id 5) (tcBank M (2 * id) 0)))
      (max (h * h) 2) := by
  set P1 := boolMatMul (quadB R) Dstar
  set P2 := boolMatMul P1 (quadC R)
  set S_mat := boolMatOr (quadA R) P2
  set bB := tcBank M id 2; set cB := tcBank M id 3; set dsB := tcBank M (2 * id + 1) 1
  set p1B := tcBank M id 4; set p2B := tcBank M id 5; set aB := tcBank M id 6
  set inBL := tcBank M (2 * id) 0
  set st0 := ((((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).setReg
    17 p2B).setReg 18 aB).setReg 19 inBL
  set base := tcBaseOff M + 16 * id
  have hB1 := callBMMProg_spec M hM 8 9 13 15 16 5 10 (by omega) inp st3 h (quadB R) Dstar
    bB dsB p1B base
    (by rw [h3_lt20 8 (by omega)]; simp [st0, hr8])
    (by rw [h3_lt20 9 (by omega)]; simp [st0, hr9])
    (by rw [h3_lt20 13 (by omega)]; simp [st0])
    (by rw [h3_lt20 15 (by omega)]; simp [st0])
    (by rw [h3_lt20 16 (by omega)]; simp [st0])
    (by rw [h3_lt20 5 (by omega)]; simp [st0, hr5])
    (by dsimp [base, tcBaseOff]; omega) h3_B h3_Ds
    (tcBank_ge_100 M id 2) (tcBank_ge_100 M (2 * id + 1) 1) (tcBank_ge_100 M id 4)
    (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
    h3_Sl10 h3_clean.1 h3_clean.2.1 h3_clean.2.2.1 h3_clean.2.2.2
  rw [hpM1] at hB1; dsimp only at hB1
  rcases hB1 with ⟨h4_lt20, h4_oth, h4_c13, h4_c20, h4_c21, _, h4_P1, hM1_ge, hsM1, hmM1⟩
  have h4_lt20' : ∀ r < 20, st4.regs r = st0.regs r :=
    fun r hr ↦ (h4_lt20 r hr).trans (h3_lt20 r hr)
  have h4_C : MatEq st4 cB (quadC R) := fun i j ↦ by
    rw [h4_oth cB (by have := tcBank_ge_100 M id 3; omega) (by have := tcBank_ge_100 M id 3; omega)
      (by have := tcBank_ge_100 M id 3; omega)
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
      (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
    exact h3_C i j
  have hB2 := callBMMProg_spec M hM 8 9 16 14 17 5 11 (by omega) inp st4 h P1 (quadC R)
    p1B cB p2B base
    (by rw [h4_lt20' 8 (by omega)]; simp [st0, hr8])
    (by rw [h4_lt20' 9 (by omega)]; simp [st0, hr9])
    (by rw [h4_lt20' 16 (by omega)]; simp [st0])
    (by rw [h4_lt20' 14 (by omega)]; simp [st0])
    (by rw [h4_lt20' 17 (by omega)]; simp [st0])
    (by rw [h4_lt20' 5 (by omega)]; simp [st0, hr5])
    (by dsimp [base, tcBaseOff]; omega) h4_P1 h4_C
    (tcBank_ge_100 M id 4) (tcBank_ge_100 M id 3) (tcBank_ge_100 M id 5)
    (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
    (fun b a ↦ by
      have hge := tcPair_ge_100 M id 11 b
      change st4.mem (Nat.pair (tcSlice M id 11) b) a = 0
      rw [h4_oth _ (by omega) (by omega) (by omega)
        (Ne.symm (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))))
        (fun b' heq ↦ by
          have := (tcSlice_inj (M := M) (by omega) (by omega) (Nat.pair_eq_pair.mp heq).1).2
          omega)]
      exact h3_Sl11 b a)
    h4_c13 h4_c20 h4_c21
    (fun a ↦ by
      rw [h4_oth 22 (by omega) (by omega) (by omega) (by have := tcBank_ge_100 M id 4; omega)
        (fun b' ↦ by have := tcPair_ge_100 M id 10 b'; dsimp only [base, tcSlice] at this ⊢; omega)]
      exact h3_clean.2.2.2 a)
  rw [hpM2] at hB2; dsimp only at hB2
  rcases hB2 with ⟨h5_lt20, h5_oth, h5_c13, h5_c20, h5_c21, _, h5_P2, hM2_ge, hsM2, hmM2⟩
  have h5_lt20' : ∀ r < 20, st5.regs r = st0.regs r :=
    fun r hr ↦ (h5_lt20 r hr).trans (h4_lt20' r hr)
  have h5_A : MatEq st5 aB (quadA R) := fun i j ↦ by
    rw [h5_oth aB (by have := tcBank_ge_100 M id 6; omega) (by have := tcBank_ge_100 M id 6; omega)
      (by have := tcBank_ge_100 M id 6; omega)
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
      (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))),
      h4_oth aB (by have := tcBank_ge_100 M id 6; omega) (by have := tcBank_ge_100 M id 6; omega)
        (by have := tcBank_ge_100 M id 6; omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
    exact h3_A i j
  have hOr := orMatProg_spec 18 17 19 9 32 33 34 (by decide) inp st5 aB p2B inBL (h * h)
    (by rw [h5_lt20' 18 (by omega)]; simp [st0])
    (by rw [h5_lt20' 17 (by omega)]; simp [st0])
    (by rw [h5_lt20' 19 (by omega)]; simp [st0])
    (by rw [h5_lt20' 9 (by omega)]; simp [st0, hr9])
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
    (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
    (matEq_le_one h5_A) (matEq_le_one h5_P2)
  rw [hpOr] at hOr; dsimp only at hOr
  rcases hOr with ⟨h6_reg, h6_oth, _, h6_val, hsOr, hmOr⟩
  have h6_lt20 : ∀ r < 20, st6.regs r = st0.regs r := fun r hr ↦
    (h6_reg r (by omega) (by omega) (by omega)).trans (h5_lt20' r hr)
  have h6_oth3 : ∀ b, b ≠ 13 → b ≠ 20 → b ≠ 21 → b ≠ p1B → b ≠ p2B → b ≠ inBL →
      (∀ b', b ≠ Nat.pair (tcSlice M id 10) b') →
      (∀ b', b ≠ Nat.pair (tcSlice M id 11) b') → ∀ a, st6.mem b a = st3.mem b a :=
    fun b h13 h20 h21 hp1 hp2 hinL hsl10 hsl11 a ↦ by
      rw [h6_oth b hinL, h5_oth b h13 h20 h21 hp2 hsl11, h4_oth b h13 h20 h21 hp1 hsl10]
  refine ⟨h6_lt20, h6_oth3, ?_, ?_, ?_, ?_, hM1_ge, hM2_ge, hsM1, hsM2, hsOr, hmM1, hmM2, hmOr⟩
  · intro i j
    rw [h6_oth cB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega))),
      h5_oth cB (by have := tcBank_ge_100 M id 3; omega) (by have := tcBank_ge_100 M id 3; omega)
        (by have := tcBank_ge_100 M id 3; omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
    exact h4_C i j
  · intro i j
    rw [h6_oth p1B (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega))),
      h5_oth p1B (by have := tcBank_ge_100 M id 4; omega) (by have := tcBank_ge_100 M id 4; omega)
        (by have := tcBank_ge_100 M id 4; omega)
        (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))
        (fun b' ↦ tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))]
    exact h4_P1 i j
  · intro i j
    have hij : i.val * h + j.val < h * h := by
      calc i.val * h + j.val < i.val * h + h := by omega
        _ = (i.val + 1) * h := by ring
        _ ≤ h * h := Nat.mul_le_mul_right h i.isLt
    rw [h6_val _ hij, h5_A i j, h5_P2 i j]
    dsimp only [S_mat, boolMatOr_eq, P2]
    by_cases hA : quadA R i j = true <;> by_cases hP : boolMatMul P1 (quadC R) i j = true <;>
      simp [hA, hP]
  · refine ⟨fun a ha ↦ by
        rw [h6_oth 13 (by have := tcBank_ge_100 M (2 * id) 0; omega)]; exact h5_c13 a ha,
      fun a ↦ by rw [h6_oth 20 (by have := tcBank_ge_100 M (2 * id) 0; omega)]; exact h5_c20 a,
      fun a ↦ by rw [h6_oth 21 (by have := tcBank_ge_100 M (2 * id) 0; omega)]; exact h5_c21 a,
      fun a ↦ by
        rw [h6_oth3 22 (by omega) (by omega) (by omega)
          (by have := tcBank_ge_100 M id 4; omega) (by have := tcBank_ge_100 M id 5; omega)
          (by have := tcBank_ge_100 M (2 * id) 0; omega)
          (fun b' ↦ by have := tcPair_ge_100 M id 10 b'; omega)
          (fun b' ↦ by have := tcPair_ge_100 M id 11 b'; omega)]
        exact h3_clean.2.2.2 a⟩

/-- Specification of `tcPhase1Prog M`: extracts `B, C, A`, computes `P1 = B D^*`, `P2 = P1 C`,
`S = A ∨ P2` into `inBank (2*id)`, sets `phase[top] := 2`, and pushes `(2*id, h, 0)`. -/
theorem tcPhase1Prog_spec (M : WordRAM) (hM : M.Computes encodeBMM IsBMMOutput)
    (T : ℕ → ℕ) (hT : BMMTimeBound M T) (inp : RAMInput) (st : RAMState)
    (id sp h maxId maxSp maxM : ℕ)
    (R : Fin (2 * h) → Fin (2 * h) → Bool) (Dstar : Fin h → Fin h → Bool)
    (hid : 1 ≤ id) (hsp : 1 ≤ sp) (hid_le : 2 * id + 1 ≤ maxId) (hsp_le : sp + 1 ≤ maxSp)
    (hm_le : 2 * h ≤ maxM)
    (hr0 : st.regs 0 = sp - 1) (hr1 : st.regs 1 = id) (hr2 : st.regs 2 = 2 * h)
    (hr4 : st.regs 4 = sp) (hr5 : st.regs 5 = tcBaseOff M + 16 * id)
    (hr6 : st.regs 6 = tcBank M id 0) (hr8 : st.regs 8 = h) (hr9 : st.regs 9 = h * h)
    (hr11 : st.regs 11 = tcBaseOff M + 16 * (2 * id + 1))
    (hr12 : st.regs 12 = tcBaseOff M + 16 * (2 * id))
    (hInEq : MatEq st (tcBank M id 0) R) (hDsEq : MatEq st (tcBank M (2 * id + 1) 1) Dstar)
    (hClean : ScratchClean st)
    (hSl10 : ∀ b a, st.mem (Nat.pair (tcSlice M id 10) b) a = 0)
    (hSl11 : ∀ b a, st.mem (Nat.pair (tcSlice M id 11) b) a = 0) :
    let maxSl := tcSlice M maxId 15
    let P1 := boolMatMul (quadB R) Dstar
    let P2 := boolMatMul P1 (quadC R)
    let S_mat := boolMatOr (quadA R) P2
    let (st', s, m) := (tcPhase1Prog M).exec inp st
    st'.regs 4 = sp + 1 ∧ st'.mem 10 sp = 2 * id ∧ st'.mem 11 sp = h ∧
    st'.mem 12 sp = 0 ∧ st'.mem 12 (sp - 1) = 2 ∧
    (∀ t < sp, st'.mem 10 t = st.mem 10 t ∧ st'.mem 11 t = st.mem 11 t) ∧
    (∀ t < sp - 1, st'.mem 12 t = st.mem 12 t) ∧
    (∀ b, b ≠ 10 → b ≠ 11 → b ≠ 12 → b ≠ 13 → b ≠ 20 → b ≠ 21 →
      b ≠ tcBank M id 2 → b ≠ tcBank M id 3 → b ≠ tcBank M id 4 → b ≠ tcBank M id 5 →
      b ≠ tcBank M id 6 → b ≠ tcBank M (2 * id) 0 →
      (∀ b', b ≠ Nat.pair (tcSlice M id 10) b') →
      (∀ b', b ≠ Nat.pair (tcSlice M id 11) b') → ∀ a, st'.mem b a = st.mem b a) ∧
    MatEq st' (tcBank M id 3) (quadC R) ∧ MatEq st' (tcBank M id 4) P1 ∧
    MatEq st' (tcBank M (2 * id) 0) S_mat ∧ ScratchClean st' ∧
    s ≤ 6 * T h + 135 * (h * h) + 12 * h + 2 * M.prog.regBound + 150 ∧
    m ≤ tcWordBound M maxM maxSl maxSp (s + 1) := by
  intro maxSl P1 P2 S_mat
  set bB := tcBank M id 2; set cB := tcBank M id 3; set dsB := tcBank M (2 * id + 1) 1
  set p1B := tcBank M id 4; set p2B := tcBank M id 5; set aB := tcBank M id 6
  set inBL := tcBank M (2 * id) 0
  have hb2 : 100 ≤ bB := tcBank_ge_100 M id 2; have hb3 : 100 ≤ cB := tcBank_ge_100 M id 3
  have hb4 : 100 ≤ p1B := tcBank_ge_100 M id 4; have hb5 : 100 ≤ p2B := tcBank_ge_100 M id 5
  have hb6 : 100 ≤ aB := tcBank_ge_100 M id 6; have hinL : 100 ≤ inBL := tcBank_ge_100 M (2 * id) 0
  rcases hpB : (extractQuadProg 6 13 2 8 35 36 32 33 34).exec inp
    (((((((((st.setReg 13 bB).setReg 14 cB).setReg 15 dsB).setReg 16 p1B).setReg
      17 p2B).setReg 18 aB).setReg 19 inBL).setReg 35 0).setReg 36 h) with ⟨st1, sB, mB⟩
  rcases hpC : (extractQuadProg 6 14 2 8 35 36 32 33 34).exec inp
    ((st1.setReg 35 h).setReg 36 0) with ⟨st2, sC, mC⟩
  rcases hpA : (extractQuadProg 6 18 2 8 35 36 32 33 34).exec inp
    ((st2.setReg 35 0).setReg 36 0) with ⟨st3, sA, mA⟩
  have hEX := tcPhase1_extractBCA M inp st st1 st2 st3 id h sB mB sC mC sA mA R hr2 hr6 hr8 hInEq
    hpB hpC hpA
  have h1_lt20 := hEX.1; have h3_lt20 := hEX.2.1; have h3_oth3 := hEX.2.2.1
  have h3_B := hEX.2.2.2.1; have h3_C := hEX.2.2.2.2.1; have h3_A := hEX.2.2.2.2.2.1
  have hsB := hEX.2.2.2.2.2.2.1; have hsC := hEX.2.2.2.2.2.2.2.1
  have hsA := hEX.2.2.2.2.2.2.2.2.1; have hmB := hEX.2.2.2.2.2.2.2.2.2.1
  have hmC := hEX.2.2.2.2.2.2.2.2.2.2.1; have hmA := hEX.2.2.2.2.2.2.2.2.2.2.2
  have h3_lt100 : ∀ b < 100, ∀ a, st3.mem b a = st.mem b a := fun b hb a ↦
    h3_oth3 b (by omega) (by omega) (by omega) a
  have h3_Ds : MatEq st3 dsB Dstar := fun i j ↦ by
    rw [h3_oth3 dsB (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))
      (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inl (by omega)))]; exact hDsEq i j
  have h3_clean : ScratchClean st3 :=
    ⟨fun a ha ↦ (h3_lt100 13 (by omega) a).trans (hClean.1 a ha),
      fun a ↦ (h3_lt100 20 (by omega) a).trans (hClean.2.1 a),
      fun a ↦ (h3_lt100 21 (by omega) a).trans (hClean.2.2.1 a),
      fun a ↦ (h3_lt100 22 (by omega) a).trans (hClean.2.2.2 a)⟩
  have h3_Sl : ∀ sl, 10 ≤ sl → sl ≤ 11 → ∀ b a,
      st3.mem (Nat.pair (tcSlice M id sl) b) a = st.mem (Nat.pair (tcSlice M id sl) b) a :=
    fun sl h10 h11 b a ↦ h3_oth3 _
      (Ne.symm (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))))
      (Ne.symm (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega))))
      (Ne.symm (tcBank_ne_of_ne_slice (by omega) (by omega) (Or.inr (by omega)))) a
  have h3_Sl10 := fun b a ↦ (h3_Sl 10 (by omega) (by omega) b a).trans (hSl10 b a)
  have h3_Sl11 := fun b a ↦ (h3_Sl 11 (by omega) (by omega) b a).trans (hSl11 b a)
  rcases hpM1 : (callBMMProg M 8 9 13 15 16 5 10).exec inp st3 with ⟨st4, sM1, mM1⟩
  rcases hpM2 : (callBMMProg M 8 9 16 14 17 5 11).exec inp st4 with ⟨st5, sM2, mM2⟩
  rcases hpOr : (orMatProg 18 17 19 9 32 33 34).exec inp st5 with ⟨st6, sOr, mOr⟩
  have hBO := tcPhase1_bmmAndOr M hM inp st st3 st4 st5 st6 id h sM1 mM1 sM2 mM2 sOr mOr R Dstar
    hid hr5 hr8 hr9 h3_lt20 h3_B h3_C h3_A h3_Ds h3_clean h3_Sl10 h3_Sl11 hpM1 hpM2 hpOr
  have h6_lt20 := hBO.1; have h6_oth3 := hBO.2.1; have h6_C := hBO.2.2.1
  have h6_P1 := hBO.2.2.2.1; have h6_S := hBO.2.2.2.2.1; have h6_clean := hBO.2.2.2.2.2.1
  have hM1_ge := hBO.2.2.2.2.2.2.1; have hM2_ge := hBO.2.2.2.2.2.2.2.1
  have hsM1 := hBO.2.2.2.2.2.2.2.2.1; have hsM2 := hBO.2.2.2.2.2.2.2.2.2.1
  have hsOr := hBO.2.2.2.2.2.2.2.2.2.2.1; have hmM1 := hBO.2.2.2.2.2.2.2.2.2.2.2.1
  have hmM2 := hBO.2.2.2.2.2.2.2.2.2.2.2.2.1; have hmOr := hBO.2.2.2.2.2.2.2.2.2.2.2.2.2
  set sTot := 55 + sB + sC + sA + sM1 + sM2 + sOr
  have hT1 : M.time (encodeBMM { n := h, A := quadB R, B := Dstar }) ≤ T h := hT _
  have hT2 : M.time (encodeBMM { n := h, A := P1, B := quadC R }) ≤ T h := hT _
  have hs_bd : sTot ≤ 6 * T h + 135 * (h * h) + 12 * h + 2 * M.prog.regBound + 150 := by
    have h16 : 16 * h * h = 16 * (h * h) := by ring
    dsimp only [sTot, P1] at hT2 ⊢; clear * - hsB hsC hsA hsM1 hsM2 hsOr hT1 hT2 h16; omega
  have hM1_tot : M.time (encodeBMM { n := h, A := quadB R, B := Dstar }) ≤ sTot + 1 := by
    dsimp only [sTot]; clear * - hM1_ge; omega
  have hM2_tot : M.time (encodeBMM { n := h, A := P1, B := quadC R }) ≤ sTot + 1 := by
    dsimp only [sTot, P1]; clear * - hM2_ge; omega
  have hwb := tcPhase1Prog_wordBound M hM inp st id sp h maxId maxSp maxM sTot R Dstar P1
    hid hsp hid_le hsp_le hm_le hr5 hr11 hr12 mB mC mA mM1 mM2 mOr
    hM1_tot hM2_tot hmB hmC hmA hmM1 hmM2 hmOr
  set stF := ((((st6.setMem 12 (sp - 1) 2).setMem 10 sp (2 * id)).setMem 11 sp h).setMem
    12 sp 0).setReg 4 (sp + 1)
  have hstF_oth : ∀ b, b ≠ 10 → b ≠ 11 → b ≠ 12 → ∀ a, stF.mem b a = st6.mem b a :=
    fun b h10 h11 h12 a ↦ by
      simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq, h10, h11, h12, false_and, ↓reduceIte]
  have h6_mem_lt100 : ∀ b, b < 100 → b ≠ 13 → b ≠ 20 → b ≠ 21 →
      ∀ a, st6.mem b a = st.mem b a := fun b hb h13 h20 h21 a ↦ by
    rw [h6_oth3 b h13 h20 h21 (by omega) (by omega) (by omega)
        (fun b' ↦ by have := tcPair_ge_100 M id 10 b'; omega)
        (fun b' ↦ by have := tcPair_ge_100 M id 11 b'; omega), h3_lt100 b hb]
  have hsp_ne : sp - 1 ≠ sp := by clear * - hsp; omega
  have hlt100_ne : ∀ b, 100 ≤ b → b ≠ 10 ∧ b ≠ 11 ∧ b ≠ 12 := fun _ h ↦ by omega
  have hcB_ne := hlt100_ne cB hb3; have hp1B_ne := hlt100_ne p1B hb4
  have hinBL_ne := hlt100_ne inBL hinL
  have hrun := tcPhase1Prog_exec_gen M inp st id sp h hr0 hr1 hr4 hr5 hr8 hr11 hr12
    _ _ _ _ _ _ st1 st2 st3 st4 st5 st6 sB mB sC mC sA mA sM1 mM1 sM2 mM2 sOr mOr
    h1_lt20 h6_lt20 hpB hpC hpA hpM1 hpM2 hpOr
  dsimp only at hrun; rw [tcPhase1Prog_eq, hrun]; dsimp only
  refine ⟨by simp only [RAMState.setReg_regs_self],
    by simp only [RAMState.setReg_mem, RAMState.setMem_eq, show (10 : ℕ) ≠ 12 by decide,
      show (10 : ℕ) ≠ 11 by decide, false_and, and_self, ↓reduceIte],
    by simp only [RAMState.setReg_mem, RAMState.setMem_eq, show (11 : ℕ) ≠ 12 by decide,
      false_and, and_self, ↓reduceIte],
    by simp only [RAMState.setReg_mem, RAMState.setMem_eq, and_self, ↓reduceIte],
    by simp only [RAMState.setReg_mem, RAMState.setMem_eq, hsp_ne, show (12 : ℕ) ≠ 11 by decide,
      show (12 : ℕ) ≠ 10 by decide, and_false, and_self, ↓reduceIte],
    fun t ht ↦ ⟨by
        simp only [RAMState.setReg_mem, RAMState.setMem_eq, show (10 : ℕ) ≠ 12 by decide,
          show (10 : ℕ) ≠ 11 by decide, Nat.ne_of_lt ht, false_and, and_false, ↓reduceIte]
        exact h6_mem_lt100 10 (by decide) (by decide) (by decide) (by decide) t, by
        simp only [RAMState.setReg_mem, RAMState.setMem_eq, show (11 : ℕ) ≠ 12 by decide,
          Nat.ne_of_lt ht, show (11 : ℕ) ≠ 10 by decide, false_and, and_false, ↓reduceIte]
        exact h6_mem_lt100 11 (by decide) (by decide) (by decide) (by decide) t⟩,
    fun t ht ↦ by
      simp only [RAMState.setReg_mem, RAMState.setMem_eq,
        Nat.ne_of_lt (lt_of_lt_of_le ht (Nat.sub_le sp 1)), show (12 : ℕ) ≠ 11 by decide,
        show (12 : ℕ) ≠ 10 by decide, Nat.ne_of_lt ht, and_false, ↓reduceIte]
      exact h6_mem_lt100 12 (by decide) (by decide) (by decide) (by decide) t,
    fun b h10 h11 h12 h13 h20 h21 hb hc hp1 hp2 ha hL hsl10 hsl11 a ↦ by
      rw [hstF_oth b h10 h11 h12, h6_oth3 b h13 h20 h21 hp1 hp2 hL hsl10 hsl11, h3_oth3 b hb hc ha],
    fun i j ↦ (hstF_oth cB hcB_ne.1 hcB_ne.2.1 hcB_ne.2.2 _).trans (h6_C i j),
    fun i j ↦ (hstF_oth p1B hp1B_ne.1 hp1B_ne.2.1 hp1B_ne.2.2 _).trans (h6_P1 i j),
    fun i j ↦ (hstF_oth inBL hinBL_ne.1 hinBL_ne.2.1 hinBL_ne.2.2 _).trans (h6_S i j),
    ⟨fun a ha ↦ (hstF_oth 13 (by decide) (by decide) (by decide) a).trans (h6_clean.1 a ha),
      fun a ↦ (hstF_oth 20 (by decide) (by decide) (by decide) a).trans (h6_clean.2.1 a),
      fun a ↦ (hstF_oth 21 (by decide) (by decide) (by decide) a).trans (h6_clean.2.2.1 a),
      fun a ↦ (hstF_oth 22 (by decide) (by decide) (by decide) a).trans (h6_clean.2.2.2 a)⟩,
    hs_bd, hwb⟩
end
end Papers.arxiv_2101_01945
