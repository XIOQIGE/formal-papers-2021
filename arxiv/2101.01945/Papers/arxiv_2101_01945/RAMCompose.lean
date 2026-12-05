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

public import Papers.arxiv_2101_01945.RAM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Subroutine Composition & Reduction Combinators

Reusable Word-RAM composition infrastructure built on `RAMProg.embedSub`:
- `nat_pair_ge_sq_left`: guarantees caller banks `< slice * slice` never collide with
  `Nat.pair slice b`.
- `RAMProg.resetRegs` and `RAMProg.exec_congr_regs_lt`: enables repeated calls to an embedded
  subroutine `M : WordRAM` in fresh zeroed memory slices `Nat.pair (sliceBase + k) _`.
- `WordRAM.composeReduce` and `WordRAM.composeReduce_spec`: packages any single-call many-one
  reduction (`prep` followed by embedded `M`) with exact output equality, additive step bound, and
  automatic `WordBounded` preservation.
-/

namespace Papers.arxiv_2101_01945

public section

theorem nat_pair_ge_sq_left (a b : ℕ) : a * a ≤ Nat.pair a b := by
  rw [Nat.pair]
  split_ifs with h
  · have : a * a ≤ b * b := Nat.mul_le_mul h.le h.le
    omega
  · omega

theorem nat_pair_ne_of_lt_sq {a b c : ℕ} (hc : c < a * a) : c ≠ Nat.pair a b := by
  have := nat_pair_ge_sq_left a b
  omega

theorem RAMExpr.eval_congr_regs_lt {e : RAMExpr} {inp : RAMInput} {r₁ r₂ : ℕ → ℕ}
    (h : ∀ r < e.regBound, r₁ r = r₂ r) :
    e.eval inp r₁ = e.eval inp r₂ ∧ e.maxVal inp r₁ = e.maxVal inp r₂ := by
  induction e with
  | lit n => exact ⟨rfl, rfl⟩
  | reg r =>
    have hr := h r (by simp)
    simp [hr]
  | inLen b => exact ⟨rfl, rfl⟩
  | binOp op e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ (fun r hr ↦ h r (lt_of_lt_of_le hr (by simp)))
    have h₂ := ih₂ (fun r hr ↦ h r (lt_of_lt_of_le hr (by simp)))
    simp [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem execFor_congr_regs_lt {rIdx B : ℕ}
    {run : RAMState → RAMState × ℕ × ℕ}
    (hrIdx : rIdx < B)
    (hbody : ∀ st₁ st₂,
      (∀ r < B, st₁.regs r = st₂.regs r) → st₁.mem = st₂.mem →
      (∀ r < B, (run st₁).1.regs r = (run st₂).1.regs r) ∧
      (run st₁).1.mem = (run st₂).1.mem ∧
      (run st₁).2 = (run st₂).2) :
    ∀ rem i st₁ st₂,
      (∀ r < B, st₁.regs r = st₂.regs r) → st₁.mem = st₂.mem →
      (∀ r < B, (RAMProg.execFor rIdx run rem i st₁).1.regs r =
        (RAMProg.execFor rIdx run rem i st₂).1.regs r) ∧
      (RAMProg.execFor rIdx run rem i st₁).1.mem =
        (RAMProg.execFor rIdx run rem i st₂).1.mem ∧
      (RAMProg.execFor rIdx run rem i st₁).2 =
        (RAMProg.execFor rIdx run rem i st₂).2
  | 0, _, _, _, hr, hm => ⟨hr, hm, rfl⟩
  | rem + 1, i, st₁, st₂, hr, hm => by
    have h1 := hbody (st₁.setReg rIdx i) (st₂.setReg rIdx i)
      (fun r hlt ↦ by
        by_cases heq : r = rIdx
        · subst heq; simp
        · simp [RAMState.setReg_regs_ne _ heq, hr r hlt])
      (by simp [hm])
    have h2 := execFor_congr_regs_lt hrIdx hbody rem (i + 1)
      (run (st₁.setReg rIdx i)).1 (run (st₂.setReg rIdx i)).1 h1.1 h1.2.1
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    refine ⟨h2.1, h2.2.1, ?_⟩
    have hp1 : (run (st₁.setReg rIdx i)).2.1 = (run (st₂.setReg rIdx i)).2.1 :=
      congrArg Prod.fst h1.2.2
    have hp2 : (run (st₁.setReg rIdx i)).2.2 = (run (st₂.setReg rIdx i)).2.2 :=
      congrArg Prod.snd h1.2.2
    have hq1 := congrArg Prod.fst h2.2.2
    have hq2 := congrArg Prod.snd h2.2.2
    exact Prod.ext (by dsimp only; rw [hp1, hq1]) (by dsimp only; rw [hp2, hq2])

private theorem execWhile_congr_regs_lt (cond : RAMExpr) (inp : RAMInput) {B : ℕ}
    {run : RAMState → RAMState × ℕ × ℕ}
    (hcond : cond.regBound ≤ B)
    (hbody : ∀ st₁ st₂,
      (∀ r < B, st₁.regs r = st₂.regs r) → st₁.mem = st₂.mem →
      (∀ r < B, (run st₁).1.regs r = (run st₂).1.regs r) ∧
      (run st₁).1.mem = (run st₂).1.mem ∧
      (run st₁).2 = (run st₂).2) :
    ∀ f st₁ st₂,
      (∀ r < B, st₁.regs r = st₂.regs r) → st₁.mem = st₂.mem →
      (∀ r < B, (RAMProg.execWhile cond inp run f st₁).1.regs r =
        (RAMProg.execWhile cond inp run f st₂).1.regs r) ∧
      (RAMProg.execWhile cond inp run f st₁).1.mem =
        (RAMProg.execWhile cond inp run f st₂).1.mem ∧
      (RAMProg.execWhile cond inp run f st₁).2 =
        (RAMProg.execWhile cond inp run f st₂).2
  | 0, _, _, hr, hm => ⟨hr, hm, rfl⟩
  | f + 1, st₁, st₂, hr, hm => by
    have hc := RAMExpr.eval_congr_regs_lt (e := cond) (inp := inp)
      (fun r hlt ↦ hr r (lt_of_lt_of_le hlt hcond))
    dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
    rw [hc.1, hc.2]
    split_ifs with h0
    · exact ⟨hr, hm, rfl⟩
    · have h1 := hbody st₁ st₂ hr hm
      have h2 := execWhile_congr_regs_lt cond inp hcond hbody f (run st₁).1 (run st₂).1 h1.1 h1.2.1
      refine ⟨h2.1, h2.2.1, ?_⟩
      have hp1 := congrArg Prod.fst h1.2.2
      have hp2 := congrArg Prod.snd h1.2.2
      have hq1 := congrArg Prod.fst h2.2.2
      have hq2 := congrArg Prod.snd h2.2.2
      exact Prod.ext (by dsimp only; rw [hp1, hq1]) (by dsimp only; rw [hp2, hq2])

/-- A program `p` depends only on registers `< B` (for any `p.regBound ≤ B`) and memory. -/
theorem RAMProg.exec_congr_regs_lt (p : RAMProg) (inp : RAMInput) {B : ℕ}
    (hB : p.regBound ≤ B) (st₁ st₂ : RAMState)
    (hr : ∀ r < B, st₁.regs r = st₂.regs r) (hm : st₁.mem = st₂.mem) :
    (∀ r < B, (p.exec inp st₁).1.regs r = (p.exec inp st₂).1.regs r) ∧
    (p.exec inp st₁).1.mem = (p.exec inp st₂).1.mem ∧
    (p.exec inp st₁).2 = (p.exec inp st₂).2 := by
  induction p generalizing st₁ st₂ with
  | skip => exact ⟨hr, hm, rfl⟩
  | assign r e =>
    have hrb : r < B ∧ e.regBound ≤ B := by simp at hB; omega
    have he := RAMExpr.eval_congr_regs_lt (e := e) (inp := inp)
      (fun k hk ↦ hr k (lt_of_lt_of_le hk hrb.2))
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [he.1, he.2]
    refine ⟨fun k hk ↦ ?_, by simp [hm], rfl⟩
    by_cases hkr : k = r
    · subst hkr; simp
    · simp [RAMState.setReg_regs_ne _ hkr, hr k hk]
  | readIn r b idx =>
    have hrb : r < B ∧ idx.regBound ≤ B := by simp at hB; omega
    have he := RAMExpr.eval_congr_regs_lt (e := idx) (inp := inp)
      (fun k hk ↦ hr k (lt_of_lt_of_le hk hrb.2))
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [he.1, he.2]
    refine ⟨fun k hk ↦ ?_, by simp [hm], rfl⟩
    by_cases hkr : k = r
    · subst hkr; simp
    · simp [RAMState.setReg_regs_ne _ hkr, hr k hk]
  | load r bank addr =>
    have hrb : r < B ∧ bank.regBound ≤ B ∧ addr.regBound ≤ B := by
      simp at hB; omega
    have hb := RAMExpr.eval_congr_regs_lt (e := bank) (inp := inp)
      (fun k hk ↦ hr k (lt_of_lt_of_le hk hrb.2.1))
    have ha := RAMExpr.eval_congr_regs_lt (e := addr) (inp := inp)
      (fun k hk ↦ hr k (lt_of_lt_of_le hk hrb.2.2))
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hb.1, hb.2, ha.1, ha.2, hm]
    refine ⟨fun k hk ↦ ?_, by simp, rfl⟩
    by_cases hkr : k = r
    · subst hkr; simp
    · simp [RAMState.setReg_regs_ne _ hkr, hr k hk]
  | store bank addr val =>
    have hrb : bank.regBound ≤ B ∧ addr.regBound ≤ B ∧ val.regBound ≤ B := by
      simp at hB; omega
    have hb := RAMExpr.eval_congr_regs_lt (e := bank) (inp := inp)
      (fun k hk ↦ hr k (lt_of_lt_of_le hk hrb.1))
    have ha := RAMExpr.eval_congr_regs_lt (e := addr) (inp := inp)
      (fun k hk ↦ hr k (lt_of_lt_of_le hk hrb.2.1))
    have hv := RAMExpr.eval_congr_regs_lt (e := val) (inp := inp)
      (fun k hk ↦ hr k (lt_of_lt_of_le hk hrb.2.2))
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hb.1, hb.2, ha.1, ha.2, hv.1, hv.2]
    refine ⟨hr, ?_, rfl⟩
    funext b0 a0; simp [RAMState.setMem_eq, hm]
  | seq p₁ p₂ ih₁ ih₂ =>
    have hrb : p₁.regBound ≤ B ∧ p₂.regBound ≤ B := by simp at hB; omega
    have h1 := ih₁ hrb.1 st₁ st₂ hr hm
    have h2 := ih₂ hrb.2 (p₁.exec inp st₁).1 (p₁.exec inp st₂).1 h1.1 h1.2.1
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    refine ⟨h2.1, h2.2.1, ?_⟩
    have hp1 := congrArg Prod.fst h1.2.2
    have hp2 := congrArg Prod.snd h1.2.2
    have hq1 := congrArg Prod.fst h2.2.2
    have hq2 := congrArg Prod.snd h2.2.2
    exact Prod.ext (by dsimp only; rw [hp1, hq1]) (by dsimp only; rw [hp2, hq2])
  | ite cond p₁ p₂ ih₁ ih₂ =>
    have hrb : cond.regBound ≤ B ∧ p₁.regBound ≤ B ∧ p₂.regBound ≤ B := by
      simp at hB; omega
    have hc := RAMExpr.eval_congr_regs_lt (e := cond) (inp := inp)
      (fun k hk ↦ hr k (lt_of_lt_of_le hk hrb.1))
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hc.1, hc.2]
    split_ifs with h0
    · have h1 := ih₁ hrb.2.1 st₁ st₂ hr hm
      refine ⟨h1.1, h1.2.1, ?_⟩
      exact Prod.ext (by dsimp only; rw [congrArg Prod.fst h1.2.2])
        (by dsimp only; rw [congrArg Prod.snd h1.2.2])
    · have h2 := ih₂ hrb.2.2 st₁ st₂ hr hm
      refine ⟨h2.1, h2.2.1, ?_⟩
      exact Prod.ext (by dsimp only; rw [congrArg Prod.fst h2.2.2])
        (by dsimp only; rw [congrArg Prod.snd h2.2.2])
  | forRange rIdx bound body ih =>
    have hrb : rIdx < B ∧ bound.regBound ≤ B ∧ body.regBound ≤ B := by
      simp at hB; omega
    have hb := RAMExpr.eval_congr_regs_lt (e := bound) (inp := inp)
      (fun k hk ↦ hr k (lt_of_lt_of_le hk hrb.2.1))
    have hf := execFor_congr_regs_lt hrb.1 (ih hrb.2.2) (bound.eval inp st₁.regs) 0 st₁ st₂ hr hm
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hb.1, hb.2]
    rw [← hb.1]
    refine ⟨hf.1, hf.2.1, ?_⟩
    exact Prod.ext (by dsimp only; rw [congrArg Prod.fst hf.2.2])
      (by dsimp only; rw [congrArg Prod.snd hf.2.2])
  | whileFuel fuel cond body ih =>
    have hrb : fuel.regBound ≤ B ∧ cond.regBound ≤ B ∧ body.regBound ≤ B := by
      simp at hB; omega
    have hf := RAMExpr.eval_congr_regs_lt (e := fuel) (inp := inp)
      (fun k hk ↦ hr k (lt_of_lt_of_le hk hrb.1))
    have hw := execWhile_congr_regs_lt cond inp hrb.2.1 (ih hrb.2.2) (fuel.eval inp st₁.regs) st₁
      st₂ hr hm
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hf.1, hf.2]
    rw [← hf.1]
    refine ⟨hw.1, hw.2.1, ?_⟩
    exact Prod.ext (by dsimp only; rw [congrArg Prod.fst hw.2.2])
      (by dsimp only; rw [congrArg Prod.snd hw.2.2])

/-- Unrolled constant-size program resetting registers `rOff .. rOff + k - 1` to `0`. -/
@[expose] def RAMProg.resetRegs (rOff : ℕ) : ℕ → RAMProg
  | 0 => .skip
  | k + 1 => .seq (resetRegs rOff k) (.assign (rOff + k) (.lit 0))

theorem RAMProg.resetRegs_spec (rOff k : ℕ) (inp : RAMInput) (st : RAMState) :
    let (st', s, m) := (RAMProg.resetRegs rOff k).exec inp st
    (∀ r < k, st'.regs (rOff + r) = 0) ∧
    (∀ r, (r < rOff ∨ rOff + k ≤ r) → st'.regs r = st.regs r) ∧
    st'.mem = st.mem ∧ s = k ∧ m = 0 := by
  induction k with
  | zero =>
    refine ⟨fun r hr ↦ by omega, fun _ _ ↦ rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases h : (RAMProg.resetRegs rOff k).exec inp st with ⟨st₁, s₁, m₁⟩
    rw [h] at ih; dsimp only at ih
    rcases ih with ⟨h0, hoth, hmem, hs, hm⟩
    dsimp [RAMProg.resetRegs, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [h]; dsimp only
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, by simp [hmem], by omega, by simp [hm]⟩
    · by_cases hlt : r < k
      · rw [RAMState.setReg_regs_ne _ (by omega : rOff + r ≠ rOff + k)]
        exact h0 r hlt
      · have hrk : r = k := by omega
        subst hrk; simp
    · rw [RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + k)]
      exact hoth r (by omega)

/-- Step lower bound for `exec_embedSub`: embedded execution never takes fewer steps than direct
execution (`s₁ ≤ s₂`). -/
theorem RAMProg.embedSub_steps_ge (p : RAMProg) (rOff rSlice : ℕ) (hrSlice : rSlice < rOff)
    (lenReg : ℕ → ℕ) (hlenReg : ∀ b, lenReg b < rOff)
    (inBankReg : ℕ → ℕ) (hinBankReg : ∀ b, inBankReg b < rOff)
    (inp₁ inp₂ : RAMInput) (st₁ st₂ : RAMState)
    (hregs : ∀ r, st₂.regs (rOff + r) = st₁.regs r)
    (hmem : ∀ b a, st₂.mem (Nat.pair (st₂.regs rSlice) b) a = st₁.mem b a)
    (hlen : ∀ b, st₂.regs (lenReg b) = inp₁.bankLen b)
    (hinData : ∀ b a, st₂.mem (st₂.regs (inBankReg b)) a = inp₁.read b a)
    (hdisj : ∀ b b', st₂.regs (inBankReg b) ≠ Nat.pair (st₂.regs rSlice) b')
    (hinBankBound : ∀ b, st₂.regs (inBankReg b) ≤ st₂.regs rSlice + inp₁.baseBound) :
    (p.exec inp₁ st₁).2.1 ≤
      ((p.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).exec inp₂ st₂).2.1 := by
  have hops : ∀ e : RAMExpr, e.ops ≤ ((e.shiftRegs rOff).redirectIn lenReg).ops := by
    intro e
    induction e with
    | lit _ => simp
    | reg _ => simp
    | inLen _ => simp
    | binOp _ e₁ e₂ ih₁ ih₂ =>
      simp only [
        RAMExpr.shiftRegs_binOp,
        RAMExpr.redirectIn_binOp,
        RAMExpr.ops_binOp]; omega
  suffices h : ∀ (q : RAMProg) (a₁ a₂ : RAMState),
      (∀ r, a₂.regs (rOff + r) = a₁.regs r) →
      (∀ r < rOff, a₂.regs r = st₂.regs r) →
      (∀ b a, a₂.mem (Nat.pair (st₂.regs rSlice) b) a = a₁.mem b a) →
      (∀ b a, (∀ b', b ≠ Nat.pair (st₂.regs rSlice) b') → a₂.mem b a = st₂.mem b a) →
      (q.exec inp₁ a₁).2.1 ≤
        ((q.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).exec inp₂ a₂).2.1 by
    exact h p st₁ st₂ hregs (fun _ _ ↦ rfl) hmem (fun _ _ _ ↦ rfl)
  intro q
  induction q with
  | skip => intro _ _ _ _ _ _; simp [RAMProg.embedSub_eq]
  | assign r e =>
    intro a₁ a₂ _ _ _ _
    simp only [RAMProg.embedSub_eq, RAMProg.shiftRegs_assign,
      RAMProg.sliceMem_assign,
      RAMProg.redirectIn_assign,
      RAMProg.exec_assign]
    have := hops e; omega
  | readIn r b idx =>
    intro a₁ a₂ _ _ _ _
    simp only [RAMProg.embedSub_eq,
      RAMProg.shiftRegs_readIn,
      RAMProg.sliceMem_readIn,
      RAMProg.redirectIn_readIn,
      RAMProg.exec_readIn,
      RAMProg.exec_load,
      RAMExpr.ops_reg]
    have := hops idx; omega
  | load r bank addr =>
    intro a₁ a₂ _ _ _ _
    simp only [RAMProg.embedSub_eq,
      RAMProg.shiftRegs_load,
      RAMProg.sliceMem_load,
      RAMProg.redirectIn_load,
      RAMProg.exec_load,
      RAMExpr.redirectIn_reg, RAMExpr.redirectIn_binOp,
      RAMExpr.ops_reg, RAMExpr.ops_binOp]
    have := hops bank; have := hops addr; omega
  | store bank addr val =>
    intro a₁ a₂ _ _ _ _
    simp only [RAMProg.embedSub_eq,
      RAMProg.shiftRegs_store,
      RAMProg.sliceMem_store,
      RAMProg.redirectIn_store,
      RAMProg.exec_store,
      RAMExpr.redirectIn_reg, RAMExpr.redirectIn_binOp,
      RAMExpr.ops_reg, RAMExpr.ops_binOp]
    have := hops bank; have := hops addr; have := hops val; omega
  | seq p₁ p₂ ih₁ ih₂ =>
    intro a₁ a₂ hr hlt hm hmo
    have hsim := exec_embedSub p₁ rOff rSlice hrSlice lenReg hlenReg inBankReg hinBankReg inp₁ inp₂
      a₁ a₂ hr (by simpa [hlt rSlice hrSlice] using hm)
      (fun b ↦ (hlt _ (hlenReg b)).trans (hlen b))
      (fun b a ↦ by rw [hlt _ (hinBankReg b), hmo _ a (fun b' ↦ hdisj b b')]; exact hinData b a)
      (fun b b' ↦ by rw [hlt _ (hinBankReg b), hlt _ hrSlice]; exact hdisj b b')
      (fun b ↦ by rw [hlt _ (hinBankReg b), hlt _ hrSlice]; exact hinBankBound b)
    dsimp only at hsim
    rw [hlt rSlice hrSlice] at hsim
    have h1 := ih₁ a₁ a₂ hr hlt hm hmo
    have h2 := ih₂ (p₁.exec inp₁ a₁).1
      ((p₁.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).exec inp₂ a₂).1
      hsim.1 (fun r hrl ↦ (hsim.2.1 r hrl).trans (hlt r hrl)) hsim.2.2.1
      (fun b a hne ↦ (hsim.2.2.2.1 b a hne).trans (hmo b a hne))
    dsimp [RAMProg.embedSub_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel] at h1 h2 ⊢
    exact Nat.add_le_add h1 h2
  | ite cond p₁ p₂ ih₁ ih₂ =>
    intro a₁ a₂ hr hlt hm hmo
    have hev : ((cond.shiftRegs rOff).redirectIn lenReg).eval inp₂ a₂.regs =
        cond.eval inp₁ a₁.regs := by
      clear ih₁ ih₂ hm hmo
      induction cond with
      | lit _ => rfl
      | reg r => simp [hr]
      | inLen b => simp [hlt _ (hlenReg b), hlen]
      | binOp op e₁ e₂ i1 i2 => simp [i1, i2]
    have hopc := hops cond
    dsimp [-ne_eq, RAMProg.embedSub_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
      RAMProg.exec_whileFuel]
    rw [hev]
    split_ifs with hc
    · have h1 := ih₁ a₁ a₂ hr hlt hm hmo
      exact Nat.add_le_add (Nat.add_le_add_left hopc 1) h1
    · have h2 := ih₂ a₁ a₂ hr hlt hm hmo
      exact Nat.add_le_add (Nat.add_le_add_left hopc 1) h2
  | forRange rIdx bound body ih =>
    intro a₁ a₂ hr hlt hm hmo
    have hev : ((bound.shiftRegs rOff).redirectIn lenReg).eval inp₂ a₂.regs =
        bound.eval inp₁ a₁.regs := by
      clear ih hm hmo
      induction bound with
      | lit _ => rfl
      | reg r => simp [hr]
      | inLen b => simp [hlt _ (hlenReg b), hlen]
      | binOp op e₁ e₂ i1 i2 => simp [i1, i2]
    have hopb := hops bound
    have hloop : ∀ rem i b₁ b₂,
        (∀ r, b₂.regs (rOff + r) = b₁.regs r) →
        (∀ r < rOff, b₂.regs r = st₂.regs r) →
        (∀ b a, b₂.mem (Nat.pair (st₂.regs rSlice) b) a = b₁.mem b a) →
        (∀ b a, (∀ b', b ≠ Nat.pair (st₂.regs rSlice) b') → b₂.mem b a = st₂.mem b a) →
        (RAMProg.execFor rIdx (body.exec inp₁) rem i b₁).2.1 ≤
          (RAMProg.execFor (rOff + rIdx)
            ((body.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).exec inp₂)
            rem i b₂).2.1 := by
      intro rem
      induction rem with
      | zero => intros; simp [RAMProg.execFor_zero]
      | succ rem ihr =>
        intro i b₁ b₂ hbr hblt hbm hbmo
        have hr' : ∀ r, (b₂.setReg (rOff + rIdx) i).regs (rOff + r) =
            (b₁.setReg rIdx i).regs r := fun r ↦ by
          by_cases heq : r = rIdx
          · subst heq; simp
          · simp [RAMState.setReg_regs_ne _ heq,
              RAMState.setReg_regs_ne _ (by omega : rOff + r ≠ rOff + rIdx), hbr r]
        have hlt' : ∀ r < rOff, (b₂.setReg (rOff + rIdx) i).regs r = st₂.regs r := fun r hrl ↦ by
          rw [RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + rIdx)]; exact hblt r hrl
        have h1 := ih (b₁.setReg rIdx i) (b₂.setReg (rOff + rIdx) i) hr' hlt' hbm hbmo
        have hsim := exec_embedSub body rOff rSlice hrSlice lenReg hlenReg inBankReg hinBankReg
          inp₁ inp₂ (b₁.setReg rIdx i) (b₂.setReg (rOff + rIdx) i) hr'
          (by simpa [hlt' rSlice hrSlice] using hbm)
          (fun b ↦ (hlt' _ (hlenReg b)).trans (hlen b))
          (fun b a ↦ by
            simp only [RAMState.setReg_mem]
            rw [hlt' _ (hinBankReg b), hbmo _ a (fun b' ↦ hdisj b b')]; exact hinData b a)
          (fun b b' ↦ by rw [hlt' _ (hinBankReg b), hlt' _ hrSlice]; exact hdisj b b')
          (fun b ↦ by rw [hlt' _ (hinBankReg b), hlt' _ hrSlice]; exact hinBankBound b)
        dsimp only at hsim; rw [hlt' rSlice hrSlice] at hsim
        have h2 := ihr (i + 1) (body.exec inp₁ (b₁.setReg rIdx i)).1
          ((body.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).exec inp₂
            (b₂.setReg (rOff + rIdx) i)).1
          hsim.1 (fun r hrl ↦ (hsim.2.1 r hrl).trans (hlt' r hrl)) hsim.2.2.1
          (fun b a hne ↦ (hsim.2.2.2.1 b a hne).trans (hbmo b a hne))
        dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
        exact Nat.add_le_add (Nat.add_le_add_left h1 1) h2
    dsimp [RAMProg.embedSub_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hev]
    have hl := hloop (bound.eval inp₁ a₁.regs) 0 a₁ a₂ hr hlt hm hmo
    exact Nat.add_le_add (Nat.add_le_add_left hopb 1) hl
  | whileFuel fuel cond body ih =>
    intro a₁ a₂ hr hlt hm hmo
    have hevF : ((fuel.shiftRegs rOff).redirectIn lenReg).eval inp₂ a₂.regs =
        fuel.eval inp₁ a₁.regs := by
      clear ih hm hmo
      induction fuel with
      | lit _ => rfl
      | reg r => simp [hr]
      | inLen b => simp [hlt _ (hlenReg b), hlen]
      | binOp op e₁ e₂ i1 i2 => simp [i1, i2]
    have hopf := hops fuel
    have hopc := hops cond
    have hloop : ∀ f b₁ b₂,
        (∀ r, b₂.regs (rOff + r) = b₁.regs r) →
        (∀ r < rOff, b₂.regs r = st₂.regs r) →
        (∀ b a, b₂.mem (Nat.pair (st₂.regs rSlice) b) a = b₁.mem b a) →
        (∀ b a, (∀ b', b ≠ Nat.pair (st₂.regs rSlice) b') → b₂.mem b a = st₂.mem b a) →
        (RAMProg.execWhile cond inp₁ (body.exec inp₁) f b₁).2.1 ≤
          (RAMProg.execWhile ((cond.shiftRegs rOff).redirectIn lenReg) inp₂
            ((body.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).exec inp₂)
            f b₂).2.1 := by
      intro f
      induction f with
      | zero => intros; simp [RAMProg.execWhile_zero]
      | succ f ihf =>
        intro b₁ b₂ hbr hblt hbm hbmo
        have hevC : ((cond.shiftRegs rOff).redirectIn lenReg).eval inp₂ b₂.regs =
            cond.eval inp₁ b₁.regs := by
          clear ih ihf hbm hbmo
          induction cond with
          | lit _ => rfl
          | reg r => simp [hbr]
          | inLen b => simp [hblt _ (hlenReg b), hlen]
          | binOp op e₁ e₂ i1 i2 =>
            simp [i1, i2]
        dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
        rw [hevC]
        split_ifs with hc
        · dsimp only; omega
        · have h1 := ih b₁ b₂ hbr hblt hbm hbmo
          have hsim := exec_embedSub body rOff rSlice hrSlice lenReg hlenReg inBankReg hinBankReg
            inp₁ inp₂ b₁ b₂ hbr (by simpa [hblt rSlice hrSlice] using hbm)
            (fun b ↦ (hblt _ (hlenReg b)).trans (hlen b))
            (fun b a ↦ by
              rw [hblt _ (hinBankReg b), hbmo _ a (fun b' ↦ hdisj b b')]; exact hinData b a)
            (fun b b' ↦ by rw [hblt _ (hinBankReg b), hblt _ hrSlice]; exact hdisj b b')
            (fun b ↦ by rw [hblt _ (hinBankReg b), hblt _ hrSlice]; exact hinBankBound b)
          dsimp only at hsim; rw [hblt rSlice hrSlice] at hsim
          have h2 := ihf (body.exec inp₁ b₁).1
            ((body.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))).exec inp₂ b₂).1
            hsim.1 (fun r hrl ↦ (hsim.2.1 r hrl).trans (hblt r hrl)) hsim.2.2.1
            (fun b a hne ↦ (hsim.2.2.2.1 b a hne).trans (hbmo b a hne))
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hopc 1) h1) h2
    dsimp [RAMProg.embedSub_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hevF]
    have hl := hloop (fuel.eval inp₁ a₁.regs) a₁ a₂ hr hlt hm hmo
    exact Nat.add_le_add (Nat.add_le_add_left hopf 1) hl

/-- Single-call Word-RAM reduction wrapper: executes `prep` (writing target input into caller banks
`inBankReg b` and lengths `lenReg b`, using registers `< rOff` and banks `< 400`), sets slice
register `rSlice := 20`, runs `M.prog` inside slice `20` above `rOff`, and exposes `M`'s exact
output banks `Nat.pair 20 (M.outBank b)` and length registers `rOff + M.outLenReg b`. -/
@[expose] def WordRAM.composeReduce (prep : RAMProg) (rOff rSlice : ℕ)
    (lenReg inBankReg : ℕ → ℕ) (wExtra : ℕ) (M : WordRAM) : WordRAM where
  wExp := 2 * M.wExp * (wExtra + 2) + 4
  hwExp := by omega
  outBanks := M.outBanks
  outLenReg := fun b ↦ rOff + M.outLenReg b
  outBank := fun b ↦ Nat.pair 20 (M.outBank b)
  prog := RAMProg.seqList
    [ prep
    , .assign rSlice (.lit 20)
    , M.prog.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))
    ]

/-- Specification of `WordRAM.composeReduce`: exact output preservation, linear step overhead, and
automatic `WordBounded` preservation whenever `prep`'s workspace and the reduced input's `baseBound`
are polynomially bounded in `inp₁.baseBound + prepSteps + 2`. -/
theorem WordRAM.composeReduce_spec (prep : RAMProg) (rOff rSlice : ℕ)
    (hrSlice : rSlice < rOff) (lenReg inBankReg : ℕ → ℕ)
    (hlenReg : ∀ b, lenReg b < rOff) (hinBankReg : ∀ b, inBankReg b < rOff)
    (hrSlice_len : ∀ b, lenReg b ≠ rSlice) (hrSlice_bank : ∀ b, inBankReg b ≠ rSlice)
    (wExtra : ℕ) (M : WordRAM) (inp₁ inp₂ : RAMInput)
    (hprep_regs : ∀ r, (prep.exec inp₁ .init).1.regs (rOff + r) = 0)
    (hprep_mem : ∀ b a, 400 ≤ b → (prep.exec inp₁ .init).1.mem b a = 0)
    (hprep_len : ∀ b, (prep.exec inp₁ .init).1.regs (lenReg b) = inp₂.bankLen b)
    (hprep_data : ∀ b a,
      (prep.exec inp₁ .init).1.mem ((prep.exec inp₁ .init).1.regs (inBankReg b)) a = inp₂.read b a)
    (hprep_bankLt : ∀ b, (prep.exec inp₁ .init).1.regs (inBankReg b) < 400)
    (hprep_bankBd : ∀ b, (prep.exec inp₁ .init).1.regs (inBankReg b) ≤ 20 + inp₂.baseBound)
    (hM_wb : M.WordBounded inp₂)
    (hprep_max : (prep.exec inp₁ .init).2.2 ≤
      (inp₁.baseBound + (prep.exec inp₁ .init).2.1 + 2) ^ (wExtra + 1))
    (hinp₂_bd : inp₂.baseBound + 2 ≤
      (inp₁.baseBound + (prep.exec inp₁ .init).2.1 + 2) ^ (wExtra + 1)) :
    let R := WordRAM.composeReduce prep rOff rSlice lenReg inBankReg wExtra M
    R.evalRaw inp₁ = M.evalRaw inp₂ ∧
    R.time inp₁ ≤ (prep.exec inp₁ .init).2.1 + 3 * M.time inp₂ + 2 ∧
    R.WordBounded inp₁ := by
  set R := WordRAM.composeReduce prep rOff rSlice lenReg inBankReg wExtra M
  rcases hpP : prep.exec inp₁ .init with ⟨stP, sP, mP⟩
  rw [hpP] at hprep_regs hprep_mem hprep_len hprep_data hprep_bankLt hprep_bankBd hprep_max hinp₂_bd
  dsimp only at hprep_regs hprep_mem hprep_len hprep_data hprep_bankLt hprep_bankBd hprep_max
  dsimp only at hinp₂_bd
  set stS := stP.setReg rSlice 20
  have hS_slice : stS.regs rSlice = 20 := by simp [stS]
  have hS_regs : ∀ r, stS.regs (rOff + r) = RAMState.init.regs r := fun r ↦ by
    rw [RAMState.setReg_regs_ne _ (by omega : rOff + r ≠ rSlice)]
    exact hprep_regs r
  have hS_mem : ∀ b a, stS.mem (Nat.pair (stS.regs rSlice) b) a = RAMState.init.mem b a :=
    fun b a ↦ by
      rw [hS_slice]
      exact hprep_mem (Nat.pair 20 b) a (by have := nat_pair_ge_sq_left 20 b; omega)
  have hS_len : ∀ b, stS.regs (lenReg b) = inp₂.bankLen b := fun b ↦ by
    rw [RAMState.setReg_regs_ne _ (hrSlice_len b)]; exact hprep_len b
  have hS_data : ∀ b a, stS.mem (stS.regs (inBankReg b)) a = inp₂.read b a := fun b a ↦ by
    rw [RAMState.setReg_regs_ne _ (hrSlice_bank b)]; exact hprep_data b a
  have hS_disj : ∀ b b', stS.regs (inBankReg b) ≠ Nat.pair (stS.regs rSlice) b' := fun b b' ↦ by
    rw [hS_slice, RAMState.setReg_regs_ne _ (hrSlice_bank b)]
    exact nat_pair_ne_of_lt_sq (hprep_bankLt b)
  have hS_bd : ∀ b, stS.regs (inBankReg b) ≤ stS.regs rSlice + inp₂.baseBound := fun b ↦ by
    rw [hS_slice, RAMState.setReg_regs_ne _ (hrSlice_bank b)]; exact hprep_bankBd b
  have hsim := RAMProg.exec_embedSub M.prog rOff rSlice hrSlice lenReg hlenReg inBankReg hinBankReg
    inp₂ inp₁ .init stS hS_regs hS_mem hS_len hS_data hS_disj hS_bd
  have hge := RAMProg.embedSub_steps_ge M.prog rOff rSlice hrSlice lenReg hlenReg inBankReg
    hinBankReg inp₂ inp₁ .init stS hS_regs hS_mem hS_len hS_data hS_disj hS_bd
  rcases hpM : M.prog.exec inp₂ .init with ⟨stM, sM, mM⟩
  rcases hpE : (M.prog.embedSub rOff (.reg rSlice) lenReg
      (fun b ↦ .reg (inBankReg b))).exec inp₁ stS with ⟨stE, sE, mE⟩
  dsimp only at hsim
  rw [hpM, hpE, hS_slice] at hsim
  rw [hpM, hpE] at hge
  dsimp only at hsim hge
  rcases hsim with ⟨hE_regs, _, hE_mem, _, hsE_le, hmE_le⟩
  have hrun : R.runInit inp₁ = (stE, sP + 1 + sE, max mP (max 20 mE)) := by
    change (RAMProg.seq prep
      (RAMProg.seq (.assign rSlice (.lit 20))
        (M.prog.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))))).exec inp₁
      .init = _
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [hpP]; dsimp only
    rw [show stP.setReg rSlice 20 = stS from rfl, hpE]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; omega
    · rfl
  have htime_eq : R.time inp₁ = 1 + (sP + 1 + sE) := by rw [WordRAM.time_eq, hrun]
  have hMtime_eq : M.time inp₂ = 1 + sM := by rw [WordRAM.time_eq, WordRAM.runInit_eq, hpM]
  refine ⟨?_, by dsimp only; omega, ?_⟩
  · rw [WordRAM.evalRaw_eq, WordRAM.evalRaw_eq, hrun, WordRAM.runInit_eq, hpM]
    dsimp only [R, WordRAM.composeReduce]
    refine congrArg₂ (RAMInput.mk M.outBanks) ?_ ?_
    · funext b; exact hE_regs (M.outLenReg b)
    · funext b a; exact hE_mem (M.outBank b) a
  · -- WordBounded
    set Z := inp₁.baseBound + R.time inp₁ + 2
    have hZ_ge4 : 4 ≤ Z := by have := inp₁.two_le_baseBound; have := R.one_le_time inp₁; omega
    have hZ_geP : inp₁.baseBound + sP + 2 ≤ Z := by omega
    have hW1 : 1 ≤ wExtra + 1 := by omega
    have hZ_pow_mono : ∀ a b, a ≤ b → Z ^ a ≤ Z ^ b := fun a b hab ↦
      Nat.pow_le_pow_right (by omega) hab
    have hmp_le : mP ≤ Z ^ R.wExp := by
      calc mP ≤ (inp₁.baseBound + sP + 2) ^ (wExtra + 1) := hprep_max
        _ ≤ Z ^ (wExtra + 1) := Nat.pow_le_pow_left hZ_geP _
        _ ≤ Z ^ R.wExp := hZ_pow_mono _ _ (by
          dsimp only [R, WordRAM.composeReduce]; have := M.hwExp; nlinarith)
    have h20_le : 20 ≤ Z ^ R.wExp := by
      have h42 : 20 ≤ 4 ^ 3 := by decide
      calc 20 ≤ 4 ^ 3 := h42
        _ ≤ Z ^ 3 := Nat.pow_le_pow_left hZ_ge4 3
        _ ≤ Z ^ R.wExp := hZ_pow_mono _ _ (by dsimp only [R, WordRAM.composeReduce]; omega)
    have hM_arg : inp₂.baseBound + M.time inp₂ + 2 ≤ Z ^ (wExtra + 2) := by
      have h1 : inp₂.baseBound + 2 ≤ Z ^ (wExtra + 1) :=
        hinp₂_bd.trans (Nat.pow_le_pow_left hZ_geP _)
      have h2 : M.time inp₂ ≤ Z := by omega
      have h3 : Z ≤ Z ^ (wExtra + 1) := by
        simpa using hZ_pow_mono 1 (wExtra + 1) hW1
      calc inp₂.baseBound + M.time inp₂ + 2 = (inp₂.baseBound + 2) + M.time inp₂ := by omega
        _ ≤ Z ^ (wExtra + 1) + Z ^ (wExtra + 1) := Nat.add_le_add h1 (h2.trans h3)
        _ = 2 * Z ^ (wExtra + 1) := by ring
        _ ≤ Z * Z ^ (wExtra + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = Z ^ (wExtra + 2) := by rw [← pow_succ']
    have hmM_le : mM ≤ Z ^ (M.wExp * (wExtra + 2)) := by
      have hwb : mM ≤ (inp₂.baseBound + M.time inp₂ + 2) ^ M.wExp := by
        simpa [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, WordRAM.runInit_eq, hpM] using hM_wb
      calc mM ≤ (inp₂.baseBound + M.time inp₂ + 2) ^ M.wExp := hwb
        _ ≤ (Z ^ (wExtra + 2)) ^ M.wExp := Nat.pow_le_pow_left hM_arg _
        _ = Z ^ (M.wExp * (wExtra + 2)) := by rw [← pow_mul, Nat.mul_comm]
    have h20_pow : 20 ≤ Z ^ (M.wExp * (wExtra + 2) + 1) := by
      have h1 : 3 ≤ M.wExp * (wExtra + 2) + 1 := by have := M.hwExp; nlinarith
      exact (by decide : 20 ≤ 4 ^ 3).trans
        ((Nat.pow_le_pow_left hZ_ge4 3).trans (hZ_pow_mono _ _ h1))
    have hinp2_pow : inp₂.baseBound + 1 ≤ Z ^ (M.wExp * (wExtra + 2) + 1) := by
      have h1 : wExtra + 1 ≤ M.wExp * (wExtra + 2) + 1 := by have := M.hwExp; nlinarith
      exact (by omega : inp₂.baseBound + 1 ≤ inp₂.baseBound + 2).trans
        (hinp₂_bd.trans ((Nat.pow_le_pow_left hZ_geP _).trans (hZ_pow_mono _ _ h1)))
    have hmM_pow : mM ≤ Z ^ (M.wExp * (wExtra + 2) + 1) :=
      hmM_le.trans (hZ_pow_mono _ _ (by omega))
    have hinner : max (max 20 mM) (inp₂.baseBound + 1) + 2 ≤ Z ^ (M.wExp * (wExtra + 2) + 2) := by
      have hmax : max (max 20 mM) (inp₂.baseBound + 1) ≤ Z ^ (M.wExp * (wExtra + 2) + 1) :=
        max_le (max_le h20_pow hmM_pow) hinp2_pow
      have h2le : 2 ≤ Z ^ (M.wExp * (wExtra + 2) + 1) :=
        (by omega : 2 ≤ Z).trans (by simpa using hZ_pow_mono 1 _ (by omega))
      calc max (max 20 mM) (inp₂.baseBound + 1) + 2
          ≤ Z ^ (M.wExp * (wExtra + 2) + 1) + Z ^ (M.wExp * (wExtra + 2) + 1) :=
            Nat.add_le_add hmax h2le
        _ = 2 * Z ^ (M.wExp * (wExtra + 2) + 1) := by ring
        _ ≤ Z * Z ^ (M.wExp * (wExtra + 2) + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = Z ^ (M.wExp * (wExtra + 2) + 2) := by rw [← pow_succ']
    have hmE_Z : mE ≤ Z ^ R.wExp := by
      calc mE ≤ (max (max 20 mM) (inp₂.baseBound + 1) + 2) ^ 2 := hmE_le
        _ ≤ (Z ^ (M.wExp * (wExtra + 2) + 2)) ^ 2 := Nat.pow_le_pow_left hinner 2
        _ = Z ^ (2 * M.wExp * (wExtra + 2) + 4) := by rw [← pow_mul]; ring_nf
        _ = Z ^ R.wExp := rfl
    rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]
    exact max_le hmp_le (max_le h20_le hmE_Z)

private theorem execFor_mem_le_maxWord (rIdx : ℕ) {run : RAMState → RAMState × ℕ × ℕ}
    (hbody : ∀ st M, (∀ b a, st.mem b a ≤ M) → ∀ b a, (run st).1.mem b a ≤ max M (run st).2.2) :
    ∀ rem i st M, (∀ b a, st.mem b a ≤ M) →
      ∀ b a, (RAMProg.execFor rIdx run rem i st).1.mem b a ≤
        max M (RAMProg.execFor rIdx run rem i st).2.2
  | 0, _, _, _, hM, b, a => (hM b a).trans (le_max_left _ _)
  | rem + 1, i, st, M, hM, b, a => by
    have h1 := hbody (st.setReg rIdx i) M (by simpa using hM)
    have h2 := execFor_mem_le_maxWord rIdx hbody rem (i + 1) (run (st.setReg rIdx i)).1
      (max M (run (st.setReg rIdx i)).2.2) h1 b a
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    exact h2.trans (max_le (max_le (le_max_left _ _)
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

private theorem execWhile_mem_le_maxWord (cond : RAMExpr) (inp : RAMInput)
    {run : RAMState → RAMState × ℕ × ℕ}
    (hbody : ∀ st M, (∀ b a, st.mem b a ≤ M) → ∀ b a, (run st).1.mem b a ≤ max M (run st).2.2) :
    ∀ f st M, (∀ b a, st.mem b a ≤ M) →
      ∀ b a, (RAMProg.execWhile cond inp run f st).1.mem b a ≤
        max M (RAMProg.execWhile cond inp run f st).2.2
  | 0, _, _, hM, b, a => (hM b a).trans (le_max_left _ _)
  | f + 1, st, M, hM, b, a => by
    dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
    split_ifs with hc
    · exact (hM b a).trans (le_max_left _ _)
    · have h1 := hbody st M hM
      have h2 := execWhile_mem_le_maxWord cond inp hbody f (run st).1
        (max M (run st).2.2) h1 b a
      exact h2.trans (max_le (max_le (le_max_left _ _)
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-- Every memory cell after executing `p` is bounded by the initial memory bound and `p`'s
maximum encountered word value. In particular, from `RAMState.init`, every cell is `≤ maxWord`. -/
theorem RAMProg.mem_le_maxWord (p : RAMProg) (inp : RAMInput) (st : RAMState) (M : ℕ)
    (hM : ∀ b a, st.mem b a ≤ M) :
    ∀ b a, (p.exec inp st).1.mem b a ≤ max M (p.exec inp st).2.2 := by
  induction p generalizing st M with
  | skip => intro b a; exact (hM b a).trans (le_max_left _ _)
  | assign _ _ => intro b a; exact (hM b a).trans (le_max_left _ _)
  | readIn _ _ _ => intro b a; exact (hM b a).trans (le_max_left _ _)
  | load _ _ _ => intro b a; exact (hM b a).trans (le_max_left _ _)
  | store bank addr val =>
    intro b a
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel, RAMState.setMem_eq]
    split_ifs with h
    · exact (val.eval_le_maxVal inp st.regs).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hM b a).trans (le_max_left _ _)
  | seq p₁ p₂ ih₁ ih₂ =>
    intro b a
    have h1 := ih₁ st M hM
    have h2 := ih₂ (p₁.exec inp st).1 (max M (p₁.exec inp st).2.2) h1 b a
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact h2.trans (by rw [max_assoc])
  | ite cond p₁ p₂ ih₁ ih₂ =>
    intro b a
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    split_ifs with hc
    · exact (ih₁ st M hM b a).trans (max_le (le_max_left _ _)
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (ih₂ st M hM b a).trans (max_le (le_max_left _ _)
        ((le_max_right _ _).trans (le_max_right _ _)))
  | forRange rIdx bound body ih =>
    intro b a
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact (execFor_mem_le_maxWord rIdx ih (bound.eval inp st.regs) 0 st M hM b a).trans
      (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
  | whileFuel fuel cond body ih =>
    intro b a
    dsimp [RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    exact (execWhile_mem_le_maxWord cond inp ih (fuel.eval inp st.regs) st M hM b a).trans
      (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))

theorem WordRAM.mem_le_maxWord (M : WordRAM) (inp : RAMInput) (b a : ℕ) :
    (M.runInit inp).1.mem b a ≤ M.maxWord inp := by
  have h := RAMProg.mem_le_maxWord M.prog inp .init 0 (fun _ _ ↦ le_rfl) b a
  simpa [WordRAM.runInit_eq, WordRAM.maxWord_eq] using h

end

end Papers.arxiv_2101_01945
