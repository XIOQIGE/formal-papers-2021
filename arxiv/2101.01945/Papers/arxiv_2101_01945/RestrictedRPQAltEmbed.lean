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

public import Papers.arxiv_2101_01945.RestrictedRPQDefs
public import Papers.arxiv_2101_01945.RAMCompose
public import Papers.arxiv_2101_01945.RAMEnum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Black-Box Bank-3 Embedding and Register Multiplexing

Provides the Word-RAM infrastructure for Lemma 7.7 (`alternationConstructionLemma`):
- `RAMProg.embedSubBank3` and `RAMProg.exec_embedSubBank3`: simulates any `RAMProg` on a sub-query
  `encodeDBQuery (D, q_i)` inside host input `encodeDBQuery (D, q)` by redirecting only input
  bank `3` (without copying `D`'s CSR banks `0..2`), preserving exact `O(|q| * p + |V_D|)`
  preprocessing.
- `saveRegsProg`, `loadRegsProg`, `clearRegsProg`: unrolled `O(1)` register-file multiplexing for
  any fixed `E : RAMEnumerator`.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Bank-3-Only Input Redirection and Slicing -/

/-- Redirect only input bank `3` length queries (`.inLen 3`) to register `lenReg3`. -/
@[expose] def RAMExpr.redirectBank3 (lenReg3 : ℕ) : RAMExpr → RAMExpr
  | .lit n => .lit n
  | .reg r => .reg r
  | .inLen b => if b = 3 then .reg lenReg3 else .inLen b
  | .binOp op e₁ e₂ => .binOp op (e₁.redirectBank3 lenReg3) (e₂.redirectBank3 lenReg3)

theorem RAMExpr.ops_redirectBank3 (e : RAMExpr) (lenReg3 : ℕ) :
    (e.redirectBank3 lenReg3).ops = e.ops := by
  induction e with
  | lit _ => rfl
  | reg _ => rfl
  | inLen b => by_cases hb : b = 3 <;> simp [RAMExpr.redirectBank3, hb]
  | binOp _ _ _ ih₁ ih₂ => simp [RAMExpr.redirectBank3, ih₁, ih₂]

theorem RAMExpr.eval_redirectBank3_shiftRegs (e : RAMExpr) (rOff lenReg3 : ℕ)
    (inp₁ inp₂ : RAMInput) (regs₁ regs₂ : ℕ → ℕ)
    (hregs : ∀ r, regs₂ (rOff + r) = regs₁ r)
    (hlen3 : regs₂ lenReg3 = inp₁.bankLen 3)
    (hlenNe : ∀ b, b ≠ 3 → inp₂.bankLen b = inp₁.bankLen b) :
    ((e.shiftRegs rOff).redirectBank3 lenReg3).eval inp₂ regs₂ = e.eval inp₁ regs₁ ∧
    ((e.shiftRegs rOff).redirectBank3 lenReg3).maxVal inp₂ regs₂ = e.maxVal inp₁ regs₁ := by
  induction e with
  | lit n => exact ⟨rfl, rfl⟩
  | reg r => simp [RAMExpr.redirectBank3, hregs r]
  | inLen b =>
    by_cases hb : b = 3
    · subst hb
      simp [RAMExpr.redirectBank3, hlen3]
    · simp [RAMExpr.redirectBank3, hb, hlenNe b hb]
  | binOp op e₁ e₂ ih₁ ih₂ =>
    simp [RAMExpr.redirectBank3, ih₁.1, ih₁.2, ih₂.1, ih₂.2]

/-- Redirect only input bank `3` reads (`.readIn r 3 idx`) to `.load r inBank3 idx`, leaving input
banks `b ≠ 3` untouched. -/
@[expose] def RAMProg.redirectBank3 (lenReg3 : ℕ) (inBank3 : RAMExpr) : RAMProg → RAMProg
  | .skip => .skip
  | .assign r e => .assign r (e.redirectBank3 lenReg3)
  | .readIn r b idx =>
    if b = 3 then .load r inBank3 (idx.redirectBank3 lenReg3)
    else .readIn r b (idx.redirectBank3 lenReg3)
  | .load r bank addr => .load r (bank.redirectBank3 lenReg3) (addr.redirectBank3 lenReg3)
  | .store bank addr val =>
    .store (bank.redirectBank3 lenReg3) (addr.redirectBank3 lenReg3) (val.redirectBank3 lenReg3)
  | .seq p₁ p₂ => .seq (p₁.redirectBank3 lenReg3 inBank3) (p₂.redirectBank3 lenReg3 inBank3)
  | .ite cond p₁ p₂ =>
    .ite (cond.redirectBank3 lenReg3) (p₁.redirectBank3 lenReg3 inBank3)
      (p₂.redirectBank3 lenReg3 inBank3)
  | .forRange rIdx bound body =>
    .forRange rIdx (bound.redirectBank3 lenReg3) (body.redirectBank3 lenReg3 inBank3)
  | .whileFuel fuel cond body =>
    .whileFuel (fuel.redirectBank3 lenReg3) (cond.redirectBank3 lenReg3)
      (body.redirectBank3 lenReg3 inBank3)

/-- Black-box embedding that shifts registers above `rOff`, isolates workspace memory inside slice
`sliceExpr`, and redirects only input bank `3` to `(lenReg3, inBank3)`. -/
@[expose] def RAMProg.embedSubBank3 (rOff : ℕ) (sliceExpr : RAMExpr) (lenReg3 : ℕ)
    (inBank3 : RAMExpr) (p : RAMProg) : RAMProg :=
  ((p.shiftRegs rOff).sliceMem sliceExpr).redirectBank3 lenReg3 inBank3

private theorem le_sq_add_two_b3 {a M : ℕ} (h : a ≤ M + 2) : a ≤ (M + 2) ^ 2 := by
  nlinarith

private theorem execFor_embedSubBank3_aux {rOff sliceVal : ℕ} {inp₁ : RAMInput} {rIdx : ℕ}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    (inv : RAMState → RAMState → Prop)
    (hstep : ∀ i st₁ st₂, inv st₁ st₂ →
      let st₁' := st₁.setReg rIdx i
      let st₂' := st₂.setReg (rOff + rIdx) i
      let (t₁, s₁, m₁) := run₁ st₁'
      let (t₂, s₂, m₂) := run₂ st₂'
      inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧
        m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2) :
    ∀ rem i st₁ st₂, inv st₁ st₂ →
      let (t₁, s₁, m₁) := RAMProg.execFor rIdx run₁ rem i st₁
      let (t₂, s₂, m₂) := RAMProg.execFor (rOff + rIdx) run₂ rem i st₂
      inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧
        m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2
  | 0, _, st₁, st₂, hinv => ⟨hinv, le_rfl, le_rfl, Nat.zero_le _⟩
  | rem + 1, i, st₁, st₂, hinv => by
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hinv1, hlo1, hs1, hm1⟩ := hstep i st₁ st₂ hinv
    obtain ⟨hinv2, hlo2, hs2, hm2⟩ := execFor_embedSubBank3_aux inv hstep rem (i + 1)
      (run₁ (st₁.setReg rIdx i)).1 (run₂ (st₂.setReg (rOff + rIdx) i)).1 hinv1
    refine ⟨hinv2, by omega, by omega,
      max_le (le_sq_add_two_b3 (by omega)) (max_le ?_ ?_)⟩
    · exact hm1.trans (Nat.pow_le_pow_left (by omega) 2)
    · exact hm2.trans (Nat.pow_le_pow_left (by omega) 2)

private theorem execWhile_embedSubBank3_aux {sliceVal : ℕ}
    {cond₁ cond₂ : RAMExpr} {inp₁ inp₂ : RAMInput}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    (inv : RAMState → RAMState → Prop)
    (hcond : ∀ st₁ st₂, inv st₁ st₂ →
      cond₂.eval inp₂ st₂.regs = cond₁.eval inp₁ st₁.regs ∧
      cond₂.maxVal inp₂ st₂.regs = cond₁.maxVal inp₁ st₁.regs ∧
      cond₂.ops = cond₁.ops)
    (hstep : ∀ st₁ st₂, inv st₁ st₂ →
      let (t₁, s₁, m₁) := run₁ st₁
      let (t₂, s₂, m₂) := run₂ st₂
      inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧
        m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2) :
    ∀ f st₁ st₂, inv st₁ st₂ →
      let (t₁, s₁, m₁) := RAMProg.execWhile cond₁ inp₁ run₁ f st₁
      let (t₂, s₂, m₂) := RAMProg.execWhile cond₂ inp₂ run₂ f st₂
      inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧
        m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2
  | 0, st₁, st₂, hinv => ⟨hinv, le_rfl, le_rfl, Nat.zero_le _⟩
  | f + 1, st₁, st₂, hinv => by
    obtain ⟨hce, hcm, hco⟩ := hcond st₁ st₂ hinv
    dsimp only [RAMProg.execWhile_zero, RAMProg.execWhile_succ]
    rw [hce, hcm, hco]
    split_ifs with hc
    · exact ⟨hinv, by omega, by omega, le_sq_add_two_b3 (by omega)⟩
    · obtain ⟨hinv1, hlo1, hs1, hm1⟩ := hstep st₁ st₂ hinv
      obtain ⟨hinv2, hlo2, hs2, hm2⟩ := execWhile_embedSubBank3_aux inv hcond hstep f
        (run₁ st₁).1 (run₂ st₂).1 hinv1
      refine ⟨hinv2, by omega, by omega,
        max_le (le_sq_add_two_b3 (by omega)) (max_le ?_ ?_)⟩
      · exact hm1.trans (Nat.pow_le_pow_left (by omega) 2)
      · exact hm2.trans (Nat.pow_le_pow_left (by omega) 2)

/-- Frame-preserving simulation theorem for `RAMProg.embedSubBank3`: simulates `p.exec inp₁ st₁`
inside host input `inp₂` that agrees with `inp₁` on all banks `b ≠ 3`, reading bank `3` from host
memory bank `st₂.regs inBank3Reg` and length `st₂.regs lenReg3`. -/
theorem RAMProg.exec_embedSubBank3 (p : RAMProg) (rOff rSlice lenReg3 inBank3Reg : ℕ)
    (hrSlice : rSlice < rOff) (hlenReg3 : lenReg3 < rOff) (hinBank3Reg : inBank3Reg < rOff)
    (inp₁ inp₂ : RAMInput) (st₁ st₂ : RAMState)
    (hregs : ∀ r, st₂.regs (rOff + r) = st₁.regs r)
    (hmem : ∀ b a, st₂.mem (Nat.pair (st₂.regs rSlice) b) a = st₁.mem b a)
    (hlen3 : st₂.regs lenReg3 = inp₁.bankLen 3)
    (hlenNe : ∀ b, b ≠ 3 → inp₂.bankLen b = inp₁.bankLen b)
    (hread3 : ∀ a, st₂.mem (st₂.regs inBank3Reg) a = inp₁.read 3 a)
    (hreadNe : ∀ b, b ≠ 3 → ∀ a, inp₂.read b a = inp₁.read b a)
    (hdisj3 : ∀ b', st₂.regs inBank3Reg ≠ Nat.pair (st₂.regs rSlice) b')
    (hinBank3Bound : st₂.regs inBank3Reg ≤ st₂.regs rSlice + inp₁.baseBound) :
    let sliceVal := st₂.regs rSlice
    let emb := p.embedSubBank3 rOff (.reg rSlice) lenReg3 (.reg inBank3Reg)
    let (t₁, s₁, m₁) := p.exec inp₁ st₁
    let (t₂, s₂, m₂) := emb.exec inp₂ st₂
    (∀ r, t₂.regs (rOff + r) = t₁.regs r) ∧
    (∀ r < rOff, t₂.regs r = st₂.regs r) ∧
    (∀ b a, t₂.mem (Nat.pair sliceVal b) a = t₁.mem b a) ∧
    (∀ b a, (∀ b', b ≠ Nat.pair sliceVal b') → t₂.mem b a = st₂.mem b a) ∧
    s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧
    m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2 := by
  set sliceVal := st₂.regs rSlice
  let Inv : RAMState → RAMState → Prop := fun a₁ a₂ ↦
    (∀ r, a₂.regs (rOff + r) = a₁.regs r) ∧
    (∀ r < rOff, a₂.regs r = st₂.regs r) ∧
    (∀ b a, a₂.mem (Nat.pair sliceVal b) a = a₁.mem b a) ∧
    (∀ b a, (∀ b', b ≠ Nat.pair sliceVal b') → a₂.mem b a = st₂.mem b a)
  suffices h : ∀ (q : RAMProg) (a₁ a₂ : RAMState), Inv a₁ a₂ →
      let emb := q.embedSubBank3 rOff (.reg rSlice) lenReg3 (.reg inBank3Reg)
      let (t₁, s₁, m₁) := q.exec inp₁ a₁
      let (t₂, s₂, m₂) := emb.exec inp₂ a₂
      Inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧
        m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2 by
    obtain ⟨⟨h1, h2, h3, h4⟩, hlo, hs, hm⟩ :=
      h p st₁ st₂ ⟨hregs, fun _ _ ↦ rfl, hmem, fun _ _ _ ↦ rfl⟩
    exact ⟨h1, h2, h3, h4, hlo, hs, hm⟩
  intro q
  induction q with
  | skip =>
    intro a₁ a₂ hinv
    exact ⟨hinv, le_rfl, le_rfl, Nat.zero_le _⟩
  | assign r e =>
    intro a₁ a₂ ⟨hr, hfr, hm, hfm⟩
    have he := RAMExpr.eval_redirectBank3_shiftRegs e rOff lenReg3 inp₁ inp₂ a₁.regs a₂.regs
      hr (by rw [hfr lenReg3 hlenReg3, hlen3]) hlenNe
    dsimp [-ne_eq, RAMProg.embedSubBank3, RAMProg.redirectBank3, RAMProg.exec_ite,
      RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [he.1, he.2, RAMExpr.ops_redirectBank3, RAMExpr.ops_shiftRegs]
    refine ⟨⟨fun x ↦ ?_, fun x hx ↦ ?_, hm, hfm⟩, le_rfl, by omega, le_sq_add_two_b3 (by omega)⟩
    · by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr, hr x]
    · have hne : x ≠ rOff + r := by omega
      simp [hne, hfr x hx]
  | readIn r b idx =>
    intro a₁ a₂ ⟨hr, hfr, hm, hfm⟩
    have hi := RAMExpr.eval_redirectBank3_shiftRegs idx rOff lenReg3 inp₁ inp₂ a₁.regs a₂.regs
      hr (by rw [hfr lenReg3 hlenReg3, hlen3]) hlenNe
    by_cases hb : b = 3
    · subst hb
      dsimp [-ne_eq, RAMProg.embedSubBank3, RAMProg.redirectBank3]
      rw [hi.1, hi.2, RAMExpr.ops_redirectBank3, RAMExpr.ops_shiftRegs]
      have hregB : a₂.regs inBank3Reg = st₂.regs inBank3Reg := hfr inBank3Reg hinBank3Reg
      have hmemB : a₂.mem (st₂.regs inBank3Reg) (idx.eval inp₁ a₁.regs) =
          inp₁.read 3 (idx.eval inp₁ a₁.regs) := by
        rw [hfm _ _ hdisj3, hread3]
      simp only [
        hregB, hmemB]
      refine ⟨⟨fun x ↦ ?_, fun x hx ↦ ?_, hm, hfm⟩, by omega, by omega, ?_⟩
      · by_cases hxr : x = r
        · subst hxr; simp
        · simp [hxr, hr x]
      · have hne : x ≠ rOff + r := by omega
        simp [hne, hfr x hx]
      · set M := max (max sliceVal
            (max (idx.maxVal inp₁ a₁.regs) (inp₁.read 3 (idx.eval inp₁ a₁.regs))))
            (inp₁.baseBound + 1)
        have hM1 : sliceVal ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
        have hM2 : inp₁.baseBound + 1 ≤ M := le_max_right _ _
        have hM3 : idx.maxVal inp₁ a₁.regs ≤ M :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
        have hM4 : inp₁.read 3 (idx.eval inp₁ a₁.regs) ≤ M :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
        have hb3 : st₂.regs inBank3Reg ≤ sliceVal + inp₁.baseBound := hinBank3Bound
        exact max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith)
    · dsimp [-ne_eq, RAMProg.embedSubBank3, RAMProg.redirectBank3]
      simp only [hb, ↓reduceIte]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hi.1, hi.2, RAMExpr.ops_redirectBank3, RAMExpr.ops_shiftRegs, hreadNe b hb]
      refine ⟨⟨fun x ↦ ?_, fun x hx ↦ ?_, hm, hfm⟩, le_rfl, by omega, le_sq_add_two_b3 (by omega)⟩
      · by_cases hxr : x = r
        · subst hxr; simp
        · simp [hxr, hr x]
      · have hne : x ≠ rOff + r := by omega
        simp [hne, hfr x hx]
  | load r bank addr =>
    intro a₁ a₂ ⟨hr, hfr, hm, hfm⟩
    have hb := RAMExpr.eval_redirectBank3_shiftRegs bank rOff lenReg3 inp₁ inp₂ a₁.regs a₂.regs
      hr (by rw [hfr lenReg3 hlenReg3, hlen3]) hlenNe
    have ha := RAMExpr.eval_redirectBank3_shiftRegs addr rOff lenReg3 inp₁ inp₂ a₁.regs a₂.regs
      hr (by rw [hfr lenReg3 hlenReg3, hlen3]) hlenNe
    have hregS : a₂.regs rSlice = sliceVal := hfr rSlice hrSlice
    dsimp [-ne_eq, RAMProg.embedSubBank3, RAMProg.redirectBank3, RAMProg.exec_ite,
      RAMProg.exec_forRange, RAMProg.exec_whileFuel, RAMExpr.redirectBank3]
    simp only [
      hregS, hb.1, hb.2, ha.1, ha.2, RAMExpr.ops_redirectBank3,
      RAMExpr.ops_shiftRegs, hm]
    refine ⟨⟨fun x ↦ ?_, fun x hx ↦ ?_, hm, hfm⟩, by omega, by omega, ?_⟩
    · by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr, hr x]
    · have hne : x ≠ rOff + r := by omega
      simp [hne, hfr x hx]
    · set M := max (max sliceVal (max (max (bank.maxVal inp₁ a₁.regs) (addr.maxVal inp₁ a₁.regs))
        (a₁.mem (bank.eval inp₁ a₁.regs) (addr.eval inp₁ a₁.regs)))) (inp₁.baseBound + 1)
      have hpair : Nat.pair sliceVal (bank.eval inp₁ a₁.regs) ≤ (M + 2) ^ 2 := by
        have h1 : sliceVal ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
        have h2 : bank.eval inp₁ a₁.regs ≤ M :=
          (bank.eval_le_maxVal inp₁ a₁.regs).trans
            (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_left _ _))))
        have hlt := Nat.pair_lt_max_add_one_sq sliceVal (bank.eval inp₁ a₁.regs)
        have hm1 : max sliceVal (bank.eval inp₁ a₁.regs) + 1 ≤ M + 2 := by omega
        exact hlt.le.trans (Nat.pow_le_pow_left hm1 2)
      repeat' first | apply max_le | exact hpair | exact le_sq_add_two_b3 (by omega)
  | store bank addr val =>
    intro a₁ a₂ ⟨hr, hfr, hm, hfm⟩
    have hb := RAMExpr.eval_redirectBank3_shiftRegs bank rOff lenReg3 inp₁ inp₂ a₁.regs a₂.regs
      hr (by rw [hfr lenReg3 hlenReg3, hlen3]) hlenNe
    have ha := RAMExpr.eval_redirectBank3_shiftRegs addr rOff lenReg3 inp₁ inp₂ a₁.regs a₂.regs
      hr (by rw [hfr lenReg3 hlenReg3, hlen3]) hlenNe
    have hv := RAMExpr.eval_redirectBank3_shiftRegs val rOff lenReg3 inp₁ inp₂ a₁.regs a₂.regs
      hr (by rw [hfr lenReg3 hlenReg3, hlen3]) hlenNe
    have hregS : a₂.regs rSlice = sliceVal := hfr rSlice hrSlice
    dsimp [-ne_eq, RAMProg.embedSubBank3, RAMProg.redirectBank3, RAMProg.exec_ite,
      RAMProg.exec_forRange, RAMProg.exec_whileFuel, RAMExpr.redirectBank3]
    simp only [
      hregS, hb.1, hb.2, ha.1, ha.2, hv.1, hv.2,
      RAMExpr.ops_redirectBank3, RAMExpr.ops_shiftRegs]
    refine ⟨⟨hr, hfr, fun b' a' ↦ ?_, fun b' a' hne ↦ ?_⟩, by omega, by omega, ?_⟩
    · simp only [RAMState.setMem_eq]
      have hinj : Nat.pair sliceVal b' = Nat.pair sliceVal (bank.eval inp₁ a₁.regs) ↔
          b' = bank.eval inp₁ a₁.regs := by
        constructor
        · intro h; exact (Nat.pair_eq_pair.mp h).2
        · intro h; rw [h]
      simp only [hinj]
      split_ifs <;> [rfl; exact hm b' a']
    · simp only [RAMState.setMem_eq]
      have hnb : b' ≠ Nat.pair sliceVal (bank.eval inp₁ a₁.regs) := hne _
      simp only [hnb, false_and, ↓reduceIte]
      exact hfm b' a' hne
    · set M := max (max sliceVal (max (bank.maxVal inp₁ a₁.regs)
        (max (addr.maxVal inp₁ a₁.regs) (val.maxVal inp₁ a₁.regs)))) (inp₁.baseBound + 1)
      have hpair : Nat.pair sliceVal (bank.eval inp₁ a₁.regs) ≤ (M + 2) ^ 2 := by
        have h1 : sliceVal ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
        have h2 : bank.eval inp₁ a₁.regs ≤ M :=
          (bank.eval_le_maxVal inp₁ a₁.regs).trans
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        have hlt := Nat.pair_lt_max_add_one_sq sliceVal (bank.eval inp₁ a₁.regs)
        exact hlt.le.trans (Nat.pow_le_pow_left (by omega) 2)
      repeat' first | apply max_le | exact hpair | exact le_sq_add_two_b3 (by omega)
  | seq p₁ p₂ ih₁ ih₂ =>
    intro a₁ a₂ hinv
    obtain ⟨hinv1, hlo1, hs1, hm1⟩ := ih₁ a₁ a₂ hinv
    obtain ⟨hinv2, hlo2, hs2, hm2⟩ := ih₂ (p₁.exec inp₁ a₁).1
      ((p₁.embedSubBank3 rOff (.reg rSlice) lenReg3 (.reg inBank3Reg)).exec inp₂ a₂).1 hinv1
    dsimp [-ne_eq, RAMProg.embedSubBank3, RAMProg.redirectBank3, RAMProg.exec_ite,
      RAMProg.exec_forRange, RAMProg.exec_whileFuel] at *
    refine ⟨hinv2, by omega, by omega, max_le ?_ ?_⟩
    · exact hm1.trans (Nat.pow_le_pow_left (by omega) 2)
    · exact hm2.trans (Nat.pow_le_pow_left (by omega) 2)
  | ite cond p₁ p₂ ih₁ ih₂ =>
    intro a₁ a₂ hinv
    have ⟨hr, hfr, _, _⟩ := hinv
    have hc := RAMExpr.eval_redirectBank3_shiftRegs cond rOff lenReg3 inp₁ inp₂ a₁.regs a₂.regs
      hr (by rw [hfr lenReg3 hlenReg3, hlen3]) hlenNe
    dsimp [-ne_eq, RAMProg.embedSubBank3, RAMProg.redirectBank3, RAMProg.exec_ite,
      RAMProg.exec_forRange, RAMProg.exec_whileFuel] at ih₁ ih₂ ⊢
    rw [hc.1, hc.2, RAMExpr.ops_redirectBank3, RAMExpr.ops_shiftRegs]
    split_ifs with hcond
    · obtain ⟨hinv1, hlo1, hs1, hm1⟩ := ih₁ a₁ a₂ hinv
      exact ⟨hinv1, by omega, by omega, max_le (le_sq_add_two_b3 (by omega))
        (hm1.trans (Nat.pow_le_pow_left (by omega) 2))⟩
    · obtain ⟨hinv2, hlo2, hs2, hm2⟩ := ih₂ a₁ a₂ hinv
      exact ⟨hinv2, by omega, by omega, max_le (le_sq_add_two_b3 (by omega))
        (hm2.trans (Nat.pow_le_pow_left (by omega) 2))⟩
  | forRange rIdx bound body ih =>
    intro a₁ a₂ hinv
    have ⟨hr, hfr, _, _⟩ := hinv
    have hb := RAMExpr.eval_redirectBank3_shiftRegs bound rOff lenReg3 inp₁ inp₂ a₁.regs a₂.regs
      hr (by rw [hfr lenReg3 hlenReg3, hlen3]) hlenNe
    dsimp [-ne_eq, RAMProg.embedSubBank3, RAMProg.redirectBank3, RAMProg.exec_ite,
      RAMProg.exec_forRange, RAMProg.exec_whileFuel] at ih ⊢
    rw [hb.1, hb.2, RAMExpr.ops_redirectBank3, RAMExpr.ops_shiftRegs]
    have hstep : ∀ i b₁ b₂, Inv b₁ b₂ →
        let (t₁, s₁, m₁) := body.exec inp₁ (b₁.setReg rIdx i)
        let (t₂, s₂, m₂) := (((body.shiftRegs rOff).sliceMem (.reg rSlice)).redirectBank3
          lenReg3 (.reg inBank3Reg)).exec inp₂ (b₂.setReg (rOff + rIdx) i)
        Inv t₁ t₂ ∧ s₁ ≤ s₂ ∧ s₂ ≤ 3 * s₁ ∧
          m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2 := by
      intro i b₁ b₂ ⟨hbr, hbfr, hbm, hbfm⟩
      apply ih (b₁.setReg rIdx i) (b₂.setReg (rOff + rIdx) i)
      refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, hbm, hbfm⟩
      · by_cases hxr : x = rIdx
        · subst hxr; simp
        · simp [hxr, hbr x]
      · have hne : x ≠ rOff + rIdx := by omega
        simp [hne, hbfr x hx]
    obtain ⟨hinv', hlo', hs', hm'⟩ :=
      execFor_embedSubBank3_aux Inv hstep (bound.eval inp₁ a₁.regs) 0 a₁ a₂ hinv
    exact ⟨hinv', by omega, by omega, max_le (le_sq_add_two_b3 (by omega))
      (hm'.trans (Nat.pow_le_pow_left (by omega) 2))⟩
  | whileFuel fuel cond body ih =>
    intro a₁ a₂ hinv
    have ⟨hr, hfr, _, _⟩ := hinv
    have hf := RAMExpr.eval_redirectBank3_shiftRegs fuel rOff lenReg3 inp₁ inp₂ a₁.regs a₂.regs
      hr (by rw [hfr lenReg3 hlenReg3, hlen3]) hlenNe
    dsimp [-ne_eq, RAMProg.embedSubBank3, RAMProg.redirectBank3, RAMProg.exec_ite,
      RAMProg.exec_forRange, RAMProg.exec_whileFuel] at ih ⊢
    rw [hf.1, hf.2, RAMExpr.ops_redirectBank3, RAMExpr.ops_shiftRegs]
    have hcond : ∀ b₁ b₂, Inv b₁ b₂ →
        ((cond.shiftRegs rOff).redirectBank3 lenReg3).eval inp₂ b₂.regs = cond.eval inp₁ b₁.regs ∧
        ((cond.shiftRegs rOff).redirectBank3 lenReg3).maxVal inp₂ b₂.regs =
          cond.maxVal inp₁ b₁.regs ∧
        ((cond.shiftRegs rOff).redirectBank3 lenReg3).ops = cond.ops := by
      intro b₁ b₂ ⟨hbr, hbfr, _, _⟩
      have hc := RAMExpr.eval_redirectBank3_shiftRegs cond rOff lenReg3 inp₁ inp₂ b₁.regs b₂.regs
        hbr (by rw [hbfr lenReg3 hlenReg3, hlen3]) hlenNe
      exact ⟨hc.1, hc.2, by rw [RAMExpr.ops_redirectBank3, RAMExpr.ops_shiftRegs]⟩
    obtain ⟨hinv', hlo', hs', hm'⟩ :=
      execWhile_embedSubBank3_aux Inv hcond ih (fuel.eval inp₁ a₁.regs) a₁ a₂ hinv
    exact ⟨hinv', by omega, by omega, max_le (le_sq_add_two_b3 (by omega))
      (hm'.trans (Nat.pow_le_pow_left (by omega) 2))⟩

/-! ### 2. Unrolled Register Save / Restore / Clear Helpers -/

/-- Save registers `rOff .. rOff + k - 1` into `mem[bank][regs[rBase] + 0 .. k - 1]`. -/
@[expose] def saveRegsProg (rOff rBase bank : ℕ) : ℕ → RAMProg
  | 0 => .skip
  | k + 1 =>
    .seq (saveRegsProg rOff rBase bank k)
      (.store (.lit bank) (.binOp .add (.reg rBase) (.lit k)) (.reg (rOff + k)))

@[simp] theorem saveRegsProg_zero (rOff rBase bank : ℕ) :
    saveRegsProg rOff rBase bank 0 = .skip := rfl
@[simp] theorem saveRegsProg_succ (rOff rBase bank k : ℕ) :
    saveRegsProg rOff rBase bank (k + 1) =
      .seq (saveRegsProg rOff rBase bank k)
        (.store (.lit bank) (.binOp .add (.reg rBase) (.lit k)) (.reg (rOff + k))) := rfl

theorem saveRegsProg_spec (rOff rBase bank : ℕ) (inp : RAMInput) (st : RAMState) (B : ℕ)
    (hB : ∀ r < rOff + B, r ≥ rOff → st.regs r ≤ B) :
    ∀ k ≤ B,
      let (st', s, m) := (saveRegsProg rOff rBase bank k).exec inp st
      st'.regs = st.regs ∧
      (∀ r < k, st'.mem bank (st.regs rBase + r) = st.regs (rOff + r)) ∧
      (∀ b a, (b ≠ bank ∨ a < st.regs rBase ∨ st.regs rBase + k ≤ a) →
        st'.mem b a = st.mem b a) ∧
      s = 2 * k ∧
      m ≤ max bank (max (st.regs rBase + k) B) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, fun _ h ↦ by omega, fun _ _ _ ↦ rfl, rfl, Nat.zero_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨hregs, hsaved, hpres, hs, hm⟩ := ih (by omega)
    dsimp [-ne_eq, saveRegsProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rcases hrun : (saveRegsProg rOff rBase bank k).exec inp st with ⟨st1, s1, m1⟩
    rw [hrun] at hregs hsaved hpres hs hm
    dsimp only at hregs hsaved hpres hs hm ⊢
    simp only [hregs]
    refine ⟨trivial, fun r hr ↦ ?_, fun b a hba ↦ ?_, by omega, ?_⟩
    · simp only [RAMState.setMem_eq]
      by_cases hrk : r = k
      · subst hrk; simp
      · have hne : st.regs rBase + r ≠ st.regs rBase + k := by omega
        simp only [hne, and_false, ↓reduceIte]
        exact hsaved r (by omega)
    · simp only [RAMState.setMem_eq]
      have hne : ¬ (b = bank ∧ a = st.regs rBase + k) := by omega
      simp only [hne, ↓reduceIte]
      exact hpres b a (by omega)
    · have hreg_le : st.regs (rOff + k) ≤ B := hB (rOff + k) (by omega) (by omega)
      omega

/-- Load registers `rOff .. rOff + k - 1` from `mem[bank][regs[rBase] + 0 .. k - 1]`. -/
@[expose] def loadRegsProg (rOff rBase bank : ℕ) : ℕ → RAMProg
  | 0 => .skip
  | k + 1 =>
    .seq (loadRegsProg rOff rBase bank k)
      (.load (rOff + k) (.lit bank) (.binOp .add (.reg rBase) (.lit k)))

@[simp] theorem loadRegsProg_zero (rOff rBase bank : ℕ) :
    loadRegsProg rOff rBase bank 0 = .skip := rfl
@[simp] theorem loadRegsProg_succ (rOff rBase bank k : ℕ) :
    loadRegsProg rOff rBase bank (k + 1) =
      .seq (loadRegsProg rOff rBase bank k)
        (.load (rOff + k) (.lit bank) (.binOp .add (.reg rBase) (.lit k))) := rfl

theorem loadRegsProg_spec (rOff rBase bank : ℕ) (hrBase : rBase < rOff)
    (inp : RAMInput) (st : RAMState) (B : ℕ)
    (hB : ∀ r < B, st.mem bank (st.regs rBase + r) ≤ B) :
    ∀ k ≤ B,
      let (st', s, m) := (loadRegsProg rOff rBase bank k).exec inp st
      st'.mem = st.mem ∧
      (∀ r < k, st'.regs (rOff + r) = st.mem bank (st.regs rBase + r)) ∧
      (∀ r, (r < rOff ∨ rOff + k ≤ r) → st'.regs r = st.regs r) ∧
      s = 2 * k ∧
      m ≤ max bank (max (st.regs rBase + k) B) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, fun _ h ↦ by omega, fun _ _ ↦ rfl, rfl, Nat.zero_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨hmem, hloaded, hpres, hs, hm⟩ := ih (by omega)
    dsimp [-ne_eq, loadRegsProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rcases hrun : (loadRegsProg rOff rBase bank k).exec inp st with ⟨st1, s1, m1⟩
    rw [hrun] at hmem hloaded hpres hs hm
    dsimp only at hmem hloaded hpres hs hm ⊢
    have hrb : st1.regs rBase = st.regs rBase := hpres rBase (Or.inl hrBase)
    simp only [hrb, hmem]
    refine ⟨trivial, fun r hr ↦ ?_, fun r hr ↦ ?_, by omega, ?_⟩
    · by_cases hrk : r = k
      · subst hrk; simp
      · have hne : rOff + r ≠ rOff + k := by omega
        simp only [RAMState.setReg_regs_ne _ hne]
        exact hloaded r (by omega)
    · have hne : r ≠ rOff + k := by omega
      simp only [RAMState.setReg_regs_ne _ hne]
      exact hpres r (by omega)
    · have hmem_le : st.mem bank (st.regs rBase + k) ≤ B := hB k (by omega)
      omega

/-- Zero out registers `rOff .. rOff + k - 1`. -/
@[expose] def clearRegsProg (rOff : ℕ) : ℕ → RAMProg
  | 0 => .skip
  | k + 1 => .seq (clearRegsProg rOff k) (.assign (rOff + k) (.lit 0))

@[simp] theorem clearRegsProg_zero (rOff : ℕ) :
    clearRegsProg rOff 0 = .skip := rfl
@[simp] theorem clearRegsProg_succ (rOff k : ℕ) :
    clearRegsProg rOff (k + 1) =
      .seq (clearRegsProg rOff k) (.assign (rOff + k) (.lit 0)) := rfl

theorem clearRegsProg_spec (rOff : ℕ) (inp : RAMInput) (st : RAMState) :
    ∀ k,
      let (st', s, m) := (clearRegsProg rOff k).exec inp st
      st'.mem = st.mem ∧
      (∀ r < k, st'.regs (rOff + r) = 0) ∧
      (∀ r, (r < rOff ∨ rOff + k ≤ r) → st'.regs r = st.regs r) ∧
      s = k ∧ m = 0 := by
  intro k
  induction k with
  | zero => exact ⟨rfl, fun _ h ↦ by omega, fun _ _ ↦ rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hmem, hzero, hpres, hs, hm⟩ := ih
    dsimp [-ne_eq, clearRegsProg, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rcases hrun : (clearRegsProg rOff k).exec inp st with ⟨st1, s1, m1⟩
    rw [hrun] at hmem hzero hpres hs hm
    dsimp only at hmem hzero hpres hs hm ⊢
    refine ⟨hmem, fun r hr ↦ ?_, fun r hr ↦ ?_, by omega, by omega⟩
    · by_cases hrk : r = k
      · subst hrk; simp
      · have hne : rOff + r ≠ rOff + k := by omega
        simp only [RAMState.setReg_regs_ne _ hne]
        exact hzero r (by omega)
    · have hne : r ≠ rOff + k := by omega
      simp only [RAMState.setReg_regs_ne _ hne]
      exact hpres r (by omega)

end

end Papers.arxiv_2101_01945
