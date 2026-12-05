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

public import Papers.arxiv_2101_01945.GraphTraversal
public import Papers.arxiv_2101_01945.ThompsonRAM

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 2.3 (`constructNFAProposition`): Linear-Time Word-RAM Thompson NFA
-/

public section

namespace Papers.arxiv_2101_01945

private theorem concat_edges_iff {Sym : Type*} [Fintype Sym]
    (degB lbl1B dst1B lbl2B dst2B p : ℕ) (α₁ α₂ : RE Sym) (stA stB stF : RAMState)
    (h3_to_B : ∀ s c t,
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB s c t ∨
        (s = 2 * p ∧ c = 0 ∧ t = 2 * (p + 1)) ∨
        (s = 2 * (p + 1) + 1 ∧ c = 0 ∧ t = 2 * (p + 1 + α₁.nodeCount)) ∨
        (s = 2 * (p + 1 + α₁.nodeCount) + 1 ∧ c = 0 ∧ t = 2 * p + 1))
    (hB_zero : ∀ s < 2, stB.mem degB (2 * p + s) = 0)
    (hB_eq_A : ∀ s, 2 * (p + 1 + α₁.nodeCount) ≤ s →
      s < 2 * (p + 1 + α₁.nodeCount + α₂.nodeCount) →
      stB.mem degB s = stA.mem degB s ∧ stB.mem lbl1B s = stA.mem lbl1B s ∧
      stB.mem dst1B s = stA.mem dst1B s ∧ stB.mem lbl2B s = stA.mem lbl2B s ∧
      stB.mem dst2B s = stA.mem dst2B s)
    (hB_edge : ∀ s < 2 * α₁.nodeCount, ∀ (c : Option Sym) (t : ℕ),
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB (2 * (p + 1) + s) (optionCode c).val t ↔
        ∃ t', t' < 2 * α₁.nodeCount ∧ t = 2 * (p + 1) + t' ∧
          (s, c, t') ∈ (ThompsonRaw.ofRE α₁).edges)
    (hA_edge : ∀ s < 2 * α₂.nodeCount, ∀ (c : Option Sym) (t : ℕ),
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA
          (2 * (p + 1 + α₁.nodeCount) + s) (optionCode c).val t ↔
        ∃ t', t' < 2 * α₂.nodeCount ∧ t = 2 * (p + 1 + α₁.nodeCount) + t' ∧
          (s, c, t') ∈ (ThompsonRaw.ofRE α₂).edges) :
    ∀ s < 2 * (RE.concat α₁ α₂).nodeCount, ∀ (c : Option Sym) (t : ℕ),
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF (2 * p + s) (optionCode c).val t ↔
        ∃ t', t' < 2 * (RE.concat α₁ α₂).nodeCount ∧ t = 2 * p + t' ∧
          (s, c, t') ∈ (ThompsonRaw.ofRE (RE.concat α₁ α₂)).edges := by
  have hnc : (RE.concat α₁ α₂).nodeCount = 1 + α₁.nodeCount + α₂.nodeCount := rfl
  have hnc1 : 1 ≤ α₁.nodeCount := α₁.one_le_nodeCount
  have hnc2 : 1 ≤ α₂.nodeCount := α₂.one_le_nodeCount
  have hstart1 : (ThompsonRaw.ofRE α₁).start = 0 := ThompsonRaw.ofRE_start α₁
  have hfinal1 : (ThompsonRaw.ofRE α₁).final = 1 := ThompsonRaw.ofRE_final α₁
  have hnum1 : (ThompsonRaw.ofRE α₁).numStates = 2 * α₁.nodeCount :=
    ThompsonRaw.ofRE_numStates α₁
  have hstart2 : (ThompsonRaw.ofRE α₂).start = 0 := ThompsonRaw.ofRE_start α₂
  have hfinal2 : (ThompsonRaw.ofRE α₂).final = 1 := ThompsonRaw.ofRE_final α₂
  have hnum2 : (ThompsonRaw.ofRE α₂).numStates = 2 * α₂.nodeCount :=
    ThompsonRaw.ofRE_numStates α₂
  intro s hs c t
  rw [h3_to_B]
  simp only [
    ThompsonRaw.ofRE_edges_concat, List.mem_cons, List.mem_append,
    List.mem_map, hstart1, hfinal1, hstart2, hfinal2, hnum1]
  by_cases hs2 : s < 2
  · have hB_no : ¬ hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB (2 * p + s)
        (optionCode c).val t := by
      simp [hasThompsonEdge_iff, hB_zero s hs2]
    simp only [hB_no, false_or]
    constructor
    · rintro (⟨h1e, hc0, rfl⟩ | ⟨h1e, _, _⟩ | ⟨h1e, _, _⟩)
      · have hc : c = none := optionCode.injective (Fin.ext (by simpa using hc0))
        exact ⟨2, by omega, by omega, Or.inl (by ext <;> simp [hc]; omega)⟩
      · omega
      · omega
    · rintro ⟨t', _, rfl, he⟩
      rcases he with he | he | he | ⟨e₀, _, heq⟩ | ⟨e₀, _, heq⟩
      · rcases Prod.mk.inj he with ⟨hs0, he'⟩
        rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
        exact Or.inl ⟨by omega, by simp, by omega⟩
      · rcases Prod.mk.inj he with ⟨hs3, _⟩; omega
      · rcases Prod.mk.inj he with ⟨hs3, _⟩; omega
      · rcases Prod.mk.inj heq with ⟨hsge, _⟩; omega
      · rcases Prod.mk.inj heq with ⟨hsge, _⟩; omega
  · by_cases hmid : s < 2 + 2 * α₁.nodeCount
    · have hidx_s : 2 * p + s = 2 * (p + 1) + (s - 2) := by omega
      rw [hidx_s, hB_edge (s - 2) (by omega) c t]
      constructor
      · rintro (⟨t', ht', rfl, he⟩ | ⟨h1e, _, _⟩ | ⟨h1e, hc0, rfl⟩ | ⟨h1e, _, _⟩)
        · refine ⟨2 + t', by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inl
            ⟨(s - 2, c, t'), he, ?_⟩)))⟩
          simp; omega
        · omega
        · have hc : c = none := optionCode.injective (Fin.ext (by simpa using hc0))
          exact ⟨2 + 2 * α₁.nodeCount, by omega, by omega,
            Or.inr (Or.inl (by ext <;> simp [hc]; omega))⟩
        · omega
      · rintro ⟨t', _, rfl, he⟩
        rcases he with he | he | he | ⟨⟨a0, c0, b0⟩, he₀, heq⟩ | ⟨⟨a0, c0, b0⟩, _, heq⟩
        · rcases Prod.mk.inj he with ⟨hs0, _⟩; omega
        · rcases Prod.mk.inj he with ⟨hs3, he'⟩
          rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by simp, by omega⟩))
        · rcases Prod.mk.inj he with ⟨hs3, _⟩; omega
        · dsimp only at heq
          rcases Prod.mk.inj heq with ⟨ha0, he'⟩
          rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
          have hb0 := (ThompsonRaw.ofRE α₁).hedges _ he₀
          rw [hnum1] at hb0; dsimp only at hb0
          exact Or.inl ⟨b0, hb0.2, by omega, by rw [show s - 2 = a0 by omega]; exact he₀⟩
        · dsimp only at heq; rcases Prod.mk.inj heq with ⟨ha0, _⟩; omega
    · have hidx_s : 2 * p + s = 2 * (p + 1 + α₁.nodeCount) + (s - (2 + 2 * α₁.nodeCount)) := by
        omega
      have hBA : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB (2 * p + s)
          (optionCode c).val t ↔
          hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA (2 * p + s)
            (optionCode c).val t := by
        have h := hB_eq_A (2 * p + s) (by omega) (by omega)
        simp [hasThompsonEdge_iff, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
      rw [hBA, hidx_s, hA_edge (s - (2 + 2 * α₁.nodeCount)) (by omega) c t]
      constructor
      · rintro (⟨t', ht', rfl, he⟩ | ⟨h1e, _, _⟩ | ⟨h1e, _, _⟩ | ⟨h1e, hc0, rfl⟩)
        · refine ⟨2 + 2 * α₁.nodeCount + t', by omega, by omega,
            Or.inr (Or.inr (Or.inr (Or.inr ⟨(s - (2 + 2 * α₁.nodeCount), c, t'), he, ?_⟩)))⟩
          simp; omega
        · omega
        · omega
        · have hc : c = none := optionCode.injective (Fin.ext (by simpa using hc0))
          exact ⟨1, by omega, by omega, Or.inr (Or.inr (Or.inl (by ext <;> simp [hc]; omega)))⟩
      · rintro ⟨t', _, rfl, he⟩
        rcases he with he | he | he | ⟨⟨a0, c0, b0⟩, he₀, heq⟩ | ⟨⟨a0, c0, b0⟩, he₀, heq⟩
        · rcases Prod.mk.inj he with ⟨hs0, _⟩; omega
        · rcases Prod.mk.inj he with ⟨hs3, _⟩; omega
        · rcases Prod.mk.inj he with ⟨hs3, he'⟩
          rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr ⟨by omega, by simp, by omega⟩))
        · dsimp only at heq
          rcases Prod.mk.inj heq with ⟨ha0, _⟩
          have hb0 := (ThompsonRaw.ofRE α₁).hedges _ he₀
          rw [hnum1] at hb0; dsimp only at hb0; omega
        · dsimp only at heq
          rcases Prod.mk.inj heq with ⟨ha0, he'⟩
          rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
          have hb0 := (ThompsonRaw.ofRE α₂).hedges _ he₀
          rw [hnum2] at hb0; dsimp only at hb0
          exact Or.inl ⟨b0, hb0.2, by omega,
            by rw [show s - (2 + 2 * α₁.nodeCount) = a0 by omega]; exact he₀⟩

private theorem concat_step1
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB K L p sp p1 p2 : ℕ)
    (hrK : rK < rOff) (hrL : rL < rOff)
    (hb_disj : [degB, lbl1B, dst1B, lbl2B, dst2B, stkB].Nodup)
    (inp : RAMInput) (stB : RAMState)
    (hp1 : p < p1) (hp12 : p1 < p2) (hp2L : p2 < L) (hspL : sp + 2 ≤ L)
    (hB_rK : stB.regs rK = K) (hB_rL : stB.regs rL = L)
    (hB_sp : stB.regs rOff = sp + 2)
    (hB_top : stB.mem stkB (sp + 1) = p1) (hB_stk_sp : stB.mem stkB sp = p2)
    (htok0 : inp.read tokBank p = K + 1)
    (hB_degP : stB.mem degB (2 * p) = 0)
    (hB_degR1 : stB.mem degB (2 * p1 + 1) ≤ 1)
    (hB_degS1 : stB.mem degB (2 * p2 + 1) ≤ 1) :
    let body := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
    let BMax := max (max (2 * L) (K + 3))
      (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB 2))))))
    ∃ stF s1 m1,
      RAMProg.execFor (rOff + 1) (body.exec inp) 1 (L - (p + 1)) stB = (stF, s1, m1) ∧
      stF.regs rOff = sp + 1 ∧ stF.mem stkB sp = p ∧
      (∀ i < sp, stF.mem stkB i = stB.mem stkB i) ∧
      (∀ r < rOff, stF.regs r = stB.regs r) ∧
      (∀ b, b ≠ degB → b ≠ lbl1B → b ≠ dst1B → b ≠ lbl2B → b ≠ dst2B → b ≠ stkB →
        ∀ x, stF.mem b x = stB.mem b x) ∧
      (∀ s, s ≠ 2 * p → s ≠ 2 * p1 + 1 → s ≠ 2 * p2 + 1 →
        stF.mem degB s = stB.mem degB s ∧ stF.mem lbl1B s = stB.mem lbl1B s ∧
        stF.mem dst1B s = stB.mem dst1B s ∧ stF.mem lbl2B s = stB.mem lbl2B s ∧
        stF.mem dst2B s = stB.mem dst2B s) ∧
      stF.mem degB (2 * p) = 1 ∧
      stF.mem degB (2 * p1 + 1) ≤ 2 ∧ stF.mem degB (2 * p2 + 1) ≤ 2 ∧
      (∀ s c t, hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB s c t ∨
        (s = 2 * p ∧ c = 0 ∧ t = 2 * p1) ∨
        (s = 2 * p1 + 1 ∧ c = 0 ∧ t = 2 * p2) ∨
        (s = 2 * p2 + 1 ∧ c = 0 ∧ t = 2 * p + 1)) ∧
      s1 ≤ 75 ∧ m1 ≤ BMax := by
  have hb5 : [degB, lbl1B, dst1B, lbl2B, dst2B].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hb_disj ⊢
    tauto
  have hstk_ne : stkB ≠ degB ∧ stkB ≠ lbl1B ∧ stkB ≠ dst1B ∧ stkB ≠ lbl2B ∧ stkB ≠ dst2B := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
      List.nodup_nil, not_false_eq_true, and_true] at hb_disj
    refine ⟨hb_disj.1.2.2.2.2.symm, hb_disj.2.1.2.2.2.symm, hb_disj.2.2.1.2.2.symm,
      hb_disj.2.2.2.1.2.symm, hb_disj.2.2.2.2.symm⟩
  let body := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
  set BMax := max (max (2 * L) (K + 3))
    (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB 2))))))
  have hdegB_le : degB ≤ BMax := (le_max_left _ _).trans (le_max_right _ _)
  have hl1B_le : lbl1B ≤ BMax :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hd1B_le : dst1B ≤ BMax :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _)
  have hl2B_le : lbl2B ≤ BMax :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans (le_max_right _ _)
  have hd2B_le : dst2B ≤ BMax :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans
      (le_max_right _ _)
  have hstkB_le : stkB ≤ BMax :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))).trans (le_max_right _ _)
  have h2_le : 2 ≤ BMax :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))).trans (le_max_right _ _)
  have hB_leaf : ∀ x, x ≤ max (2 * L) (K + 3) → x ≤ BMax := fun _ hx ↦ hx.trans (le_max_left _ _)
  have hp_calc : L - 1 - (L - (p + 1)) = p := by omega
  set st0 := ((((((stB.setReg (rOff + 1) (L - (p + 1))).setReg (rOff + 2) p).setReg
    (rOff + 7) (2 * p)).setReg (rOff + 3) (K + 1)).setReg rOff (sp + 1)).setReg
    (rOff + 4) p1).setReg rOff sp
  set st0' := st0.setReg (rOff + 5) p2
  have h0'_r7 : st0'.regs (rOff + 7) = 2 * p := by simp [st0', st0]
  have h0'_r4 : st0'.regs (rOff + 4) = p1 := by simp [st0', st0]
  have h0'_r5 : st0'.regs (rOff + 5) = p2 := by simp [st0']
  have h0'_r2 : st0'.regs (rOff + 2) = p := by simp [st0', st0]
  have h0'_r0 : st0'.regs rOff = sp := by simp [st0', st0]
  have hst0'_mem : ∀ b a, st0'.mem b a = stB.mem b a := fun _ _ ↦ by simp [st0', st0]
  let add1 := addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
    (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have he1 := addThompsonEdge_spec (.reg (rOff + 7)) (.lit 0)
    (.binOp .mul (.lit 2) (.reg (rOff + 4))) (rOff + 6) degB lbl1B dst1B lbl2B dst2B hb5
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ regs v ↦ by simp [Function.update])
    inp st0' (by simp [h0'_r7, hst0'_mem, hB_degP])
  rcases ha1 : add1.exec inp st0' with ⟨st1, sa1, ma1⟩
  rw [show (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
    (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st0' = (st1, sa1, ma1) from ha1] at he1
  dsimp [-ne_eq] at he1
  rw [h0'_r7, h0'_r4] at he1
  rcases he1 with ⟨h1_deg, h1_othS, h1_edge, h1_othB, h1_reg, hsa1, hma1⟩
  have h1_r7 : st1.regs (rOff + 7) = 2 * p := (h1_reg _ (by omega)).trans h0'_r7
  have h1_r4 : st1.regs (rOff + 4) = p1 := (h1_reg _ (by omega)).trans h0'_r4
  have h1_r5 : st1.regs (rOff + 5) = p2 := (h1_reg _ (by omega)).trans h0'_r5
  have h1_degR1 : st1.mem degB (2 * p1 + 1) ≤ 1 := by
    rw [(h1_othS _ (by omega)).1, hst0'_mem]; exact hB_degR1
  let add2 := addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
    (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 5))) (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have he2 := addThompsonEdge_spec (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
    (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 5))) (rOff + 6) degB lbl1B dst1B lbl2B dst2B hb5
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ regs v ↦ by simp [Function.update])
    inp st1 (by simp [h1_r4, h1_degR1])
  rcases ha2 : add2.exec inp st1 with ⟨st2, sa2, ma2⟩
  rw [show (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
    (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 5))) (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec
    inp st1 = (st2, sa2, ma2) from ha2] at he2
  dsimp [-ne_eq] at he2
  rw [h1_r4, h1_r5] at he2
  rcases he2 with ⟨h2_deg, h2_othS, h2_edge, h2_othB, h2_reg, hsa2, hma2⟩
  have h2_r7 : st2.regs (rOff + 7) = 2 * p := (h2_reg _ (by omega)).trans h1_r7
  have h2_r5 : st2.regs (rOff + 5) = p2 := (h2_reg _ (by omega)).trans h1_r5
  have h2_degS1 : st2.mem degB (2 * p2 + 1) ≤ 1 := by
    rw [(h2_othS _ (by omega)).1, (h1_othS _ (by omega)).1, hst0'_mem]; exact hB_degS1
  let add3 := addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have he3 := addThompsonEdge_spec (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B hb5
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ regs v ↦ by simp [Function.update])
    inp st2 (by simp [h2_r5, h2_degS1])
  rcases ha3 : add3.exec inp st2 with ⟨st3, sa3, ma3⟩
  rw [show (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec
    inp st2 = (st3, sa3, ma3) from ha3] at he3
  dsimp [-ne_eq] at he3
  rw [h2_r5, h2_r7] at he3
  rcases he3 with ⟨h3_deg, h3_othS, h3_edge, h3_othB, h3_reg, hsa3, hma3⟩
  have h3_r0 : st3.regs rOff = sp :=
    (h3_reg _ (by omega)).trans ((h2_reg _ (by omega)).trans ((h1_reg _ (by omega)).trans h0'_r0))
  have h3_r2 : st3.regs (rOff + 2) = p :=
    (h3_reg _ (by omega)).trans ((h2_reg _ (by omega)).trans ((h1_reg _ (by omega)).trans h0'_r2))
  set stF := (st3.setMem stkB sp p).setReg rOff (sp + 1)
  have hma1_le : ma1 ≤ BMax := hma1.trans (max_le
    (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
      (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
            (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hma2_le : ma2 ≤ BMax := hma2.trans (max_le
    (max_le (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
      (max_le (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))
        (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))
      (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
            (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hma3_le : ma3 ≤ BMax := hma3.trans (max_le
    (max_le (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
      (max_le (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))
        (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))
      (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
            (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hstep1 : ∃ s1 m1, RAMProg.execFor (rOff + 1) (body.exec inp) 1 (L - (p + 1)) stB =
      (stF, s1, m1) ∧ s1 ≤ 25 + sa1 + sa2 + sa3 ∧ m1 ≤ BMax := by
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ, body]
    rw [buildThompsonBody_exec_concat tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      hrK inp (stB.setReg (rOff + 1) (L - (p + 1))) K L (L - (p + 1)) p sp p1 p2
      (by simp [RAMState.setReg_regs_ne _ (by clear * - hrK; omega : rK ≠ rOff + 1), hB_rK])
      (by simp [RAMState.setReg_regs_ne _ (by clear * - hrL; omega : rL ≠ rOff + 1), hB_rL])
      (by simp) (by simp [hB_sp]) (by simp [hB_top]) (by simp [hB_stk_sp]) hp_calc htok0]
    dsimp only
    rw [show (((((((stB.setReg (rOff + 1) (L - (p + 1))).setReg (rOff + 2) p).setReg
      (rOff + 7) (2 * p)).setReg (rOff + 3) (K + 1)).setReg rOff (sp + 1)).setReg
      (rOff + 4) p1).setReg rOff sp).setReg (rOff + 5) p2 = st0' from rfl,
      show (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
        (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st0' = (st1, sa1, ma1) from ha1]
    dsimp only
    rw [show (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
        (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 5))) (rOff + 6) degB lbl1B dst1B lbl2B
        dst2B).exec inp st1 = (st2, sa2, ma2) from ha2]
    dsimp only
    rw [show (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1))
        (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B
        dst2B).exec inp st2 = (st3, sa3, ma3) from ha3]
    dsimp only
    rw [h3_r0, h3_r2]
    refine ⟨_, _, rfl, by clear * -; omega, ?_⟩
    simp only [max_le_iff]
    repeat' constructor
    all_goals first
      | exact hma1_le | exact hma2_le | exact hma3_le | exact hstkB_le
      | exact Nat.zero_le _ | exact hB_leaf _ (by clear * - hp1 hp12 hp2L hspL; omega)
  rcases hstep1 with ⟨s1, m1, hstep1, hs1, hm1⟩
  have hstF_mem_eq : ∀ b, b ≠ stkB → ∀ a, stF.mem b a = st3.mem b a := fun b hb a ↦ by
    simp [stF, RAMState.setReg_mem, RAMState.setMem_eq, hb]
  refine ⟨stF, s1, m1, hstep1, by simp [stF], by simp [stF, RAMState.setMem_eq], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, by clear * - hs1 hsa1 hsa2 hsa3; omega, hm1⟩
  · intro i hi
    simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq, show i ≠ sp by clear * - hi; omega,
      and_false, ↓reduceIte]
    rw [h3_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2,
      h2_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2,
      h1_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2, hst0'_mem]
  · intro r hr
    simp only [stF, RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff),
      RAMState.setMem_regs]
    rw [h3_reg r (by clear * - hr; omega), h2_reg r (by clear * - hr; omega),
      h1_reg r (by clear * - hr; omega)]
    simp only [st0', st0,
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 5),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 4),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 7),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 2),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 1)]
  · intro b hb1 hb2 hb3 hb4 hb5' hb6 x
    rw [hstF_mem_eq b hb6, h3_othB b hb1 hb2 hb3 hb4 hb5', h2_othB b hb1 hb2 hb3 hb4 hb5',
      h1_othB b hb1 hb2 hb3 hb4 hb5', hst0'_mem]
  · intro s hne1 hne2 hne3
    simp only [hstF_mem_eq _ hstk_ne.1.symm, hstF_mem_eq _ hstk_ne.2.1.symm,
      hstF_mem_eq _ hstk_ne.2.2.1.symm, hstF_mem_eq _ hstk_ne.2.2.2.1.symm,
      hstF_mem_eq _ hstk_ne.2.2.2.2.symm]
    rw [(h3_othS s hne3).1, (h3_othS s hne3).2.1, (h3_othS s hne3).2.2.1,
      (h3_othS s hne3).2.2.2.1, (h3_othS s hne3).2.2.2.2,
      (h2_othS s hne2).1, (h2_othS s hne2).2.1, (h2_othS s hne2).2.2.1,
      (h2_othS s hne2).2.2.2.1, (h2_othS s hne2).2.2.2.2,
      (h1_othS s hne1).1, (h1_othS s hne1).2.1, (h1_othS s hne1).2.2.1,
      (h1_othS s hne1).2.2.2.1, (h1_othS s hne1).2.2.2.2]
    simp only [hst0'_mem, and_self]
  · rw [hstF_mem_eq _ hstk_ne.1.symm, (h3_othS _ (by clear * - hp1 hp12; omega)).1,
      (h2_othS _ (by clear * - hp1; omega)).1, h1_deg, hst0'_mem, hB_degP]
  · rw [hstF_mem_eq _ hstk_ne.1.symm, (h3_othS _ (by clear * - hp12; omega)).1, h2_deg]
    clear * - h1_degR1; omega
  · rw [hstF_mem_eq _ hstk_ne.1.symm, h3_deg]; clear * - h2_degS1; omega
  · intro s c t
    have hF3 : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st3 s c t := by
      simp [hasThompsonEdge_iff, hstF_mem_eq _ hstk_ne.1.symm, hstF_mem_eq _ hstk_ne.2.1.symm,
        hstF_mem_eq _ hstk_ne.2.2.1.symm, hstF_mem_eq _ hstk_ne.2.2.2.1.symm,
        hstF_mem_eq _ hstk_ne.2.2.2.2.symm]
    have h0B : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st0' s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB s c t := by
      simp [hasThompsonEdge_iff, hst0'_mem]
    rw [hF3, h3_edge, h2_edge, h1_edge, h0B]
    simp only [or_assoc]

theorem buildThompson_slice_concat {Sym : Type*} [Fintype Sym]
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (hrK : rK < rOff) (hrL : rL < rOff)
    (hb_disj : [degB, lbl1B, dst1B, lbl2B, dst2B, stkB].Nodup)
    (inp : RAMInput) (L : ℕ) (α₁ α₂ : RE Sym)
    (ih₁ : ThompsonSliceSpec tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB inp L α₁)
    (ih₂ : ThompsonSliceSpec tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB inp L α₂) :
    ThompsonSliceSpec (Sym := Sym) tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      inp L (RE.concat α₁ α₂) := by
  simp only [ThompsonSliceSpec_iff] at ih₁ ih₂ ⊢
  have hnc1 : 1 ≤ α₁.nodeCount := α₁.one_le_nodeCount
  have hnc2 : 1 ≤ α₂.nodeCount := α₂.one_le_nodeCount
  set K := Fintype.card Sym + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  set body := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
  intro p sp st hpL htok hrK_eq hrL_eq hrSP_eq hspL hdeg0
  have hnc : (RE.concat α₁ α₂).nodeCount = 1 + α₁.nodeCount + α₂.nodeCount := rfl
  set p1 := p + 1
  set p2 := p + 1 + α₁.nodeCount
  have hi1 : L - (p2 + α₂.nodeCount) + α₂.nodeCount = L - (p1 + α₁.nodeCount) := by omega
  have hi2 : L - (p2 + α₂.nodeCount) + (α₂.nodeCount + α₁.nodeCount) = L - (p + 1) := by omega
  have hsplit : (RE.concat α₁ α₂).nodeCount = (α₂.nodeCount + α₁.nodeCount) + 1 := by omega
  have hidx_eq : L - (p + (RE.concat α₁ α₂).nodeCount) = L - (p2 + α₂.nodeCount) := by omega
  have htok2 : ∀ i < α₂.nodeCount, inp.read tokBank (p2 + i) = α₂.toPrefixTokens.getD i 0 := by
    intro i hi
    have := htok (1 + α₁.nodeCount + i) (by omega)
    have hidx : p + (1 + α₁.nodeCount + i) = p2 + i := by omega
    rw [hidx] at this
    rw [this]
    simp only [
      RE.toPrefixTokens_concat, List.getD_eq_getElem?_getD]
    have hlen1 := α₁.length_toPrefixTokens
    have h1 : (1 + α₁.nodeCount + i) = (α₁.nodeCount + i) + 1 := by omega
    rw [h1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    congr 2; omega
  have htok1 : ∀ i < α₁.nodeCount, inp.read tokBank (p1 + i) = α₁.toPrefixTokens.getD i 0 := by
    intro i hi
    have := htok (i + 1) (by omega)
    have hidx : p + (i + 1) = p1 + i := by omega
    rw [hidx] at this
    rw [this]
    simp only [
      RE.toPrefixTokens_concat, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ]
    have hlen1 := α₁.length_toPrefixTokens
    rw [List.getElem?_append_left (by omega)]
  have htok0 : inp.read tokBank p = K + 1 := by
    have := htok 0 (by omega)
    simpa [K] using this
  -- Step A: run IH on α₂ at p2
  have hsub2 := ih₂ p2 sp st (by omega) htok2 hrK_eq hrL_eq hrSP_eq (by omega)
    (fun s hs1 hs2 ↦ hdeg0 s (by omega) (by omega))
  rcases hA : RAMProg.execFor (rOff + 1) (body.exec inp) α₂.nodeCount
      (L - (p2 + α₂.nodeCount)) st with ⟨stA, sA, mA⟩
  rw [hA] at hsub2; dsimp only at hsub2
  rcases hsub2 with ⟨hA_sp, hA_top, hA_stk, hA_reg, hA_othB, hA_othS, hA_deg2, hA_degF,
    hA_edge, hA_bnds, hsA, hmA⟩
  -- Step B: run IH on α₁ at p1
  have hsub1 := ih₁ p1 (sp + 1) stA (by omega) htok1 ((hA_reg rK hrK).trans hrK_eq)
    ((hA_reg rL hrL).trans hrL_eq) hA_sp (by omega)
    (fun s hs1 hs2 ↦ by
      rw [(hA_othS s (Or.inl (by omega))).1]
      exact hdeg0 s (by omega) (by omega))
  rcases hB : RAMProg.execFor (rOff + 1) (body.exec inp) α₁.nodeCount
      (L - (p1 + α₁.nodeCount)) stA with ⟨stB, sB, mB⟩
  rw [hB] at hsub1; dsimp only at hsub1
  rcases hsub1 with ⟨hB_sp, hB_top, hB_stk, hB_reg, hB_othB, hB_othS, hB_deg2, hB_degF,
    hB_edge, hB_bnds, hsB, hmB⟩
  -- Step C: 1 step at token p (concat) via concat_step1
  have hB_degP : stB.mem degB (2 * p) = 0 := by
    rw [(hB_othS (2 * p) (Or.inl (by omega))).1, (hA_othS (2 * p) (Or.inl (by omega))).1]
    exact hdeg0 (2 * p) le_rfl (by omega)
  have hB_degS1 : stB.mem degB (2 * p2 + 1) ≤ 1 := by
    rw [(hB_othS (2 * p2 + 1) (Or.inr (by omega))).1]; exact hA_degF
  obtain ⟨stF, s1, m1, hstep1, hF_sp, hF_top, hF_stk, hF_reg, hF_othB, hF_othS,
      hF_degP, hF_degR1, hF_degS1, hF_edge, hs1, hm1⟩ :=
    concat_step1 tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB K L p sp p1 p2
      hrK hrL hb_disj inp stB (by omega) (by omega) (by omega) (by omega)
      ((hB_reg rK hrK).trans ((hA_reg rK hrK).trans hrK_eq))
      ((hB_reg rL hrL).trans ((hA_reg rL hrL).trans hrL_eq))
      hB_sp hB_top ((hB_stk sp (by omega)).trans hA_top) htok0 hB_degP hB_degF hB_degS1
  have hcomb1 := RAMProg.execFor_add (rOff + 1) (body.exec inp) α₂.nodeCount α₁.nodeCount
    (L - (p2 + α₂.nodeCount)) st
  rw [hA] at hcomb1; dsimp only at hcomb1
  rw [hi1, hB] at hcomb1; dsimp only at hcomb1
  have hcomb2 := RAMProg.execFor_add (rOff + 1) (body.exec inp) (α₂.nodeCount + α₁.nodeCount) 1
    (L - (p2 + α₂.nodeCount)) st
  rw [hcomb1] at hcomb2; dsimp only at hcomb2
  rw [hi2, hstep1] at hcomb2; dsimp only at hcomb2
  rw [hidx_eq, hsplit, hcomb2]; dsimp only
  clear hA hB hstep1 hcomb1 hcomb2 ih₁ ih₂ body
  have hB_eq_A_on_p2 : ∀ s, 2 * p2 ≤ s → s < 2 * (p2 + α₂.nodeCount) →
      stB.mem degB s = stA.mem degB s ∧ stB.mem lbl1B s = stA.mem lbl1B s ∧
      stB.mem dst1B s = stA.mem dst1B s ∧ stB.mem lbl2B s = stA.mem lbl2B s ∧
      stB.mem dst2B s = stA.mem dst2B s := fun s hs1 _ ↦ hB_othS s (Or.inr (by omega))
  refine ⟨hF_sp, hF_top, fun i hi ↦ (hF_stk i hi).trans ((hB_stk i (by omega)).trans (hA_stk i hi)),
    fun r hr ↦ (hF_reg r hr).trans ((hB_reg r hr).trans (hA_reg r hr)),
    fun b hb1 hb2 hb3 hb4 hb5' hb6 x ↦
      (hF_othB b hb1 hb2 hb3 hb4 hb5' hb6 x).trans
        ((hB_othB b hb1 hb2 hb3 hb4 hb5' hb6 x).trans (hA_othB b hb1 hb2 hb3 hb4 hb5' hb6 x)),
    ?_, ?_, ?_, ?_, ?_, by omega, max_le (max_le hmA hmB) hm1⟩
  · intro s hs
    have hf := hF_othS s (by omega) (by omega) (by omega)
    have hb := hB_othS s (by omega)
    have ha := hA_othS s (by omega)
    exact ⟨hf.1.trans (hb.1.trans ha.1), hf.2.1.trans (hb.2.1.trans ha.2.1),
      hf.2.2.1.trans (hb.2.2.1.trans ha.2.2.1), hf.2.2.2.1.trans (hb.2.2.2.1.trans ha.2.2.2.1),
      hf.2.2.2.2.trans (hb.2.2.2.2.trans ha.2.2.2.2)⟩
  · intro s hs1 hs2
    by_cases h3s : s = 2 * p2 + 1
    · subst h3s; exact hF_degS1
    · by_cases h2s : s = 2 * p1 + 1
      · subst h2s; exact hF_degR1
      · by_cases h1s : s = 2 * p
        · subst h1s; omega
        · rw [(hF_othS s h1s h2s h3s).1]
          by_cases hmid : s < 2 * p1
          · rw [(hB_othS s (Or.inl hmid)).1, (hA_othS s (Or.inl (by omega))).1,
              hdeg0 s hs1 (by omega)]
            omega
          · by_cases hmid2 : s < 2 * p2
            · exact hB_deg2 s (by omega) (by omega)
            · rw [(hB_othS s (Or.inr (by omega))).1]; exact hA_deg2 s (by omega) (by omega)
  · rw [(hF_othS _ (by omega) (by omega) (by omega)).1, (hB_othS _ (Or.inl (by omega))).1,
      (hA_othS _ (Or.inl (by omega))).1, hdeg0 (2 * p + 1) (by omega) (by omega)]
    omega
  · rw [show (α₂.nodeCount + α₁.nodeCount) + 1 = (RE.concat α₁ α₂).nodeCount by omega]
    exact concat_edges_iff degB lbl1B dst1B lbl2B dst2B p α₁ α₂ stA stB stF hF_edge
      (fun s hs2 ↦ by
        rw [(hB_othS _ (Or.inl (by omega))).1, (hA_othS _ (Or.inl (by omega))).1]
        exact hdeg0 (2 * p + s) (by omega) (by omega))
      hB_eq_A_on_p2 hB_edge hA_edge
  · intro s hs
    have hmem_bnd : ∀ c t, hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF (2 * p + s) c t →
        c < K ∧ t < 2 * (p + ((α₂.nodeCount + α₁.nodeCount) + 1)) := by
      intro c t he
      rw [hF_edge] at he
      rcases he with heB | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · by_cases hs2 : s < 2
        · have hd0s : stB.mem degB (2 * p + s) = 0 := by
            rw [(hB_othS _ (Or.inl (by omega))).1, (hA_othS _ (Or.inl (by omega))).1]
            exact hdeg0 (2 * p + s) (by omega) (by omega)
          simp [hasThompsonEdge_iff, hd0s] at heB
        · by_cases hmid : s < 2 + 2 * α₁.nodeCount
          · have hidx_s : 2 * p + s = 2 * p1 + (s - 2) := by omega
            rw [hidx_s] at heB
            have hb := hB_bnds (s - 2) (by omega)
            rcases heB with ⟨h1, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
            · exact ⟨(hb.1 h1).1, by have := (hb.1 h1).2; omega⟩
            · exact ⟨(hb.2 h2).1, by have := (hb.2 h2).2; omega⟩
          · have h := hB_eq_A_on_p2 (2 * p + s) (by omega) (by omega)
            have heA : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA (2 * p + s) c t := by
              simpa [hasThompsonEdge_iff, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] using heB
            have hidx_s : 2 * p + s = 2 * p2 + (s - (2 + 2 * α₁.nodeCount)) := by omega
            rw [hidx_s] at heA
            have hb := hA_bnds (s - (2 + 2 * α₁.nodeCount)) (by omega)
            rcases heA with ⟨h1, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
            · exact ⟨(hb.1 h1).1, by have := (hb.1 h1).2; omega⟩
            · exact ⟨(hb.2 h2).1, by have := (hb.2 h2).2; omega⟩
      · exact ⟨hK_pos, by omega⟩
      · exact ⟨hK_pos, by omega⟩
      · exact ⟨hK_pos, by omega⟩
    exact ⟨fun h1 ↦ hmem_bnd _ _ (Or.inl ⟨h1, rfl, rfl⟩),
           fun h2 ↦ hmem_bnd _ _ (Or.inr ⟨h2, rfl, rfl⟩)⟩

private theorem alt_edges_iff {Sym : Type*} [Fintype Sym]
    (degB lbl1B dst1B lbl2B dst2B p : ℕ) (α₁ α₂ : RE Sym) (stA stB stF : RAMState)
    (h4_to_B : ∀ s c t,
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB s c t ∨
        (s = 2 * p ∧ c = 0 ∧ t = 2 * (p + 1)) ∨
        (s = 2 * p ∧ c = 0 ∧ t = 2 * (p + 1 + α₁.nodeCount)) ∨
        (s = 2 * (p + 1) + 1 ∧ c = 0 ∧ t = 2 * p + 1) ∨
        (s = 2 * (p + 1 + α₁.nodeCount) + 1 ∧ c = 0 ∧ t = 2 * p + 1))
    (hB_zero : ∀ s < 2, stB.mem degB (2 * p + s) = 0)
    (hB_eq_A : ∀ s, 2 * (p + 1 + α₁.nodeCount) ≤ s →
      s < 2 * (p + 1 + α₁.nodeCount + α₂.nodeCount) →
      stB.mem degB s = stA.mem degB s ∧ stB.mem lbl1B s = stA.mem lbl1B s ∧
      stB.mem dst1B s = stA.mem dst1B s ∧ stB.mem lbl2B s = stA.mem lbl2B s ∧
      stB.mem dst2B s = stA.mem dst2B s)
    (hB_edge : ∀ s < 2 * α₁.nodeCount, ∀ (c : Option Sym) (t : ℕ),
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB (2 * (p + 1) + s) (optionCode c).val t ↔
        ∃ t', t' < 2 * α₁.nodeCount ∧ t = 2 * (p + 1) + t' ∧
          (s, c, t') ∈ (ThompsonRaw.ofRE α₁).edges)
    (hA_edge : ∀ s < 2 * α₂.nodeCount, ∀ (c : Option Sym) (t : ℕ),
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA
          (2 * (p + 1 + α₁.nodeCount) + s) (optionCode c).val t ↔
        ∃ t', t' < 2 * α₂.nodeCount ∧ t = 2 * (p + 1 + α₁.nodeCount) + t' ∧
          (s, c, t') ∈ (ThompsonRaw.ofRE α₂).edges) :
    ∀ s < 2 * (RE.alt α₁ α₂).nodeCount, ∀ (c : Option Sym) (t : ℕ),
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF (2 * p + s) (optionCode c).val t ↔
        ∃ t', t' < 2 * (RE.alt α₁ α₂).nodeCount ∧ t = 2 * p + t' ∧
          (s, c, t') ∈ (ThompsonRaw.ofRE (RE.alt α₁ α₂)).edges := by
  have hnc : (RE.alt α₁ α₂).nodeCount = 1 + α₁.nodeCount + α₂.nodeCount := rfl
  have hnc1 : 1 ≤ α₁.nodeCount := α₁.one_le_nodeCount
  have hnc2 : 1 ≤ α₂.nodeCount := α₂.one_le_nodeCount
  have hstart1 : (ThompsonRaw.ofRE α₁).start = 0 := ThompsonRaw.ofRE_start α₁
  have hfinal1 : (ThompsonRaw.ofRE α₁).final = 1 := ThompsonRaw.ofRE_final α₁
  have hnum1 : (ThompsonRaw.ofRE α₁).numStates = 2 * α₁.nodeCount :=
    ThompsonRaw.ofRE_numStates α₁
  have hstart2 : (ThompsonRaw.ofRE α₂).start = 0 := ThompsonRaw.ofRE_start α₂
  have hfinal2 : (ThompsonRaw.ofRE α₂).final = 1 := ThompsonRaw.ofRE_final α₂
  have hnum2 : (ThompsonRaw.ofRE α₂).numStates = 2 * α₂.nodeCount :=
    ThompsonRaw.ofRE_numStates α₂
  intro s hs c t
  rw [h4_to_B]
  simp only [
    ThompsonRaw.ofRE_edges_alt, List.mem_cons, List.mem_append,
    List.mem_map, hstart1, hfinal1, hstart2, hfinal2, hnum1]
  by_cases hs2 : s < 2
  · have hB_no : ¬ hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB (2 * p + s)
        (optionCode c).val t := by
      simp [hasThompsonEdge_iff, hB_zero s hs2]
    simp only [hB_no, false_or]
    constructor
    · rintro (⟨h1e, hc0, rfl⟩ | ⟨h1e, hc0, rfl⟩ | ⟨h1e, _, _⟩ | ⟨h1e, _, _⟩)
      · have hc : c = none := optionCode.injective (Fin.ext (by simpa using hc0))
        exact ⟨2, by omega, by omega, Or.inl (by ext <;> simp [hc]; omega)⟩
      · have hc : c = none := optionCode.injective (Fin.ext (by simpa using hc0))
        exact ⟨2 + 2 * α₁.nodeCount, by omega, by omega,
          Or.inr (Or.inl (by ext <;> simp [hc]; omega))⟩
      · omega
      · omega
    · rintro ⟨t', _, rfl, he⟩
      rcases he with he | he | he | he | ⟨e₀, _, heq⟩ | ⟨e₀, _, heq⟩
      · rcases Prod.mk.inj he with ⟨hs0, he'⟩
        rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
        exact Or.inl ⟨by omega, by simp, by omega⟩
      · rcases Prod.mk.inj he with ⟨hs0, he'⟩
        rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨by omega, by simp, by omega⟩)
      · rcases Prod.mk.inj he with ⟨hs3, _⟩; omega
      · rcases Prod.mk.inj he with ⟨hs3, _⟩; omega
      · rcases Prod.mk.inj heq with ⟨hsge, _⟩; omega
      · rcases Prod.mk.inj heq with ⟨hsge, _⟩; omega
  · by_cases hmid : s < 2 + 2 * α₁.nodeCount
    · have hidx_s : 2 * p + s = 2 * (p + 1) + (s - 2) := by omega
      rw [hidx_s, hB_edge (s - 2) (by omega) c t]
      constructor
      · rintro (⟨t', ht', rfl, he⟩ | ⟨h1e, _, _⟩ | ⟨h1e, _, _⟩ | ⟨h1e, hc0, rfl⟩ | ⟨h1e, _, _⟩)
        · refine ⟨2 + t', by omega, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨(s - 2, c, t'), he, ?_⟩))))⟩
          simp; omega
        · omega
        · omega
        · have hc : c = none := optionCode.injective (Fin.ext (by simpa using hc0))
          exact ⟨1, by omega, by omega,
            Or.inr (Or.inr (Or.inl (by ext <;> simp [hc]; omega)))⟩
        · omega
      · rintro ⟨t', _, rfl, he⟩
        rcases he with he | he | he | he | ⟨⟨a0, c0, b0⟩, he₀, heq⟩ | ⟨⟨a0, c0, b0⟩, _, heq⟩
        · rcases Prod.mk.inj he with ⟨hs0, _⟩; omega
        · rcases Prod.mk.inj he with ⟨hs0, _⟩; omega
        · rcases Prod.mk.inj he with ⟨hs3, he'⟩
          rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by simp, by omega⟩)))
        · rcases Prod.mk.inj he with ⟨hs3, _⟩; omega
        · dsimp only at heq
          rcases Prod.mk.inj heq with ⟨ha0, he'⟩
          rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
          have hb0 := (ThompsonRaw.ofRE α₁).hedges _ he₀
          rw [hnum1] at hb0; dsimp only at hb0
          exact Or.inl ⟨b0, hb0.2, by omega, by rw [show s - 2 = a0 by omega]; exact he₀⟩
        · dsimp only at heq; rcases Prod.mk.inj heq with ⟨ha0, _⟩; omega
    · have hidx_s : 2 * p + s = 2 * (p + 1 + α₁.nodeCount) + (s - (2 + 2 * α₁.nodeCount)) := by
        omega
      have hBA : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB (2 * p + s)
          (optionCode c).val t ↔
          hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA (2 * p + s)
            (optionCode c).val t := by
        have h := hB_eq_A (2 * p + s) (by omega) (by omega)
        simp [hasThompsonEdge_iff, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
      rw [hBA, hidx_s, hA_edge (s - (2 + 2 * α₁.nodeCount)) (by omega) c t]
      constructor
      · rintro (⟨t', ht', rfl, he⟩ | ⟨h1e, _, _⟩ | ⟨h1e, _, _⟩ | ⟨h1e, _, _⟩ | ⟨h1e, hc0, rfl⟩)
        · refine ⟨2 + 2 * α₁.nodeCount + t', by omega, by omega,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨(s - (2 + 2 * α₁.nodeCount), c, t'), he, ?_⟩))))⟩
          simp; omega
        · omega
        · omega
        · omega
        · have hc : c = none := optionCode.injective (Fin.ext (by simpa using hc0))
          exact ⟨1, by omega, by omega,
            Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> simp [hc]; omega))))⟩
      · rintro ⟨t', _, rfl, he⟩
        rcases he with he | he | he | he | ⟨⟨a0, c0, b0⟩, he₀, heq⟩ | ⟨⟨a0, c0, b0⟩, he₀, heq⟩
        · rcases Prod.mk.inj he with ⟨hs0, _⟩; omega
        · rcases Prod.mk.inj he with ⟨hs0, _⟩; omega
        · rcases Prod.mk.inj he with ⟨hs3, _⟩; omega
        · rcases Prod.mk.inj he with ⟨hs3, he'⟩
          rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by simp, by omega⟩)))
        · dsimp only at heq
          rcases Prod.mk.inj heq with ⟨ha0, _⟩
          have hb0 := (ThompsonRaw.ofRE α₁).hedges _ he₀
          rw [hnum1] at hb0; dsimp only at hb0; omega
        · dsimp only at heq
          rcases Prod.mk.inj heq with ⟨ha0, he'⟩
          rcases Prod.mk.inj he' with ⟨rfl, rfl⟩
          have hb0 := (ThompsonRaw.ofRE α₂).hedges _ he₀
          rw [hnum2] at hb0; dsimp only at hb0
          exact Or.inl ⟨b0, hb0.2, by omega,
            by rw [show s - (2 + 2 * α₁.nodeCount) = a0 by omega]; exact he₀⟩

private theorem alt_step1
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB K L p sp p1 p2 : ℕ)
    (hrK : rK < rOff) (hrL : rL < rOff)
    (hb_disj : [degB, lbl1B, dst1B, lbl2B, dst2B, stkB].Nodup)
    (inp : RAMInput) (stB : RAMState)
    (hp1 : p < p1) (hp12 : p1 < p2) (hp2L : p2 < L) (hspL : sp + 2 ≤ L)
    (hB_rK : stB.regs rK = K) (hB_rL : stB.regs rL = L)
    (hB_sp : stB.regs rOff = sp + 2)
    (hB_top : stB.mem stkB (sp + 1) = p1) (hB_stk_sp : stB.mem stkB sp = p2)
    (htok0 : inp.read tokBank p = K + 2)
    (hB_degP : stB.mem degB (2 * p) = 0)
    (hB_degR1 : stB.mem degB (2 * p1 + 1) ≤ 1)
    (hB_degS1 : stB.mem degB (2 * p2 + 1) ≤ 1) :
    let body := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
    let BMax := max (max (2 * L) (K + 3))
      (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB 2))))))
    ∃ stF s1 m1,
      RAMProg.execFor (rOff + 1) (body.exec inp) 1 (L - (p + 1)) stB = (stF, s1, m1) ∧
      stF.regs rOff = sp + 1 ∧ stF.mem stkB sp = p ∧
      (∀ i < sp, stF.mem stkB i = stB.mem stkB i) ∧
      (∀ r < rOff, stF.regs r = stB.regs r) ∧
      (∀ b, b ≠ degB → b ≠ lbl1B → b ≠ dst1B → b ≠ lbl2B → b ≠ dst2B → b ≠ stkB →
        ∀ x, stF.mem b x = stB.mem b x) ∧
      (∀ s, s ≠ 2 * p → s ≠ 2 * p1 + 1 → s ≠ 2 * p2 + 1 →
        stF.mem degB s = stB.mem degB s ∧ stF.mem lbl1B s = stB.mem lbl1B s ∧
        stF.mem dst1B s = stB.mem dst1B s ∧ stF.mem lbl2B s = stB.mem lbl2B s ∧
        stF.mem dst2B s = stB.mem dst2B s) ∧
      stF.mem degB (2 * p) = 2 ∧
      stF.mem degB (2 * p1 + 1) ≤ 2 ∧ stF.mem degB (2 * p2 + 1) ≤ 2 ∧
      (∀ s c t, hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB s c t ∨
        (s = 2 * p ∧ c = 0 ∧ t = 2 * p1) ∨
        (s = 2 * p ∧ c = 0 ∧ t = 2 * p2) ∨
        (s = 2 * p1 + 1 ∧ c = 0 ∧ t = 2 * p + 1) ∨
        (s = 2 * p2 + 1 ∧ c = 0 ∧ t = 2 * p + 1)) ∧
      s1 ≤ 75 ∧ m1 ≤ BMax := by
  have hb5 : [degB, lbl1B, dst1B, lbl2B, dst2B].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hb_disj ⊢
    tauto
  have hstk_ne : stkB ≠ degB ∧ stkB ≠ lbl1B ∧ stkB ≠ dst1B ∧ stkB ≠ lbl2B ∧ stkB ≠ dst2B := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
      List.nodup_nil, not_false_eq_true, and_true] at hb_disj
    refine ⟨hb_disj.1.2.2.2.2.symm, hb_disj.2.1.2.2.2.symm, hb_disj.2.2.1.2.2.symm,
      hb_disj.2.2.2.1.2.symm, hb_disj.2.2.2.2.symm⟩
  let body := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
  set BMax := max (max (2 * L) (K + 3))
    (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB 2))))))
  have hdegB_le : degB ≤ BMax := (le_max_left _ _).trans (le_max_right _ _)
  have hl1B_le : lbl1B ≤ BMax :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hd1B_le : dst1B ≤ BMax :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (le_max_right _ _)
  have hl2B_le : lbl2B ≤ BMax :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans (le_max_right _ _)
  have hd2B_le : dst2B ≤ BMax :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans
      (le_max_right _ _)
  have hstkB_le : stkB ≤ BMax :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))).trans (le_max_right _ _)
  have h2_le : 2 ≤ BMax :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))).trans (le_max_right _ _)
  have hB_leaf : ∀ x, x ≤ max (2 * L) (K + 3) → x ≤ BMax := fun _ hx ↦ hx.trans (le_max_left _ _)
  have hp_calc : L - 1 - (L - (p + 1)) = p := by omega
  set st0 := ((((((stB.setReg (rOff + 1) (L - (p + 1))).setReg (rOff + 2) p).setReg
    (rOff + 7) (2 * p)).setReg (rOff + 3) (K + 2)).setReg rOff (sp + 1)).setReg
    (rOff + 4) p1).setReg rOff sp
  set st0' := st0.setReg (rOff + 5) p2
  have h0'_r7 : st0'.regs (rOff + 7) = 2 * p := by simp [st0', st0]
  have h0'_r4 : st0'.regs (rOff + 4) = p1 := by simp [st0', st0]
  have h0'_r5 : st0'.regs (rOff + 5) = p2 := by simp [st0']
  have h0'_r2 : st0'.regs (rOff + 2) = p := by simp [st0', st0]
  have h0'_r0 : st0'.regs rOff = sp := by simp [st0', st0]
  have hst0'_mem : ∀ b a, st0'.mem b a = stB.mem b a := fun _ _ ↦ by simp [st0', st0]
  let add1 := addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
    (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have he1 := addThompsonEdge_spec (.reg (rOff + 7)) (.lit 0)
    (.binOp .mul (.lit 2) (.reg (rOff + 4))) (rOff + 6) degB lbl1B dst1B lbl2B dst2B hb5
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ regs v ↦ by simp [Function.update])
    inp st0' (by simp [h0'_r7, hst0'_mem, hB_degP])
  rcases ha1 : add1.exec inp st0' with ⟨st1, sa1, ma1⟩
  rw [show (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
    (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st0' = (st1, sa1, ma1) from ha1] at he1
  dsimp [-ne_eq] at he1
  rw [h0'_r7, h0'_r4] at he1
  rcases he1 with ⟨h1_deg, h1_othS, h1_edge, h1_othB, h1_reg, hsa1, hma1⟩
  have h1_r7 : st1.regs (rOff + 7) = 2 * p := (h1_reg _ (by omega)).trans h0'_r7
  have h1_r4 : st1.regs (rOff + 4) = p1 := (h1_reg _ (by omega)).trans h0'_r4
  have h1_r5 : st1.regs (rOff + 5) = p2 := (h1_reg _ (by omega)).trans h0'_r5
  have h1_degP : st1.mem degB (2 * p) = 1 := by rw [h1_deg, hst0'_mem, hB_degP]
  let add2 := addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 5)))
    (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have he2 := addThompsonEdge_spec (.reg (rOff + 7)) (.lit 0)
    (.binOp .mul (.lit 2) (.reg (rOff + 5))) (rOff + 6) degB lbl1B dst1B lbl2B dst2B hb5
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ regs v ↦ by simp [Function.update])
    inp st1 (by simp [h1_r7, h1_degP])
  rcases ha2 : add2.exec inp st1 with ⟨st2, sa2, ma2⟩
  rw [show (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 5)))
    (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st1 = (st2, sa2, ma2) from ha2] at he2
  dsimp [-ne_eq] at he2
  rw [h1_r7, h1_r5] at he2
  rcases he2 with ⟨h2_deg, h2_othS, h2_edge, h2_othB, h2_reg, hsa2, hma2⟩
  have h2_r7 : st2.regs (rOff + 7) = 2 * p := (h2_reg _ (by omega)).trans h1_r7
  have h2_r4 : st2.regs (rOff + 4) = p1 := (h2_reg _ (by omega)).trans h1_r4
  have h2_r5 : st2.regs (rOff + 5) = p2 := (h2_reg _ (by omega)).trans h1_r5
  have h2_degR1 : st2.mem degB (2 * p1 + 1) ≤ 1 := by
    rw [(h2_othS _ (by omega)).1, (h1_othS _ (by omega)).1, hst0'_mem]; exact hB_degR1
  let add3 := addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have he3 := addThompsonEdge_spec (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B hb5
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ regs v ↦ by simp [Function.update])
    inp st2 (by simp [h2_r4, h2_degR1])
  rcases ha3 : add3.exec inp st2 with ⟨st3, sa3, ma3⟩
  rw [show (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec
    inp st2 = (st3, sa3, ma3) from ha3] at he3
  dsimp [-ne_eq] at he3
  rw [h2_r4, h2_r7] at he3
  rcases he3 with ⟨h3_deg, h3_othS, h3_edge, h3_othB, h3_reg, hsa3, hma3⟩
  have h3_r7 : st3.regs (rOff + 7) = 2 * p := (h3_reg _ (by omega)).trans h2_r7
  have h3_r5 : st3.regs (rOff + 5) = p2 := (h3_reg _ (by omega)).trans h2_r5
  have h3_degS1 : st3.mem degB (2 * p2 + 1) ≤ 1 := by
    rw [(h3_othS _ (by omega)).1, (h2_othS _ (by omega)).1, (h1_othS _ (by omega)).1, hst0'_mem]
    exact hB_degS1
  let add4 := addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B
  have he4 := addThompsonEdge_spec (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B hb5
    (fun _ regs v ↦ by simp [Function.update])
    (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun _ regs v ↦ by simp [Function.update])
    inp st3 (by simp [h3_r5, h3_degS1])
  rcases ha4 : add4.exec inp st3 with ⟨st4, sa4, ma4⟩
  rw [show (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1))
    (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec
    inp st3 = (st4, sa4, ma4) from ha4] at he4
  dsimp [-ne_eq] at he4
  rw [h3_r5, h3_r7] at he4
  rcases he4 with ⟨h4_deg, h4_othS, h4_edge, h4_othB, h4_reg, hsa4, hma4⟩
  have h4_r0 : st4.regs rOff = sp :=
    (h4_reg _ (by omega)).trans ((h3_reg _ (by omega)).trans
      ((h2_reg _ (by omega)).trans ((h1_reg _ (by omega)).trans h0'_r0)))
  have h4_r2 : st4.regs (rOff + 2) = p :=
    (h4_reg _ (by omega)).trans ((h3_reg _ (by omega)).trans
      ((h2_reg _ (by omega)).trans ((h1_reg _ (by omega)).trans h0'_r2)))
  set stF := (st4.setMem stkB sp p).setReg rOff (sp + 1)
  have hma1_le : ma1 ≤ BMax := hma1.trans (max_le
    (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
      (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
            (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hma2_le : ma2 ≤ BMax := hma2.trans (max_le
    (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
      (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
            (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hma3_le : ma3 ≤ BMax := hma3.trans (max_le
    (max_le (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
      (max_le (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))
        (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))
      (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
            (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hma4_le : ma4 ≤ BMax := hma4.trans (max_le
    (max_le (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
      (max_le (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))
        (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))
      (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
        (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
          (max_le (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))
            (hB_leaf _ (by clear * - hp1 hp12 hp2L; omega))))))
    (max_le hdegB_le (max_le hl1B_le (max_le hd1B_le (max_le hl2B_le (max_le hd2B_le h2_le))))))
  have hstep1 : ∃ s1 m1, RAMProg.execFor (rOff + 1) (body.exec inp) 1 (L - (p + 1)) stB =
      (stF, s1, m1) ∧ s1 ≤ 25 + sa1 + sa2 + sa3 + sa4 ∧ m1 ≤ BMax := by
    dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ, body]
    rw [buildThompsonBody_exec_alt tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      hrK inp (stB.setReg (rOff + 1) (L - (p + 1))) K L (L - (p + 1)) p sp p1 p2
      (by simp [RAMState.setReg_regs_ne _ (by clear * - hrK; omega : rK ≠ rOff + 1), hB_rK])
      (by simp [RAMState.setReg_regs_ne _ (by clear * - hrL; omega : rL ≠ rOff + 1), hB_rL])
      (by simp) (by simp [hB_sp]) (by simp [hB_top]) (by simp [hB_stk_sp]) hp_calc htok0]
    dsimp only
    rw [show (((((((stB.setReg (rOff + 1) (L - (p + 1))).setReg (rOff + 2) p).setReg
      (rOff + 7) (2 * p)).setReg (rOff + 3) (K + 2)).setReg rOff (sp + 1)).setReg
      (rOff + 4) p1).setReg rOff sp).setReg (rOff + 5) p2 = st0' from rfl,
      show (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 4)))
        (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st0' = (st1, sa1, ma1) from ha1]
    dsimp only
    rw [show (addThompsonEdge (.reg (rOff + 7)) (.lit 0) (.binOp .mul (.lit 2) (.reg (rOff + 5)))
        (rOff + 6) degB lbl1B dst1B lbl2B dst2B).exec inp st1 = (st2, sa2, ma2) from ha2]
    dsimp only
    rw [show (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 4))) (.lit 1))
        (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B
        dst2B).exec inp st2 = (st3, sa3, ma3) from ha3]
    dsimp only
    rw [show (addThompsonEdge (.binOp .add (.binOp .mul (.lit 2) (.reg (rOff + 5))) (.lit 1))
        (.lit 0) (.binOp .add (.reg (rOff + 7)) (.lit 1)) (rOff + 6) degB lbl1B dst1B lbl2B
        dst2B).exec inp st3 = (st4, sa4, ma4) from ha4]
    dsimp only
    rw [h4_r0, h4_r2]
    refine ⟨_, _, rfl, by clear * -; omega, ?_⟩
    simp only [max_le_iff]
    repeat' constructor
    all_goals first
      | exact hma1_le | exact hma2_le | exact hma3_le | exact hma4_le | exact hstkB_le
      | exact Nat.zero_le _ | exact hB_leaf _ (by clear * - hp1 hp12 hp2L hspL; omega)
  rcases hstep1 with ⟨s1, m1, hstep1, hs1, hm1⟩
  have hstF_mem_eq : ∀ b, b ≠ stkB → ∀ a, stF.mem b a = st4.mem b a := fun b hb a ↦ by
    simp [stF, RAMState.setReg_mem, RAMState.setMem_eq, hb]
  refine ⟨stF, s1, m1, hstep1, by simp [stF], by simp [stF, RAMState.setMem_eq], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, by clear * - hs1 hsa1 hsa2 hsa3 hsa4; omega, hm1⟩
  · intro i hi
    simp only [stF, RAMState.setReg_mem, RAMState.setMem_eq, show i ≠ sp by clear * - hi; omega,
      and_false, ↓reduceIte]
    rw [h4_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2,
      h3_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2,
      h2_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2,
      h1_othB stkB hstk_ne.1 hstk_ne.2.1 hstk_ne.2.2.1 hstk_ne.2.2.2.1 hstk_ne.2.2.2.2, hst0'_mem]
  · intro r hr
    simp only [stF, RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff),
      RAMState.setMem_regs]
    rw [h4_reg r (by clear * - hr; omega), h3_reg r (by clear * - hr; omega),
      h2_reg r (by clear * - hr; omega), h1_reg r (by clear * - hr; omega)]
    simp only [st0', st0,
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 5),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 4),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 3),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 7),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 2),
      RAMState.setReg_regs_ne _ (by clear * - hr; omega : r ≠ rOff + 1)]
  · intro b hb1 hb2 hb3 hb4 hb5' hb6 x
    rw [hstF_mem_eq b hb6, h4_othB b hb1 hb2 hb3 hb4 hb5', h3_othB b hb1 hb2 hb3 hb4 hb5',
      h2_othB b hb1 hb2 hb3 hb4 hb5', h1_othB b hb1 hb2 hb3 hb4 hb5', hst0'_mem]
  · intro s hne1 hne2 hne3
    simp only [hstF_mem_eq _ hstk_ne.1.symm, hstF_mem_eq _ hstk_ne.2.1.symm,
      hstF_mem_eq _ hstk_ne.2.2.1.symm, hstF_mem_eq _ hstk_ne.2.2.2.1.symm,
      hstF_mem_eq _ hstk_ne.2.2.2.2.symm]
    rw [(h4_othS s hne3).1, (h4_othS s hne3).2.1, (h4_othS s hne3).2.2.1,
      (h4_othS s hne3).2.2.2.1, (h4_othS s hne3).2.2.2.2,
      (h3_othS s hne2).1, (h3_othS s hne2).2.1, (h3_othS s hne2).2.2.1,
      (h3_othS s hne2).2.2.2.1, (h3_othS s hne2).2.2.2.2,
      (h2_othS s hne1).1, (h2_othS s hne1).2.1, (h2_othS s hne1).2.2.1,
      (h2_othS s hne1).2.2.2.1, (h2_othS s hne1).2.2.2.2,
      (h1_othS s hne1).1, (h1_othS s hne1).2.1, (h1_othS s hne1).2.2.1,
      (h1_othS s hne1).2.2.2.1, (h1_othS s hne1).2.2.2.2]
    simp only [hst0'_mem, and_self]
  · rw [hstF_mem_eq _ hstk_ne.1.symm, (h4_othS _ (by clear * - hp1 hp12; omega)).1,
      (h3_othS _ (by clear * - hp1; omega)).1, h2_deg, h1_degP]
  · rw [hstF_mem_eq _ hstk_ne.1.symm, (h4_othS _ (by clear * - hp12; omega)).1, h3_deg]
    clear * - h2_degR1; omega
  · rw [hstF_mem_eq _ hstk_ne.1.symm, h4_deg]; clear * - h3_degS1; omega
  · intro s c t
    have hF4 : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st4 s c t := by
      simp [hasThompsonEdge_iff, hstF_mem_eq _ hstk_ne.1.symm, hstF_mem_eq _ hstk_ne.2.1.symm,
        hstF_mem_eq _ hstk_ne.2.2.1.symm, hstF_mem_eq _ hstk_ne.2.2.2.1.symm,
        hstF_mem_eq _ hstk_ne.2.2.2.2.symm]
    have h0B : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st0' s c t ↔
        hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stB s c t := by
      simp [hasThompsonEdge_iff, hst0'_mem]
    rw [hF4, h4_edge, h3_edge, h2_edge, h1_edge, h0B]
    simp only [or_assoc]

theorem buildThompson_slice_alt {Sym : Type*} [Fintype Sym]
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (hrK : rK < rOff) (hrL : rL < rOff)
    (hb_disj : [degB, lbl1B, dst1B, lbl2B, dst2B, stkB].Nodup)
    (inp : RAMInput) (L : ℕ) (α₁ α₂ : RE Sym)
    (ih₁ : ThompsonSliceSpec tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB inp L α₁)
    (ih₂ : ThompsonSliceSpec tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB inp L α₂) :
    ThompsonSliceSpec (Sym := Sym) tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      inp L (RE.alt α₁ α₂) := by
  simp only [ThompsonSliceSpec_iff] at ih₁ ih₂ ⊢
  have hnc1 : 1 ≤ α₁.nodeCount := α₁.one_le_nodeCount
  have hnc2 : 1 ≤ α₂.nodeCount := α₂.one_le_nodeCount
  set K := Fintype.card Sym + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  set body := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
  intro p sp st hpL htok hrK_eq hrL_eq hrSP_eq hspL hdeg0
  have hnc : (RE.alt α₁ α₂).nodeCount = 1 + α₁.nodeCount + α₂.nodeCount := rfl
  set p1 := p + 1
  set p2 := p + 1 + α₁.nodeCount
  have hi1 : L - (p2 + α₂.nodeCount) + α₂.nodeCount = L - (p1 + α₁.nodeCount) := by omega
  have hi2 : L - (p2 + α₂.nodeCount) + (α₂.nodeCount + α₁.nodeCount) = L - (p + 1) := by omega
  have hsplit : (RE.alt α₁ α₂).nodeCount = (α₂.nodeCount + α₁.nodeCount) + 1 := by omega
  have hidx_eq : L - (p + (RE.alt α₁ α₂).nodeCount) = L - (p2 + α₂.nodeCount) := by omega
  have htok2 : ∀ i < α₂.nodeCount, inp.read tokBank (p2 + i) = α₂.toPrefixTokens.getD i 0 := by
    intro i hi
    have := htok (1 + α₁.nodeCount + i) (by omega)
    have hidx : p + (1 + α₁.nodeCount + i) = p2 + i := by omega
    rw [hidx] at this; rw [this]
    simp only [
      RE.toPrefixTokens_alt, List.getD_eq_getElem?_getD]
    have hlen1 := α₁.length_toPrefixTokens
    have h1 : (1 + α₁.nodeCount + i) = (α₁.nodeCount + i) + 1 := by omega
    rw [h1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
    congr 2; omega
  have htok1 : ∀ i < α₁.nodeCount, inp.read tokBank (p1 + i) = α₁.toPrefixTokens.getD i 0 := by
    intro i hi
    have := htok (i + 1) (by omega)
    have hidx : p + (i + 1) = p1 + i := by omega
    rw [hidx] at this; rw [this]
    simp only [
      RE.toPrefixTokens_alt, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ]
    have hlen1 := α₁.length_toPrefixTokens
    rw [List.getElem?_append_left (by omega)]
  have htok0 : inp.read tokBank p = K + 2 := by
    have := htok 0 (by omega)
    simpa [K] using this
  -- Step A: α₂ at p2
  have hsub2 := ih₂ p2 sp st (by omega) htok2 hrK_eq hrL_eq hrSP_eq (by omega)
    (fun s hs1 hs2 ↦ hdeg0 s (by omega) (by omega))
  rcases hA : RAMProg.execFor (rOff + 1) (body.exec inp) α₂.nodeCount
      (L - (p2 + α₂.nodeCount)) st with ⟨stA, sA, mA⟩
  rw [hA] at hsub2; dsimp only at hsub2
  rcases hsub2 with ⟨hA_sp, hA_top, hA_stk, hA_reg, hA_othB, hA_othS, hA_deg2, hA_degF,
    hA_edge, hA_bnds, hsA, hmA⟩
  -- Step B: α₁ at p1
  have hsub1 := ih₁ p1 (sp + 1) stA (by omega) htok1 ((hA_reg rK hrK).trans hrK_eq)
    ((hA_reg rL hrL).trans hrL_eq) hA_sp (by omega)
    (fun s hs1 hs2 ↦ by
      rw [(hA_othS s (Or.inl (by omega))).1]
      exact hdeg0 s (by omega) (by omega))
  rcases hB : RAMProg.execFor (rOff + 1) (body.exec inp) α₁.nodeCount
      (L - (p1 + α₁.nodeCount)) stA with ⟨stB, sB, mB⟩
  rw [hB] at hsub1; dsimp only at hsub1
  rcases hsub1 with ⟨hB_sp, hB_top, hB_stk, hB_reg, hB_othB, hB_othS, hB_deg2, hB_degF,
    hB_edge, hB_bnds, hsB, hmB⟩
  -- Step C: 1 step at token p (alt) via alt_step1
  have hB_degP : stB.mem degB (2 * p) = 0 := by
    rw [(hB_othS (2 * p) (Or.inl (by omega))).1, (hA_othS (2 * p) (Or.inl (by omega))).1]
    exact hdeg0 (2 * p) le_rfl (by omega)
  have hB_degS1 : stB.mem degB (2 * p2 + 1) ≤ 1 := by
    rw [(hB_othS (2 * p2 + 1) (Or.inr (by omega))).1]; exact hA_degF
  obtain ⟨stF, s1, m1, hstep1, hF_sp, hF_top, hF_stk, hF_reg, hF_othB, hF_othS,
      hF_degP, hF_degR1, hF_degS1, hF_edge, hs1, hm1⟩ :=
    alt_step1 tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB K L p sp p1 p2
      hrK hrL hb_disj inp stB (by omega) (by omega) (by omega) (by omega)
      ((hB_reg rK hrK).trans ((hA_reg rK hrK).trans hrK_eq))
      ((hB_reg rL hrL).trans ((hA_reg rL hrL).trans hrL_eq))
      hB_sp hB_top ((hB_stk sp (by omega)).trans hA_top) htok0 hB_degP hB_degF hB_degS1
  have hcomb1 := RAMProg.execFor_add (rOff + 1) (body.exec inp) α₂.nodeCount α₁.nodeCount
    (L - (p2 + α₂.nodeCount)) st
  rw [hA] at hcomb1; dsimp only at hcomb1
  rw [hi1, hB] at hcomb1; dsimp only at hcomb1
  have hcomb2 := RAMProg.execFor_add (rOff + 1) (body.exec inp) (α₂.nodeCount + α₁.nodeCount) 1
    (L - (p2 + α₂.nodeCount)) st
  rw [hcomb1] at hcomb2; dsimp only at hcomb2
  rw [hi2, hstep1] at hcomb2; dsimp only at hcomb2
  rw [hidx_eq, hsplit, hcomb2]; dsimp only
  clear hA hB hstep1 hcomb1 hcomb2 ih₁ ih₂ body
  have hB_eq_A_on_p2 : ∀ s, 2 * p2 ≤ s → s < 2 * (p2 + α₂.nodeCount) →
      stB.mem degB s = stA.mem degB s ∧ stB.mem lbl1B s = stA.mem lbl1B s ∧
      stB.mem dst1B s = stA.mem dst1B s ∧ stB.mem lbl2B s = stA.mem lbl2B s ∧
      stB.mem dst2B s = stA.mem dst2B s := fun s hs1 _ ↦ hB_othS s (Or.inr (by omega))
  refine ⟨hF_sp, hF_top, fun i hi ↦ (hF_stk i hi).trans ((hB_stk i (by omega)).trans (hA_stk i hi)),
    fun r hr ↦ (hF_reg r hr).trans ((hB_reg r hr).trans (hA_reg r hr)),
    fun b hb1 hb2 hb3 hb4 hb5' hb6 x ↦
      (hF_othB b hb1 hb2 hb3 hb4 hb5' hb6 x).trans
        ((hB_othB b hb1 hb2 hb3 hb4 hb5' hb6 x).trans (hA_othB b hb1 hb2 hb3 hb4 hb5' hb6 x)),
    ?_, ?_, ?_, ?_, ?_, by omega, max_le (max_le hmA hmB) hm1⟩
  · intro s hs
    have hf := hF_othS s (by omega) (by omega) (by omega)
    have hb := hB_othS s (by omega)
    have ha := hA_othS s (by omega)
    exact ⟨hf.1.trans (hb.1.trans ha.1), hf.2.1.trans (hb.2.1.trans ha.2.1),
      hf.2.2.1.trans (hb.2.2.1.trans ha.2.2.1), hf.2.2.2.1.trans (hb.2.2.2.1.trans ha.2.2.2.1),
      hf.2.2.2.2.trans (hb.2.2.2.2.trans ha.2.2.2.2)⟩
  · intro s hs1 hs2
    by_cases h3s : s = 2 * p2 + 1
    · subst h3s; exact hF_degS1
    · by_cases h2s : s = 2 * p1 + 1
      · subst h2s; exact hF_degR1
      · by_cases h1s : s = 2 * p
        · subst h1s; omega
        · rw [(hF_othS s h1s h2s h3s).1]
          by_cases hmid : s < 2 * p1
          · rw [(hB_othS s (Or.inl hmid)).1, (hA_othS s (Or.inl (by omega))).1,
              hdeg0 s hs1 (by omega)]
            omega
          · by_cases hmid2 : s < 2 * p2
            · exact hB_deg2 s (by omega) (by omega)
            · rw [(hB_othS s (Or.inr (by omega))).1]; exact hA_deg2 s (by omega) (by omega)
  · rw [(hF_othS _ (by omega) (by omega) (by omega)).1, (hB_othS _ (Or.inl (by omega))).1,
      (hA_othS _ (Or.inl (by omega))).1, hdeg0 (2 * p + 1) (by omega) (by omega)]
    omega
  · rw [show (α₂.nodeCount + α₁.nodeCount) + 1 = (RE.alt α₁ α₂).nodeCount by omega]
    exact alt_edges_iff degB lbl1B dst1B lbl2B dst2B p α₁ α₂ stA stB stF hF_edge
      (fun s hs2 ↦ by
        rw [(hB_othS _ (Or.inl (by omega))).1, (hA_othS _ (Or.inl (by omega))).1]
        exact hdeg0 (2 * p + s) (by omega) (by omega))
      hB_eq_A_on_p2 hB_edge hA_edge
  · intro s hs
    have hmem_bnd : ∀ c t, hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stF (2 * p + s) c t →
        c < K ∧ t < 2 * (p + ((α₂.nodeCount + α₁.nodeCount) + 1)) := by
      intro c t he
      rw [hF_edge] at he
      rcases he with heB | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · by_cases hs2 : s < 2
        · have hd0s : stB.mem degB (2 * p + s) = 0 := by
            rw [(hB_othS _ (Or.inl (by omega))).1, (hA_othS _ (Or.inl (by omega))).1]
            exact hdeg0 (2 * p + s) (by omega) (by omega)
          simp [hasThompsonEdge_iff, hd0s] at heB
        · by_cases hmid : s < 2 + 2 * α₁.nodeCount
          · have hidx_s : 2 * p + s = 2 * p1 + (s - 2) := by omega
            rw [hidx_s] at heB
            have hb := hB_bnds (s - 2) (by omega)
            rcases heB with ⟨h1, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
            · exact ⟨(hb.1 h1).1, by have := (hb.1 h1).2; omega⟩
            · exact ⟨(hb.2 h2).1, by have := (hb.2 h2).2; omega⟩
          · have h := hB_eq_A_on_p2 (2 * p + s) (by omega) (by omega)
            have heA : hasThompsonEdge degB lbl1B dst1B lbl2B dst2B stA (2 * p + s) c t := by
              simpa [hasThompsonEdge_iff, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] using heB
            have hidx_s : 2 * p + s = 2 * p2 + (s - (2 + 2 * α₁.nodeCount)) := by omega
            rw [hidx_s] at heA
            have hb := hA_bnds (s - (2 + 2 * α₁.nodeCount)) (by omega)
            rcases heA with ⟨h1, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
            · exact ⟨(hb.1 h1).1, by have := (hb.1 h1).2; omega⟩
            · exact ⟨(hb.2 h2).1, by have := (hb.2 h2).2; omega⟩
      · exact ⟨hK_pos, by omega⟩
      · exact ⟨hK_pos, by omega⟩
      · exact ⟨hK_pos, by omega⟩
      · exact ⟨hK_pos, by omega⟩
    exact ⟨fun h1 ↦ hmem_bnd _ _ (Or.inl ⟨h1, rfl, rfl⟩),
           fun h2 ↦ hmem_bnd _ _ (Or.inr ⟨h2, rfl, rfl⟩)⟩

private theorem buildThompson_slice_spec {Sym : Type*} [Fintype Sym]
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (hrK : rK < rOff) (hrL : rL < rOff)
    (hb_disj : [degB, lbl1B, dst1B, lbl2B, dst2B, stkB].Nodup)
    (inp : RAMInput) (L : ℕ) (α : RE Sym) :
    ThompsonSliceSpec tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB inp L α := by
  induction α with
  | atom a =>
    exact buildThompson_slice_atom tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      hrK hrL hb_disj inp L a
  | plus α₁ ih₁ =>
    exact buildThompson_slice_plus tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      hrK hrL hb_disj inp L α₁ ih₁
  | concat α₁ α₂ ih₁ ih₂ =>
    exact buildThompson_slice_concat tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      hrK hrL hb_disj inp L α₁ α₂ ih₁ ih₂
  | alt α₁ α₂ ih₁ ih₂ =>
    exact buildThompson_slice_alt tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
      hrK hrL hb_disj inp L α₁ α₂ ih₁ ih₂

/-- Full specification of `buildThompsonProg`: constructs the exact out-degree-≤-2 Thompson NFA
`ThompsonRaw.ofRE q` in `≤ 80 * q.nodeCount + 10` Word-RAM steps. -/
theorem buildThompsonProg_spec {Sym : Type*} [Fintype Sym]
    (tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB : ℕ)
    (hrK : rK < rOff) (hrL : rL < rOff)
    (hb_disj : [degB, lbl1B, dst1B, lbl2B, dst2B, stkB].Nodup)
    (q : RE Sym) (inp : RAMInput) (st : RAMState)
    (htok : ∀ i < q.nodeCount, inp.read tokBank i = q.toPrefixTokens.getD i 0)
    (hrK_eq : st.regs rK = Fintype.card Sym + 1)
    (hrL_eq : st.regs rL = q.nodeCount) :
    let K := Fintype.card Sym + 1
    let L := q.nodeCount
    let (st', steps, maxW) :=
      (buildThompsonProg tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB).exec inp st
    (∀ s < 2 * L, st'.mem degB s ≤ 2) ∧
    (∀ s < 2 * L, ∀ (c : Option Sym) (t : ℕ),
      hasThompsonEdge degB lbl1B dst1B lbl2B dst2B st' s (optionCode c).val t ↔
        t < 2 * L ∧ (s, c, t) ∈ (ThompsonRaw.ofRE q).edges) ∧
    (∀ s < 2 * L,
      (1 ≤ st'.mem degB s → st'.mem lbl1B s < K ∧ st'.mem dst1B s < 2 * L) ∧
      (2 ≤ st'.mem degB s → st'.mem lbl2B s < K ∧ st'.mem dst2B s < 2 * L)) ∧
    (∀ b, b ≠ degB → b ≠ lbl1B → b ≠ dst1B → b ≠ lbl2B → b ≠ dst2B → b ≠ stkB →
      ∀ a, st'.mem b a = st.mem b a) ∧
    (∀ r < rOff, st'.regs r = st.regs r) ∧
    steps ≤ 80 * L + 10 ∧
    maxW ≤ max (max (2 * L) (K + 3))
      (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB 2)))))) := by
  classical
  set K := Fintype.card Sym + 1
  set L := q.nodeCount
  set BMax := max (max (2 * L) (K + 3))
    (max degB (max lbl1B (max dst1B (max lbl2B (max dst2B (max stkB 2))))))
  have hB_leaf : ∀ x, x ≤ max (2 * L) (K + 3) → x ≤ BMax := fun _ hx ↦ hx.trans (le_max_left _ _)
  have hdegB_le : degB ≤ BMax := (le_max_left _ _).trans (le_max_right _ _)
  have h2_le : 2 ≤ BMax :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))).trans (le_max_right _ _)
  -- Stage 1: zero-initialize degB[0..2*L-1]
  let zBody : RAMProg := .store (.lit degB) (.reg (rOff + 1)) (.lit 0)
  have hZ := RAMProg.execFor_inv (rOff + 1) (zBody.exec inp) (2 * L)
    (fun k s ↦ (∀ j < k, s.mem degB j = 0) ∧
      (∀ b, b ≠ degB → ∀ a, s.mem b a = st.mem b a) ∧
      (∀ r < rOff, s.regs r = st.regs r))
    (fun _ ↦ 1) BMax
    (fun i hi s ⟨hd, ho, hr⟩ ↦ by
      dsimp [-ne_eq, zBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      refine ⟨⟨fun j hj ↦ ?_, fun b hb a ↦ ?_, fun r hrr ↦ ?_⟩, by omega, ?_⟩
      · by_cases hji : j = i
        · subst hji; simp [RAMState.setMem_eq]
        · simp [RAMState.setMem_eq, hji, hd j (by omega)]
      · simp [RAMState.setMem_eq, hb, ho b hb a]
      · simp [RAMState.setReg_regs_ne _ (by omega : r ≠ rOff + 1), hr r hrr]
      · simp only [RAMState.setReg_regs_self]
        exact max_le hdegB_le (max_le (hB_leaf _ (by omega)) (Nat.zero_le _)))
    st ⟨fun _ h ↦ by omega, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  rcases hpZ : RAMProg.execFor (rOff + 1) (zBody.exec inp) (2 * L) 0 st with ⟨stZ, sZ, mZ⟩
  rw [hpZ] at hZ; dsimp only at hZ
  rcases hZ with ⟨⟨hZ_deg, hZ_oth, hZ_reg⟩, hsZ, hmZ⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsZ
  have hmZ' : mZ ≤ BMax := hmZ.trans (max_le (hB_leaf _ (by omega)) le_rfl)
  -- Stage 2: run buildThompsonBody for L steps
  set stS := stZ.setReg rOff 0
  let tBody := buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
  have hT := buildThompson_slice_spec tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB
    hrK hrL hb_disj inp L q 0 0 stS (by omega)
    (fun i hi ↦ by simpa using htok i hi)
    (by simp [stS, RAMState.setReg_regs_ne _ (by omega : rK ≠ rOff), hZ_reg rK hrK, hrK_eq, K])
    (by simp [stS, RAMState.setReg_regs_ne _ (by omega : rL ≠ rOff), hZ_reg rL hrL, hrL_eq, L])
    (by simp [stS]) (by omega)
    (fun s _ hs2 ↦ by simp only [stS, RAMState.setReg_mem]; exact hZ_deg s (by omega))
  have hsub0 : L - (0 + q.nodeCount) = 0 := by omega
  rw [hsub0] at hT
  rcases hpT : RAMProg.execFor (rOff + 1) (tBody.exec inp) L 0 stS with ⟨stT, sT, mT⟩
  rw [show RAMProg.execFor (rOff + 1)
    ((buildThompsonBody tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB).exec inp)
    q.nodeCount 0 stS = (stT, sT, mT) from hpT] at hT
  dsimp only at hT
  rcases hT with ⟨_, _, _, hT_reg, hT_othB, _, hT_deg2, _, hT_edge, hT_bnds, hsT, hmT⟩
  have hrun : (buildThompsonProg tokBank rK rL rOff degB lbl1B dst1B lbl2B dst2B stkB).exec inp st =
      (stT, 4 + sZ + sT,
        max (max (max (2 * L) (max 2 L)) mZ) (max 0 (max L mT))) := by
    change (RAMProg.seq (.forRange (rOff + 1) (.binOp .mul (.lit 2) (.reg rL)) zBody)
      (RAMProg.seq (.assign rOff (.lit 0))
        (.forRange (rOff + 1) (.reg rL) tBody))).exec inp st = _
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [show st.regs rL = L from hrL_eq, hpZ]; dsimp only
    rw [show stZ.setReg rOff 0 = stS from rfl]
    have hSrL : stS.regs rL = L := by
      simp [stS, RAMState.setReg_regs_ne _ (by omega : rL ≠ rOff), hZ_reg rL hrL, hrL_eq, L]
    rw [hSrL, hpT]; dsimp only
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only; omega
  dsimp only
  rw [hrun]
  dsimp only
  refine ⟨fun s hs ↦ hT_deg2 s (Nat.zero_le _) (by omega), ?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro s hs c t
    have he := hT_edge s hs c t
    simp only [Nat.mul_zero, Nat.zero_add] at he
    rw [he]
    constructor
    · rintro ⟨t', ht', rfl, hm⟩; exact ⟨ht', hm⟩
    · rintro ⟨ht, hm⟩; exact ⟨t, ht, rfl, hm⟩
  · intro s hs
    have hb := hT_bnds s hs
    simpa [Nat.mul_zero, Nat.zero_add] using hb
  · intro b hb1 hb2 hb3 hb4 hb5 hb6 a
    rw [hT_othB b hb1 hb2 hb3 hb4 hb5 hb6]
    simp only [stS, RAMState.setReg_mem]
    exact hZ_oth b hb1 a
  · intro r hr
    rw [hT_reg r hr]
    simp [stS, RAMState.setReg_regs_ne _ (by omega : r ≠ rOff), hZ_reg r hr]
  · repeat first
      | apply max_le | exact hmZ' | exact hmT | exact h2_le | exact Nat.zero_le _
      | exact hB_leaf _ (by omega)

/-- Output predicate for Proposition 2.3: `out` represents the exact Thompson NFA `thompsonNFA q`
with `2 * q.nodeCount` states (`start = 0`, `final = 1`) and out-degree-≤-2 transition arrays. -/
@[expose] def IsThompsonNFAOutput {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (q : RE Sym) (out : RAMInput) : Prop :=
  let Q := 2 * q.nodeCount
  out.bankLen 0 = 3 ∧ out.bankLen 1 = Q ∧ out.bankLen 2 = Q ∧ out.bankLen 3 = Q ∧
  out.bankLen 4 = Q ∧ out.bankLen 5 = Q ∧
  out.read 0 0 = Q ∧ out.read 0 1 = 0 ∧ out.read 0 2 = 1 ∧
  (∀ s < Q, out.read 1 s ≤ 2) ∧
  (∀ (s : Fin Q) (c : Option Sym) (t : Fin Q),
    ((1 ≤ out.read 1 s.val ∧ out.read 2 s.val = (optionCode c).val ∧ out.read 3 s.val = t.val) ∨
     (2 ≤ out.read 1 s.val ∧ out.read 4 s.val = (optionCode c).val ∧ out.read 5 s.val = t.val)) ↔
      (s.cast (ThompsonRaw.ofRE_numStates q).symm, c,
        t.cast (ThompsonRaw.ofRE_numStates q).symm) ∈ (thompsonNFA q).graph.edges)

/-- Word-RAM machine for Proposition 2.3 (`constructNFAProposition`). -/
@[expose] def thompsonNFARAM : WordRAM where
  wExp := 3
  hwExp := by omega
  outBanks := 6
  outLenReg := fun b ↦ if b = 0 then 3 else 2
  outBank := fun b ↦ b
  prog := RAMProg.seqList
    [ .readIn 0 0 (.lit 0)
    , .assign 1 (.inLen 1)
    , .assign 2 (.binOp .mul (.lit 2) (.reg 1))
    , .assign 3 (.lit 3)
    , .store (.lit 0) (.lit 0) (.reg 2)
    , .store (.lit 0) (.lit 1) (.lit 0)
    , .store (.lit 0) (.lit 2) (.lit 1)
    , buildThompsonProg 1 0 1 10 1 2 3 4 5 6
    ]

/-- **Proposition 2.3 (`constructNFAProposition`)**: Every regular expression `q` can be transformed
in Word-RAM time `O(|q|)` into an equivalent single-start, single-final NFA `thompsonNFA q` of size
`O(|q|)` (`(thompsonNFA q).lang = q.lang` and `(thompsonNFA q).graph.size ≤ 4 * q.size`). -/
theorem constructNFAProposition (Sym : Type*) [Fintype Sym] [DecidableEq Sym] :
    ∃ M : WordRAM,
      M.Computes (encodeRE (Sym := Sym)) IsThompsonNFAOutput ∧
      M.RunsInTime (encodeRE (Sym := Sym)) (fun q ↦ (q.size : ℝ)) ∧
      (∀ q : RE Sym, (thompsonNFA q).lang = q.lang ∧
        (thompsonNFA q).graph.size ≤ 4 * q.size) := by
  set K := Fintype.card Sym + 1
  have hmain : ∀ q : RE Sym,
      thompsonNFARAM.WordBounded (encodeRE q) ∧
      IsThompsonNFAOutput q (thompsonNFARAM.evalRaw (encodeRE q)) ∧
      thompsonNFARAM.time (encodeRE q) ≤ 80 * q.nodeCount + 25 := by
    intro q
    set inp := encodeRE q
    set L := q.nodeCount
    have hL_len : inp.bankLen 1 = L := by
      simp [inp, encodeRE_eq, RE.length_toPrefixTokens, L]
    have hK_rd : inp.read 0 0 = K := by simp [inp, encodeRE_eq, K]
    have htok : ∀ i < L, inp.read 1 i = q.toPrefixTokens.getD i 0 := fun i hi ↦ by
      simp [inp, encodeRE_eq, RE.length_toPrefixTokens,
        show i < q.nodeCount from hi]
    set stA := (((((((RAMState.init.setReg 0 K).setReg 1 L).setReg 2 (2 * L)).setReg 3 3).setMem
      0 0 (2 * L)).setMem 0 1 0).setMem 0 2 1)
    let btP := buildThompsonProg 1 0 1 10 1 2 3 4 5 6
    have hbt := buildThompsonProg_spec 1 0 1 10 1 2 3 4 5 6 (by omega) (by omega)
      (by decide) q inp stA htok (by simp [stA, RAMState.setMem_regs, K])
      (by simp [stA, RAMState.setMem_regs, L])
    rcases hpT : btP.exec inp stA with ⟨stT, sT, mT⟩
    rw [show (buildThompsonProg 1 0 1 10 1 2 3 4 5 6).exec inp stA = (stT, sT, mT) from hpT]
      at hbt
    dsimp only at hbt
    rcases hbt with ⟨hdeg2, hedge, _, hothB, hreg, hsT, hmT⟩
    have hrun : thompsonNFARAM.runInit inp =
        (stT, 8 + sT,
          max K (max L (max (max (2 * L) (max 2 L))
            (max 3 (max (2 * L) (max 1 (max 2 (max 1 mT)))))))) := by
      change (RAMProg.seq (.readIn 0 0 (.lit 0))
        (RAMProg.seq (.assign 1 (.inLen 1))
          (RAMProg.seq (.assign 2 (.binOp .mul (.lit 2) (.reg 1)))
            (RAMProg.seq (.assign 3 (.lit 3))
              (RAMProg.seq (.store (.lit 0) (.lit 0) (.reg 2))
                (RAMProg.seq (.store (.lit 0) (.lit 1) (.lit 0))
                  (RAMProg.seq (.store (.lit 0) (.lit 2) (.lit 1)) btP))))))).exec inp .init = _
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [hK_rd, hL_len]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by omega : (2 : ℕ) ≠ 3), Nat.zero_max,
        Nat.max_zero]
      rw [show ((((((RAMState.init.setReg 0 K).setReg 1 L).setReg 2 (2 * L)).setReg 3 3).setMem
        0 0 (2 * L)).setMem 0 1 0).setMem 0 2 1 = stA from rfl, hpT]
      dsimp only
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only; omega
      · dsimp only; simp only [max_assoc]
    have htime_le : thompsonNFARAM.time inp ≤ 80 * L + 25 := by
      rw [WordRAM.time_eq, hrun]; dsimp only; omega
    refine ⟨?_, ?_, htime_le⟩
    · -- WordBounded
      set Z := inp.baseBound + thompsonNFARAM.time inp + 2
      have hK_base : K ≤ inp.baseBound := by rw [← hK_rd]; exact inp.read_le_baseBound 0 0
      have hL_base : L ≤ inp.baseBound := by rw [← hL_len]; exact inp.bankLen_le_baseBound 1
      have hZ_ge3 : 3 ≤ Z := by have := thompsonNFARAM.one_le_time inp; omega
      have hlin : ∀ z, z ≤ 2 * Z → z ≤ Z ^ 3 := fun z hz ↦ by
        calc z ≤ 2 * Z := hz
          _ ≤ Z * Z := Nat.mul_le_mul_right Z (by omega)
          _ = Z ^ 2 := (sq Z).symm
          _ ≤ Z ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have h10_le : 10 ≤ Z ^ 3 := by
        calc 10 ≤ 3 ^ 3 := by decide
          _ ≤ Z ^ 3 := Nat.pow_le_pow_left hZ_ge3 3
      have hmT_le : mT ≤ Z ^ 3 := hmT.trans (max_le
        (max_le (hlin _ (by omega)) (hlin _ (by omega)))
        (by exact (by decide : max 1 (max 2 (max 3 (max 4 (max 5 (max 6 2))))) ≤ 10).trans h10_le))
      rw [WordRAM.wordBounded_iff, WordRAM.maxWord_eq, hrun]; dsimp only [thompsonNFARAM]
      repeat first
        | apply max_le | exact hmT_le | exact hlin _ (by omega)
    · -- IsThompsonNFAOutput
      have hrun_st : (thompsonNFARAM.runInit inp).1 = stT := by rw [hrun]
      have hr2 : stT.regs 2 = 2 * L := by
        rw [hreg 2 (by omega)]; simp [stA, RAMState.setMem_regs]
      have hr3 : stT.regs 3 = 3 := by
        rw [hreg 3 (by omega)]; simp [stA, RAMState.setMem_regs]
      have hm0 : ∀ a, stT.mem 0 a = stA.mem 0 a := fun a ↦
        hothB 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a
      have heval_eq : thompsonNFARAM.evalRaw inp =
          { numBanks := 6
            len := fun b ↦ if b = 0 then 3 else 2 * L
            data := fun b i ↦ stT.mem b i } := by
        rw [WordRAM.evalRaw_eq, hrun_st]
        refine congrArg₂ (RAMInput.mk 6) ?_ rfl
        funext b; dsimp only [thompsonNFARAM]
        split_ifs <;> simp only [hr2, hr3]
      dsimp only [IsThompsonNFAOutput]
      rw [heval_eq]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hm0, stA, RAMState.setMem_eq]; rfl
      · simp [hm0, stA, RAMState.setMem_eq]
      · simp [hm0, stA, RAMState.setMem_eq]
      · intro s hs
        simp only [RAMInput.read_eq, show (1 : ℕ) < 6 by omega, show s < 2 * L from hs,
          true_and, ↓reduceIte, one_ne_zero]
        exact hdeg2 s hs
      · intro s c t
        have hs : s.val < 2 * L := s.isLt
        have ht : t.val < 2 * L := t.isLt
        have hread : ∀ b, 1 ≤ b → b < 6 →
            ({ numBanks := 6, len := fun b ↦ if b = 0 then 3 else 2 * L,
               data := fun b i ↦ stT.mem b i } : RAMInput).read b s.val = stT.mem b s.val := by
          intro b hb1 hb6
          simp [hb6, show b ≠ 0 by omega, hs]
        rw [hread 1 (by omega) (by omega), hread 2 (by omega) (by omega),
          hread 3 (by omega) (by omega), hread 4 (by omega) (by omega),
          hread 5 (by omega) (by omega)]
        change hasThompsonEdge 1 2 3 4 5 stT s.val (optionCode c).val t.val ↔ _
        rw [hedge s.val hs c t.val]
        simp only [show t.val < 2 * q.nodeCount from ht, true_and, thompsonNFA_eq,
          ThompsonRaw.toNFA_eq, SigmaNFA.single_eq, ThompsonRaw.mem_toSigmaGraph_edges,
          Fin.val_cast]
  refine ⟨thompsonNFARAM, fun q ↦ ⟨(hmain q).1, (hmain q).2.1⟩,
    ⟨(265 : ℝ), by positivity, fun q ↦ ?_⟩, fun q ↦ ⟨thompsonNFA_lang q, thompsonNFA_size_le q⟩⟩
  have hnc_le : q.nodeCount ≤ q.size := q.nodeCount_le_size
  have hsz1 : (1 : ℝ) ≤ max 1 (q.size : ℝ) := le_max_left _ _
  have hsz2 : (q.size : ℝ) ≤ max 1 (q.size : ℝ) := le_max_right _ _
  calc (thompsonNFARAM.time (encodeRE q) : ℝ)
      ≤ (80 * q.nodeCount + 25 : ℕ) := Nat.cast_le.mpr (hmain q).2.2
    _ = 80 * (q.nodeCount : ℝ) + 25 := by push_cast; ring
    _ ≤ 80 * (q.size : ℝ) + 25 := by
        have : (q.nodeCount : ℝ) ≤ (q.size : ℝ) := by exact_mod_cast hnc_le
        linarith
    _ ≤ 265 * max 1 (q.size : ℝ) := by linarith

end Papers.arxiv_2101_01945
