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

public import Papers.arxiv_2101_01945.NonEnumCheckLowerTriGadget

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Papers.arxiv_2101_01945

public section

-- Verifies all 4 vertex-group loops, query token generation, and word bounds for `triDBPrep`.
private theorem read_encodeDBQuery_lt3 {Sym : Type*} [Fintype Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (b : ℕ) (hb : b < 3) (i : ℕ) :
    (encodeDBQuery (D, q)).read b i = (encodeAdjGraph D.toAdjSigmaGraph).read b i := by
  simp [encodeDBQuery_eq, RAMInput.read_eq, encodeAdjGraph_eq, hb, show b < 4 by omega]

private theorem read_eq_zero_of_ge_bankLen_tri (inp : RAMInput) (b i : ℕ)
    (h : inp.bankLen b ≤ i) : inp.read b i = 0 := by
  simp only [RAMInput.read_eq, RAMInput.bankLen_eq] at h ⊢
  split_ifs at h ⊢ <;> omega

private def triBaseInv (n : ℕ) (s : RAMState) : Prop :=
  s.regs 0 = n ∧ s.regs 1 = 6 * n + 2 ∧ (∀ r ≥ 30, s.regs r = 0) ∧
  (∀ b, b ≠ 11 → b ≠ 12 → ∀ a, s.mem b a = 0)

private def triPrepB (n : ℕ) : ℕ :=
  max (3 * n * n + 5 * n + 20) (3 * (6 * n + 2) + 20)

private theorem triBlocksOk_stepV (G : TriangleInst) (hn : 1 ≤ G.n)
    (u : ℕ) (hu0 : 0 < u) (hu : u < 6 * G.n + 2) (s₀ s₁ : RAMState)
    (hblk : triBlocksOk G hn u s₀)
    (hm11p : ∀ a < 3 * u, s₁.mem 11 a = s₀.mem 11 a)
    (hm11z : ∀ a ≥ 3 * (u + 1), s₁.mem 11 a = 0)
    (hm12p : ∀ a < s₀.regs 2, s₁.mem 12 a = s₀.mem 12 a)
    (hm12z : ∀ a ≥ s₁.regs 2, s₁.mem 12 a = 0)
    (ho0 : s₁.mem 11 (3 * u) = s₀.regs 2)
    (ho1 : s₁.mem 11 (3 * u + 1) = s₀.regs 2 + (triBlkList G hn u 0).length)
    (ho2 : s₁.mem 11 (3 * u + 2) = s₁.mem 11 (3 * u + 1) + (triBlkList G hn u 1).length)
    (hcur : s₁.regs 2 = s₁.mem 11 (3 * u + 2) + (triBlkList G hn u 2).length)
    (hl0 : ∀ k (hk : k < (triBlkList G hn u 0).length),
      s₁.mem 12 (s₁.mem 11 (3 * u) + k) = (triBlkList G hn u 0)[k])
    (hl1 : ∀ k (hk : k < (triBlkList G hn u 1).length),
      s₁.mem 12 (s₁.mem 11 (3 * u + 1) + k) = (triBlkList G hn u 1)[k])
    (hl2 : ∀ k (hk : k < (triBlkList G hn u 2).length),
      s₁.mem 12 (s₁.mem 11 (3 * u + 2) + k) = (triBlkList G hn u 2)[k]) :
    triBlocksOk G hn (u + 1) s₁ := by
  refine ⟨fun _ ↦ ?_, fun v hv c hc ↦ ?_, hm11z, hm12z⟩
  · rw [hm11p 0 (by omega)]; exact hblk.1 (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | hvu
    · have hprev := hblk.2.1 v hlt c hc
      dsimp only at hprev ⊢
      have hidx_lt : 3 * v + c < 3 * u := by omega
      have hoff_le : s₀.mem 11 (3 * v + c) ≤ s₀.regs 2 :=
        triBlocksOk_off_le G hn u s₀ hblk _ hidx_lt
      rw [hm11p (3 * v + c) hidx_lt]
      have hne_end : 3 * v + c + 1 ≠ 3 * (u + 1) := by omega
      simp only [hne_end, ↓reduceIte]
      by_cases hlast : 3 * v + c + 1 = 3 * u
      · rw [hlast, ho0]
        simp only [hlast, ↓reduceIte] at hprev
        refine ⟨hprev.1, fun k hk ↦ ?_⟩
        rw [hm12p _ (by omega)]; exact hprev.2 k hk
      · rw [hm11p (3 * v + c + 1) (by omega)]
        simp only [hlast, ↓reduceIte] at hprev
        have hoff1_le : s₀.mem 11 (3 * v + c + 1) ≤ s₀.regs 2 :=
          triBlocksOk_off_le G hn u s₀ hblk _ (by omega)
        refine ⟨hprev.1, fun k hk ↦ ?_⟩
        rw [hm12p _ (by omega)]; exact hprev.2 k hk
    · subst hvu; dsimp only
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
      · simp only [show 3 * v + 0 + 1 ≠ 3 * (v + 1) by omega, ↓reduceIte, Nat.add_zero]
        exact ⟨by omega, hl0⟩
      · simp only [show 3 * v + 1 + 1 ≠ 3 * (v + 1) by omega, ↓reduceIte]
        exact ⟨by omega, hl1⟩
      · simp only [show 3 * v + 2 + 1 = 3 * (v + 1) by omega, ↓reduceIte]
        exact ⟨hcur, hl2⟩

private theorem triBlocksOk_stepV_singleton1 (G : TriangleInst) (hn : 1 ≤ G.n)
    (u dst : ℕ) (hu0 : 0 < u) (hu : u < 6 * G.n + 2) (s s0 : RAMState)
    (hblk : triBlocksOk G hn u s) (hs0m : s0.mem = s.mem)
    (hlst0 : triBlkList G hn u 0 = []) (hlst1 : triBlkList G hn u 1 = [dst])
    (hlst2 : triBlkList G hn u 2 = []) :
    triBlocksOk G hn (u + 1)
      (((((s0.setMem 11 (3 * u) (s.regs 2)).setMem 11 (3 * u + 1) (s.regs 2)).setMem 12
        (s.regs 2) dst).setReg 2 (s.regs 2 + 1)).setMem 11 (3 * u + 2) (s.regs 2 + 1)) := by
  refine triBlocksOk_stepV G hn u hu0 hu s _ hblk
    (fun a ha ↦ by simp [RAMState.setMem_eq, hs0m, show a ≠ 3 * u + 2 by omega,
      show a ≠ 3 * u + 1 by omega, show a ≠ 3 * u by omega])
    (fun a ha ↦ by simp [RAMState.setMem_eq, hs0m, show a ≠ 3 * u + 2 by omega,
      show a ≠ 3 * u + 1 by omega, show a ≠ 3 * u by omega, hblk.2.2.1 a (by omega)])
    (fun a ha ↦ by simp [RAMState.setMem_eq, hs0m, show a ≠ s.regs 2 by omega])
    (fun a ha ↦ by
      simp only [RAMState.setMem_regs, RAMState.setReg_regs_self] at ha
      simp [RAMState.setMem_eq, hs0m, show a ≠ s.regs 2 by omega, hblk.2.2.2 a (by omega)])
    (by simp [RAMState.setMem_eq]) (by simp [hlst0, RAMState.setMem_eq])
    (by simp [hlst1, RAMState.setMem_eq]) (by simp [hlst2, RAMState.setMem_eq])
    (fun k hk ↦ by simp [hlst0] at hk)
    (fun k hk ↦ by
      simp only [hlst1, List.length_singleton] at hk ⊢
      rcases (by omega : k = 0) with rfl
      simp [RAMState.setMem_eq])
    (fun k hk ↦ by simp [hlst2] at hk)

private def triSBody : RAMProg := RAMProg.seqList
  [ .assign 23 (.binOp .mul (.lit 3) (.binOp .add (.lit 2) (.reg 20)))
  , .store (.lit 11) (.reg 23) (.reg 2)
  , .store (.lit 11) (.binOp .add (.reg 23) (.lit 1)) (.reg 2)
  , .ite (.binOp .lt (.binOp .add (.reg 20) (.lit 1)) (.reg 0))
      (RAMProg.seqList
        [ .store (.lit 12) (.reg 2) (.binOp .add (.lit 3) (.reg 20))
        , .assign 2 (.binOp .add (.reg 2) (.lit 1))
        ])
      .skip
  , .store (.lit 12) (.reg 2)
      (.binOp .add (.binOp .add (.lit 2) (.binOp .mul (.lit 2) (.reg 0))) (.reg 20))
  , .assign 2 (.binOp .add (.reg 2) (.lit 1))
  , .store (.lit 11) (.binOp .add (.reg 23) (.lit 2)) (.reg 2) ]

private theorem tri_ne_2_23 : (2 : ℕ) ≠ 23 := by decide
private theorem tri_ne_2_20 : (2 : ℕ) ≠ 20 := by decide
private theorem tri_ne_0_23 : (0 : ℕ) ≠ 23 := by decide
private theorem tri_ne_0_20 : (0 : ℕ) ≠ 20 := by decide
private theorem tri_ne_20_23 : (20 : ℕ) ≠ 23 := by decide

private theorem triPrepChunk1_step (G : TriangleInst) (hn : 1 ≤ G.n)
    (i : ℕ) (hi : i < G.n) (s : RAMState)
    (hBase : triBaseInv G.n s) (acur : s.regs 2 ≤ 1 + 2 * i)
    (ablk : triBlocksOk G hn (2 + i) s) :
    let r := triSBody.exec (encodeTriangle G) (s.setReg 20 i)
    (triBaseInv G.n r.1 ∧ r.1.regs 2 ≤ 1 + 2 * (i + 1) ∧
      triBlocksOk G hn (2 + (i + 1)) r.1) ∧
    r.2.1 ≤ 25 ∧ r.2.2 ≤ triPrepB G.n := by
  rcases hBase with ⟨a0, a1, ar30, amo⟩
  have hB_N : 3 * (6 * G.n + 2) + 20 ≤ triPrepB G.n := le_max_right _ _
  have hu_lt : 2 + i < 6 * G.n + 2 := by omega
  have hlst0 : triBlkList G hn (2 + i) 0 = [] := by
    rw [triDB_adj_map_val G hn (2 + i) 0 hu_lt (by omega)]; simp
  have hlst1 : triBlkList G hn (2 + i) 1 =
      if i + 1 < G.n then [2 + i + 1, 2 + 2 * G.n + i] else [2 + 2 * G.n + i] := by
    rw [triDB_adj_map_val G hn (2 + i) 1 hu_lt (by omega)]
    simp [show 2 ≤ 2 + i ∧ 2 + i < 2 + G.n by omega]
  have hlst2 : triBlkList G hn (2 + i) 2 = [] := by
    rw [triDB_adj_map_val G hn (2 + i) 2 hu_lt (by omega)]
    simp [show 2 + i ≠ 1 + 2 * G.n by omega]
  dsimp [-ne_eq, triBaseInv, triSBody, RAMProg.exec_ite, RAMProg.exec_forRange,
    RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_self, a0, RAMState.setReg_regs_ne _ tri_ne_2_23,
    RAMState.setReg_regs_ne _ tri_ne_2_20, RAMState.setReg_regs_ne _ tri_ne_0_23,
    RAMState.setReg_regs_ne _ tri_ne_0_20, RAMState.setReg_regs_ne _ tri_ne_20_23]
  by_cases hlt : i + 1 < G.n
  · simp only [hlt, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
      RAMState.setReg_regs_self, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (23 : ℕ) ≠ 2), a0]
    refine ⟨⟨⟨by simp, by simp [a1], fun r hr ↦ by
        simp [RAMState.setReg_eq, show r ≠ 2 by omega, show r ≠ 23 by omega,
          show r ≠ 20 by omega, ar30 r hr],
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, amo b hb1 hb2 a]⟩,
      by omega, ?_⟩, by omega, by repeat first | apply max_le | omega⟩
    rw [show 2 + (i + 1) = (2 + i) + 1 by omega]
    refine triBlocksOk_stepV G hn (2 + i) (by omega) hu_lt s _ ablk
      (fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ 3 * (2 + i) + 2 by omega,
        show a ≠ 3 * (2 + i) + 1 by omega, show a ≠ 3 * (2 + i) by omega])
      (fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ 3 * (2 + i) + 2 by omega,
        show a ≠ 3 * (2 + i) + 1 by omega, show a ≠ 3 * (2 + i) by omega,
        ablk.2.2.1 a (by omega)])
      (fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ s.regs 2 + 1 by omega,
        show a ≠ s.regs 2 by omega])
      (fun a ha ↦ by
        simp only [RAMState.setMem_regs, RAMState.setReg_regs_self] at ha
        simp [RAMState.setMem_eq, show a ≠ s.regs 2 + 1 by omega, show a ≠ s.regs 2 by omega,
          ablk.2.2.2 a (by omega)])
      (by simp [RAMState.setMem_eq])
      (by simp [hlst0, RAMState.setMem_eq])
      (by simp [hlst1, hlt, RAMState.setMem_eq])
      (by simp [hlst2, RAMState.setMem_eq])
      (fun k hk ↦ by simp [hlst0] at hk)
      (fun k hk ↦ by
        simp only [hlst1, hlt, ↓reduceIte, List.length_cons, List.length_nil] at hk ⊢
        simp only [RAMState.setMem_eq, show 3 * (2 + i) + 1 ≠ 3 * (2 + i) + 2 by omega,
          ↓reduceIte, show ¬ (12 : ℕ) = 11 by decide, false_and]
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · simp; omega
        · simp)
      (fun k hk ↦ by simp [hlst2] at hk)
  · simp only [hlt, ↓reduceIte, ne_eq, not_true_eq_false,
      RAMState.setReg_regs_self, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (23 : ℕ) ≠ 2), a0]
    refine ⟨⟨⟨by simp, by simp [a1], fun r hr ↦ by
        simp [RAMState.setReg_eq, show r ≠ 2 by omega, show r ≠ 23 by omega,
          show r ≠ 20 by omega, ar30 r hr],
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, amo b hb1 hb2 a]⟩,
      by omega, ?_⟩, by omega, by repeat first | apply max_le | omega⟩
    rw [show 2 + (i + 1) = (2 + i) + 1 by omega]
    exact triBlocksOk_stepV_singleton1 G hn (2 + i) (2 + 2 * G.n + i) (by omega) hu_lt s _ ablk
      rfl hlst0 (by simp [hlst1, hlt]) hlst2

private def triTBody : RAMProg := RAMProg.seqList
  [ .assign 23 (.binOp .mul (.lit 3)
      (.binOp .add (.binOp .add (.lit 2) (.reg 0)) (.reg 20)))
  , .store (.lit 11) (.reg 23) (.reg 2)
  , .store (.lit 11) (.binOp .add (.reg 23) (.lit 1)) (.reg 2)
  , .ite (.binOp .lt (.binOp .add (.reg 20) (.lit 1)) (.reg 0))
      (RAMProg.seqList
        [ .store (.lit 12) (.reg 2)
            (.binOp .add (.binOp .add (.lit 3) (.reg 0)) (.reg 20))
        , .assign 2 (.binOp .add (.reg 2) (.lit 1))
        ])
      .skip
  , .store (.lit 11) (.binOp .add (.reg 23) (.lit 2)) (.reg 2)
  , .ite (.binOp .eq (.binOp .add (.reg 20) (.lit 1)) (.reg 0))
      (RAMProg.seqList
        [ .store (.lit 12) (.reg 2) (.lit 1)
        , .assign 2 (.binOp .add (.reg 2) (.lit 1))
        ])
      .skip ]

private theorem triPrepChunk2_step (G : TriangleInst) (hn : 1 ≤ G.n)
    (i : ℕ) (hi : i < G.n) (s : RAMState)
    (hBase : triBaseInv G.n s) (acur : s.regs 2 ≤ 1 + 2 * G.n + i)
    (ablk : triBlocksOk G hn (2 + G.n + i) s) :
    let r := triTBody.exec (encodeTriangle G) (s.setReg 20 i)
    (triBaseInv G.n r.1 ∧ r.1.regs 2 ≤ 1 + 2 * G.n + (i + 1) ∧
      triBlocksOk G hn (2 + G.n + (i + 1)) r.1) ∧
    r.2.1 ≤ 25 ∧ r.2.2 ≤ triPrepB G.n := by
  rcases hBase with ⟨a0, a1, ar30, amo⟩
  have hB_N : 3 * (6 * G.n + 2) + 20 ≤ triPrepB G.n := le_max_right _ _
  have hu_lt : 2 + G.n + i < 6 * G.n + 2 := by omega
  have hlst0 : triBlkList G hn (2 + G.n + i) 0 = [] := by
    rw [triDB_adj_map_val G hn (2 + G.n + i) 0 hu_lt (by omega)]; simp
  have hlst1 : triBlkList G hn (2 + G.n + i) 1 =
      if i + 1 < G.n then [2 + G.n + i + 1] else [] := by
    rw [triDB_adj_map_val G hn (2 + G.n + i) 1 hu_lt (by omega)]
    simp [show 2 + G.n ≤ 2 + G.n + i ∧ 2 + G.n + i < 2 + 2 * G.n by omega]
  have hlst2 : triBlkList G hn (2 + G.n + i) 2 = if i + 1 = G.n then [1] else [] := by
    rw [triDB_adj_map_val G hn (2 + G.n + i) 2 hu_lt (by omega)]
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show 2 + G.n + i ≠ 0 by omega, ↓reduceIte]
    by_cases he : i + 1 = G.n
    · simp [he, show 2 + G.n + i = 1 + 2 * G.n by omega]
    · simp [he, show 2 + G.n + i ≠ 1 + 2 * G.n by omega]
  dsimp [-ne_eq, triBaseInv, triTBody, RAMProg.exec_ite, RAMProg.exec_forRange,
    RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_self, a0, RAMState.setReg_regs_ne _ tri_ne_2_23,
    RAMState.setReg_regs_ne _ tri_ne_2_20, RAMState.setReg_regs_ne _ tri_ne_0_23,
    RAMState.setReg_regs_ne _ tri_ne_0_20, RAMState.setReg_regs_ne _ tri_ne_20_23]
  by_cases hlt : i + 1 < G.n
  · have hne : i + 1 ≠ G.n := by omega
    simp only [hlt, hne, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false,
      RAMState.setReg_regs_self, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (23 : ℕ) ≠ 2), a0]
    refine ⟨⟨⟨by simp, by simp [a1], fun r hr ↦ by
        simp [RAMState.setReg_eq, show r ≠ 2 by omega, show r ≠ 23 by omega,
          show r ≠ 20 by omega, ar30 r hr],
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, amo b hb1 hb2 a]⟩,
      by omega, ?_⟩, by omega, by repeat first | apply max_le | omega⟩
    rw [show 2 + G.n + (i + 1) = (2 + G.n + i) + 1 by omega]
    exact triBlocksOk_stepV_singleton1 G hn (2 + G.n + i) (3 + G.n + i) (by omega) hu_lt s _ ablk
      rfl hlst0 (by simp only [hlst1, hlt, ↓reduceIte]; congr 1; omega) (by simp [hlst2, hne])
  · have he : i + 1 = G.n := by omega
    simp only [hlt, eq_true he, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
      not_true_eq_false, RAMState.setReg_regs_self, RAMState.setMem_regs,
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 23),
      RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 20),
      RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 23), a0]
    refine ⟨⟨⟨by simp [a0], by simp [a1], fun r hr ↦ by
        simp [RAMState.setReg_eq, show r ≠ 2 by omega, show r ≠ 23 by omega,
          show r ≠ 20 by omega, ar30 r hr],
        fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, amo b hb1 hb2 a]⟩,
      by omega, ?_⟩, by omega, by repeat first | apply max_le | omega⟩
    rw [show 2 + G.n + (i + 1) = (2 + G.n + i) + 1 by omega]
    refine triBlocksOk_stepV G hn (2 + G.n + i) (by omega) hu_lt s _ ablk
      (fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ 3 * (2 + G.n + i) + 2 by omega,
        show a ≠ 3 * (2 + G.n + i) + 1 by omega,
        show a ≠ 3 * (2 + G.n + i) by omega])
      (fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ 3 * (2 + G.n + i) + 2 by omega,
        show a ≠ 3 * (2 + G.n + i) + 1 by omega,
        show a ≠ 3 * (2 + G.n + i) by omega, ablk.2.2.1 a (by omega)])
      (fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ s.regs 2 by omega])
      (fun a ha ↦ by
        simp only [RAMState.setReg_regs_self] at ha
        simp [RAMState.setMem_eq, show a ≠ s.regs 2 by omega, ablk.2.2.2 a (by omega)])
      (by simp [RAMState.setMem_eq])
      (by simp [hlst0, RAMState.setMem_eq])
      (by simp [hlst1, hlt, RAMState.setMem_eq])
      (by simp [hlst2, he, RAMState.setMem_eq])
      (fun k hk ↦ by simp [hlst0] at hk)
      (fun k hk ↦ by simp [hlst1, hlt] at hk)
      (fun k hk ↦ by
        simp only [hlst2, he, ↓reduceIte, List.length_singleton] at hk ⊢
        rcases (by omega : k = 0) with rfl
        simp [RAMState.setMem_eq])

private def triAdjBody : RAMProg := RAMProg.seqList
  [ .readIn 25 1 (.binOp .add (.binOp .mul (.reg 20) (.reg 0)) (.reg 22))
  , .ite (.reg 25)
      (RAMProg.seqList
        [ .store (.lit 12) (.reg 2) (.binOp .add (.reg 24) (.reg 22))
        , .assign 2 (.binOp .add (.reg 2) (.lit 1))
        ])
      .skip ]

private def triLayerXBody : RAMProg := RAMProg.seqList
  [ .assign 23 (.binOp .mul (.lit 3)
      (.binOp .add (.binOp .add (.lit 2)
        (.binOp .mul (.binOp .add (.lit 2) (.reg 21)) (.reg 0))) (.reg 20)))
  , .store (.lit 11) (.reg 23) (.reg 2)
  , .store (.lit 11) (.binOp .add (.reg 23) (.lit 1)) (.reg 2)
  , .assign 24 (.binOp .add (.lit 2)
      (.binOp .mul (.binOp .add (.lit 3) (.reg 21)) (.reg 0)))
  , .forRange 22 (.reg 0) triAdjBody
  , .store (.lit 11) (.binOp .add (.reg 23) (.lit 2)) (.reg 2) ]

private theorem triPrepLayerX_step (G : TriangleInst) (hn : 1 ≤ G.n)
    (l : ℕ) (hl : l < 3) (x : ℕ) (hx : x < G.n) (sx : RAMState)
    (hBase : triBaseInv G.n sx) (x21 : sx.regs 21 = l)
    (xcur : sx.regs 2 ≤ 1 + 3 * G.n + l * G.n * G.n + x * G.n)
    (xblk : triBlocksOk G hn (2 + 2 * G.n + l * G.n + x) sx) :
    let r := triLayerXBody.exec (encodeTriangle G) (sx.setReg 20 x)
    (triBaseInv G.n r.1 ∧ r.1.regs 21 = l ∧
      r.1.regs 2 ≤ 1 + 3 * G.n + l * G.n * G.n + (x + 1) * G.n ∧
      triBlocksOk G hn (2 + 2 * G.n + l * G.n + (x + 1)) r.1) ∧
    r.2.1 ≤ 15 * G.n + 15 ∧ r.2.2 ≤ triPrepB G.n := by
  rcases hBase with ⟨x0, x1, xr30, xmo⟩
  have hB_N : 3 * (6 * G.n + 2) + 20 ≤ triPrepB G.n := le_max_right _ _
  have hB_E : 3 * G.n * G.n + 5 * G.n + 20 ≤ triPrepB G.n := le_max_left _ _
  set u := 2 + 2 * G.n + l * G.n + x
  have hu_lt : u < 6 * G.n + 2 := by
    have : l * G.n ≤ 2 * G.n := Nat.mul_le_mul_right G.n (by omega); omega
  set cur0 := sx.regs 2
  set sxPre := ((((sx.setReg 20 x).setReg 23 (3 * u)).setMem 11 (3 * u) cur0).setMem
    11 (3 * u + 1) cur0).setReg 24 (2 + (3 + l) * G.n)
  let prefY : ℕ → List ℕ := fun y ↦
    (((List.finRange G.n).take y).filter (fun z ↦ G.adj ⟨x, hx⟩ z)).map
      (fun z ↦ 2 + (3 + l) * G.n + z.val)
  let InvY : ℕ → RAMState → Prop := fun y sy ↦
    triBaseInv G.n sy ∧ sy.regs 20 = x ∧ sy.regs 21 = l ∧ sy.regs 23 = 3 * u ∧
    sy.regs 24 = 2 + (3 + l) * G.n ∧
    sy.regs 2 = cur0 + (prefY y).length ∧
    (∀ a, sy.mem 11 a = sxPre.mem 11 a) ∧
    (∀ a < cur0, sy.mem 12 a = sx.mem 12 a) ∧
    (∀ k (hk : k < (prefY y).length), sy.mem 12 (cur0 + k) = (prefY y)[k]) ∧
    (∀ a ≥ cur0 + (prefY y).length, sy.mem 12 a = 0)
  have hpref_len : ∀ y ≤ G.n, (prefY y).length ≤ y := fun y hy ↦ by
    calc (prefY y).length
        = (((List.finRange G.n).take y).filter (fun z ↦ G.adj ⟨x, hx⟩ z)).length := by
          simp [prefY]
      _ ≤ ((List.finRange G.n).take y).length := List.length_filter_le _ _
      _ ≤ y := by simp
  have hY := RAMProg.execFor_inv 22 (triAdjBody.exec (encodeTriangle G)) G.n InvY
    (fun _ ↦ 12) (triPrepB G.n)
    (fun y hy sy hsy ↦ by
      rcases hsy with ⟨⟨y0, y1, yr30, ymo⟩, y20, y21, y23, y24, ycur, ym11, ym12p, ym12k, ym12z⟩
      have hlen_y : (prefY y).length ≤ y := hpref_len y (by omega)
      have hcur_le_B : cur0 + (prefY y).length + 2 ≤ triPrepB G.n := by
        have h1 : l * G.n * G.n + x * G.n + y + 2 ≤ 3 * G.n * G.n + G.n := by
          have hl_le : l + 1 ≤ 3 := by omega
          calc l * G.n * G.n + x * G.n + y + 2
              ≤ l * G.n * G.n + (G.n - 1) * G.n + G.n + 1 := by
                have := Nat.mul_le_mul_right G.n (by omega : x ≤ G.n - 1); omega
            _ = l * G.n * G.n + G.n * G.n + 1 := by
                cases hnn : G.n with | zero => omega | succ m => simp; ring
            _ = (l + 1) * G.n * G.n + 1 := by ring
            _ ≤ 3 * G.n * G.n + 1 := by
                have := Nat.mul_le_mul_right G.n (Nat.mul_le_mul_right G.n hl_le); omega
            _ ≤ 3 * G.n * G.n + G.n := by omega
        omega
      have hxn_le : x * G.n + y ≤ triPrepB G.n := by
        have : x * G.n ≤ G.n * G.n := Nat.mul_le_mul_right G.n (by omega)
        have : 3 * G.n * G.n = 3 * (G.n * G.n) := by ring
        omega
      have h3l_le : 2 + (3 + l) * G.n + y ≤ triPrepB G.n := by
        have h1 : (3 + l) * G.n ≤ 5 * G.n := Nat.mul_le_mul_right G.n (by omega)
        have h2 : G.n ≤ G.n * G.n := Nat.le_mul_self G.n
        have h3 : 3 * G.n * G.n = 3 * (G.n * G.n) := by ring
        omega
      have htake : (List.finRange G.n).take (y + 1) = (List.finRange G.n).take y ++ [⟨y, hy⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hy]),
          Option.toList_some]; simp
      have hread_adj : (encodeTriangle G).read 1 (x * G.n + y) =
          if G.adj ⟨x, hx⟩ ⟨y, hy⟩ then 1 else 0 :=
        encodeTriangle_read_adj G ⟨x, hx⟩ ⟨y, hy⟩
      dsimp [-ne_eq, InvY, triBaseInv, triAdjBody, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 22),
        RAMState.setReg_regs_ne _ (by decide : (20 : ℕ) ≠ 22), y0, y20, hread_adj]
      cases hadj : G.adj ⟨x, hx⟩ ⟨y, hy⟩
      · have hpref_eq : prefY (y + 1) = prefY y := by
          simp [prefY, htake, List.filter_append, hadj]
        simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
        refine ⟨⟨⟨by simp [y0], by simp [y1], fun r hr ↦ by
            simp [RAMState.setReg_eq, show r ≠ 25 by omega, show r ≠ 22 by omega, yr30 r hr],
            ymo⟩, by simp [y20], by simp [y21], by simp [y23], by simp [y24],
          by simp [hpref_eq, ycur], ym11, ym12p, by simpa [hpref_eq] using ym12k,
          by simpa [hpref_eq] using ym12z⟩, by omega, by repeat first | apply max_le | omega⟩
      · have hpref_eq : prefY (y + 1) = prefY y ++ [2 + (3 + l) * G.n + y] := by
          simp [prefY, htake, List.filter_append, hadj]
        simp only [↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
          RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 25),
          RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 22),
          RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 25),
          RAMState.setReg_regs_ne _ (by decide : (24 : ℕ) ≠ 22),
          RAMState.setReg_regs_ne _ (by decide : (22 : ℕ) ≠ 25), ycur, y24]
        refine ⟨⟨⟨by simp [y0], by simp [y1], fun r hr ↦ by
            simp [RAMState.setReg_eq, show r ≠ 2 by omega, show r ≠ 25 by omega,
              show r ≠ 22 by omega, yr30 r hr],
            fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb2, ymo b hb1 hb2 a]⟩,
          by simp [y20], by simp [y21], by simp [y23], by simp [y24],
          by simp [hpref_eq]; omega,
          fun a ↦ by simp [RAMState.setMem_eq, ym11 a],
          fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ cur0 + (prefY y).length by omega,
            ym12p a ha],
          fun k hk ↦ ?_,
          fun a ha ↦ by
            rw [hpref_eq, List.length_append, List.length_singleton] at ha
            simp [RAMState.setMem_eq, show a ≠
              cur0 + (prefY y).length by omega, ym12z a (by omega)]⟩, by omega,
                by repeat first | apply max_le | omega⟩
        simp only [hpref_eq] at hk ⊢
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt_k | rfl
        · rw [List.getElem_append_left hlt_k]
          simp [RAMState.setMem_eq, show k ≠ (prefY y).length by omega, ym12k k hlt_k]
        · rw [List.getElem_append_right le_rfl]
          simp [RAMState.setMem_eq])
    sxPre ⟨⟨by simp [sxPre, x0], by simp [sxPre, x1], fun r hr ↦ by
        simp [sxPre, RAMState.setReg_eq, show r ≠ 24 by omega, show r ≠ 23 by omega,
          show r ≠ 20 by omega, xr30 r hr],
        fun b hb1 hb2 a ↦ by simp [sxPre, RAMState.setMem_eq, hb1, xmo b hb1 hb2 a]⟩,
      by simp [sxPre], by simp [sxPre, x21], by simp [sxPre], by simp [sxPre],
      by simp [sxPre, prefY, cur0], fun _ ↦ rfl,
      fun a _ ↦ by simp [sxPre, RAMState.setMem_eq],
      fun k hk ↦ by simp [prefY] at hk,
      fun a ha ↦ by simp [prefY] at ha; simp [sxPre, RAMState.setMem_eq, xblk.2.2.2 a ha]⟩
  rcases hrY : RAMProg.execFor 22 (triAdjBody.exec (encodeTriangle G)) G.n 0 sxPre with
    ⟨syF, sY, mY⟩
  rw [hrY] at hY; dsimp only at hY
  rcases hY with ⟨⟨⟨y0, y1, yr30, ymo⟩, _, y21, y23, _, ycur, ym11, ym12p, ym12k, ym12z⟩,
    hsY, hmY⟩
  have hpref_n : prefY G.n = triBlkList G hn u 1 := by
    rw [triDB_adj_map_val G hn u 1 hu_lt (by omega)]
    have h4 : 2 + 2 * G.n ≤ u ∧ u < 2 + 5 * G.n := by
      have : l * G.n ≤ 2 * G.n := Nat.mul_le_mul_right G.n (by omega); omega
    have hoff : u - (2 + 2 * G.n) = l * G.n + x := by omega
    have hdiv : (u - (2 + 2 * G.n)) / G.n = l := by
      rw [hoff, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < G.n),
        Nat.div_eq_of_lt hx, Nat.zero_add]
    have hmod : (u - (2 + 2 * G.n)) % G.n = x := by
      rw [hoff, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    simp only [show ¬ (2 ≤ u ∧ u < 2 + G.n) by omega,
      show ¬ (2 + G.n ≤ u ∧ u < 2 + 2 * G.n) by omega, h4, ↓reduceDIte,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hdiv, hmod, prefY,
      show (List.finRange G.n).take G.n = List.finRange G.n from
        List.take_of_length_le (by simp)]
    congr 1; funext z; ring
  have hlst0 : triBlkList G hn u 0 = [] := by
    rw [triDB_adj_map_val G hn u 0 hu_lt (by omega)]; simp
  have hlst2 : triBlkList G hn u 2 = [] := by
    rw [triDB_adj_map_val G hn u 2 hu_lt (by omega)]
    simp [show u ≠ 0 by omega, show u ≠ 1 + 2 * G.n by omega]
  have hrunX : triLayerXBody.exec (encodeTriangle G) (sx.setReg 20 x) =
      (syF.setMem 11 (3 * u + 2) (syF.regs 2), 16 + sY,
        max (max (3 * u) (max 3 (max u (max (2 + (2 + l) * G.n)
          (max 2 (max ((2 + l) * G.n) (max (2 + l) (max 2 (max l (max G.n x))))))))))
          (max (max 11 (max (3 * u) cur0))
            (max (max 11 (max (3 * u + 1) (max (3 * u) (max 1 cur0))))
              (max (max (2 + (3 + l) * G.n) (max 2 (max ((3 + l) * G.n)
                (max (3 + l) (max 3 (max l G.n))))))
                (max (max G.n mY)
                  (max 11 (max (3 * u + 2) (max (3 * u) (max 2 (syF.regs 2)))))))))) := by
    let pPre : List RAMProg :=
      [ .assign 23 (.binOp .mul (.lit 3)
          (.binOp .add (.binOp .add (.lit 2)
            (.binOp .mul (.binOp .add (.lit 2) (.reg 21)) (.reg 0))) (.reg 20)))
      , .store (.lit 11) (.reg 23) (.reg 2)
      , .store (.lit 11) (.binOp .add (.reg 23) (.lit 1)) (.reg 2)
      , .assign 24 (.binOp .add (.lit 2)
          (.binOp .mul (.binOp .add (.lit 3) (.reg 21)) (.reg 0))) ]
    let pMid : List RAMProg := [.forRange 22 (.reg 0) triAdjBody]
    let pPost : List RAMProg := [.store (.lit 11) (.binOp .add (.reg 23) (.lit 2)) (.reg 2)]
    have hsp : triLayerXBody = RAMProg.seqList (pPre ++ (pMid ++ pPost)) := rfl
    have hPre : (RAMProg.seqList pPre).exec (encodeTriangle G) (sx.setReg 20 x) =
        (sxPre, 13,
          max (max (3 * u) (max 3 (max u (max (2 + (2 + l) * G.n)
            (max 2 (max ((2 + l) * G.n) (max (2 + l) (max 2 (max l (max G.n x))))))))))
            (max (max 11 (max (3 * u) cur0))
              (max (max 11 (max (3 * u + 1) (max (3 * u) (max 1 cur0))))
                (max (2 + (3 + l) * G.n) (max 2 (max ((3 + l) * G.n)
                  (max (3 + l) (max 3 (max l G.n))))))))) := by
      dsimp [-ne_eq, pPre, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 20),
        RAMState.setReg_regs_ne _ (by decide : (21 : ℕ) ≠ 23),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 20),
        RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 23),
        RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 23),
        RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 20),
        x21, x0, show 2 + (2 + l) * G.n + x = u by ring, sxPre, cur0]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [max_assoc]
    have hMid : (RAMProg.seqList pMid).exec (encodeTriangle G) sxPre =
        (syF, 1 + sY, max G.n mY) := by
      dsimp [-ne_eq, pMid, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [show sxPre.regs 0 = G.n from by simp [sxPre, x0], hrY]
    have hPost : (RAMProg.seqList pPost).exec (encodeTriangle G) syF =
        (syF.setMem 11 (3 * u + 2) (syF.regs 2), 2,
          max 11 (max (max (3 * u + 2) (max (3 * u) 2)) (syF.regs 2))) := by
      dsimp [-ne_eq, pPost, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      rw [y23]
    rw [hsp, seqList_append_exec_tri, hPre]; dsimp only
    rw [seqList_append_exec_tri, hMid]; dsimp only
    rw [hPost]; dsimp only
    refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
    simp only [max_assoc]
  rw [hrunX]; dsimp only
  have hsY_le : sY ≤ 13 * G.n := by
    have : (Finset.range G.n).sum (fun _ ↦ 12) = 12 * G.n := by simp; ring
    omega
  have hmY_le : mY ≤ triPrepB G.n := hmY.trans (max_le (by omega) le_rfl)
  have hlen_n : (prefY G.n).length ≤ G.n := hpref_len G.n le_rfl
  have hcurF_le : syF.regs 2 ≤ 1 + 3 * G.n + l * G.n * G.n + (x + 1) * G.n := by
    have : (x + 1) * G.n = x * G.n + G.n := by ring
    omega
  have hcurF_B : syF.regs 2 ≤ triPrepB G.n := by
    have : l * G.n * G.n + (x + 1) * G.n ≤ 3 * G.n * G.n := by
      have h1 : (x + 1) * G.n ≤ G.n * G.n := Nat.mul_le_mul_right G.n (by omega)
      have h2 : (l + 1) * G.n * G.n ≤ 3 * G.n * G.n :=
        Nat.mul_le_mul_right G.n (Nat.mul_le_mul_right G.n (by omega))
      nlinarith
    omega
  have h3l_B : 2 + (3 + l) * G.n ≤ triPrepB G.n := by
    have : (3 + l) * G.n ≤ 5 * G.n := Nat.mul_le_mul_right G.n (by omega); omega
  have h2l_B : 2 + (2 + l) * G.n ≤ triPrepB G.n := by
    have : (2 + l) * G.n ≤ 4 * G.n := Nat.mul_le_mul_right G.n (by omega); omega
  refine ⟨⟨⟨by simp [y0], by simp [y1], fun r hr ↦ by simpa using yr30 r hr,
      fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, ymo b hb1 hb2 a]⟩,
    by simp [y21], by simpa using hcurF_le, ?_⟩, by omega,
    by repeat first | apply max_le | exact hmY_le | omega⟩
  rw [show 2 + 2 * G.n + l * G.n + (x + 1) = u + 1 by omega]
  refine triBlocksOk_stepV G hn u (by omega) hu_lt sx _ xblk
    (fun a ha ↦ by
      simp [RAMState.setMem_eq, show a ≠ 3 * u + 2 by omega, ym11 a, sxPre,
        show a ≠ 3 * u + 1 by omega, show a ≠ 3 * u by omega])
    (fun a ha ↦ by
      simp [RAMState.setMem_eq, show a ≠ 3 * u + 2 by omega, ym11 a, sxPre,
        show a ≠ 3 * u + 1 by omega, show a ≠ 3 * u by omega, xblk.2.2.1 a (by omega)])
    (fun a ha ↦ by simp [RAMState.setMem_eq, ym12p a ha])
    (fun a ha ↦ by
      simp only [RAMState.setMem_regs] at ha
      simp [RAMState.setMem_eq, ym12z a (by omega)])
    (by simp [RAMState.setMem_eq, ym11, sxPre, cur0])
    (by simp [hlst0, RAMState.setMem_eq, ym11, sxPre, cur0])
    (by simp [← hpref_n, RAMState.setMem_eq, ym11, sxPre, ycur])
    (by simp [hlst2, RAMState.setMem_eq])
    (fun k hk ↦ by simp [hlst0] at hk)
    (fun k hk ↦ by
      simp only [← hpref_n] at hk ⊢
      have hm11_1 : (syF.setMem 11 (3 * u + 2) (syF.regs 2)).mem 11 (3 * u + 1) = cur0 := by
        simp [RAMState.setMem_eq, ym11, sxPre]
      rw [hm11_1]
      simp only [RAMState.setMem_eq, show ¬ (12 : ℕ) = 11 by decide, false_and, ↓reduceIte]
      exact ym12k k hk)
    (fun k hk ↦ by simp [hlst2] at hk)

private theorem triPrepChunk3_step (G : TriangleInst) (hn : 1 ≤ G.n)
    (l : ℕ) (hl : l < 3) (s : RAMState)
    (hBase : triBaseInv G.n s) (acur : s.regs 2 ≤ 1 + 3 * G.n + l * G.n * G.n)
    (ablk : triBlocksOk G hn (2 + 2 * G.n + l * G.n) s) :
    let r := (RAMProg.forRange 20 (.reg 0) triLayerXBody).exec (encodeTriangle G) (s.setReg 21 l)
    (triBaseInv G.n r.1 ∧ r.1.regs 2 ≤ 1 + 3 * G.n + (l + 1) * G.n * G.n ∧
      triBlocksOk G hn (2 + 2 * G.n + (l + 1) * G.n) r.1) ∧
    r.2.1 ≤ 15 * G.n * G.n + 20 * G.n + 5 ∧ r.2.2 ≤ triPrepB G.n := by
  rcases hBase with ⟨a0, a1, ar30, amo⟩
  have hB_N : 3 * (6 * G.n + 2) + 20 ≤ triPrepB G.n := le_max_right _ _
  let InvX : ℕ → RAMState → Prop := fun x sx ↦
    triBaseInv G.n sx ∧ sx.regs 21 = l ∧
    sx.regs 2 ≤ 1 + 3 * G.n + l * G.n * G.n + x * G.n ∧
    triBlocksOk G hn (2 + 2 * G.n + l * G.n + x) sx
  have hX := RAMProg.execFor_inv 20 (triLayerXBody.exec (encodeTriangle G)) G.n InvX
    (fun _ ↦ 15 * G.n + 15) (triPrepB G.n)
    (fun x hx sx hsx ↦
      triPrepLayerX_step G hn l hl x hx sx hsx.1 hsx.2.1 hsx.2.2.1 hsx.2.2.2)
    (s.setReg 21 l)
    ⟨⟨by simp [a0], by simp [a1], fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 21 by omega,
      ar30 r hr], amo⟩, by simp, by simpa using acur, by simpa [triBlocksOk_iff] using ablk⟩
  rcases hrX : RAMProg.execFor 20 (triLayerXBody.exec (encodeTriangle G)) G.n 0 (s.setReg 21 l)
    with ⟨sX, scX, mX⟩
  rw [hrX] at hX; dsimp only at hX
  rcases hX with ⟨⟨hXBase, _, hXcur, hXblk⟩, hscX, hmX⟩
  have hrunL : (RAMProg.forRange 20 (.reg 0) triLayerXBody).exec (encodeTriangle G)
      (s.setReg 21 l) = (sX, 1 + scX, max G.n mX) := by
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    rw [show (s.setReg 21 l).regs 0 = G.n from by simp [a0], hrX]
  rw [hrunL]; dsimp only
  have hscX_le : scX ≤ 15 * G.n * G.n + 16 * G.n := by
    have : (Finset.range G.n).sum (fun _ ↦ 15 * G.n + 15) = G.n * (15 * G.n + 15) := by simp
    nlinarith
  refine ⟨⟨hXBase, by nlinarith, by simpa [show (l + 1) * G.n = l * G.n + G.n by ring,
      Nat.add_assoc] using hXblk⟩, by omega,
    max_le (by omega) (hmX.trans (max_le (by omega) le_rfl))⟩

private def triL3Body : RAMProg := RAMProg.seqList
  [ .assign 23 (.binOp .mul (.lit 3)
      (.binOp .add (.binOp .add (.lit 2) (.binOp .mul (.lit 5) (.reg 0))) (.reg 20)))
  , .store (.lit 11) (.reg 23) (.reg 2)
  , .store (.lit 11) (.binOp .add (.reg 23) (.lit 1)) (.reg 2)
  , .store (.lit 12) (.reg 2) (.binOp .add (.binOp .add (.lit 2) (.reg 0)) (.reg 20))
  , .assign 2 (.binOp .add (.reg 2) (.lit 1))
  , .store (.lit 11) (.binOp .add (.reg 23) (.lit 2)) (.reg 2) ]

private theorem triPrepChunk4_step (G : TriangleInst) (hn : 1 ≤ G.n)
    (x : ℕ) (hx : x < G.n) (s : RAMState)
    (hBase : triBaseInv G.n s) (acur : s.regs 2 ≤ 1 + 3 * G.n + 3 * G.n * G.n + x)
    (ablk : triBlocksOk G hn (2 + 5 * G.n + x) s) :
    let r := triL3Body.exec (encodeTriangle G) (s.setReg 20 x)
    (triBaseInv G.n r.1 ∧ r.1.regs 2 ≤ 1 + 3 * G.n + 3 * G.n * G.n + (x + 1) ∧
      triBlocksOk G hn (2 + 5 * G.n + (x + 1)) r.1) ∧
    r.2.1 ≤ 18 ∧ r.2.2 ≤ triPrepB G.n := by
  rcases hBase with ⟨a0, a1, ar30, amo⟩
  have hB_N : 3 * (6 * G.n + 2) + 20 ≤ triPrepB G.n := le_max_right _ _
  have hB_E : 3 * G.n * G.n + 5 * G.n + 20 ≤ triPrepB G.n := le_max_left _ _
  have hu_lt : 2 + 5 * G.n + x < 6 * G.n + 2 := by omega
  have hlst0 : triBlkList G hn (2 + 5 * G.n + x) 0 = [] := by
    rw [triDB_adj_map_val G hn (2 + 5 * G.n + x) 0 hu_lt (by omega)]; simp
  have hlst1 : triBlkList G hn (2 + 5 * G.n + x) 1 = [2 + G.n + x] := by
    rw [triDB_adj_map_val G hn (2 + 5 * G.n + x) 1 hu_lt (by omega)]
    simp [show ¬ (2 ≤ 2 + 5 * G.n + x ∧ 2 + 5 * G.n + x < 2 + G.n) by omega,
      show ¬ (2 + G.n ≤ 2 + 5 * G.n + x ∧ 2 + 5 * G.n + x < 2 + 2 * G.n) by omega]
  have hlst2 : triBlkList G hn (2 + 5 * G.n + x) 2 = [] := by
    rw [triDB_adj_map_val G hn (2 + 5 * G.n + x) 2 hu_lt (by omega)]
    simp [show 2 + 5 * G.n + x ≠ 1 + 2 * G.n by omega]
  dsimp [-ne_eq, triBaseInv, triL3Body, RAMProg.exec_ite, RAMProg.exec_forRange,
    RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_self, RAMState.setMem_regs, a0,
    RAMState.setReg_regs_ne _ tri_ne_2_23, RAMState.setReg_regs_ne _ tri_ne_2_20,
    RAMState.setReg_regs_ne _ tri_ne_0_23, RAMState.setReg_regs_ne _ tri_ne_0_20,
    RAMState.setReg_regs_ne _ tri_ne_20_23, RAMState.setReg_regs_ne _ (by decide : (23 : ℕ) ≠ 2)]
  refine ⟨⟨⟨by simp [a0], by simp [a1], fun r hr ↦ by
      simp [RAMState.setReg_eq, show r ≠ 2 by omega, show r ≠ 23 by omega, show r ≠ 20 by omega,
        ar30 r hr],
      fun b hb1 hb2 a ↦ by simp [RAMState.setMem_eq, hb1, hb2, amo b hb1 hb2 a]⟩,
    by omega, ?_⟩, by omega, by repeat first | apply max_le | omega⟩
  rw [show 2 + 5 * G.n + (x + 1) = (2 + 5 * G.n + x) + 1 by omega]
  exact triBlocksOk_stepV_singleton1 G hn (2 + 5 * G.n + x) (2 + G.n + x) (by omega) hu_lt s _
    ablk rfl hlst0 hlst1 hlst2

private def triQBody : RAMProg := RAMProg.seqList
  [ .store (.lit 13) (.binOp .add (.lit 3) (.binOp .mul (.lit 2) (.reg 20))) (.lit 4)
  , .store (.lit 13) (.binOp .add (.lit 4) (.binOp .mul (.lit 2) (.reg 20))) (.lit 1) ]

private def triQInv (n curF : ℕ) (st4s : RAMState) (k : ℕ) (s : RAMState) : Prop :=
  s.regs 0 = n ∧ s.regs 1 = 6 * n + 2 ∧ s.regs 2 = curF ∧ (∀ r ≥ 30, s.regs r = 0) ∧
  (∀ b, b ≠ 13 → ∀ a, s.mem b a = st4s.mem b a) ∧
  s.mem 13 0 = 4 ∧ s.mem 13 1 = 2 ∧ s.mem 13 2 = 4 ∧
  (∀ j < k, s.mem 13 (3 + 2 * j) = 4 ∧ s.mem 13 (4 + 2 * j) = 1) ∧
  (∀ a ≥ 3 + 2 * k, s.mem 13 a = 0)

private theorem triPrepChunk5_step (G : TriangleInst) (curF : ℕ) (st4s : RAMState)
    (k : ℕ) (hk : k < G.n + 3) (s : RAMState)
    (hs : triQInv G.n curF st4s k s) :
    let r := triQBody.exec (encodeTriangle G) (s.setReg 20 k)
    triQInv G.n curF st4s (k + 1) r.1 ∧ r.2.1 ≤ 8 ∧ r.2.2 ≤ triPrepB G.n := by
  have hB_N : 3 * (6 * G.n + 2) + 20 ≤ triPrepB G.n := le_max_right _ _
  rcases hs with ⟨a0, a1, a2, ar30, amoth, am0, am1, am2, amj, amz⟩
  dsimp [-ne_eq, triQInv, triQBody, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_self]
  refine ⟨⟨by simp [a0], by simp [a1], by simp [a2],
    fun r hr ↦ by simp [RAMState.setReg_eq, show r ≠ 20 by omega, ar30 r hr],
    fun b hb a ↦ by simp [RAMState.setMem_eq, hb, amoth b hb a],
    by simp [RAMState.setMem_eq, show (0 : ℕ) ≠ 4 + 2 * k by omega,
      show (0 : ℕ) ≠ 3 + 2 * k by omega, am0],
    by simp [RAMState.setMem_eq, show (1 : ℕ) ≠ 4 + 2 * k by omega,
      show (1 : ℕ) ≠ 3 + 2 * k by omega, am1],
    by simp [RAMState.setMem_eq, show (2 : ℕ) ≠ 4 + 2 * k by omega,
      show (2 : ℕ) ≠ 3 + 2 * k by omega, am2],
    fun j hj ↦ ?_,
    fun a ha ↦ by simp [RAMState.setMem_eq, show a ≠ 4 + 2 * k by omega,
      show a ≠ 3 + 2 * k by omega, amz a (by omega)]⟩,
    by omega, by repeat first | apply max_le | omega⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · simp [RAMState.setMem_eq, show 3 + 2 * j ≠ 4 + 2 * k by omega,
      show 4 + 2 * j ≠ 3 + 2 * k by omega, (amj j hlt).1, (amj j hlt).2]
  · simp [RAMState.setMem_eq]

private theorem triDBPrep_csr (G : TriangleInst) (hn : 1 ≤ G.n) (st4 : RAMState)
    (h4blk : triBlocksOk G hn (6 * G.n + 2) st4) :
    let D := triDB G hn
    let N := 6 * G.n + 2
    let curF := st4.regs 2
    let st4s := ((((st4.setMem 11 (3 * N) curF).setMem 10 0 N).setMem 10 1 3).setMem 10 2 curF)
    (∀ i ≤ 3 * N, st4s.mem 11 i = (encodeAdjGraph D.toAdjSigmaGraph).read 1 i) ∧
    (∀ p < D.toGraphDB.edges.card, st4s.mem 12 p = (encodeAdjGraph D.toAdjSigmaGraph).read 2 p) ∧
    curF = D.toGraphDB.edges.card := by
  intro D N curF st4s
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hD_N : D.numVerts = N := rfl
  have hD_K : Fintype.card (Fin 2) + 1 = 3 := by decide
  have h11s : ∀ i, st4s.mem 11 i = if i = 3 * N then curF else st4.mem 11 i :=
    fun i ↦ by simp [st4s, RAMState.setMem_eq]
  have h12 : ∀ p, st4s.mem 12 p = st4.mem 12 p := fun p ↦ by simp [st4s, RAMState.setMem_eq]
  have h0' : st4s.mem 11 0 = 0 := by
    rw [h11s 0]; simp only [show (0 : ℕ) ≠ 3 * N by omega, ↓reduceIte]; exact h4blk.1 (by omega)
  have hstep' : ∀ (u : Fin D.numVerts) (c : Fin (Fintype.card (Fin 2) + 1)),
      let K_o := Fintype.card (Fin 2) + 1
      let lst := (D.adj u (optionCode.symm c)).map Fin.val
      st4s.mem 11 (u.val * K_o + c.val + 1) = st4s.mem 11 (u.val * K_o + c.val) + lst.length ∧
      ∀ k (hk : k < lst.length),
        st4s.mem 12 (st4s.mem 11 (u.val * K_o + c.val) + k) = lst[k] := by
    intro u c
    have hu := u.isLt; have hc := c.isLt
    have hmul : u.val * 3 = 3 * u.val := by ring
    have hp := h4blk.2.1 u.val hu c.val (by omega)
    dsimp only at hp
    have hlst : triBlkList G hn u.val c.val = (D.adj u (optionCode.symm c)).map Fin.val := by
      dsimp only [triBlkList_eq]
      simp only [show u.val < 6 * G.n + 2 from hu, show c.val < 3 by omega, ↓reduceDIte]
      rfl
    rw [hlst] at hp
    simp only [hD_K, hmul, h11s, h12, show 3 * u.val + c.val ≠ 3 * N by omega, ↓reduceIte]
    exact hp
  have hres := csrLists_eq_of_blocks D.toAdjSigmaGraph (st4s.mem 11) (st4s.mem 12) h0' hstep'
  dsimp only at hres
  have hcur_eq : curF = D.toGraphDB.edges.card := by
    have h1 := hres.1 (D.numVerts * (Fintype.card (Fin 2) + 1)) le_rfl
    have h2 := hspecD.2.2.2.2.2.2.2.1
    have h3N : D.numVerts * (Fintype.card (Fin 2) + 1) = 3 * N := by rw [hD_N, hD_K]; ring
    have h1' : st4s.mem 11 (3 * N) = D.toSigmaGraph.edges.card := by
      rw [← h3N]; exact h1.trans h2
    rw [h11s] at h1'; simp only [↓reduceIte] at h1'
    exact h1'
  exact ⟨fun i hi ↦ hres.1 i (by rw [hD_N, hD_K]; omega), hres.2, hcur_eq⟩

private theorem triDBPrep_word_bounds (G : TriangleInst) (hn : 1 ≤ G.n) (sTot : ℕ)
    (hsTot_ge : 10 ≤ sTot) (st4 : RAMState)
    (h4cur : st4.regs 2 ≤ 1 + 3 * G.n + 3 * G.n * G.n + G.n)
    (h4blk : triBlocksOk G hn (6 * G.n + 2) st4)
    (hCSR_1 : ∀ i ≤ 3 * (6 * G.n + 2),
      (if i = 3 * (6 * G.n + 2) then st4.regs 2 else st4.mem 11 i) =
        (encodeAdjGraph (triDB G hn).toAdjSigmaGraph).read 1 i)
    (hcur_eq : st4.regs 2 = (triDB G hn).toGraphDB.edges.card) :
    let inp₁ := encodeTriangle G
    let inp₂ := encodeDBQuery (triDB G hn, triQuery G.n)
    triPrepB G.n ≤ (inp₁.baseBound + sTot + 2) ^ 4 ∧
    inp₂.baseBound + 2 ≤ (inp₁.baseBound + sTot + 2) ^ 4 := by
  set inp₁ := encodeTriangle G
  set D := triDB G hn
  set q := triQuery G.n
  set inp₂ := encodeDBQuery (D, q)
  set n := G.n
  set N := 6 * n + 2
  set curF := st4.regs 2
  set B := triPrepB G.n
  have hcur_eq' : curF = D.toSigmaGraph.edges.card := hcur_eq
  have hB_N : 3 * N + 20 ≤ B := le_max_right _ _
  have hB_E : 3 * n * n + 5 * n + 20 ≤ B := le_max_left _ _
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hD_N : D.numVerts = N := rfl
  have hD_K : Fintype.card (Fin 2) + 1 = 3 := by decide
  have hr00 : inp₁.read 0 0 = n := encodeTriangle_read_0 G
  set Z := inp₁.baseBound + sTot + 2
  have hZ14 : 14 ≤ Z := by have := inp₁.two_le_baseBound; omega
  have hn_bd : n ≤ inp₁.baseBound := by rw [← hr00]; exact inp₁.read_le_baseBound 0 0
  have hnn_bd : n * n ≤ inp₁.baseBound := by
    have hlen1 : inp₁.bankLen 1 = n * n := by simp [inp₁, encodeTriangle_eq, n]
    rw [← hlen1]; exact inp₁.bankLen_le_baseBound 1
  have hZ2_16 : 16 ≤ Z ^ 2 := by clear * - hZ14; nlinarith
  have hB_le2 : B ≤ 2 * Z ^ 2 := by
    have h14Z : 14 * (inp₁.baseBound + sTot + 2) ≤ Z ^ 2 := by
      have : 14 * Z ≤ Z * Z := Nat.mul_le_mul_right Z hZ14
      simpa [pow_two, Z] using this
    have h3nn : 3 * n * n = 3 * (n * n) := by ring
    have h1 : 3 * n * n + 5 * n + 20 ≤ 2 * Z ^ 2 := by
      clear * - hn_bd hnn_bd h3nn h14Z hZ2_16 hsTot_ge; omega
    have h2 : 3 * N + 20 ≤ 2 * Z ^ 2 := by
      dsimp only [N]; clear * - hn_bd h14Z hZ2_16 hsTot_ge; omega
    exact max_le h1 h2
  have h5B : 5 * B + 2 ≤ Z ^ 4 := by
    have h16Z2 : 16 * Z ^ 2 ≤ Z ^ 4 := by
      calc 16 * Z ^ 2 ≤ Z ^ 2 * Z ^ 2 := Nat.mul_le_mul_right _ hZ2_16
        _ = Z ^ 4 := by ring
    clear * - hB_le2 h16Z2 hZ2_16; omega
  have hlen1_D : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 = 3 * N + 1 := by
    rw [hspecD.2.1, hD_N, hD_K]; ring
  have hlen2_D : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 = curF := by
    rw [hspecD.2.2.1, ← hcur_eq']
  have hinp2_bd : inp₂.baseBound + 2 ≤ Z ^ 4 := by
    have hlen2_sum : inp₂.totalWords ≤ 3 + (3 * N + 1) + curF + (2 * n + 11) := by
      have htl : q.toPrefixTokens.length = 2 * n + 11 := by
        rw [RE.length_toPrefixTokens, triQuery_nodeCount]
      simp only [inp₂, RAMInput.totalWords_eq, encodeDBQuery_eq, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega,
        show (2 : ℕ) < 3 by omega, show ¬ (3 : ℕ) < 3 by omega, ↓reduceIte, htl]
      have hl0 : (encodeAdjGraph D.toAdjSigmaGraph).len 0 = 3 := hspecD.1
      have hl1 : (encodeAdjGraph D.toAdjSigmaGraph).len 1 = 3 * N + 1 := hlen1_D
      have hl2 : (encodeAdjGraph D.toAdjSigmaGraph).len 2 = curF := hlen2_D
      rw [hl0, hl1, hl2]
    have hmax2 : inp₂.maxWord ≤ B := by
      apply Finset.sup_le; intro b hb
      apply Finset.sup_le; intro a ha
      have hread_eq : inp₂.data b a = inp₂.read b a := by
        simp only [RAMInput.read_eq, Finset.mem_range.mp hb, Finset.mem_range.mp ha, and_self,
          ↓reduceIte]
      rw [hread_eq]
      have hb4 : b < 4 := by simpa [inp₂, encodeDBQuery_eq] using Finset.mem_range.mp hb
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
      · rw [read_encodeDBQuery_lt3 D q 0 (by omega)]
        by_cases h0 : a = 0
        · subst h0; rw [hspecD.2.2.2.1, hD_N]; omega
        · by_cases h1 : a = 1
          · subst h1; rw [hspecD.2.2.2.2.1, hD_K]; omega
          · by_cases h2 : a = 2
            · subst h2; rw [hspecD.2.2.2.2.2.1, ← hcur_eq']; omega
            · rw [read_eq_zero_of_ge_bankLen_tri _ 0 a (by rw [hspecD.1]; omega)]; omega
      · rw [read_encodeDBQuery_lt3 D q 1 (by omega)]
        by_cases ha' : a ≤ 3 * N
        · rw [← hCSR_1 a ha']
          by_cases hae : a = 3 * N
          · simp only [hae, ↓reduceIte]; omega
          · simp only [hae, ↓reduceIte]
            have hle := triBlocksOk_off_le G hn N st4 h4blk a (by omega)
            dsimp only [curF] at h4cur ⊢; omega
        · rw [read_eq_zero_of_ge_bankLen_tri _ 1 a (by rw [hlen1_D]; omega)]; omega
      · rw [read_encodeDBQuery_lt3 D q 2 (by omega)]
        by_cases ha' : a < D.toGraphDB.edges.card
        · have := hspecD.2.2.2.2.2.2.2.2.2.1 a ha'; omega
        · rw [read_eq_zero_of_ge_bankLen_tri _ 2 a (by rw [hlen2_D, hcur_eq]; omega)]; omega
      · rw [read_encodeDBQuery_3, triQuery_toPrefixTokens_getD]; split_ifs <;> omega
    simp only [RAMInput.baseBound_eq]; omega
  dsimp only [Z] at h5B hinp2_bd ⊢
  exact ⟨by omega, hinp2_bd⟩

private theorem triDBPrep_banks (G : TriangleInst) (hn : 1 ≤ G.n) (st4 st5 : RAMState)
    (h4_mo : ∀ b, b ≠ 11 → b ≠ 12 → ∀ a, st4.mem b a = 0)
    (h4blk : triBlocksOk G hn (6 * G.n + 2) st4)
    (hCSR_1 : ∀ i ≤ 3 * (6 * G.n + 2),
      (if i = 3 * (6 * G.n + 2) then st4.regs 2 else st4.mem 11 i) =
        (encodeAdjGraph (triDB G hn).toAdjSigmaGraph).read 1 i)
    (hCSR_2 : ∀ i < (triDB G hn).toGraphDB.edges.card,
      st4.mem 12 i = (encodeAdjGraph (triDB G hn).toAdjSigmaGraph).read 2 i)
    (hcur_eq : st4.regs 2 = (triDB G hn).toGraphDB.edges.card)
    (h5_r30 : ∀ r, 30 ≤ r → st5.regs r = 0)
    (h5_moth : ∀ b, b ≠ 13 → ∀ a, st5.mem b a =
      ((((st4.setMem 11 (3 * (6 * G.n + 2)) (st4.regs 2)).setMem 10 0 (6 * G.n + 2)).setMem
        10 1 3).setMem 10 2 (st4.regs 2)).mem b a)
    (h5_m0 : st5.mem 13 0 = 4) (h5_m1 : st5.mem 13 1 = 2) (h5_m2 : st5.mem 13 2 = 4)
    (h5_mj : ∀ j < G.n + 3, st5.mem 13 (3 + 2 * j) = 4 ∧ st5.mem 13 (4 + 2 * j) = 1)
    (h5_mz : ∀ a, 3 + 2 * (G.n + 3) ≤ a → st5.mem 13 a = 0) :
    let n := G.n
    let N := 6 * n + 2
    let curF := st4.regs 2
    let inp₂ := encodeDBQuery (triDB G hn, triQuery G.n)
    let st5b := (st5.setMem 13 (2 * n + 9) 1).setMem 13 (2 * n + 10) 2
    let stF := (((((((((st5b.setReg 10 3).setReg 11 (3 * N + 1)).setReg 12 curF).setReg
      13 (2 * n + 11)).setReg 14 0).setReg 15 10).setReg 16 11).setReg 17 12).setReg 18 13).setReg
      19 14
    (∀ r, stF.regs (40 + r) = 0) ∧
    (∀ b a, 400 ≤ b → stF.mem b a = 0) ∧
    (∀ b, stF.regs (triLenReg b) = inp₂.bankLen b) ∧
    (∀ b a, stF.mem (stF.regs (triBankReg b)) a = inp₂.read b a) ∧
    (∀ b, stF.regs (triBankReg b) < 400) ∧
    (∀ b, stF.regs (triBankReg b) ≤ 20 + inp₂.baseBound) := by
  intro n N curF inp₂ st5b stF
  set D := triDB G hn
  set q := triQuery G.n
  set st4s := ((((st4.setMem 11 (3 * N) curF).setMem 10 0 N).setMem 10 1 3).setMem 10 2 curF)
  have hcur_eq' : curF = D.toSigmaGraph.edges.card := hcur_eq
  have hspecD := encodeAdjGraph_spec D.toAdjSigmaGraph
  have hD_N : D.numVerts = N := rfl
  have hD_K : Fintype.card (Fin 2) + 1 = 3 := by decide
  have hlen1_D : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 1 = 3 * N + 1 := by
    rw [hspecD.2.1, hD_N, hD_K]; ring
  have hlen2_D : (encodeAdjGraph D.toAdjSigmaGraph).bankLen 2 = curF := by
    rw [hspecD.2.2.1, ← hcur_eq']
  have hstF_b10 : ∀ a, stF.mem 10 a = if a = 0 then N else if a = 1 then 3
      else if a = 2 then curF else 0 := fun a ↦ by
    have h1 : stF.mem 10 a = st4s.mem 10 a := by
      simp [stF, st5b, RAMState.setMem_eq, h5_moth 10 (by decide) a, st4s, N, curF]
    rw [h1]
    simp only [st4s, RAMState.setMem_eq, show ¬ (10 : ℕ) = 11 by decide, false_and, ↓reduceIte]
    by_cases h0 : a = 0
    · subst h0; simp
    · by_cases h1 : a = 1
      · subst h1; simp
      · by_cases h2 : a = 2
        · subst h2; simp
        · simp [h0, h1, h2, h4_mo 10 (by decide) (by decide) a]
  have hstF_b11 : ∀ a, stF.mem 11 a =
      if a ≤ 3 * N then (encodeAdjGraph D.toAdjSigmaGraph).read 1 a else 0 := fun a ↦ by
    have h1 : stF.mem 11 a = st4s.mem 11 a := by
      simp [stF, st5b, RAMState.setMem_eq, h5_moth 11 (by decide) a, st4s, N, curF]
    rw [h1]
    by_cases ha : a ≤ 3 * N
    · simp only [ha, ↓reduceIte, st4s, RAMState.setMem_eq, show ¬ (11 : ℕ) = 10 by decide,
        false_and, true_and]
      exact hCSR_1 a ha
    · simp only [ha, ↓reduceIte, st4s, RAMState.setMem_eq, show ¬ (11 : ℕ) = 10 by decide,
        false_and, show a ≠ 3 * N by omega]
      exact h4blk.2.2.1 a (by omega)
  have hstF_b12 : ∀ a, stF.mem 12 a =
      if a < curF then (encodeAdjGraph D.toAdjSigmaGraph).read 2 a else 0 := fun a ↦ by
    have h1 : stF.mem 12 a = st4s.mem 12 a := by
      simp [stF, st5b, RAMState.setMem_eq, h5_moth 12 (by decide) a, st4s, N, curF]
    rw [h1]
    by_cases ha : a < curF
    · simp only [ha, ↓reduceIte, st4s, RAMState.setMem_eq, show ¬ (12 : ℕ) = 10 by decide,
        show ¬ (12 : ℕ) = 11 by decide, false_and]
      exact hCSR_2 a (hcur_eq ▸ ha)
    · simp only [ha, ↓reduceIte, st4s, RAMState.setMem_eq, show ¬ (12 : ℕ) = 10 by decide,
        show ¬ (12 : ℕ) = 11 by decide, false_and]
      exact h4blk.2.2.2 a (by omega)
  have hstF_b13 : ∀ a, stF.mem 13 a = q.toPrefixTokens.getD a 0 := fun a ↦ by
    rw [triQuery_toPrefixTokens_getD]
    have hmem : stF.mem 13 a = st5b.mem 13 a := rfl
    rw [hmem]
    by_cases h0 : a = 0
    · subst h0; simp [st5b, RAMState.setMem_eq, h5_m0]
    · by_cases h1 : a = 1
      · subst h1; simp [st5b, RAMState.setMem_eq, h5_m1]
      · by_cases h2 : a = 2
        · subst h2; simp [st5b, RAMState.setMem_eq, h5_m2]
        · by_cases hmid : a < 2 * G.n + 9
          · simp only [h0, h1, h2, hmid, ↓reduceIte, st5b, RAMState.setMem_eq, n,
              show a ≠ 2 * G.n + 10 by omega, show a ≠ 2 * G.n + 9 by omega, and_false]
            have hj : (a - 3) / 2 < G.n + 3 := by omega
            by_cases hev : (a - 3) % 2 = 0
            · simp only [hev, ↓reduceIte]
              have ha_eq : a = 3 + 2 * ((a - 3) / 2) := by omega
              rw [ha_eq]; exact (h5_mj _ hj).1
            · simp only [hev, ↓reduceIte]
              have ha_eq : a = 4 + 2 * ((a - 3) / 2) := by omega
              rw [ha_eq]; exact (h5_mj _ hj).2
          · by_cases h9 : a = 2 * G.n + 9
            · subst h9; simp [st5b, RAMState.setMem_eq, n]
            · by_cases h10 : a = 2 * G.n + 10
              · subst h10; simp [st5b, RAMState.setMem_eq, n]
              · simp only [h0, h1, h2, hmid, h9, h10, ↓reduceIte, st5b, RAMState.setMem_eq,
                  n, and_false]
                exact h5_mz a (by omega)
  have hstF_otherB : ∀ b a, 14 ≤ b → stF.mem b a = 0 := fun b a hb ↦ by
    have h1 : stF.mem b a = st4s.mem b a := by
      simp [stF, st5b, RAMState.setMem_eq, show b ≠ 13 by omega, h5_moth b (by omega) a, st4s,
        N, curF]
    rw [h1]
    simp only [st4s, RAMState.setMem_eq, show b ≠ 10 by omega, show b ≠ 11 by omega, false_and,
      ↓reduceIte]
    exact h4_mo b (by omega) (by omega) a
  refine ⟨fun r ↦ ?_, fun b a hb ↦ hstF_otherB b a (by omega), fun b ↦ ?_, fun b a ↦ ?_,
    fun b ↦ ?_, fun b ↦ ?_⟩
  · simp only [stF, RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 19),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 18),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 17),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 16),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 15),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 14),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 13),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 12),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 11),
      RAMState.setReg_regs_ne _ (by omega : 40 + r ≠ 10), st5b, RAMState.setMem_regs]
    exact h5_r30 (40 + r) (by omega)
  · have htl : q.toPrefixTokens.length = 2 * n + 11 := by
      rw [RE.length_toPrefixTokens, triQuery_nodeCount]
    dsimp only [triLenReg_eq]
    by_cases h0 : b = 0
    · subst h0; simp [stF, inp₂, encodeDBQuery_eq, encodeAdjGraph_eq]
    · by_cases h1 : b = 1
      · subst h1
        have hlen1' : inp₂.bankLen 1 = 3 * N + 1 := by
          simp only [inp₂, encodeDBQuery_eq, RAMInput.bankLen_eq, show (1 : ℕ) < 4 by decide,
            show (1 : ℕ) < 3 by decide, ↓reduceIte]
          exact hlen1_D
        simp [stF, hlen1']
      · by_cases h2 : b = 2
        · subst h2
          have hlen2' : inp₂.bankLen 2 = curF := by
            simp only [inp₂, encodeDBQuery_eq, RAMInput.bankLen_eq, show (2 : ℕ) < 4 by decide,
              show (2 : ℕ) < 3 by decide, ↓reduceIte]
            exact hlen2_D
          simp [stF, hlen2']
        · by_cases h3 : b = 3
          · subst h3
            have hlen3 : inp₂.bankLen 3 = 2 * n + 11 := by
              simp only [inp₂, encodeDBQuery_eq, RAMInput.bankLen_eq,
                show (3 : ℕ) < 4 by decide, show ¬ (3 : ℕ) < 3 by decide, ↓reduceIte]
              exact htl
            simp [stF, hlen3]
          · simp [h0, h1, h2, h3, stF, inp₂, encodeDBQuery_eq, RAMInput.bankLen_eq,
              show ¬ b < 4 by omega]
  · dsimp only [triBankReg_eq]
    by_cases h0 : b = 0
    · subst h0
      simp only [↓reduceIte, stF, RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 19),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 18),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 17),
        RAMState.setReg_regs_ne _ (by decide : (15 : ℕ) ≠ 16), RAMState.setReg_regs_self]
      rw [show stF.mem 10 a = _ from hstF_b10 a, read_encodeDBQuery_lt3 D q 0 (by omega)]
      by_cases ha0 : a = 0
      · subst ha0; simp [hspecD.2.2.2.1, hD_N]
      · by_cases ha1 : a = 1
        · subst ha1; simp [hspecD.2.2.2.2.1]
        · by_cases ha2 : a = 2
          · subst ha2; simp [hspecD.2.2.2.2.2.1, ← hcur_eq']
          · simp only [ha0, ha1, ha2, ↓reduceIte]
            rw [read_eq_zero_of_ge_bankLen_tri _ 0 a (by rw [hspecD.1]; omega)]
    · by_cases h1 : b = 1
      · subst h1
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, stF,
          RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 19),
          RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 18),
          RAMState.setReg_regs_ne _ (by decide : (16 : ℕ) ≠ 17), RAMState.setReg_regs_self]
        rw [show stF.mem 11 a = _ from hstF_b11 a, read_encodeDBQuery_lt3 D q 1 (by omega)]
        by_cases ha : a ≤ 3 * N
        · simp only [ha, ↓reduceIte]
        · simp only [ha, ↓reduceIte]
          rw [read_eq_zero_of_ge_bankLen_tri _ 1 a (by rw [hlen1_D]; omega)]
      · by_cases h2 : b = 2
        · subst h2
          simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, stF,
            RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 19),
            RAMState.setReg_regs_ne _ (by decide : (17 : ℕ) ≠ 18), RAMState.setReg_regs_self]
          rw [show stF.mem 12 a = _ from hstF_b12 a, read_encodeDBQuery_lt3 D q 2 (by omega)]
          by_cases ha : a < curF
          · simp only [ha, ↓reduceIte]
          · simp only [ha, ↓reduceIte]
            rw [read_eq_zero_of_ge_bankLen_tri _ 2 a (by rw [hlen2_D]; omega)]
        · by_cases h3 : b = 3
          · subst h3
            simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, stF,
              RAMState.setReg_regs_ne _ (by decide : (18 : ℕ) ≠ 19), RAMState.setReg_regs_self]
            rw [show stF.mem 13 a = _ from hstF_b13 a, read_encodeDBQuery_3]
          · simp only [h0, h1, h2, h3, ↓reduceIte, stF, RAMState.setReg_regs_self]
            rw [show stF.mem 14 a = 0 from hstF_otherB 14 a le_rfl]
            simp [inp₂, encodeDBQuery_eq, RAMInput.read_eq, show ¬ b < 4 by omega]
  · dsimp only [triBankReg_eq]; split_ifs <;> simp [stF]
  · have : stF.regs (triBankReg b) ≤ 14 := by dsimp only [triBankReg_eq]; split_ifs <;> simp [stF]
    omega

private def triC0 : List RAMProg :=
  [ .readIn 0 0 (.lit 0)
  , .assign 1 (.binOp .add (.binOp .mul (.lit 6) (.reg 0)) (.lit 2))
  , .assign 2 (.lit 1)
  , .store (.lit 11) (.lit 0) (.lit 0), .store (.lit 11) (.lit 1) (.lit 0)
  , .store (.lit 11) (.lit 2) (.lit 0), .store (.lit 12) (.lit 0) (.lit 2)
  , .store (.lit 11) (.lit 3) (.lit 1), .store (.lit 11) (.lit 4) (.lit 1)
  , .store (.lit 11) (.lit 5) (.lit 1) ]

private def triC5 : List RAMProg :=
  [ .store (.lit 11) (.binOp .mul (.lit 3) (.reg 1)) (.reg 2)
  , .store (.lit 10) (.lit 0) (.reg 1), .store (.lit 10) (.lit 1) (.lit 3)
  , .store (.lit 10) (.lit 2) (.reg 2)
  , .store (.lit 13) (.lit 0) (.lit 4), .store (.lit 13) (.lit 1) (.lit 2)
  , .store (.lit 13) (.lit 2) (.lit 4) ]

private def triC7 : List RAMProg :=
  [ .store (.lit 13) (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.lit 9)) (.lit 1)
  , .store (.lit 13) (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.lit 10)) (.lit 2)
  , .assign 10 (.lit 3)
  , .assign 11 (.binOp .add (.binOp .mul (.lit 3) (.reg 1)) (.lit 1))
  , .assign 12 (.reg 2), .assign 13 (.binOp .add (.binOp .mul (.lit 2) (.reg 0)) (.lit 11))
  , .assign 14 (.lit 0), .assign 15 (.lit 10), .assign 16 (.lit 11)
  , .assign 17 (.lit 12), .assign 18 (.lit 13), .assign 19 (.lit 14) ]

private theorem triDBPrep_split :
    triDBPrep = RAMProg.seqList
      (triC0 ++ ([.forRange 20 (.reg 0) triSBody] ++ ([.forRange 20 (.reg 0) triTBody] ++
        ([.forRange 21 (.lit 3) (.forRange 20 (.reg 0) triLayerXBody)] ++
          ([.forRange 20 (.reg 0) triL3Body] ++
            (triC5 ++ ([.forRange 20 (.binOp .add (.reg 0) (.lit 3)) triQBody] ++ triC7))))))) :=
  rfl

private theorem triDBPrep_c0 (G : TriangleInst) (hn : 1 ≤ G.n) :
    ∃ st0 s m, (RAMProg.seqList triC0).exec (encodeTriangle G) .init = (st0, s, m) ∧
      triBaseInv G.n st0 ∧ st0.regs 2 = 1 ∧ triBlocksOk G hn 2 st0 ∧
      10 ≤ s ∧ s ≤ 15 ∧ m ≤ triPrepB G.n := by
  set inp₁ := encodeTriangle G
  set n := G.n
  set N := 6 * n + 2
  set B := triPrepB G.n
  have hB_N : 3 * N + 20 ≤ B := le_max_right _ _
  have hr00 : inp₁.read 0 0 = n := encodeTriangle_read_0 G
  set st0 := (((((((((RAMState.init.setReg 0 n).setReg 1 N).setReg 2 1).setMem
    11 0 0).setMem 11 1 0).setMem 11 2 0).setMem 12 0 2).setMem
    11 3 1).setMem 11 4 1).setMem 11 5 1
  have h0e : ∃ s m, (RAMProg.seqList triC0).exec inp₁ .init = (st0, s, m) ∧
      10 ≤ s ∧ s ≤ 15 ∧ m ≤ B := by
    dsimp [-ne_eq, triC0, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [hr00, RAMState.setReg_regs_self]
    refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, by omega, ?_⟩
    repeat first | apply max_le | omega
  rcases h0e with ⟨s, m, heq, hs1, hs2, hm⟩
  refine ⟨st0, s, m, heq, ?_, by simp [st0], ?_, hs1, hs2, hm⟩
  · refine ⟨by simp [st0, n], by simp [st0, N, n],
      fun r hr ↦ by simp [st0, RAMState.setReg_eq, show r ≠ 2 by omega, show r ≠ 1 by omega,
        show r ≠ 0 by omega, RAMState.init_eq],
      fun b hb1 hb2 a ↦ by simp [st0, RAMState.setMem_eq, hb1, hb2, RAMState.init_eq]⟩
  · refine ⟨fun _ ↦ by simp [st0, RAMState.setMem_eq], fun v hv c hc ↦ ?_,
      fun a ha ↦ by simp [st0, RAMState.setMem_eq, show a ≠ 5 by omega, show a ≠ 4 by omega,
        show a ≠ 3 by omega, show a ≠ 0 by omega, RAMState.init_eq],
      fun a ha ↦ by
        have hr2 : st0.regs 2 = 1 := by simp [st0]
        rw [hr2] at ha
        simp [st0, RAMState.setMem_eq, show a ≠ 0 by omega, RAMState.init_eq]⟩
    dsimp only
    rw [triDB_adj_map_val G hn v c (by omega) hc]
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · simp [st0, RAMState.setMem_eq]
    · simp [st0, RAMState.setMem_eq]
    · simp [st0, RAMState.setMem_eq]
    · simp [st0, RAMState.setMem_eq]
    · simp [st0, RAMState.setMem_eq, show ¬ (2 + G.n ≤ 1) by omega,
        show ¬ (2 + 2 * G.n ≤ 1) by omega, show ¬ (2 + 5 * G.n ≤ 1) by omega]
    · simp [st0, RAMState.setMem_eq, show G.n ≠ 0 by omega]

private theorem triDBPrep_c5 (G : TriangleInst) (st4 : RAMState)
    (h4_1 : st4.regs 1 = 6 * G.n + 2)
    (h4cur : st4.regs 2 ≤ 1 + 3 * G.n + 3 * G.n * G.n + G.n) :
    let N := 6 * G.n + 2
    let curF := st4.regs 2
    let st4s := ((((st4.setMem 11 (3 * N) curF).setMem 10 0 N).setMem 10 1 3).setMem 10 2 curF)
    let st5a := (((st4s.setMem 13 0 4).setMem 13 1 2).setMem 13 2 4)
    ∃ s m, (RAMProg.seqList triC5).exec (encodeTriangle G) st4 = (st5a, s, m) ∧
      s ≤ 10 ∧ m ≤ triPrepB G.n := by
  intro N curF st4s st5a
  have hB_N : 3 * N + 20 ≤ triPrepB G.n := le_max_right _ _
  have hB_E : 3 * G.n * G.n + 5 * G.n + 20 ≤ triPrepB G.n := le_max_left _ _
  dsimp [-ne_eq, triC5, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [h4_1]
  refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
  repeat first | apply max_le | omega

private theorem triDBPrep_c7 (G : TriangleInst) (curF : ℕ) (st5 : RAMState)
    (h5_0 : st5.regs 0 = G.n) (h5_1 : st5.regs 1 = 6 * G.n + 2) (h5_2 : st5.regs 2 = curF)
    (hcur : curF ≤ 1 + 3 * G.n + 3 * G.n * G.n + G.n) :
    let n := G.n
    let N := 6 * n + 2
    let st5b := (st5.setMem 13 (2 * n + 9) 1).setMem 13 (2 * n + 10) 2
    let stF := (((((((((st5b.setReg 10 3).setReg 11 (3 * N + 1)).setReg 12 curF).setReg
      13 (2 * n + 11)).setReg 14 0).setReg 15 10).setReg 16 11).setReg 17 12).setReg 18 13).setReg
      19 14
    ∃ s m, (RAMProg.seqList triC7).exec (encodeTriangle G) st5 = (stF, s, m) ∧
      s ≤ 20 ∧ m ≤ triPrepB G.n := by
  intro n N st5b stF
  have hB_N : 3 * N + 20 ≤ triPrepB G.n := le_max_right _ _
  have hB_E : 3 * G.n * G.n + 5 * G.n + 20 ≤ triPrepB G.n := le_max_left _ _
  dsimp [-ne_eq, triC7, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
  simp only [RAMState.setMem_regs, RAMState.setReg_regs_ne _ (by decide : (1 : ℕ) ≠ 10),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 10),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 12),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (0 : ℕ) ≠ 10), h5_0, h5_1, h5_2]
  refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
  repeat first | apply max_le | omega

private theorem triDBPrep_exec_chunks (inp₁ : RAMInput) (n B : ℕ) (hB : n + 3 ≤ B)
    (st0 st1 st2 st3 st4 st5a st5 stF : RAMState)
    (s0 s1 s2 s3 s4 s5' s5 s7' m0 m1 m2 m3 m4 m5' m5 m7' : ℕ)
    (h0e : (RAMProg.seqList triC0).exec inp₁ .init = (st0, s0, m0))
    (hr0 : st0.regs 0 = n) (hr1 : st1.regs 0 = n) (hr3 : st3.regs 0 = n) (hr5a : st5a.regs 0 = n)
    (hrP1 : RAMProg.execFor 20 (triSBody.exec inp₁) n 0 st0 = (st1, s1, m1))
    (hrP2 : RAMProg.execFor 20 (triTBody.exec inp₁) n 0 st1 = (st2, s2, m2))
    (hrP3 : RAMProg.execFor 21 ((RAMProg.forRange 20 (.reg 0) triLayerXBody).exec inp₁) 3 0 st2 =
      (st3, s3, m3))
    (hrP4 : RAMProg.execFor 20 (triL3Body.exec inp₁) n 0 st3 = (st4, s4, m4))
    (h5'e : (RAMProg.seqList triC5).exec inp₁ st4 = (st5a, s5', m5'))
    (hrP5 : RAMProg.execFor 20 (triQBody.exec inp₁) (n + 3) 0 st5a = (st5, s5, m5))
    (h7'e : (RAMProg.seqList triC7).exec inp₁ st5 = (stF, s7', m7'))
    (hs0_ge : 10 ≤ s0) (hs0 : s0 ≤ 15) (hs5' : s5' ≤ 10) (hs7' : s7' ≤ 20)
    (hm0 : m0 ≤ B) (hm1 : m1 ≤ B) (hm2 : m2 ≤ B) (hm3 : m3 ≤ B) (hm4 : m4 ≤ B)
    (hm5' : m5' ≤ B) (hm5 : m5 ≤ B) (hm7' : m7' ≤ B) :
    ∃ sTot mTot, triDBPrep.exec inp₁ .init = (stF, sTot, mTot) ∧
      10 ≤ sTot ∧ sTot ≤ s1 + s2 + s3 + s4 + s5 + 52 ∧ mTot ≤ B := by
  have hc1 : (RAMProg.seqList [.forRange 20 (.reg 0) triSBody]).exec inp₁ st0 =
      (st1, 1 + s1, max n m1) := by
    simp only [RAMProg.seqList_singleton,
      RAMProg.exec_forRange,
      RAMExpr.eval_reg,
      RAMExpr.ops_reg,
      RAMExpr.maxVal_reg,
      hr0, hrP1]
  have hc2 : (RAMProg.seqList [.forRange 20 (.reg 0) triTBody]).exec inp₁ st1 =
      (st2, 1 + s2, max n m2) := by
    simp only [RAMProg.seqList_singleton,
      RAMProg.exec_forRange,
      RAMExpr.eval_reg,
      RAMExpr.ops_reg,
      RAMExpr.maxVal_reg,
      hr1, hrP2]
  have hc3 : (RAMProg.seqList [.forRange 21 (.lit 3) (.forRange 20 (.reg 0) triLayerXBody)]).exec
      inp₁ st2 = (st3, 1 + s3, max 3 m3) := by
    have hfor : ∀ p : RAMProg,
        (RAMProg.seqList [.forRange 21 (.lit 3) p]).exec inp₁ st2 =
        let x := RAMProg.execFor 21 (p.exec inp₁) 3 0 st2
        (x.1, 1 + x.2.1, max 3 x.2.2) := fun _ ↦ rfl
    rw [hfor, hrP3]
  have hc4 : (RAMProg.seqList [.forRange 20 (.reg 0) triL3Body]).exec inp₁ st3 =
      (st4, 1 + s4, max n m4) := by
    simp only [RAMProg.seqList_singleton,
      RAMProg.exec_forRange,
      RAMExpr.eval_reg,
      RAMExpr.ops_reg,
      RAMExpr.maxVal_reg,
      hr3, hrP4]
  have hc6 : (RAMProg.seqList [.forRange 20 (.binOp .add (.reg 0) (.lit 3)) triQBody]).exec
      inp₁ st5a = (st5, 2 + s5, max (max (n + 3) (max n 3)) m5) := by
    simp only [RAMProg.seqList_singleton,
      RAMProg.exec_forRange,
      RAMExpr.eval_lit, RAMExpr.eval_reg,
      RAMExpr.eval_binOp, RAMExpr.ops_lit, RAMExpr.ops_reg,
      RAMExpr.ops_binOp, RAMExpr.maxVal_lit, RAMExpr.maxVal_reg,
      RAMExpr.maxVal_binOp, RAMBinOp.eval_def, hr5a, hrP5]
  rw [triDBPrep_split, seqList_append_exec_tri, h0e]; dsimp only
  rw [seqList_append_exec_tri, hc1]; dsimp only
  rw [seqList_append_exec_tri, hc2]; dsimp only
  rw [seqList_append_exec_tri, hc3]; dsimp only
  rw [seqList_append_exec_tri, hc4]; dsimp only
  rw [seqList_append_exec_tri, h5'e]; dsimp only
  rw [seqList_append_exec_tri, hc6]; dsimp only
  rw [h7'e]; dsimp only
  refine ⟨_, _, rfl, by omega, by omega, ?_⟩
  exact max_le hm0 (max_le (max_le (by omega) hm1) (max_le (max_le (by omega) hm2)
    (max_le (max_le (by omega) hm3) (max_le (max_le (by omega) hm4)
      (max_le hm5' (max_le (max_le (max_le (by omega) (max_le (by omega) (by omega))) hm5)
        hm7'))))))

private theorem triDBPrep_run_loops (G : TriangleInst) (hn : 1 ≤ G.n) :
    ∃ (st4 st5 : RAMState) (sTot mTot : ℕ),
      triDBPrep.exec (encodeTriangle G) .init =
        ((((((((((((st5.setMem 13 (2 * G.n + 9) 1).setMem 13 (2 * G.n + 10) 2).setReg
          10 3).setReg 11 (3 * (6 * G.n + 2) + 1)).setReg 12 (st4.regs 2)).setReg
          13 (2 * G.n + 11)).setReg 14 0).setReg 15 10).setReg 16 11).setReg 17 12).setReg
          18 13).setReg 19 14, sTot, mTot) ∧
      (∀ b, b ≠ 11 → b ≠ 12 → ∀ a, st4.mem b a = 0) ∧
      st4.regs 2 ≤ 1 + 3 * G.n + 3 * G.n * G.n + G.n ∧
      triBlocksOk G hn (6 * G.n + 2) st4 ∧
      (∀ r, 30 ≤ r → st5.regs r = 0) ∧
      (∀ b, b ≠ 13 → ∀ a, st5.mem b a =
        ((((st4.setMem 11 (3 * (6 * G.n + 2)) (st4.regs 2)).setMem 10 0 (6 * G.n + 2)).setMem
          10 1 3).setMem 10 2 (st4.regs 2)).mem b a) ∧
      st5.mem 13 0 = 4 ∧ st5.mem 13 1 = 2 ∧ st5.mem 13 2 = 4 ∧
      (∀ j < G.n + 3, st5.mem 13 (3 + 2 * j) = 4 ∧ st5.mem 13 (4 + 2 * j) = 1) ∧
      (∀ a, 3 + 2 * (G.n + 3) ≤ a → st5.mem 13 a = 0) ∧
      10 ≤ sTot ∧ sTot ≤ 80 * G.n * G.n + 150 * G.n + 120 ∧ mTot ≤ triPrepB G.n := by
  have hB_N : 3 * (6 * G.n + 2) + 20 ≤ triPrepB G.n := le_max_right _ _
  rcases triDBPrep_c0 G hn with ⟨st0, s0, m0, h0e, hst0_base, hst0_r2, hst0_blk, hs0_ge, hs0, hm0⟩
  let InvS : ℕ → RAMState → Prop := fun i s ↦
    triBaseInv G.n s ∧ s.regs 2 ≤ 1 + 2 * i ∧ triBlocksOk G hn (2 + i) s
  have hP1 := RAMProg.execFor_inv 20 (triSBody.exec (encodeTriangle G)) G.n InvS (fun _ ↦ 25)
    (triPrepB G.n) (fun i hi s hs ↦ triPrepChunk1_step G hn i hi s hs.1 hs.2.1 hs.2.2)
    st0 ⟨hst0_base, by omega, hst0_blk⟩
  rcases hrP1 : RAMProg.execFor 20 (triSBody.exec (encodeTriangle G)) G.n 0 st0 with ⟨st1, s1, m1⟩
  rw [hrP1] at hP1; dsimp only at hP1
  rcases hP1 with ⟨⟨h1Base, h1cur, h1blk⟩, hs1, hm1⟩
  let InvT : ℕ → RAMState → Prop := fun i s ↦
    triBaseInv G.n s ∧ s.regs 2 ≤ 1 + 2 * G.n + i ∧ triBlocksOk G hn (2 + G.n + i) s
  have hP2 := RAMProg.execFor_inv 20 (triTBody.exec (encodeTriangle G)) G.n InvT (fun _ ↦ 25)
    (triPrepB G.n) (fun i hi s hs ↦ triPrepChunk2_step G hn i hi s hs.1 hs.2.1 hs.2.2)
    st1 ⟨h1Base, by omega, h1blk⟩
  rcases hrP2 : RAMProg.execFor 20 (triTBody.exec (encodeTriangle G)) G.n 0 st1 with ⟨st2, s2, m2⟩
  rw [hrP2] at hP2; dsimp only at hP2
  rcases hP2 with ⟨⟨h2Base, h2cur, h2blk⟩, hs2, hm2⟩
  let InvL : ℕ → RAMState → Prop := fun l s ↦
    triBaseInv G.n s ∧ s.regs 2 ≤ 1 + 3 * G.n + l * G.n * G.n ∧
    triBlocksOk G hn (2 + 2 * G.n + l * G.n) s
  have hP3 := RAMProg.execFor_inv 21
    ((RAMProg.forRange 20 (.reg 0) triLayerXBody).exec (encodeTriangle G)) 3
    InvL (fun _ ↦ 15 * G.n * G.n + 20 * G.n + 5) (triPrepB G.n)
    (fun l hl s hs ↦ triPrepChunk3_step G hn l hl s hs.1 hs.2.1 hs.2.2)
    st2 ⟨h2Base, by omega,
      by simpa [show 2 + 2 * G.n = 2 + G.n + G.n by omega] using h2blk⟩
  rcases hrP3 : RAMProg.execFor 21
      ((RAMProg.forRange 20 (.reg 0) triLayerXBody).exec (encodeTriangle G)) 3 0 st2 with
    ⟨st3, s3, m3⟩
  rw [hrP3] at hP3; dsimp only at hP3
  rcases hP3 with ⟨⟨h3Base, h3cur, h3blk⟩, hs3, hm3⟩
  let Inv3 : ℕ → RAMState → Prop := fun x s ↦
    triBaseInv G.n s ∧ s.regs 2 ≤ 1 + 3 * G.n + 3 * G.n * G.n + x ∧
    triBlocksOk G hn (2 + 5 * G.n + x) s
  have hP4 := RAMProg.execFor_inv 20 (triL3Body.exec (encodeTriangle G)) G.n Inv3 (fun _ ↦ 18)
    (triPrepB G.n) (fun x hx s hs ↦ triPrepChunk4_step G hn x hx s hs.1 hs.2.1 hs.2.2)
    st3 ⟨h3Base, by omega,
      by simpa [show 2 + 2 * G.n + 3 * G.n = 2 + 5 * G.n by omega] using h3blk⟩
  rcases hrP4 : RAMProg.execFor 20 (triL3Body.exec (encodeTriangle G)) G.n 0 st3 with ⟨st4, s4, m4⟩
  rw [hrP4] at hP4; dsimp only at hP4
  rcases hP4 with ⟨⟨⟨h4_0, h4_1, h4_r30, h4_mo⟩, h4cur, h4blk⟩, hs4, hm4⟩
  have h4blk' : triBlocksOk G hn (6 * G.n + 2) st4 := by
    have hNeq : 2 + 5 * G.n + G.n = 6 * G.n + 2 := by omega
    rw [← hNeq]; exact h4blk
  let st4s := (((st4.setMem 11 (3 * (6 * G.n + 2)) (st4.regs 2)).setMem 10 0 (6 * G.n + 2)).setMem
    10 1 3).setMem 10 2 (st4.regs 2)
  let st5a := ((st4s.setMem 13 0 4).setMem 13 1 2).setMem 13 2 4
  have hP5 := RAMProg.execFor_inv 20 (triQBody.exec (encodeTriangle G)) (G.n + 3)
    (triQInv G.n (st4.regs 2) st4s) (fun _ ↦ 8) (triPrepB G.n)
    (fun k hk s hs ↦ triPrepChunk5_step G (st4.regs 2) st4s k hk s hs)
    st5a ⟨by simp [st5a, st4s, h4_0], by simp [st5a, st4s, h4_1], by simp [st5a, st4s],
      fun r hr ↦ by simpa [st5a, st4s] using h4_r30 r hr,
      fun b hb a ↦ by simp [st5a, RAMState.setMem_eq, hb],
      by simp [st5a, RAMState.setMem_eq], by simp [st5a, RAMState.setMem_eq],
      by simp [st5a, RAMState.setMem_eq], fun _ h ↦ by omega,
      fun a ha ↦ by
        simp only [st5a, st4s, RAMState.setMem_eq, show a ≠ 2 by omega, show a ≠ 1 by omega,
          show a ≠ 0 by omega, and_false, ↓reduceIte, show ¬ (13 : ℕ) = 10 by decide,
          show ¬ (13 : ℕ) = 11 by decide, false_and]
        exact h4_mo 13 (by decide) (by decide) a⟩
  rcases hrP5 : RAMProg.execFor 20 (triQBody.exec (encodeTriangle G)) (G.n + 3) 0 st5a with
    ⟨st5, s5, m5⟩
  rw [hrP5] at hP5; dsimp only at hP5
  rcases hP5 with ⟨⟨h5_0, h5_1, h5_2, h5_r30, h5_moth, h5_m0, h5_m1, h5_m2, h5_mj, h5_mz⟩, hs5, hm5⟩
  rcases triDBPrep_c5 G st4 h4_1 h4cur with ⟨s5', m5', h5'e, hs5', hm5'⟩
  rcases triDBPrep_c7 G (st4.regs 2) st5 h5_0 h5_1 h5_2 h4cur with ⟨s7', m7', h7'e, hs7', hm7'⟩
  have hFull := triDBPrep_exec_chunks (encodeTriangle G) G.n (triPrepB G.n) (by omega)
    st0 st1 st2 st3 st4 st5a st5 _ s0 s1 s2 s3 s4 s5' s5 s7' m0 m1 m2 m3 m4 m5' m5 m7'
    h0e hst0_base.1 h1Base.1 h3Base.1 (by simp [st5a, st4s, h4_0])
    hrP1 hrP2 hrP3 hrP4 h5'e hrP5 h7'e hs0_ge hs0 hs5' hs7' hm0
    (hm1.trans (max_le (by omega) le_rfl))
    (hm2.trans (max_le (by omega) le_rfl))
    (hm3.trans (max_le (by omega) le_rfl))
    (hm4.trans (max_le (by omega) le_rfl))
    hm5' (hm5.trans (max_le (by omega) le_rfl)) hm7'
  rcases hFull with ⟨sTot, mTot, hFull_eq, hsTot_ge, hsTot_le, hmTot_le⟩
  have hs1_le : s1 ≤ 26 * G.n := by
    have : (Finset.range G.n).sum (fun _ ↦ 25) = 25 * G.n := by simp; ring
    omega
  have hs2_le : s2 ≤ 26 * G.n := by
    have : (Finset.range G.n).sum (fun _ ↦ 25) = 25 * G.n := by simp; ring
    omega
  have hs3_le : s3 ≤ 45 * G.n * G.n + 60 * G.n + 20 := by
    have hsum : (Finset.range 3).sum (fun _ ↦ 15 * G.n * G.n + 20 * G.n + 5) =
        45 * G.n * G.n + 60 * G.n + 15 := by simp; ring
    omega
  have hs4_le : s4 ≤ 19 * G.n := by
    have : (Finset.range G.n).sum (fun _ ↦ 18) = 18 * G.n := by simp; ring
    omega
  have hs5_le : s5 ≤ 9 * G.n + 30 := by
    have : (Finset.range (G.n + 3)).sum (fun _ ↦ 8) = 8 * (G.n + 3) := by simp; ring
    omega
  have h45_80 : 45 * G.n * G.n ≤ 80 * G.n * G.n :=
    Nat.mul_le_mul_right G.n (by omega)
  have hsTot_bound : sTot ≤ 80 * G.n * G.n + 150 * G.n + 120 := by
    have := hsTot_le; omega
  exact ⟨st4, st5, sTot, mTot, hFull_eq, h4_mo, h4cur, h4blk', h5_r30, h5_moth,
    h5_m0, h5_m1, h5_m2, h5_mj, h5_mz, hsTot_ge, hsTot_bound, hmTot_le⟩

theorem triDBPrep_spec (G : TriangleInst) (hn : 1 ≤ G.n) :
    let inp₁ := encodeTriangle G
    let inp₂ := encodeDBQuery (triDB G hn, triQuery G.n)
    let (stP, sP, mP) := triDBPrep.exec inp₁ .init
    (∀ r, stP.regs (40 + r) = 0) ∧
    (∀ b a, 400 ≤ b → stP.mem b a = 0) ∧
    (∀ b, stP.regs (triLenReg b) = inp₂.bankLen b) ∧
    (∀ b a, stP.mem (stP.regs (triBankReg b)) a = inp₂.read b a) ∧
    (∀ b, stP.regs (triBankReg b) < 400) ∧
    (∀ b, stP.regs (triBankReg b) ≤ 20 + inp₂.baseBound) ∧
    sP ≤ 80 * G.n * G.n + 150 * G.n + 120 ∧
    mP ≤ (inp₁.baseBound + sP + 2) ^ 4 ∧
    inp₂.baseBound + 2 ≤ (inp₁.baseBound + sP + 2) ^ 4 := by
  dsimp only
  rcases triDBPrep_run_loops G hn with ⟨st4, st5, sTot, mTot, hFull_eq, h4_mo, h4cur, h4blk',
    h5_r30, h5_moth, h5_m0, h5_m1, h5_m2, h5_mj, h5_mz, hsTot_ge, hsTot_bound, hmTot_le⟩
  rw [hFull_eq]; dsimp only
  have hCSR := triDBPrep_csr G hn st4 h4blk'
  dsimp only at hCSR
  have h11s : ∀ i,
      ((((st4.setMem 11 (3 * (6 * G.n + 2)) (st4.regs 2)).setMem 10 0 (6 * G.n + 2)).setMem
        10 1 3).setMem 10 2 (st4.regs 2)).mem 11 i =
      if i = 3 * (6 * G.n + 2) then st4.regs 2 else st4.mem 11 i :=
    fun i ↦ by simp [RAMState.setMem_eq]
  have hwb := triDBPrep_word_bounds G hn sTot hsTot_ge st4 h4cur h4blk'
    (fun i hi ↦ by rw [← h11s i]; exact hCSR.1 i hi) hCSR.2.2
  dsimp only at hwb
  have hbk := triDBPrep_banks G hn st4 st5 h4_mo h4blk'
    (fun i hi ↦ by rw [← h11s i]; exact hCSR.1 i hi)
    hCSR.2.1 hCSR.2.2 h5_r30 h5_moth h5_m0 h5_m1 h5_m2 h5_mj h5_mz
  dsimp only at hbk
  exact ⟨hbk.1, hbk.2.1, hbk.2.2.1, hbk.2.2.2.1, hbk.2.2.2.2.1, hbk.2.2.2.2.2,
    hsTot_bound, hmTot_le.trans hwb.1, hwb.2⟩

end

end Papers.arxiv_2101_01945
