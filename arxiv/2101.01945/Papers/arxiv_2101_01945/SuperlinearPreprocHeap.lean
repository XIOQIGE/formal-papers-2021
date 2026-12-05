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
public import Papers.arxiv_2101_01945.ThompsonRAM

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.1 Support: 1-Indexed Binary Max-Heap for Top-`K` Maintenance

Implements a verified, reusable 1-indexed binary max-heap in memory bank `25` with:
- Register `6` holding capacity `K ≥ 1`, register `30` holding current heap size `sz ≤ K`,
  register `31` holding input value `v`, and scratch registers `32 .. 39`.
- `heapSiftDownProg`: restores the max-heap invariant from index `1` in `O(Nat.log 2 K + 1)` steps.
- `heapInsertCapKProg`: inserts a fresh value `v` maintaining the exact `min K |S|` smallest
  elements of a set `S` in `O(Nat.log 2 K + 1)` steps.
- `heapPopAllSortedProg`: extracts all `sz` heap elements into bank `27` at `[base .. base + sz)`
  in strictly increasing order in `O(sz * (Nat.log 2 K + 1))` steps.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Pure Max-Heap Predicates & Array-List Correspondence -/

/-- The list of elements stored in 1-indexed heap positions `1 .. sz` of bank `25`. -/
@[expose] def heapElems (st : RAMState) (sz : ℕ) : List ℕ :=
  (List.range sz).map (fun i ↦ st.mem 25 (i + 1))

theorem heapElems_eq (st : RAMState) (sz : ℕ) :
    heapElems st sz = (List.range sz).map (fun i ↦ st.mem 25 (i + 1)) := rfl

/-- 1-indexed binary max-heap order invariant on `mem[1 .. sz]`. -/
@[expose] def IsMaxHeap (mem : ℕ → ℕ) (sz : ℕ) : Prop :=
  ∀ i, 2 ≤ i → i ≤ sz → mem i ≤ mem (i / 2)

/-- Top-`K` smallest elements predicate: `xs` is duplicate-free, contained in `S`, of size
`min K S.card`, and strictly smaller than every element of `S` outside `xs`. -/
@[expose] def IsTopKSmallest (K : ℕ) (S : Finset ℕ) (xs : List ℕ) : Prop :=
  xs.Nodup ∧
  xs.length = min K S.card ∧
  (∀ x ∈ xs, x ∈ S) ∧
  (∀ x ∈ xs, ∀ y ∈ S, y ∉ xs → x < y)

theorem heapElems_length (st : RAMState) (sz : ℕ) : (heapElems st sz).length = sz := by
  simp [heapElems]

theorem mem_heapElems_iff (st : RAMState) (sz x : ℕ) :
    x ∈ heapElems st sz ↔ ∃ i, 1 ≤ i ∧ i ≤ sz ∧ st.mem 25 i = x := by
  simp only [heapElems, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j + 1, by omega, by omega, rfl⟩
  · rintro ⟨i, hi1, hi2, rfl⟩; exact ⟨i - 1, by omega, by congr 1; omega⟩

theorem heapElems_eq_of_agree {st₁ st₂ : RAMState} {sz : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ sz → st₁.mem 25 i = st₂.mem 25 i) :
    heapElems st₁ sz = heapElems st₂ sz := by
  simp only [heapElems]
  exact List.map_congr_left fun j hj ↦ h (j + 1) (by omega) (by rw [List.mem_range] at hj; omega)

/-- In a valid max-heap, the root `mem 1` is `≥` every element `mem i` (`1 ≤ i ≤ sz`). -/
theorem IsMaxHeap.le_root {mem : ℕ → ℕ} {sz : ℕ} (h : IsMaxHeap mem sz) :
    ∀ i, 1 ≤ i → i ≤ sz → mem i ≤ mem 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi1 hi2
    by_cases h1 : i = 1
    · subst h1; exact le_rfl
    · have h2 : 2 ≤ i := by omega
      have hdiv_lt : i / 2 < i := Nat.div_lt_self (by omega) (by decide)
      exact (h i h2 hi2).trans (ih (i / 2) hdiv_lt (by omega) (by omega))

/-- Swapping two in-bounds positions `a, b ∈ [1 .. sz]` preserves `heapElems` as a permutation. -/
private theorem heapElems_swap_perm (st : RAMState) (sz a b : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ sz) (hb1 : 1 ≤ b) (hb2 : b ≤ sz) :
    let st' := (st.setMem 25 a (st.mem 25 b)).setMem 25 b (st.mem 25 a)
    (heapElems st' sz).Perm (heapElems st sz) := by
  intro st'
  by_cases hab : a = b
  · subst hab
    rw [heapElems_eq_of_agree (st₁ := st') (st₂ := st)]
    intro i _ _
    simp only [st', RAMState.setMem_eq, true_and]
    split_ifs with h <;> [subst h; skip] <;> rfl
  · have hnodup : (List.range sz).Nodup := List.nodup_range
    have ha_idx : a - 1 < sz := by omega
    have hb_idx : b - 1 < sz := by omega
    have hcount : ∀ x, (heapElems st' sz).count x = (heapElems st sz).count x := by
      intro x
      simp only [heapElems, List.count_eq_countP, List.countP_map, Function.comp_def]
      have heq : ∀ j ∈ List.range sz,
          (if st'.mem 25 (j + 1) == x then 1 else 0) =
            (if st.mem 25 (if j = a - 1 then b else if j = b - 1 then a else j + 1) == x
             then 1 else 0) := by
        intro j _
        simp only [st', RAMState.setMem_eq, true_and]
        by_cases hja : j = a - 1
        · subst hja
          have h1 : a - 1 + 1 = a := by omega
          simp [h1, hab]
        · by_cases hjb : j = b - 1
          · subst hjb
            have h1 : b - 1 + 1 = b := by omega
            simp [h1, hja]
          · have h1 : j + 1 ≠ a := by omega
            have h2 : j + 1 ≠ b := by omega
            simp [hja, hjb, h1, h2]
      have hsum : ∀ (f : ℕ → ℕ), (List.range sz).countP (fun j ↦ f j == x) =
          ∑ j ∈ Finset.range sz, if f j == x then 1 else 0 := by
        intro f
        rw [← Finset.card_filter]
        have : (List.range sz).countP (fun j ↦ f j == x) =
            ((List.range sz).filter (fun j ↦ f j == x)).length := List.countP_eq_length_filter ..
        rw [this]
        have hnd : ((List.range sz).filter (fun j ↦ f j == x)).Nodup := hnodup.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext j; simp
      rw [hsum, hsum]
      let σ : ℕ → ℕ := fun j ↦ if j = a - 1 then b - 1 else if j = b - 1 then a - 1 else j
      have hσ_mem : ∀ j ∈ Finset.range sz, σ j ∈ Finset.range sz := by
        intro j hj; rw [Finset.mem_range] at hj ⊢; dsimp only [σ]; split_ifs <;> omega
      have hσ_inv : ∀ j ∈ Finset.range sz, σ (σ j) = j := by
        intro j _; dsimp only [σ]
        by_cases h1 : j = a - 1
        · subst h1; simp [show b - 1 ≠ a - 1 by omega]
        · by_cases h2 : j = b - 1
          · subst h2; simp [h1]
          · simp [h1, h2]
      refine Finset.sum_bij (fun j _ ↦ σ j) hσ_mem
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [← hσ_inv j₁ hj₁, ← hσ_inv j₂ hj₂, heq])
        (fun j hj ↦ ⟨σ j, hσ_mem j hj, hσ_inv j hj⟩) (fun j hj ↦ ?_)
      have h1 := heq j (List.mem_range.mpr (Finset.mem_range.mp hj))
      rw [h1]; congr 2; dsimp only [σ]
      by_cases hja : j = a - 1
      · subst hja; simp [show b - 1 + 1 = b by omega]
      · by_cases hjb : j = b - 1
        · subst hjb; simp [hja, show a - 1 + 1 = a by omega]
        · simp [hja, hjb]
    exact List.perm_iff_count.mpr hcount

/-- `heapElems` when extending size from `sz` to `sz + 1` with `st.mem 25 (sz + 1) = v`. -/
private theorem heapElems_succ (st : RAMState) (sz : ℕ) :
    heapElems st (sz + 1) = heapElems st sz ++ [st.mem 25 (sz + 1)] := by
  simp [heapElems, List.range_succ]

/-- `heapElems` after replacing position `1` with `v` (when `1 ≤ sz`): equals `v :: tail`. -/
private theorem heapElems_replace_root (st : RAMState) (sz v : ℕ) (hsz : 1 ≤ sz) :
    heapElems (st.setMem 25 1 v) sz = v :: (heapElems st sz).tail ∧
    (heapElems st sz).head? = some (st.mem 25 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hsz
  have hcons : ∀ s : RAMState,
      heapElems s (k + 1) = s.mem 25 1 :: (List.range k).map (fun i ↦ s.mem 25 (i + 2)) := by
    intro s
    simp only [heapElems, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
  rw [hcons (st.setMem 25 1 v), hcons st]
  simp only [RAMState.setMem_eq, true_and, ↓reduceIte, List.tail_cons, List.head?_cons,
    and_true, show ∀ x : ℕ, ¬ x + 2 = 1 from fun x ↦ by omega]

/-! ### 2. Sift-Down (`heapSiftDownProg`) and Sift-Up (`heapSiftUpProg`) -/

/-- Restore 1-indexed max-heap order in bank `25` (`1 .. r30`), starting from index `r32 := 1`.
Uses capacity `r6` for fuel and scratch registers `32 .. 38`. -/
@[expose] def heapSiftDownProg : RAMProg :=
  RAMProg.seqList
    [ .assign 32 (.lit 1)
    , .whileFuel (.binOp .add (.reg 6) (.lit 1))
        (.binOp .le (.binOp .mul (.lit 2) (.reg 32)) (.reg 30))
        (RAMProg.seqList
          [ .assign 33 (.binOp .mul (.lit 2) (.reg 32))
          , .load 34 (.lit 25) (.reg 33)
          , .assign 35 (.binOp .add (.reg 33) (.lit 1))
          , .ite (.binOp .le (.reg 35) (.reg 30))
              (RAMProg.seqList
                [ .load 36 (.lit 25) (.reg 35)
                , .ite (.binOp .lt (.reg 34) (.reg 36))
                    (RAMProg.seqList
                      [ .assign 33 (.reg 35)
                      , .assign 34 (.reg 36) ])
                    .skip ])
              .skip
          , .load 37 (.lit 25) (.reg 32)
          , .ite (.binOp .lt (.reg 37) (.reg 34))
              (RAMProg.seqList
                [ .store (.lit 25) (.reg 32) (.reg 34)
                , .store (.lit 25) (.reg 33) (.reg 37)
                , .assign 32 (.reg 33) ])
              (.assign 32 (.binOp .add (.reg 30) (.lit 1))) ]) ]

/-- Restore 1-indexed max-heap order in bank `25` (`1 .. r30`), starting from index `r32 := r30`.
Uses capacity `r6` for fuel and scratch registers `32 .. 36`. -/
@[expose] def heapSiftUpProg : RAMProg :=
  RAMProg.seqList
    [ .assign 32 (.reg 30)
    , .whileFuel (.binOp .add (.reg 6) (.lit 1))
        (.binOp .lt (.lit 1) (.reg 32))
        (RAMProg.seqList
          [ .assign 33 (.binOp .div (.reg 32) (.lit 2))
          , .load 34 (.lit 25) (.reg 33)
          , .load 35 (.lit 25) (.reg 32)
          , .ite (.binOp .lt (.reg 34) (.reg 35))
              (RAMProg.seqList
                [ .store (.lit 25) (.reg 33) (.reg 35)
                , .store (.lit 25) (.reg 32) (.reg 34)
                , .assign 32 (.reg 33) ])
              (.assign 32 (.lit 1)) ]) ]

/-- Partially valid max-heap except possibly at one hole `idx` (for sift-down):
every edge `j → j/2` holds unless `j/2 = idx`, and children of `idx` satisfy `mem j ≤ mem (idx/2)`
whenever `2 ≤ idx`. -/
@[expose] def SiftDownInv (mem : ℕ → ℕ) (sz idx : ℕ) : Prop :=
  (∀ j, 2 ≤ j → j ≤ sz → j / 2 ≠ idx → mem j ≤ mem (j / 2)) ∧
  (2 ≤ idx → ∀ j, 2 ≤ j → j ≤ sz → j / 2 = idx → mem j ≤ mem (idx / 2))

/-- Partially valid max-heap except possibly at one hole `idx` (for sift-up):
every edge `j → j/2` holds unless `j = idx`, and children of `idx` satisfy `mem j ≤ mem (idx/2)`
whenever `2 ≤ idx`. -/
@[expose] def SiftUpInv (mem : ℕ → ℕ) (sz idx : ℕ) : Prop :=
  (∀ j, 2 ≤ j → j ≤ sz → j ≠ idx → mem j ≤ mem (j / 2)) ∧
  (2 ≤ idx → ∀ j, 2 ≤ j → j ≤ sz → j / 2 = idx → mem j ≤ mem (idx / 2))

private lemma log2_double_lt {idx sz : ℕ} (hi : 1 ≤ idx) (h2 : 2 * idx ≤ sz) :
    Nat.log 2 (sz / (2 * idx)) < Nat.log 2 (sz / idx) := by
  have hdiv : sz / (2 * idx) = (sz / idx) / 2 := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [hdiv]
  have hge2 : 2 ≤ sz / idx := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rw [Nat.log_of_one_lt_of_le (by decide) hge2]
  omega

private lemma log2_div2_lt {idx : ℕ} (hi : 2 ≤ idx) :
    Nat.log 2 (idx / 2) < Nat.log 2 idx := by
  rw [Nat.log_of_one_lt_of_le (by decide) hi]
  omega

theorem heapSiftDownProg_spec (inp : RAMInput) (st : RAMState) (K sz M : ℕ)
    (hK : 1 ≤ K) (hr6 : st.regs 6 = K) (hr30 : st.regs 30 = sz) (hsz : sz ≤ K)
    (hSD : SiftDownInv (st.mem 25) sz 1)
    (hB : ∀ i, 1 ≤ i → i ≤ sz → st.mem 25 i ≤ M) :
    let (st', s, m) := heapSiftDownProg.exec inp st
    (∀ r, r < 32 ∨ 38 ≤ r → st'.regs r = st.regs r) ∧
    (∀ b a, b ≠ 25 ∨ a < 1 ∨ sz < a → st'.mem b a = st.mem b a) ∧
    (heapElems st' sz).Perm (heapElems st sz) ∧
    IsMaxHeap (st'.mem 25) sz ∧
    (∀ i, 1 ≤ i → i ≤ sz → st'.mem 25 i ≤ M) ∧
    s ≤ 26 * Nat.log 2 K + 35 ∧
    m ≤ max M (max (2 * K + 2) 25) := by
  set body := RAMProg.seqList
    [ .assign 33 (.binOp .mul (.lit 2) (.reg 32))
    , .load 34 (.lit 25) (.reg 33)
    , .assign 35 (.binOp .add (.reg 33) (.lit 1))
    , .ite (.binOp .le (.reg 35) (.reg 30))
        (RAMProg.seqList
          [ .load 36 (.lit 25) (.reg 35)
          , .ite (.binOp .lt (.reg 34) (.reg 36))
              (RAMProg.seqList [.assign 33 (.reg 35), .assign 34 (.reg 36)])
              .skip ])
        .skip
    , .load 37 (.lit 25) (.reg 32)
    , .ite (.binOp .lt (.reg 37) (.reg 34))
        (RAMProg.seqList
          [ .store (.lit 25) (.reg 32) (.reg 34)
          , .store (.lit 25) (.reg 33) (.reg 37)
          , .assign 32 (.reg 33) ])
        (.assign 32 (.binOp .add (.reg 30) (.lit 1))) ]
  set cond := RAMExpr.binOp .le (.binOp .mul (.lit 2) (.reg 32)) (.reg 30)
  have hwhile : ∀ (fuel : ℕ) (z : RAMState),
      z.regs 30 = sz → 1 ≤ z.regs 32 → z.regs 32 ≤ sz + 1 →
      (2 * z.regs 32 ≤ sz → Nat.log 2 (sz / z.regs 32) + 1 ≤ fuel) →
      (sz < 2 * z.regs 32 → 1 ≤ fuel) →
      SiftDownInv (z.mem 25) sz (z.regs 32) →
      (∀ i, 1 ≤ i → i ≤ sz → z.mem 25 i ≤ M) →
      let (z', s, m) := RAMProg.execWhile cond inp (body.exec inp) fuel z
      (∀ r, r < 32 ∨ 38 ≤ r → z'.regs r = z.regs r) ∧
      (∀ b a, b ≠ 25 ∨ a < 1 ∨ sz < a → z'.mem b a = z.mem b a) ∧
      (heapElems z' sz).Perm (heapElems z sz) ∧
      IsMaxHeap (z'.mem 25) sz ∧
      (∀ i, 1 ≤ i → i ≤ sz → z'.mem 25 i ≤ M) ∧
      s ≤ (if 2 * z.regs 32 ≤ sz then 26 * (Nat.log 2 (sz / z.regs 32) + 1) + 5 else 5) ∧
      m ≤ max M (max (2 * K + 2) 25) := by
    intro fuel
    induction fuel with
    | zero =>
      intro z _ _ _ hf1 hf2 _ _
      by_cases hle : 2 * z.regs 32 ≤ sz
      · have := hf1 hle; omega
      · have := hf2 (by omega); omega
    | succ fuel ih =>
      intro z hz30 hz32_1 hz32_le hf1 hf2 hinv hzB
      simp only [RAMProg.execWhile_succ, cond, RAMExpr.eval_lit,
        RAMExpr.eval_reg, RAMExpr.eval_binOp, RAMExpr.ops_lit,
        RAMExpr.ops_reg, RAMExpr.ops_binOp, RAMExpr.maxVal_lit,
        RAMExpr.maxVal_reg, RAMExpr.maxVal_binOp, RAMBinOp.eval_def, hz30]
      by_cases hle : 2 * z.regs 32 ≤ sz
      · simp only [hle, ite_true, show ((1 : ℕ) = 0) = False by decide, ite_false]
        set idx := z.regs 32
        have hidx_le : idx ≤ sz := by omega
        -- Execute `body` in two clean chunks
        set pA := RAMProg.seqList
          [ .assign 33 (.binOp .mul (.lit 2) (.reg 32))
          , .load 34 (.lit 25) (.reg 33)
          , .assign 35 (.binOp .add (.reg 33) (.lit 1))
          , .ite (.binOp .le (.reg 35) (.reg 30))
              (RAMProg.seqList
                [ .load 36 (.lit 25) (.reg 35)
                , .ite (.binOp .lt (.reg 34) (.reg 36))
                    (RAMProg.seqList [.assign 33 (.reg 35), .assign 34 (.reg 36)])
                    .skip ])
              .skip ]
        set pB := RAMProg.seqList
          [ .load 37 (.lit 25) (.reg 32)
          , .ite (.binOp .lt (.reg 37) (.reg 34))
              (RAMProg.seqList
                [ .store (.lit 25) (.reg 32) (.reg 34)
                , .store (.lit 25) (.reg 33) (.reg 37)
                , .assign 32 (.reg 33) ])
              (.assign 32 (.binOp .add (.reg 30) (.lit 1))) ]
        have hsplit : body.exec inp z = (RAMProg.seq pA pB).exec inp z := by
          have hassoc4 : ∀ (a1 a2 a3 a4 b : RAMProg) (s : RAMState),
              (a1.seq (a2.seq (a3.seq (a4.seq b)))).exec inp s =
                ((a1.seq (a2.seq (a3.seq a4))).seq b).exec inp s := by
            intro a1 a2 a3 a4 b s
            dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
          exact hassoc4 ..
        -- Analyze `pA`: selects largest child `c ∈ {2*idx, 2*idx+1}` (`c ≤ sz`)
        have hpA : let (zA, sA, mA) := pA.exec inp z
            zA.mem = z.mem ∧
            (∀ r, r < 33 ∨ 37 ≤ r → zA.regs r = z.regs r) ∧
            (zA.regs 33 = 2 * idx ∨ (2 * idx + 1 ≤ sz ∧ zA.regs 33 = 2 * idx + 1)) ∧
            zA.regs 34 = z.mem 25 (zA.regs 33) ∧
            (∀ j, 2 ≤ j → j ≤ sz → j / 2 = idx → z.mem 25 j ≤ zA.regs 34) ∧
            sA ≤ 13 ∧ mA ≤ max M (max (2 * K + 2) 25) := by
          have hz32 : z.regs 32 = idx := rfl
          dsimp [-ne_eq, pA, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 34),
            RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 35),
            RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 34),
            RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 33), hz30, hz32]
          by_cases hr : 2 * idx + 1 ≤ sz
          · simp only [hr, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
              RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 36),
              RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
              RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 36)]
            by_cases hlt : z.mem 25 (2 * idx) < z.mem 25 (2 * idx + 1)
            · simp only [hlt, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
                RAMState.setReg_regs_self,
                RAMState.setReg_regs_ne _ (by decide : (36 : ℕ) ≠ 33)]
              have h1 := hzB (2 * idx) (by omega) (by omega)
              have h2 := hzB (2 * idx + 1) (by omega) (by omega)
              refine ⟨rfl, fun r hro ↦ by simp [show r ≠ 34 by omega, show r ≠ 33 by omega,
                show r ≠ 36 by omega, show r ≠ 35 by omega],
                Or.inr ⟨trivial, by simp⟩, by simp, fun j hj1 hj2 hjdiv ↦ ?_, by omega,
                by repeat' first | apply max_le | omega⟩
              rcases (by omega : j = 2 * idx ∨ j = 2 * idx + 1) with rfl | rfl <;> omega
            · simp only [hlt, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
              have h1 := hzB (2 * idx) (by omega) (by omega)
              have h2 := hzB (2 * idx + 1) (by omega) (by omega)
              refine ⟨rfl, fun r hro ↦ by simp [show r ≠ 36 by omega, show r ≠ 35 by omega,
                show r ≠ 34 by omega, show r ≠ 33 by omega],
                Or.inl (by simp), by simp, fun j hj1 hj2 hjdiv ↦ ?_, by omega,
                by repeat' first | apply max_le | omega⟩
              simp only [RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 36),
                RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35), RAMState.setReg_regs_self]
              rcases (by omega : j = 2 * idx ∨ j = 2 * idx + 1) with rfl | rfl <;> omega
          · simp only [hr, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
            have h1 := hzB (2 * idx) (by omega) (by omega)
            refine ⟨rfl, fun r hro ↦ by simp [show r ≠ 35 by omega, show r ≠ 34 by omega,
              show r ≠ 33 by omega],
              Or.inl (by simp), by simp, fun j hj1 hj2 hjdiv ↦ ?_, by omega,
              by repeat' first | apply max_le | omega⟩
            simp only [RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
              RAMState.setReg_regs_self]
            have : j = 2 * idx := by omega
            subst this; exact le_rfl
        rcases hrA : pA.exec inp z with ⟨zA, sA, mA⟩
        rw [hrA] at hpA; dsimp only at hpA
        obtain ⟨hzA_mem, hzA_reg, hc_cases, hzA_34, hc_max, hsA_le, hmA_le⟩ := hpA
        set c := zA.regs 33
        have hc_div : c / 2 = idx := by rcases hc_cases with h | ⟨_, h⟩ <;> omega
        have hc_ge2 : 2 ≤ c := by rcases hc_cases with h | ⟨_, h⟩ <;> omega
        have hc_le : c ≤ sz := by rcases hc_cases with h | ⟨h1, h2⟩ <;> omega
        have hzA_32 : zA.regs 32 = idx := hzA_reg 32 (Or.inl (by omega))
        have hzA_30 : zA.regs 30 = sz := (hzA_reg 30 (Or.inl (by omega))).trans hz30
        have hm_idx : z.mem 25 idx ≤ M := hzB idx hz32_1 hidx_le
        have hm_c : z.mem 25 c ≤ M := hzB c (by omega) hc_le
        rw [hsplit]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
          RAMProg.exec_whileFuel]; rw [hrA]; dsimp only
        -- Analyze `pB`
        dsimp [-ne_eq, pB, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self, hzA_mem, hzA_32,
          RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 37), hzA_34]
        by_cases hswap : z.mem 25 idx < z.mem 25 c
        · simp only [hswap, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
            RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 37),
            RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 37), hzA_32]
          set z1 := (((zA.setReg 37 (z.mem 25 idx)).setMem 25 idx (z.mem 25 c)).setMem 25 c
            (z.mem 25 idx)).setReg 32 c
          have hz1_mem : z1.mem =
            ((z.setMem 25 idx (z.mem 25 c)).setMem 25 c (z.mem 25 idx)).mem := by
            funext b a; simp [z1, RAMState.setMem_eq, hzA_mem]
          have hperm1 : (heapElems z1 sz).Perm (heapElems z sz) := by
            have heq : heapElems z1 sz =
                heapElems ((z.setMem 25 idx (z.mem 25 c)).setMem 25 c (z.mem 25 idx)) sz :=
              heapElems_eq_of_agree fun i _ _ ↦ by rw [hz1_mem]
            rw [heq]
            exact heapElems_swap_perm z sz idx c hz32_1 hidx_le (by omega) hc_le
          have hz1_B : ∀ i, 1 ≤ i → i ≤ sz → z1.mem 25 i ≤ M := fun i hi1 hi2 ↦ by
            rw [hz1_mem]; simp only [RAMState.setMem_eq,
              true_and]; split_ifs <;> exact hzB _ (by omega) (by omega)
          have hSD1 : SiftDownInv (z1.mem 25) sz c := by
            have hmem_at : ∀ x, z1.mem 25 x =
                if x = c then z.mem 25 idx else if x = idx then z.mem 25 c else z.mem 25 x :=
                  fun x ↦ by
              rw [hz1_mem]; simp only [RAMState.setMem_eq, true_and]
            refine ⟨fun j hj1 hj2 hjne ↦ ?_, fun _ j hj1 hj2 hjd ↦ ?_⟩
            · rw [hmem_at j, hmem_at (j / 2)]
              by_cases hjc : j = c
              · subst hjc; rw [hc_div]; simp [show idx ≠ c by omega]; omega
              · by_cases hji : j = idx
                · subst hji
                  have hdiv_ne_c : idx / 2 ≠ c := by omega
                  have hdiv_ne_i : idx / 2 ≠ idx := by omega
                  simp only [hjc, hdiv_ne_c, hdiv_ne_i, ↓reduceIte]
                  exact hinv.2 (by omega) c hc_ge2 hc_le hc_div
                · by_cases hdi : j / 2 = idx
                  · simp only [hjc, hji, hdi, show idx ≠ c by omega, ↓reduceIte]
                    exact (hc_max j hj1 hj2 hdi).trans (le_of_eq hzA_34)
                  · simp only [hjc, hji, hjne, hdi, ↓reduceIte]
                    exact hinv.1 j hj1 hj2 hdi
            · rw [hmem_at j, hmem_at (c / 2), hc_div]
              have hj_ne_c : j ≠ c := by omega
              have hj_ne_i : j ≠ idx := by omega
              simp only [hj_ne_c, hj_ne_i, show idx ≠ c by omega, ↓reduceIte]
              have h1 := hinv.1 j hj1 hj2 (by omega)
              rw [hjd] at h1; exact h1
          have hlog_lt : Nat.log 2 (sz / c) < Nat.log 2 (sz / idx) := by
            have hle_div : sz / c ≤ sz / (2 * idx) := Nat.div_le_div_left (by omega) (by omega)
            exact (Nat.log_mono_right hle_div).trans_lt (log2_double_lt hz32_1 hle)
          have hlog1 : 1 ≤ Nat.log 2 (sz / idx) := by
            have hge2 : 2 ≤ sz / idx := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            rw [Nat.log_of_one_lt_of_le (by decide) hge2]; omega
          have hrec := ih z1 (by simp [z1, hzA_30]) (by simp [z1]; omega) (by simp [z1]; omega)
            (fun h ↦ by simp only [z1, RAMState.setReg_regs_self] at h ⊢; have := hf1 hle; omega)
            (fun _ ↦ by have := hf1 hle; omega) (by simpa [z1] using hSD1) hz1_B
          rcases hrW : RAMProg.execWhile cond inp (body.exec inp) fuel z1 with ⟨z', sW, mW⟩
          rw [hrW] at hrec; dsimp only at hrec ⊢
          obtain ⟨hz'r, hz'm, hperm2, hheap, hz'B, hsW_le, hmW_le⟩ := hrec
          simp only [z1, RAMState.setReg_regs_self] at hsW_le
          refine ⟨fun r hro ↦ (hz'r r hro).trans (by simp [z1, show r ≠ 32 by omega,
              show r ≠ 37 by omega, hzA_reg r (by omega)]),
            fun b a hba ↦ (hz'm b a hba).trans (by
              rw [hz1_mem]; simp only [RAMState.setMem_eq]
              have h1 : ¬ (b = 25 ∧ a = c) := by omega
              have h2 : ¬ (b = 25 ∧ a = idx) := by omega
              simp [h1, h2]),
            hperm2.trans hperm1, hheap, hz'B, ?_, ?_⟩
          · split_ifs at hsW_le <;> omega
          · repeat' first | apply max_le | exact hmA_le | exact hmW_le | omega
        · -- No swap: `z.mem 25 c ≤ z.mem 25 idx`, so `z` is ALREADY a valid max-heap!
          simp only [hswap, ite_false, show ((0 : ℕ) ≠ 0) = False by decide,
            RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 37), hzA_30]
          set z1 := (zA.setReg 37 (z.mem 25 idx)).setReg 32 (sz + 1)
          have hheap1 : IsMaxHeap (z1.mem 25) sz := by
            intro j hj1 hj2
            simp only [z1, RAMState.setReg_mem, hzA_mem]
            by_cases hjd : j / 2 = idx
            · have := hc_max j hj1 hj2 hjd; rw [hjd]; omega
            · exact hinv.1 j hj1 hj2 hjd
          have hlog1 : 1 ≤ Nat.log 2 (sz / idx) := by
            have hge2 : 2 ≤ sz / idx := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            rw [Nat.log_of_one_lt_of_le (by decide) hge2]; omega
          have hrec := ih z1 (by simp [z1, hzA_30]) (by simp [z1]) (by simp [z1])
            (fun h ↦ by simp [z1] at h; omega) (fun _ ↦ by have := hf1 hle; omega)
            ⟨fun j hj1 hj2 _ ↦ hheap1 j hj1 hj2, fun _ j _ hj2 hjd ↦ by simp [z1] at hjd; omega⟩
            (fun i hi1 hi2 ↦ by simp only [z1, RAMState.setReg_mem, hzA_mem]; exact hzB i hi1 hi2)
          rcases hrW : RAMProg.execWhile cond inp (body.exec inp) fuel z1 with ⟨z', sW, mW⟩
          rw [hrW] at hrec; dsimp only at hrec ⊢
          obtain ⟨hz'r, hz'm, hperm2, hheap, hz'B, hsW_le, hmW_le⟩ := hrec
          have hnot2 : ¬ 2 * z1.regs 32 ≤ sz := by simp [z1]; omega
          simp only [hnot2, ite_false] at hsW_le
          have hperm1 : heapElems z1 sz = heapElems z sz :=
            heapElems_eq_of_agree fun i _ _ ↦ by simp [z1, hzA_mem]
          refine ⟨fun r hro ↦ (hz'r r hro).trans (by simp [z1, show r ≠ 32 by omega,
              show r ≠ 37 by omega, hzA_reg r (by omega)]),
            fun b a hba ↦ (hz'm b a hba).trans (by simp [z1, hzA_mem]),
            hperm1 ▸ hperm2, hheap, hz'B, by omega, ?_⟩
          repeat' first | apply max_le | exact hmA_le | exact hmW_le | omega
      · -- Loop terminates immediately (`2 * idx > sz`): `z` is already a max-heap!
        simp only [hle, ↓reduceIte]
        refine ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ trivial, List.Perm.refl _, fun j hj1 hj2 ↦ ?_, hzB,
          by omega, by repeat' first | apply max_le | omega⟩
        exact hinv.1 j hj1 hj2 (by omega)
  -- Wrap `r32 := 1; whileFuel (K + 1) ...`
  have hlog_le : Nat.log 2 sz ≤ Nat.log 2 K := Nat.log_mono_right hsz
  have hlog_lt : Nat.log 2 sz < K + 1 := by
    by_cases h0 : sz = 0
    · simp [h0]
    · exact (Nat.log_lt_self 2 h0).trans (by omega)
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  have hwhile_exec : ∀ f c b s, (RAMProg.whileFuel f c b).exec inp s =
      let res := RAMProg.execWhile c inp (b.exec inp) (f.eval inp s.regs) s
      (res.1, 1 + f.ops + res.2.1, max (f.maxVal inp s.regs) res.2.2) := fun _ _ _ _ ↦ rfl
  have hassign : ∀ r e s, (RAMProg.assign r e).exec inp s =
      (s.setReg r (e.eval inp s.regs), 1 + e.ops, e.maxVal inp s.regs) := fun _ _ _ ↦ rfl
  have hdef : heapSiftDownProg =
      RAMProg.seq (.assign 32 (.lit 1))
        (.whileFuel (.binOp .add (.reg 6) (.lit 1)) cond body) := rfl
  rw [hdef, hseq, hassign]; dsimp [-ne_eq]
  rw [hwhile_exec]; dsimp [-ne_eq]
  simp only [RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 32), hr6]
  have hW := hwhile (K + 1) (st.setReg 32 1) (by simp [hr30]) (by simp) (by simp)
    (fun _ ↦ by simp; omega) (fun _ ↦ by omega) (by simpa using hSD)
    (fun i hi1 hi2 ↦ by simp only [RAMState.setReg_mem]; exact hB i hi1 hi2)
  rcases hrW : RAMProg.execWhile cond inp (body.exec inp) (K + 1) (st.setReg 32 1)
    with ⟨st', sW, mW⟩
  rw [hrW] at hW; dsimp only at hW ⊢
  obtain ⟨hWr, hWm, hWperm, hWheap, hWB, hsW, hmW⟩ := hW
  simp only [RAMState.setReg_regs_self, Nat.div_one] at hsW
  have hpeq : heapElems (st.setReg 32 1) sz = heapElems st sz :=
    heapElems_eq_of_agree fun _ _ _ ↦ rfl
  refine ⟨fun r hro ↦ (hWr r hro).trans (by simp [show r ≠ 32 by omega]),
    hWm, hpeq ▸ hWperm, hWheap, hWB, ?_, by repeat' first | apply max_le | exact hmW | omega⟩
  split_ifs at hsW <;> omega

theorem heapSiftUpProg_spec (inp : RAMInput) (st : RAMState) (K sz M : ℕ)
    (hK : 1 ≤ K) (hr6 : st.regs 6 = K) (hr30 : st.regs 30 = sz) (hsz1 : 1 ≤ sz) (hszK : sz ≤ K)
    (hSU : SiftUpInv (st.mem 25) sz sz)
    (hB : ∀ i, 1 ≤ i → i ≤ sz → st.mem 25 i ≤ M) :
    let (st', s, m) := heapSiftUpProg.exec inp st
    (∀ r, r < 32 ∨ 36 ≤ r → st'.regs r = st.regs r) ∧
    (∀ b a, b ≠ 25 ∨ a < 1 ∨ sz < a → st'.mem b a = st.mem b a) ∧
    (heapElems st' sz).Perm (heapElems st sz) ∧
    IsMaxHeap (st'.mem 25) sz ∧
    (∀ i, 1 ≤ i → i ≤ sz → st'.mem 25 i ≤ M) ∧
    s ≤ 18 * Nat.log 2 K + 25 ∧
    m ≤ max M (max (K + 1) 25) := by
  set body := RAMProg.seqList
    [ .assign 33 (.binOp .div (.reg 32) (.lit 2))
    , .load 34 (.lit 25) (.reg 33)
    , .load 35 (.lit 25) (.reg 32)
    , .ite (.binOp .lt (.reg 34) (.reg 35))
        (RAMProg.seqList
          [ .store (.lit 25) (.reg 33) (.reg 35)
          , .store (.lit 25) (.reg 32) (.reg 34)
          , .assign 32 (.reg 33) ])
        (.assign 32 (.lit 1)) ]
  set cond := RAMExpr.binOp .lt (.lit 1) (.reg 32)
  have hwhile : ∀ (fuel : ℕ) (z : RAMState),
      1 ≤ z.regs 32 → z.regs 32 ≤ sz →
      Nat.log 2 (z.regs 32) + 1 ≤ fuel →
      SiftUpInv (z.mem 25) sz (z.regs 32) →
      (∀ i, 1 ≤ i → i ≤ sz → z.mem 25 i ≤ M) →
      let (z', s, m) := RAMProg.execWhile cond inp (body.exec inp) fuel z
      (∀ r, r < 32 ∨ 36 ≤ r → z'.regs r = z.regs r) ∧
      (∀ b a, b ≠ 25 ∨ a < 1 ∨ sz < a → z'.mem b a = z.mem b a) ∧
      (heapElems z' sz).Perm (heapElems z sz) ∧
      IsMaxHeap (z'.mem 25) sz ∧
      (∀ i, 1 ≤ i → i ≤ sz → z'.mem 25 i ≤ M) ∧
      s ≤ 18 * Nat.log 2 (z.regs 32) + 18 ∧
      m ≤ max M (max (K + 1) 25) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ hf _ _; omega
    | succ fuel ih =>
      intro z hz1 hzsz hf hinv hzB
      dsimp [-ne_eq, RAMProg.execWhile_zero, RAMProg.execWhile_succ, cond]
      by_cases hgt : 1 < z.regs 32
      · simp only [hgt, ite_true, show ((1 : ℕ) = 0) = False by decide, ite_false]
        set idx := z.regs 32
        set p := idx / 2
        have hp1 : 1 ≤ p := by omega
        have hp_lt : p < idx := Nat.div_lt_self (by omega) (by decide)
        have hmp : z.mem 25 p ≤ M := hzB p hp1 (by omega)
        have hmi : z.mem 25 idx ≤ M := hzB idx hz1 hzsz
        have hz32 : z.regs 32 = idx := rfl
        by_cases hlt : z.mem 25 p < z.mem 25 idx
        · set z1 := (((((z.setReg 33 p).setReg 34 (z.mem 25 p)).setReg 35 (z.mem 25 idx)).setMem
            25 p (z.mem 25 idx)).setMem 25 idx (z.mem 25 p)).setReg 32 p
          have hbody_step : ∃ sB mB, body.exec inp z = (z1, sB, mB) ∧
              sB ≤ 14 ∧ mB ≤ max M (max (K + 1) 25) := by
            dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 34),
              RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33),
              RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
              RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 35),
              RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 34),
              RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 35),
              hz32, show idx / 2 = p from rfl, hlt, ite_true,
              show ((1 : ℕ) ≠ 0) = True by decide]
            refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
            repeat' first | apply max_le | omega
          rcases hbody_step with ⟨sB, mB, hbe, hsB, hmB⟩
          rw [hbe]; dsimp only
          have hz1_mem : z1.mem =
            ((z.setMem 25 p (z.mem 25 idx)).setMem 25 idx (z.mem 25 p)).mem := by
            funext b a; simp [z1, RAMState.setMem_eq]
          have hperm1 : (heapElems z1 sz).Perm (heapElems z sz) := by
            have heq : heapElems z1 sz =
                heapElems ((z.setMem 25 p (z.mem 25 idx)).setMem 25 idx (z.mem 25 p)) sz :=
              heapElems_eq_of_agree fun i _ _ ↦ by rw [hz1_mem]
            rw [heq]; exact heapElems_swap_perm z sz p idx hp1 (by omega) hz1 hzsz
          have hz1_B : ∀ i, 1 ≤ i → i ≤ sz → z1.mem 25 i ≤ M := fun i hi1 hi2 ↦ by
            rw [hz1_mem]; simp only [RAMState.setMem_eq, true_and]
            split_ifs <;> exact hzB _ (by omega) (by omega)
          have hSU1 : SiftUpInv (z1.mem 25) sz p := by
            have hmem_at : ∀ x, z1.mem 25 x =
                if x = idx then z.mem 25 p else if x = p then z.mem 25 idx else z.mem 25 x :=
              fun x ↦ by rw [hz1_mem]; simp only [RAMState.setMem_eq, true_and]
            refine ⟨fun j hj1 hj2 hjne ↦ ?_, fun hp2 j hj1 hj2 hjd ↦ ?_⟩
            · rw [hmem_at j, hmem_at (j / 2)]
              by_cases hji : j = idx
              · subst hji; simp [show idx / 2 = p from rfl, show p ≠ idx by omega]; omega
              · by_cases hdi : j / 2 = idx
                · simp only [hji, show ¬ j = p from hjne, hdi, ↓reduceIte]
                  exact hinv.2 (by omega) j hj1 hj2 hdi
                · by_cases hdp : j / 2 = p
                  · simp only [hji, show ¬ j = p from hjne, hdp, show p ≠ idx by omega, ↓reduceIte]
                    have := hinv.1 j hj1 hj2 hji; rw [hdp] at this; omega
                  · simp only [hji, show ¬ j = p from hjne, hdi, hdp, ↓reduceIte]
                    exact hinv.1 j hj1 hj2 hji
            · rw [hmem_at j, hmem_at (p / 2)]
              have hpdiv_ne_i : p / 2 ≠ idx := by omega
              have hpdiv_ne_p : p / 2 ≠ p := by omega
              simp only [hpdiv_ne_i, hpdiv_ne_p, ↓reduceIte]
              by_cases hji : j = idx
              · subst hji; simp only [↓reduceIte]; exact hinv.1 p hp2 (by omega) (by omega)
              · simp only [hji, show j ≠ p by omega, ↓reduceIte]
                have h1 := hinv.1 j hj1 hj2 hji
                have h2 := hinv.1 p hp2 (by omega) (by omega)
                rw [hjd] at h1; exact h1.trans h2
          have hlog_lt := log2_div2_lt (by omega : 2 ≤ idx)
          have hrec := ih z1 (by simp [z1, hp1]) (by simp [z1]; omega)
            (by simp only [z1, RAMState.setReg_regs_self]; exact Nat.le_of_lt_succ (by
              have : Nat.log 2 p < Nat.log 2 idx := hlog_lt; omega))
            (by simpa [z1] using hSU1) hz1_B
          rcases hrW : RAMProg.execWhile cond inp (body.exec inp) fuel z1 with ⟨z', sW, mW⟩
          rw [hrW] at hrec; dsimp only at hrec ⊢
          obtain ⟨hz'r, hz'm, hperm2, hheap, hz'B, hsW_le, hmW_le⟩ := hrec
          simp only [z1, RAMState.setReg_regs_self] at hsW_le
          have hlog_p : Nat.log 2 p < Nat.log 2 idx := hlog_lt
          refine ⟨fun r hro ↦ (hz'r r hro).trans (by simp [z1, show r ≠ 32 by omega,
              show r ≠ 35 by omega, show r ≠ 34 by omega, show r ≠ 33 by omega]),
            fun b a hba ↦ (hz'm b a hba).trans (by
              rw [hz1_mem]; simp only [RAMState.setMem_eq]
              have h1 : ¬ (b = 25 ∧ a = idx) := by omega
              have h2 : ¬ (b = 25 ∧ a = p) := by omega
              simp [h1, h2]),
            hperm2.trans hperm1, hheap, hz'B, by omega,
            by repeat' first | apply max_le | exact hmB | exact hmW_le | omega⟩
        · set z1 := (((z.setReg 33 p).setReg 34 (z.mem 25 p)).setReg 35 (z.mem 25 idx)).setReg 32 1
          have hbody_step : ∃ sB mB, body.exec inp z = (z1, sB, mB) ∧
              sB ≤ 14 ∧ mB ≤ max M (max (K + 1) 25) := by
            dsimp [-ne_eq, body, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
            simp only [RAMState.setReg_regs_self,
              RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 34),
              RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33),
              RAMState.setReg_regs_ne _ (by decide : (34 : ℕ) ≠ 35),
              hz32, show idx / 2 = p from rfl, hlt, ite_false,
              show ((0 : ℕ) ≠ 0) = False by decide]
            refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
            repeat' first | apply max_le | omega
          rcases hbody_step with ⟨sB, mB, hbe, hsB, hmB⟩
          rw [hbe]; dsimp only
          have hheap1 : IsMaxHeap (z1.mem 25) sz := by
            intro j hj1 hj2
            simp only [z1, RAMState.setReg_mem]
            by_cases hji : j = idx
            · subst hji; change z.mem 25 idx ≤ z.mem 25 p; omega
            · exact hinv.1 j hj1 hj2 hji
          have hlog_ge1 : 1 ≤ Nat.log 2 idx := by
            rw [Nat.log_of_one_lt_of_le (by decide) (by omega)]; omega
          have hrec := ih z1 (by simp [z1]) (by simp [z1, hsz1])
            (by simp only [z1, RAMState.setReg_regs_self, Nat.log_one_right]; omega)
            ⟨fun j hj1 hj2 _ ↦ hheap1 j hj1 hj2, fun h _ _ _ _ ↦ by simp [z1] at h⟩
            (fun i hi1 hi2 ↦ by simp only [z1, RAMState.setReg_mem]; exact hzB i hi1 hi2)
          rcases hrW : RAMProg.execWhile cond inp (body.exec inp) fuel z1 with ⟨z', sW, mW⟩
          rw [hrW] at hrec; dsimp only at hrec ⊢
          obtain ⟨hz'r, hz'm, hperm2, hheap, hz'B, hsW_le, hmW_le⟩ := hrec
          simp only [z1, RAMState.setReg_regs_self, Nat.log_one_right] at hsW_le
          have hperm1 : heapElems z1 sz = heapElems z sz :=
            heapElems_eq_of_agree fun _ _ _ ↦ rfl
          refine ⟨fun r hro ↦ (hz'r r hro).trans (by simp [z1, show r ≠ 32 by omega,
              show r ≠ 35 by omega, show r ≠ 34 by omega, show r ≠ 33 by omega]),
            fun b a hba ↦ (hz'm b a hba).trans (by simp [z1]),
            hperm1 ▸ hperm2, hheap, hz'B, by omega,
            by repeat' first | apply max_le | exact hmB | exact hmW_le | omega⟩
      · simp only [hgt, ↓reduceIte]
        refine ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ trivial, List.Perm.refl _, fun j hj1 hj2 ↦ ?_, hzB,
          by omega, by repeat' first | apply max_le | omega⟩
        exact hinv.1 j hj1 hj2 (by omega)
  have hlog_le : Nat.log 2 sz ≤ Nat.log 2 K := Nat.log_mono_right hszK
  have hlog_lt : Nat.log 2 sz + 1 ≤ K + 1 := by
    have := Nat.log_lt_self 2 (by omega : sz ≠ 0); omega
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  have hwhile_exec : ∀ f c b s, (RAMProg.whileFuel f c b).exec inp s =
      let res := RAMProg.execWhile c inp (b.exec inp) (f.eval inp s.regs) s
      (res.1, 1 + f.ops + res.2.1, max (f.maxVal inp s.regs) res.2.2) := fun _ _ _ _ ↦ rfl
  have hassign : ∀ r e s, (RAMProg.assign r e).exec inp s =
      (s.setReg r (e.eval inp s.regs), 1 + e.ops, e.maxVal inp s.regs) := fun _ _ _ ↦ rfl
  have hdef : heapSiftUpProg =
      RAMProg.seq (.assign 32 (.reg 30))
        (.whileFuel (.binOp .add (.reg 6) (.lit 1)) cond body) := rfl
  rw [hdef, hseq, hassign]; dsimp [-ne_eq]
  rw [hr30, hwhile_exec]; dsimp [-ne_eq]
  simp only [RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 32), hr6]
  have hW := hwhile (K + 1) (st.setReg 32 sz) (by simp [hsz1]) (by simp)
    (by simp [hlog_lt]) (by simpa using hSU)
    (fun i hi1 hi2 ↦ by simp only [RAMState.setReg_mem]; exact hB i hi1 hi2)
  rcases hrW : RAMProg.execWhile cond inp (body.exec inp) (K + 1) (st.setReg 32 sz)
    with ⟨st', sW, mW⟩
  rw [hrW] at hW; dsimp only at hW ⊢
  obtain ⟨hWr, hWm, hWperm, hWheap, hWB, hsW, hmW⟩ := hW
  simp only [RAMState.setReg_regs_self] at hsW
  have hpeq : heapElems (st.setReg 32 sz) sz = heapElems st sz :=
    heapElems_eq_of_agree fun _ _ _ ↦ rfl
  refine ⟨fun r hro ↦ (hWr r hro).trans (by simp [show r ≠ 32 by omega]),
    hWm, hpeq ▸ hWperm, hWheap, hWB, by omega, by repeat' first | apply max_le | exact hmW | omega⟩

/-! ### 3. Top-`K` Insert (`heapInsertCapKProg`) & Sorted Extraction (`heapPopAllSortedProg`) -/

/-- Insert a fresh value `r31` into the 1-indexed max-heap in bank `25` (size `r30`, capacity `r6`),
preserving the exact `min K |S|` smallest elements in `O(Nat.log 2 K + 1)` steps. -/
@[expose] def heapInsertCapKProg : RAMProg :=
  .ite (.binOp .lt (.reg 30) (.reg 6))
    (RAMProg.seqList
      [ .assign 30 (.binOp .add (.reg 30) (.lit 1))
      , .store (.lit 25) (.reg 30) (.reg 31)
      , heapSiftUpProg ])
    (RAMProg.seqList
      [ .load 38 (.lit 25) (.lit 1)
      , .ite (.binOp .lt (.reg 31) (.reg 38))
          (RAMProg.seqList
            [ .store (.lit 25) (.lit 1) (.reg 31)
            , heapSiftDownProg ])
          .skip ])

/-- Full specification of `heapInsertCapKProg` on a fresh element `v ∉ S`: updates the max-heap in
`O(Nat.log 2 K + 1)` steps while maintaining `IsTopKSmallest K (insert v S)`. -/
theorem heapInsertCapKProg_spec (inp : RAMInput) (st : RAMState) (K sz v M : ℕ) (S : Finset ℕ)
    (hK : 1 ≤ K) (hr6 : st.regs 6 = K) (hr30 : st.regs 30 = sz) (hr31 : st.regs 31 = v)
    (hv_not : v ∉ S) (hv_le : v ≤ M)
    (hHeap : IsMaxHeap (st.mem 25) sz)
    (hTopK : IsTopKSmallest K S (heapElems st sz))
    (hB : ∀ i, 1 ≤ i → i ≤ sz → st.mem 25 i ≤ M) :
    let (st', s, m) := heapInsertCapKProg.exec inp st
    let sz' := min K (sz + 1)
    st'.regs 30 = sz' ∧
    (∀ r, r < 30 ∨ r = 31 ∨ 39 ≤ r → st'.regs r = st.regs r) ∧
    (∀ b a, b ≠ 25 → st'.mem b a = st.mem b a) ∧
    IsMaxHeap (st'.mem 25) sz' ∧
    IsTopKSmallest K (insert v S) (heapElems st' sz') ∧
    (∀ i, 1 ≤ i → i ≤ sz' → st'.mem 25 i ≤ M) ∧
    s ≤ 26 * Nat.log 2 K + 45 ∧
    m ≤ max M (max (2 * K + 2) 25) := by
  obtain ⟨hnd, hlen, hsub, hsm⟩ := hTopK
  rw [heapElems_length] at hlen
  have hsz_leK : sz ≤ K := by omega
  have hcard_ins : (insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hv_not
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  simp only [heapInsertCapKProg,
    RAMProg.exec_ite,
    RAMExpr.eval_reg,
    RAMExpr.eval_binOp, RAMExpr.ops_reg,
    RAMExpr.ops_binOp, RAMExpr.maxVal_reg,
    RAMExpr.maxVal_binOp, RAMBinOp.eval_def, hr30, hr6]
  by_cases hlt : sz < K
  · simp only [hlt, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
    have hS_card : S.card = sz := by omega
    set st1 := (st.setReg 30 (sz + 1)).setMem 25 (sz + 1) v
    have hSU : SiftUpInv (st1.mem 25) (sz + 1) (sz + 1) := by
      refine ⟨fun j hj1 hj2 hjne ↦ ?_, fun _ j _ hj2 hjd ↦ by omega⟩
      simp only [st1, RAMState.setMem_eq, true_and, hjne, show j / 2 ≠ sz + 1 by omega, ↓reduceIte]
      exact hHeap j hj1 (by omega)
    have hB1 : ∀ i, 1 ≤ i → i ≤ sz + 1 → st1.mem 25 i ≤ M := fun i hi1 hi2 ↦ by
      simp only [st1, RAMState.setMem_eq, true_and]; split_ifs
      · exact hv_le
      · exact hB i hi1 (by omega)
    have hUp := heapSiftUpProg_spec inp st1 K (sz + 1) M hK (by simp [st1, hr6]) (by simp [st1])
      (by omega) (by omega) hSU hB1
    rcases hrU : heapSiftUpProg.exec inp st1 with ⟨st', sU, mU⟩
    rw [hrU] at hUp; dsimp only at hUp
    obtain ⟨hUr, hUm, hUperm, hUheap, hUB, hsU, hmU⟩ := hUp
    have hpre : ∃ sP mP, (RAMProg.seqList [.assign 30 (.binOp .add (.reg 30) (.lit 1)),
        .store (.lit 25) (.reg 30) (.reg 31), heapSiftUpProg]).exec inp st =
        (st', sP, mP) ∧ sP ≤ 6 + sU ∧ mP ≤ max M (max (K + 1) 25) := by
      dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [hr30, RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 30), hr31]
      rw [show (st.setReg 30 (sz + 1)).setMem 25 (sz + 1) v = st1 from rfl, hrU]; dsimp only
      refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
      repeat' first | apply max_le | exact hmU | omega
    rcases hpre with ⟨sP, mP, hpre_eq, hsP, hmP⟩
    rw [hpre_eq]; dsimp only
    have hsz'_eq : min K (sz + 1) = sz + 1 := by omega
    have hhe1 : heapElems st1 (sz + 1) = heapElems st sz ++ [v] := by
      rw [heapElems_succ]
      congr 1
      · exact heapElems_eq_of_agree fun i hi1 hi2 ↦ by
          simp [st1, RAMState.setMem_eq, show i ≠ sz + 1 by omega]
      · simp [st1, RAMState.setMem_eq]
    have hperm' : (heapElems st' (sz + 1)).Perm (heapElems st sz ++ [v]) := hhe1 ▸ hUperm
    have hnd' : (heapElems st' (sz + 1)).Nodup := by
      rw [hperm'.nodup_iff, List.nodup_append]
      exact ⟨hnd, List.nodup_singleton _, fun a ha b hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact hv_not (hsub a ha)⟩
    have hmem_iff : ∀ x, x ∈ heapElems st' (sz + 1) ↔ x ∈ insert v S := by
      intro x
      rw [hperm'.mem_iff, List.mem_append, List.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (hx | rfl)
        · exact Or.inr (hsub x hx)
        · exact Or.inl rfl
      · rintro (rfl | hx)
        · exact Or.inr rfl
        · left
          by_contra hnx
          have hsub_fin : (heapElems st sz).toFinset ⊆ S :=
            fun y hy ↦ hsub y (List.mem_toFinset.mp hy)
          have hcard_eq : (heapElems st sz).toFinset.card = S.card := by
            rw [List.toFinset_card_of_nodup hnd, heapElems_length, hS_card]
          have hfin_eq := Finset.eq_of_subset_of_card_le hsub_fin (by omega)
          exact hnx (List.mem_toFinset.mp (hfin_eq.symm ▸ hx))
    rw [hsz'_eq]
    refine ⟨(hUr 30 (Or.inl (by omega))).trans (by simp [st1]),
      fun r hro ↦ (hUr r (by omega)).trans (by simp [st1, show r ≠ 30 by omega]),
      fun b a hb ↦ (hUm b a (Or.inl hb)).trans (by simp [st1, RAMState.setMem_eq, hb]),
      hUheap, ⟨hnd', by rw [heapElems_length, hcard_ins]; omega,
        fun x hx ↦ (hmem_iff x).mp hx,
        fun _ _ y hy hny ↦ absurd ((hmem_iff y).mpr hy) hny⟩,
      hUB, by omega, by repeat' first | apply max_le | omega⟩
  · -- Heap is full (`sz = K`)
    simp only [hlt, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
    have hszK : sz = K := by omega
    have hminK : min K (sz + 1) = K := by omega
    have hroot_mem : st.mem 25 1 ∈ heapElems st sz :=
      (mem_heapElems_iff ..).mpr ⟨1, le_rfl, by omega, rfl⟩
    have hroot_max : ∀ x ∈ heapElems st sz, x ≤ st.mem 25 1 := by
      intro x hx
      obtain ⟨i, hi1, hi2, rfl⟩ := (mem_heapElems_iff ..).mp hx
      exact hHeap.le_root i hi1 hi2
    have hroot_B : st.mem 25 1 ≤ M := hB 1 le_rfl (by omega)
    dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
    rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_self, RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 38),
      hr31]
    by_cases hlt_root : v < st.mem 25 1
    · simp only [hlt_root, ite_true, show ((1 : ℕ) ≠ 0) = True by decide]
      set st1 := (st.setReg 38 (st.mem 25 1)).setMem 25 1 v
      have hSD : SiftDownInv (st1.mem 25) sz 1 :=
        ⟨fun j hj1 hj2 hne ↦ by
          simp only [st1, RAMState.setMem_eq, true_and, show j ≠ 1 by omega, hne, ↓reduceIte]
          exact hHeap j hj1 hj2,
         fun h ↦ by omega⟩
      have hB1 : ∀ i, 1 ≤ i → i ≤ sz → st1.mem 25 i ≤ M := fun i hi1 hi2 ↦ by
        simp only [st1, RAMState.setMem_eq, true_and]; split_ifs
        · exact hv_le
        · exact hB i hi1 hi2
      have hDn := heapSiftDownProg_spec inp st1 K sz M hK (by simp [st1, hr6]) (by simp [st1, hr30])
        hsz_leK hSD hB1
      rcases hrD : heapSiftDownProg.exec inp st1 with ⟨st', sD, mD⟩
      rw [hrD] at hDn; dsimp only at hDn ⊢
      obtain ⟨hDr, hDm, hDperm, hDheap, hDB, hsD, hmD⟩ := hDn
      have hrep := heapElems_replace_root st sz v (by omega)
      have hst1_he : heapElems st1 sz = v :: (heapElems st sz).tail := by
        rw [← hrep.1]; exact heapElems_eq_of_agree fun i _ _ ↦ rfl
      have hcons_st : heapElems st sz = st.mem 25 1 :: (heapElems st sz).tail := by
        cases hhe : heapElems st sz with
        | nil => rw [hhe] at hrep; simp at hrep
        | cons a tl =>
          rw [hhe, List.head?_cons, Option.some.injEq] at hrep
          rw [hrep.2]; rfl
      have htail_nd : (heapElems st sz).tail.Nodup := by
        rw [hcons_st, List.nodup_cons] at hnd; exact hnd.2
      have hroot_not_tl : st.mem 25 1 ∉ (heapElems st sz).tail := by
        rw [hcons_st, List.nodup_cons] at hnd; exact hnd.1
      have hperm' : (heapElems st' sz).Perm (v :: (heapElems st sz).tail) := hst1_he ▸ hDperm
      have hv_not_tl : v ∉ (heapElems st sz).tail := fun hv ↦
        hv_not (hsub v (by rw [hcons_st]; exact List.mem_cons_of_mem _ hv))
      have hnd' : (heapElems st' sz).Nodup :=
        hperm'.nodup_iff.mpr (List.nodup_cons.mpr ⟨hv_not_tl, htail_nd⟩)
      have htop' : IsTopKSmallest K (insert v S) (heapElems st' sz) := by
        refine ⟨hnd', by rw [heapElems_length, hcard_ins]; omega, fun x hx ↦ ?_,
          fun x hx y hy hny ↦ ?_⟩
        · rw [hperm'.mem_iff, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (hsub x (by rw [hcons_st]; exact List.mem_cons_of_mem _ hx))
        · rw [hperm'.mem_iff, List.mem_cons] at hx hny
          have hx_lt_root : x < st.mem 25 1 := by
            rcases hx with rfl | hx
            · exact hlt_root
            · have hle := hroot_max x (by rw [hcons_st]; exact List.mem_cons_of_mem _ hx)
              have hne : x ≠ st.mem 25 1 := fun heq ↦ hroot_not_tl (heq ▸ hx)
              omega
          rw [Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · exact absurd (Or.inl rfl) hny
          · by_cases hy_root : y = st.mem 25 1
            · subst hy_root; exact hx_lt_root
            · have hy_not_old : y ∉ heapElems st sz := by
                rw [hcons_st, List.mem_cons]
                rintro (rfl | h)
                · exact hy_root rfl
                · exact hny (Or.inr h)
              exact hx_lt_root.trans (hsm (st.mem 25 1) hroot_mem y hy hy_not_old)
      rw [show min K (sz + 1) = sz by omega]
      refine ⟨(hDr 30 (Or.inl (by omega))).trans (by simp [st1, hr30]),
        fun r hro ↦ (hDr r (by omega)).trans (by simp [st1, show r ≠ 38 by omega]),
        fun b a hb ↦ (hDm b a (Or.inl hb)).trans (by simp [st1, RAMState.setMem_eq, hb]),
        hDheap, htop', hDB, by omega, by repeat' first | apply max_le | exact hmD | omega⟩
    · -- `st.mem 25 1 ≤ v`: reject `v` (since `v ∉ S`, actually `st.mem 25 1 < v`)
      simp only [hlt_root, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
      have hroot_lt_v : st.mem 25 1 < v := by
        have hne : st.mem 25 1 ≠ v := fun heq ↦ hv_not (heq ▸ hsub _ hroot_mem)
        omega
      rw [show min K (sz + 1) = sz by omega]
      have hhe_eq : heapElems (st.setReg 38 (st.mem 25 1)) sz = heapElems st sz :=
        heapElems_eq_of_agree fun _ _ _ ↦ rfl
      refine ⟨by simp [hr30], fun r hro ↦ by simp [show r ≠ 38 by omega], fun _ _ _ ↦ rfl,
        hHeap, ?_, hB, by omega, by repeat' first | apply max_le | omega⟩
      rw [hhe_eq]
      refine ⟨hnd, by rw [heapElems_length, hcard_ins]; omega,
        fun x hx ↦ Finset.mem_insert_of_mem (hsub x hx), fun x hx y hy hny ↦ ?_⟩
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact (hroot_max x hx).trans_lt hroot_lt_v
      · exact hsm x hx y hy hny

/-- Single iteration body of `heapPopAllSortedProg`: copy root to bank `27`, swap last leaf to root,
decrement size, and sift down. -/
@[expose] def heapPopBody : RAMProg :=
  RAMProg.seqList
    [ .load 38 (.lit 25) (.lit 1)
    , .store (.lit 27) (.binOp .add (.reg 39) (.binOp .sub (.reg 30) (.lit 1))) (.reg 38)
    , .load 38 (.lit 25) (.reg 30)
    , .store (.lit 25) (.lit 1) (.reg 38)
    , .assign 30 (.binOp .sub (.reg 30) (.lit 1))
    , heapSiftDownProg ]

/-- Extract all `r30` elements from the 1-indexed max-heap in bank `25` in strictly increasing
order into bank `27` starting at `r39` (`base`), resetting `r30 := 0`. Uses `r6` (`K`) as fuel
and scratch registers `32 .. 38, 40, 41`. -/
@[expose] def heapPopAllSortedProg : RAMProg :=
  RAMProg.seqList
    [ .assign 40 (.reg 30)
    , .forRange 41 (.reg 40) heapPopBody ]

theorem heapPopAllSortedProg_spec (inp : RAMInput) (st : RAMState) (K len base M : ℕ)
    (hK : 1 ≤ K) (hr6 : st.regs 6 = K) (hr30 : st.regs 30 = len) (hr39 : st.regs 39 = base)
    (hlen : len ≤ K)
    (hHeap : IsMaxHeap (st.mem 25) len) (hNd : (heapElems st len).Nodup)
    (hB : ∀ i, 1 ≤ i → i ≤ len → st.mem 25 i ≤ M) :
    let (st', s, m) := heapPopAllSortedProg.exec inp st
    st'.regs 30 = 0 ∧
    (∀ r, r < 30 ∨ r = 31 ∨ r = 39 ∨ 42 ≤ r → st'.regs r = st.regs r) ∧
    (∀ b a, b ≠ 25 → (b ≠ 27 ∨ a < base ∨ base + len ≤ a) → st'.mem b a = st.mem b a) ∧
    ((List.range len).map (fun t ↦ st'.mem 27 (base + t))).Perm (heapElems st len) ∧
    ((List.range len).map (fun t ↦ st'.mem 27 (base + t))).Pairwise (· < ·) ∧
    s ≤ len * (26 * Nat.log 2 K + 50) + 5 ∧
    m ≤ max (base + len) (max M (max (2 * K + 2) 27)) := by
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  -- Loop invariant after `k` iterations (`0 ≤ k ≤ len`): remaining heap size is `len - k`
  have hLoop : ∀ k ≤ len,
      let (z, sL, mL) := RAMProg.execFor 41 (heapPopBody.exec inp) k 0 (st.setReg 40 len)
      let suf := (List.range k).map (fun t ↦ z.mem 27 (base + (len - k + t)))
      z.regs 6 = K ∧ z.regs 30 = len - k ∧ z.regs 39 = base ∧
      (∀ r, r < 30 ∨ r = 31 ∨ r = 39 ∨ 42 ≤ r → z.regs r = st.regs r) ∧
      (∀ b a, b ≠ 25 → (b ≠ 27 ∨ a < base + (len - k) ∨ base + len ≤ a) → z.mem b a = st.mem b a) ∧
      IsMaxHeap (z.mem 25) (len - k) ∧
      (∀ i, 1 ≤ i → i ≤ len - k → z.mem 25 i ≤ M) ∧
      (heapElems z (len - k) ++ suf).Perm (heapElems st len) ∧
      suf.Pairwise (· < ·) ∧
      (∀ x ∈ heapElems z (len - k), ∀ y ∈ suf, x < y) ∧
      sL ≤ k * (26 * Nat.log 2 K + 50) ∧
      mL ≤ max (base + len) (max M (max (2 * K + 2) 27)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp [hr6], by simp [hr30], by simp [hr39],
        fun r hro ↦ by simp [show r ≠ 40 by omega],
        fun _ _ _ _ ↦ rfl, hHeap, hB,
        by simp [heapElems_eq_of_agree (st₁ := st.setReg 40 len) (st₂ := st) (fun _ _ _ ↦ rfl)],
        List.Pairwise.nil, fun _ _ _ hy ↦ by simp at hy, by omega, Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hadd := RAMProg.execFor_add 41 (heapPopBody.exec inp) k 1 0 (st.setReg 40 len)
      rcases hrk : RAMProg.execFor 41 (heapPopBody.exec inp) k 0 (st.setReg 40 len) with
        ⟨z, sL, mL⟩
      rw [hrk] at hprev hadd; dsimp only at hprev hadd
      rw [Nat.zero_add] at hadd
      rw [hadd]
      dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
      obtain ⟨hz6, hz30, hz39, hzr, hzm, hzHeap, hzB, hzPerm, hzPw, hzLt, hsL, hmL⟩ := hprev
      set rem := len - k
      have hrem1 : 1 ≤ rem := by omega
      set top := z.mem 25 1
      set last := z.mem 25 rem
      have htop_B : top ≤ M := hzB 1 le_rfl hrem1
      have hlast_B : last ≤ M := hzB rem hrem1 le_rfl
      set z1 := ((((((z.setReg 41 k).setReg 38 top).setMem 27 (base + (rem - 1)) top).setReg 38
        last).setMem 25 1 last).setReg 30 (rem - 1))
      have hSD1 : SiftDownInv (z1.mem 25) (rem - 1) 1 :=
        ⟨fun j hj1 hj2 hne ↦ by
          simp only [z1, RAMState.setReg_mem, RAMState.setMem_eq, true_and,
            show j ≠ 1 by omega, hne, show ¬ (25 : ℕ) = 27 by decide, false_and, ↓reduceIte]
          exact hzHeap j hj1 (by omega),
         fun h ↦ by omega⟩
      have hB1 : ∀ i, 1 ≤ i → i ≤ rem - 1 → z1.mem 25 i ≤ M := fun i hi1 hi2 ↦ by
        simp only [z1, RAMState.setReg_mem, RAMState.setMem_eq, true_and,
          show ¬ (25 : ℕ) = 27 by decide, false_and, ↓reduceIte]
        split_ifs
        · exact hlast_B
        · exact hzB i hi1 (by omega)
      have hDn := heapSiftDownProg_spec inp z1 K (rem - 1) M hK (by simp [z1, hz6]) (by simp [z1])
        (by omega) hSD1 hB1
      rcases hrD : heapSiftDownProg.exec inp z1 with ⟨z', sD, mD⟩
      rw [hrD] at hDn; dsimp only at hDn
      obtain ⟨hDr, hDm, hDperm, hDheap, hDB, hsD, hmD⟩ := hDn
      have hbody_eq : ∃ sB mB, heapPopBody.exec inp (z.setReg 41 k) = (z', sB, mB) ∧
          sB ≤ 14 + sD ∧ mB ≤ max (base + len) (max M (max (2 * K + 2) 27)) := by
        let p5List : List RAMProg :=
          [ .load 38 (.lit 25) (.lit 1)
          , .store (.lit 27) (.binOp .add (.reg 39) (.binOp .sub (.reg 30) (.lit 1))) (.reg 38)
          , .load 38 (.lit 25) (.reg 30)
          , .store (.lit 25) (.lit 1) (.reg 38)
          , .assign 30 (.binOp .sub (.reg 30) (.lit 1)) ]
        have hstep5 : ∃ s5 m5, (RAMProg.seqList p5List).exec inp (z.setReg 41 k) =
            (z1, s5, m5) ∧ s5 ≤ 14 ∧ m5 ≤ max (base + len) (max M (max (2 * K + 2) 27)) := by
          dsimp [-ne_eq, p5List, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [RAMState.setReg_regs_self, RAMState.setReg_mem,
            RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 38),
            RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 41),
            RAMState.setReg_regs_ne _ (by decide : (39 : ℕ) ≠ 38),
            RAMState.setReg_regs_ne _ (by decide : (39 : ℕ) ≠ 41), RAMState.setMem_eq,
            show ¬ (25 : ℕ) = 27 by decide, false_and, ↓reduceIte, hz30, hz39]
          refine ⟨_, _, Prod.ext rfl (Prod.ext rfl rfl), by omega, ?_⟩
          repeat' first | apply max_le | omega
        have hseqApp : ∀ (xs ys : List RAMProg) (s : RAMState),
            xs ≠ [] → ys ≠ [] →
            (RAMProg.seqList (xs ++ ys)).exec inp s =
              let r1 := (RAMProg.seqList xs).exec inp s
              let r2 := (RAMProg.seqList ys).exec inp r1.1
              (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
          intro xs
          induction xs with
          | nil => intro _ _ h; exact absurd rfl h
          | cons a tl ih =>
            intro ys s _ hys
            cases tl with
            | nil =>
              cases ys with
              | nil => exact absurd rfl hys
              | cons b ys' => rfl
            | cons a2 tl' =>
              change (RAMProg.seq a (RAMProg.seqList ((a2 :: tl') ++ ys))).exec inp s = _
              dsimp only [RAMProg.exec_seq]
              rw [ih ys _ (List.cons_ne_nil _ _) hys]
              change _ =
                let r1 := (RAMProg.seq a (RAMProg.seqList (a2 :: tl'))).exec inp s
                let r2 := (RAMProg.seqList ys).exec inp r1.1
                (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2)
              dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
              exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
        have hbody_split : heapPopBody.exec inp (z.setReg 41 k) =
            let r1 := (RAMProg.seqList p5List).exec inp (z.setReg 41 k)
            let r2 := heapSiftDownProg.exec inp r1.1
            (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) :=
          hseqApp p5List [heapSiftDownProg] (z.setReg 41 k)
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
        rcases hstep5 with ⟨s5, m5, h5e, hs5, hm5⟩
        rw [hbody_split, h5e]; dsimp only
        rw [hrD]; dsimp only
        exact ⟨s5 + sD, max m5 mD, rfl, by omega,
          max_le hm5 (hmD.trans (max_le (by omega) (max_le (by omega) (by omega))))⟩
      rcases hbody_eq with ⟨sB, mB, hbe, hsB, hmB⟩
      rw [hbe]; dsimp only
      -- Prove the permutation `heapElems z' (rem - 1) ++ [top] ~ heapElems z rem`
      have hhe1_perm : (top :: heapElems z1 (rem - 1)).Perm (heapElems z rem) := by
        by_cases hrem2 : rem = 1
        · rw [hrem2]
          simp only [Nat.sub_self, heapElems, List.range_zero, List.map_nil, List.range_one,
            List.map_cons, Nat.zero_add, top, List.Perm.refl]
        · have hge2 : 2 ≤ rem := by omega
          have h1 : heapElems z rem = heapElems z (rem - 1) ++ [last] := by
            have := heapElems_succ z (rem - 1)
            rwa [show rem - 1 + 1 = rem by omega] at this
          have hrep := heapElems_replace_root z (rem - 1) last (by omega)
          have hcons : heapElems z (rem - 1) = top :: (heapElems z (rem - 1)).tail := by
            cases hhe : heapElems z (rem - 1) with
            | nil => rw [hhe] at hrep; simp at hrep
            | cons a tl =>
              rw [hhe, List.head?_cons, Option.some.injEq] at hrep
              rw [hrep.2]; rfl
          have hz1_he : heapElems z1 (rem - 1) = last :: (heapElems z (rem - 1)).tail := by
            rw [← hrep.1]
            exact heapElems_eq_of_agree fun i _ _ ↦ by
              simp [z1, RAMState.setMem_eq, show ¬ (25 : ℕ) = 27 by decide]
          rw [h1, hcons, hz1_he, List.cons_append]
          exact (List.Perm.cons top (List.perm_append_singleton last _).symm)
      have hrem_eq : len - (k + 1) = rem - 1 := by omega
      have hsuf_eq : (List.range (k + 1)).map (fun t ↦ z'.mem 27 (base + (len - (k + 1) + t))) =
          top :: (List.range k).map (fun t ↦ z.mem 27 (base + (rem + t))) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
        congr 1
        · rw [hDm 27 _ (Or.inl (by decide))]
          simp [z1, RAMState.setMem_eq, hrem_eq]
        · apply List.map_congr_left
          intro t ht
          rw [hDm 27 _ (Or.inl (by decide))]
          simp only [z1, RAMState.setReg_mem, RAMState.setMem_eq,
            show ¬ (27 : ℕ) = 25 by decide, false_and, ↓reduceIte, true_and,
            show ¬ base + (len - (k + 1) + (t + 1)) =
              base + (rem - 1) by omega]
          congr 1; omega
      have hperm_all : (heapElems z' (rem - 1) ++
            (List.range (k + 1)).map (fun t ↦ z'.mem 27 (base + (len - (k + 1) + t)))).Perm
            (heapElems st len) := by
        rw [hsuf_eq]
        have h1 : (heapElems z' (rem - 1) ++ top :: (List.range k).map
              (fun t ↦ z.mem 27 (base + (rem + t)))).Perm
            ((top :: heapElems z' (rem - 1)) ++
              (List.range k).map (fun t ↦ z.mem 27 (base + (rem + t)))) :=
          List.perm_middle
        exact h1.trans ((hDperm.cons top |>.trans hhe1_perm).append_right _ |>.trans hzPerm)
      have hnd_all : (heapElems z' (rem - 1) ++
          (List.range (k + 1)).map (fun t ↦ z'.mem 27 (base + (len - (k + 1) + t)))).Nodup :=
        hperm_all.nodup_iff.mpr hNd
      have htop_mem_z : top ∈ heapElems z rem :=
        (mem_heapElems_iff ..).mpr ⟨1, le_rfl, hrem1, rfl⟩
      have hmul : (k + 1) * (26 * Nat.log 2 K + 50) =
          k * (26 * Nat.log 2 K + 50) + (26 * Nat.log 2 K + 50) := by ring
      refine ⟨(hDr 6 (Or.inl (by omega))).trans (by simp [z1, hz6]),
        (hDr 30 (Or.inl (by omega))).trans (by simp [z1, hrem_eq]),
        (hDr 39 (Or.inr (by omega))).trans (by simp [z1, hz39]),
        fun r hro ↦ (hDr r (by omega)).trans (by simp [z1, show r ≠ 30 by omega,
          show r ≠ 38 by omega, show r ≠ 41 by omega, hzr r hro]),
        fun b a hb hba ↦ (hDm b a (Or.inl hb)).trans (by
          simp only [z1, RAMState.setReg_mem, RAMState.setMem_eq, hb, false_and, ↓reduceIte]
          have hne27 : ¬ (b = 27 ∧ a = base + (rem - 1)) := by omega
          simp only [hne27, ↓reduceIte]
          exact hzm b a hb (by omega)),
        hrem_eq ▸ hDheap, hrem_eq ▸ hDB, hrem_eq ▸ hperm_all, ?_, ?_, by omega, ?_⟩
      · rw [hsuf_eq, List.pairwise_cons]
        exact ⟨fun y hy ↦ hzLt top htop_mem_z y hy, hzPw⟩
      · intro x hx y hy
        rw [hrem_eq] at hx
        rw [hsuf_eq, List.mem_cons] at hy
        have hx_old : x ∈ heapElems z rem :=
          hhe1_perm.subset (List.mem_cons_of_mem _ (hDperm.subset hx))
        rcases hy with rfl | hy
        · have hx_le : x ≤ top := by
            obtain ⟨i, hi1, hi2, rfl⟩ := (mem_heapElems_iff ..).mp hx_old
            exact hzHeap.le_root i hi1 hi2
          have hx_ne : x ≠ top := by
            intro heq; subst heq
            rw [hsuf_eq, List.nodup_append] at hnd_all
            exact hnd_all.2.2 top hx top (List.mem_cons_self ..) rfl
          omega
        · exact hzLt x hx_old y hy
      · repeat' first | apply max_le | exact hmL | exact hmB | omega
  -- Assemble `r40 := r30; forRange 41 r40 heapPopBody`
  have hFinal := hLoop len le_rfl
  rcases hrF : RAMProg.execFor 41 (heapPopBody.exec inp) len 0 (st.setReg 40 len) with ⟨st', sF, mF⟩
  rw [hrF] at hFinal; dsimp only at hFinal
  obtain ⟨_, h30, _, hreg, hmem, _, _, hperm, hpw, _, hsF, hmF⟩ := hFinal
  simp only [Nat.sub_self, Nat.zero_add, heapElems, List.range_zero, List.map_nil,
    List.nil_append] at hperm hpw h30 hmem
  have hfor_exec : ∀ r e b s, (RAMProg.forRange r e b).exec inp s =
      let res := RAMProg.execFor r (b.exec inp) (e.eval inp s.regs) 0 s
      (res.1, 1 + e.ops + res.2.1, max (e.maxVal inp s.regs) res.2.2) := fun _ _ _ _ ↦ rfl
  have hassign_exec : ∀ r e s, (RAMProg.assign r e).exec inp s =
      (s.setReg r (e.eval inp s.regs), 1 + e.ops, e.maxVal inp s.regs) := fun _ _ _ ↦ rfl
  have hdef : heapPopAllSortedProg =
      RAMProg.seq (.assign 40 (.reg 30)) (.forRange 41 (.reg 40) heapPopBody) := rfl
  rw [hdef, hseq, hassign_exec]; dsimp [-ne_eq]
  rw [hr30, hfor_exec]; dsimp [-ne_eq]
  rw [RAMState.setReg_regs_self, hrF]; dsimp only
  refine ⟨h30, hreg, fun b a hb hba ↦ hmem b a hb (by omega), hperm, hpw, by omega,
    by repeat' first | apply max_le | exact hmF | omega⟩

end

end Papers.arxiv_2101_01945
