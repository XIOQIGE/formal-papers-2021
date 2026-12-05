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

public import Papers.arxiv_2101_01945.DynGraphDB

import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(1)` Worst-Case Update Specification for Dynamic Graph Databases

Proves `dynEnumUpdate_spec`: every valid dynamic update (`addEdge`, `delEdge`, `addVert`, `delVert`)
preserves `DynStateInv` in `≤ 45` worst-case Word-RAM steps with polynomially bounded word size.
-/

namespace Papers.arxiv_2101_01945

public section

private theorem list_mem_le_foldr_max :
    ∀ {L : List ℕ} {x : ℕ}, x ∈ L → x ≤ L.foldr max 0
  | [], _, h => by simp at h
  | hd :: tl, x, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact le_max_left _ _
    · exact (list_mem_le_foldr_max htl).trans (le_max_right _ _)

private theorem dynUpd_hle_Z {B x : ℕ} (hx : x ≤ B + 2) : x ≤ (B + 3) ^ 4 :=
  hx.trans ((by omega : B + 2 ≤ B + 3).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))

private theorem dynUpd_v_le_B {Sym : Type*} [Fintype Sym] (D : DynGraphDB Sym) (op : DBUpdateOp)
    {x : ℕ} (hx : x ∈ D.vList) :
    x ≤ max (max (D.vList.length + D.edges.card) op.maxArg)
      (max (Fintype.card Sym) (D.vList.foldr max 0)) :=
  (list_mem_le_foldr_max hx).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem dynUpd_nodup_get {Sym : Type*} (D : DynGraphDB Sym) {a b : ℕ}
    (ha : a < D.vList.length) (hb : b < D.vList.length) (heq : D.vList[a]'ha = D.vList[b]'hb) :
    a = b :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp D.vList_nodup)
    (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)

private theorem dynDelVert_setup {Sym : Type*} [Fintype Sym]
    (D : DynGraphDB Sym) (u : ℕ)
    (hval : (DBUpdateOp.delVert u).Valid D) {st : RAMState} (hinv : DynStateInv D st) :
    let B := max (max (D.vList.length + D.edges.card) (DBUpdateOp.delVert u).maxArg)
      (max (Fintype.card Sym) (D.vList.foldr max 0))
    let Z := (B + 3) ^ 4
    let idx := D.vList.idxOf u
    u ≤ B ∧ D.vList.length ≤ B ∧ 1 ≤ Z ∧ (∀ x, x ≤ B + 2 → x ≤ Z) ∧
    (∀ x ∈ D.vList, x ≤ B) ∧ idx < D.vList.length ∧
    (∀ h : idx < D.vList.length, D.vList[idx]'h = u) ∧
    (∀ h : idx < D.vList.length,
      st.mem 0 u = (if idx = 0 then 0 else D.vList[idx - 1]'(by omega) + 1) ∧
      st.mem 1 u = (if h' : idx + 1 < D.vList.length then D.vList[idx + 1]'h' + 1 else 0)) := by
  have huV : u ∈ D.vList := hval.1
  have hidx_lt : D.vList.idxOf u < D.vList.length := List.idxOf_lt_length_of_mem huV
  have hget : D.vList[D.vList.idxOf u]'hidx_lt = u := List.getElem_idxOf hidx_lt
  obtain ⟨hPu, hNu⟩ := hinv.2.2.2.2.1 (D.vList.idxOf u) hidx_lt
  rw [hget] at hPu hNu
  refine ⟨(le_max_right _ _).trans (le_max_left _ _),
    (by omega : D.vList.length ≤ D.vList.length + D.edges.card).trans
      ((le_max_left _ _).trans (le_max_left _ _)),
    Nat.one_le_pow _ _ (by omega), fun _ ↦ dynUpd_hle_Z, fun _ hx ↦ dynUpd_v_le_B D _ hx,
    hidx_lt, fun _ ↦ hget, fun _ ↦ ⟨hPu, hNu⟩⟩

private theorem dynEnumUpdate_reg6 (st : RAMState) (t a1 a2 a3 : ℕ) :
    ((((st.setReg 6 t).setReg 7 a1).setReg 8 a2).setReg 9 a3).regs 6 = t := by
  simp

private theorem dynEnumUpdate_addEdge_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u l v : ℕ) (hval : (DBUpdateOp.addEdge u l v).Valid D)
    (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D st) :
    let (t, a1, a2, a3) := (DBUpdateOp.addEdge u l v).encode
    let stIn := (((st.setReg 6 t).setReg 7 a1).setReg 8 a2).setReg 9 a3
    let (st', steps, maxW) := dynEnumUpdate.exec inp stIn
    DynStateInv ((DBUpdateOp.addEdge u l v).apply D) st' ∧
    steps ≤ 45 ∧
    maxW ≤ (max (max (D.vList.length + D.edges.card) (DBUpdateOp.addEdge u l v).maxArg)
      (max (Fintype.card Sym) (D.vList.foldr max 0)) + 3) ^ 4 := by
  set B := max (max (D.vList.length + D.edges.card) (DBUpdateOp.addEdge u l v).maxArg)
    (max (Fintype.card Sym) (D.vList.foldr max 0))
  set Z := (B + 3) ^ 4
  have hle_Z : ∀ x, x ≤ B + 2 → x ≤ Z := @dynUpd_hle_Z B
  have h1_Z : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have h5_Z : 5 ≤ Z :=
    (by decide : 5 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left (by omega : 3 ≤ B + 3) 4)
  rcases hinv with ⟨hr0, hr3, hr4, hHT, hDLL, hK, hMem, hNMem⟩
  rcases hval with ⟨huV, hvV, hl, hnotE⟩
  have hcond : u ∈ D.vList ∧ v ∈ D.vList ∧ l < Fintype.card Sym := ⟨huV, hvV, hl⟩
  set e := (u, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v)
  have hcard_ins : (insert e D.edges).card = D.edges.card + 1 :=
    Finset.card_insert_of_notMem hnotE
  have hpair_Z : Nat.pair u (Nat.pair l v) ≤ Z :=
    (nat_pair_triple_le u l v B
      (by have : u ≤ (DBUpdateOp.addEdge u l v).maxArg := le_max_left _ _; omega)
      (by
        have : l ≤ max l v := le_max_left _ _
        have : max l v ≤ (DBUpdateOp.addEdge u l v).maxArg := le_max_right _ _
        omega)
      (by
        have : v ≤ max l v := le_max_right _ _
        have : max l v ≤ (DBUpdateOp.addEdge u l v).maxArg := le_max_right _ _
        omega)).trans (Nat.pow_le_pow_left (by omega) 4)
  have hpair_lv_Z : Nat.pair l v ≤ Z := by
    have h1 := Nat.pair_lt_max_add_one_sq l v
    have h2 : max l v + 1 ≤ B + 3 := by
      have : max l v ≤ (DBUpdateOp.addEdge u l v).maxArg := le_max_right _ _; omega
    calc Nat.pair l v ≤ (max l v + 1) ^ 2 := Nat.le_of_lt h1
      _ ≤ (B + 3) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ Z := Nat.pow_le_pow_right (by omega) (by decide)
  rw [DBUpdateOp.encode_addEdge]; dsimp [-ne_eq, dynEnumUpdate_eq, RAMProg.exec_ite]
  simp only [dynEnumUpdate_reg6, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 6),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 10),
    RAMState.setMem_regs, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hr4]
  refine ⟨?_, by omega, ?_⟩
  · simp only [DBUpdateOp.apply_addEdge, hcond, and_self, ↓reduceDIte]
    dsimp only [e] at hcard_ins
    refine ⟨by simp [hr0], by simp [hr3], by simp [hcard_ins], by simpa using hHT,
      fun i hi ↦ by
        obtain ⟨h0, h1⟩ := hDLL i hi
        exact ⟨by simp [RAMState.setMem_eq, h0], by simp [RAMState.setMem_eq, h1]⟩, ?_, ?_, ?_⟩
    · intro k hk
      rw [hcard_ins] at hk
      by_cases hke : k = D.edges.card
      · subst hke
        refine ⟨l, hl, by simp [RAMState.setMem_eq], ?_, by simp [RAMState.setMem_eq]⟩
        simp [RAMState.setMem_eq]
      · obtain ⟨lk, hlk, h3, hek, h5⟩ := hK k (by omega)
        have hne_pair : Nat.pair (st.mem 2 k) (Nat.pair lk (st.mem 4 k)) ≠
            Nat.pair u (Nat.pair l v) := by
          intro hp
          rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at hp
          rcases hp with ⟨h1, h2, h3'⟩
          subst h2
          rw [h1, h3'] at hek; exact hnotE hek
        refine ⟨lk, hlk, by simp [RAMState.setMem_eq, hke, h3], ?_,
          by simp [RAMState.setMem_eq, hke, hne_pair, h5]⟩
        simp [RAMState.setMem_eq, hke, hek]
    · rintro u' l' v' ⟨hl', hmem'⟩
      rcases Finset.mem_insert.mp hmem' with heq | hold
      · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨D.edges.card, by rw [hcard_ins]; omega, by simp [RAMState.setMem_eq],
          by simp [RAMState.setMem_eq], by simp [RAMState.setMem_eq],
            by simp [RAMState.setMem_eq]⟩
      · obtain ⟨k, hk, h5, h2, h3, h4⟩ := hMem u' l' v' ⟨hl', hold⟩
        have hne_pair : Nat.pair u' (Nat.pair l' v') ≠ Nat.pair u (Nat.pair l v) := by
          intro hp
          rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at hp
          rcases hp with ⟨rfl, rfl, rfl⟩
          exact hnotE hold
        have hne_k : k ≠ D.edges.card := by omega
        exact ⟨k, by rw [hcard_ins]; omega, by simp [RAMState.setMem_eq, hne_pair, h5],
          by simp [RAMState.setMem_eq, hne_k, h2],
          by simp [RAMState.setMem_eq, hne_k, h3],
          by simp [RAMState.setMem_eq, hne_k, h4]⟩
    · intro u' l' v' hnone
      have hne_pair : Nat.pair u' (Nat.pair l' v') ≠ Nat.pair u (Nat.pair l v) := by
        intro hp
        rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at hp
        rcases hp with ⟨rfl, rfl, rfl⟩
        exact hnone hl (Finset.mem_insert_self _ _)
      have h0 := hNMem u' l' v' (fun hl' h ↦ hnone hl' (Finset.mem_insert_of_mem h))
      simp [RAMState.setMem_eq, hne_pair, h0]
  · have hu_B : u ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hl_B : l + 1 ≤ B + 1 := by
      have : l ≤ max l v := le_max_left _ _
      have : max l v ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
      omega
    have hv_B : v ≤ B := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    have he_B : D.edges.card + 1 ≤ B + 1 := by
      have : D.edges.card ≤ B :=
        (by omega : D.edges.card ≤ D.vList.length + D.edges.card).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      omega
    repeat'
      first
      | apply max_le
      | exact hpair_Z
      | exact hpair_lv_Z
      | exact h1_Z
      | exact h5_Z
      | exact hle_Z _ (by omega)
      | omega

private theorem dynEnumUpdate_delEdge_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u l v : ℕ) (hval : (DBUpdateOp.delEdge u l v).Valid D)
    (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D st) :
    let (t, a1, a2, a3) := (DBUpdateOp.delEdge u l v).encode
    let stIn := (((st.setReg 6 t).setReg 7 a1).setReg 8 a2).setReg 9 a3
    let (st', steps, maxW) := dynEnumUpdate.exec inp stIn
    DynStateInv ((DBUpdateOp.delEdge u l v).apply D) st' ∧
    steps ≤ 45 ∧
    maxW ≤ (max (max (D.vList.length + D.edges.card) (DBUpdateOp.delEdge u l v).maxArg)
      (max (Fintype.card Sym) (D.vList.foldr max 0)) + 3) ^ 4 := by
  set B := max (max (D.vList.length + D.edges.card) (DBUpdateOp.delEdge u l v).maxArg)
    (max (Fintype.card Sym) (D.vList.foldr max 0))
  set Z := (B + 3) ^ 4
  have hle_Z : ∀ x, x ≤ B + 2 → x ≤ Z := @dynUpd_hle_Z B
  have h1_Z : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have h5_Z : 5 ≤ Z :=
    (by decide : 5 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left (by omega : 3 ≤ B + 3) 4)
  have hV_le_B : ∀ x ∈ D.vList, x ≤ B := fun _ hx ↦ dynUpd_v_le_B D _ hx
  rcases hinv with ⟨hr0, hr3, hr4, hHT, hDLL, hK, hMem, hNMem⟩
  rcases hval with ⟨hl, hinE⟩
  set e := (u, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v)
  obtain ⟨pos, hpos_lt, hpos5, hpos2, hpos3, hpos4⟩ := hMem u l v ⟨hl, hinE⟩
  have hcard_er : (D.edges.erase (u, (Fintype.equivFin Sym).symm ⟨l, hl⟩, v)).card =
      D.edges.card - 1 := Finset.card_erase_of_mem hinE
  set last := D.edges.card - 1
  have hpair_Z : Nat.pair u (Nat.pair l v) ≤ Z :=
    (nat_pair_triple_le u l v B
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_left _ _))))
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_left _ _))))).trans
      (Nat.pow_le_pow_left (by omega) 4)
  have hpair_lv_Z : Nat.pair l v ≤ Z := by
    have h1 := Nat.pair_lt_max_add_one_sq l v
    have h2 : max l v + 1 ≤ B + 3 := by
      have : max l v ≤ B := (le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_left _ _))
      omega
    exact (Nat.le_of_lt h1).trans ((Nat.pow_le_pow_left h2 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  rw [DBUpdateOp.encode_delEdge]; dsimp [-ne_eq, dynEnumUpdate_eq, RAMProg.exec_ite]
  simp only [dynEnumUpdate_reg6, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (8 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 11),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 10),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 6),
    RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 12),
    ne_eq, one_ne_zero,
    not_false_eq_true, not_true_eq_false, ↓reduceIte, hr4, hpos5, Nat.add_sub_cancel]
  by_cases hlt : pos < last
  · obtain ⟨ll, hll, hL3, hLe, hL5⟩ := hK last (by omega)
    set lu := st.mem 2 last
    set lv := st.mem 4 last
    have hluV : lu ∈ D.vList := (D.edges_wf _ hLe).1
    have hlvV : lv ∈ D.vList := (D.edges_wf _ hLe).2
    have hlu_B : lu ≤ B := hV_le_B lu hluV
    have hlv_B : lv ≤ B := hV_le_B lv hlvV
    have hll_B : ll ≤ B := (le_of_lt hll).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hpairL_Z : Nat.pair lu (Nat.pair ll lv) ≤ Z :=
      (nat_pair_triple_le lu ll lv B hlu_B hll_B hlv_B).trans (Nat.pow_le_pow_left (by omega) 4)
    have hpairL_lv_Z : Nat.pair ll lv ≤ Z := by
      have h1 := Nat.pair_lt_max_add_one_sq ll lv
      exact (Nat.le_of_lt h1).trans ((Nat.pow_le_pow_left (by omega : max ll lv + 1 ≤
        B + 3) 2).trans
        (Nat.pow_le_pow_right (by omega) (by decide)))
    have hL_ne_e : Nat.pair lu (Nat.pair ll lv) ≠ Nat.pair u (Nat.pair l v) := by
      intro hp; rw [hp, hpos5] at hL5; omega
    have hLe_er : (lu, (Fintype.equivFin Sym).symm ⟨ll, hll⟩, lv) ∈ D.edges.erase e := by
      refine Finset.mem_erase.mpr ⟨?_, hLe⟩
      intro heq
      simp only [e, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
      rcases heq with ⟨h1, h2, h3⟩
      exact hL_ne_e (by rw [h1, h2, h3])
    simp only [show D.edges.card - 1 = last from rfl, hlt, one_ne_zero, not_false_eq_true,
      ↓reduceIte, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 13),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 14),
      RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 15),
      RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 14),
      RAMState.setReg_regs_ne _ (by decide : (11 : ℕ) ≠ 13),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 15),
      RAMState.setReg_regs_ne _ (by decide : (13 : ℕ) ≠ 14),
      RAMState.setReg_regs_ne _ (by decide : (14 : ℕ) ≠ 15),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 15),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 14),
      RAMState.setReg_regs_ne _ (by decide : (10 : ℕ) ≠ 13),
      RAMState.setReg_regs_ne _ (by decide : (12 : ℕ) ≠ 15),
      RAMState.setMem_regs, hL3, Nat.add_sub_cancel, show st.mem 4 last = lv from rfl]
    refine ⟨?_, by omega, ?_⟩
    · simp only [DBUpdateOp.apply_delEdge, hl, ↓reduceDIte]
      refine ⟨by simp [hr0], by simp [hr3], by simp [hcard_er], by simpa using hHT,
        fun i hi ↦ by
          obtain ⟨h0, h1⟩ := hDLL i hi
          exact ⟨by simp [RAMState.setMem_eq, h0], by simp [RAMState.setMem_eq, h1]⟩, ?_, ?_, ?_⟩
      · intro k hk
        rw [hcard_er] at hk
        by_cases hkpos : k = pos
        · subst hkpos
          refine ⟨ll, hll, by simp [RAMState.setMem_eq], ?_, ?_⟩
          · simp [RAMState.setMem_eq, lu, lv, hLe_er, e]
          · simp [RAMState.setMem_eq, lu, lv, hL_ne_e]
        · obtain ⟨lk, hlk, h3, hek, h5⟩ := hK k (by omega)
          have hne_e : Nat.pair (st.mem 2 k) (Nat.pair lk (st.mem 4 k)) ≠
              Nat.pair u (Nat.pair l v) := by
            intro hp; rw [hp, hpos5] at h5; omega
          have hne_L : Nat.pair (st.mem 2 k) (Nat.pair lk (st.mem 4 k)) ≠
              Nat.pair lu (Nat.pair ll lv) := by
            intro hp; rw [hp, hL5] at h5; omega
          have hek_er : (st.mem 2 k, (Fintype.equivFin Sym).symm ⟨lk, hlk⟩, st.mem 4 k) ∈
              D.edges.erase e := by
            refine Finset.mem_erase.mpr ⟨?_, hek⟩
            intro heq
            simp only [e, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
            rcases heq with ⟨h1, h2, h3'⟩
            exact hne_e (by rw [h1, h2, h3'])
          refine ⟨lk, hlk, by simp [RAMState.setMem_eq, hkpos, h3],
            by simp [RAMState.setMem_eq, hkpos, hek_er, e],
            by simp [RAMState.setMem_eq, hkpos, hne_e, hne_L, h5]⟩
      · rintro u' l' v' ⟨hl', hmem'⟩
        have ⟨hne_e', hin'⟩ := Finset.mem_erase.mp hmem'
        have hne_pair_e : Nat.pair u' (Nat.pair l' v') ≠ Nat.pair u (Nat.pair l v) := by
          intro hp; rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at hp
          rcases hp with ⟨rfl, rfl, rfl⟩; exact hne_e' rfl
        obtain ⟨k, hk, h5, h2, h3, h4⟩ := hMem u' l' v' ⟨hl', hin'⟩
        have hne_pos : k ≠ pos := by
          intro hkp; subst hkp
          exact hne_pair_e (by rw [← h2, hpos2, ← h4, hpos4]; congr 1; congr 1; omega)
        by_cases hklast : k = last
        · subst hklast
          have hpair_eq : Nat.pair u' (Nat.pair l' v') = Nat.pair lu (Nat.pair ll lv) := by
            have : u' = lu := h2.symm
            have : l' = ll := by rw [hL3] at h3; omega
            have : v' = lv := h4.symm
            rw [‹u' = lu›, ‹l' = ll›, ‹v' = lv›]
          refine ⟨pos, by rw [hcard_er]; omega, by simp [RAMState.setMem_eq, hpair_eq, hL_ne_e],
            by simp [RAMState.setMem_eq, lu, h2], by simp [RAMState.setMem_eq, ← hL3, h3],
            by simp [RAMState.setMem_eq, lv, h4]⟩
        · have hne_pair_L : Nat.pair u' (Nat.pair l' v') ≠ Nat.pair lu (Nat.pair ll lv) := by
            intro hp; rw [hp, hL5] at h5; omega
          refine ⟨k, by rw [hcard_er]; omega,
            by simp [RAMState.setMem_eq, hne_pair_e, hne_pair_L, h5],
            by simp [RAMState.setMem_eq, hne_pos, h2],
            by simp [RAMState.setMem_eq, hne_pos, h3],
            by simp [RAMState.setMem_eq, hne_pos, h4]⟩
      · intro u' l' v' hnone
        by_cases hpe : Nat.pair u' (Nat.pair l' v') = Nat.pair u (Nat.pair l v)
        · simp [RAMState.setMem_eq, hpe]
        · have hne_L : Nat.pair u' (Nat.pair l' v') ≠ Nat.pair lu (Nat.pair ll lv) := by
            intro hp; rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at hp
            rcases hp with ⟨rfl, rfl, rfl⟩; exact hnone hll hLe_er
          have h0 := hNMem u' l' v' (fun hl' hin' ↦ by
            apply hnone hl'
            refine Finset.mem_erase.mpr ⟨?_, hin'⟩
            intro heq
            simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl, rfl⟩; exact hpe rfl)
          simp [RAMState.setMem_eq, hpe, hne_L, h0]
    · have hB_e : D.edges.card ≤ B :=
        (by omega : D.edges.card ≤ D.vList.length + D.edges.card).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      have hu_B : u ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
      have hl_B : l ≤ B := (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      have hv_B : v ≤ B := (le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      repeat'
        first
        | apply max_le
        | rw [RAMState.setReg_regs_self]
        | rw [RAMState.setReg_regs_ne _ (by decide)]
        | rw [RAMState.setMem_regs]
        | exact hpair_Z
        | exact hpair_lv_Z
        | exact hpairL_Z
        | exact hpairL_lv_Z
        | exact h1_Z
        | exact h5_Z
        | exact hle_Z _ (by omega)
  · have hpos_eq : pos = last := by omega
    simp only [show D.edges.card - 1 = last from rfl, hlt, not_true_eq_false, ↓reduceIte]
    refine ⟨?_, by omega, ?_⟩
    · simp only [DBUpdateOp.apply_delEdge, hl, ↓reduceDIte]
      refine ⟨by simp [hr0], by simp [hr3], by simp [hcard_er], by simpa using hHT,
        fun i hi ↦ by
          obtain ⟨h0, h1⟩ := hDLL i hi
          exact ⟨by simp [RAMState.setMem_eq, h0], by simp [RAMState.setMem_eq, h1]⟩, ?_, ?_, ?_⟩
      · intro k hk
        rw [hcard_er] at hk
        obtain ⟨lk, hlk, h3, hek, h5⟩ := hK k (by omega)
        have hne_e : Nat.pair (st.mem 2 k) (Nat.pair lk (st.mem 4 k)) ≠
            Nat.pair u (Nat.pair l v) := by
          intro hp; rw [hp, hpos5] at h5; omega
        have hek_er : (st.mem 2 k, (Fintype.equivFin Sym).symm ⟨lk, hlk⟩, st.mem 4 k) ∈
            D.edges.erase e := by
          refine Finset.mem_erase.mpr ⟨?_, hek⟩
          intro heq
          simp only [e, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
          rcases heq with ⟨h1, h2, h3'⟩; exact hne_e (by rw [h1, h2, h3'])
        exact ⟨lk, hlk, by simp [RAMState.setMem_eq, h3], hek_er,
          by simp [RAMState.setMem_eq, hne_e, h5]⟩
      · rintro u' l' v' ⟨hl', hmem'⟩
        have ⟨hne_e', hin'⟩ := Finset.mem_erase.mp hmem'
        have hne_pair_e : Nat.pair u' (Nat.pair l' v') ≠ Nat.pair u (Nat.pair l v) := by
          intro hp; rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at hp
          rcases hp with ⟨rfl, rfl, rfl⟩; exact hne_e' rfl
        obtain ⟨k, hk, h5, h2, h3, h4⟩ := hMem u' l' v' ⟨hl', hin'⟩
        have hne_last : k ≠ last := by
          intro hkl; rw [hkl, ← hpos_eq] at h2 h3 h4
          exact hne_pair_e (by rw [← h2, hpos2, ← h4, hpos4]; congr 1; congr 1; omega)
        exact ⟨k, by rw [hcard_er]; omega, by simp [RAMState.setMem_eq, hne_pair_e, h5],
          by simp [RAMState.setMem_eq, h2], by simp [RAMState.setMem_eq, h3],
          by simp [RAMState.setMem_eq, h4]⟩
      · intro u' l' v' hnone
        by_cases hpe : Nat.pair u' (Nat.pair l' v') = Nat.pair u (Nat.pair l v)
        · simp [RAMState.setMem_eq, hpe]
        · have h0 := hNMem u' l' v' (fun hl' hin' ↦ by
            apply hnone hl'; refine Finset.mem_erase.mpr ⟨?_, hin'⟩
            intro heq
            simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl, rfl⟩; exact hpe rfl)
          simp [RAMState.setMem_eq, hpe, h0]
    · have hB_e : D.edges.card ≤ B :=
        (by omega : D.edges.card ≤ D.vList.length + D.edges.card).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      have hu_B : u ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
      have hl_B : l ≤ B := (le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      have hv_B : v ≤ B := (le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      repeat'
        first
        | apply max_le
        | rw [RAMState.setReg_regs_self]
        | rw [RAMState.setReg_regs_ne _ (by decide)]
        | exact hpair_Z
        | exact hpair_lv_Z
        | exact h1_Z
        | exact h5_Z
        | exact hle_Z _ (by omega)

private theorem dynEnumUpdate_addVert_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u : ℕ) (hval : (DBUpdateOp.addVert u).Valid D)
    (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D st) :
    let (t, a1, a2, a3) := (DBUpdateOp.addVert u).encode
    let stIn := (((st.setReg 6 t).setReg 7 a1).setReg 8 a2).setReg 9 a3
    let (st', steps, maxW) := dynEnumUpdate.exec inp stIn
    DynStateInv ((DBUpdateOp.addVert u).apply D) st' ∧
    steps ≤ 45 ∧
    maxW ≤ (max (max (D.vList.length + D.edges.card) (DBUpdateOp.addVert u).maxArg)
      (max (Fintype.card Sym) (D.vList.foldr max 0)) + 3) ^ 4 := by
  rcases hinv with ⟨hr0, hr3, hr4, hHT, hDLL, hK, hMem, hNMem⟩
  set B := max (max (D.vList.length + D.edges.card) (DBUpdateOp.addVert u).maxArg)
    (max (Fintype.card Sym) (D.vList.foldr max 0))
  set Z := (B + 3) ^ 4
  have hV_le_B : ∀ x ∈ D.vList, x ≤ B := fun _ hx ↦ dynUpd_v_le_B D _ hx
  have hu_B : u ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hV_B : D.vList.length ≤ B :=
    (by omega : D.vList.length ≤ D.vList.length + D.edges.card).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hle_Z : ∀ x, x ≤ B + 2 → x ≤ Z := @dynUpd_hle_Z B
  have h1_Z : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  rw [DBUpdateOp.encode_addVert]; dsimp [-ne_eq, dynEnumUpdate_eq, RAMProg.exec_ite]
  simp only [dynEnumUpdate_reg6, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 6),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 10),
    RAMState.setReg_regs_ne _ (by decide : (2 : ℕ) ≠ 10),
    ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false,
    eq_false (by decide : (2 : ℕ) ≠ 0), eq_false (by decide : (2 : ℕ) ≠ 1), ↓reduceIte]
  have hnotV : u ∉ D.vList := hval
  by_cases hnil : D.vList = []
  · simp only [hnil, ↓reduceDIte] at hHT
    rw [hHT.2]
    simp only [not_true_eq_false, ↓reduceIte]
    refine ⟨?_, by omega, ?_⟩
    · rw [DBUpdateOp.apply_addVert, dite_eq_left_of_eq_true (eq_true hnotV)]
      simp only [hnil, List.nil_append]
      refine ⟨by simp [hr0], by simp [hr3, hnil], by simp [hr4], by simp, ?_,
        fun k hk ↦ by simpa [RAMState.setMem_eq] using hK k hk,
        fun u' l' v' h ↦ by simpa [RAMState.setMem_eq] using hMem u' l' v' h,
        fun u' l' v' h ↦ by simpa [RAMState.setMem_eq] using hNMem u' l' v' h⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp [RAMState.setMem_eq]
    · repeat'
        first
        | apply max_le
        | rw [RAMState.setReg_regs_self]
        | rw [RAMState.setReg_regs_ne _ (by decide)]
        | rw [RAMState.setMem_regs]
        | exact h1_Z
        | exact hle_Z _ (by omega)
  · simp only [hnil, ↓reduceDIte] at hHT
    set tail := D.vList.getLast hnil
    have htail_mem : tail ∈ D.vList := List.getLast_mem hnil
    have htail_B : tail ≤ B := hV_le_B tail htail_mem
    have htail_ne_u : tail ≠ u := fun h ↦ hnotV (h ▸ htail_mem)
    rw [hHT.2]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, ↓reduceIte,
      Nat.add_sub_cancel]
    refine ⟨?_, by omega, ?_⟩
    · rw [DBUpdateOp.apply_addVert, dite_eq_left_of_eq_true (eq_true hnotV)]
      have hne_app : D.vList ++ [u] ≠ [] := by simp
      refine ⟨by simp [hr0], by simp [hr3], by simp [hr4], ?_, ?_,
        fun k hk ↦ by simpa [RAMState.setMem_eq] using hK k hk,
        fun u' l' v' h ↦ by simpa [RAMState.setMem_eq] using hMem u' l' v' h,
        fun u' l' v' h ↦ by simpa [RAMState.setMem_eq] using hNMem u' l' v' h⟩
      · simp only [hne_app, ↓reduceDIte, List.head_append_of_ne_nil hnil,
        List.getLast_append_singleton]
        exact ⟨by simp [hHT.1], by simp⟩
      · intro i hi
        have hi_app : i < (D.vList ++ [u]).length := hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i < D.vList.length
        · rw [List.getElem_append_left hil]
          have hne_u : D.vList[i]'hil ≠ u := fun h ↦ hnotV (h ▸ List.getElem_mem hil)
          obtain ⟨h0, h1⟩ := hDLL i hil
          refine ⟨?_, ?_⟩
          · by_cases hi0 : i = 0
            · subst hi0
              simp [RAMState.setMem_eq, hne_u, h0]
            · simp only [hi0, ↓reduceDIte, List.getElem_append_left (by omega : i -
                1 < D.vList.length)]
              simp [RAMState.setMem_eq, hne_u, h0, hi0]
          · by_cases hlast : i + 1 < D.vList.length
            · have hne_t : D.vList[i]'hil ≠ tail := by
                have hlast_idx : tail = D.vList[D.vList.length - 1]'(by omega) :=
                  List.getLast_eq_getElem hnil
                rw [hlast_idx]
                intro heq
                have := (List.nodup_iff_injective_getElem.mp D.vList_nodup)
                  (a₁ := ⟨i, hil⟩) (a₂ := ⟨D.vList.length - 1, by omega⟩) heq
                have := congrArg Fin.val this; dsimp only at this; omega
              have hlt_app : i + 1 < (D.vList ++ [u]).length := by simp; omega
              simp only [hlt_app, ↓reduceDIte, List.getElem_append_left hlast]
              simp [RAMState.setMem_eq, hne_u, hne_t, h1, hlast]
            · have hi_eq : i = D.vList.length - 1 := by omega
              have heq_t : D.vList[i]'hil = tail := by
                dsimp only [tail]; rw [List.getLast_eq_getElem hnil]; congr 1
              have hlt_app : i + 1 < (D.vList ++ [u]).length := by simp; omega
              have hget_u : (D.vList ++ [u])[i + 1]'hlt_app = u := by
                rw [List.getElem_append_right (by omega)]
                simp [show i + 1 - D.vList.length = 0 by omega]
              simp only [hlt_app, ↓reduceDIte, hget_u]
              simp [RAMState.setMem_eq, heq_t, htail_ne_u]
        · have hi_eq : i = D.vList.length := by omega
          subst hi_eq
          have hget_u : (D.vList ++ [u])[D.vList.length]'hi_app = u := by
            rw [List.getElem_append_right le_rfl]; simp
          have hne0 : D.vList.length ≠ 0 := by
            intro h0; exact hnil (List.eq_nil_of_length_eq_zero h0)
          have hget_prev : (D.vList ++ [u])[D.vList.length - 1]'(by omega) = tail := by
            rw [List.getElem_append_left (by omega)]
            exact (List.getLast_eq_getElem hnil).symm
          have hnot_lt : ¬ D.vList.length + 1 < (D.vList ++ [u]).length := by simp
          simp only [hget_u, hne0, hnot_lt, ↓reduceDIte, hget_prev]
          simp [RAMState.setMem_eq, tail]
    · repeat'
        first
        | apply max_le
        | rw [RAMState.setReg_regs_ne _ (by decide)]
        | rw [RAMState.setMem_regs]
        | exact h1_Z
        | exact hle_Z _ (by omega)

private def dynDelVertBody : RAMProg := RAMProg.seqList
  [ .load 10 (.lit 0) (.reg 7), .load 11 (.lit 1) (.reg 7)
  , .ite (.reg 10) (.store (.lit 1) (.binOp .sub (.reg 10) (.lit 1)) (.reg 11))
      (.assign 1 (.reg 11))
  , .ite (.reg 11) (.store (.lit 0) (.binOp .sub (.reg 11) (.lit 1)) (.reg 10))
      (.assign 2 (.reg 10))
  , .store (.lit 0) (.reg 7) (.lit 0), .store (.lit 1) (.reg 7) (.lit 0)
  , .assign 3 (.binOp .sub (.reg 3) (.lit 1)) ]

private def dynDelVertTail : RAMProg := RAMProg.seqList
  [ .ite (.reg 11) (.store (.lit 0) (.binOp .sub (.reg 11) (.lit 1)) (.reg 10))
      (.assign 2 (.reg 10))
  , .store (.lit 0) (.reg 7) (.lit 0), .store (.lit 1) (.reg 7) (.lit 0)
  , .assign 3 (.binOp .sub (.reg 3) (.lit 1)) ]

private theorem dynDelVertBody_eq :
    dynDelVertBody = RAMProg.seq (.load 10 (.lit 0) (.reg 7))
      (RAMProg.seq (.load 11 (.lit 1) (.reg 7))
        (RAMProg.seq (.ite (.reg 10) (.store (.lit 1) (.binOp .sub (.reg 10) (.lit 1)) (.reg 11))
          (.assign 1 (.reg 11))) dynDelVertTail)) := rfl

private theorem dynDelVertTail_eval (inp : RAMInput) (s : RAMState) (u : ℕ)
    (hu : s.regs 7 = u) :
    let s1 := if s.regs 11 = 0 then s.setReg 2 (s.regs 10)
      else s.setMem 0 (s.regs 11 - 1) (s.regs 10)
    let res := dynDelVertTail.exec inp s
    res.1 = ((s1.setMem 0 u 0).setMem 1 u 0).setReg 3 (s.regs 3 - 1) ∧
    res.2.1 ≤ 20 ∧
    res.2.2 ≤ max 1 (max u (max (s.regs 10) (max (s.regs 11) (s.regs 3)))) := by
  by_cases hn : s.regs 11 = 0
  · simp only [dynDelVertTail, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton,
      RAMProg.exec_seq, RAMProg.exec_ite, RAMProg.exec_store, RAMProg.exec_assign,
      RAMExpr.eval_reg, RAMExpr.eval_lit, RAMExpr.eval_binOp, RAMExpr.ops_reg, RAMExpr.ops_lit,
      RAMExpr.ops_binOp, RAMExpr.maxVal_reg, RAMExpr.maxVal_lit, RAMExpr.maxVal_binOp,
      RAMBinOp.eval_def, RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 2),
      RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 2), RAMState.setMem_regs,
      hu, hn, ne_eq, not_true_eq_false, ↓reduceIte]
    refine ⟨trivial, by omega, ?_⟩
    repeat' first | apply max_le | omega
  · simp only [dynDelVertTail, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton,
      RAMProg.exec_seq, RAMProg.exec_ite, RAMProg.exec_store, RAMProg.exec_assign,
      RAMExpr.eval_reg, RAMExpr.eval_lit, RAMExpr.eval_binOp, RAMExpr.ops_reg, RAMExpr.ops_lit,
      RAMExpr.ops_binOp, RAMExpr.maxVal_reg, RAMExpr.maxVal_lit, RAMExpr.maxVal_binOp,
      RAMBinOp.eval_def, RAMState.setMem_regs, hu, hn, ne_eq, not_false_eq_true, ↓reduceIte]
    refine ⟨trivial, by omega, ?_⟩
    repeat' first | apply max_le | omega

private theorem dynDelVertBody_def :
    dynDelVertBody = RAMProg.seqList
      [ .load 10 (.lit 0) (.reg 7), .load 11 (.lit 1) (.reg 7)
      , .ite (.reg 10) (.store (.lit 1) (.binOp .sub (.reg 10) (.lit 1)) (.reg 11))
          (.assign 1 (.reg 11))
      , .ite (.reg 11) (.store (.lit 0) (.binOp .sub (.reg 11) (.lit 1)) (.reg 10))
          (.assign 2 (.reg 10))
      , .store (.lit 0) (.reg 7) (.lit 0), .store (.lit 1) (.reg 7) (.lit 0)
      , .assign 3 (.binOp .sub (.reg 3) (.lit 1)) ] := rfl

private theorem dynDelVertBody_eval (inp : RAMInput) (st : RAMState) (u : ℕ) :
    let stIn := (((st.setReg 6 3).setReg 7 u).setReg 8 0).setReg 9 0
    let p := st.mem 0 u
    let n := st.mem 1 u
    let st1 := (stIn.setReg 10 p).setReg 11 n
    let st2 := if p = 0 then st1.setReg 1 n else st1.setMem 1 (p - 1) n
    let st3 := if n = 0 then st2.setReg 2 p else st2.setMem 0 (n - 1) p
    let st' := ((st3.setMem 0 u 0).setMem 1 u 0).setReg 3 (st.regs 3 - 1)
    let res := dynDelVertBody.exec inp stIn
    res.1 = st' ∧ res.2.1 ≤ 39 ∧
    res.2.2 ≤ max 1 (max u (max p (max n (st.regs 3)))) := by
  dsimp only
  rw [dynDelVertBody_eq]
  rw [RAMProg.exec_seq, RAMProg.exec_load]; dsimp only
  rw [RAMProg.exec_seq, RAMProg.exec_load]; dsimp only
  rw [RAMProg.exec_seq, RAMProg.exec_ite]; dsimp only
  simp only [RAMExpr.eval_lit, RAMExpr.eval_reg, RAMExpr.ops_lit, RAMExpr.ops_reg,
    RAMExpr.maxVal_lit, RAMExpr.maxVal_reg, RAMState.setReg_mem, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 10),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 8)]
  set stIn := (((st.setReg 6 3).setReg 7 u).setReg 8 0).setReg 9 0
  set st1 := (stIn.setReg 10 (st.mem 0 u)).setReg 11 (st.mem 1 u)
  have h10 : st1.regs 10 = st.mem 0 u := by simp [st1]
  have h11 : st1.regs 11 = st.mem 1 u := by simp [st1]
  have h7 : st1.regs 7 = u := by simp [st1, stIn]
  have h3 : st1.regs 3 = st.regs 3 := by simp [st1, stIn]
  by_cases hp : st.mem 0 u = 0
  · rw [ite_eq_right (by simp [h10, hp])]
    simp only [RAMProg.exec_assign, RAMExpr.eval_reg, RAMExpr.ops_reg, RAMExpr.maxVal_reg, h11]
    have ht := dynDelVertTail_eval inp (st1.setReg 1 (st.mem 1 u)) u (by simp [h7])
    have ht10 : (st1.setReg 1 (st.mem 1 u)).regs 10 = st.mem 0 u := by simp [h10]
    have ht11 : (st1.setReg 1 (st.mem 1 u)).regs 11 = st.mem 1 u := by simp [h11]
    have ht3 : (st1.setReg 1 (st.mem 1 u)).regs 3 = st.regs 3 := by simp [h3]
    dsimp only at ht
    rw [ht10, ht11, ht3] at ht
    have hts := ht.2.1; have htm := ht.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [ht.1]; simp only [hp, ↓reduceIte]
    · simp only [← Nat.add_assoc]
      exact (Nat.add_le_add_left hts _).trans (by omega)
    · repeat' first | exact htm | apply max_le | omega
  · rw [ite_eq_left (by simp [h10, hp])]
    simp only [RAMProg.exec_store, RAMExpr.eval_lit, RAMExpr.eval_binOp, RAMExpr.eval_reg,
      RAMExpr.ops_lit, RAMExpr.ops_binOp, RAMExpr.ops_reg, RAMExpr.maxVal_lit,
      RAMExpr.maxVal_binOp, RAMExpr.maxVal_reg, RAMBinOp.eval_def, h10, h11]
    have ht := dynDelVertTail_eval inp (st1.setMem 1 (st.mem 0 u - 1) (st.mem 1 u)) u
      (by simp [h7, RAMState.setMem_regs])
    dsimp only at ht
    simp only [RAMState.setMem_regs, h10, h11, h3] at ht
    have hts := ht.2.1; have htm := ht.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [ht.1]; simp only [hp, ↓reduceIte]
    · simp only [← Nat.add_assoc]
      exact (Nat.add_le_add_left hts _).trans (by omega)
    · repeat' first | exact htm | apply max_le | omega

private theorem dynEnumUpdate_delVert_eval (inp : RAMInput) (st : RAMState) (u : ℕ) :
    let (t, a1, a2, a3) := (DBUpdateOp.delVert u).encode
    let stIn := (((st.setReg 6 t).setReg 7 a1).setReg 8 a2).setReg 9 a3
    let p := st.mem 0 u
    let n := st.mem 1 u
    let st1 := (stIn.setReg 10 p).setReg 11 n
    let st2 := if p = 0 then st1.setReg 1 n else st1.setMem 1 (p - 1) n
    let st3 := if n = 0 then st2.setReg 2 p else st2.setMem 0 (n - 1) p
    let st' := ((st3.setMem 0 u 0).setMem 1 u 0).setReg 3 (st.regs 3 - 1)
    let res := dynEnumUpdate.exec inp stIn
    res.1 = st' ∧ res.2.1 ≤ 45 ∧
    res.2.2 ≤ max 3 (max u (max p (max n (st.regs 3)))) := by
  rw [DBUpdateOp.encode_delVert]
  dsimp only
  rw [dynEnumUpdate_eq]
  simp only [RAMProg.exec_ite, RAMExpr.eval_binOp, RAMExpr.eval_reg, RAMExpr.eval_lit,
    RAMExpr.ops_binOp, RAMExpr.ops_reg, RAMExpr.ops_lit, RAMExpr.maxVal_binOp,
    RAMExpr.maxVal_reg, RAMExpr.maxVal_lit, RAMBinOp.eval_def, RAMState.setReg_regs_self,
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 9),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 8),
    RAMState.setReg_regs_ne _ (by decide : (6 : ℕ) ≠ 7),
    eq_false (by decide : (3 : ℕ) ≠ 0), eq_false (by decide : (3 : ℕ) ≠ 1),
    eq_false (by decide : (3 : ℕ) ≠ 2), ne_eq, not_true_eq_false, ↓reduceIte]
  rw [← dynDelVertBody_def]
  obtain ⟨h1, h2, h3⟩ := dynDelVertBody_eval inp st u
  refine ⟨h1, ?_, ?_⟩
  · simp only [← Nat.add_assoc]
    exact (Nat.add_le_add_left h2 _).trans (by omega)
  · repeat' first
      | exact h3.trans (by repeat' first | apply max_le | omega)
      | apply max_le
      | omega


private abbrev DynDelVertGoal {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u : ℕ) (inp : RAMInput) (st : RAMState) : Prop :=
  let (t, a1, a2, a3) := (DBUpdateOp.delVert u).encode
  let stIn := (((st.setReg 6 t).setReg 7 a1).setReg 8 a2).setReg 9 a3
  let (st', steps, maxW) := dynEnumUpdate.exec inp stIn
  DynStateInv ((DBUpdateOp.delVert u).apply D) st' ∧
  steps ≤ 45 ∧
  maxW ≤ (max (max (D.vList.length + D.edges.card) (DBUpdateOp.delVert u).maxArg)
    (max (Fintype.card Sym) (D.vList.foldr max 0)) + 3) ^ 4

private theorem dynDelVert_reduce {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u : ℕ) (hval : (DBUpdateOp.delVert u).Valid D)
    (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D st)
    (hp_Z : st.mem 0 u ≤ (max (max (D.vList.length + D.edges.card) (DBUpdateOp.delVert u).maxArg)
      (max (Fintype.card Sym) (D.vList.foldr max 0)) + 3) ^ 4)
    (hn_Z : st.mem 1 u ≤ (max (max (D.vList.length + D.edges.card) (DBUpdateOp.delVert u).maxArg)
      (max (Fintype.card Sym) (D.vList.foldr max 0)) + 3) ^ 4)
    (hres : let stIn := (((st.setReg 6 3).setReg 7 u).setReg 8 0).setReg 9 0
      let p := st.mem 0 u
      let n := st.mem 1 u
      let st1 := (stIn.setReg 10 p).setReg 11 n
      let st2 := if p = 0 then st1.setReg 1 n else st1.setMem 1 (p - 1) n
      let st3 := if n = 0 then st2.setReg 2 p else st2.setMem 0 (n - 1) p
      DynStateInv ((DBUpdateOp.delVert u).apply D)
        (((st3.setMem 0 u 0).setMem 1 u 0).setReg 3 (st.regs 3 - 1))) :
    DynDelVertGoal D u inp st := by
  obtain ⟨hu_B, hV_B, _, hle_Z, _, _, _, _⟩ := dynDelVert_setup D u hval hinv
  have hr3 : st.regs 3 = D.vList.length := hinv.2.1
  obtain ⟨hst', hsteps, hmaxW⟩ := dynEnumUpdate_delVert_eval inp st u
  dsimp only [DynDelVertGoal]
  rw [DBUpdateOp.encode_delVert]; dsimp only
  rw [hst']
  refine ⟨hres, hsteps, hmaxW.trans ?_⟩
  refine max_le ((by omega : 3 ≤ _ + 3).trans (Nat.le_self_pow (by decide) _))
    (max_le (hle_Z _ (by omega)) (max_le hp_Z (max_le hn_Z (hle_Z _ (by omega)))))

private theorem dynDelVert_reduce_ne {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u : ℕ) (hval : (DBUpdateOp.delVert u).Valid D)
    (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D st)
    (hp_Z : st.mem 0 u ≤ (max (max (D.vList.length + D.edges.card) (DBUpdateOp.delVert u).maxArg)
      (max (Fintype.card Sym) (D.vList.foldr max 0)) + 3) ^ 4)
    (hn_Z : st.mem 1 u ≤ (max (max (D.vList.length + D.edges.card) (DBUpdateOp.delVert u).maxArg)
      (max (Fintype.card Sym) (D.vList.foldr max 0)) + 3) ^ 4)
    (hlen_er : (D.vList.erase u).length = D.vList.length - 1) (her_ne : D.vList.erase u ≠ [])
    (hHT_res : let stIn := (((st.setReg 6 3).setReg 7 u).setReg 8 0).setReg 9 0
      let p := st.mem 0 u; let n := st.mem 1 u
      let st1 := (stIn.setReg 10 p).setReg 11 n
      let st2 := if p = 0 then st1.setReg 1 n else st1.setMem 1 (p - 1) n
      let st3 := if n = 0 then st2.setReg 2 p else st2.setMem 0 (n - 1) p
      let st' := ((st3.setMem 0 u 0).setMem 1 u 0).setReg 3 (st.regs 3 - 1)
      st'.regs 1 = (D.vList.erase u).head her_ne + 1 ∧
      st'.regs 2 = (D.vList.erase u).getLast her_ne + 1)
    (hDLL_res : let stIn := (((st.setReg 6 3).setReg 7 u).setReg 8 0).setReg 9 0
      let p := st.mem 0 u; let n := st.mem 1 u
      let st1 := (stIn.setReg 10 p).setReg 11 n
      let st2 := if p = 0 then st1.setReg 1 n else st1.setMem 1 (p - 1) n
      let st3 := if n = 0 then st2.setReg 2 p else st2.setMem 0 (n - 1) p
      let st' := ((st3.setMem 0 u 0).setMem 1 u 0).setReg 3 (st.regs 3 - 1)
      ∀ i (hi : i < (D.vList.erase u).length),
        st'.mem 0 ((D.vList.erase u)[i]'hi) =
          (if i = 0 then 0 else (D.vList.erase u)[i - 1]'(by omega) + 1) ∧
        st'.mem 1 ((D.vList.erase u)[i]'hi) =
          (if h' : i + 1 < (D.vList.erase u).length then
            (D.vList.erase u)[i + 1]'h' + 1 else 0)) :
    DynDelVertGoal D u inp st := by
  refine dynDelVert_reduce D u hval inp st hinv hp_Z hn_Z ?_
  rcases hinv with ⟨hr0, hr3, hr4, _, _, hK, hMem, hNMem⟩
  rw [DBUpdateOp.apply_delVert, dite_eq_left_of_eq_true (eq_true hval.2)]
  refine ⟨by split_ifs <;> simp [hr0], by split_ifs <;> simp [hr3, hlen_er],
    by split_ifs <;> simp [hr4], ?_, hDLL_res,
    fun k hk ↦ by split_ifs <;> simpa [RAMState.setMem_eq] using hK k hk,
    fun u' l' v' h ↦ by split_ifs <;> simpa [RAMState.setMem_eq] using hMem u' l' v' h,
    fun u' l' v' h ↦ by split_ifs <;> simpa [RAMState.setMem_eq] using hNMem u' l' v' h⟩
  simp only [her_ne, ↓reduceDIte]
  exact hHT_res

private theorem dynEnumUpdate_delVert_c1 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u : ℕ) (hval : (DBUpdateOp.delVert u).Valid D)
    (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D st)
    (hp0 : st.mem 0 u = 0) (hn0 : st.mem 1 u = 0) : DynDelVertGoal D u inp st := by
  obtain ⟨_, _, _, _, _, hidx_lt, _, hPN⟩ := dynDelVert_setup D u hval hinv
  have ⟨hr0, hr3, hr4, _, _, hK, hMem, hNMem⟩ := hinv
  have ⟨huV, hisol⟩ := hval
  obtain ⟨hPu, hNu⟩ := hPN hidx_lt; set idx := D.vList.idxOf u
  have hidx0 : idx = 0 := by
    by_contra h; rw [hPu] at hp0; simp [show D.vList.idxOf u ≠ 0 from h] at hp0
  have hlen1 : D.vList.length = 1 := by
    by_contra h; rw [hNu] at hn0
    have hlt : idx + 1 < D.vList.length := by omega
    simp [hlt] at hn0
  have hlen_er : (D.vList.erase u).length = D.vList.length - 1 := List.length_erase_of_mem huV
  have her_nil : D.vList.erase u = [] := List.eq_nil_of_length_eq_zero (by omega)
  refine dynDelVert_reduce D u hval inp st hinv
    (by rw [hp0]; exact Nat.zero_le _) (by rw [hn0]; exact Nat.zero_le _) ?_
  dsimp only; simp only [hp0, hn0, ↓reduceIte]
  rw [DBUpdateOp.apply_delVert, dite_eq_left_of_eq_true (eq_true hisol)]
  simp only [her_nil]
  refine ⟨by simp [hr0], by simp [hr3, hlen1], by simp [hr4], by simp,
    fun i hi ↦ by simp at hi,
    fun k hk ↦ by simpa [RAMState.setMem_eq] using hK k hk,
    fun u' l' v' h ↦ by simpa [RAMState.setMem_eq] using hMem u' l' v' h,
    fun u' l' v' h ↦ by simpa [RAMState.setMem_eq] using hNMem u' l' v' h⟩

private theorem dynEnumUpdate_delVert_c2 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u : ℕ) (hval : (DBUpdateOp.delVert u).Valid D)
    (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D st)
    (hp0 : st.mem 0 u = 0) (hn0 : st.mem 1 u ≠ 0) : DynDelVertGoal D u inp st := by
  obtain ⟨_, _, _, hle_Z, hV_le_B, hidx_lt, hgf, hPN⟩ := dynDelVert_setup D u hval hinv
  have huV := hval.1; have hHT := hinv.2.2.2.1; have hDLL := hinv.2.2.2.2.1
  set idx := D.vList.idxOf u; have hget_idx : D.vList[idx]'hidx_lt = u := hgf hidx_lt
  obtain ⟨hPu, hNu⟩ := hPN hidx_lt; simp only [show D.vList.idxOf u = idx from rfl] at hPu hNu
  have hidx0 : idx = 0 := by by_contra h; rw [hPu] at hp0; simp [h] at hp0
  have hlt_next : idx + 1 < D.vList.length := by
    by_contra h; rw [hNu] at hn0; simp [h] at hn0
  have hn_eq : st.mem 1 u = D.vList[1]'(by omega) + 1 := by
    rw [hNu]; simp [hidx0, show 1 < D.vList.length by omega]
  have hn_Z := hle_Z (st.mem 1 u) (by
    have := hV_le_B _ (List.getElem_mem (by omega : 1 < D.vList.length)); omega)
  have hnodup_get := @dynUpd_nodup_get _ D
  have hlen_er : (D.vList.erase u).length = D.vList.length - 1 := List.length_erase_of_mem huV
  have hget_er : ∀ (i : ℕ) (hi : i < (D.vList.erase u).length),
      (D.vList.erase u)[i]'hi = D.vList[i + 1]'(by omega) := by
    intro i hi
    have hsplit : D.vList = u :: D.vList.drop 1 := by
      rw [← hget_idx]; simp only [hidx0]
      have hd : D.vList.drop 0 = D.vList[0]'(by omega) :: D.vList.drop 1 :=
        List.cons_getElem_drop_succ.symm
      rwa [List.drop_zero] at hd
    have hnot_head : (D.vList.erase u) = D.vList.drop 1 := by
      conv_lhs => rw [hsplit, List.erase_cons_head]
    rw [List.getElem_of_eq hnot_head]; simp
  have hne_nil : D.vList ≠ [] := List.ne_nil_of_mem huV
  simp only [hne_nil, ↓reduceDIte] at hHT
  have her_ne : D.vList.erase u ≠ [] := by
    intro h; have := congrArg List.length h; simp [hlen_er] at this; omega
  have hhead_er : (D.vList.erase u).head her_ne = D.vList[1]'(by omega) := by
    rw [List.head_eq_getElem_zero, hget_er 0 (by omega)]
  have hlast_er : (D.vList.erase u).getLast her_ne = D.vList.getLast hne_nil := by
    rw [List.getLast_eq_getElem her_ne, List.getLast_eq_getElem hne_nil, hget_er _ (by omega)]
    congr 1; omega
  refine dynDelVert_reduce_ne D u hval inp st hinv
    (by rw [hp0]; exact Nat.zero_le _) hn_Z hlen_er her_ne
    (by rw [hhead_er, hlast_er]; dsimp only; simp [hp0, hn_eq, hHT.2]) ?_
  dsimp only; simp only [hp0, hn0, ↓reduceIte]
  intro i hi
  have hgi : (D.vList.erase u)[i]'hi = D.vList[i + 1]'(by omega) := hget_er i hi
  have hne_u : D.vList[i + 1]'(by omega) ≠ u := by
    intro heq; have := hnodup_get (by omega) hidx_lt (heq.trans hget_idx.symm); omega
  obtain ⟨h0, h1⟩ := hDLL (i + 1) (by omega)
  rw [hgi]
  refine ⟨?_, ?_⟩
  · by_cases hi0 : i = 0
    · subst hi0
      have : st.mem 1 u - 1 = D.vList[1]'(by omega) := by omega
      simp [RAMState.setMem_eq, hne_u, this]
    · have hne_n : D.vList[i + 1]'(by omega) ≠ st.mem 1 u - 1 := by
        have : st.mem 1 u - 1 = D.vList[1]'(by omega) := by omega
        rw [this]; intro heq
        have := hnodup_get (by omega) (by omega : 1 < D.vList.length) heq; omega
      have hgp : (D.vList.erase u)[i - 1]'(by omega) = D.vList[i]'(by omega) := by
        rw [hget_er (i - 1) (by omega)]; congr 1; omega
      simp only [hi0, hgp]
      simp [RAMState.setMem_eq, hne_u, hne_n, h0]
  · by_cases hlast : i + 1 < (D.vList.erase u).length
    · have hlast' : i + 1 + 1 < D.vList.length := by omega
      have hgn : (D.vList.erase u)[i + 1]'hlast = D.vList[i + 2]'(by omega) :=
        hget_er (i + 1) hlast
      simp only [hlast, ↓reduceDIte, hgn]
      simp [RAMState.setMem_eq, hne_u, h1, hlast']
    · have hlast' : ¬ i + 1 + 1 < D.vList.length := by omega
      simp only [hlast, ↓reduceDIte]
      simp [RAMState.setMem_eq, hne_u, h1, hlast']

private theorem dynEnumUpdate_delVert_c3 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u : ℕ) (hval : (DBUpdateOp.delVert u).Valid D)
    (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D st)
    (hp0 : st.mem 0 u ≠ 0) (hn0 : st.mem 1 u = 0) : DynDelVertGoal D u inp st := by
  obtain ⟨_, _, _, hle_Z, hV_le_B, hidx_lt, hgf, hPN⟩ := dynDelVert_setup D u hval hinv
  have huV := hval.1; have hHT := hinv.2.2.2.1; have hDLL := hinv.2.2.2.2.1
  set idx := D.vList.idxOf u; have hget_idx : D.vList[idx]'hidx_lt = u := hgf hidx_lt
  obtain ⟨hPu, hNu⟩ := hPN hidx_lt; simp only [show D.vList.idxOf u = idx from rfl] at hPu hNu
  have hidx_pos : 0 < idx := by
    by_contra h; rw [hPu] at hp0; simp [show idx = 0 by omega] at hp0
  have hidx_last : idx + 1 = D.vList.length := by
    by_contra h; rw [hNu] at hn0
    have hlt : idx + 1 < D.vList.length := by omega
    simp [hlt] at hn0
  have hp_eq : st.mem 0 u = D.vList[idx - 1]'(by omega) + 1 := by
    rw [hPu]; simp [show idx ≠ 0 by omega]
  have hp_Z := hle_Z (st.mem 0 u) (by
    have := hV_le_B _ (List.getElem_mem (by omega : idx - 1 < D.vList.length)); omega)
  have hnodup_get := @dynUpd_nodup_get _ D
  have hlen_er : (D.vList.erase u).length = D.vList.length - 1 := List.length_erase_of_mem huV
  have hget_er : ∀ (i : ℕ) (hi : i < (D.vList.erase u).length),
      (D.vList.erase u)[i]'hi = D.vList[i]'(by omega) := by
    intro i hi
    have her : D.vList.erase u = D.vList.take idx := by
      have hsplit : D.vList = D.vList.take idx ++ [u] := by
        have hdrop : D.vList.drop idx = [u] := by
          rw [← hget_idx, List.drop_eq_getElem_cons hidx_lt]
          simp [show D.vList.drop (idx + 1) = [] from List.drop_of_length_le (by omega)]
        rw [← hdrop, List.take_append_drop]
      have hnot_take : u ∉ D.vList.take idx := by
        intro hmem; obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
        rw [List.length_take] at hj; rw [List.getElem_take] at hgj
        have := hnodup_get (by omega) hidx_lt (hgj.trans hget_idx.symm); omega
      conv_lhs => rw [hsplit]
      rw [List.erase_append_right _ hnot_take, List.erase_cons_head]; simp
    rw [List.getElem_of_eq her, List.getElem_take]
  have hne_nil : D.vList ≠ [] := List.ne_nil_of_mem huV
  simp only [hne_nil, ↓reduceDIte] at hHT
  have her_ne : D.vList.erase u ≠ [] := by
    intro h; have := congrArg List.length h; simp [hlen_er] at this; omega
  have hhead_er : (D.vList.erase u).head her_ne = D.vList.head hne_nil := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, hget_er 0 (by omega)]
  have hlast_er : (D.vList.erase u).getLast her_ne = D.vList[idx - 1]'(by omega) := by
    rw [List.getLast_eq_getElem her_ne, hget_er _ (by omega)]; congr 1; omega
  refine dynDelVert_reduce_ne D u hval inp st hinv
    hp_Z (by rw [hn0]; exact Nat.zero_le _) hlen_er her_ne
    (by rw [hhead_er, hlast_er]; dsimp only; simp [hn0, hHT.1, hp_eq]) ?_
  dsimp only; simp only [hp0, hn0, ↓reduceIte]
  intro i hi
  have hgi : (D.vList.erase u)[i]'hi = D.vList[i]'(by omega) := hget_er i hi
  have hne_u : D.vList[i]'(by omega) ≠ u := by
    intro heq; have := hnodup_get (by omega) hidx_lt (heq.trans hget_idx.symm); omega
  obtain ⟨h0, h1⟩ := hDLL i (by omega)
  rw [hgi]
  refine ⟨?_, ?_⟩
  · by_cases hi0 : i = 0
    · subst hi0; simp [RAMState.setMem_eq, hne_u, h0]
    · have hgp : (D.vList.erase u)[i - 1]'(by omega) = D.vList[i - 1]'(by omega) :=
        hget_er (i - 1) (by omega)
      simp only [hi0, hgp]
      simp [RAMState.setMem_eq, hne_u, h0, hi0]
  · by_cases hlast : i + 1 < (D.vList.erase u).length
    · have hne_p : D.vList[i]'(by omega) ≠ st.mem 0 u - 1 := by
        have : st.mem 0 u - 1 = D.vList[idx - 1]'(by omega) := by omega
        rw [this]; intro heq
        have := hnodup_get (by omega) (by omega) heq; omega
      have hgn : (D.vList.erase u)[i + 1]'hlast = D.vList[i + 1]'(by omega) :=
        hget_er (i + 1) hlast
      have hlt' : i + 1 < D.vList.length := by omega
      simp only [hlast, ↓reduceDIte, hgn]
      simp [RAMState.setMem_eq, hne_u, hne_p, h1, hlt']
    · have heq_p : D.vList[i]'(by omega) = st.mem 0 u - 1 := by
        have : st.mem 0 u - 1 = D.vList[idx - 1]'(by omega) := by omega
        rw [this]; congr 1; omega
      simp only [hlast, ↓reduceDIte]
      simp [RAMState.setMem_eq, heq_p]

private theorem dynEnumUpdate_delVert_c4 {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (u : ℕ) (hval : (DBUpdateOp.delVert u).Valid D)
    (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D st)
    (hp0 : st.mem 0 u ≠ 0) (hn0 : st.mem 1 u ≠ 0) : DynDelVertGoal D u inp st := by
  obtain ⟨_, _, _, hle_Z, hV_le_B, hidx_lt, hgf, hPN⟩ := dynDelVert_setup D u hval hinv
  have huV := hval.1; have hHT := hinv.2.2.2.1; have hDLL := hinv.2.2.2.2.1
  set idx := D.vList.idxOf u; have hget_idx : D.vList[idx]'hidx_lt = u := hgf hidx_lt
  obtain ⟨hPu, hNu⟩ := hPN hidx_lt; simp only [show D.vList.idxOf u = idx from rfl] at hPu hNu
  have hidx_pos : 0 < idx := by
    by_contra h; rw [hPu] at hp0; simp [show idx = 0 by omega] at hp0
  have hlt_next : idx + 1 < D.vList.length := by
    by_contra h; rw [hNu] at hn0; simp [h] at hn0
  have hp_eq : st.mem 0 u = D.vList[idx - 1]'(by omega) + 1 := by
    rw [hPu]; simp [show idx ≠ 0 by omega]
  have hn_eq : st.mem 1 u = D.vList[idx + 1]'hlt_next + 1 := by
    rw [hNu]; simp [hlt_next]
  have hp_Z := hle_Z (st.mem 0 u) (by
    have := hV_le_B _ (List.getElem_mem (by omega : idx - 1 < D.vList.length)); omega)
  have hn_Z := hle_Z (st.mem 1 u) (by have := hV_le_B _ (List.getElem_mem hlt_next); omega)
  have hnodup_get := @dynUpd_nodup_get _ D
  have hlen_er : (D.vList.erase u).length = D.vList.length - 1 := List.length_erase_of_mem huV
  have her_eq : D.vList.erase u = D.vList.take idx ++ D.vList.drop (idx + 1) := by
    have hsplit : D.vList = D.vList.take idx ++ u :: D.vList.drop (idx + 1) := by
      rw [← hget_idx, List.cons_getElem_drop_succ, List.take_append_drop]
    have hnot_take : u ∉ D.vList.take idx := by
      intro hmem; obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hmem
      rw [List.length_take] at hj; rw [List.getElem_take] at hgj
      have := hnodup_get (by omega : j < D.vList.length) hidx_lt (hgj.trans hget_idx.symm); omega
    conv_lhs => rw [hsplit]
    rw [List.erase_append_right _ hnot_take, List.erase_cons_head]
  have hget_er : ∀ (i : ℕ) (hi : i < (D.vList.erase u).length),
      (D.vList.erase u)[i]'hi =
        if hlt : i < idx then D.vList[i]'(by omega) else D.vList[i + 1]'(by omega) := by
    intro i hi
    have htk_len : (D.vList.take idx).length = idx := List.length_take_of_le (by omega)
    by_cases hlt : i < idx
    · simp only [hlt, ↓reduceDIte]
      have h1 : (D.vList.erase u)[i]'hi = (D.vList.take idx ++ D.vList.drop (idx + 1))[i]'(by
          rw [← her_eq]; exact hi) := by simp [her_eq]
      rw [h1, List.getElem_append_left (by omega), List.getElem_take]
    · simp only [hlt, ↓reduceDIte]
      have h1 : (D.vList.erase u)[i]'hi = (D.vList.take idx ++ D.vList.drop (idx + 1))[i]'(by
          rw [← her_eq]; exact hi) := by simp [her_eq]
      simp only [h1, List.getElem_append_right (by omega : (D.vList.take idx).length ≤ i),
        List.getElem_drop, htk_len]
      congr 1; omega
  have hne_nil : D.vList ≠ [] := List.ne_nil_of_mem huV
  simp only [hne_nil, ↓reduceDIte] at hHT
  have her_ne : D.vList.erase u ≠ [] := by
    intro h; have := congrArg List.length h; simp [hlen_er] at this; omega
  have hhead_er : (D.vList.erase u).head her_ne = D.vList.head hne_nil := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, hget_er 0 (by omega)]
    simp [hidx_pos]
  have hlast_er : (D.vList.erase u).getLast her_ne = D.vList.getLast hne_nil := by
    rw [List.getLast_eq_getElem her_ne, List.getLast_eq_getElem hne_nil, hget_er _ (by omega)]
    have : ¬ (D.vList.erase u).length - 1 < idx := by omega
    simp only [this, ↓reduceDIte]; congr 1; omega
  refine dynDelVert_reduce_ne D u hval inp st hinv
    hp_Z hn_Z hlen_er her_ne
    (by rw [hhead_er, hlast_er]; dsimp only; simp [hp0, hn0, hHT.1, hHT.2]) ?_
  dsimp only; simp only [hp0, hn0, ↓reduceIte]
  intro i hi
  have hp_sub : st.mem 0 u - 1 = D.vList[idx - 1]'(by omega) := by omega
  have hn_sub : st.mem 1 u - 1 = D.vList[idx + 1]'hlt_next := by omega
  by_cases hilt : i < idx
  · have hgi : (D.vList.erase u)[i]'hi = D.vList[i]'(by omega) := by
      rw [hget_er i hi]; simp [hilt]
    have hne_u : D.vList[i]'(by omega) ≠ u := by
      intro heq; have := hnodup_get (by omega) hidx_lt (heq.trans hget_idx.symm); omega
    have hne_n : D.vList[i]'(by omega) ≠ st.mem 1 u - 1 := by
      rw [hn_sub]; intro heq; have := hnodup_get (by omega) hlt_next heq; omega
    obtain ⟨h0, h1⟩ := hDLL i (by omega)
    rw [hgi]
    refine ⟨?_, ?_⟩
    · by_cases hi0 : i = 0
      · subst hi0; simp [RAMState.setMem_eq, hne_u, hne_n, h0]
      · have hgp : (D.vList.erase u)[i - 1]'(by omega) = D.vList[i - 1]'(by omega) := by
          rw [hget_er (i - 1) (by omega)]; simp [show i - 1 < idx by omega]
        simp only [hi0, hgp]
        simp [RAMState.setMem_eq, hne_u, hne_n, h0, hi0]
    · have hlast : i + 1 < (D.vList.erase u).length := by omega
      by_cases hi_prev : i + 1 = idx
      · have heq_p : D.vList[i]'(by omega) = st.mem 0 u - 1 := by
          rw [hp_sub]; congr 1; omega
        have hgn : (D.vList.erase u)[i + 1]'hlast = D.vList[idx + 1]'hlt_next := by
          rw [hget_er (i + 1) hlast]; simp [hi_prev]
        simp only [hlast, ↓reduceDIte, hgn]
        simp [RAMState.setMem_eq, heq_p, show st.mem 0 u - 1 ≠ u from heq_p ▸ hne_u,
          show st.mem 1 u = D.vList[idx + 1]'hlt_next + 1 from hn_eq]
      · have hne_p : D.vList[i]'(by omega) ≠ st.mem 0 u - 1 := by
          rw [hp_sub]; intro heq; have := hnodup_get (by omega) (by omega) heq; omega
        have hgn : (D.vList.erase u)[i + 1]'hlast = D.vList[i + 1]'(by omega) := by
          rw [hget_er (i + 1) hlast]; simp [show i + 1 < idx by omega]
        have hlt' : i + 1 < D.vList.length := by omega
        simp only [hlast, ↓reduceDIte, hgn]
        simp [RAMState.setMem_eq, hne_u, hne_p, h1, hlt']
  · have hgi : (D.vList.erase u)[i]'hi = D.vList[i + 1]'(by omega) := by
      rw [hget_er i hi]; simp [hilt]
    have hne_u : D.vList[i + 1]'(by omega) ≠ u := by
      intro heq; have := hnodup_get (by omega) hidx_lt (heq.trans hget_idx.symm); omega
    have hne_p : D.vList[i + 1]'(by omega) ≠ st.mem 0 u - 1 := by
      rw [hp_sub]; intro heq; have := hnodup_get (by omega) (by omega) heq; omega
    obtain ⟨h0, h1⟩ := hDLL (i + 1) (by omega)
    rw [hgi]
    refine ⟨?_, ?_⟩
    · have hi0 : i ≠ 0 := by omega
      by_cases hi_eq : i = idx
      · subst hi_eq
        have heq_n : D.vList[idx + 1]'(by omega) = st.mem 1 u - 1 := hn_sub.symm
        have hgp : (D.vList.erase u)[idx - 1]'(by omega) = D.vList[idx - 1]'(by omega) := by
          rw [hget_er (idx - 1) (by omega)]; simp [show idx - 1 < idx by omega]
        simp only [hi0, hgp]
        simp [RAMState.setMem_eq, heq_n, show st.mem 1 u - 1 ≠ u from heq_n ▸ hne_u,
          show st.mem 0 u = D.vList[idx - 1]'(by omega) + 1 from hp_eq]
      · have hne_n : D.vList[i + 1]'(by omega) ≠ st.mem 1 u - 1 := by
          rw [hn_sub]; intro heq; have := hnodup_get (by omega) hlt_next heq; omega
        have hgp : (D.vList.erase u)[i - 1]'(by omega) = D.vList[i]'(by omega) := by
          rw [hget_er (i - 1) (by omega)]
          simp [show ¬ i - 1 < idx by omega, show i - 1 + 1 = i by omega]
        simp only [hi0, hgp]
        simp [RAMState.setMem_eq, hne_u, hne_n, h0]
    · by_cases hlast : i + 1 < (D.vList.erase u).length
      · have hlast' : i + 1 + 1 < D.vList.length := by omega
        have hgn : (D.vList.erase u)[i + 1]'hlast = D.vList[i + 2]'(by omega) := by
          rw [hget_er (i + 1) hlast]; simp [show ¬ i + 1 < idx by omega]
        simp only [hlast, ↓reduceDIte, hgn]
        simp [RAMState.setMem_eq, hne_u, hne_p, h1, hlast']
      · have hlast' : ¬ i + 1 + 1 < D.vList.length := by omega
        simp only [hlast, ↓reduceDIte]
        simp [RAMState.setMem_eq, hne_u, hne_p, h1, hlast']

/-- Exact `O(1)` worst-case specification of `dynEnumUpdate`: preserves `DynStateInv` in `≤ 45`
steps and touches only registers `1..4, 6..15` and banks `0..5`. -/
theorem dynEnumUpdate_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : DynGraphDB Sym) (op : DBUpdateOp) (hval : op.Valid D)
    (inp : RAMInput) (st : RAMState) (hinv : DynStateInv D st) :
    let (t, a1, a2, a3) := op.encode
    let stIn := (((st.setReg 6 t).setReg 7 a1).setReg 8 a2).setReg 9 a3
    let (st', steps, maxW) := dynEnumUpdate.exec inp stIn
    DynStateInv (op.apply D) st' ∧
    steps ≤ 45 ∧
    maxW ≤ (max (max (D.vList.length + D.edges.card) op.maxArg)
      (max (Fintype.card Sym) (D.vList.foldr max 0)) + 3) ^ 4 := by
  cases op with
  | addEdge u l v => exact dynEnumUpdate_addEdge_spec D u l v hval inp st hinv
  | delEdge u l v => exact dynEnumUpdate_delEdge_spec D u l v hval inp st hinv
  | addVert u => exact dynEnumUpdate_addVert_spec D u hval inp st hinv
  | delVert u =>
    by_cases hp0 : st.mem 0 u = 0 <;> by_cases hn0 : st.mem 1 u = 0
    · exact dynEnumUpdate_delVert_c1 D u hval inp st hinv hp0 hn0
    · exact dynEnumUpdate_delVert_c2 D u hval inp st hinv hp0 hn0
    · exact dynEnumUpdate_delVert_c3 D u hval inp st hinv hp0 hn0
    · exact dynEnumUpdate_delVert_c4 D u hval inp st hinv hp0 hn0

end

end Papers.arxiv_2101_01945
