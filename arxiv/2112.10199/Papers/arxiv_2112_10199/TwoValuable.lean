module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.Defs
public import Papers.arxiv_2112_10199.BlossomDefs
public import Papers.arxiv_2112_10199.TwoValuablePreprocess
public import Papers.arxiv_2112_10199.TwoValuableGraph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_10199.Blossom

/-!
# Strongly Polynomial Algorithm for 2-Valuable Instances (Section 4, Theorem 5)

Proves **Repaired Lemma 10** (`twoValuable_matching_weight`), **Repaired Lemma 11**
(`twoValuable_alg_correctness`), and **Theorem 5** (`theorem_two_valuable`, `thm:2valuable`,
`main.tex:460-462`) for 2-valuable instances with arbitrary monotone valuations and asymmetric
entitlements via Edmonds' strongly polynomial maximum-weight matching algorithm.

## Main definitions

* `Papers.arxiv_2112_10199.matchingOfAlloc`: matching in `H` induced by a positive-NW extension.
* `Papers.arxiv_2112_10199.decodeMatchingPartial`: decoding a matching in `H` to a partial
  bundle allocation extending `ps.cur`.
* `Papers.arxiv_2112_10199.twoValuableSolve`: strongly polynomial exact MNW algorithm.

## Main results

* `Papers.arxiv_2112_10199.twoValuable_matching_weight`: Repaired Lemma 10
  (`lem:matching-weight`).
* `Papers.arxiv_2112_10199.twoValuable_alg_correctness`: Repaired Lemma 11
  (`lem:alg-correctness`).
* `Papers.arxiv_2112_10199.theorem_two_valuable`: **Theorem 5 (`thm:2valuable`)**.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-- Construct the matching in `H` corresponding to a positive-NW allocation `y` extending `ps`
(Lemma 10, `main.tex:477`). -/
@[expose] noncomputable def matchingOfAlloc {n m : ℕ} (E : Fin n → Finset (Fin m))
    (ps : PreState n m) (y : BundleAllocation n m) :
    Fin (n + m) → Option (Fin (n + m)) :=
  fun u =>
    if hu : u.val < n then
      let i : Fin n := ⟨u.val, hu⟩
      if i ∈ ps.remN then
        match (activeGoods E ps i).filter fun j => decide (j ∈ y.bundle i) with
        | [j] => some (goodV j)
        | _ => none
      else none
    else
      let j : Fin m := ⟨u.val - n, by omega⟩
      match (List.finRange n).find? fun i => decide (i ∈ ps.remN ∧ j ∈ E i ∩ ps.remM ∧
          j ∈ y.bundle i) with
      | some i =>
        match (activeGoods E ps i).filter fun g => decide (g ∈ y.bundle i) with
        | [g] => if g = j then some (agentV i) else none
        | [g₁, g₂] =>
          if g₁ = j then some (goodV g₂) else if g₂ = j then some (goodV g₁) else none
        | _ => none
      | none => none

private theorem matchingOfAlloc_agentV {n m : ℕ} (E : Fin n → Finset (Fin m))
    (ps : PreState n m) (y : BundleAllocation n m) (i : Fin n) (hiN : i ∈ ps.remN) :
    matchingOfAlloc E ps y (agentV i) =
      match (activeGoods E ps i).filter fun j => decide (j ∈ y.bundle i) with
      | [j] => some (goodV j)
      | _ => none := by
  unfold matchingOfAlloc
  have hlt : (agentV (m := m) i).val < n := agentV_lt i
  rw [dite_eq_left hlt]
  have hid : (⟨(agentV (m := m) i).val, hlt⟩ : Fin n) = i := Fin.ext (agentV_val (m := m) i)
  rw [hid, ite_eq_left hiN]
  cases (activeGoods E ps i).filter (fun j => decide (j ∈ y.bundle i)) with
  | nil => rfl
  | cons _ r => cases r <;> rfl

/-- **Repaired Lemma 10 (`lem:matching-weight`, `main.tex:479`)**:
Every complete allocation `y` extending a reduced state `ps` with `0 < NW(y)` induces a valid
matching `M` in the repaired graph `H` whose exact weight equals
`|N \ N'| * C + ∑_{i ∈ R_N} η_i * log(v_i(y_i)) - ∑_{i ∈ N'} η_i * log(v_i(cur_i))`. -/
theorem twoValuable_matching_weight {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    {ps : PreState n m} (hinv : PreInv I E ps) (hred : Reduced I E ps)
    {y : BundleAllocation n m} (hy : Extends E ps y) (hypos : 0 < I.nashWelfare y) :
    let H := twoValuableGraph I E hEval ps hred
    let M := matchingOfAlloc E ps y
    let nPrime := ps.remN.filter fun i => propBool2 (0 < I.val.val i (ps.cur i))
    let nZero := ps.remN.filter fun i => propBool2 (I.val.val i (ps.cur i) = 0)
    IsMatching M ∧
    matchingWeight H M =
      (nZero.card : ℝ) * twoValuableConstC I E +
      (∑ i ∈ ps.remN, I.η i * Real.log (I.val.val i (y.bundle i))) -
      (∑ i ∈ nPrime, I.η i * Real.log (I.val.val i (ps.cur i))) := by
  set H := twoValuableGraph I E hEval ps hred
  set M := matchingOfAlloc E ps y
  set nPrime := ps.remN.filter fun i => propBool2 (0 < I.val.val i (ps.cur i))
  set nZero := ps.remN.filter fun i => propBool2 (I.val.val i (ps.cur i) = 0)
  obtain ⟨_, hall_pos⟩ := (I.nashWelfare_pos_iff y).mp hypos
  -- Unique owner of good `j` in `y` when `j ∈ y.bundle i`.
  have hfind_owner : ∀ i ∈ ps.remN, ∀ j ∈ E i ∩ ps.remM, j ∈ y.bundle i →
      (List.finRange n).find? (fun k => decide (k ∈ ps.remN ∧ j ∈ E k ∩ ps.remM ∧
        j ∈ y.bundle k)) = some i := by
    intro i hiN j hj hjy
    cases hf : (List.finRange n).find? (fun k => decide (k ∈ ps.remN ∧ j ∈ E k ∩ ps.remM ∧
        j ∈ y.bundle k)) with
    | none =>
      exfalso
      exact List.find?_eq_none.mp hf i (List.mem_finRange i) (decide_eq_true ⟨hiN, hj, hjy⟩)
    | some k =>
      have hp := List.find?_some hf
      obtain ⟨_, _, hky⟩ := of_decide_eq_true hp
      have hEq : k = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (y.pairwiseDisjoint hne) hky hjy
      rw [hEq]
  -- Prove `IsMatching M`.
  have hm : IsMatching M := by
    intro u v huv
    unfold M matchingOfAlloc at huv
    by_cases hu : u.val < n
    · rw [dite_eq_left hu] at huv
      set i : Fin n := ⟨u.val, hu⟩
      by_cases hiN : i ∈ ps.remN
      · rw [ite_eq_left hiN] at huv
        cases hfilt : (activeGoods E ps i).filter (fun j => decide (j ∈ y.bundle i)) with
        | nil => rw [hfilt] at huv; cases huv
        | cons j rest =>
          cases rest with
          | cons _ _ => rw [hfilt] at huv; cases huv
          | nil =>
            rw [hfilt] at huv
            have hv_eq : v = goodV j := (Option.some.inj huv).symm
            subst hv_eq
            have hj_m : j ∈ E i ∩ ps.remM ∧ j ∈ y.bundle i := by
              have hm1 : j ∈ (activeGoods E ps i).filter fun j => decide (j ∈ y.bundle i) := by
                rw [hfilt]; exact List.mem_singleton_self j
              rw [List.mem_filter, mem_activeGoods_iff, decide_eq_true_eq] at hm1
              exact hm1
            refine ⟨fun hEq => by
              have := congrArg Fin.val hEq; simp only [goodV_val] at this; omega, ?_⟩
            unfold M matchingOfAlloc
            have hge : ¬ ((goodV (n := n) j).val < n) := not_goodV_lt j
            rw [dite_eq_right hge]
            have hj_id : (⟨(goodV (n := n) j).val - n, by simp only [goodV_val]; omega⟩ : Fin m) =
                j := Fin.ext (by simp only [goodV_val]; omega)
            simp only [hj_id, hfind_owner i hiN j hj_m.1 hj_m.2, hfilt, ↓reduceIte]
            exact congrArg some (Fin.ext rfl)
      · rw [ite_eq_right hiN] at huv; cases huv
    · rw [dite_eq_right hu] at huv; dsimp only at huv
      set j : Fin m := ⟨u.val - n, by omega⟩
      have hu_eq : u = goodV j := Fin.ext (by simp only [goodV_val, j]; omega)
      cases hf : (List.finRange n).find? (fun k => decide (k ∈ ps.remN ∧ j ∈ E k ∩ ps.remM ∧
          j ∈ y.bundle k)) with
      | none => rw [hf] at huv; cases huv
      | some i =>
        rw [hf] at huv; dsimp only at huv
        have hp := List.find?_some hf
        obtain ⟨hiN, hjE, hjy⟩ := of_decide_eq_true hp
        cases hfilt : (activeGoods E ps i).filter (fun g => decide (g ∈ y.bundle i)) with
        | nil => rw [hfilt] at huv; cases huv
        | cons g₁ rest =>
          cases rest with
          | nil =>
            rw [hfilt] at huv; dsimp only at huv
            by_cases hg1 : g₁ = j
            · subst hg1; rw [ite_eq_left rfl] at huv
              have hv_eq : v = agentV i := (Option.some.inj huv).symm
              subst hv_eq
              refine ⟨fun hEq => by
                have := congrArg Fin.val hEq; simp only [agentV_val] at this; omega, ?_⟩
              dsimp only [M]; rw [matchingOfAlloc_agentV E ps y i hiN, hfilt]
              exact congrArg some hu_eq.symm
            · rw [ite_eq_right hg1] at huv; cases huv
          | cons g₂ rest2 =>
            cases rest2 with
            | cons _ _ => rw [hfilt] at huv; cases huv
            | nil =>
              rw [hfilt] at huv; dsimp only at huv
              have hnd : ([g₁, g₂] : List (Fin m)).Nodup :=
                hfilt ▸ (activeGoods_nodup E ps i).filter _
              have hg_ne : g₁ ≠ g₂ := by
                rw [List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
              have hg1_m : g₁ ∈ E i ∩ ps.remM ∧ g₁ ∈ y.bundle i := by
                have hm1 : g₁ ∈ (activeGoods E ps i).filter fun g => decide (g ∈ y.bundle i) := by
                  rw [hfilt]; exact List.mem_cons_self
                rw [List.mem_filter, mem_activeGoods_iff, decide_eq_true_eq] at hm1; exact hm1
              have hg2_m : g₂ ∈ E i ∩ ps.remM ∧ g₂ ∈ y.bundle i := by
                have hm1 : g₂ ∈ (activeGoods E ps i).filter fun g => decide (g ∈ y.bundle i) := by
                  rw [hfilt]; exact List.mem_cons_of_mem _ (List.mem_singleton_self g₂)
                rw [List.mem_filter, mem_activeGoods_iff, decide_eq_true_eq] at hm1; exact hm1
              by_cases h1 : g₁ = j
              · subst h1; rw [ite_eq_left rfl] at huv
                have hv_eq : v = goodV g₂ := (Option.some.inj huv).symm
                subst hv_eq
                refine ⟨fun hEq => hg_ne (goodV_inj (hu_eq.symm.trans hEq)), ?_⟩
                unfold M matchingOfAlloc
                have hge : ¬ ((goodV (n := n) g₂).val < n) := not_goodV_lt g₂
                rw [dite_eq_right hge]
                have hid :
                    (⟨(goodV (n := n) g₂).val - n, by simp only [goodV_val]; omega⟩ : Fin m) =
                      g₂ := Fin.ext (by simp only [goodV_val]; omega)
                simp only [hid, hfind_owner i hiN g₂ hg2_m.1 hg2_m.2, hfilt,
                  ite_eq_right hg_ne, ↓reduceIte]
                exact congrArg some hu_eq.symm
              · rw [ite_eq_right h1] at huv
                by_cases h2 : g₂ = j
                · subst h2; rw [ite_eq_left rfl] at huv
                  have hv_eq : v = goodV g₁ := (Option.some.inj huv).symm
                  subst hv_eq
                  refine ⟨fun hEq => hg_ne.symm (goodV_inj (hu_eq.symm.trans hEq)), ?_⟩
                  unfold M matchingOfAlloc
                  have hge : ¬ ((goodV (n := n) g₁).val < n) := not_goodV_lt g₁
                  rw [dite_eq_right hge]
                  have hid :
                      (⟨(goodV (n := n) g₁).val - n, by simp only [goodV_val]; omega⟩ : Fin m) =
                      g₁ := Fin.ext (by simp only [goodV_val]; omega)
                  simp only [hid, hfind_owner i hiN g₁ hg1_m.1 hg1_m.2, hfilt, ↓reduceIte]
                  exact congrArg some hu_eq.symm
                · rw [ite_eq_right h2] at huv; cases huv
  refine ⟨hm, ?_⟩
  rw [matchingWeight_eq_sum_agentMatchWeight hEval hred hm]
  -- Evaluate `agentMatchWeight` for each `i ∈ ps.remN`!
  have hper : ∀ i ∈ ps.remN,
      agentMatchWeight I E ps M i =
        (if I.val.val i (ps.cur i) = 0 then twoValuableConstC I E else 0) +
        I.η i * Real.log (I.val.val i (y.bundle i)) -
        (if 0 < I.val.val i (ps.cur i) then I.η i * Real.log (I.val.val i (ps.cur i)) else 0) := by
    intro i hiN
    by_cases hvpos : 0 < I.val.val i (ps.cur i)
    · have hlen1 : (activeGoods E ps i).length = 1 := by
        rw [activeGoods_length]; exact hred.deg_pos_val i hiN hvpos
      obtain ⟨j₀, hj0_eq⟩ := List.length_eq_one_iff.mp hlen1
      have hinter : E i ∩ ps.remM = {j₀} := by
        ext g; rw [← mem_activeGoods_iff, hj0_eq, List.mem_singleton, Finset.mem_singleton]
      have hj0_in : j₀ ∈ E i ∩ ps.remM := hinter ▸ Finset.mem_singleton_self j₀
      have hne0 : I.val.val i (ps.cur i) ≠ 0 := hvpos.ne'
      rw [agentMatchWeight_singleton I E ps M hj0_eq]
      rw [ite_eq_right hne0, ite_eq_left hvpos, zero_add]
      by_cases hj0_y : j₀ ∈ y.bundle i
      · have hfilt : (activeGoods E ps i).filter (fun j => decide (j ∈ y.bundle i)) = [j₀] := by
          rw [hj0_eq]; simp [hj0_y]
        have hM_i : M (agentV i) = some (goodV j₀) := by
          dsimp only [M]; rw [matchingOfAlloc_agentV E ps y i hiN, hfilt]
        have hy_eq : y.bundle i ∩ E i = insert j₀ (ps.cur i) := by
          apply le_antisymm
          · intro g hg
            rcases Finset.mem_union.mp (hy.2.2 i hg) with hc | hr
            · exact Finset.mem_insert_of_mem hc
            · rw [hinter, Finset.mem_singleton] at hr; subst hr; exact Finset.mem_insert_self _ _
          · exact Finset.insert_subset
              (Finset.mem_inter.mpr ⟨hj0_y, (Finset.mem_inter.mp hj0_in).1⟩)
              (Finset.subset_inter (hy.2.1 i) (hinv.cur_sub_E i))
        rw [ite_eq_left hM_i, agEdgeWeight_of_pos hiN hj0_in hvpos, hEval i (y.bundle i), hy_eq]
        have hv1 : 0 < I.val.val i (insert j₀ (ps.cur i)) :=
          lt_of_lt_of_le hvpos (I.val.mono i (Finset.subset_insert j₀ _))
        rw [Real.log_div hv1.ne' hvpos.ne', mul_sub]
      · have hfilt : (activeGoods E ps i).filter (fun j => decide (j ∈ y.bundle i)) = [] := by
          rw [hj0_eq]; simp [hj0_y]
        have hM_i : M (agentV i) = none := by
          dsimp only [M]; rw [matchingOfAlloc_agentV E ps y i hiN, hfilt]
        have hy_eq : y.bundle i ∩ E i = ps.cur i := by
          apply le_antisymm
          · intro g hg
            rcases Finset.mem_union.mp (hy.2.2 i hg) with hc | hr
            · exact hc
            · rw [hinter, Finset.mem_singleton] at hr; subst hr
              exact absurd (Finset.mem_inter.mp hg).1 hj0_y
          · exact Finset.subset_inter (hy.2.1 i) (hinv.cur_sub_E i)
        rw [ite_eq_right (by rw [hM_i]; simp), hEval i (y.bundle i), hy_eq, sub_self]
    · have hv0 : I.val.val i (ps.cur i) = 0 := le_antisymm (not_lt.mp hvpos) (I.val_nonneg i _)
      have hlen2 : (activeGoods E ps i).length = 2 := by
        rw [activeGoods_length]; exact hred.deg_zero_val i hiN hv0
      obtain ⟨j₁, j₂, hj_eq⟩ := List.length_eq_two.mp hlen2
      have hj_ne : j₁ ≠ j₂ := by
        have hnd := activeGoods_nodup E ps i
        rw [hj_eq, List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
      have hinter : E i ∩ ps.remM = {j₁, j₂} := by
        ext g; rw [← mem_activeGoods_iff, hj_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
          Finset.mem_singleton]
      have hj1_in : j₁ ∈ E i ∩ ps.remM := hinter ▸ Finset.mem_insert_self j₁ {j₂}
      have hj2_in : j₂ ∈ E i ∩ ps.remM :=
        hinter ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
      rw [agentMatchWeight_pair I E ps M hj_eq]
      rw [ite_eq_left hv0, ite_eq_right hvpos, sub_zero]
      by_cases h1y : j₁ ∈ y.bundle i <;> by_cases h2y : j₂ ∈ y.bundle i
      · -- Both `j₁, j₂ ∈ y.bundle i`: `M` matches `(goodV j₁, goodV j₂)`!
        have hfilt : (activeGoods E ps i).filter (fun g => decide (g ∈ y.bundle i)) = [j₁, j₂] := by
          rw [hj_eq]; simp [h1y, h2y]
        have hM_a : M (agentV i) = none := by
          dsimp only [M]; rw [matchingOfAlloc_agentV E ps y i hiN, hfilt]
        have hM_g1 : M (goodV j₁) = some (goodV j₂) := by
          unfold M matchingOfAlloc
          have hge : ¬ ((goodV (n := n) j₁).val < n) := not_goodV_lt j₁
          rw [dite_eq_right hge]
          have hid : (⟨(goodV (n := n) j₁).val - n, by simp only [goodV_val]; omega⟩ : Fin m) =
              j₁ := Fin.ext (by simp only [goodV_val]; omega)
          simp only [hid, hfind_owner i hiN j₁ hj1_in h1y, hfilt, ↓reduceIte]
        have hy_eq : y.bundle i ∩ E i = insert j₁ (insert j₂ (ps.cur i)) := by
          apply le_antisymm
          · intro g hg
            rcases Finset.mem_union.mp (hy.2.2 i hg) with hc | hr
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
            · rw [hinter, Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.insert_subset
              (Finset.mem_inter.mpr ⟨h1y, (Finset.mem_inter.mp hj1_in).1⟩)
              (Finset.insert_subset (Finset.mem_inter.mpr ⟨h2y, (Finset.mem_inter.mp hj2_in).1⟩)
                (Finset.subset_inter (hy.2.1 i) (hinv.cur_sub_E i)))
        have hpos_v : 0 < I.val.val i (insert j₁ (insert j₂ (ps.cur i))) := by
          rw [← hy_eq, ← hEval i]; exact hall_pos i
        have hown : pairOwner I E ps j₁ j₂ = some i :=
          (pairOwner_eq_some_iff hred).mpr ⟨hiN, hv0, hinter, hj_ne⟩
        rw [ite_eq_right (by rw [hM_a]; simp), ite_eq_right (by rw [hM_a]; simp),
          ite_eq_left hM_g1, ggEdgeWeight_of_owner_pos hown hpos_v, hEval i (y.bundle i), hy_eq]
      · -- Only `j₁ ∈ y.bundle i`: `M` matches `(agentV i, goodV j₁)`!
        have hfilt : (activeGoods E ps i).filter (fun g => decide (g ∈ y.bundle i)) = [j₁] := by
          rw [hj_eq]; simp [h1y, h2y]
        have hM_a : M (agentV i) = some (goodV j₁) := by
          dsimp only [M]; rw [matchingOfAlloc_agentV E ps y i hiN, hfilt]
        have hy_eq : y.bundle i ∩ E i = insert j₁ (ps.cur i) := by
          apply le_antisymm
          · intro g hg
            rcases Finset.mem_union.mp (hy.2.2 i hg) with hc | hr
            · exact Finset.mem_insert_of_mem hc
            · rw [hinter, Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact absurd (Finset.mem_inter.mp hg).1 h2y
          · exact Finset.insert_subset
              (Finset.mem_inter.mpr ⟨h1y, (Finset.mem_inter.mp hj1_in).1⟩)
              (Finset.subset_inter (hy.2.1 i) (hinv.cur_sub_E i))
        have hpos_v : 0 < I.val.val i (insert j₁ (ps.cur i)) := by
          rw [← hy_eq, ← hEval i]; exact hall_pos i
        rw [ite_eq_left hM_a, agEdgeWeight_of_zero_pos hiN hj1_in hvpos hpos_v,
          hEval i (y.bundle i), hy_eq]
      · -- Only `j₂ ∈ y.bundle i`: `M` matches `(agentV i, goodV j₂)`!
        have hfilt : (activeGoods E ps i).filter (fun g => decide (g ∈ y.bundle i)) = [j₂] := by
          rw [hj_eq]; simp [h1y, h2y]
        have hM_a : M (agentV i) = some (goodV j₂) := by
          dsimp only [M]; rw [matchingOfAlloc_agentV E ps y i hiN, hfilt]
        have hne_g : goodV (n := n) j₂ ≠ goodV j₁ := fun hEq => hj_ne (goodV_inj hEq).symm
        have hy_eq : y.bundle i ∩ E i = insert j₂ (ps.cur i) := by
          apply le_antisymm
          · intro g hg
            rcases Finset.mem_union.mp (hy.2.2 i hg) with hc | hr
            · exact Finset.mem_insert_of_mem hc
            · rw [hinter, Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl
              · exact absurd (Finset.mem_inter.mp hg).1 h1y
              · exact Finset.mem_insert_self _ _
          · exact Finset.insert_subset
              (Finset.mem_inter.mpr ⟨h2y, (Finset.mem_inter.mp hj2_in).1⟩)
              (Finset.subset_inter (hy.2.1 i) (hinv.cur_sub_E i))
        have hpos_v : 0 < I.val.val i (insert j₂ (ps.cur i)) := by
          rw [← hy_eq, ← hEval i]; exact hall_pos i
        rw [ite_eq_right (by rw [hM_a]; simp [hne_g]), ite_eq_left hM_a,
          agEdgeWeight_of_zero_pos hiN hj2_in hvpos hpos_v, hEval i (y.bundle i), hy_eq]
      · -- Neither `j₁` nor `j₂` in `y.bundle i`: impossible since `v_i(y_i) > 0`!
        exfalso
        have hsub : y.bundle i ∩ E i ⊆ ps.cur i := by
          intro g hg
          rcases Finset.mem_union.mp (hy.2.2 i hg) with hc | hr
          · exact hc
          · rw [hinter, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl
            · exact absurd (Finset.mem_inter.mp hg).1 h1y
            · exact absurd (Finset.mem_inter.mp hg).1 h2y
        have h0 : I.val.val i (y.bundle i) ≤ 0 := by
          rw [hEval i]; exact (I.val.mono i hsub).trans hv0.le
        linarith [hall_pos i]
  rw [Finset.sum_congr rfl hper, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_z : ∑ i ∈ ps.remN,
      (if I.val.val i (ps.cur i) = 0 then twoValuableConstC I E else 0) =
      (nZero.card : ℝ) * twoValuableConstC I E := by
    have h1 : ∑ i ∈ ps.remN,
        (if I.val.val i (ps.cur i) = 0 then twoValuableConstC I E else 0) =
        ∑ i ∈ nZero, twoValuableConstC I E := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : I.val.val i (ps.cur i) = 0
      · rw [ite_eq_left h, ite_eq_left (propBool2_eq_true.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (propBool2_eq_true.not.mpr h)]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hsum_p : ∑ i ∈ ps.remN,
      (if 0 < I.val.val i (ps.cur i) then I.η i * Real.log (I.val.val i (ps.cur i)) else 0) =
      ∑ i ∈ nPrime, I.η i * Real.log (I.val.val i (ps.cur i)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 < I.val.val i (ps.cur i)
    · rw [ite_eq_left h, ite_eq_left (propBool2_eq_true.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (propBool2_eq_true.not.mpr h)]
  rw [hsum_z, hsum_p]

/-- Decode the extra goods assigned to agent `i` by a valid matching `mate` on `H` (ignoring
zero-weight edges so zero-utility edges never pollute bundles). -/
private noncomputable def decodedExtra {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (ps : PreState n m)
    (mate : Fin (n + m) → Option (Fin (n + m))) (i : Fin n) : Finset (Fin m) :=
  if i ∈ ps.remN then
    match activeGoods E ps i with
    | [j] =>
      if mate (agentV i) = some (goodV j) then {j} else ∅
    | [j₁, j₂] =>
      if mate (agentV i) = some (goodV j₁) ∧
          propBool2 (0 < I.val.val i (insert j₁ (ps.cur i))) then
        {j₁}
      else if mate (agentV i) = some (goodV j₂) ∧
          propBool2 (0 < I.val.val i (insert j₂ (ps.cur i))) then
        {j₂}
      else if mate (goodV j₁) = some (goodV j₂) ∧
          propBool2 (0 < I.val.val i (insert j₁ (insert j₂ (ps.cur i)))) then
        {j₁, j₂}
      else ∅
    | _ => ∅
  else ∅

/-- Decode a valid matching `mate` on `H` into a partial `BundleAllocation` extending `ps.cur`. -/
noncomputable def decodeMatchingPartial {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (ps : PreState n m) (hinv : PreInv I E ps) (hred : Reduced I E ps)
    {mate : Fin (n + m) → Option (Fin (n + m))} (hm : IsMatching mate) :
    BundleAllocation n m where
  bundle i := ps.cur i ∪ decodedExtra I E ps mate i
  pairwiseDisjoint a b hab := by
    dsimp only
    -- First show `decodedExtra ... k ⊆ ps.remM`, and every `g ∈ decodedExtra ... k` satisfies
    -- either `mate (goodV g) = some (agentV k)` or `mate (goodV g) = some (goodV g')` with
    -- `pairOwner g g' = some k`.
    have hex_sub_M : ∀ k, decodedExtra I E ps mate k ⊆ ps.remM := by
      intro k g hg
      unfold decodedExtra at hg
      by_cases hk : k ∈ ps.remN
      · rw [ite_eq_left hk] at hg
        cases hag : activeGoods E ps k with
        | nil => rw [hag] at hg; cases hg
        | cons j₁ rest =>
          cases rest with
          | nil =>
            rw [hag] at hg; dsimp only at hg; split_ifs at hg
            · rw [Finset.mem_singleton] at hg; subst hg
              exact (Finset.mem_inter.mp (mem_activeGoods_iff.mp
                (hag ▸ List.mem_singleton_self g))).2
            · cases hg
          | cons j₂ rest2 =>
            cases rest2 with
            | cons _ _ => rw [hag] at hg; cases hg
            | nil =>
              rw [hag] at hg; dsimp only at hg; split_ifs at hg
              · rw [Finset.mem_singleton] at hg; subst hg
                exact (Finset.mem_inter.mp (mem_activeGoods_iff.mp (hag ▸ List.mem_cons_self))).2
              · rw [Finset.mem_singleton] at hg; subst hg
                exact (Finset.mem_inter.mp (mem_activeGoods_iff.mp
                  (hag ▸ List.mem_cons_of_mem _ (List.mem_singleton_self g)))).2
              · rw [Finset.mem_insert, Finset.mem_singleton] at hg
                rcases hg with rfl | rfl
                · exact (Finset.mem_inter.mp (mem_activeGoods_iff.mp (hag ▸ List.mem_cons_self))).2
                · exact (Finset.mem_inter.mp (mem_activeGoods_iff.mp
                    (hag ▸ List.mem_cons_of_mem _ (List.mem_singleton_self g)))).2
              · cases hg
      · rw [ite_eq_right hk] at hg; cases hg
    have hex_owner : ∀ k g, g ∈ decodedExtra I E ps mate k →
        mate (goodV g) = some (agentV k) ∨
        ∃ g', mate (goodV g) = some (goodV g') ∧ pairOwner I E ps g g' = some k := by
      intro k g hg
      unfold decodedExtra at hg
      by_cases hk : k ∈ ps.remN
      · rw [ite_eq_left hk] at hg
        cases hag : activeGoods E ps k with
        | nil => rw [hag] at hg; cases hg
        | cons j₁ rest =>
          cases rest with
          | nil =>
            rw [hag] at hg; dsimp only at hg; split_ifs at hg with h1
            · rw [Finset.mem_singleton] at hg; subst hg
              exact Or.inl (hm _ _ h1).2
            · cases hg
          | cons j₂ rest2 =>
            cases rest2 with
            | cons _ _ => rw [hag] at hg; cases hg
            | nil =>
              have hj_ne : j₁ ≠ j₂ := by
                have hnd := activeGoods_nodup E ps k
                rw [hag, List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
              have hinter : E k ∩ ps.remM = {j₁, j₂} := by
                ext x; rw [← mem_activeGoods_iff, hag]
                simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
                  Finset.mem_singleton]
              have hv0 : I.val.val k (ps.cur k) = 0 := by
                by_contra hne0
                have hpos : 0 < I.val.val k (ps.cur k) :=
                  lt_of_le_of_ne (I.val_nonneg k _) (Ne.symm hne0)
                have h1 := hred.deg_pos_val k hk hpos
                rw [← activeGoods_length, hag] at h1; simp at h1
              rw [hag] at hg; dsimp only at hg; split_ifs at hg with h1 h2 h3
              · rw [Finset.mem_singleton] at hg; subst hg; exact Or.inl (hm _ _ h1.1).2
              · rw [Finset.mem_singleton] at hg; subst hg; exact Or.inl (hm _ _ h2.1).2
              · rw [Finset.mem_insert, Finset.mem_singleton] at hg
                rcases hg with rfl | rfl
                · exact Or.inr ⟨j₂, h3.1,
                    (pairOwner_eq_some_iff hred).mpr ⟨hk, hv0, hinter, hj_ne⟩⟩
                · exact Or.inr ⟨j₁, (hm _ _ h3.1).2,
                    (pairOwner_eq_some_iff hred).mpr
                      ⟨hk, hv0, by rw [hinter, Finset.pair_comm], hj_ne.symm⟩⟩
              · cases hg
      · rw [ite_eq_right hk] at hg; cases hg
    have hex_disj : Disjoint (decodedExtra I E ps mate a) (decodedExtra I E ps mate b) := by
      rw [Finset.disjoint_left]
      intro g hga hgb
      rcases hex_owner a g hga with ha1 | ⟨ga', ha1, ha2⟩ <;>
        rcases hex_owner b g hgb with hb1 | ⟨gb', hb1, hb2⟩
      · exact hab (agentV_inj (Option.some.inj (ha1.symm.trans hb1)))
      · exact agentV_ne_goodV a gb' (Option.some.inj (ha1.symm.trans hb1))
      · exact agentV_ne_goodV b ga' (Option.some.inj (hb1.symm.trans ha1))
      · have hEq_g : ga' = gb' := goodV_inj (Option.some.inj (ha1.symm.trans hb1))
        subst hEq_g
        exact hab (Option.some.inj (ha2.symm.trans hb2))
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨hinv.cur_disj a b hab, (hinv.cur_disj_remM a).mono_right (hex_sub_M b)⟩,
      Finset.disjoint_union_right.mpr
        ⟨((hinv.cur_disj_remM b).mono_right (hex_sub_M a)).symm, hex_disj⟩⟩

/-- **Repaired Lemma 11 (`lem:alg-correctness`, `main.tex:489`)**:
Completing `decodeMatchingPartial` of any maximum-weight matching `mate` in the repaired graph `H`
yields an exact Maximum Nash Welfare allocation. -/
theorem twoValuable_alg_correctness {n m : ℕ} {I : WeightedInstance n m} (hn : 0 < n)
    {E : Fin n → Finset (Fin m)} (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    {ps : PreState n m} (hinv : PreInv I E ps) (hred : Reduced I E ps)
    {mate : Fin (n + m) → Option (Fin (n + m))}
    (hmax : IsMaxWeightMatching (twoValuableGraph I E hEval ps hred) mate) :
    let xStar :=
      WeightedInstance.completeByGiving (decodeMatchingPartial I E ps hinv hred hmax.1) ⟨0, hn⟩
    I.IsMNW xStar := by
  set xPart := decodeMatchingPartial I E ps hinv hred hmax.1
  set xStar := WeightedInstance.completeByGiving xPart ⟨0, hn⟩
  refine ⟨WeightedInstance.isComplete_completeByGiving xPart ⟨0, hn⟩, fun x hx => ?_⟩
  by_cases hxpos : 0 < I.nashWelfare x
  · obtain ⟨y, hy, hxy_le⟩ := hinv.opt_pres x hx hxpos
    have hypos : 0 < I.nashWelfare y := lt_of_lt_of_le hxpos hxy_le
    obtain ⟨_, hy_all_pos⟩ := (I.nashWelfare_pos_iff y).mp hypos
    obtain ⟨hm_y, hw_y⟩ := twoValuable_matching_weight hEval hinv hred hy hypos
    set H := twoValuableGraph I E hEval ps hred
    set nPrime := ps.remN.filter fun i => propBool2 (0 < I.val.val i (ps.cur i))
    set nZero := ps.remN.filter fun i => propBool2 (I.val.val i (ps.cur i) = 0)
    have hopt_w : matchingWeight H (matchingOfAlloc E ps y) ≤ matchingWeight H mate :=
      hmax.2 _ hm_y
    rw [matchingWeight_eq_sum_agentMatchWeight hEval hred hmax.1] at hopt_w
    -- Analyze `agentMatchWeight I E ps mate i` for each `i ∈ ps.remN` vs `xPart.bundle i`!
    set K := nZero.filter fun i => propBool2 (0 < I.val.val i (xPart.bundle i))
    have hper_m : ∀ i ∈ ps.remN,
        agentMatchWeight I E ps mate i =
          (if i ∈ K then twoValuableConstC I E + I.η i * Real.log (I.val.val i (xPart.bundle i))
           else 0) +
          (if i ∈ nPrime then
            I.η i * Real.log (I.val.val i (xPart.bundle i)) -
              I.η i * Real.log (I.val.val i (ps.cur i))
           else 0) := by
      intro i hiN
      by_cases hvpos : 0 < I.val.val i (ps.cur i)
      · have hiP : i ∈ nPrime :=
          Finset.mem_filter.mpr ⟨hiN, propBool2_eq_true.mpr hvpos⟩
        have hiK : i ∉ K := fun hm => by
          have h0 := propBool2_eq_true.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          linarith
        have hlen1 : (activeGoods E ps i).length = 1 := by
          rw [activeGoods_length]; exact hred.deg_pos_val i hiN hvpos
        obtain ⟨j₀, hj0_eq⟩ := List.length_eq_one_iff.mp hlen1
        have hinter : E i ∩ ps.remM = {j₀} := by
          ext g; rw [← mem_activeGoods_iff, hj0_eq, List.mem_singleton, Finset.mem_singleton]
        have hj0_in : j₀ ∈ E i ∩ ps.remM := hinter ▸ Finset.mem_singleton_self j₀
        rw [ite_eq_right hiK, zero_add, ite_eq_left hiP,
          agentMatchWeight_singleton I E ps mate hj0_eq]
        by_cases hma : mate (agentV i) = some (goodV j₀)
        · have hxb : xPart.bundle i = insert j₀ (ps.cur i) := by
            simp [xPart, decodeMatchingPartial, decodedExtra, hiN, hj0_eq, hma,
              Finset.union_singleton]
          rw [ite_eq_left hma, hxb, agEdgeWeight_of_pos hiN hj0_in hvpos]
          have hv1 : 0 < I.val.val i (insert j₀ (ps.cur i)) :=
            lt_of_lt_of_le hvpos (I.val.mono i (Finset.subset_insert j₀ _))
          rw [Real.log_div hv1.ne' hvpos.ne', mul_sub]
        · have hxb : xPart.bundle i = ps.cur i := by
            simp [xPart, decodeMatchingPartial, decodedExtra, hiN, hj0_eq, hma]
          rw [ite_eq_right hma, hxb, sub_self]
      · have hv0 : I.val.val i (ps.cur i) = 0 := le_antisymm (not_lt.mp hvpos) (I.val_nonneg i _)
        have hiP : i ∉ nPrime := fun hm =>
          hvpos (propBool2_eq_true.mp (Finset.mem_filter.mp hm).2)
        have hiZ : i ∈ nZero := Finset.mem_filter.mpr ⟨hiN, propBool2_eq_true.mpr hv0⟩
        have hlen2 : (activeGoods E ps i).length = 2 := by
          rw [activeGoods_length]; exact hred.deg_zero_val i hiN hv0
        obtain ⟨j₁, j₂, hj_eq⟩ := List.length_eq_two.mp hlen2
        have hj_ne : j₁ ≠ j₂ := by
          have hnd := activeGoods_nodup E ps i
          rw [hj_eq, List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
        have hinter : E i ∩ ps.remM = {j₁, j₂} := by
          ext g; rw [← mem_activeGoods_iff, hj_eq]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
            Finset.mem_singleton]
        have hj1_in : j₁ ∈ E i ∩ ps.remM := hinter ▸ Finset.mem_insert_self j₁ {j₂}
        have hj2_in : j₂ ∈ E i ∩ ps.remM :=
          hinter ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
        have hown : pairOwner I E ps j₁ j₂ = some i :=
          (pairOwner_eq_some_iff hred).mpr ⟨hiN, hv0, hinter, hj_ne⟩
        have hne_g12 : goodV (n := n) j₁ ≠ goodV j₂ := fun h => hj_ne (goodV_inj h)
        rw [ite_eq_right hiP, add_zero, agentMatchWeight_pair I E ps mate hj_eq]
        by_cases hm1 : mate (agentV i) = some (goodV j₁)
        · rw [ite_eq_left hm1]
          by_cases hp1 : 0 < I.val.val i (insert j₁ (ps.cur i))
          · have hxb : xPart.bundle i = insert j₁ (ps.cur i) := by
              simp [xPart, decodeMatchingPartial, decodedExtra, hiN, hj_eq, hm1,
                propBool2_eq_true.mpr hp1, Finset.union_singleton]
            have hiK : i ∈ K :=
              Finset.mem_filter.mpr ⟨hiZ, propBool2_eq_true.mpr (hxb ▸ hp1)⟩
            rw [agEdgeWeight_of_zero_pos hiN hj1_in hvpos hp1, ite_eq_left hiK, hxb]
          · have hne3 : mate (goodV j₁) ≠ some (goodV j₂) := fun h => by
              have h1 := (hmax.1 _ _ hm1).2; rw [h] at h1
              exact agentV_ne_goodV i j₂ (Option.some.inj h1).symm
            have hxb : xPart.bundle i = ps.cur i := by
              simp [xPart, decodeMatchingPartial, decodedExtra, hiN, hj_eq, hm1, hne_g12, hne3,
                propBool2_eq_true.not.mpr hp1]
            have hiK : i ∉ K := fun hm =>
              (by rw [hxb, hv0]; exact lt_irrefl 0 : ¬ (0 < I.val.val i (xPart.bundle i)))
                (propBool2_eq_true.mp (Finset.mem_filter.mp hm).2)
            rw [agEdgeWeight_of_zero_nonpos hiN hj1_in hvpos hp1, ite_eq_right hiK]
        · by_cases hm2 : mate (agentV i) = some (goodV j₂)
          · rw [ite_eq_right hm1, ite_eq_left hm2]
            by_cases hp2 : 0 < I.val.val i (insert j₂ (ps.cur i))
            · have hxb : xPart.bundle i = insert j₂ (ps.cur i) := by
                simp [xPart, decodeMatchingPartial, decodedExtra, hiN, hj_eq, hm2, hne_g12.symm,
                  propBool2_eq_true.mpr hp2, Finset.union_singleton]
              have hiK : i ∈ K :=
                Finset.mem_filter.mpr ⟨hiZ, propBool2_eq_true.mpr (hxb ▸ hp2)⟩
              rw [agEdgeWeight_of_zero_pos hiN hj2_in hvpos hp2, ite_eq_left hiK, hxb]
            · have hne3 : mate (goodV j₁) ≠ some (goodV j₂) := fun h => by
                have h1 := (hmax.1 _ _ hm2).2
                have h2 := (hmax.1 _ _ h).2; rw [h1] at h2
                exact agentV_ne_goodV i j₁ (Option.some.inj h2)
              have hxb : xPart.bundle i = ps.cur i := by
                simp [xPart, decodeMatchingPartial, decodedExtra, hiN, hj_eq, hm2, hne_g12.symm,
                  hne3, propBool2_eq_true.not.mpr hp2]
              have hiK : i ∉ K := fun hm =>
                (by rw [hxb, hv0]; exact lt_irrefl 0 : ¬ (0 < I.val.val i (xPart.bundle i)))
                  (propBool2_eq_true.mp (Finset.mem_filter.mp hm).2)
              rw [agEdgeWeight_of_zero_nonpos hiN hj2_in hvpos hp2, ite_eq_right hiK]
          · rw [ite_eq_right hm1, ite_eq_right hm2]
            by_cases hm3 : mate (goodV j₁) = some (goodV j₂)
            · rw [ite_eq_left hm3]
              by_cases hp3 : 0 < I.val.val i (insert j₁ (insert j₂ (ps.cur i)))
              · have hxb : xPart.bundle i = insert j₁ (insert j₂ (ps.cur i)) := by
                  ext g; simp [xPart, decodeMatchingPartial, decodedExtra, hiN, hj_eq, hm1, hm2,
                    hm3, propBool2_eq_true.mpr hp3]
                have hiK : i ∈ K :=
                  Finset.mem_filter.mpr ⟨hiZ, propBool2_eq_true.mpr (hxb ▸ hp3)⟩
                rw [ggEdgeWeight_of_owner_pos hown hp3, ite_eq_left hiK, hxb]
              · have hxb : xPart.bundle i = ps.cur i := by
                  simp [xPart, decodeMatchingPartial, decodedExtra, hiN, hj_eq, hm1, hm2, hm3,
                    propBool2_eq_true.not.mpr hp3]
                have hiK : i ∉ K := fun hm =>
                  (by rw [hxb, hv0]; exact lt_irrefl 0 : ¬ (0 < I.val.val i (xPart.bundle i)))
                    (propBool2_eq_true.mp (Finset.mem_filter.mp hm).2)
                rw [ggEdgeWeight_of_owner_nonpos hown hp3, ite_eq_right hiK]
            · have hxb : xPart.bundle i = ps.cur i := by
                simp [xPart, decodeMatchingPartial, decodedExtra, hiN, hj_eq, hm1, hm2, hm3]
              have hiK : i ∉ K := fun hm =>
                (by rw [hxb, hv0]; exact lt_irrefl 0 : ¬ (0 < I.val.val i (xPart.bundle i)))
                  (propBool2_eq_true.mp (Finset.mem_filter.mp hm).2)
              rw [ite_eq_right hm3, ite_eq_right hiK]
    -- Rewrite RHS of `hopt_w` using `hper_m`!
    have hK_sub_Z : K ⊆ nZero := Finset.filter_subset _ _
    have hZ_sub_N : nZero ⊆ ps.remN := Finset.filter_subset _ _
    have hP_sub_N : nPrime ⊆ ps.remN := Finset.filter_subset _ _
    have hK_sub_N : K ⊆ ps.remN := hK_sub_Z.trans hZ_sub_N
    have hsum_m : ∑ i ∈ ps.remN, agentMatchWeight I E ps mate i =
        (K.card : ℝ) * twoValuableConstC I E +
        (∑ i ∈ K, I.η i * Real.log (I.val.val i (xPart.bundle i))) +
        (∑ i ∈ nPrime, I.η i * Real.log (I.val.val i (xPart.bundle i))) -
        (∑ i ∈ nPrime, I.η i * Real.log (I.val.val i (ps.cur i))) := by
      rw [Finset.sum_congr rfl hper_m, Finset.sum_add_distrib]
      have h1 : ∑ i ∈ ps.remN, (if i ∈ K then
            twoValuableConstC I E + I.η i * Real.log (I.val.val i (xPart.bundle i)) else 0) =
          (K.card : ℝ) * twoValuableConstC I E +
            ∑ i ∈ K, I.η i * Real.log (I.val.val i (xPart.bundle i)) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hK_sub_N, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul]
      have h2 : ∑ i ∈ ps.remN, (if i ∈ nPrime then
            I.η i * Real.log (I.val.val i (xPart.bundle i)) -
              I.η i * Real.log (I.val.val i (ps.cur i)) else 0) =
          (∑ i ∈ nPrime, I.η i * Real.log (I.val.val i (xPart.bundle i))) -
            (∑ i ∈ nPrime, I.η i * Real.log (I.val.val i (ps.cur i))) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hP_sub_N, Finset.sum_sub_distrib]
      rw [h1, h2]; ring
    rw [hw_y, hsum_m] at hopt_w
    -- Prove `K = nZero` using `C = 1 + 2 * B`!
    have hdisj_KP : Disjoint K nPrime := by
      rw [Finset.disjoint_left]
      intro i hiK hiP
      have h0 := propBool2_eq_true.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hiK).1).2
      have hp := propBool2_eq_true.mp (Finset.mem_filter.mp hiP).2
      linarith
    have hK_eq_Z : K = nZero := by
      by_contra hne_KZ
      have hlt_card : K.card + 1 ≤ nZero.card :=
        Nat.succ_le_of_lt (Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hK_sub_Z, hne_KZ⟩))
      have hlt_real : (K.card : ℝ) + 1 ≤ (nZero.card : ℝ) := by exact_mod_cast hlt_card
      have hup_m : (∑ i ∈ K, I.η i * Real.log (I.val.val i (xPart.bundle i))) +
          (∑ i ∈ nPrime, I.η i * Real.log (I.val.val i (xPart.bundle i))) ≤
          totalLogBound I E := by
        rw [← Finset.sum_union hdisj_KP]
        calc ∑ i ∈ K ∪ nPrime, I.η i * Real.log (I.val.val i (xPart.bundle i))
            ≤ ∑ i ∈ K ∪ nPrime, agentLogBound I E i :=
              Finset.sum_le_sum fun i _ =>
                (le_abs_self _).trans (abs_eta_log_le_agentLogBound hEval i _)
          _ ≤ ∑ i : Fin n, agentLogBound I E i :=
              Finset.sum_le_univ_sum_of_nonneg fun i => agentLogBound_nonneg I E i
      have hlo_y : -(totalLogBound I E) ≤
          ∑ i ∈ ps.remN, I.η i * Real.log (I.val.val i (y.bundle i)) := by
        have h1 : ∑ i ∈ ps.remN, -(agentLogBound I E i) ≤
            ∑ i ∈ ps.remN, I.η i * Real.log (I.val.val i (y.bundle i)) :=
          Finset.sum_le_sum fun i _ => (abs_le.mp (abs_eta_log_le_agentLogBound hEval i _)).1
        have h2 : ∑ i ∈ ps.remN, agentLogBound I E i ≤ totalLogBound I E :=
          Finset.sum_le_univ_sum_of_nonneg fun i => agentLogBound_nonneg I E i
        rw [Finset.sum_neg_distrib] at h1; linarith
      have hC_pos : 0 < twoValuableConstC I E := twoValuableConstC_pos I E
      have hC_gt : 2 * totalLogBound I E < twoValuableConstC I E :=
        two_mul_totalLogBound_lt_constC I E
      have hC_gap : (K.card : ℝ) * twoValuableConstC I E + twoValuableConstC I E ≤
          (nZero.card : ℝ) * twoValuableConstC I E := by
        nlinarith
      linarith
    -- Now `K = nZero` and `nZero ∪ nPrime = ps.remN`!
    have hZP_eq : nZero ∪ nPrime = ps.remN := by
      ext i
      simp only [Finset.mem_union, nZero, nPrime, Finset.mem_filter, propBool2_eq_true]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hiN
        rcases (I.val_nonneg i (ps.cur i)).eq_or_lt with h0 | hp
        · exact Or.inl ⟨hiN, h0.symm⟩
        · exact Or.inr ⟨hiN, hp⟩
    -- Every agent `i : Fin n` has `0 < I.val.val i (xPart.bundle i)`.
    have hxPart_pos : ∀ i : Fin n, 0 < I.val.val i (xPart.bundle i) := by
      intro i
      by_cases hiN : i ∈ ps.remN
      · by_cases hvpos : 0 < I.val.val i (ps.cur i)
        · exact lt_of_lt_of_le hvpos (I.val.mono i Finset.subset_union_left)
        · have hv0 : I.val.val i (ps.cur i) = 0 :=
            le_antisymm (not_lt.mp hvpos) (I.val_nonneg i _)
          have hiK : i ∈ K := hK_eq_Z.symm ▸
            Finset.mem_filter.mpr ⟨hiN, propBool2_eq_true.mpr hv0⟩
          exact propBool2_eq_true.mp (Finset.mem_filter.mp hiK).2
      · exact lt_of_lt_of_le (hinv.inactive_done i hiN).1 (I.val.mono i Finset.subset_union_left)
    -- Compare weighted log-utility sums on `ps.remN` and outside `ps.remN`!
    have hlog_remN : ∑ i ∈ ps.remN, I.η i * Real.log (I.val.val i (y.bundle i)) ≤
        ∑ i ∈ ps.remN, I.η i * Real.log (I.val.val i (xPart.bundle i)) := by
      rw [hK_eq_Z] at hopt_w hdisj_KP
      have hsum_x : ∑ i ∈ ps.remN, I.η i * Real.log (I.val.val i (xPart.bundle i)) =
          (∑ i ∈ nZero, I.η i * Real.log (I.val.val i (xPart.bundle i))) +
          (∑ i ∈ nPrime, I.η i * Real.log (I.val.val i (xPart.bundle i))) := by
        rw [← hZP_eq, Finset.sum_union hdisj_KP]
      rw [hsum_x]
      linarith
    have hlog_out : ∀ i : Fin n, i ∉ ps.remN →
        I.η i * Real.log (I.val.val i (y.bundle i)) ≤
          I.η i * Real.log (I.val.val i (xPart.bundle i)) := by
      intro i hiN
      have hdisj := (hinv.inactive_done i hiN).2
      have hsub : y.bundle i ∩ E i ⊆ ps.cur i := by
        have h1 := hy.2.2 i
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.union_empty] at h1
        exact h1
      have hval_le : I.val.val i (y.bundle i) ≤ I.val.val i (xPart.bundle i) := by
        rw [hEval i (y.bundle i)]
        exact (I.val.mono i hsub).trans (I.val.mono i Finset.subset_union_left)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (hy_all_pos i) hval_le) (I.η_pos i).le
    have hlog_all : ∑ i : Fin n, I.η i * Real.log (I.val.val i (y.bundle i)) ≤
        ∑ i : Fin n, I.η i * Real.log (I.val.val i (xPart.bundle i)) := by
      rw [← Finset.sum_add_sum_compl ps.remN, ← Finset.sum_add_sum_compl ps.remN]
      exact add_le_add hlog_remN (Finset.sum_le_sum fun i hi =>
        hlog_out i (Finset.mem_compl.mp hi))
    have hnw_le : I.nashWelfare y ≤ I.nashWelfare xPart :=
      (I.nashWelfare_le_iff_log_sum_le hn hy_all_pos hxPart_pos).mpr hlog_all
    exact hxy_le.trans (hnw_le.trans (I.nashWelfare_le_completeByGiving xPart ⟨0, hn⟩))
  · have hx0 : I.nashWelfare x = 0 := le_antisymm (not_lt.mp hxpos) (I.nashWelfare_nonneg x)
    rw [hx0]; exact I.nashWelfare_nonneg xStar

/-! ### Public strongly polynomial algorithm and Theorem 5 (`thm:2valuable`) -/

/-- Default complete allocation giving every good to agent `0`. -/
private def giveAllToZero {n m : ℕ} (hn : 0 < n) : BundleAllocation n m where
  bundle i := if i = ⟨0, hn⟩ then Finset.univ else ∅
  pairwiseDisjoint a b hab := by
    dsimp only; split_ifs with ha hb
    · exact absurd (ha.trans hb.symm) hab
    · simp
    · simp
    · simp

private theorem giveAllToZero_isComplete {n m : ℕ} (hn : 0 < n) :
    (giveAllToZero (m := m) hn).IsComplete :=
  fun g => ⟨⟨0, hn⟩, by simp [giveAllToZero]⟩

/-- Strongly polynomial exact Maximum Nash Welfare algorithm for 2-valuable instances
(`main.tex:460-500`):
1. Discovers each agent's essential set `E_i` via value-oracle queries on singletons and pairs.
2. Runs fixpoint preprocessing to eliminate zero-utility dead ends, degree-0/degree-1 goods,
   forced zero-utility agents, and `K_{2,2}` subgraphs.
3. Constructs the repaired weighted graph `H` on `n + m` vertices, invokes Edmonds' strongly
   polynomial weighted blossom algorithm `edmondsMaxWeightMatching H`, and decodes and completes
   the resulting matching. -/
noncomputable def twoValuableSolve {n m : ℕ} (I : WeightedInstance n m) (hn : 0 < n) :
    StepM (BundleAllocation n m) :=
  let E := essentialGoods I
  let essentialCost := n * m * (m + 1)
  let initPS : PreState n m := { cur := fun _ => ∅, remM := Finset.univ, remN := Finset.univ }
  let pre := preprocessLoop I E (n + m + 1) initPS
  match pre.val with
  | none => ⟨giveAllToZero hn, essentialCost + pre.steps⟩
  | some ps =>
    @dite _ ((∀ i S, I.val.val i S = I.val.val i (S ∩ E i)) ∧ PreInv I E ps ∧ Reduced I E ps)
      (Classical.propDecidable _)
      (fun h =>
        let H := twoValuableGraph I E h.1 ps h.2.2
        let mRes := edmondsMaxWeightMatching H
        let xStar := WeightedInstance.completeByGiving
          (decodeMatchingPartial I E ps h.2.1 h.2.2 (edmondsMaxWeightMatching_spec H).1.1) ⟨0, hn⟩
        ⟨xStar, essentialCost + pre.steps + mRes.steps + (n + m + 1) ^ 2⟩)
      (fun _ => ⟨giveAllToZero hn, essentialCost + pre.steps⟩)

/-- **Theorem 5 (`thm:2valuable`, `main.tex:460-462`)**:
For every 2-valuable instance `I : WeightedInstance n m` (`0 < n`) with arbitrary normalized
monotone valuations and arbitrary positive agent weights, `twoValuableSolve I hn` computes an exact
Maximum Nash Welfare complete allocation in at most `10 * (n + m + 1) ^ 4` elementary operations
(strongly polynomial, independent of valuation and entitlement magnitudes). -/
theorem theorem_two_valuable {n m : ℕ} (I : WeightedInstance n m) (hn : 0 < n)
    (h2v : I.IsKValuable 2) :
    let res := twoValuableSolve I hn
    I.IsMNW res.val ∧ res.steps ≤ 10 * (n + m + 1) ^ 4 := by
  set E := essentialGoods I
  have hEcard : ∀ i, (E i).card ≤ 2 := fun i => (essentialGoods_spec h2v i).1
  have hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i) :=
    fun i S => (essentialGoods_spec h2v i).2 S
  set initPS : PreState n m := { cur := fun _ => ∅, remM := Finset.univ, remN := Finset.univ }
  have hinv0 : PreInv I E initPS :=
    { cur_sub_E := fun _ => Finset.empty_subset _
      cur_disj := fun _ _ _ => Finset.disjoint_empty_left _
      cur_disj_remM := fun _ => Finset.disjoint_empty_left _
      inactive_done := fun i hi => absurd (Finset.mem_univ i) hi
      opt_pres := fun x hx _ => ⟨x, ⟨hx, fun _ => Finset.empty_subset _,
        fun i => by simp [initPS]⟩, le_rfl⟩ }
  have hlt0 : initPS.remN.card + initPS.remM.card < n + m + 1 := by
    simp [initPS, Fintype.card_fin]
  obtain ⟨hpre_val, hpre_steps⟩ := preprocessLoop_spec hEcard hEval (n + m + 1) initPS hinv0 hlt0
  have hess_le : n * m * (m + 1) ≤ (n + m + 1) ^ 4 := by
    have h1 : n ≤ n + m + 1 := by omega
    have h2 : m ≤ n + m + 1 := by omega
    have h3 : m + 1 ≤ n + m + 1 := by omega
    have h4 : 1 ≤ n + m + 1 := by omega
    calc n * m * (m + 1) ≤ (n + m + 1) * (n + m + 1) * (n + m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = (n + m + 1) ^ 3 * 1 := by ring
      _ ≤ (n + m + 1) ^ 3 * (n + m + 1) := Nat.mul_le_mul_left _ h4
      _ = (n + m + 1) ^ 4 := by ring
  have hpre_le : (preprocessLoop I E (n + m + 1) initPS).steps ≤ (n + m + 1) ^ 4 := by
    calc (preprocessLoop I E (n + m + 1) initPS).steps
        ≤ (n + m + 1) * (n + m + 1) ^ 3 := hpre_steps
      _ = (n + m + 1) ^ 4 := by ring
  unfold twoValuableSolve; dsimp only
  cases hval : (preprocessLoop I E (n + m + 1) initPS).val with
  | none =>
    dsimp only
    rw [hval] at hpre_val
    refine ⟨⟨giveAllToZero_isComplete hn, fun x hx => ?_⟩, ?_⟩
    · rw [hpre_val x hx]; exact I.nashWelfare_nonneg _
    · change n * m * (m + 1) + (preprocessLoop I E (n + m + 1) initPS).steps ≤ _
      omega
  | some ps =>
    dsimp only
    rw [hval] at hpre_val
    obtain ⟨hinv_ps, hred_ps⟩ := hpre_val
    have hcond : (∀ i S, I.val.val i S = I.val.val i (S ∩ essentialGoods I i)) ∧
        PreInv I (essentialGoods I) ps ∧ Reduced I (essentialGoods I) ps :=
      ⟨hEval, hinv_ps, hred_ps⟩
    rw [dite_eq_left hcond]; dsimp only
    set H := twoValuableGraph I (essentialGoods I) hEval ps hred_ps
    obtain ⟨hmax, hm_steps⟩ := edmondsMaxWeightMatching_spec H
    refine ⟨twoValuable_alg_correctness hn hEval hinv_ps hred_ps hmax, ?_⟩
    have hsq_le : (n + m + 1) ^ 2 ≤ (n + m + 1) ^ 4 := by
      have h1 : 1 ≤ (n + m + 1) ^ 2 := by nlinarith
      calc (n + m + 1) ^ 2 = (n + m + 1) ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ (n + m + 1) ^ 2 * (n + m + 1) ^ 2 := Nat.mul_le_mul_left _ h1
        _ = (n + m + 1) ^ 4 := by ring
    change n * m * (m + 1) + (preprocessLoop I E (n + m + 1) initPS).steps +
      (edmondsMaxWeightMatching H).steps + (n + m + 1) ^ 2 ≤ _
    omega

end Papers.arxiv_2112_10199
