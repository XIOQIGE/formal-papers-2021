module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Vujanic, Andrew Hill,
   "Computationally Efficient Dynamic Traffic Optimization Of Railway Systems",
   arXiv:2105.03924, https://arxiv.org/abs/2105.03924. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03924.ScheduleConcat

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Schedule Extension Feasibility

Proof of `isFeasibleSchedule_extendSchedule`, establishing that concatenating a feasible
prefix schedule `sol₁` on `\mathcal{P}(x, f₁)` with a feasible tail schedule `sol₂` on
`\mathcal{P}(terminalStateOfSchedule paths x f₁ sol₁, f₂)` delayed past all prefix arrivals
yields a feasible schedule for `\mathcal{P}(x, fun i ↦ f₁ i + f₂ i)` in Vujanic–Hill,
*Computationally Efficient Dynamic Traffic Optimization Of Railway Systems* (`arXiv:2105.03924`).

## Main declarations

- `Papers.arxiv_2105_03924.isFeasibleSchedule_extendSchedule`: feasibility of `extendSchedule`
  for `\mathcal{P}(x, fun i ↦ f₁ i + f₂ i)`.

## Source correspondence

- `main.tex`, Section 4.1 (``):
  Remark 1 (``).
-/

@[expose] public section

namespace Papers.arxiv_2105_03924

section MainExtension

private lemma extendSchedule_node_conflicts {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ shift T₂ : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    (hT₁_bound : ∀ i k (hk : k < f₁ i),
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol₁.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₁.y i k + stageTravelTime paths x i k hk' ≤ shift)
    (hT₂_nonneg : 0 ≤ T₂)
    (hT₂_bound : ∀ i r (hr : r < f₂ i),
      have hr' : (terminalStateOfSchedule paths x f₁ sol₁).posIdx i + r < paths.len i := by
        have := (hsol₂.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₂.y i r + stageTravelTime paths (terminalStateOfSchedule paths x f₁ sol₁) i r hr' ≤ T₂)
    {i j : I} (hij : i < j) {ki : ℕ} (hki_pos : 0 < ki) (hki : ki < f₁ i + f₂ i)
    {kj : ℕ} (hkj_pos : 0 < kj) (hkj : kj < f₁ j + f₂ j)
    (hnode : paths.nodeAt j (x.posIdx j + kj) = paths.nodeAt i (x.posIdx i + ki))
    (hnt : net.isTerminal (paths.nodeAt i (x.posIdx i + ki)) = false)
    {l : ℕ} (hl : l < net.slotCount (paths.nodeAt i (x.posIdx i + ki))) :
    (((extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i (paths.nodeAt i (x.posIdx i + ki)) l =
        true →
      (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot j (paths.nodeAt i (x.posIdx i + ki)) l =
        true →
      ((extendSchedule paths x f₁ sol₁ sol₂ shift).zNode i j
          (paths.nodeAt i (x.posIdx i + ki)) = true →
        (extendSchedule paths x f₁ sol₁ sol₂ shift).y i ki ≤
          (extendSchedule paths x f₁ sol₁ sol₂ shift).y j (kj - 1)) ∧
      ((extendSchedule paths x f₁ sol₁ sol₂ shift).zNode i j
          (paths.nodeAt i (x.posIdx i + ki)) = false →
        (extendSchedule paths x f₁ sol₁ sol₂ shift).y j kj ≤
          (extendSchedule paths x f₁ sol₁ sol₂ shift).y i (ki - 1))) ∧
    (extendSchedule paths x f₁ sol₁ sol₂ shift).y i ki ≤ shift + T₂ ∧
    (extendSchedule paths x f₁ sol₁ sol₂ shift).y j kj ≤ shift + T₂) := by
  set x' := terminalStateOfSchedule paths x f₁ sol₁
  have hf'_valid := extendSchedule_horizon_valid hx hsol₁ hsol₂
  have hrem_i : f₁ i + f₂ i ≤ paths.len i - x.posIdx i := by
    simpa only [remLen_def] using (hf'_valid i).1
  have hrem_j : f₁ j + f₂ j ≤ paths.len j - x.posIdx j := by
    simpa only [remLen_def] using (hf'_valid j).1
  have hxi := hx.posIdx_le i; have hxj := hx.posIdx_le j
  have h1i := (hsol₁.horizon_valid i).1; have h1j := (hsol₁.horizon_valid j).1
  rw [remLen_def] at h1i h1j
  have hupper_i : (extendSchedule paths x f₁ sol₁ sol₂ shift).y i ki ≤ shift + T₂ := by
    have hki' : x.posIdx i + ki < paths.len i := by omega
    linarith [extendSchedule_y_bound_all hx hsol₁ hsol₂ hT₁_bound hT₂_nonneg hT₂_bound hki hki',
      stageTravelTime_pos hx hki']
  have hupper_j : (extendSchedule paths x f₁ sol₁ sol₂ shift).y j kj ≤ shift + T₂ := by
    have hkj' : x.posIdx j + kj < paths.len j := by omega
    linarith [extendSchedule_y_bound_all hx hsol₁ hsol₂ hT₁_bound hT₂_nonneg hT₂_bound hkj hkj',
      stageTravelTime_pos hx hkj']
  refine ⟨fun hzi hzj ↦ ⟨fun hzn ↦ ?_, fun hzn ↦ ?_⟩, hupper_i, hupper_j⟩
  · by_cases hip : ki ≤ f₁ i <;> by_cases hjp : kj ≤ f₁ j
    · have huse_i : prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + ki)) :=
        ⟨ki, hip, rfl⟩
      have huse_j : prefixUsesNode paths x f₁ j (paths.nodeAt i (x.posIdx i + ki)) :=
        ⟨kj, hjp, hnode⟩
      rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_i] at hzi
      rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_j] at hzj
      rw [extendSchedule_zNode_both_prefix _ _ _ _ _ _ huse_i huse_j] at hzn
      rcases lt_or_eq_of_le hip with ki_lt | ki_eq <;>
          rcases lt_or_eq_of_le hjp with kj_lt | kj_eq
      · rw [extendSchedule_y_lt _ _ _ _ _ _ ki_lt,
          extendSchedule_y_lt _ _ _ _ _ _ (by omega : kj - 1 < f₁ j)]
        have hnc := (hsol₁.node_conflicts i j hij ki hki_pos ki_lt kj hkj_pos kj_lt
          hnode hnt l hl).1
        rw [hzn, hzi, hzj, boolToReal_def] at hnc
        simpa using hnc
      · rw [extendSchedule_y_lt _ _ _ _ _ _ ki_lt,
          extendSchedule_y_lt _ _ _ _ _ _ (by omega : kj - 1 < f₁ j)]
        have hfj_pos : 0 < f₁ j := by omega
        have hnode_j : paths.nodeAt j (x.posIdx j + f₁ j) = paths.nodeAt i (x.posIdx i + ki) := by
          simpa only [kj_eq] using hnode
        have hntr := hsol₁.node_term_right i j hij hfj_pos (by rw [hnode_j]; exact hnt)
          ki ki_lt hnode_j.symm l (by rw [hnode_j]; exact hl)
          (by rw [hnode_j]; exact hzi) (by rw [hnode_j]; exact hzj)
        have hj_eq : kj - 1 = f₁ j - 1 := by omega
        rw [hj_eq]
        exact hntr.2
      · have hfi_pos : 0 < f₁ i := by omega
        have hnode' : paths.nodeAt j (x.posIdx j + kj) = paths.nodeAt i (x.posIdx i + f₁ i) := by
          simpa only [ki_eq] using hnode
        have hntl := hsol₁.node_term_left i j hij hfi_pos
          (by simpa only [ki_eq] using hnt) kj kj_lt hnode' l
          (by simpa only [ki_eq] using hl) (by simpa only [ki_eq] using hzi)
          (by simpa only [ki_eq] using hzj)
        rw [← ki_eq, hzn] at hntl
        cases hntl.1
      · have hnode' : paths.nodeAt j (x.posIdx j + f₁ j) = paths.nodeAt i (x.posIdx i + f₁ i) := by
          simpa only [ki_eq, kj_eq] using hnode
        exfalso
        exact hsol₁.node_term_both i j hij hnode' (by simpa only [ki_eq] using hnt) l
          (by simpa only [ki_eq] using hl)
          ⟨by simpa only [ki_eq] using hzi, by simpa only [ki_eq] using hzj⟩
    · have hgtj : f₁ j < kj := Nat.lt_of_not_le hjp
      have hgej1 : f₁ j ≤ kj - 1 := by omega
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgej1]
      by_cases ki_lt : ki < f₁ i
      · rw [extendSchedule_y_lt _ _ _ _ _ _ ki_lt]
        have hki' : x.posIdx i + ki < paths.len i := by omega
        have h1 := hT₁_bound i ki ki_lt
        have hpos := stageTravelTime_pos hx hki'
        have h02 := hsol₂.y_nonneg j (kj - 1 - f₁ j) (by omega)
        linarith
      · have ki_eq : ki = f₁ i := by omega
        rw [extendSchedule_y_ge _ _ _ _ _ _ ki_eq.symm.le, ki_eq, Nat.sub_self]
        have hnot_j : ¬ prefixUsesNode paths x f₁ j (paths.nodeAt i (x.posIdx i + ki)) := by
          rw [← hnode]
          exact not_prefixUsesNode_of_gt hgtj (by omega)
        have huse_i : prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + ki)) :=
          ⟨ki, ki_eq.le, rfl⟩
        rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_i] at hzi
        rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_j] at hzj
        have hzi₂ : sol₂.zSlot i (paths.nodeAt i (x.posIdx i + f₁ i)) l = true :=
          zSlot_tail_of_term hsol₁ hsol₂ (by simpa only [ki_eq] using hnt)
            (by simpa only [ki_eq] using hl) (by simpa only [ki_eq] using hzi)
        have hrj : kj - f₁ j < f₂ j := by omega
        have hn_eq : paths.nodeAt j (x'.posIdx j + (kj - f₁ j)) =
            x'.currentNode paths i := by
          rw [SystemState.currentNode_def, terminalStateOfSchedule_posIdx,
            terminalStateOfSchedule_posIdx, ← ki_eq, ← hnode]
          congr 1; omega
        have hni_eq : x'.currentNode paths i = paths.nodeAt i (x.posIdx i + f₁ i) := rfl
        have hnil := hsol₂.node_init_left i j hij rfl
          (by rw [hni_eq, ← ki_eq]; exact hnt) (kj - f₁ j) (by omega) hrj hn_eq l
          (by rw [hni_eq, ← ki_eq]; exact hl) (by rw [hni_eq]; exact hzi₂)
          (by rw [hni_eq, ← ki_eq]; exact hzj)
        have hsub : kj - 1 - f₁ j = (kj - f₁ j) - 1 := by omega
        rw [hsub]
        linarith [hnil.2]
    · have hnot_i : ¬ prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + ki)) :=
        not_prefixUsesNode_of_gt (Nat.lt_of_not_le hip) (by omega)
      have huse_j : prefixUsesNode paths x f₁ j (paths.nodeAt i (x.posIdx i + ki)) :=
        ⟨kj, hjp, hnode⟩
      rw [extendSchedule_zNode_right_prefix _ _ _ _ _ _ hnot_i huse_j] at hzn
      cases hzn
    · have hgti : f₁ i < ki := Nat.lt_of_not_le hip
      have hgtj : f₁ j < kj := Nat.lt_of_not_le hjp
      have hgei : f₁ i ≤ ki := hgti.le
      have hgej1 : f₁ j ≤ kj - 1 := by omega
      have hnot_i : ¬ prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + ki)) :=
        not_prefixUsesNode_of_gt hgti (by omega)
      have hnot_j : ¬ prefixUsesNode paths x f₁ j (paths.nodeAt i (x.posIdx i + ki)) := by
        rw [← hnode]
        exact not_prefixUsesNode_of_gt hgtj (by omega)
      rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_i] at hzi
      rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_j] at hzj
      rw [extendSchedule_zNode_neither_prefix _ _ _ _ _ _ hnot_i hnot_j] at hzn
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgei, extendSchedule_y_ge _ _ _ _ _ _ hgej1]
      have hri : ki - f₁ i < f₂ i := by omega
      have hrj : kj - f₁ j < f₂ j := by omega
      have hni_eq : paths.nodeAt i (x'.posIdx i + (ki - f₁ i)) =
          paths.nodeAt i (x.posIdx i + ki) := by
        rw [terminalStateOfSchedule_posIdx]; congr 1; omega
      have hnj_eq : paths.nodeAt j (x'.posIdx j + (kj - f₁ j)) =
          paths.nodeAt i (x'.posIdx i + (ki - f₁ i)) := by
        rw [hni_eq, ← hnode, terminalStateOfSchedule_posIdx]; congr 1; omega
      have hnc := (hsol₂.node_conflicts i j hij (ki - f₁ i) (by omega) hri
        (kj - f₁ j) (by omega) hrj hnj_eq (by rw [hni_eq]; exact hnt) l
        (by rw [hni_eq]; exact hl)).1
      rw [hni_eq, hzn, hzi, hzj, boolToReal_def] at hnc
      simp only [↓reduceIte, sub_self, mul_zero, sub_zero] at hnc
      have hsub : kj - 1 - f₁ j = (kj - f₁ j) - 1 := by omega
      rw [hsub]
      linarith
  · by_cases hip : ki ≤ f₁ i <;> by_cases hjp : kj ≤ f₁ j
    · have huse_i : prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + ki)) :=
        ⟨ki, hip, rfl⟩
      have huse_j : prefixUsesNode paths x f₁ j (paths.nodeAt i (x.posIdx i + ki)) :=
        ⟨kj, hjp, hnode⟩
      rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_i] at hzi
      rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_j] at hzj
      rw [extendSchedule_zNode_both_prefix _ _ _ _ _ _ huse_i huse_j] at hzn
      rcases lt_or_eq_of_le hip with ki_lt | ki_eq <;>
          rcases lt_or_eq_of_le hjp with kj_lt | kj_eq
      · rw [extendSchedule_y_lt _ _ _ _ _ _ kj_lt,
          extendSchedule_y_lt _ _ _ _ _ _ (by omega : ki - 1 < f₁ i)]
        have hnc := (hsol₁.node_conflicts i j hij ki hki_pos ki_lt kj hkj_pos kj_lt
          hnode hnt l hl).2
        rw [hzn, hzi, hzj, boolToReal_def, boolToReal_def] at hnc
        simpa using hnc
      · have hfj_pos : 0 < f₁ j := by omega
        have hnode_j : paths.nodeAt j (x.posIdx j + f₁ j) = paths.nodeAt i (x.posIdx i + ki) := by
          simpa only [kj_eq] using hnode
        have hntr := hsol₁.node_term_right i j hij hfj_pos (by rw [hnode_j]; exact hnt)
          ki ki_lt hnode_j.symm l (by rw [hnode_j]; exact hl)
          (by rw [hnode_j]; exact hzi) (by rw [hnode_j]; exact hzj)
        rw [hnode_j, hzn] at hntr
        cases hntr.1
      · rw [extendSchedule_y_lt _ _ _ _ _ _ kj_lt,
          extendSchedule_y_lt _ _ _ _ _ _ (by omega : ki - 1 < f₁ i)]
        have hfi_pos : 0 < f₁ i := by omega
        have hnode' : paths.nodeAt j (x.posIdx j + kj) = paths.nodeAt i (x.posIdx i + f₁ i) := by
          simpa only [ki_eq] using hnode
        have hntl := hsol₁.node_term_left i j hij hfi_pos
          (by simpa only [ki_eq] using hnt) kj kj_lt hnode' l
          (by simpa only [ki_eq] using hl) (by simpa only [ki_eq] using hzi)
          (by simpa only [ki_eq] using hzj)
        have hi_eq : ki - 1 = f₁ i - 1 := by omega
        rw [hi_eq]
        exact hntl.2
      · have hnode' : paths.nodeAt j (x.posIdx j + f₁ j) = paths.nodeAt i (x.posIdx i + f₁ i) := by
          simpa only [ki_eq, kj_eq] using hnode
        exfalso
        exact hsol₁.node_term_both i j hij hnode' (by simpa only [ki_eq] using hnt) l
          (by simpa only [ki_eq] using hl)
          ⟨by simpa only [ki_eq] using hzi, by simpa only [ki_eq] using hzj⟩
    · have huse_i : prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + ki)) :=
        ⟨ki, hip, rfl⟩
      have hnot_j : ¬ prefixUsesNode paths x f₁ j (paths.nodeAt i (x.posIdx i + ki)) := by
        rw [← hnode]
        exact not_prefixUsesNode_of_gt (Nat.lt_of_not_le hjp) (by omega)
      rw [extendSchedule_zNode_left_prefix _ _ _ _ _ _ huse_i hnot_j] at hzn
      cases hzn
    · have hgti : f₁ i < ki := Nat.lt_of_not_le hip
      have hgei1 : f₁ i ≤ ki - 1 := by omega
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgei1]
      by_cases kj_lt : kj < f₁ j
      · rw [extendSchedule_y_lt _ _ _ _ _ _ kj_lt]
        have hkj' : x.posIdx j + kj < paths.len j := by omega
        have h1 := hT₁_bound j kj kj_lt
        have hpos := stageTravelTime_pos hx hkj'
        have h02 := hsol₂.y_nonneg i (ki - 1 - f₁ i) (by omega)
        linarith
      · have kj_eq : kj = f₁ j := by omega
        rw [extendSchedule_y_ge _ _ _ _ _ _ kj_eq.symm.le, kj_eq, Nat.sub_self]
        have hnot_i : ¬ prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + ki)) :=
          not_prefixUsesNode_of_gt hgti (by omega)
        have huse_j : prefixUsesNode paths x f₁ j (paths.nodeAt i (x.posIdx i + ki)) :=
          ⟨kj, kj_eq.le, hnode⟩
        rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_i] at hzi
        rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_j] at hzj
        have hzj₂ : sol₂.zSlot j (paths.nodeAt j (x.posIdx j + f₁ j)) l = true :=
          zSlot_tail_of_term hsol₁ hsol₂ (by rw [← kj_eq, hnode]; exact hnt)
            (by rw [← kj_eq, hnode]; exact hl) (by rw [← kj_eq, hnode]; exact hzj)
        have hri : ki - f₁ i < f₂ i := by omega
        have hnj_eq : x'.currentNode paths j = paths.nodeAt j (x.posIdx j + f₁ j) := rfl
        have hnode_j : paths.nodeAt j (x.posIdx j + f₁ j) = paths.nodeAt i (x.posIdx i + ki) := by
          simpa only [kj_eq] using hnode
        have hni_eq : paths.nodeAt i (x'.posIdx i + (ki - f₁ i)) =
            x'.currentNode paths j := by
          rw [hnj_eq, hnode_j, terminalStateOfSchedule_posIdx]; congr 1; omega
        have hnir := hsol₂.node_init_right i j hij rfl
          (by rw [hnj_eq, hnode_j]; exact hnt) (ki - f₁ i) (by omega) hri hni_eq l
          (by rw [hnj_eq, hnode_j]; exact hl) (by rw [hnj_eq, hnode_j]; exact hzi)
          (by rw [hnj_eq]; exact hzj₂)
        have hsub : ki - 1 - f₁ i = (ki - f₁ i) - 1 := by omega
        rw [hsub]
        linarith [hnir.2]
    · have hgti : f₁ i < ki := Nat.lt_of_not_le hip
      have hgtj : f₁ j < kj := Nat.lt_of_not_le hjp
      have hgej : f₁ j ≤ kj := hgtj.le
      have hgei1 : f₁ i ≤ ki - 1 := by omega
      have hnot_i : ¬ prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + ki)) :=
        not_prefixUsesNode_of_gt hgti (by omega)
      have hnot_j : ¬ prefixUsesNode paths x f₁ j (paths.nodeAt i (x.posIdx i + ki)) := by
        rw [← hnode]
        exact not_prefixUsesNode_of_gt hgtj (by omega)
      rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_i] at hzi
      rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_j] at hzj
      rw [extendSchedule_zNode_neither_prefix _ _ _ _ _ _ hnot_i hnot_j] at hzn
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgej, extendSchedule_y_ge _ _ _ _ _ _ hgei1]
      have hri : ki - f₁ i < f₂ i := by omega
      have hrj : kj - f₁ j < f₂ j := by omega
      have hni_eq : paths.nodeAt i (x'.posIdx i + (ki - f₁ i)) =
          paths.nodeAt i (x.posIdx i + ki) := by
        rw [terminalStateOfSchedule_posIdx]; congr 1; omega
      have hnj_eq : paths.nodeAt j (x'.posIdx j + (kj - f₁ j)) =
          paths.nodeAt i (x'.posIdx i + (ki - f₁ i)) := by
        rw [hni_eq, ← hnode, terminalStateOfSchedule_posIdx]; congr 1; omega
      have hnc := (hsol₂.node_conflicts i j hij (ki - f₁ i) (by omega) hri
        (kj - f₁ j) (by omega) hrj hnj_eq (by rw [hni_eq]; exact hnt) l
        (by rw [hni_eq]; exact hl)).2
      rw [hni_eq, hzn, hzi, hzj, boolToReal_def, boolToReal_def] at hnc
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero, sub_self] at hnc
      have hsub : ki - 1 - f₁ i = (ki - f₁ i) - 1 := by omega
      rw [hsub]
      linarith

private lemma extendSchedule_node_init_left {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ shift : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    (hT₁_bound : ∀ i k (hk : k < f₁ i),
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol₁.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₁.y i k + stageTravelTime paths x i k hk' ≤ shift)
    {i j : I} (hij : i < j) (hi : x.atNode i = true)
    (hnt : net.isTerminal (x.currentNode paths i) = false)
    {kj : ℕ} (hkj_pos : 0 < kj) (hkj : kj < f₁ j + f₂ j)
    (hnode : paths.nodeAt j (x.posIdx j + kj) = x.currentNode paths i)
    {l : ℕ} (hl : l < net.slotCount (x.currentNode paths i))
    (hzi : (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i (x.currentNode paths i) l = true)
    (hzj : (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot j (x.currentNode paths i) l = true) :
    0 < f₁ i + f₂ i ∧
      (extendSchedule paths x f₁ sol₁ sol₂ shift).y i 0 ≤
        (extendSchedule paths x f₁ sol₁ sol₂ shift).y j (kj - 1) := by
  set x' := terminalStateOfSchedule paths x f₁ sol₁
  obtain ⟨hxi, h1i, hrem_i⟩ := extendSchedule_horizon_bounds hx hsol₁ hsol₂ i
  obtain ⟨hxj, h1j, hrem_j⟩ := extendSchedule_horizon_bounds hx hsol₁ hsol₂ j
  have huse_i : prefixUsesNode paths x f₁ i (x.currentNode paths i) :=
    ⟨0, Nat.zero_le _, by simp [SystemState.currentNode_def]⟩
  rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_i] at hzi
  by_cases hjp : kj ≤ f₁ j
  · have huse_j : prefixUsesNode paths x f₁ j (x.currentNode paths i) := ⟨kj, hjp, hnode⟩
    rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_j] at hzj
    rcases lt_or_eq_of_le hjp with kj_lt | kj_eq
    · obtain ⟨hfi_pos, hle⟩ := hsol₁.node_init_left i j hij hi hnt kj hkj_pos kj_lt hnode
        l hl hzi hzj
      refine ⟨by omega, ?_⟩
      rw [extendSchedule_y_lt _ _ _ _ _ _ hfi_pos,
        extendSchedule_y_lt _ _ _ _ _ _ (by omega : kj - 1 < f₁ j)]
      exact hle
    · have hfj_pos : 0 < f₁ j := by omega
      have hnode_j : paths.nodeAt j (x.posIdx j + f₁ j) = x.currentNode paths i := by
        simpa only [kj_eq] using hnode
      rcases Nat.eq_zero_or_pos (f₁ i) with hfi0 | hfi_pos
      · exfalso
        have hn_eq : paths.nodeAt i (x.posIdx i + f₁ i) = x.currentNode paths i := by
          simp [hfi0, SystemState.currentNode_def]
        exact hsol₁.node_term_both i j hij (hnode_j.trans hn_eq.symm)
          (by rw [hn_eq]; exact hnt) l (by rw [hn_eq]; exact hl)
          ⟨by rw [hn_eq]; exact hzi, by rw [hn_eq]; exact hzj⟩
      · have hntr := hsol₁.node_term_right i j hij hfj_pos (by rw [hnode_j]; exact hnt) 0
          hfi_pos (by rw [hnode_j, SystemState.currentNode_def, Nat.add_zero]) l
          (by rw [hnode_j]; exact hl) (by rw [hnode_j]; exact hzi) (by rw [hnode_j]; exact hzj)
        refine ⟨by omega, ?_⟩
        rw [extendSchedule_y_lt _ _ _ _ _ _ hfi_pos,
          extendSchedule_y_lt _ _ _ _ _ _ (by omega : kj - 1 < f₁ j)]
        have hj_eq : kj - 1 = f₁ j - 1 := by omega
        rw [hj_eq]
        exact hntr.2
  · have hgtj : f₁ j < kj := Nat.lt_of_not_le hjp
    have hgej1 : f₁ j ≤ kj - 1 := by omega
    have hnot_j : ¬ prefixUsesNode paths x f₁ j (x.currentNode paths i) := by
      rw [← hnode]
      exact not_prefixUsesNode_of_gt hgtj (by omega)
    rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_j] at hzj
    rcases Nat.eq_zero_or_pos (f₁ i) with hfi0 | hfi_pos
    · have hni_eq : x'.currentNode paths i = x.currentNode paths i := by
        simp [x', SystemState.currentNode_def, hfi0]
      have hzi₂ : sol₂.zSlot i (x'.currentNode paths i) l = true := by
        have hz' : sol₁.zSlot i (paths.nodeAt i (x.posIdx i + f₁ i)) l = true := by
          simpa only [SystemState.currentNode_def, hfi0, Nat.add_zero] using hzi
        have h' := zSlot_tail_of_term hsol₁ hsol₂
          (by simpa only [SystemState.currentNode_def, hfi0, Nat.add_zero] using hnt)
          (by simpa only [SystemState.currentNode_def, hfi0, Nat.add_zero] using hl) hz'
        simpa only [x', SystemState.currentNode_def, terminalStateOfSchedule_posIdx] using h'
      have hrj : kj - f₁ j < f₂ j := by omega
      have hnode' : paths.nodeAt j (x'.posIdx j + (kj - f₁ j)) = x'.currentNode paths i := by
        rw [hni_eq, ← hnode, terminalStateOfSchedule_posIdx]; congr 1; omega
      have hnil := hsol₂.node_init_left i j hij rfl (by rw [hni_eq]; exact hnt)
        (kj - f₁ j) (by omega) hrj hnode' l (by rw [hni_eq]; exact hl) hzi₂
        (by rw [hni_eq]; exact hzj)
      refine ⟨by omega, ?_⟩
      rw [extendSchedule_y_ge _ _ _ _ _ _ hfi0.le, extendSchedule_y_ge _ _ _ _ _ _ hgej1,
        hfi0, Nat.sub_zero]
      have hsub : kj - 1 - f₁ j = (kj - f₁ j) - 1 := by omega
      rw [hsub]
      linarith [hnil.2]
    · refine ⟨by omega, ?_⟩
      rw [extendSchedule_y_lt _ _ _ _ _ _ hfi_pos, extendSchedule_y_ge _ _ _ _ _ _ hgej1]
      have h0' : x.posIdx i + 0 < paths.len i := by omega
      have h1 := hT₁_bound i 0 hfi_pos
      have hpos := stageTravelTime_pos hx h0'
      have h02 := hsol₂.y_nonneg j (kj - 1 - f₁ j) (by omega)
      linarith

private lemma extendSchedule_node_init_right {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ shift : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    (hT₁_bound : ∀ i k (hk : k < f₁ i),
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol₁.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₁.y i k + stageTravelTime paths x i k hk' ≤ shift)
    {i j : I} (hij : i < j) (hj : x.atNode j = true)
    (hnt : net.isTerminal (x.currentNode paths j) = false)
    {ki : ℕ} (hki_pos : 0 < ki) (hki : ki < f₁ i + f₂ i)
    (hnode : paths.nodeAt i (x.posIdx i + ki) = x.currentNode paths j)
    {l : ℕ} (hl : l < net.slotCount (x.currentNode paths j))
    (hzi : (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i (x.currentNode paths j) l = true)
    (hzj : (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot j (x.currentNode paths j) l = true) :
    0 < f₁ j + f₂ j ∧
      (extendSchedule paths x f₁ sol₁ sol₂ shift).y j 0 ≤
        (extendSchedule paths x f₁ sol₁ sol₂ shift).y i (ki - 1) := by
  set x' := terminalStateOfSchedule paths x f₁ sol₁
  obtain ⟨hxi, h1i, hrem_i⟩ := extendSchedule_horizon_bounds hx hsol₁ hsol₂ i
  obtain ⟨hxj, h1j, hrem_j⟩ := extendSchedule_horizon_bounds hx hsol₁ hsol₂ j
  have huse_j : prefixUsesNode paths x f₁ j (x.currentNode paths j) :=
    ⟨0, Nat.zero_le _, by simp [SystemState.currentNode_def]⟩
  rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_j] at hzj
  by_cases hip : ki ≤ f₁ i
  · have huse_i : prefixUsesNode paths x f₁ i (x.currentNode paths j) := ⟨ki, hip, hnode⟩
    rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_i] at hzi
    rcases lt_or_eq_of_le hip with ki_lt | ki_eq
    · obtain ⟨hfj_pos, hle⟩ := hsol₁.node_init_right i j hij hj hnt ki hki_pos ki_lt hnode
        l hl hzi hzj
      refine ⟨by omega, ?_⟩
      rw [extendSchedule_y_lt _ _ _ _ _ _ hfj_pos,
        extendSchedule_y_lt _ _ _ _ _ _ (by omega : ki - 1 < f₁ i)]
      exact hle
    · have hfi_pos : 0 < f₁ i := by omega
      have hnode_i : paths.nodeAt i (x.posIdx i + f₁ i) = x.currentNode paths j := by
        simpa only [ki_eq] using hnode
      rcases Nat.eq_zero_or_pos (f₁ j) with hfj0 | hfj_pos
      · exfalso
        have hn_eq : paths.nodeAt j (x.posIdx j + f₁ j) = x.currentNode paths j := by
          simp [hfj0, SystemState.currentNode_def]
        exact hsol₁.node_term_both i j hij (hn_eq.trans hnode_i.symm)
          (by rw [hnode_i]; exact hnt) l (by rw [hnode_i]; exact hl)
          ⟨by rw [hnode_i]; exact hzi, by rw [hnode_i]; exact hzj⟩
      · have hntl := hsol₁.node_term_left i j hij hfi_pos (by rw [hnode_i]; exact hnt) 0
          hfj_pos (by rw [hnode_i, SystemState.currentNode_def, Nat.add_zero]) l
          (by rw [hnode_i]; exact hl) (by rw [hnode_i]; exact hzi) (by rw [hnode_i]; exact hzj)
        refine ⟨by omega, ?_⟩
        rw [extendSchedule_y_lt _ _ _ _ _ _ hfj_pos,
          extendSchedule_y_lt _ _ _ _ _ _ (by omega : ki - 1 < f₁ i)]
        have hi_eq : ki - 1 = f₁ i - 1 := by omega
        rw [hi_eq]
        exact hntl.2
  · have hgti : f₁ i < ki := Nat.lt_of_not_le hip
    have hgei1 : f₁ i ≤ ki - 1 := by omega
    have hnot_i : ¬ prefixUsesNode paths x f₁ i (x.currentNode paths j) := by
      rw [← hnode]
      exact not_prefixUsesNode_of_gt hgti (by omega)
    rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_i] at hzi
    rcases Nat.eq_zero_or_pos (f₁ j) with hfj0 | hfj_pos
    · have hnj_eq : x'.currentNode paths j = x.currentNode paths j := by
        simp [x', SystemState.currentNode_def, hfj0]
      have hzj₂ : sol₂.zSlot j (x'.currentNode paths j) l = true := by
        have hz' : sol₁.zSlot j (paths.nodeAt j (x.posIdx j + f₁ j)) l = true := by
          simpa only [SystemState.currentNode_def, hfj0, Nat.add_zero] using hzj
        have h' := zSlot_tail_of_term hsol₁ hsol₂
          (by simpa only [SystemState.currentNode_def, hfj0, Nat.add_zero] using hnt)
          (by simpa only [SystemState.currentNode_def, hfj0, Nat.add_zero] using hl) hz'
        simpa only [x', SystemState.currentNode_def, terminalStateOfSchedule_posIdx] using h'
      have hri : ki - f₁ i < f₂ i := by omega
      have hnode' : paths.nodeAt i (x'.posIdx i + (ki - f₁ i)) = x'.currentNode paths j := by
        rw [hnj_eq, ← hnode, terminalStateOfSchedule_posIdx]; congr 1; omega
      have hnir := hsol₂.node_init_right i j hij rfl (by rw [hnj_eq]; exact hnt)
        (ki - f₁ i) (by omega) hri hnode' l (by rw [hnj_eq]; exact hl)
        (by rw [hnj_eq]; exact hzi) hzj₂
      refine ⟨by omega, ?_⟩
      rw [extendSchedule_y_ge _ _ _ _ _ _ hfj0.le, extendSchedule_y_ge _ _ _ _ _ _ hgei1,
        hfj0, Nat.sub_zero]
      have hsub : ki - 1 - f₁ i = (ki - f₁ i) - 1 := by omega
      rw [hsub]
      linarith [hnir.2]
    · refine ⟨by omega, ?_⟩
      rw [extendSchedule_y_lt _ _ _ _ _ _ hfj_pos, extendSchedule_y_ge _ _ _ _ _ _ hgei1]
      have h0' : x.posIdx j + 0 < paths.len j := by omega
      have h1 := hT₁_bound j 0 hfj_pos
      have hpos := stageTravelTime_pos hx h0'
      have h02 := hsol₂.y_nonneg i (ki - 1 - f₁ i) (by omega)
      linarith

private lemma extendSchedule_node_term_left {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ shift : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    (hT₁_bound : ∀ i k (hk : k < f₁ i),
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol₁.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₁.y i k + stageTravelTime paths x i k hk' ≤ shift)
    {i j : I} (hij : i < j) (hfi' : 0 < f₁ i + f₂ i)
    (hnt : net.isTerminal (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) = false)
    {kj : ℕ} (hkj : kj < f₁ j + f₂ j)
    (hnode : paths.nodeAt j (x.posIdx j + kj) = paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i)))
    {l : ℕ} (hl : l < net.slotCount (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))))
    (hzi : (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i
      (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) l = true)
    (hzj : (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot j
      (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) l = true) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zNode i j
        (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) = false ∧
      (extendSchedule paths x f₁ sol₁ sol₂ shift).y j kj ≤
        (extendSchedule paths x f₁ sol₁ sol₂ shift).y i ((f₁ i + f₂ i) - 1) := by
  set x' := terminalStateOfSchedule paths x f₁ sol₁
  obtain ⟨hxi, h1i, hrem_i⟩ := extendSchedule_horizon_bounds hx hsol₁ hsol₂ i
  obtain ⟨hxj, h1j, hrem_j⟩ := extendSchedule_horizon_bounds hx hsol₁ hsol₂ j
  rcases Nat.eq_zero_or_pos (f₂ i) with hfi20 | hfi2_pos
  · have hfi_pos : 0 < f₁ i := by omega
    have hfi_eq : f₁ i + f₂ i = f₁ i := by omega
    have huse_i : prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) :=
      ⟨f₁ i, le_rfl, by rw [hfi_eq]⟩
    rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_i] at hzi
    by_cases hjp : kj ≤ f₁ j
    · have huse_j : prefixUsesNode paths x f₁ j
          (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) := ⟨kj, hjp, hnode⟩
      rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_j] at hzj
      rw [extendSchedule_zNode_both_prefix _ _ _ _ _ _ huse_i huse_j]
      have hnt₁ : net.isTerminal (paths.nodeAt i (x.posIdx i + f₁ i)) = false := by
        simpa only [hfi_eq] using hnt
      have hl₁ : l < net.slotCount (paths.nodeAt i (x.posIdx i + f₁ i)) := by
        simpa only [hfi_eq] using hl
      have hzi₁ : sol₁.zSlot i (paths.nodeAt i (x.posIdx i + f₁ i)) l = true := by
        simpa only [hfi_eq] using hzi
      have hzj₁ : sol₁.zSlot j (paths.nodeAt i (x.posIdx i + f₁ i)) l = true := by
        simpa only [hfi_eq] using hzj
      rcases lt_or_eq_of_le hjp with kj_lt | kj_eq
      · have hnode₁ : paths.nodeAt j (x.posIdx j + kj) =
            paths.nodeAt i (x.posIdx i + f₁ i) := by simpa only [hfi_eq] using hnode
        have hntl := hsol₁.node_term_left i j hij hfi_pos hnt₁ kj kj_lt hnode₁ l hl₁ hzi₁ hzj₁
        refine ⟨by simpa only [hfi_eq] using hntl.1, ?_⟩
        rw [extendSchedule_y_lt _ _ _ _ _ _ kj_lt,
          extendSchedule_y_lt _ _ _ _ _ _ (by omega : f₁ i + f₂ i - 1 < f₁ i)]
        have heq_f : f₁ i + f₂ i - 1 = f₁ i - 1 := by omega
        rw [heq_f]
        exact hntl.2
      · exfalso
        have hnode₁ : paths.nodeAt j (x.posIdx j + f₁ j) =
            paths.nodeAt i (x.posIdx i + f₁ i) := by
          simpa only [hfi_eq, kj_eq] using hnode
        exact hsol₁.node_term_both i j hij hnode₁ hnt₁ l hl₁ ⟨hzi₁, hzj₁⟩
    · have hgtj : f₁ j < kj := Nat.lt_of_not_le hjp
      have hnot_j : ¬ prefixUsesNode paths x f₁ j
          (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) := by
        rw [← hnode]
        exact not_prefixUsesNode_of_gt hgtj (by omega)
      rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_j] at hzj
      exfalso
      have hni_eq : x'.currentNode paths i = paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i)) := by
        simp [x', SystemState.currentNode_def, hfi20]
      have hzi₂ : sol₂.zSlot i (x'.currentNode paths i) l = true := by
        rw [hni_eq]
        simpa only [hfi_eq] using zSlot_tail_of_term hsol₁ hsol₂
          (by simpa only [hfi_eq] using hnt) (by simpa only [hfi_eq] using hl)
          (by simpa only [hfi_eq] using hzi)
      have hrj : kj - f₁ j < f₂ j := by omega
      have hnode' : paths.nodeAt j (x'.posIdx j + (kj - f₁ j)) = x'.currentNode paths i := by
        rw [hni_eq, ← hnode, terminalStateOfSchedule_posIdx]; congr 1; omega
      have hnil := hsol₂.node_init_left i j hij rfl (by rw [hni_eq]; exact hnt)
        (kj - f₁ j) (by omega) hrj hnode' l (by rw [hni_eq]; exact hl) hzi₂
        (by rw [hni_eq]; exact hzj)
      omega
  · have hnot_i : ¬ prefixUsesNode paths x f₁ i
        (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) :=
      not_prefixUsesNode_of_gt (by omega) (by omega)
    rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_i] at hzi
    by_cases hjp : kj ≤ f₁ j
    · have huse_j : prefixUsesNode paths x f₁ j
          (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) := ⟨kj, hjp, hnode⟩
      rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_j] at hzj
      rw [extendSchedule_zNode_right_prefix _ _ _ _ _ _ hnot_i huse_j]
      refine ⟨rfl, ?_⟩
      have hgei : f₁ i ≤ f₁ i + f₂ i - 1 := by omega
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgei]
      rcases lt_or_eq_of_le hjp with kj_lt | kj_eq
      · rw [extendSchedule_y_lt _ _ _ _ _ _ kj_lt]
        have h02 := hsol₂.y_nonneg i ((f₁ i + f₂ i - 1) - f₁ i) (by omega)
        have hkj' : x.posIdx j + kj < paths.len j := by omega
        have h1 := hT₁_bound j kj kj_lt
        have hpos := stageTravelTime_pos hx hkj'
        linarith
      · rw [extendSchedule_y_ge _ _ _ _ _ _ kj_eq.symm.le, kj_eq, Nat.sub_self]
        have hnj_eq : x'.currentNode paths j =
            paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i)) := by
          rw [← hnode, SystemState.currentNode_def, terminalStateOfSchedule_posIdx, kj_eq]
        have hni_eq : paths.nodeAt i (x'.posIdx i + f₂ i) =
            paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i)) := by
          rw [terminalStateOfSchedule_posIdx, Nat.add_assoc]
        have hzj₂ : sol₂.zSlot j (paths.nodeAt i (x'.posIdx i + f₂ i)) l = true := by
          rw [hni_eq, ← hnj_eq]
          exact zSlot_tail_of_term hsol₁ hsol₂ (by rw [← kj_eq, hnode]; exact hnt)
            (by rw [← kj_eq, hnode]; exact hl) (by rw [← kj_eq, hnode]; exact hzj)
        have hfj2_pos : 0 < f₂ j := by omega
        have hntl := hsol₂.node_term_left i j hij hfi2_pos (by rw [hni_eq]; exact hnt) 0
          hfj2_pos (by rw [hni_eq, terminalStateOfSchedule_posIdx, Nat.add_zero, ← kj_eq,
            hnode]) l (by rw [hni_eq]; exact hl) (by rw [hni_eq]; exact hzi) hzj₂
        have hi_eq : f₁ i + f₂ i - 1 - f₁ i = f₂ i - 1 := by omega
        rw [hi_eq]
        linarith [hntl.2]
    · have hgtj : f₁ j < kj := Nat.lt_of_not_le hjp
      have hgej : f₁ j ≤ kj := hgtj.le
      have hgei : f₁ i ≤ f₁ i + f₂ i - 1 := by omega
      have hnot_j : ¬ prefixUsesNode paths x f₁ j
          (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) := by
        rw [← hnode]
        exact not_prefixUsesNode_of_gt hgtj (by omega)
      rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_j] at hzj
      rw [extendSchedule_zNode_neither_prefix _ _ _ _ _ _ hnot_i hnot_j]
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgej, extendSchedule_y_ge _ _ _ _ _ _ hgei]
      have hni_eq : paths.nodeAt i (x'.posIdx i + f₂ i) =
          paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i)) := by
        rw [terminalStateOfSchedule_posIdx, Nat.add_assoc]
      have hnode' : paths.nodeAt j (x'.posIdx j + (kj - f₁ j)) =
          paths.nodeAt i (x'.posIdx i + f₂ i) := by
        rw [hni_eq, ← hnode, terminalStateOfSchedule_posIdx]; congr 1; omega
      have hntl := hsol₂.node_term_left i j hij hfi2_pos (by rw [hni_eq]; exact hnt)
        (kj - f₁ j) (by omega) hnode' l (by rw [hni_eq]; exact hl)
        (by rw [hni_eq]; exact hzi) (by rw [hni_eq]; exact hzj)
      have hi_eq : (f₁ i + f₂ i - 1) - f₁ i = f₂ i - 1 := by omega
      rw [hi_eq]
      refine ⟨by simpa only [hni_eq] using hntl.1, by linarith [hntl.2]⟩

private lemma extendSchedule_node_term_right {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ shift : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    (hT₁_bound : ∀ i k (hk : k < f₁ i),
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol₁.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₁.y i k + stageTravelTime paths x i k hk' ≤ shift)
    {i j : I} (hij : i < j) (hfj' : 0 < f₁ j + f₂ j)
    (hnt : net.isTerminal (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))) = false)
    {ki : ℕ} (hki : ki < f₁ i + f₂ i)
    (hnode : paths.nodeAt i (x.posIdx i + ki) = paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j)))
    {l : ℕ} (hl : l < net.slotCount (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))))
    (hzi : (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i
      (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))) l = true)
    (hzj : (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot j
      (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))) l = true) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zNode i j
        (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))) = true ∧
      (extendSchedule paths x f₁ sol₁ sol₂ shift).y i ki ≤
        (extendSchedule paths x f₁ sol₁ sol₂ shift).y j ((f₁ j + f₂ j) - 1) := by
  set x' := terminalStateOfSchedule paths x f₁ sol₁
  obtain ⟨hxi, h1i, hrem_i⟩ := extendSchedule_horizon_bounds hx hsol₁ hsol₂ i
  obtain ⟨hxj, h1j, hrem_j⟩ := extendSchedule_horizon_bounds hx hsol₁ hsol₂ j
  rcases Nat.eq_zero_or_pos (f₂ j) with hfj20 | hfj2_pos
  · have hfj_pos : 0 < f₁ j := by omega
    have hfj_eq : f₁ j + f₂ j = f₁ j := by omega
    have huse_j : prefixUsesNode paths x f₁ j (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))) :=
      ⟨f₁ j, le_rfl, by rw [hfj_eq]⟩
    rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_j] at hzj
    by_cases hip : ki ≤ f₁ i
    · have huse_i : prefixUsesNode paths x f₁ i
          (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))) := ⟨ki, hip, hnode⟩
      rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_i] at hzi
      rw [extendSchedule_zNode_both_prefix _ _ _ _ _ _ huse_i huse_j]
      have hnt₁ : net.isTerminal (paths.nodeAt j (x.posIdx j + f₁ j)) = false := by
        simpa only [hfj_eq] using hnt
      have hl₁ : l < net.slotCount (paths.nodeAt j (x.posIdx j + f₁ j)) := by
        simpa only [hfj_eq] using hl
      have hzi₁ : sol₁.zSlot i (paths.nodeAt j (x.posIdx j + f₁ j)) l = true := by
        simpa only [hfj_eq] using hzi
      have hzj₁ : sol₁.zSlot j (paths.nodeAt j (x.posIdx j + f₁ j)) l = true := by
        simpa only [hfj_eq] using hzj
      rcases lt_or_eq_of_le hip with ki_lt | ki_eq
      · have hnode₁ : paths.nodeAt i (x.posIdx i + ki) =
            paths.nodeAt j (x.posIdx j + f₁ j) := by simpa only [hfj_eq] using hnode
        have hntr := hsol₁.node_term_right i j hij hfj_pos hnt₁ ki ki_lt hnode₁ l hl₁ hzi₁ hzj₁
        refine ⟨by simpa only [hfj_eq] using hntr.1, ?_⟩
        rw [extendSchedule_y_lt _ _ _ _ _ _ ki_lt,
          extendSchedule_y_lt _ _ _ _ _ _ (by omega : f₁ j + f₂ j - 1 < f₁ j)]
        have heq_f : f₁ j + f₂ j - 1 = f₁ j - 1 := by omega
        rw [heq_f]
        exact hntr.2
      · exfalso
        have hnode₁ : paths.nodeAt j (x.posIdx j + f₁ j) =
            paths.nodeAt i (x.posIdx i + f₁ i) := by
          simpa only [hfj_eq, ki_eq] using hnode.symm
        exact hsol₁.node_term_both i j hij hnode₁ (by rw [← hnode₁]; exact hnt₁) l
          (by rw [← hnode₁]; exact hl₁) ⟨by rw [← hnode₁]; exact hzi₁, by rw [← hnode₁]; exact hzj₁⟩
    · have hgti : f₁ i < ki := Nat.lt_of_not_le hip
      have hnot_i : ¬ prefixUsesNode paths x f₁ i
          (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))) := by
        rw [← hnode]
        exact not_prefixUsesNode_of_gt hgti (by omega)
      rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_i] at hzi
      exfalso
      have hnj_eq : x'.currentNode paths j = paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j)) := by
        simp [x', SystemState.currentNode_def, hfj20]
      have hzj₂ : sol₂.zSlot j (x'.currentNode paths j) l = true := by
        rw [hnj_eq]
        simpa only [hfj_eq] using zSlot_tail_of_term hsol₁ hsol₂
          (by simpa only [hfj_eq] using hnt) (by simpa only [hfj_eq] using hl)
          (by simpa only [hfj_eq] using hzj)
      have hri : ki - f₁ i < f₂ i := by omega
      have hnode' : paths.nodeAt i (x'.posIdx i + (ki - f₁ i)) = x'.currentNode paths j := by
        rw [hnj_eq, ← hnode, terminalStateOfSchedule_posIdx]; congr 1; omega
      have hnir := hsol₂.node_init_right i j hij rfl (by rw [hnj_eq]; exact hnt)
        (ki - f₁ i) (by omega) hri hnode' l (by rw [hnj_eq]; exact hl)
        (by rw [hnj_eq]; exact hzi) hzj₂
      omega
  · have hnot_j : ¬ prefixUsesNode paths x f₁ j
        (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))) :=
      not_prefixUsesNode_of_gt (by omega) (by omega)
    rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_j] at hzj
    by_cases hip : ki ≤ f₁ i
    · have huse_i : prefixUsesNode paths x f₁ i
          (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))) := ⟨ki, hip, hnode⟩
      rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_i] at hzi
      rw [extendSchedule_zNode_left_prefix _ _ _ _ _ _ huse_i hnot_j]
      refine ⟨rfl, ?_⟩
      have hgej : f₁ j ≤ f₁ j + f₂ j - 1 := by omega
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgej]
      rcases lt_or_eq_of_le hip with ki_lt | ki_eq
      · rw [extendSchedule_y_lt _ _ _ _ _ _ ki_lt]
        have h02 := hsol₂.y_nonneg j ((f₁ j + f₂ j - 1) - f₁ j) (by omega)
        have hki' : x.posIdx i + ki < paths.len i := by omega
        have h1 := hT₁_bound i ki ki_lt
        have hpos := stageTravelTime_pos hx hki'
        linarith
      · rw [extendSchedule_y_ge _ _ _ _ _ _ ki_eq.symm.le, ki_eq, Nat.sub_self]
        have hni_eq : x'.currentNode paths i =
            paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j)) := by
          rw [← hnode, SystemState.currentNode_def, terminalStateOfSchedule_posIdx, ki_eq]
        have hnj_eq : paths.nodeAt j (x'.posIdx j + f₂ j) =
            paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j)) := by
          rw [terminalStateOfSchedule_posIdx, Nat.add_assoc]
        have hzi₂ : sol₂.zSlot i (paths.nodeAt j (x'.posIdx j + f₂ j)) l = true := by
          rw [hnj_eq, ← hni_eq]
          exact zSlot_tail_of_term hsol₁ hsol₂ (by rw [← ki_eq, hnode]; exact hnt)
            (by rw [← ki_eq, hnode]; exact hl) (by rw [← ki_eq, hnode]; exact hzi)
        have hfi2_pos : 0 < f₂ i := by omega
        have hntr := hsol₂.node_term_right i j hij hfj2_pos (by rw [hnj_eq]; exact hnt) 0
          hfi2_pos (by rw [hnj_eq, terminalStateOfSchedule_posIdx, Nat.add_zero, ← ki_eq,
            hnode]) l (by rw [hnj_eq]; exact hl) hzi₂ (by rw [hnj_eq]; exact hzj)
        have hj_eq : f₁ j + f₂ j - 1 - f₁ j = f₂ j - 1 := by omega
        rw [hj_eq]
        linarith [hntr.2]
    · have hgti : f₁ i < ki := Nat.lt_of_not_le hip
      have hgei : f₁ i ≤ ki := hgti.le
      have hgej : f₁ j ≤ f₁ j + f₂ j - 1 := by omega
      have hnot_i : ¬ prefixUsesNode paths x f₁ i
          (paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j))) := by
        rw [← hnode]
        exact not_prefixUsesNode_of_gt hgti (by omega)
      rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_i] at hzi
      rw [extendSchedule_zNode_neither_prefix _ _ _ _ _ _ hnot_i hnot_j]
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgei, extendSchedule_y_ge _ _ _ _ _ _ hgej]
      have hnj_eq : paths.nodeAt j (x'.posIdx j + f₂ j) =
          paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j)) := by
        rw [terminalStateOfSchedule_posIdx, Nat.add_assoc]
      have hnode' : paths.nodeAt i (x'.posIdx i + (ki - f₁ i)) =
          paths.nodeAt j (x'.posIdx j + f₂ j) := by
        rw [hnj_eq, ← hnode, terminalStateOfSchedule_posIdx]; congr 1; omega
      have hntr := hsol₂.node_term_right i j hij hfj2_pos (by rw [hnj_eq]; exact hnt)
        (ki - f₁ i) (by omega) hnode' l (by rw [hnj_eq]; exact hl)
        (by rw [hnj_eq]; exact hzi) (by rw [hnj_eq]; exact hzj)
      have hj_eq : (f₁ j + f₂ j - 1) - f₁ j = f₂ j - 1 := by omega
      rw [hj_eq]
      refine ⟨by simpa only [hnj_eq] using hntr.1, by linarith [hntr.2]⟩

private lemma extendSchedule_node_term_both {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ shift : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    {i j : I} (hij : i < j)
    (hnode : paths.nodeAt j (x.posIdx j + (f₁ j + f₂ j)) =
      paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i)))
    (hnt : net.isTerminal (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) = false)
    {l : ℕ} (hl : l < net.slotCount (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))))
    (hboth : (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i
        (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) l = true ∧
      (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot j
        (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) l = true) :
    False := by
  set x' := terminalStateOfSchedule paths x f₁ sol₁
  obtain ⟨hxi, h1i, hrem_i⟩ := extendSchedule_horizon_bounds hx hsol₁ hsol₂ i
  obtain ⟨hxj, h1j, hrem_j⟩ := extendSchedule_horizon_bounds hx hsol₁ hsol₂ j
  obtain ⟨hzi, hzj⟩ := hboth
  rcases Nat.eq_zero_or_pos (f₂ i) with hfi20 | hfi2_pos <;>
      rcases Nat.eq_zero_or_pos (f₂ j) with hfj20 | hfj2_pos
  · have hfi_eq : f₁ i + f₂ i = f₁ i := by omega
    have hfj_eq : f₁ j + f₂ j = f₁ j := by omega
    have huse_i : prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) :=
      ⟨f₁ i, le_rfl, by rw [hfi_eq]⟩
    have huse_j : prefixUsesNode paths x f₁ j (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) :=
      ⟨f₁ j, le_rfl, by rw [← hnode, hfj_eq]⟩
    rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_i] at hzi
    rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_j] at hzj
    have hnode₁ : paths.nodeAt j (x.posIdx j + f₁ j) = paths.nodeAt i (x.posIdx i + f₁ i) := by
      simpa only [hfi_eq, hfj_eq] using hnode
    exact hsol₁.node_term_both i j hij hnode₁ (by simpa only [hfi_eq] using hnt) l
      (by simpa only [hfi_eq] using hl)
      ⟨by simpa only [hfi_eq] using hzi, by simpa only [hfi_eq] using hzj⟩
  · have hfi_eq : f₁ i + f₂ i = f₁ i := by omega
    have huse_i : prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) :=
      ⟨f₁ i, le_rfl, by rw [hfi_eq]⟩
    have hnot_j : ¬ prefixUsesNode paths x f₁ j
        (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) := by
      rw [← hnode]
      exact not_prefixUsesNode_of_gt (by omega) (by omega)
    rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_i] at hzi
    rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_j] at hzj
    have hni_eq : paths.nodeAt i (x'.posIdx i + f₂ i) =
        paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i)) := by
      simp only [x', terminalStateOfSchedule_posIdx, hfi20, Nat.add_zero]
    have hnj_eq : paths.nodeAt j (x'.posIdx j + f₂ j) = paths.nodeAt i (x'.posIdx i + f₂ i) := by
      rw [hni_eq, ← hnode, terminalStateOfSchedule_posIdx, Nat.add_assoc]
    have hzi₂ : sol₂.zSlot i (paths.nodeAt i (x'.posIdx i + f₂ i)) l = true := by
      rw [hni_eq]
      have h' := zSlot_tail_of_term hsol₁ hsol₂
        (by simpa only [hfi_eq] using hnt) (by simpa only [hfi_eq] using hl)
        (by simpa only [hfi_eq] using hzi)
      simpa only [hfi_eq] using h'
    exact hsol₂.node_term_both i j hij hnj_eq (by rw [hni_eq]; exact hnt) l
      (by rw [hni_eq]; exact hl) ⟨hzi₂, by rw [hni_eq]; exact hzj⟩
  · have hfj_eq : f₁ j + f₂ j = f₁ j := by omega
    have hnot_i : ¬ prefixUsesNode paths x f₁ i
        (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) :=
      not_prefixUsesNode_of_gt (by omega) (by omega)
    have huse_j : prefixUsesNode paths x f₁ j
        (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) :=
      ⟨f₁ j, le_rfl, by rw [← hnode, hfj_eq]⟩
    rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_i] at hzi
    rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse_j] at hzj
    have hni_eq : paths.nodeAt i (x'.posIdx i + f₂ i) =
        paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i)) := by
      rw [terminalStateOfSchedule_posIdx, Nat.add_assoc]
    have hnj_eq : paths.nodeAt j (x'.posIdx j + f₂ j) = paths.nodeAt i (x'.posIdx i + f₂ i) := by
      rw [hni_eq, ← hnode]
      simp only [x', terminalStateOfSchedule_posIdx, hfj20, Nat.add_zero]
    have hzj₂ : sol₂.zSlot j (paths.nodeAt i (x'.posIdx i + f₂ i)) l = true := by
      rw [hni_eq, ← hnode]
      have h' := zSlot_tail_of_term hsol₁ hsol₂ (by rw [← hfj_eq, hnode]; exact hnt)
        (by rw [← hfj_eq, hnode]; exact hl) (by rw [← hfj_eq, hnode]; exact hzj)
      simpa only [hfj_eq] using h'
    exact hsol₂.node_term_both i j hij hnj_eq (by rw [hni_eq]; exact hnt) l
      (by rw [hni_eq]; exact hl) ⟨by rw [hni_eq]; exact hzi, hzj₂⟩
  · have hnot_i : ¬ prefixUsesNode paths x f₁ i
        (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) :=
      not_prefixUsesNode_of_gt (by omega) (by omega)
    have hnot_j : ¬ prefixUsesNode paths x f₁ j
        (paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i))) := by
      rw [← hnode]
      exact not_prefixUsesNode_of_gt (by omega) (by omega)
    rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_i] at hzi
    rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot_j] at hzj
    have hni_eq : paths.nodeAt i (x'.posIdx i + f₂ i) =
        paths.nodeAt i (x.posIdx i + (f₁ i + f₂ i)) := by
      rw [terminalStateOfSchedule_posIdx, Nat.add_assoc]
    have hnj_eq : paths.nodeAt j (x'.posIdx j + f₂ j) = paths.nodeAt i (x'.posIdx i + f₂ i) := by
      rw [hni_eq, ← hnode, terminalStateOfSchedule_posIdx, Nat.add_assoc]
    exact hsol₂.node_term_both i j hij hnj_eq (by rw [hni_eq]; exact hnt) l
      (by rw [hni_eq]; exact hl) ⟨by rw [hni_eq]; exact hzi, by rw [hni_eq]; exact hzj⟩

private lemma isFeasibleSchedule_extendSchedule_aux {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ shift T₂ : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    (hshift_nonneg : 0 ≤ shift)
    (hT₁_bound : ∀ i k (hk : k < f₁ i),
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol₁.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₁.y i k + stageTravelTime paths x i k hk' ≤ shift)
    (hT₂_nonneg : 0 ≤ T₂)
    (hT₂_bound : ∀ i r (hr : r < f₂ i),
      have hr' : (terminalStateOfSchedule paths x f₁ sol₁).posIdx i + r < paths.len i := by
        have := (hsol₂.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₂.y i r + stageTravelTime paths (terminalStateOfSchedule paths x f₁ sol₁) i r hr' ≤ T₂) :
    IsFeasibleSchedule paths x (fun i ↦ f₁ i + f₂ i) (shift + T₂)
      (extendSchedule paths x f₁ sol₁ sol₂ shift) := by
  let x' := terminalStateOfSchedule paths x f₁ sol₁
  let f' : I → ℕ := fun i ↦ f₁ i + f₂ i
  let sol := extendSchedule paths x f₁ sol₁ sol₂ shift
  have hf'_valid : IsHorizonFor paths x (fun i ↦ f₁ i + f₂ i) :=
    extendSchedule_horizon_valid hx hsol₁ hsol₂
  have hbnd : ∀ p, x.posIdx p ≤ paths.len p ∧ f₁ p ≤ paths.len p - x.posIdx p ∧
      f₁ p + f₂ p ≤ paths.len p - x.posIdx p :=
    fun p ↦ extendSchedule_horizon_bounds hx hsol₁ hsol₂ p
  have hM_nonneg : 0 ≤ shift + T₂ := by linarith
  have hy_nonneg : ∀ i k, k < f₁ i + f₂ i → 0 ≤ sol.y i k := fun i k hk ↦ by
    by_cases hkf : k < f₁ i
    · rw [extendSchedule_y_lt _ _ _ _ _ _ hkf]
      exact hsol₁.y_nonneg i k hkf
    · have hge : f₁ i ≤ k := Nat.le_of_not_lt hkf
      rw [extendSchedule_y_ge _ _ _ _ _ _ hge]
      have h02 := hsol₂.y_nonneg i (k - f₁ i) (by omega)
      linarith
  have hinit_y : ∀ i, x.atNode i = false → 0 < f₁ i + f₂ i → sol.y i 0 = 0 := fun i hi _ ↦ by
    have hfi : 0 < f₁ i := (hsol₁.horizon_valid i).2 hi
    rw [extendSchedule_y_lt _ _ _ _ _ _ hfi]
    exact hsol₁.init_y0 i hi hfi
  have hseq : ∀ i k (hk : k + 1 < f₁ i + f₂ i),
      have hlt : x.posIdx i + k < paths.len i := by
        have := hbnd i; omega
      sol.y i k + stageTravelTime paths x i k hlt ≤ sol.y i (k + 1) := fun i k hk ↦ by
    have hlt : x.posIdx i + k < paths.len i := by
      have := hbnd i; omega
    by_cases hk1 : k + 1 < f₁ i
    · have hk0 : k < f₁ i := by omega
      rw [extendSchedule_y_lt _ _ _ _ _ _ hk0, extendSchedule_y_lt _ _ _ _ _ _ hk1]
      exact hsol₁.sequentiality i k hk1
    · by_cases hk0 : k < f₁ i
      · have heq : k + 1 = f₁ i := by omega
        have hge : f₁ i ≤ k + 1 := heq.symm.le
        rw [extendSchedule_y_lt _ _ _ _ _ _ hk0, extendSchedule_y_ge _ _ _ _ _ _ hge, heq,
          Nat.sub_self]
        have h1 := hT₁_bound i k hk0
        have h2 : 0 ≤ sol₂.y i 0 := hsol₂.y_nonneg i 0 (by omega)
        linarith
      · have hge0 : f₁ i ≤ k := Nat.le_of_not_lt hk0
        have hge1 : f₁ i ≤ k + 1 := by omega
        rw [extendSchedule_y_ge _ _ _ _ _ _ hge0, extendSchedule_y_ge _ _ _ _ _ _ hge1]
        have hsub : k + 1 - f₁ i = (k - f₁ i) + 1 := by omega
        rw [hsub]
        have hk2 : (k - f₁ i) + 1 < f₂ i := by omega
        have hlt2 : x'.posIdx i + (k - f₁ i) < paths.len i := by
          have := (hsol₂.horizon_valid i).1
          rw [remLen_def, terminalStateOfSchedule_posIdx] at this
          dsimp only [x']; rw [terminalStateOfSchedule_posIdx]; have := hbnd i; omega
        have hseq2 := hsol₂.sequentiality i (k - f₁ i) hk2
        have htr := extendSchedule_stageTravelTime hx hsol₁ hge0 hlt hlt2
        change shift + sol₂.y i (k - f₁ i) + stageTravelTime paths x i k hlt ≤
          shift + sol₂.y i (k - f₁ i + 1)
        rw [htr]
        linarith
  exact isFeasibleSchedule_of_bigM_bound hf'_valid hy_nonneg hinit_y hseq
    (fun i j hij ki hki kj hkj e hc ↦ by
      have hki' : x.posIdx i + ki < paths.len i := by have := hbnd i; omega
      have hkj' : x.posIdx j + kj < paths.len j := by have := hbnd j; omega
      exact extendSchedule_hedge hx hsol₁ hsol₂ hT₁_bound hT₂_nonneg hT₂_bound hij hki hkj
        hki' hkj' hc)
    (fun i j hij hi _ kj hkj e hc ↦ by
      have hfi : 0 < f₁ i := (hsol₁.horizon_valid i).2 hi
      have hkj' : x.posIdx j + kj < paths.len j := by have := hbnd j; omega
      have hc_edges := (TrainPaths.edgesConflict_iff paths).mp hc
      have huse_i : prefixUsesEdge paths x f₁ i e :=
        ⟨0, hfi, (by have := hbnd i; omega), by simpa using hc_edges.1⟩
      by_cases hpj : kj < f₁ j
      · have huse_j : prefixUsesEdge paths x f₁ j e := ⟨kj, hpj, hkj', hc_edges.2.1⟩
        rw [extendSchedule_zEdge_both_prefix _ _ _ _ _ _ huse_i huse_j]
        exact hsol₁.init_edge_left i j hij hi hfi kj hpj e hc
      · have hnot_j : ¬ prefixUsesEdge paths x f₁ j e := by
          simpa only [hc_edges.2.1] using not_prefixUsesEdge_of_ge (Nat.le_of_not_lt hpj) hkj'
        exact extendSchedule_zEdge_left_prefix _ _ _ _ _ _ huse_i hnot_j)
    (fun i j hij hj _ ki hki e hc ↦ by
      have hfj : 0 < f₁ j := (hsol₁.horizon_valid j).2 hj
      have hki' : x.posIdx i + ki < paths.len i := by have := hbnd i; omega
      have hc_edges := (TrainPaths.edgesConflict_iff paths).mp hc
      have huse_j : prefixUsesEdge paths x f₁ j e :=
        ⟨0, hfj, (by have := hbnd j; omega), by simpa using hc_edges.2.1⟩
      by_cases hpi : ki < f₁ i
      · have huse_i : prefixUsesEdge paths x f₁ i e := ⟨ki, hpi, hki', hc_edges.1⟩
        rw [extendSchedule_zEdge_both_prefix _ _ _ _ _ _ huse_i huse_j]
        exact hsol₁.init_edge_right i j hij hj hfj ki hpi e hc
      · have hnot_i : ¬ prefixUsesEdge paths x f₁ i e := by
          simpa only [hc_edges.1] using not_prefixUsesEdge_of_ge (Nat.le_of_not_lt hpi) hki'
        exact extendSchedule_zEdge_right_prefix _ _ _ _ _ _ hnot_i huse_j)
    (fun i k hk hnt ↦ by
      set n := paths.nodeAt i (x.posIdx i + k)
      by_cases hkp : k ≤ f₁ i
      · have huse : prefixUsesNode paths x f₁ i n := ⟨k, hkp, rfl⟩
        obtain ⟨l, hl, huniq⟩ := hsol₁.slot_unique i k hkp hnt
        refine ⟨l, ⟨hl.1, ?_⟩, fun l' hl' ↦ huniq l' ⟨hl'.1, ?_⟩⟩
        · rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse]; exact hl.2
        · have hz := hl'.2
          change (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i n l' = true at hz
          rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse] at hz
          exact hz
      · have hgt : f₁ i < k := Nat.lt_of_not_le hkp
        have hbi := hbnd i
        have hnot : ¬ prefixUsesNode paths x f₁ i n :=
          not_prefixUsesNode_of_gt hgt (by omega)
        have hr : k - f₁ i ≤ f₂ i := by omega
        have hn_eq : paths.nodeAt i (x'.posIdx i + (k - f₁ i)) = n := by
          dsimp only [n]
          rw [terminalStateOfSchedule_posIdx]
          congr 1
          omega
        obtain ⟨l, hl, huniq⟩ := hsol₂.slot_unique i (k - f₁ i) hr (by rw [hn_eq]; exact hnt)
        rw [hn_eq] at hl huniq
        refine ⟨l, ⟨hl.1, ?_⟩, fun l' hl' ↦ huniq l' ⟨hl'.1, ?_⟩⟩
        · rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot]; exact hl.2
        · have hz := hl'.2
          change (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i n l' = true at hz
          rw [extendSchedule_zSlot_suffix _ _ _ _ _ _ hnot] at hz
          exact hz)
    (fun i hi hnt ↦ by
      have huse : prefixUsesNode paths x f₁ i (x.currentNode paths i) :=
        ⟨0, Nat.zero_le _, by simp [SystemState.currentNode_def]⟩
      change (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i
          (x.currentNode paths i) (x.slot i) = true
      rw [extendSchedule_zSlot_prefix _ _ _ _ _ _ huse]
      exact hsol₁.init_slot i hi hnt)
    (fun i j hij hi hnt kj hkj_pos hkj hnode ↦ by
      have huse_i : prefixUsesNode paths x f₁ i (x.currentNode paths i) :=
        ⟨0, Nat.zero_le _, by simp [SystemState.currentNode_def]⟩
      by_cases hjp : kj ≤ f₁ j
      · have huse_j : prefixUsesNode paths x f₁ j (x.currentNode paths i) := ⟨kj, hjp, hnode⟩
        rw [extendSchedule_zNode_both_prefix _ _ _ _ _ _ huse_i huse_j]
        exact hsol₁.init_node_left i j hij hi hnt kj hkj_pos hjp hnode
      · have hbj := hbnd j
        have hnot_j : ¬ prefixUsesNode paths x f₁ j (x.currentNode paths i) := by
          rw [← hnode]
          exact not_prefixUsesNode_of_gt (Nat.lt_of_not_le hjp) (by omega)
        exact extendSchedule_zNode_left_prefix _ _ _ _ _ _ huse_i hnot_j)
    (fun i j hij hj hnt ki hki_pos hki hnode ↦ by
      have huse_j : prefixUsesNode paths x f₁ j (x.currentNode paths j) :=
        ⟨0, Nat.zero_le _, by simp [SystemState.currentNode_def]⟩
      by_cases hip : ki ≤ f₁ i
      · have huse_i : prefixUsesNode paths x f₁ i (x.currentNode paths j) := ⟨ki, hip, hnode⟩
        rw [extendSchedule_zNode_both_prefix _ _ _ _ _ _ huse_i huse_j]
        exact hsol₁.init_node_right i j hij hj hnt ki hki_pos hip hnode
      · have hbi := hbnd i
        have hnot_i : ¬ prefixUsesNode paths x f₁ i (x.currentNode paths j) := by
          rw [← hnode]
          exact not_prefixUsesNode_of_gt (Nat.lt_of_not_le hip) (by omega)
        exact extendSchedule_zNode_right_prefix _ _ _ _ _ _ hnot_i huse_j)
    (fun i j hij ki hki_pos hki kj hkj_pos hkj hnode hnt l hl ↦
      extendSchedule_node_conflicts hx hsol₁ hsol₂ hT₁_bound hT₂_nonneg hT₂_bound hij
        hki_pos hki hkj_pos hkj hnode hnt hl)
    hM_nonneg
    (fun i j hij hi hnt kj hkj_pos hkj hnode l hl hzi hzj ↦
      extendSchedule_node_init_left hx hsol₁ hsol₂ hT₁_bound hij hi hnt hkj_pos hkj hnode hl
        hzi hzj)
    (fun i j hij hj hnt ki hki_pos hki hnode l hl hzi hzj ↦
      extendSchedule_node_init_right hx hsol₁ hsol₂ hT₁_bound hij hj hnt hki_pos hki hnode hl
        hzi hzj)
    (fun i j hij hfi' hnt kj hkj hnode l hl hzi hzj ↦
      extendSchedule_node_term_left hx hsol₁ hsol₂ hT₁_bound hij hfi' hnt hkj hnode hl hzi hzj)
    (fun i j hij hfj' hnt ki hki hnode l hl hzi hzj ↦
      extendSchedule_node_term_right hx hsol₁ hsol₂ hT₁_bound hij hfj' hnt hki hnode hl hzi hzj)
    (fun i j hij hnode hnt l hl hboth ↦
      extendSchedule_node_term_both hx hsol₁ hsol₂ hij hnode hnt hl hboth)

/-- Concatenation of a feasible prefix schedule `sol₁` on `\mathcal{P}(x, f₁)` with a feasible
tail schedule `sol₂` on `\mathcal{P}(terminalStateOfSchedule paths x f₁ sol₁, f₂)` delayed past
all arrival times of `sol₁` yields a feasible schedule for `\mathcal{P}(x, fun i ↦ f₁ i + f₂ i)`. -/
theorem isFeasibleSchedule_extendSchedule {I N E : Type*} [Finite I] [LinearOrder I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂) :
    ∃ M shift : ℝ, 0 ≤ shift ∧
      (∀ i k, k < f₁ i → sol₁.y i k ≤ shift) ∧
      IsFeasibleSchedule paths x (fun i ↦ f₁ i + f₂ i) M
        (extendSchedule paths x f₁ sol₁ sol₂ shift) := by
  classical
  let _instF : Fintype I := Fintype.ofFinite I
  obtain ⟨T₁, hT₁_nonneg, hT₁_bound⟩ := y_le_arr_of_isFeasible hx hsol₁
  have hx'_valid : IsValidState paths (terminalStateOfSchedule paths x f₁ sol₁) := {
    posIdx_le := fun i ↦ by
      have h1 := (hsol₁.horizon_valid i).1; have h2 := hx.posIdx_le i
      rw [remLen_def] at h1; simp only [terminalStateOfSchedule_posIdx]; omega
    atNode_spec := fun i _ ↦
      ⟨rfl, fun hn ↦ (terminalStateOfSchedule_slot_spec hsol₁ i hn).1⟩
    onEdge_spec := fun i h ↦ by simp at h
    slots_disjoint := fun i j hij _ _ hnode hterm hslot ↦ by
      simp only [terminalStateOfSchedule_currentNode] at hnode hterm
      have hsi := terminalStateOfSchedule_slot_spec hsol₁ i hterm
      have hsj := terminalStateOfSchedule_slot_spec hsol₁ j (by rw [← hnode]; exact hterm)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hsol₁.node_term_both i j hlt hnode.symm hterm _ hsi.1
          ⟨hsi.2, by rw [hnode, hslot]; exact hsj.2⟩
      · exact hsol₁.node_term_both j i hgt hnode (by rw [← hnode]; exact hterm) _
          (by rw [← hnode]; exact hsi.1)
          ⟨by rw [hslot]; exact hsj.2, by rw [← hnode]; exact hsi.2⟩
    edges_disjoint := fun i _ h ↦ by simp at h
  }
  obtain ⟨T₂, hT₂_nonneg, hT₂_bound⟩ := y_le_arr_of_isFeasible hx'_valid hsol₂
  refine ⟨T₁ + T₂, T₁, hT₁_nonneg, fun i k hk ↦ ?_,
    isFeasibleSchedule_extendSchedule_aux hx hsol₁ hsol₂ hT₁_nonneg hT₁_bound hT₂_nonneg hT₂_bound⟩
  have hk' : x.posIdx i + k < paths.len i := by
    have := (hsol₁.horizon_valid i).1; rw [remLen_def] at this; omega
  have hpos := stageTravelTime_pos hx hk'
  linarith [hT₁_bound i k hk]

end MainExtension

end Papers.arxiv_2105_03924
