module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Chromý, Markus Sinnl, "On Solving the
   Minimum Common String Partition Problem by Decision Diagrams", arXiv:2110.05168,
   https://arxiv.org/abs/2110.05168. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05168.DecisionDiagram
public import Papers.arxiv_2110_05168.ExactDD
public import Papers.arxiv_2110_05168.MCSP
public import Papers.arxiv_2110_05168.RestrictedDD

import Mathlib.Tactic.Common

/-!
# Concrete Paper Examples, Example 2 Disproof/Repair, and Sharpness Witnesses

This module formalizes the concrete examples from Chromý and Sinnl (`arXiv:2110.05168`), together
with formal witnesses establishing sharpness and joint non-vacuity of the main theorems:

- **Example 1 (``, `main.tex:80-83`)**: `s₁ = GAGACTA`, `s₂ = AACTGAG` over the
  DNA alphabet `{A, C, G, T}`, verifying relatedness, trivial partition size `7`, optimality of
  `{A, ACT, GAG}` (`mcspOptVal = 3`), and exact recovery by Algorithm 1 at `W = 1` and exact mode.
- **Example 2 (`main.tex:172-174`)**: public disproof `ex2_printed_bi_invalid` showing that the
  printed tuple `b_i = (2, 5, 2)` is not a valid block (`s₁[2:4] = GA ≠ AG = s₂[5:7]`), followed
  by full verification of the repaired tuple `b_i = (2, 4, 2)` matching the underlined `GA` in
  `s₂` along with `b_j = (3, 1, 3)` (`ACT`) and `b_ℓ = (0, 4, 3)` (`GAG`) and their exact
  overlap relations.
- **Theorem 1 unmatched-multiset non-uniqueness witness**: on `s₁ = s₂ = AGAG`, two distinct
  `r`-`T` paths in `mcspExactDD` of weight `2` represent the same multiset partition `{AG, AG}`,
  showing that 1-to-1 path uniqueness holds at the matched-block / Boolean level
  (`mcspExactDD_path_equiv_sol`).
- **Width-1 greedy suboptimality sharpness witness**: on `s₁ = [1, 2, 1, 1, 2, 0]` and
  `s₂ = [2, 0, 1, 1, 1, 2]`, `mcspOptVal = 3`, `alg1Exact = 3`, `alg1UpperBound (W := 2) = 3`,
  and `alg1UpperBound (W := 1) = 4`, witnessing `3 = opt = W₂ < W₁ = 4` together with joint
  non-vacuity of the exact and restricted DD theorems.
-/

public section

namespace Papers.arxiv_2110_05168

open Cslib

/-! ## Shared Helper: Ruling Out Size-2 Common String Partitions -/

private lemma commonStringPartition_size_ge_three {α : Type*}
    {s₁ s₂ : List α} (hne : s₁ ≠ s₂) (hs₁ : s₁ ≠ [])
    (hrot : ∀ k : ℕ, k ≤ s₁.length → s₁.drop k ++ s₁.take k ≠ s₂)
    (P : CommonStringPartition s₁ s₂) :
    3 ≤ P.size := by
  by_contra hlt
  have hle : P.size ≤ 2 := by omega
  have hperm : P.p₁.parts.Perm P.p₂.parts := Multiset.coe_eq_coe.mp P.multiset_eq
  cases hp1 : P.p₁.parts with
  | nil =>
    have hf := P.p₁.flatten_eq
    rw [hp1] at hf
    exact hs₁ hf.symm
  | cons u tl =>
    cases tl with
    | nil =>
      rw [hp1] at hperm
      have hp2 : P.p₂.parts = [u] := List.perm_singleton.mp hperm.symm
      have hf1 := P.p₁.flatten_eq
      have hf2 := P.p₂.flatten_eq
      rw [hp1, List.flatten_singleton] at hf1
      rw [hp2, List.flatten_singleton] at hf2
      exact hne (hf1.symm.trans hf2)
    | cons v tl2 =>
      cases tl2 with
      | nil =>
        rw [hp1] at hperm
        have hcases : P.p₂.parts = [u, v] ∨ P.p₂.parts = [v, u] := by
          have hlen2 : P.p₂.parts.length = 2 := by
            simpa using hperm.length_eq.symm
          cases hp2 : P.p₂.parts with
          | nil => simp [hp2] at hlen2
          | cons a rest =>
            cases rest with
            | nil => simp [hp2] at hlen2
            | cons b rest2 =>
              cases rest2 with
              | nil =>
                rw [hp2] at hperm
                have ha : a ∈ [u, v] := hperm.symm.subset (List.mem_cons_self ..)
                rcases List.mem_pair.mp ha with hau | hav
                · subst hau
                  left
                  have hsub : [b].Perm [v] := hperm.symm.cons_inv
                  have hb : b = v := by simpa using List.perm_singleton.mp hsub
                  subst hb; rfl
                · subst hav
                  right
                  have hperm' : [a, b].Perm [a, u] :=
                    hperm.symm.trans (List.Perm.swap a u [])
                  have hsub : [b].Perm [u] := hperm'.cons_inv
                  have hb : b = u := by simpa using List.perm_singleton.mp hsub
                  subst hb; rfl
              | cons _ _ => simp [hp2] at hlen2
        have hf1 : u ++ v = s₁ := by
          have hf := P.p₁.flatten_eq
          rw [hp1] at hf
          simpa using hf
        rcases hcases with hp2 | hp2
        · have hf2 : u ++ v = s₂ := by
            have hf := P.p₂.flatten_eq
            rw [hp2] at hf
            simpa using hf
          exact hne (hf1.symm.trans hf2)
        · have hf2 : v ++ u = s₂ := by
            have hf := P.p₂.flatten_eq
            rw [hp2] at hf
            simpa using hf
          have hkle : u.length ≤ s₁.length := by
            rw [← hf1, List.length_append]; omega
          have hu_eq : s₁.take u.length = u := by
            rw [← hf1, List.take_left]
          have hv_eq : s₁.drop u.length = v := by
            rw [← hf1, List.drop_left]
          exact hrot u.length hkle (by rw [hv_eq, hu_eq]; exact hf2)
      | cons w tl3 =>
        have hsz : P.size = tl3.length + 3 := by
          rw [CommonStringPartition.size_eq, hp1]
          simp
        omega

/-! ## Example 1 (``, `main.tex:80-83`) -/

/-- The DNA alphabet `Σ = {A, C, G, T}` used in Examples 1 and 2 (`main.tex:80-83, 172-174`). -/
inductive DNA where
  /-- Adenine (`A`). -/
  | A
  /-- Cytosine (`C`). -/
  | C
  /-- Guanine (`G`). -/
  | G
  /-- Thymine (`T`). -/
  | T
  deriving DecidableEq, Repr

/-- First string `s₁ = GAGACTA` of Example 1 (`main.tex:81`). -/
@[expose]
def ex1_s₁ : List DNA := [.G, .A, .G, .A, .C, .T, .A]

/-- Second string `s₂ = AACTGAG` of Example 1 (`main.tex:81`). -/
@[expose]
def ex1_s₂ : List DNA := [.A, .A, .C, .T, .G, .A, .G]

/-- `ex1_s₁` and `ex1_s₂` are related strings (`main.tex:81`). -/
theorem ex1_related : StringsRelated ex1_s₁ ex1_s₂ := by
  rw [stringsRelated_iff_count]
  intro a
  cases a <;> decide

/-- Symbol multiplicities in Example 1: three `A`, two `G`, one `C`, and one `T` (`main.tex:81`). -/
theorem ex1_symbol_counts :
    ex1_s₁.count DNA.A = 3 ∧ ex1_s₁.count DNA.G = 2 ∧
      ex1_s₁.count DNA.C = 1 ∧ ex1_s₁.count DNA.T = 1 := by
  decide

/-- The trivial length-1 common string partition for Example 1 has objective value `7`
(`main.tex:82`). -/
theorem ex1_trivial_size : (CommonStringPartition.trivial ex1_related).size = 7 := by
  rw [CommonStringPartition.trivial_size]
  rfl

/-- The optimal common string partition `{A, ACT, GAG}` for Example 1 (`main.tex:82-83`). -/
def ex1_opt_partition : CommonStringPartition ex1_s₁ ex1_s₂ where
  p₁ :=
    { parts := [[.G, .A, .G], [.A, .C, .T], [.A]]
      nonempty_parts := by decide
      flatten_eq := by decide }
  p₂ :=
    { parts := [[.A], [.A, .C, .T], [.G, .A, .G]]
      nonempty_parts := by decide
      flatten_eq := by decide }
  multiset_eq := by
    apply Multiset.coe_eq_coe.mpr
    have h1 : ([[DNA.G, .A, .G], [.A, .C, .T], [.A]] : List (List DNA)).Perm
        [[.A, .C, .T], [.G, .A, .G], [.A]] := List.Perm.swap _ _ _
    have h2 : ([[DNA.A, .C, .T], [.G, .A, .G], [.A]] : List (List DNA)).Perm
        [[.A, .C, .T], [.A], [.G, .A, .G]] := List.Perm.cons _ (List.Perm.swap _ _ _)
    have h3 : ([[DNA.A, .C, .T], [.A], [.G, .A, .G]] : List (List DNA)).Perm
        [[.A], [.A, .C, .T], [.G, .A, .G]] := List.Perm.swap _ _ _
    exact (h1.trans h2).trans h3

/-- `ex1_opt_partition` has size `3`. -/
theorem ex1_opt_partition_size : ex1_opt_partition.size = 3 := by
  rfl

/-- **Example 1 optimal value (`main.tex:82-83`)**: the optimal MCSP objective value for
`s₁ = GAGACTA` and `s₂ = AACTGAG` is `3`. -/
theorem ex1_mcspOptVal : mcspOptVal ex1_s₁ ex1_s₂ ex1_related = 3 := by
  apply le_antisymm
  · exact mcspOptVal_le ex1_related ex1_opt_partition
  · obtain ⟨P, hP⟩ := exists_commonStringPartition_optVal ex1_related
    rw [← hP]
    refine commonStringPartition_size_ge_three (by decide) (by decide) ?_ P
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | k + 8 => simp [ex1_s₁] at hk

/-- `{A, ACT, GAG}` is an optimal MCSP solution for Example 1 (`main.tex:82-83`). -/
theorem ex1_opt_partition_isOptimal : ex1_opt_partition.IsOptimal :=
  (CommonStringPartition.isOptimal_iff_size_eq ex1_related ex1_opt_partition).mpr
    (by rw [ex1_opt_partition_size, ex1_mcspOptVal])

/-- Exact DD mode of Algorithm 1 computes the optimal value `3` on Example 1. -/
theorem ex1_alg1_exact : alg1Exact ex1_s₁ ex1_s₂ = 3 := by
  rw [alg1Exact_eq_mcspOptVal ex1_related, ex1_mcspOptVal]
  rfl

private lemma greedyStepState_weight_antitone (n : ℕ) (blocks : List BlockSpec)
    (hge2 : ∀ b ∈ blocks, 2 ≤ b.len) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (greedyStepState (n := n) blocks k₂).2 ≤ (greedyStepState (n := n) blocks k₁).2 := by
  induction hle with
  | refl => exact le_refl _
  | @step m _ ih =>
    by_cases hm : m < blocks.length
    · rw [greedyStepState_succ_of_lt blocks hm]
      dsimp only
      split_ifs
      · have hb := hge2 blocks[m] (List.getElem_mem hm)
        dsimp only
        omega
      · exact ih
    · rw [greedyStepState_succ_of_not_lt blocks hm]
      exact ih

private lemma blockUncovered_false_of_covered_fst {n : ℕ} {st : MCSPState n} {b : BlockSpec}
    (p : Fin n) (hp1 : b.k₁ ≤ p.1) (hp2 : p.1 < b.k₁ + b.len) (hfalse : st.1 p = false) :
    blockUncovered st b = false := by
  cases h : blockUncovered st b with
  | false => rfl
  | true =>
    exfalso
    have ht := ((blockUncovered_eq_true_iff st b).mp h).1 p hp1 hp2
    rw [hfalse] at ht
    exact Bool.false_ne_true ht

private lemma blockUncovered_false_of_covered_snd {n : ℕ} {st : MCSPState n} {b : BlockSpec}
    (p : Fin n) (hp1 : b.k₂ ≤ p.1) (hp2 : p.1 < b.k₂ + b.len) (hfalse : st.2 p = false) :
    blockUncovered st b = false := by
  cases h : blockUncovered st b with
  | false => rfl
  | true =>
    exfalso
    have ht := ((blockUncovered_eq_true_iff st b).mp h).2 p hp1 hp2
    rw [hfalse] at ht
    exact Bool.false_ne_true ht

private lemma blockUncovered_clearBlock_root_false_of_overlap {n : ℕ} {b₁ b₂ : BlockSpec}
    (h1 : 1 ≤ b₁.len) (h2 : 1 ≤ b₂.len)
    (hb1 : b₁.k₁ + b₁.len ≤ n ∧ b₁.k₂ + b₁.len ≤ n)
    (hov : BlocksOverlap b₁ b₂) :
    blockUncovered (clearBlock (rootState n) b₁) b₂ = false := by
  rcases (blocksOverlap_iff_exists_pos h1 h2).mp hov with ⟨p, hp1, hp2⟩ | ⟨p, hp1, hp2⟩
  · refine blockUncovered_false_of_covered_fst ⟨p, by omega⟩ hp2.1 hp2.2 ?_
    rw [clearBlock_fst]
    simp [hp1.1, hp1.2]
  · refine blockUncovered_false_of_covered_snd ⟨p, by omega⟩ hp2.1 hp2.2 ?_
    rw [clearBlock_snd]
    simp [hp1.1, hp1.2]

private lemma allBlocksGeTwo_ex1_eq :
    allBlocksGeTwo ex1_s₁ ex1_s₂ =
      [⟨0, 4, 2⟩, ⟨1, 5, 2⟩, ⟨2, 4, 2⟩, ⟨3, 1, 2⟩, ⟨4, 2, 2⟩, ⟨0, 4, 3⟩, ⟨3, 1, 3⟩] := by
  rfl

private lemma allBlocksGeTwo_ex1_len3_unique :
    ∀ b ∈ allBlocksGeTwo ex1_s₁ ex1_s₂,
      b.len ≤ 3 ∧ (b.len = 3 → b = ⟨0, 4, 3⟩ ∨ b = ⟨3, 1, 3⟩) := by
  rw [allBlocksGeTwo_ex1_eq]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, fun h ↦ by simp at h ⊢⟩

/-- Width-1 restricted DD (greedy) already achieves the optimal value `3` on Example 1. -/
theorem ex1_alg1_width_one : alg1UpperBound ex1_s₁ ex1_s₂ 1 = 3 := by
  apply le_antisymm
  · set blocks := sortBlocksDesc (allBlocksGeTwo ex1_s₁ ex1_s₂) with hblocks_def
    have hperm : blocks.Perm (allBlocksGeTwo ex1_s₁ ex1_s₂) := sortBlocksDesc_perm _
    have hpw : blocks.Pairwise (fun a b ↦ b.len ≤ a.len) := sortBlocksDesc_pairwise _
    have hnd : blocks.Nodup := sortBlocksDesc_nodup (allBlocksGeTwo_nodup ex1_s₁ ex1_s₂)
    have hge2 : ∀ b ∈ blocks, 2 ≤ b.len := fun b hb ↦
      ((mem_sortBlocksDesc_allBlocksGeTwo_iff ex1_related.length_eq).mp hb).2
    have hbounds : ∀ b ∈ blocks, b.k₁ + b.len ≤ ex1_s₁.length := fun b hb ↦
      ((mem_sortBlocksDesc_allBlocksGeTwo_iff ex1_related.length_eq).mp hb).1.2.1
    have hlen3 : ∀ b ∈ blocks, b.len ≤ 3 ∧ (b.len = 3 → b = ⟨0, 4, 3⟩ ∨ b = ⟨3, 1, 3⟩) :=
      fun b hb ↦ allBlocksGeTwo_ex1_len3_unique b (hperm.subset hb)
    have hm1 : (⟨0, 4, 3⟩ : BlockSpec) ∈ blocks :=
      (mem_sortBlocksDesc_allBlocksGeTwo_iff ex1_related.length_eq).mpr (by decide)
    have hm2 : (⟨3, 1, 3⟩ : BlockSpec) ∈ blocks :=
      (mem_sortBlocksDesc_allBlocksGeTwo_iff ex1_related.length_eq).mpr (by decide)
    have hgreedy := layerAt_width_one_eq_greedy ex1_s₁.length blocks hge2 hbounds blocks.length
    have hval : alg1UpperBound ex1_s₁ ex1_s₂ 1 =
        (greedyStepState (n := ex1_s₁.length) blocks blocks.length).2 := by
      rw [alg1UpperBound_eq_minLayerWeight, ← hblocks_def, hgreedy]
      rfl
    rw [hval]
    cases hb : blocks with
    | nil => rw [hb] at hm1; cases hm1
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hb, List.mem_singleton] at hm1 hm2
        have hEq : (⟨0, 4, 3⟩ : BlockSpec) = ⟨3, 1, 3⟩ := hm1.trans hm2.symm
        cases hEq
      | cons b tl =>
        have hlen_ge : 2 ≤ blocks.length := by rw [hb]; simp
        have hstep_le :
            (greedyStepState (n := ex1_s₁.length) blocks blocks.length).2 ≤
              (greedyStepState (n := ex1_s₁.length) blocks 2).2 :=
          greedyStepState_weight_antitone ex1_s₁.length blocks hge2 hlen_ge
        rw [hb] at hstep_le
        refine le_trans hstep_le ?_
        rw [hb] at hpw hnd hm1 hm2 hlen3
        rw [List.pairwise_cons] at hpw
        rw [List.pairwise_cons] at hpw
        rw [List.nodup_cons] at hnd
        have ha3 : a.len = 3 := by
          have ha_le := (hlen3 a (List.mem_cons_self ..)).1
          have hge_m1 : 3 ≤ a.len := by
            rcases List.mem_cons.mp hm1 with rfl | hm1'
            · exact le_refl 3
            · exact hpw.1 ⟨0, 4, 3⟩ hm1'
          omega
        have ha_cases := (hlen3 a (List.mem_cons_self ..)).2 ha3
        have hab_ne : a ≠ b := fun h ↦ hnd.1 (h ▸ List.mem_cons_self ..)
        have hb3 : b.len = 3 := by
          have hb_le := (hlen3 b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
          rcases ha_cases with rfl | rfl
          · rcases List.mem_cons.mp hm2 with h0 | hm2'
            · cases h0
            · rcases List.mem_cons.mp hm2' with rfl | hm2''
              · rfl
              · have hge := hpw.2.1 ⟨3, 1, 3⟩ hm2''
                dsimp only at hge
                omega
          · rcases List.mem_cons.mp hm1 with h0 | hm1'
            · cases h0
            · rcases List.mem_cons.mp hm1' with rfl | hm1''
              · rfl
              · have hge := hpw.2.1 ⟨0, 4, 3⟩ hm1''
                dsimp only at hge
                omega
        have hb_cases := (hlen3 b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2 hb3
        have hpair : (a = ⟨0, 4, 3⟩ ∧ b = ⟨3, 1, 3⟩) ∨ (a = ⟨3, 1, 3⟩ ∧ b = ⟨0, 4, 3⟩) := by
          rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
          · exact absurd rfl hab_ne
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hab_ne
        have hunc_root : ∀ blk : BlockSpec, blockUncovered (rootState 7) blk = true := by
          intro blk
          rw [blockUncovered_eq_true_iff]
          exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hunc2 : blockUncovered (clearBlock (rootState 7) ⟨0, 4, 3⟩)
              ⟨3, 1, 3⟩ = true := by
            rw [blockUncovered_eq_true_iff]
            constructor
            · intro p h1 h2
              rw [clearBlock_fst, rootState_fst]
              dsimp only at h1 h2 ⊢
              split_ifs <;> first | rfl | omega
            · intro p h1 h2
              rw [clearBlock_snd, rootState_snd]
              dsimp only at h1 h2 ⊢
              split_ifs <;> first | rfl | omega
          have hlen7 : ex1_s₁.length = 7 := rfl
          rw [hlen7, greedyStepState_succ_of_lt _ (by simp),
            greedyStepState_succ_of_lt _ (by simp), greedyStepState_zero]
          simp [hunc_root, hunc2]
        · have hunc2 : blockUncovered (clearBlock (rootState 7) ⟨3, 1, 3⟩)
              ⟨0, 4, 3⟩ = true := by
            rw [blockUncovered_eq_true_iff]
            constructor
            · intro p h1 h2
              rw [clearBlock_fst, rootState_fst]
              dsimp only at h1 h2 ⊢
              split_ifs <;> first | rfl | omega
            · intro p h1 h2
              rw [clearBlock_snd, rootState_snd]
              dsimp only at h1 h2 ⊢
              split_ifs <;> first | rfl | omega
          have hlen7 : ex1_s₁.length = 7 := rfl
          rw [hlen7, greedyStepState_succ_of_lt _ (by simp),
            greedyStepState_succ_of_lt _ (by simp), greedyStepState_zero]
          simp [hunc_root, hunc2]
  · have h := (alg1UpperBound_valid_upper_bound ex1_related (W := 1) (by omega)).2
    rw [ex1_mcspOptVal] at h
    exact h

/-! ## Example 2 (`main.tex:172-174`): Disproof of Printed `b_i = (2, 5, 2)` and Repaired Blocks -/

/-- The block tuple `b_i = (2, 5, 2)` printed in Example 2 (`main.tex:172`). -/
@[expose]
def ex2_printed_bi : BlockSpec := ⟨2, 5, 2⟩

/-- In Example 2, `s₁[2:4] = GA` whereas `s₂[5:7] = AG`, so the two substrings are unequal. -/
theorem ex2_printed_bi_substrings_ne :
    substring ex1_s₁ 2 4 ≠ substring ex1_s₂ 5 7 := by
  decide

/-- **Disproof of printed `b_i = (2, 5, 2)` in Example 2 (`main.tex:172-174`, `arXiv:2110.05168`)**:
`(2, 5, 2)` is not a valid block for `(ex1_s₁, ex1_s₂)` because `s₁[2:4] = GA ≠ AG = s₂[5:7]`. -/
theorem ex2_printed_bi_invalid : ¬ IsValidBlock ex1_s₁ ex1_s₂ ex2_printed_bi := by
  intro h
  exact ex2_printed_bi_substrings_ne h.2.2.2

/-- Repaired block `b_i = (2, 4, 2)` matching the underlined `GA` (`s₁[2:4] = s₂[4:6]`) in
Example 2 (`main.tex:172-174`). -/
@[expose]
def ex2_bi : BlockSpec := ⟨2, 4, 2⟩

/-- Block `b_j = (3, 1, 3)` (`ACT`) from Example 2 (`main.tex:172-174`). -/
@[expose]
def ex2_bj : BlockSpec := ⟨3, 1, 3⟩

/-- Block `b_ℓ = (0, 4, 3)` (`GAG`) from Example 2 (`main.tex:172-174`). -/
@[expose]
def ex2_bl : BlockSpec := ⟨0, 4, 3⟩

/-- All three repaired Example 2 blocks are valid and match `GA`, `ACT`, and `GAG`. -/
theorem ex2_repaired_valid :
    IsValidBlock ex1_s₁ ex1_s₂ ex2_bi ∧
    IsValidBlock ex1_s₁ ex1_s₂ ex2_bj ∧
    IsValidBlock ex1_s₁ ex1_s₂ ex2_bl ∧
    substring ex1_s₁ ex2_bi.k₁ (ex2_bi.k₁ + ex2_bi.len) = [.G, .A] ∧
    substring ex1_s₁ ex2_bj.k₁ (ex2_bj.k₁ + ex2_bj.len) = [.A, .C, .T] ∧
    substring ex1_s₁ ex2_bl.k₁ (ex2_bl.k₁ + ex2_bl.len) = [.G, .A, .G] := by
  decide

/-- Repaired Example 2 overlap between `b_i` and `b_j`: they overlap precisely at position `3` in
`s₁` and share no position in `s₂` (`main.tex:173-174`). -/
theorem ex2_overlap_bi_bj :
    BlocksOverlap ex2_bi ex2_bj ∧
    (∀ p : ℕ, ((ex2_bi.k₁ ≤ p ∧ p < ex2_bi.k₁ + ex2_bi.len) ∧
      (ex2_bj.k₁ ≤ p ∧ p < ex2_bj.k₁ + ex2_bj.len)) ↔ p = 3) ∧
    (∀ p : ℕ, ¬ ((ex2_bi.k₂ ≤ p ∧ p < ex2_bi.k₂ + ex2_bi.len) ∧
      (ex2_bj.k₂ ≤ p ∧ p < ex2_bj.k₂ + ex2_bj.len))) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro p; simp only [ex2_bi, ex2_bj]; omega
  · intro p; simp only [ex2_bi, ex2_bj]; omega

/-- Repaired Example 2 overlap between `b_i` and `b_ℓ`: they overlap at position `2` in `s₁` and
at positions `4, 5` in `s₂` (`s₂[4:6]`, matching the underlined `GA` of `main.tex:173-174`). -/
theorem ex2_overlap_bi_bl :
    BlocksOverlap ex2_bi ex2_bl ∧
    (∀ p : ℕ, ((ex2_bi.k₁ ≤ p ∧ p < ex2_bi.k₁ + ex2_bi.len) ∧
      (ex2_bl.k₁ ≤ p ∧ p < ex2_bl.k₁ + ex2_bl.len)) ↔ p = 2) ∧
    (∀ p : ℕ, ((ex2_bi.k₂ ≤ p ∧ p < ex2_bi.k₂ + ex2_bi.len) ∧
      (ex2_bl.k₂ ≤ p ∧ p < ex2_bl.k₂ + ex2_bl.len)) ↔ (p = 4 ∨ p = 5)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro p; simp only [ex2_bi, ex2_bl]; omega
  · intro p; simp only [ex2_bi, ex2_bl]; omega

/-- In Example 2, `b_j = (3, 1, 3)` and `b_ℓ = (0, 4, 3)` do not overlap (`main.tex:174`). -/
theorem ex2_not_overlap_bj_bl : ¬ BlocksOverlap ex2_bj ex2_bl := by
  decide

/-! ## Theorem 1 Unmatched-Multiset Non-Uniqueness Witness -/

/-- Repeated string `s = AGAG` witnessing that duplicate length-`≥ 2` substrings induce multiple
distinct `r`-`T` paths for the same multiset partition `{AG, AG}`. -/
@[expose]
def dup_s : List DNA := [.A, .G, .A, .G]

/-- `dup_s` is related to itself. -/
theorem dup_related : StringsRelated dup_s dup_s := StringsRelated.refl dup_s

/-- **Unmatched-multiset non-uniqueness witness**: on `s₁ = s₂ = AGAG` with the complete sorted
block list `B = sortBlocksDesc (allBlocksGeTwo dup_s dup_s)`, there exist two distinct `r`-`T`
paths `p₁ ≠ p₂` in `mcspExactDD 4 B ℤ`, both of weight `2` (both corresponding to the multiset
partition `{AG, AG}`, via `{(0,0,2), (2,2,2)}` versus `{(0,2,2), (2,0,2)}`). -/
theorem theorem1_multiset_nonuniqueness_witness :
    let blocks := sortBlocksDesc (allBlocksGeTwo dup_s dup_s)
    ∃ p₁ p₂ : (mcspExactDD dup_s.length blocks ℤ).Path,
      p₁ ≠ p₂ ∧ p₁.weight = 2 ∧ p₂.weight = 2 := by
  intro blocks
  have hcomplete : ∀ b, b ∈ blocks ↔ IsValidBlock dup_s dup_s b ∧ 2 ≤ b.len := fun _ ↦
    mem_sortBlocksDesc_allBlocksGeTwo_iff rfl
  have hbounds :
      ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ dup_s.length ∧ b.k₂ + b.len ≤ dup_s.length := by
    intro b hb
    have hv := ((hcomplete b).mp hb).1
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  let b00 : BlockSpec := ⟨0, 0, 2⟩
  let b22 : BlockSpec := ⟨2, 2, 2⟩
  let b02 : BlockSpec := ⟨0, 2, 2⟩
  let b20 : BlockSpec := ⟨2, 0, 2⟩
  have hm00 : b00 ∈ blocks := (hcomplete b00).mpr (by decide)
  have hm22 : b22 ∈ blocks := (hcomplete b22).mpr (by decide)
  have hm02 : b02 ∈ blocks := (hcomplete b02).mpr (by decide)
  have hm20 : b20 ∈ blocks := (hcomplete b20).mpr (by decide)
  let i00 : Fin blocks.length := ⟨blocks.idxOf b00, List.idxOf_lt_length_iff.mpr hm00⟩
  let i22 : Fin blocks.length := ⟨blocks.idxOf b22, List.idxOf_lt_length_iff.mpr hm22⟩
  let i02 : Fin blocks.length := ⟨blocks.idxOf b02, List.idxOf_lt_length_iff.mpr hm02⟩
  let i20 : Fin blocks.length := ⟨blocks.idxOf b20, List.idxOf_lt_length_iff.mpr hm20⟩
  have hg00 : blocks[i00.1] = b00 := List.getElem_idxOf i00.2
  have hg22 : blocks[i22.1] = b22 := List.getElem_idxOf i22.2
  have hg02 : blocks[i02.1] = b02 := List.getElem_idxOf i02.2
  have hg20 : blocks[i20.1] = b20 := List.getElem_idxOf i20.2
  have hi00_ne_22 : i00 ≠ i22 := fun h ↦ by
    have hget : blocks[i00.1] = blocks[i22.1] := by simp [h]
    rw [hg00, hg22] at hget
    have hk := congrArg BlockSpec.k₁ hget
    simp [b00, b22] at hk
  have hi02_ne_20 : i02 ≠ i20 := fun h ↦ by
    have hget : blocks[i02.1] = blocks[i20.1] := by simp [h]
    rw [hg02, hg20] at hget
    have hk := congrArg BlockSpec.k₁ hget
    simp [b02, b20] at hk
  have hi00_ne_02 : i00 ≠ i02 := fun h ↦ by
    have hget : blocks[i00.1] = blocks[i02.1] := by simp [h]
    rw [hg00, hg02] at hget
    have hk := congrArg BlockSpec.k₂ hget
    simp [b00, b02] at hk
  have hi00_ne_20 : i00 ≠ i20 := fun h ↦ by
    have hget : blocks[i00.1] = blocks[i20.1] := by simp [h]
    rw [hg00, hg20] at hget
    have hk := congrArg BlockSpec.k₁ hget
    simp [b00, b20] at hk
  let x₁ : BitString (blocks.length + 1) :=
    Fin.lastCases true (fun i ↦ decide (i = i00 ∨ i = i22))
  let x₂ : BitString (blocks.length + 1) :=
    Fin.lastCases true (fun i ↦ decide (i = i02 ∨ i = i20))
  have hx₁_sol : x₁ ∈ (mcspBoolProblem dup_s.length blocks ℤ).sol := by
    rw [mem_mcspBoolProblem_sol_iff]
    refine ⟨by simp [x₁], ?_⟩
    intro i j hne hov ⟨hi, hj⟩
    have hi' : i = i00 ∨ i = i22 := of_decide_eq_true (by simpa [x₁] using hi)
    have hj' : j = i00 ∨ j = i22 := of_decide_eq_true (by simpa [x₁] using hj)
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact hne rfl
    · rw [hg00, hg22] at hov; exact absurd hov (by decide)
    · rw [hg22, hg00] at hov; exact absurd hov (by decide)
    · exact hne rfl
  have hx₂_sol : x₂ ∈ (mcspBoolProblem dup_s.length blocks ℤ).sol := by
    rw [mem_mcspBoolProblem_sol_iff]
    refine ⟨by simp [x₂], ?_⟩
    intro i j hne hov ⟨hi, hj⟩
    have hi' : i = i02 ∨ i = i20 := of_decide_eq_true (by simpa [x₂] using hi)
    have hj' : j = i02 ∨ j = i20 := of_decide_eq_true (by simpa [x₂] using hj)
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact hne rfl
    · rw [hg02, hg20] at hov; exact absurd hov (by decide)
    · rw [hg20, hg02] at hov; exact absurd hov (by decide)
    · exact hne rfl
  let e := mcspExactDD_path_equiv_sol (W := ℤ) hbounds
  let p₁ := e.symm ⟨x₁, hx₁_sol⟩
  let p₂ := e.symm ⟨x₂, hx₂_sol⟩
  have hp₁_ass : p₁.assignment = x₁ :=
    mcspExactDD_path_equiv_sol_symm_assignment hbounds ⟨x₁, hx₁_sol⟩
  have hp₂_ass : p₂.assignment = x₂ :=
    mcspExactDD_path_equiv_sol_symm_assignment hbounds ⟨x₂, hx₂_sol⟩
  have hne_p : p₁ ≠ p₂ := by
    intro heq
    have hx_eq : x₁ = x₂ := by rw [← hp₁_ass, ← hp₂_ass, heq]
    have hval := congrFun hx_eq i00.castSucc
    simp only [x₁, x₂, Fin.lastCases_castSucc, true_or, decide_true,
      hi00_ne_02, hi00_ne_20, or_self, decide_false] at hval
    exact Bool.false_ne_true hval.symm
  have hch₁ : chosenIndices x₁ = {i00, i22} := by
    ext i; simp [mem_chosenIndices_iff, x₁]
  have hch₂ : chosenIndices x₂ = {i02, i20} := by
    ext i; simp [mem_chosenIndices_iff, x₂]
  have hw₁ : p₁.weight = 2 := by
    rw [mcspExactDD_path_weight_eq hbounds p₁, hp₁_ass, hch₁,
      Finset.card_pair hi00_ne_22, Finset.sum_pair hi00_ne_22, hg00, hg22]
    decide
  have hw₂ : p₂.weight = 2 := by
    rw [mcspExactDD_path_weight_eq hbounds p₂, hp₂_ass, hch₂,
      Finset.card_pair hi02_ne_20, Finset.sum_pair hi02_ne_20, hg02, hg20]
    decide
  exact ⟨p₁, p₂, hne_p, hw₁, hw₂⟩

/-! ## Width-1 Greedy Suboptimality Sharpness Witness & Joint Non-Vacuity -/

/-- First string `[1, 2, 1, 1, 2, 0]` of the greedy-suboptimality sharpness witness. -/
@[expose]
def sharp_s₁ : List ℕ := [1, 2, 1, 1, 2, 0]

/-- Second string `[2, 0, 1, 1, 1, 2]` of the greedy-suboptimality sharpness witness. -/
@[expose]
def sharp_s₂ : List ℕ := [2, 0, 1, 1, 1, 2]

/-- `sharp_s₁` and `sharp_s₂` are related strings. -/
theorem sharp_related : StringsRelated sharp_s₁ sharp_s₂ := by
  rw [stringsRelated_iff_count]
  intro a
  match a with
  | 0 | 1 | 2 => decide
  | n + 3 =>
    have h1 : n + 3 ∉ sharp_s₁ := by simp [sharp_s₁]
    have h2 : n + 3 ∉ sharp_s₂ := by simp [sharp_s₂]
    rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]

/-- Optimal size-3 partition `{[1, 2], [1, 1], [2, 0]}` for `(sharp_s₁, sharp_s₂)`. -/
def sharp_opt_partition : CommonStringPartition sharp_s₁ sharp_s₂ where
  p₁ :=
    { parts := [[1, 2], [1, 1], [2, 0]]
      nonempty_parts := by decide
      flatten_eq := by decide }
  p₂ :=
    { parts := [[2, 0], [1, 1], [1, 2]]
      nonempty_parts := by decide
      flatten_eq := by decide }
  multiset_eq := by
    apply Multiset.coe_eq_coe.mpr
    have h1 : ([[1, 2], [1, 1], [2, 0]] : List (List ℕ)).Perm [[1, 1], [1, 2], [2, 0]] :=
      List.Perm.swap _ _ _
    have h2 : ([[1, 1], [1, 2], [2, 0]] : List (List ℕ)).Perm [[1, 1], [2, 0], [1, 2]] :=
      List.Perm.cons _ (List.Perm.swap _ _ _)
    have h3 : ([[1, 1], [2, 0], [1, 2]] : List (List ℕ)).Perm [[2, 0], [1, 1], [1, 2]] :=
      List.Perm.swap _ _ _
    exact (h1.trans h2).trans h3

/-- Optimal MCSP objective value on `(sharp_s₁, sharp_s₂)` is `3`. -/
theorem sharp_mcspOptVal : mcspOptVal sharp_s₁ sharp_s₂ sharp_related = 3 := by
  apply le_antisymm
  · exact mcspOptVal_le sharp_related sharp_opt_partition
  · obtain ⟨P, hP⟩ := exists_commonStringPartition_optVal sharp_related
    rw [← hP]
    refine commonStringPartition_size_ge_three (by decide) (by decide) ?_ P
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
    | k + 7 => simp [sharp_s₁] at hk

/-- Exact DD mode computes `alg1Exact sharp_s₁ sharp_s₂ = 3`. -/
theorem sharp_alg1_exact : alg1Exact sharp_s₁ sharp_s₂ = 3 := by
  rw [alg1Exact_eq_mcspOptVal sharp_related, sharp_mcspOptVal]
  rfl

private lemma sharp_allBlocksGeTwo_eq :
    allBlocksGeTwo sharp_s₁ sharp_s₂ =
      [⟨0, 4, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨3, 4, 2⟩, ⟨4, 0, 2⟩, ⟨2, 3, 3⟩] := by
  rfl

private lemma sharp_sortBlocksDesc_eq :
    sortBlocksDesc (allBlocksGeTwo sharp_s₁ sharp_s₂) =
      [⟨2, 3, 3⟩, ⟨0, 4, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨3, 4, 2⟩, ⟨4, 0, 2⟩] := by
  let ys : List BlockSpec := [⟨0, 4, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨3, 4, 2⟩, ⟨4, 0, 2⟩]
  set blocks := sortBlocksDesc (allBlocksGeTwo sharp_s₁ sharp_s₂) with hblocks_def
  have hperm : blocks.Perm (allBlocksGeTwo sharp_s₁ sharp_s₂) := sortBlocksDesc_perm _
  have hpw : blocks.Pairwise (fun a b ↦ b.len ≤ a.len) := sortBlocksDesc_pairwise _
  have hsub_ys : ys.Sublist blocks := by
    rw [hblocks_def]
    refine sortBlocksDesc_sublist (by simp [ys]) ?_
    rw [sharp_allBlocksGeTwo_eq]
    exact List.sublist_append_left ys [⟨2, 3, 3⟩]
  have hlen6 : blocks.length = 6 := by
    rw [hperm.length_eq, sharp_allBlocksGeTwo_eq]; rfl
  have hm3 : (⟨2, 3, 3⟩ : BlockSpec) ∈ blocks :=
    hperm.mem_iff.mpr (by rw [sharp_allBlocksGeTwo_eq]; simp)
  cases hb : blocks with
  | nil => rw [hb] at hlen6; simp at hlen6
  | cons hd tl =>
    have hhd_mem : hd ∈ allBlocksGeTwo sharp_s₁ sharp_s₂ :=
      hperm.subset (hb ▸ List.mem_cons_self ..)
    have hhd3 : hd = ⟨2, 3, 3⟩ := by
      rw [hb, List.pairwise_cons] at hpw
      rw [sharp_allBlocksGeTwo_eq] at hhd_mem
      have hge3 : 3 ≤ hd.len := by
        rw [hb, List.mem_cons] at hm3
        rcases hm3 with h | h
        · rw [← h]
        · exact hpw.1 ⟨2, 3, 3⟩ h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hhd_mem
      rcases hhd_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hge3
      · simp at hge3
      · simp at hge3
      · simp at hge3
      · simp at hge3
      · rfl
    subst hhd3
    rw [hb] at hsub_ys hlen6
    have hsub_ys' :
        (⟨0, 4, 2⟩ :: [⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨3, 4, 2⟩, ⟨4, 0, 2⟩] : List BlockSpec).Sublist
          (⟨2, 3, 3⟩ :: tl) := hsub_ys
    have hsub_tl : ys.Sublist tl := by
      cases hsub_ys' with
      | cons _ h => exact h
    have htl_len : tl.length = 5 := by simpa using hlen6
    have htl_eq : ys = tl := hsub_tl.eq_of_length (by simp [ys, htl_len])
    rw [← htl_eq]

/-- Width-1 restricted DD (greedy) selects the unique length-3 block `(2, 3, 3)` (`[1, 1, 2]`),
blocking all remaining length-2 blocks and returning the strictly suboptimal upper bound `4`. -/
theorem sharp_alg1_width_one : alg1UpperBound sharp_s₁ sharp_s₂ 1 = 4 := by
  set blocks := sortBlocksDesc (allBlocksGeTwo sharp_s₁ sharp_s₂) with hblocks_def
  have hge2 : ∀ b ∈ blocks, 2 ≤ b.len := fun b hb ↦
    ((mem_sortBlocksDesc_allBlocksGeTwo_iff sharp_related.length_eq).mp hb).2
  have hbounds : ∀ b ∈ blocks, b.k₁ + b.len ≤ sharp_s₁.length := fun b hb ↦
    ((mem_sortBlocksDesc_allBlocksGeTwo_iff sharp_related.length_eq).mp hb).1.2.1
  have hgreedy := layerAt_width_one_eq_greedy sharp_s₁.length blocks hge2 hbounds blocks.length
  rw [alg1UpperBound_eq_minLayerWeight, ← hblocks_def, hgreedy]
  change (greedyStepState (n := sharp_s₁.length) blocks blocks.length).2 = 4
  have hblocks_eq : blocks =
      [⟨2, 3, 3⟩, ⟨0, 4, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨3, 4, 2⟩, ⟨4, 0, 2⟩] :=
    sharp_sortBlocksDesc_eq
  rw [hblocks_eq]
  have hunc0 : blockUncovered (rootState 6) ⟨2, 3, 3⟩ = true := by
    rw [blockUncovered_eq_true_iff]; exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hunc1 : blockUncovered (clearBlock (rootState 6) ⟨2, 3, 3⟩) ⟨0, 4, 2⟩ = false :=
    blockUncovered_clearBlock_root_false_of_overlap (by simp) (by simp) (by simp) (by decide)
  have hunc2 : blockUncovered (clearBlock (rootState 6) ⟨2, 3, 3⟩) ⟨2, 2, 2⟩ = false :=
    blockUncovered_clearBlock_root_false_of_overlap (by simp) (by simp) (by simp) (by decide)
  have hunc3 : blockUncovered (clearBlock (rootState 6) ⟨2, 3, 3⟩) ⟨2, 3, 2⟩ = false :=
    blockUncovered_clearBlock_root_false_of_overlap (by simp) (by simp) (by simp) (by decide)
  have hunc4 : blockUncovered (clearBlock (rootState 6) ⟨2, 3, 3⟩) ⟨3, 4, 2⟩ = false :=
    blockUncovered_clearBlock_root_false_of_overlap (by simp) (by simp) (by simp) (by decide)
  have hunc5 : blockUncovered (clearBlock (rootState 6) ⟨2, 3, 3⟩) ⟨4, 0, 2⟩ = false :=
    blockUncovered_clearBlock_root_false_of_overlap (by simp) (by simp) (by simp) (by decide)
  have hlen6 : sharp_s₁.length = 6 := rfl
  rw [hlen6]
  have hbl6 :
      ([⟨2, 3, 3⟩, ⟨0, 4, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨3, 4, 2⟩, ⟨4, 0, 2⟩] :
        List BlockSpec).length = 6 := rfl
  rw [hbl6,
    greedyStepState_succ_of_lt _ (by omega), greedyStepState_succ_of_lt _ (by omega),
    greedyStepState_succ_of_lt _ (by omega), greedyStepState_succ_of_lt _ (by omega),
    greedyStepState_succ_of_lt _ (by omega), greedyStepState_succ_of_lt _ (by omega),
    greedyStepState_zero]
  simp [hunc0, hunc1, hunc2, hunc3, hunc4, hunc5]

private lemma sharp_layer_pair_mem {α : Type*} {L : List (α × ℤ)}
    (hnd : (L.map Prod.fst).Nodup) {a b : α × ℤ}
    (ha : a ∈ L) (hb : b ∈ L) (hne : a.1 ≠ b.1)
    (hother : ∀ e ∈ L, e ≠ a → e ≠ b → a.2 < e.2 ∧ b.2 < e.2) :
    (∀ e ∈ restrictLayer 2 L, e = a ∨ e = b) ∧
    a ∈ restrictLayer 2 L ∧ b ∈ restrictLayer 2 L := by
  classical
  have hlen_ge : 2 ≤ L.length := by
    have hle : ({a.1, b.1} : Finset α).card ≤ (L.map Prod.fst).toFinset.card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [List.mem_toFinset, List.mem_map]
      rcases hx with rfl | rfl
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, rfl⟩
    rw [Finset.card_pair hne, List.toFinset_card_of_nodup hnd, List.length_map] at hle
    exact hle
  have hlen2 : (restrictLayer 2 L).length = 2 := by
    rw [restrictLayer_length_eq]; omega
  have ha_in : a ∈ restrictLayer 2 L := by
    by_contra hnot
    have hall : ∀ e ∈ restrictLayer 2 L, e = b := by
      intro e he
      have heL := restrictLayer_subset 2 L e he
      have hle := restrictLayer_le_discarded 2 L he ha hnot
      by_contra hne_b
      by_cases hne_a : e = a
      · exact hnot (hne_a ▸ he)
      · have := (hother e heL hne_a hne_b).1; omega
    have hnd_r := restrictLayer_keys_nodup (W := 2) hnd
    cases hr : restrictLayer 2 L with
    | nil => simp [hr] at hlen2
    | cons x tl =>
      cases tl with
      | nil => simp [hr] at hlen2
      | cons y tl2 =>
        have hx := hall x (by rw [hr]; exact List.mem_cons_self ..)
        have hy := hall y (by rw [hr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [hr] at hnd_r
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, hx, hy, true_or,
          not_true_eq_false, false_and] at hnd_r
  have hb_in : b ∈ restrictLayer 2 L := by
    by_contra hnot
    have hall : ∀ e ∈ restrictLayer 2 L, e = a := by
      intro e he
      have heL := restrictLayer_subset 2 L e he
      have hle := restrictLayer_le_discarded 2 L he hb hnot
      by_contra hne_a
      by_cases hne_b : e = b
      · exact hnot (hne_b ▸ he)
      · have := (hother e heL hne_a hne_b).2; omega
    have hnd_r := restrictLayer_keys_nodup (W := 2) hnd
    cases hr : restrictLayer 2 L with
    | nil => simp [hr] at hlen2
    | cons x tl =>
      cases tl with
      | nil => simp [hr] at hlen2
      | cons y tl2 =>
        have hx := hall x (by rw [hr]; exact List.mem_cons_self ..)
        have hy := hall y (by rw [hr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [hr] at hnd_r
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, hx, hy, true_or,
          not_true_eq_false, false_and] at hnd_r
  refine ⟨?_, ha_in, hb_in⟩
  intro e he
  by_contra hneither
  push Not at hneither
  have hnd_r := restrictLayer_keys_nodup (W := 2) hnd
  have hnd_L : L.Nodup := List.Nodup.of_map Prod.fst hnd
  have hinj := (List.nodup_map_iff_inj_on hnd_L).mp hnd
  have he_ne_a : e.1 ≠ a.1 := fun h1 ↦
    hneither.1 (hinj e (restrictLayer_subset 2 L e he) a ha h1)
  have he_ne_b : e.1 ≠ b.1 := fun h1 ↦
    hneither.2 (hinj e (restrictLayer_subset 2 L e he) b hb h1)
  have hcard : ({e.1, a.1, b.1} : Finset α).card ≤
      ((restrictLayer 2 L).map Prod.fst).toFinset.card := by
    apply Finset.card_le_card
    intro x hx
    rw [List.mem_toFinset, List.mem_map]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨e, he, rfl⟩
    · exact ⟨a, ha_in, rfl⟩
    · exact ⟨b, hb_in, rfl⟩
  rw [Finset.card_insert_of_notMem (by simp [he_ne_a, he_ne_b]),
    Finset.card_pair hne, List.toFinset_card_of_nodup hnd_r, List.length_map, hlen2] at hcard
  omega

/-- Width-2 restricted DD retains the non-greedy branch and achieves the exact optimum `3`. -/
theorem sharp_alg1_width_two : alg1UpperBound sharp_s₁ sharp_s₂ 2 = 3 := by
  apply le_antisymm
  · rw [alg1UpperBound_eq_minLayerWeight, sharp_sortBlocksDesc_eq]
    set blocks : List BlockSpec :=
      [⟨2, 3, 3⟩, ⟨0, 4, 2⟩, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, ⟨3, 4, 2⟩, ⟨4, 0, 2⟩]
    change (minLayerWeight (layerAt 6 blocks 2 true 6)).getD 6 ≤ 3
    let s0 : MCSPState 6 := rootState 6
    let sBad : MCSPState 6 := clearBlock s0 ⟨2, 3, 3⟩
    let s1 : MCSPState 6 := clearBlock s0 ⟨0, 4, 2⟩
    let s2 : MCSPState 6 := clearBlock s1 ⟨2, 2, 2⟩
    let s3 : MCSPState 6 := clearBlock s2 ⟨4, 0, 2⟩
    have h_s0_ne_sBad : s0 ≠ sBad := fun h ↦ by
      have ht := congrFun (congrArg Prod.fst h) ⟨2, by omega⟩
      dsimp only [s0, sBad] at ht
      rw [rootState_fst, clearBlock_fst] at ht
      simp at ht
    have h_sBad_ne_s1 : sBad ≠ s1 := fun h ↦ by
      have ht := congrFun (congrArg Prod.fst h) ⟨0, by omega⟩
      dsimp only [s0, sBad, s1] at ht
      rw [clearBlock_fst, clearBlock_fst, rootState_fst] at ht
      simp at ht
    have h_s0_ne_s1 : s0 ≠ s1 := fun h ↦ by
      have ht := congrFun (congrArg Prod.fst h) ⟨0, by omega⟩
      dsimp only [s0, s1] at ht
      rw [rootState_fst, clearBlock_fst] at ht
      simp at ht
    have h_sBad_ne_s2 : sBad ≠ s2 := fun h ↦ by
      have ht := congrFun (congrArg Prod.fst h) ⟨0, by omega⟩
      dsimp only [s0, sBad, s1, s2] at ht
      rw [clearBlock_fst, clearBlock_fst, clearBlock_fst, rootState_fst] at ht
      simp at ht
    have h_s1_ne_s2 : s1 ≠ s2 := fun h ↦ by
      have ht := congrFun (congrArg Prod.fst h) ⟨2, by omega⟩
      dsimp only [s0, s1, s2] at ht
      rw [clearBlock_fst, clearBlock_fst, clearBlock_fst, rootState_fst] at ht
      simp at ht
    have hunc_s0_b0 : blockUncovered s0 ⟨2, 3, 3⟩ = true := by
      rw [blockUncovered_eq_true_iff]; exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    have hunc_s0_b1 : blockUncovered s0 ⟨0, 4, 2⟩ = true := by
      rw [blockUncovered_eq_true_iff]; exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    have hunc_sBad_b1 : blockUncovered sBad ⟨0, 4, 2⟩ = false :=
      blockUncovered_clearBlock_root_false_of_overlap (by simp) (by simp) (by simp) (by decide)
    have hunc_sBad_b2 : blockUncovered sBad ⟨2, 2, 2⟩ = false :=
      blockUncovered_clearBlock_root_false_of_overlap (by simp) (by simp) (by simp) (by decide)
    have hunc_s1_b2 : blockUncovered s1 ⟨2, 2, 2⟩ = true := by
      rw [blockUncovered_eq_true_iff]
      constructor
      · intro p h1 h2
        dsimp only [s1, s0] at h1 h2 ⊢
        rw [clearBlock_fst, rootState_fst]
        dsimp only at *
        split_ifs <;> first | rfl | omega
      · intro p h1 h2
        dsimp only [s1, s0] at h1 h2 ⊢
        rw [clearBlock_snd, rootState_snd]
        dsimp only at *
        split_ifs <;> first | rfl | omega
    have hunc_sBad_b3 : blockUncovered sBad ⟨2, 3, 2⟩ = false :=
      blockUncovered_clearBlock_root_false_of_overlap (by simp) (by simp) (by simp) (by decide)
    have hunc_s2_b3 : blockUncovered s2 ⟨2, 3, 2⟩ = false := by
      refine blockUncovered_false_of_covered_fst ⟨2, by omega⟩ (by simp) (by simp) ?_
      dsimp only [s2]
      rw [clearBlock_fst]
      simp
    have hunc_sBad_b4 : blockUncovered sBad ⟨3, 4, 2⟩ = false :=
      blockUncovered_clearBlock_root_false_of_overlap (by simp) (by simp) (by simp) (by decide)
    have hunc_s2_b4 : blockUncovered s2 ⟨3, 4, 2⟩ = false := by
      refine blockUncovered_false_of_covered_fst ⟨3, by omega⟩ (by simp) (by simp) ?_
      dsimp only [s2]
      rw [clearBlock_fst]
      simp
    have hunc_s2_b5 : blockUncovered s2 ⟨4, 0, 2⟩ = true := by
      rw [blockUncovered_eq_true_iff]
      constructor
      · intro p h1 h2
        dsimp only [s2, s1, s0] at h1 h2 ⊢
        rw [clearBlock_fst, clearBlock_fst, rootState_fst]
        dsimp only at *
        split_ifs <;> first | rfl | omega
      · intro p h1 h2
        dsimp only [s2, s1, s0] at h1 h2 ⊢
        rw [clearBlock_snd, clearBlock_snd, rootState_snd]
        dsimp only at *
        split_ifs <;> first | rfl | omega
    -- Layer 1: `L₁` contains exactly `(sBad, 4)` and `(s0, 6)`.
    have hL1 : (∀ e ∈ layerAt 6 blocks 2 true 1, e = (sBad, 4) ∨ e = (s0, 6)) ∧
        (sBad, 4) ∈ layerAt 6 blocks 2 true 1 ∧ (s0, 6) ∈ layerAt 6 blocks 2 true 1 := by
      have hexp1 : expandLayer ⟨2, 3, 3⟩ (layerAt 6 blocks 2 true 0) = [(s0, 6), (sBad, 4)] := by
        rw [layerAt_zero]
        exact expandLayer_singleton_true ⟨2, 3, 3⟩ hunc_s0_b0 h_s0_ne_sBad
      change (∀ e ∈ restrictLayer 2 (expandLayer ⟨2, 3, 3⟩ (layerAt 6 blocks 2 true 0)), _) ∧ _
      rw [hexp1]
      refine sharp_layer_pair_mem (by simp [h_s0_ne_sBad]) (by simp) (by simp) h_s0_ne_sBad.symm ?_
      intro e he h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> contradiction
    -- Layer 2: `L₂` contains exactly `(sBad, 4)` and `(s1, 5)`.
    have hL2 : (∀ e ∈ layerAt 6 blocks 2 true 2, e = (sBad, 4) ∨ e = (s1, 5)) ∧
        (sBad, 4) ∈ layerAt 6 blocks 2 true 2 ∧ (s1, 5) ∈ layerAt 6 blocks 2 true 2 := by
      have hnd2 := expandLayer_keys_nodup (n := 6) ⟨0, 4, 2⟩ (layerAt 6 blocks 2 true 1)
      have hmem_exp : ∀ e ∈ expandLayer ⟨0, 4, 2⟩ (layerAt 6 blocks 2 true 1),
          e = (sBad, 4) ∨ e = (s1, 5) ∨ e = (s0, 6) := by
        intro ⟨v, c⟩ hvc
        have hlook := (assocLookup_eq_some_iff_mem hnd2).mpr hvc
        obtain ⟨⟨e, he, d, hstep⟩, hmin⟩ := (expandLayer_lookup_eq_some_iff _ _ _ _).mp hlook
        rcases hL1.1 e he with rfl | rfl
        · rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hu, _, _⟩
          · left; rfl
          · rw [hunc_sBad_b1] at hu; cases hu
        · rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩
          · right; right; rfl
          · right; left; rfl
      have hbad_in : (sBad, 4) ∈ expandLayer ⟨0, 4, 2⟩ (layerAt 6 blocks 2 true 1) := by
        obtain ⟨c, hc, hcle⟩ := expandLayer_lookup_isSome_of_step ⟨0, 4, 2⟩ _ hL1.2.1
          (Or.inl ⟨rfl, rfl, rfl⟩)
        have hmem := (assocLookup_eq_some_iff_mem hnd2).mp hc
        rcases hmem_exp _ hmem with heq | heq | heq
        · exact heq ▸ hmem
        · exact absurd (congrArg Prod.fst heq) h_sBad_ne_s1
        · exact absurd (congrArg Prod.fst heq) h_s0_ne_sBad.symm
      have hs1_in : (s1, 5) ∈ expandLayer ⟨0, 4, 2⟩ (layerAt 6 blocks 2 true 1) := by
        obtain ⟨c, hc, hcle⟩ := expandLayer_lookup_isSome_of_step ⟨0, 4, 2⟩ _ hL1.2.2
          (Or.inr ⟨rfl, hunc_s0_b1, rfl, rfl⟩)
        have hmem := (assocLookup_eq_some_iff_mem hnd2).mp hc
        rcases hmem_exp _ hmem with heq | heq | heq
        · exact absurd (congrArg Prod.fst heq) h_sBad_ne_s1.symm
        · exact heq ▸ hmem
        · exact absurd (congrArg Prod.fst heq) h_s0_ne_s1.symm
      change (∀ e ∈ restrictLayer 2 (expandLayer ⟨0, 4, 2⟩ (layerAt 6 blocks 2 true 1)), _) ∧ _
      refine sharp_layer_pair_mem hnd2 hbad_in hs1_in h_sBad_ne_s1 ?_
      intro e he h1 h2
      rcases hmem_exp e he with rfl | rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact ⟨by omega, by omega⟩
    -- Layer 3: `L₃` contains exactly `(sBad, 4)` and `(s2, 4)`.
    have hL3 : (∀ e ∈ layerAt 6 blocks 2 true 3, e = (sBad, 4) ∨ e = (s2, 4)) ∧
        (sBad, 4) ∈ layerAt 6 blocks 2 true 3 ∧ (s2, 4) ∈ layerAt 6 blocks 2 true 3 := by
      have hnd3 := expandLayer_keys_nodup (n := 6) ⟨2, 2, 2⟩ (layerAt 6 blocks 2 true 2)
      have hmem_exp : ∀ e ∈ expandLayer ⟨2, 2, 2⟩ (layerAt 6 blocks 2 true 2),
          e = (sBad, 4) ∨ e = (s2, 4) ∨ e = (s1, 5) := by
        intro ⟨v, c⟩ hvc
        have hlook := (assocLookup_eq_some_iff_mem hnd3).mpr hvc
        obtain ⟨⟨e, he, d, hstep⟩, _⟩ := (expandLayer_lookup_eq_some_iff _ _ _ _).mp hlook
        rcases hL2.1 e he with rfl | rfl
        · rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hu, _, _⟩
          · left; rfl
          · rw [hunc_sBad_b2] at hu; cases hu
        · rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩
          · right; right; rfl
          · right; left; rfl
      have hbad_in : (sBad, 4) ∈ expandLayer ⟨2, 2, 2⟩ (layerAt 6 blocks 2 true 2) := by
        obtain ⟨c, hc, _⟩ := expandLayer_lookup_isSome_of_step ⟨2, 2, 2⟩ _ hL2.2.1
          (Or.inl ⟨rfl, rfl, rfl⟩)
        have hmem := (assocLookup_eq_some_iff_mem hnd3).mp hc
        rcases hmem_exp _ hmem with heq | heq | heq
        · exact heq ▸ hmem
        · exact absurd (congrArg Prod.fst heq) h_sBad_ne_s2
        · exact absurd (congrArg Prod.fst heq) h_sBad_ne_s1
      have hs2_in : (s2, 4) ∈ expandLayer ⟨2, 2, 2⟩ (layerAt 6 blocks 2 true 2) := by
        obtain ⟨c, hc, _⟩ := expandLayer_lookup_isSome_of_step ⟨2, 2, 2⟩ _ hL2.2.2
          (Or.inr ⟨rfl, hunc_s1_b2, rfl, rfl⟩)
        have hmem := (assocLookup_eq_some_iff_mem hnd3).mp hc
        rcases hmem_exp _ hmem with heq | heq | heq
        · exact absurd (congrArg Prod.fst heq) h_sBad_ne_s2.symm
        · exact heq ▸ hmem
        · exact absurd (congrArg Prod.fst heq) h_s1_ne_s2.symm
      change (∀ e ∈ restrictLayer 2 (expandLayer ⟨2, 2, 2⟩ (layerAt 6 blocks 2 true 2)), _) ∧ _
      refine sharp_layer_pair_mem hnd3 hbad_in hs2_in h_sBad_ne_s2 ?_
      intro e he h1 h2
      rcases hmem_exp e he with rfl | rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact ⟨by omega, by omega⟩
    -- Layer 4: both `sBad` and `s2` are blocked on `⟨2, 3, 2⟩`.
    have hL4 : (∀ e ∈ layerAt 6 blocks 2 true 4, e = (sBad, 4) ∨ e = (s2, 4)) ∧
        (sBad, 4) ∈ layerAt 6 blocks 2 true 4 ∧ (s2, 4) ∈ layerAt 6 blocks 2 true 4 := by
      have hnd4 := expandLayer_keys_nodup (n := 6) ⟨2, 3, 2⟩ (layerAt 6 blocks 2 true 3)
      have hmem_exp : ∀ e ∈ expandLayer ⟨2, 3, 2⟩ (layerAt 6 blocks 2 true 3),
          e = (sBad, 4) ∨ e = (s2, 4) := by
        intro ⟨v, c⟩ hvc
        have hlook := (assocLookup_eq_some_iff_mem hnd4).mpr hvc
        obtain ⟨⟨e, he, d, hstep⟩, _⟩ := (expandLayer_lookup_eq_some_iff _ _ _ _).mp hlook
        rcases hL3.1 e he with rfl | rfl
        · rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hu, _, _⟩
          · left; rfl
          · rw [hunc_sBad_b3] at hu; cases hu
        · rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hu, _, _⟩
          · right; rfl
          · rw [hunc_s2_b3] at hu; cases hu
      have hbad_in : (sBad, 4) ∈ expandLayer ⟨2, 3, 2⟩ (layerAt 6 blocks 2 true 3) := by
        obtain ⟨c, hc, _⟩ := expandLayer_lookup_isSome_of_step ⟨2, 3, 2⟩ _ hL3.2.1
          (Or.inl ⟨rfl, rfl, rfl⟩)
        have hmem := (assocLookup_eq_some_iff_mem hnd4).mp hc
        rcases hmem_exp _ hmem with heq | heq
        · exact heq ▸ hmem
        · exact absurd (congrArg Prod.fst heq) h_sBad_ne_s2
      have hs2_in : (s2, 4) ∈ expandLayer ⟨2, 3, 2⟩ (layerAt 6 blocks 2 true 3) := by
        obtain ⟨c, hc, _⟩ := expandLayer_lookup_isSome_of_step ⟨2, 3, 2⟩ _ hL3.2.2
          (Or.inl ⟨rfl, rfl, rfl⟩)
        have hmem := (assocLookup_eq_some_iff_mem hnd4).mp hc
        rcases hmem_exp _ hmem with heq | heq
        · exact absurd (congrArg Prod.fst heq) h_sBad_ne_s2.symm
        · exact heq ▸ hmem
      change (∀ e ∈ restrictLayer 2 (expandLayer ⟨2, 3, 2⟩ (layerAt 6 blocks 2 true 3)), _) ∧ _
      refine sharp_layer_pair_mem hnd4 hbad_in hs2_in h_sBad_ne_s2 ?_
      intro e he h1 h2
      rcases hmem_exp e he with rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
    -- Layer 5: both `sBad` and `s2` are blocked on `⟨3, 4, 2⟩`.
    have hL5 : (∀ e ∈ layerAt 6 blocks 2 true 5, e = (sBad, 4) ∨ e = (s2, 4)) ∧
        (sBad, 4) ∈ layerAt 6 blocks 2 true 5 ∧ (s2, 4) ∈ layerAt 6 blocks 2 true 5 := by
      have hnd5 := expandLayer_keys_nodup (n := 6) ⟨3, 4, 2⟩ (layerAt 6 blocks 2 true 4)
      have hmem_exp : ∀ e ∈ expandLayer ⟨3, 4, 2⟩ (layerAt 6 blocks 2 true 4),
          e = (sBad, 4) ∨ e = (s2, 4) := by
        intro ⟨v, c⟩ hvc
        have hlook := (assocLookup_eq_some_iff_mem hnd5).mpr hvc
        obtain ⟨⟨e, he, d, hstep⟩, _⟩ := (expandLayer_lookup_eq_some_iff _ _ _ _).mp hlook
        rcases hL4.1 e he with rfl | rfl
        · rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hu, _, _⟩
          · left; rfl
          · rw [hunc_sBad_b4] at hu; cases hu
        · rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hu, _, _⟩
          · right; rfl
          · rw [hunc_s2_b4] at hu; cases hu
      have hbad_in : (sBad, 4) ∈ expandLayer ⟨3, 4, 2⟩ (layerAt 6 blocks 2 true 4) := by
        obtain ⟨c, hc, _⟩ := expandLayer_lookup_isSome_of_step ⟨3, 4, 2⟩ _ hL4.2.1
          (Or.inl ⟨rfl, rfl, rfl⟩)
        have hmem := (assocLookup_eq_some_iff_mem hnd5).mp hc
        rcases hmem_exp _ hmem with heq | heq
        · exact heq ▸ hmem
        · exact absurd (congrArg Prod.fst heq) h_sBad_ne_s2
      have hs2_in : (s2, 4) ∈ expandLayer ⟨3, 4, 2⟩ (layerAt 6 blocks 2 true 4) := by
        obtain ⟨c, hc, _⟩ := expandLayer_lookup_isSome_of_step ⟨3, 4, 2⟩ _ hL4.2.2
          (Or.inl ⟨rfl, rfl, rfl⟩)
        have hmem := (assocLookup_eq_some_iff_mem hnd5).mp hc
        rcases hmem_exp _ hmem with heq | heq
        · exact absurd (congrArg Prod.fst heq) h_sBad_ne_s2.symm
        · exact heq ▸ hmem
      change (∀ e ∈ restrictLayer 2 (expandLayer ⟨3, 4, 2⟩ (layerAt 6 blocks 2 true 4)), _) ∧ _
      refine sharp_layer_pair_mem hnd5 hbad_in hs2_in h_sBad_ne_s2 ?_
      intro e he h1 h2
      rcases hmem_exp e he with rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
    -- Layer 6: `(s2, 4)` expands across `⟨4, 0, 2⟩` to `(s3, 3)`, forcing min weight `≤ 3`.
    have hnd6 := expandLayer_keys_nodup (n := 6) ⟨4, 0, 2⟩ (layerAt 6 blocks 2 true 5)
    obtain ⟨c3, hc3_look, hc3_le⟩ := expandLayer_lookup_isSome_of_step ⟨4, 0, 2⟩ _ hL5.2.2
      (Or.inr ⟨rfl, hunc_s2_b5, rfl, rfl⟩)
    have hc3_mem : (s3, c3) ∈ expandLayer ⟨4, 0, 2⟩ (layerAt 6 blocks 2 true 5) :=
      (assocLookup_eq_some_iff_mem hnd6).mp hc3_look
    have hne6 : layerAt 6 blocks 2 true 6 ≠ [] :=
      layerAt_ne_nil 6 blocks 2 true (fun _ ↦ by omega) 6
    cases hL6 : layerAt 6 blocks 2 true 6 with
    | nil => exact absurd hL6 hne6
    | cons hd tl =>
      let res := tl.foldl (fun acc e ↦ min acc e.2) hd.2
      have hmin_eq : minLayerWeight (layerAt 6 blocks 2 true 6) = some res := by
        rw [hL6, minLayerWeight_cons]
      rw [← hL6, hmin_eq, Option.getD_some]
      have hres_all := (minLayerWeight_eq_some_iff.mp hmin_eq).2
      have hL6_eq : layerAt 6 blocks 2 true 6 =
          restrictLayer 2 (expandLayer ⟨4, 0, 2⟩ (layerAt 6 blocks 2 true 5)) := rfl
      by_cases hin : (s3, c3) ∈ layerAt 6 blocks 2 true 6
      · exact le_trans (hres_all (s3, c3) hin) hc3_le
      · have hhd_mem :
            hd ∈ restrictLayer 2 (expandLayer ⟨4, 0, 2⟩ (layerAt 6 blocks 2 true 5)) := by
          rw [← hL6_eq, hL6]; exact List.mem_cons_self ..
        have hhd_le := restrictLayer_le_discarded 2 _ hhd_mem hc3_mem (hL6_eq ▸ hin)
        have hres_hd : res ≤ hd.2 := hres_all hd (by rw [hL6]; exact List.mem_cons_self ..)
        exact le_trans (le_trans hres_hd hhd_le) hc3_le
  · have h := (alg1UpperBound_valid_upper_bound sharp_related (W := 2) (by omega)).2
    rw [sharp_mcspOptVal] at h
    exact h

/-- **Greedy suboptimality and width separation witness**: on `(sharp_s₁, sharp_s₂)`,
`mcspOptVal = alg1Exact = alg1UpperBound (W := 2) = 3 < 4 = alg1UpperBound (W := 1)`. -/
theorem sharp_width_separation :
    (mcspOptVal sharp_s₁ sharp_s₂ sharp_related : ℤ) = 3 ∧
    alg1Exact sharp_s₁ sharp_s₂ = 3 ∧
    alg1UpperBound sharp_s₁ sharp_s₂ 2 = 3 ∧
    alg1UpperBound sharp_s₁ sharp_s₂ 1 = 4 ∧
    alg1UpperBound sharp_s₁ sharp_s₂ 2 < alg1UpperBound sharp_s₁ sharp_s₂ 1 := by
  refine ⟨by rw [sharp_mcspOptVal]; rfl, sharp_alg1_exact, sharp_alg1_width_two,
    sharp_alg1_width_one, ?_⟩
  rw [sharp_alg1_width_two, sharp_alg1_width_one]
  omega

/-- **Joint non-vacuity witness**: instantiates the main exact DD (Theorem 1), restricted DD
(Algorithm 1), width-1 greedy equivalence, and complexity theorems simultaneously on the
non-degenerate Example 1 and sharpness instances (`s₁ ≠ s₂`, `n ≥ 6`, `W = 2`). -/
theorem main_theorems_nonvacuous :
    let blocks := sortBlocksDesc (allBlocksGeTwo ex1_s₁ ex1_s₂)
    (mcspExactDD ex1_s₁.length blocks ℤ).IsExactWeightedFor
        (mcspBoolProblem ex1_s₁.length blocks ℤ) ∧
    (mcspRestrictedDD ex1_s₁.length blocks 2 true ℤ).IsRestrictedFor
        (mcspBoolProblem ex1_s₁.length blocks ℤ) ∧
    (∃ p : (mcspExactDD ex1_s₁.length blocks ℤ).Path,
      p.assignment ∈ (mcspExactDD ex1_s₁.length blocks ℤ).opt ∧ p.weight = 3) ∧
    (∃ P : CommonStringPartition sharp_s₁ sharp_s₂,
      (P.size : ℤ) = alg1UpperBound sharp_s₁ sharp_s₂ 2 ∧ P.size = 3) := by
  intro blocks
  have hcomplete : ∀ b, b ∈ blocks ↔ IsValidBlock ex1_s₁ ex1_s₂ b ∧ 2 ≤ b.len := fun _ ↦
    mem_sortBlocksDesc_allBlocksGeTwo_iff ex1_related.length_eq
  have hbounds :
      ∀ b ∈ blocks, 1 ≤ b.len ∧ b.k₁ + b.len ≤ ex1_s₁.length ∧ b.k₂ + b.len ≤ ex1_s₁.length := by
    intro b hb
    have hv := ((hcomplete b).mp hb).1
    exact ⟨hv.1, hv.2.1, ex1_related.length_eq ▸ hv.2.2.1⟩
  obtain ⟨p, hp_opt, hp_w⟩ := mcspExactDD_exists_opt_path (W := ℤ) ex1_related hcomplete
  rw [ex1_mcspOptVal] at hp_w
  obtain ⟨⟨P, hP⟩, _⟩ := alg1UpperBound_valid_upper_bound sharp_related (W := 2) (by omega)
  refine ⟨mcspExactDD_isExactWeightedFor hbounds,
    mcspRestrictedDD_isRestrictedFor hbounds,
    ⟨p, hp_opt, by simpa using hp_w⟩,
    ⟨P, hP, ?_⟩⟩
  have hP3 : (P.size : ℤ) = 3 := hP.trans sharp_alg1_width_two
  omega

end Papers.arxiv_2110_05168
