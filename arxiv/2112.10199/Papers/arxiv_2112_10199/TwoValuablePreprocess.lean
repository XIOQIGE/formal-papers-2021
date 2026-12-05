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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample, Essential Goods, and Fixpoint Preprocessing for 2-Valuable Instances (Section 4)

This module formalizes the first half of Section 4 (*Few valuable goods*, `main.tex:456-472`) of
Garg, Husić, Murhekar, and Végh, *Tractable Fragments of the Maximum Nash Welfare Problem*
(`arXiv:2112.10199`):

1. A concrete counterexample (`twoValuable_literal_weight_counterexample`) showing that the literal
   `N'` edge weight `η_i * log(v_i({g_i, j}))` stated in `main.tex:473` breaks both Lemma 10
   (`lem:matching-weight`, `main.tex:479`) and Lemma 11 (`lem:alg-correctness`, `main.tex:489`).
2. Value-oracle discovery of each agent's essential valuable set `essentialGoods` (`≤ 2` goods).
3. Fixpoint preprocessing (`preprocessLoop`) eliminating zero-utility dead ends, degree-0/degree-1
   goods, forced zero-utility degree-1 agents, and `K_{2,2}` subgraphs while preserving optimal
   Nash welfare.

## Main definitions

* `Papers.arxiv_2112_10199.ceTwoValInstance`: 2-agent, 3-good counterexample instance.
* `Papers.arxiv_2112_10199.essentialGoods`: value-query discovery of each agent's essential
  goods (`≤ 2` goods on 2-valuable instances).
* `Papers.arxiv_2112_10199.PreState`, `Extends`, `PreInv`, `Reduced`, `preprocessLoop`:
  fixpoint preprocessing state, invariants, and reduction loop.

## Main results

* `Papers.arxiv_2112_10199.twoValuable_literal_weight_counterexample`: counterexample to the
  literal `N'` edge weights in `main.tex:473` and Lemma 10 / Lemma 11.
* `Papers.arxiv_2112_10199.essentialGoods_spec`: cardinality `≤ 2` and exact value preservation.
* `Papers.arxiv_2112_10199.preprocessLoop_spec`: correctness and `O((n + m)^4)` step bound of
  fixpoint preprocessing.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Classical boolean predicate helper -/

/-- Convert a proposition to a `Bool` via `Classical.propDecidable`. -/
@[expose] noncomputable def propBool2 (P : Prop) : Bool :=
  @ite Bool P (Classical.propDecidable P) true false

/-- `propBool2 P = true` iff `P`. -/
theorem propBool2_eq_true {P : Prop} : propBool2 P = true ↔ P := by
  unfold propBool2; split_ifs with h <;> simp [h]

/-! ### Counterexample to the literal `N'` weights in `main.tex:473` (Lemma 10 & Lemma 11) -/

/-- Counterexample instance (`n = 2`, `m = 3`, symmetric weights `η = (1, 1)`):
* Agent `0` values `T_0 = {0, 2}` with `v_0({0}) = 10`, `v_0({2}) = 1`, `v_0({0, 2}) = 10`.
* Agent `1` values `T_1 = {1, 2}` with `v_1({1}) = 1`, `v_1({2}) = 0`, `v_1({1, 2}) = 5`. -/
@[expose] def ceTwoValInstance : WeightedInstance 2 3 where
  val :=
    { val := fun i S =>
        if i = 0 then
          if (0 : Fin 3) ∈ S then 10 else if (2 : Fin 3) ∈ S then 1 else 0
        else
          if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 5 else if (1 : Fin 3) ∈ S then 1 else 0
      mono := fun i S T hST => by
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]
          by_cases h0 : (0 : Fin 3) ∈ S
          · rw [ite_eq_left h0, ite_eq_left (hST h0)]
          · rw [ite_eq_right h0]
            by_cases h2 : (2 : Fin 3) ∈ S
            · rw [ite_eq_left h2]; split_ifs with h0T h2T <;> try linarith
              exact absurd (hST h2) h2T
            · rw [ite_eq_right h2]; split_ifs <;> linarith
        · simp only [hi, ↓reduceIte]
          by_cases h12 : (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S
          · rw [ite_eq_left h12, ite_eq_left ⟨hST h12.1, hST h12.2⟩]
          · rw [ite_eq_right h12]
            by_cases h1 : (1 : Fin 3) ∈ S
            · rw [ite_eq_left h1]; split_ifs with h12T h1T <;> try linarith
              exact absurd (hST h1) h1T
            · rw [ite_eq_right h1]; split_ifs <;> linarith }
  val_empty := fun i => by fin_cases i <;> simp
  η := fun _ => 1
  η_pos := fun _ => by norm_num

/-- **Counterexample to literal `N'` weights in `main.tex:473` (Lemma 10 & Lemma 11)**:
On the 2-valuable instance `ceTwoValInstance`, after forcing degree-1 goods `0 → 0` and `1 → 1`,
both agents lie in `N'` and share good `2`. Under the literal edge weights
`w_lit(i, 2) = η_i * log(v_i({g_i, 2}))` from `main.tex:473`, we have
`w_lit(0, 2) = log 10 > log 5 = w_lit(1, 2)`, so the unique maximum-weight matching assigns good `2`
to agent `0` (`NW = √10`), whereas assigning good `2` to agent `1` achieves `NW = √50 > √10`.
Moreover, the literal weight of the matching corresponding to `x_opt` (`log 5`) strictly disagrees
with `|N \ N'| C + (∑ η_i) log NW(x_opt) = log 50`. -/
theorem twoValuable_literal_weight_counterexample :
    ceTwoValInstance.IsKValuable 2 ∧
    let xLit : BundleAllocation 2 3 :=
      { bundle := fun i => if i = 0 then {0, 2} else {1}
        pairwiseDisjoint := fun a b hab => by
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide }
    let xOpt : BundleAllocation 2 3 :=
      { bundle := fun i => if i = 0 then {0} else {1, 2}
        pairwiseDisjoint := fun a b hab => by
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide }
    xLit.IsComplete ∧ xOpt.IsComplete ∧
    ceTwoValInstance.η 1 * Real.log (ceTwoValInstance.val.val 1 {1, 2}) <
      ceTwoValInstance.η 0 * Real.log (ceTwoValInstance.val.val 0 {0, 2}) ∧
    ceTwoValInstance.nashWelfare xLit < ceTwoValInstance.nashWelfare xOpt ∧
    ceTwoValInstance.η 1 * Real.log (ceTwoValInstance.val.val 1 {1, 2}) ≠
      ceTwoValInstance.totalWeight * Real.log (ceTwoValInstance.nashWelfare xOpt) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨{0, 2}, by decide, fun S => ?_⟩
      simp [ceTwoValInstance]
    · refine ⟨{1, 2}, by decide, fun S => ?_⟩
      simp [ceTwoValInstance]
  · intro g; fin_cases g
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · intro g; fin_cases g
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  · simp only [ceTwoValInstance, one_mul, Fin.reduceEq, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true, and_self]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · set xLit : BundleAllocation 2 3 :=
      { bundle := fun i => if i = 0 then {0, 2} else {1}
        pairwiseDisjoint := fun a b hab => by
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide }
    set xOpt : BundleAllocation 2 3 :=
      { bundle := fun i => if i = 0 then {0} else {1, 2}
        pairwiseDisjoint := fun a b hab => by
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide }
    have hposL : ∀ i : Fin 2, 0 < ceTwoValInstance.val.val i (xLit.bundle i) := fun i => by
      fin_cases i <;> simp [ceTwoValInstance, xLit]
    have hposO : ∀ i : Fin 2, 0 < ceTwoValInstance.val.val i (xOpt.bundle i) := fun i => by
      fin_cases i <;> simp [ceTwoValInstance, xOpt]
    rw [ceTwoValInstance.nashWelfare_lt_iff_log_sum_lt (by norm_num) hposL hposO]
    simp only [Fin.sum_univ_two, ceTwoValInstance, xLit, xOpt, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
      and_false, one_mul, Real.log_one, add_zero]
    exact lt_add_of_pos_right _ (Real.log_pos (by norm_num))
  · set xOpt : BundleAllocation 2 3 :=
      { bundle := fun i => if i = 0 then {0} else {1, 2}
        pairwiseDisjoint := fun a b hab => by
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide }
    have hposO : ∀ i : Fin 2, 0 < ceTwoValInstance.val.val i (xOpt.bundle i) := fun i => by
      fin_cases i <;> simp [ceTwoValInstance, xOpt]
    have hlog := ceTwoValInstance.log_nashWelfare (by norm_num) hposO
    have htw : ceTwoValInstance.totalWeight ≠ 0 :=
      (ceTwoValInstance.totalWeight_pos (by norm_num)).ne'
    rw [hlog, mul_div_cancel₀ _ htw]
    simp only [Fin.sum_univ_two, ceTwoValInstance, xOpt, ↓reduceIte, Fin.reduceEq,
      Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self, one_mul, Fin.isValue]
    have hpos10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    linarith

/-! ### Value-query identification of essential goods (`≤ 2` goods per agent) -/

/-- Essential goods of agent `i`, identified directly via value-oracle queries on singletons and
pairs: good `g` is essential iff `v_i({g}) > 0` or some `g'` has `v_i({g, g'}) > v_i({g'})`. -/
noncomputable def essentialGoods {n m : ℕ} (I : WeightedInstance n m) (i : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter fun g =>
    propBool2 (0 < I.val.val i {g} ∨ ∃ g' : Fin m, I.val.val i {g'} < I.val.val i {g, g'})

/-- Membership characterization for `essentialGoods`. -/
theorem mem_essentialGoods_iff {n m : ℕ} {I : WeightedInstance n m} {i : Fin n} {g : Fin m} :
    g ∈ essentialGoods I i ↔
      0 < I.val.val i {g} ∨ ∃ g' : Fin m, I.val.val i {g'} < I.val.val i {g, g'} := by
  simp [essentialGoods, propBool2_eq_true]

/-- On any 2-valuable instance, `essentialGoods I i` has cardinality at most `2` and captures the
exact valuation `v_i(S) = v_i(S ∩ essentialGoods I i)` for every bundle `S`. -/
theorem essentialGoods_spec {n m : ℕ} {I : WeightedInstance n m} (h2v : I.IsKValuable 2)
    (i : Fin n) :
    (essentialGoods I i).card ≤ 2 ∧
    ∀ S : Finset (Fin m), I.val.val i S = I.val.val i (S ∩ essentialGoods I i) := by
  obtain ⟨T, hTcard, hTval⟩ := h2v i
  have hsub : essentialGoods I i ⊆ T := by
    intro g hg
    by_contra hgT
    rcases mem_essentialGoods_iff.mp hg with hpos | ⟨g', hlt⟩
    · have h0 : ({g} : Finset (Fin m)) ∩ T = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hxT⟩; exact hgT hxT
      rw [hTval {g}, h0, I.val_empty i] at hpos
      exact lt_irrefl 0 hpos
    · have heq : ({g, g'} : Finset (Fin m)) ∩ T = ({g'} : Finset (Fin m)) ∩ T := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hxT⟩
          · exact absurd hxT hgT
          · exact ⟨rfl, hxT⟩
        · rintro ⟨rfl, hxT⟩; exact ⟨Or.inr rfl, hxT⟩
      rw [hTval {g, g'}, heq, ← hTval {g'}] at hlt
      exact lt_irrefl _ hlt
  refine ⟨(Finset.card_le_card hsub).trans hTcard, fun S => ?_⟩
  have hle_inter : I.val.val i (S ∩ essentialGoods I i) ≤ I.val.val i S :=
    I.val.mono i Finset.inter_subset_left
  apply le_antisymm _ hle_inter
  have hcard_ST : (S ∩ T).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hTcard
  rw [hTval S]
  rcases Nat.le_succ_iff.mp hcard_ST with hle1 | hcard2
  · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
    · have hemp : S ∩ T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      rw [hemp, I.val_empty i]; exact I.val_nonneg i _
    · obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard1
      rw [hg]
      have hgS : g ∈ S := (Finset.mem_inter.mp (hg ▸ Finset.mem_singleton_self g)).1
      by_cases hpos : 0 < I.val.val i {g}
      · have hgE : g ∈ essentialGoods I i := mem_essentialGoods_iff.mpr (Or.inl hpos)
        exact I.val.mono i (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hgS, hgE⟩))
      · have h0 : I.val.val i {g} = 0 := le_antisymm (not_lt.mp hpos) (I.val_nonneg i _)
        rw [h0]; exact I.val_nonneg i _
  · obtain ⟨g₁, g₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
    rw [hpair]
    have hg1S : g₁ ∈ S := (Finset.mem_inter.mp (hpair ▸ Finset.mem_insert_self g₁ {g₂})).1
    have hg2S : g₂ ∈ S := (Finset.mem_inter.mp (hpair ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self g₂))).1
    by_cases h1E : g₁ ∈ essentialGoods I i
    · by_cases h2E : g₂ ∈ essentialGoods I i
      · apply I.val.mono i
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hg1S, h1E⟩
        · exact Finset.mem_inter.mpr ⟨hg2S, h2E⟩
      · have hnot : ¬ (I.val.val i {g₁} < I.val.val i {g₂, g₁}) := fun hlt =>
          h2E (mem_essentialGoods_iff.mpr (Or.inr ⟨g₁, hlt⟩))
        have hpair_comm : ({g₁, g₂} : Finset (Fin m)) = {g₂, g₁} := Finset.pair_comm g₁ g₂
        calc I.val.val i {g₁, g₂} = I.val.val i {g₂, g₁} := by rw [hpair_comm]
          _ ≤ I.val.val i {g₁} := not_lt.mp hnot
          _ ≤ I.val.val i (S ∩ essentialGoods I i) :=
              I.val.mono i (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hg1S, h1E⟩))
    · have hnot1 : ¬ (I.val.val i {g₂} < I.val.val i {g₁, g₂}) := fun hlt =>
        h1E (mem_essentialGoods_iff.mpr (Or.inr ⟨g₂, hlt⟩))
      by_cases h2E : g₂ ∈ essentialGoods I i
      · calc I.val.val i {g₁, g₂} ≤ I.val.val i {g₂} := not_lt.mp hnot1
          _ ≤ I.val.val i (S ∩ essentialGoods I i) :=
              I.val.mono i (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hg2S, h2E⟩))
      · have hnot2 : ¬ (0 < I.val.val i {g₂}) := fun hpos =>
          h2E (mem_essentialGoods_iff.mpr (Or.inl hpos))
        have h0 : I.val.val i {g₂} = 0 := le_antisymm (not_lt.mp hnot2) (I.val_nonneg i _)
        calc I.val.val i {g₁, g₂} ≤ I.val.val i {g₂} := not_lt.mp hnot1
          _ = 0 := h0
          _ ≤ I.val.val i (S ∩ essentialGoods I i) := I.val_nonneg i _

/-! ### Fixpoint preprocessing state and invariants -/

/-- Preprocessing state tracking forced partial bundles `cur`, remaining active goods `remM`, and
remaining active agents `remN`. -/
structure PreState (n m : ℕ) where
  /-- Forced partial bundles already assigned to agents. -/
  cur : Fin n → Finset (Fin m)
  /-- Remaining active goods. -/
  remM : Finset (Fin m)
  /-- Remaining active agents. -/
  remN : Finset (Fin n)

/-- Complete allocation `y` extends preprocessing state `ps` relative to essential sets `E`. -/
@[expose] def Extends {n m : ℕ} (E : Fin n → Finset (Fin m)) (ps : PreState n m)
    (y : BundleAllocation n m) : Prop :=
  y.IsComplete ∧ (∀ i : Fin n, ps.cur i ⊆ y.bundle i) ∧
    (∀ i : Fin n, y.bundle i ∩ E i ⊆ ps.cur i ∪ (E i ∩ ps.remM))

/-- Core invariant preserved across every preprocessing reduction step. -/
structure PreInv {n m : ℕ} (I : WeightedInstance n m) (E : Fin n → Finset (Fin m))
    (ps : PreState n m) : Prop where
  /-- Every forced bundle is contained in the agent's essential set. -/
  cur_sub_E : ∀ i : Fin n, ps.cur i ⊆ E i
  /-- Forced bundles of distinct agents are pairwise disjoint. -/
  cur_disj : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → Disjoint (ps.cur i₁) (ps.cur i₂)
  /-- Every forced bundle is disjoint from the remaining active goods. -/
  cur_disj_remM : ∀ i : Fin n, Disjoint (ps.cur i) ps.remM
  /-- Every deactivated agent already has positive utility and no active essential goods left. -/
  inactive_done : ∀ i : Fin n, i ∉ ps.remN →
    0 < I.val.val i (ps.cur i) ∧ Disjoint (E i) ps.remM
  /-- Optimal Nash welfare is preserved among complete allocations extending `ps`. -/
  opt_pres : ∀ x : BundleAllocation n m, x.IsComplete → 0 < I.nashWelfare x →
    ∃ y : BundleAllocation n m, Extends E ps y ∧ I.nashWelfare x ≤ I.nashWelfare y

/-- Active essential goods of agent `i` as a deterministic sorted list. -/
@[expose] def activeGoods {n m : ℕ} (E : Fin n → Finset (Fin m)) (ps : PreState n m)
    (i : Fin n) : List (Fin m) :=
  (List.finRange m).filter fun j => decide (j ∈ E i ∧ j ∈ ps.remM)

/-- Active agents who find good `j` essential, as a deterministic list. -/
@[expose] def activeOwners {n m : ℕ} (E : Fin n → Finset (Fin m)) (ps : PreState n m)
    (j : Fin m) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ∈ ps.remN ∧ j ∈ E i)

/-- Membership characterization for `activeGoods`. -/
theorem mem_activeGoods_iff {n m : ℕ} {E : Fin n → Finset (Fin m)} {ps : PreState n m}
    {i : Fin n} {j : Fin m} : j ∈ activeGoods E ps i ↔ j ∈ E i ∩ ps.remM := by
  simp [activeGoods, List.mem_filter, List.mem_finRange, Finset.mem_inter]

/-- `activeGoods` has no duplicate entries. -/
theorem activeGoods_nodup {n m : ℕ} (E : Fin n → Finset (Fin m)) (ps : PreState n m)
    (i : Fin n) : (activeGoods E ps i).Nodup :=
  (List.nodup_finRange m).filter _

/-- Length of `activeGoods` equals `(E i ∩ ps.remM).card`. -/
theorem activeGoods_length {n m : ℕ} (E : Fin n → Finset (Fin m)) (ps : PreState n m)
    (i : Fin n) : (activeGoods E ps i).length = (E i ∩ ps.remM).card := by
  have hto : (activeGoods E ps i).toFinset = E i ∩ ps.remM := by
    ext j; simp [mem_activeGoods_iff]
  rw [← hto, List.toFinset_card_of_nodup (activeGoods_nodup E ps i)]

/-- Membership characterization for `activeOwners`. -/
theorem mem_activeOwners_iff {n m : ℕ} {E : Fin n → Finset (Fin m)} {ps : PreState n m}
    {j : Fin m} {i : Fin n} : i ∈ activeOwners E ps j ↔ i ∈ ps.remN ∧ j ∈ E i := by
  simp [activeOwners, List.mem_filter, List.mem_finRange]

/-- `activeOwners` has no duplicate entries. -/
theorem activeOwners_nodup {n m : ℕ} (E : Fin n → Finset (Fin m)) (ps : PreState n m)
    (j : Fin m) : (activeOwners E ps j).Nodup :=
  (List.nodup_finRange n).filter _

/-- A reduced preprocessing state satisfies all structural conditions required to construct the
simple weighted matching graph `H`. -/
structure Reduced {n m : ℕ} (I : WeightedInstance n m) (E : Fin n → Finset (Fin m))
    (ps : PreState n m) : Prop where
  /-- Every active agent with positive current value has exactly 1 active essential good. -/
  deg_pos_val : ∀ i ∈ ps.remN, 0 < I.val.val i (ps.cur i) → (E i ∩ ps.remM).card = 1
  /-- Every active agent with zero current value has exactly 2 active essential goods. -/
  deg_zero_val : ∀ i ∈ ps.remN, I.val.val i (ps.cur i) = 0 → (E i ∩ ps.remM).card = 2
  /-- No two distinct zero-utility active agents share the same pair of active essential goods. -/
  no_k22 : ∀ i₁ ∈ ps.remN, ∀ i₂ ∈ ps.remN,
    I.val.val i₁ (ps.cur i₁) = 0 → I.val.val i₂ (ps.cur i₂) = 0 →
    E i₁ ∩ ps.remM = E i₂ ∩ ps.remM → i₁ = i₂

/-- Outcome of one preprocessing reduction step. -/
private inductive PreStepRes (n m : ℕ) where
  | zeroNW
  | reduced (ps : PreState n m)
  | progress (ps : PreState n m)

/-- Perform one reduction pass checking the six elimination rules in priority order:
1. Active agent with `v_i(cur i) = 0` and 0 active goods → `zeroNW`.
2. Active agent with `v_i(cur i) > 0` and 0 active goods → deactivate `i`.
3. Active good with 0 active owners → remove `j`.
4. Active good with unique active owner `i` → force `j` into `cur i`, remove `j`.
5. Active agent with `v_i(cur i) = 0` and unique active good `j` → force `j` into `cur i`,
   deactivate `i` (or `zeroNW` if `v_i(cur i ∪ {j}) = 0`).
6. Pair `i₁ ≠ i₂` of zero-utility active agents sharing identical 2 active goods `{j₁, j₂}`
   (`K_{2,2}`) → force the higher-NW pairing (or `zeroNW` if both pairings yield `0`). -/
private noncomputable def preStep {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) (ps : PreState n m) : PreStepRes n m :=
  let agents := List.finRange n
  let goods := List.finRange m
  -- Rules 1 & 2: active agent with 0 active goods.
  match agents.find? fun i => decide (i ∈ ps.remN ∧ activeGoods E ps i = []) with
  | some i =>
    if propBool2 (I.val.val i (ps.cur i) = 0) then
      .zeroNW
    else
      .progress { cur := ps.cur, remM := ps.remM, remN := ps.remN.erase i }
  | none =>
    -- Rule 3: active good with 0 active owners.
    match goods.find? fun j => decide (j ∈ ps.remM ∧ activeOwners E ps j = []) with
    | some j =>
      .progress { cur := ps.cur, remM := ps.remM.erase j, remN := ps.remN }
    | none =>
      -- Rule 4: active good with unique active owner `i`.
      match goods.find? fun j =>
          decide (j ∈ ps.remM ∧ (activeOwners E ps j).length = 1) with
      | some j =>
        match activeOwners E ps j with
        | [i] =>
          .progress
            { cur := fun k => if k = i then insert j (ps.cur i) else ps.cur k
              remM := ps.remM.erase j
              remN := ps.remN }
        | _ => .reduced ps
      | none =>
        -- Rule 5: active agent with `v_i(cur i) = 0` and unique active good `j`.
        match agents.find? fun i =>
            propBool2 (i ∈ ps.remN ∧ I.val.val i (ps.cur i) = 0 ∧
              (activeGoods E ps i).length = 1) with
        | some i =>
          match activeGoods E ps i with
          | [j] =>
            if propBool2 (0 < I.val.val i (insert j (ps.cur i))) then
              .progress
                { cur := fun k => if k = i then insert j (ps.cur i) else ps.cur k
                  remM := ps.remM.erase j
                  remN := ps.remN.erase i }
            else
              .zeroNW
          | _ => .reduced ps
        | none =>
          -- Rule 6: `K_{2,2}` pair `i₁ ≠ i₂` of zero-utility agents with same 2 active goods.
          let pairs := agents.flatMap fun i₁ => agents.map fun i₂ => (i₁, i₂)
          match pairs.find? fun p =>
              propBool2 (p.1 ∈ ps.remN ∧ p.2 ∈ ps.remN ∧ p.1 ≠ p.2 ∧
                I.val.val p.1 (ps.cur p.1) = 0 ∧ I.val.val p.2 (ps.cur p.2) = 0 ∧
                (activeGoods E ps p.1).length = 2 ∧
                activeGoods E ps p.1 = activeGoods E ps p.2) with
          | some (i₁, i₂) =>
            match activeGoods E ps i₁ with
            | [j₁, j₂] =>
              let sA := (I.val.val i₁ (insert j₁ (ps.cur i₁))) ^ (I.η i₁) *
                (I.val.val i₂ (insert j₂ (ps.cur i₂))) ^ (I.η i₂)
              let sB := (I.val.val i₁ (insert j₂ (ps.cur i₁))) ^ (I.η i₁) *
                (I.val.val i₂ (insert j₁ (ps.cur i₂))) ^ (I.η i₂)
              let (g₁, g₂) := if propBool2 (sB ≤ sA) then (j₁, j₂) else (j₂, j₁)
              if propBool2 (0 < I.val.val i₁ (insert g₁ (ps.cur i₁)) ∧
                  0 < I.val.val i₂ (insert g₂ (ps.cur i₂))) then
                .progress
                  { cur := fun k =>
                      if k = i₁ then insert g₁ (ps.cur i₁)
                      else if k = i₂ then insert g₂ (ps.cur i₂)
                      else ps.cur k
                    remM := (ps.remM.erase j₁).erase j₂
                    remN := (ps.remN.erase i₁).erase i₂ }
              else
                .zeroNW
            | _ => .reduced ps
          | none => .reduced ps

/-- Helper: transfer a single good `j` into agent `i₀`'s bundle in a complete allocation `y`. -/
private def moveGoodTo {n m : ℕ} (y : BundleAllocation n m) (i₀ : Fin n) (j : Fin m) :
    BundleAllocation n m where
  bundle k := if k = i₀ then insert j (y.bundle i₀) else (y.bundle k).erase j
  pairwiseDisjoint a b hab := by
    dsimp only
    rw [Finset.disjoint_left]
    intro x hxa hxb
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
    · exact hab (ha.trans hb.symm)
    · rw [ite_eq_left ha] at hxa; rw [ite_eq_right hb] at hxb
      obtain ⟨hxne, hxb'⟩ := Finset.mem_erase.mp hxb
      rcases Finset.mem_insert.mp hxa with rfl | hxa'
      · exact hxne rfl
      · exact Finset.disjoint_left.mp (y.pairwiseDisjoint (ha ▸ hab)) hxa' hxb'
    · rw [ite_eq_right ha] at hxa; rw [ite_eq_left hb] at hxb
      obtain ⟨hxne, hxa'⟩ := Finset.mem_erase.mp hxa
      rcases Finset.mem_insert.mp hxb with rfl | hxb'
      · exact hxne rfl
      · exact Finset.disjoint_left.mp (y.pairwiseDisjoint (hb ▸ hab)) hxa' hxb'
    · rw [ite_eq_right ha] at hxa; rw [ite_eq_right hb] at hxb
      exact Finset.disjoint_left.mp (y.pairwiseDisjoint hab)
        (Finset.mem_of_mem_erase hxa) (Finset.mem_of_mem_erase hxb)

private theorem moveGoodTo_isComplete {n m : ℕ} {y : BundleAllocation n m} (hc : y.IsComplete)
    (i₀ : Fin n) (j : Fin m) : (moveGoodTo y i₀ j).IsComplete := by
  intro g
  by_cases hg : g = j
  · subst hg; exact ⟨i₀, by simp [moveGoodTo]⟩
  · obtain ⟨k, hk⟩ := hc g
    refine ⟨k, ?_⟩
    simp only [moveGoodTo]
    split_ifs with h
    · exact Finset.mem_insert_of_mem (h ▸ hk)
    · exact Finset.mem_erase.mpr ⟨hg, hk⟩

/-- Helper: swap goods `g₁` (currently in `y.bundle i₂`) and `g₂` (currently in `y.bundle i₁`)
between two distinct agents `i₁ ≠ i₂`. -/
private def swapTwoGoods {n m : ℕ} (y : BundleAllocation n m) {i₁ i₂ : Fin n} (hne_i : i₁ ≠ i₂)
    {g₁ g₂ : Fin m} (hne_g : g₁ ≠ g₂) (hg1 : g₁ ∈ y.bundle i₂) (hg2 : g₂ ∈ y.bundle i₁) :
    BundleAllocation n m where
  bundle k :=
    if k = i₁ then insert g₁ ((y.bundle i₁).erase g₂)
    else if k = i₂ then insert g₂ ((y.bundle i₂).erase g₁)
    else y.bundle k
  pairwiseDisjoint a b hab := by
    dsimp only
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have hdis := y.pairwiseDisjoint hab
    have hnot1 : ∀ k ≠ i₁, g₂ ∉ y.bundle k := fun k hk hmem =>
      Finset.disjoint_left.mp (y.pairwiseDisjoint hk) hmem hg2
    have hnot2 : ∀ k ≠ i₂, g₁ ∉ y.bundle k := fun k hk hmem =>
      Finset.disjoint_left.mp (y.pairwiseDisjoint hk) hmem hg1
    by_cases ha1 : a = i₁
    · subst ha1; rw [ite_eq_left rfl] at hxa
      rw [ite_eq_right hab.symm] at hxb
      by_cases hb2 : b = i₂
      · subst hb2; rw [ite_eq_left rfl] at hxb
        rcases Finset.mem_insert.mp hxa with rfl | hxa'
        · rcases Finset.mem_insert.mp hxb with hEq | hxb'
          · exact hne_g hEq
          · exact (Finset.mem_erase.mp hxb').1 rfl
        · rcases Finset.mem_insert.mp hxb with rfl | hxb'
          · exact (Finset.mem_erase.mp hxa').1 rfl
          · exact Finset.disjoint_left.mp hdis (Finset.mem_of_mem_erase hxa')
              (Finset.mem_of_mem_erase hxb')
      · rw [ite_eq_right hb2] at hxb
        rcases Finset.mem_insert.mp hxa with rfl | hxa'
        · exact hnot2 b hb2 hxb
        · exact Finset.disjoint_left.mp hdis (Finset.mem_of_mem_erase hxa') hxb
    · rw [ite_eq_right ha1] at hxa
      by_cases ha2 : a = i₂
      · subst ha2; rw [ite_eq_left rfl] at hxa
        by_cases hb1 : b = i₁
        · subst hb1; rw [ite_eq_left rfl] at hxb
          rcases Finset.mem_insert.mp hxa with rfl | hxa'
          · rcases Finset.mem_insert.mp hxb with hEq | hxb'
            · exact hne_g hEq.symm
            · exact (Finset.mem_erase.mp hxb').1 rfl
          · rcases Finset.mem_insert.mp hxb with rfl | hxb'
            · exact (Finset.mem_erase.mp hxa').1 rfl
            · exact Finset.disjoint_left.mp hdis (Finset.mem_of_mem_erase hxa')
                (Finset.mem_of_mem_erase hxb')
        · rw [ite_eq_right hb1, ite_eq_right hab.symm] at hxb
          rcases Finset.mem_insert.mp hxa with rfl | hxa'
          · exact hnot1 b hb1 hxb
          · exact Finset.disjoint_left.mp hdis (Finset.mem_of_mem_erase hxa') hxb
      · rw [ite_eq_right ha2] at hxa
        by_cases hb1 : b = i₁
        · subst hb1; rw [ite_eq_left rfl] at hxb
          rcases Finset.mem_insert.mp hxb with rfl | hxb'
          · exact hnot2 a ha2 hxa
          · exact Finset.disjoint_left.mp hdis hxa (Finset.mem_of_mem_erase hxb')
        · rw [ite_eq_right hb1] at hxb
          by_cases hb2 : b = i₂
          · subst hb2; rw [ite_eq_left rfl] at hxb
            rcases Finset.mem_insert.mp hxb with rfl | hxb'
            · exact hnot1 a ha1 hxa
            · exact Finset.disjoint_left.mp hdis hxa (Finset.mem_of_mem_erase hxb')
          · rw [ite_eq_right hb2] at hxb
            exact Finset.disjoint_left.mp hdis hxa hxb

private theorem swapTwoGoods_isComplete {n m : ℕ} {y : BundleAllocation n m} (hc : y.IsComplete)
    {i₁ i₂ : Fin n} (hne_i : i₁ ≠ i₂) {g₁ g₂ : Fin m} (hne_g : g₁ ≠ g₂)
    (hg1 : g₁ ∈ y.bundle i₂) (hg2 : g₂ ∈ y.bundle i₁) :
    (swapTwoGoods y hne_i hne_g hg1 hg2).IsComplete := by
  intro g
  by_cases h1 : g = g₁
  · subst h1; exact ⟨i₁, by simp [swapTwoGoods]⟩
  · by_cases h2 : g = g₂
    · subst h2; exact ⟨i₂, by simp [swapTwoGoods, hne_i.symm]⟩
    · obtain ⟨k, hk⟩ := hc g
      refine ⟨k, ?_⟩
      simp only [swapTwoGoods]
      split_ifs with hk1 hk2
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, hk1 ▸ hk⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h1, hk2 ▸ hk⟩)
      · exact hk

/-- Full specification of `preStep`:
* `.zeroNW`: no complete allocation has strictly positive Nash welfare;
* `.reduced ps'`: `ps' = ps` and `Reduced I E ps` holds;
* `.progress ps'`: `PreInv I E ps'` holds and `ps'.remN.card + ps'.remM.card` strictly decreases. -/
private theorem preStep_spec {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEcard : ∀ i, (E i).card ≤ 2)
    (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i))
    {ps : PreState n m} (hinv : PreInv I E ps) :
    match preStep I E ps with
    | .zeroNW => ∀ x : BundleAllocation n m, x.IsComplete → I.nashWelfare x = 0
    | .reduced ps' => ps' = ps ∧ Reduced I E ps
    | .progress ps' => PreInv I E ps' ∧
        ps'.remN.card + ps'.remM.card < ps.remN.card + ps.remM.card := by
  unfold preStep; dsimp only
  set agents := List.finRange n
  set goods := List.finRange m
  have hmem_ag : ∀ i : Fin n, i ∈ agents := List.mem_finRange
  have hmem_gd : ∀ j : Fin m, j ∈ goods := List.mem_finRange
  -- Helper: if `v_i(cur i) > 0`, then `cur i` is nonempty, hence `|E i ∩ remM| ≤ 1`.
  have hcard_le_one_of_pos : ∀ i : Fin n, 0 < I.val.val i (ps.cur i) →
      (E i ∩ ps.remM).card ≤ 1 := by
    intro i hpos
    have hne : (ps.cur i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; rw [hemp, I.val_empty i] at hpos; exact lt_irrefl 0 hpos
    have h1 : 1 ≤ (ps.cur i).card := Finset.one_le_card.mpr hne
    have hdisj : Disjoint (ps.cur i) (E i ∩ ps.remM) :=
      (hinv.cur_disj_remM i).mono_right Finset.inter_subset_right
    have hunion : ps.cur i ∪ (E i ∩ ps.remM) ⊆ E i :=
      Finset.union_subset (hinv.cur_sub_E i) Finset.inter_subset_left
    have hsum : (ps.cur i).card + (E i ∩ ps.remM).card ≤ (E i).card := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hunion
    have := hEcard i; omega
  -- Helper: if no extension of `ps` has `0 < NW`, then every complete allocation has `NW = 0`.
  have hzero_of_no_ext : (∀ y : BundleAllocation n m, Extends E ps y → I.nashWelfare y = 0) →
      ∀ x : BundleAllocation n m, x.IsComplete → I.nashWelfare x = 0 := by
    intro hno x hx
    by_contra hne
    have hpos : 0 < I.nashWelfare x := lt_of_le_of_ne (I.nashWelfare_nonneg x) (Ne.symm hne)
    obtain ⟨y, hy_ext, hle⟩ := hinv.opt_pres x hx hpos
    rw [hno y hy_ext] at hle; linarith
  -- Match Rules 1 & 2.
  cases h1 : agents.find? fun i => decide (i ∈ ps.remN ∧ activeGoods E ps i = []) with
  | some i =>
    dsimp only
    have hp1 := List.find?_some h1
    obtain ⟨hiN, hnil⟩ := of_decide_eq_true hp1
    have hdisj_i : Disjoint (E i) ps.remM := by
      rw [Finset.disjoint_left]
      intro j hjE hjM
      have hm : j ∈ activeGoods E ps i := mem_activeGoods_iff.mpr (Finset.mem_inter.mpr ⟨hjE, hjM⟩)
      rw [hnil] at hm; cases hm
    have hinter_emp : E i ∩ ps.remM = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj_i
    by_cases hv0 : I.val.val i (ps.cur i) = 0
    · rw [ite_eq_left (propBool2_eq_true.mpr hv0)]
      refine hzero_of_no_ext fun y hy => I.nashWelfare_eq_zero_of_exists_zero ⟨i, ?_⟩
      have hsub : y.bundle i ∩ E i ⊆ ps.cur i := by
        simpa [hinter_emp] using hy.2.2 i
      exact le_antisymm (by rw [hEval i]; exact (I.val.mono i hsub).trans hv0.le)
        (I.val_nonneg i _)
    · rw [ite_eq_right (propBool2_eq_true.not.mpr hv0)]
      have hvpos : 0 < I.val.val i (ps.cur i) :=
        lt_of_le_of_ne (I.val_nonneg i _) (Ne.symm hv0)
      refine ⟨{ cur_sub_E := hinv.cur_sub_E
                cur_disj := hinv.cur_disj
                cur_disj_remM := hinv.cur_disj_remM
                inactive_done := fun k hk => by
                  by_cases hki : k = i
                  · subst hki; exact ⟨hvpos, hdisj_i⟩
                  · exact hinv.inactive_done k (fun hm => hk (Finset.mem_erase.mpr ⟨hki, hm⟩))
                opt_pres := hinv.opt_pres }, ?_⟩
      have hlt : (ps.remN.erase i).card < ps.remN.card := Finset.card_erase_lt_of_mem hiN
      dsimp only; omega
  | none =>
    dsimp only
    have hno12 : ∀ i ∈ ps.remN, 0 < (E i ∩ ps.remM).card := by
      intro i hiN
      rw [← activeGoods_length]
      have hne := List.find?_eq_none.mp h1 i (hmem_ag i)
      by_contra h0
      have hnil : activeGoods E ps i = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact hne (decide_eq_true ⟨hiN, hnil⟩)
    -- Match Rule 3.
    cases h3 : goods.find? fun j => decide (j ∈ ps.remM ∧ activeOwners E ps j = []) with
    | some j =>
      dsimp only
      have hp3 := List.find?_some h3
      obtain ⟨hjM, hnil⟩ := of_decide_eq_true hp3
      have hj_not_E : ∀ k : Fin n, j ∉ E k := by
        intro k hkE
        by_cases hkN : k ∈ ps.remN
        · have hm : k ∈ activeOwners E ps j := mem_activeOwners_iff.mpr ⟨hkN, hkE⟩
          rw [hnil] at hm; cases hm
        · exact Finset.disjoint_left.mp (hinv.inactive_done k hkN).2 hkE hjM
      have hinter_eq : ∀ k : Fin n, E k ∩ ps.remM.erase j = E k ∩ ps.remM := fun k => by
        ext g; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨h1', _, h2'⟩ => ⟨h1', h2'⟩,
          fun ⟨h1', h2'⟩ => ⟨h1', fun hEq => hj_not_E k (hEq ▸ h1'), h2'⟩⟩
      refine ⟨{ cur_sub_E := hinv.cur_sub_E
                cur_disj := hinv.cur_disj
                cur_disj_remM := fun k =>
                  (hinv.cur_disj_remM k).mono_right (Finset.erase_subset _ _)
                inactive_done := fun k hk => ⟨(hinv.inactive_done k hk).1,
                  (hinv.inactive_done k hk).2.mono_right (Finset.erase_subset _ _)⟩
                opt_pres := fun x hx hpos => by
                  obtain ⟨y, hy, hle⟩ := hinv.opt_pres x hx hpos
                  exact ⟨y, ⟨hy.1, hy.2.1, fun k => by rw [hinter_eq k]; exact hy.2.2 k⟩, hle⟩ },
        ?_⟩
      have hlt : (ps.remM.erase j).card < ps.remM.card := Finset.card_erase_lt_of_mem hjM
      omega
    | none =>
      dsimp only
      -- Match Rule 4.
      cases h4 : goods.find? fun j =>
          decide (j ∈ ps.remM ∧ (activeOwners E ps j).length = 1) with
      | some j =>
        dsimp only
        have hp4 := List.find?_some h4
        obtain ⟨hjM, hlen1⟩ := of_decide_eq_true hp4
        obtain ⟨i₀, hi0_eq⟩ := List.length_eq_one_iff.mp hlen1
        rw [hi0_eq]; dsimp only
        have hi0_mem : i₀ ∈ ps.remN ∧ j ∈ E i₀ :=
          mem_activeOwners_iff.mp (hi0_eq ▸ List.mem_singleton_self i₀)
        have hj_uniq : ∀ k : Fin n, k ≠ i₀ → j ∉ E k := by
          intro k hne hkE
          by_cases hkN : k ∈ ps.remN
          · have hm : k ∈ [i₀] := hi0_eq ▸ mem_activeOwners_iff.mpr ⟨hkN, hkE⟩
            exact hne (List.mem_singleton.mp hm)
          · exact Finset.disjoint_left.mp (hinv.inactive_done k hkN).2 hkE hjM
        refine ⟨?_, ?_⟩
        · refine
            { cur_sub_E := fun k => by
                dsimp only; split_ifs with hk
                · subst hk; exact Finset.insert_subset hi0_mem.2 (hinv.cur_sub_E k)
                · exact hinv.cur_sub_E k
              cur_disj := fun a b hab => by
                dsimp only
                have hj_not_cur : ∀ k : Fin n, j ∉ ps.cur k := fun k hmem =>
                  Finset.disjoint_left.mp (hinv.cur_disj_remM k) hmem hjM
                by_cases ha : a = i₀ <;> by_cases hb : b = i₀
                · exact absurd (ha.trans hb.symm) hab
                · subst ha; rw [ite_eq_left rfl, ite_eq_right hb]
                  exact Finset.disjoint_insert_left.mpr ⟨hj_not_cur b, hinv.cur_disj _ _ hab⟩
                · subst hb; rw [ite_eq_right ha, ite_eq_left rfl]
                  exact Finset.disjoint_insert_right.mpr ⟨hj_not_cur a, hinv.cur_disj _ _ hab⟩
                · rw [ite_eq_right ha, ite_eq_right hb]
                  exact hinv.cur_disj a b hab
              cur_disj_remM := fun k => by
                dsimp only; split_ifs with hk
                · subst hk
                  exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase j ps.remM,
                    (hinv.cur_disj_remM k).mono_right (Finset.erase_subset _ _)⟩
                · exact (hinv.cur_disj_remM k).mono_right (Finset.erase_subset _ _)
              inactive_done := fun k hk => by
                dsimp only
                have hne : k ≠ i₀ := fun hEq => hk (hEq ▸ hi0_mem.1)
                rw [ite_eq_right hne]
                exact ⟨(hinv.inactive_done k hk).1,
                  (hinv.inactive_done k hk).2.mono_right (Finset.erase_subset _ _)⟩
              opt_pres := fun x hx hpos => by
                obtain ⟨y, hy, hle⟩ := hinv.opt_pres x hx hpos
                refine ⟨moveGoodTo y i₀ j, ⟨moveGoodTo_isComplete hy.1 i₀ j, ?_, ?_⟩, ?_⟩
                · intro k; dsimp only [moveGoodTo]
                  split_ifs with hk
                  · subst hk; exact Finset.insert_subset_insert j (hy.2.1 k)
                  · intro g hg
                    exact Finset.mem_erase.mpr
                      ⟨fun hEq => Finset.disjoint_left.mp (hinv.cur_disj_remM k) (hEq ▸ hg) hjM,
                        hy.2.1 k hg⟩
                · intro k; dsimp only [moveGoodTo]
                  split_ifs with hk
                  · subst hk
                    intro g hg
                    obtain ⟨hgb, hgE⟩ := Finset.mem_inter.mp hg
                    rcases Finset.mem_insert.mp hgb with rfl | hgb'
                    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                    · rcases Finset.mem_union.mp (hy.2.2 k (Finset.mem_inter.mpr ⟨hgb', hgE⟩))
                        with hc | hr
                      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hc)
                      · by_cases hgj : g = j
                        · subst hgj; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                        · exact Finset.mem_union_right _
                            (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,
                              Finset.mem_erase.mpr ⟨hgj, (Finset.mem_inter.mp hr).2⟩⟩)
                  · intro g hg
                    obtain ⟨hgb, hgE⟩ := Finset.mem_inter.mp hg
                    obtain ⟨hgne, hgb'⟩ := Finset.mem_erase.mp hgb
                    rcases Finset.mem_union.mp (hy.2.2 k (Finset.mem_inter.mpr ⟨hgb', hgE⟩))
                      with hc | hr
                    · exact Finset.mem_union_left _ hc
                    · exact Finset.mem_union_right _
                        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,
                          Finset.mem_erase.mpr ⟨hgne, (Finset.mem_inter.mp hr).2⟩⟩)
                · refine hle.trans (I.nashWelfare_mono fun k => ?_)
                  dsimp only [moveGoodTo]
                  split_ifs with hk
                  · subst hk; exact I.val.mono k (Finset.subset_insert j _)
                  · rw [hEval k (y.bundle k), hEval k ((y.bundle k).erase j)]
                    have heq : (y.bundle k).erase j ∩ E k = y.bundle k ∩ E k := by
                      ext g; simp only [Finset.mem_inter, Finset.mem_erase]
                      exact ⟨fun ⟨⟨_, h1'⟩, h2'⟩ => ⟨h1', h2'⟩,
                        fun ⟨h1', h2'⟩ => ⟨⟨fun hEq => hj_uniq k hk (hEq ▸ h2'), h1'⟩, h2'⟩⟩
                    rw [heq] }
        · have hlt : (ps.remM.erase j).card < ps.remM.card := Finset.card_erase_lt_of_mem hjM
          omega
      | none =>
        dsimp only
        -- Match Rule 5.
        cases h5 : agents.find? fun i =>
            propBool2 (i ∈ ps.remN ∧ I.val.val i (ps.cur i) = 0 ∧
              (activeGoods E ps i).length = 1) with
        | some i₀ =>
          dsimp only
          have hp5 := List.find?_some h5
          obtain ⟨hi0N, hv0, hlen1⟩ := propBool2_eq_true.mp hp5
          obtain ⟨j₀, hj0_eq⟩ := List.length_eq_one_iff.mp hlen1
          rw [hj0_eq]; dsimp only
          have hinter_i0 : E i₀ ∩ ps.remM = {j₀} := by
            ext g; rw [← mem_activeGoods_iff, hj0_eq, List.mem_singleton, Finset.mem_singleton]
          have hj0_E : j₀ ∈ E i₀ :=
            (Finset.mem_inter.mp (hinter_i0 ▸ Finset.mem_singleton_self j₀)).1
          have hj0_M : j₀ ∈ ps.remM :=
            (Finset.mem_inter.mp (hinter_i0 ▸ Finset.mem_singleton_self j₀)).2
          -- Any positive-NW extension MUST already allocate `j₀` to `i₀`!
          have hmust_own : ∀ y : BundleAllocation n m, Extends E ps y → 0 < I.nashWelfare y →
              j₀ ∈ y.bundle i₀ := by
            intro y hy hpos
            by_contra hnot
            have hsub : y.bundle i₀ ∩ E i₀ ⊆ ps.cur i₀ := by
              intro g hg
              rcases Finset.mem_union.mp (hy.2.2 i₀ hg) with hc | hr
              · exact hc
              · rw [hinter_i0, Finset.mem_singleton] at hr
                subst hr; exact absurd (Finset.mem_inter.mp hg).1 hnot
            have h0 : I.val.val i₀ (y.bundle i₀) = 0 :=
              le_antisymm (by rw [hEval i₀]; exact (I.val.mono i₀ hsub).trans hv0.le)
                (I.val_nonneg i₀ _)
            exact ((I.nashWelfare_pos_iff y).mp hpos).2 i₀ |>.ne' h0
          by_cases hvpos : 0 < I.val.val i₀ (insert j₀ (ps.cur i₀))
          · rw [ite_eq_left (propBool2_eq_true.mpr hvpos)]
            refine ⟨?_, ?_⟩
            · refine
                { cur_sub_E := fun k => by
                    dsimp only; split_ifs with hk
                    · subst hk; exact Finset.insert_subset hj0_E (hinv.cur_sub_E k)
                    · exact hinv.cur_sub_E k
                  cur_disj := fun a b hab => by
                    dsimp only
                    have hj_not_cur : ∀ k : Fin n, j₀ ∉ ps.cur k := fun k hmem =>
                      Finset.disjoint_left.mp (hinv.cur_disj_remM k) hmem hj0_M
                    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
                    · exact absurd (ha.trans hb.symm) hab
                    · subst ha; rw [ite_eq_left rfl, ite_eq_right hb]
                      exact Finset.disjoint_insert_left.mpr ⟨hj_not_cur b, hinv.cur_disj _ _ hab⟩
                    · subst hb; rw [ite_eq_right ha, ite_eq_left rfl]
                      exact Finset.disjoint_insert_right.mpr ⟨hj_not_cur a, hinv.cur_disj _ _ hab⟩
                    · rw [ite_eq_right ha, ite_eq_right hb]
                      exact hinv.cur_disj a b hab
                  cur_disj_remM := fun k => by
                    dsimp only; split_ifs with hk
                    · subst hk
                      exact Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase j₀ ps.remM,
                        (hinv.cur_disj_remM k).mono_right (Finset.erase_subset _ _)⟩
                    · exact (hinv.cur_disj_remM k).mono_right (Finset.erase_subset _ _)
                  inactive_done := fun k hk => by
                    dsimp only
                    by_cases hki : k = i₀
                    · subst hki; rw [ite_eq_left rfl]
                      refine ⟨hvpos, Finset.disjoint_left.mpr fun g hgE hgM => ?_⟩
                      obtain ⟨hgne, hgM'⟩ := Finset.mem_erase.mp hgM
                      have hmem : g ∈ ({j₀} : Finset (Fin m)) :=
                        hinter_i0 ▸ Finset.mem_inter.mpr ⟨hgE, hgM'⟩
                      exact hgne (Finset.mem_singleton.mp hmem)
                    · rw [ite_eq_right hki]
                      have hk_old : k ∉ ps.remN := fun hm => hk (Finset.mem_erase.mpr ⟨hki, hm⟩)
                      exact ⟨(hinv.inactive_done k hk_old).1,
                        (hinv.inactive_done k hk_old).2.mono_right (Finset.erase_subset _ _)⟩
                  opt_pres := fun x hx hpos => by
                    obtain ⟨y, hy, hle⟩ := hinv.opt_pres x hx hpos
                    have hypos : 0 < I.nashWelfare y := lt_of_lt_of_le hpos hle
                    have hj0_in : j₀ ∈ y.bundle i₀ := hmust_own y hy hypos
                    refine ⟨y, ⟨hy.1, ?_, ?_⟩, hle⟩
                    · intro k; dsimp only; split_ifs with hk
                      · subst hk; exact Finset.insert_subset hj0_in (hy.2.1 k)
                      · exact hy.2.1 k
                    · intro k; dsimp only; split_ifs with hk
                      · subst hk
                        intro g hg
                        rcases Finset.mem_union.mp (hy.2.2 k hg) with hc | hr
                        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hc)
                        · rw [hinter_i0, Finset.mem_singleton] at hr
                          subst hr; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
                      · intro g hg
                        rcases Finset.mem_union.mp (hy.2.2 k hg) with hc | hr
                        · exact Finset.mem_union_left _ hc
                        · have hgne : g ≠ j₀ := fun hEq =>
                            Finset.disjoint_left.mp (y.pairwiseDisjoint hk)
                              (hEq ▸ (Finset.mem_inter.mp hg).1) hj0_in
                          exact Finset.mem_union_right _
                            (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,
                              Finset.mem_erase.mpr ⟨hgne, (Finset.mem_inter.mp hr).2⟩⟩) }
            · have hlt1 : (ps.remN.erase i₀).card < ps.remN.card :=
                Finset.card_erase_lt_of_mem hi0N
              have hlt2 : (ps.remM.erase j₀).card < ps.remM.card :=
                Finset.card_erase_lt_of_mem hj0_M
              dsimp only; omega
          · rw [ite_eq_right (propBool2_eq_true.not.mpr hvpos)]
            have hv0' : I.val.val i₀ (insert j₀ (ps.cur i₀)) = 0 :=
              le_antisymm (not_lt.mp hvpos) (I.val_nonneg i₀ _)
            refine hzero_of_no_ext fun y hy => ?_
            by_contra hne
            have hypos : 0 < I.nashWelfare y :=
              lt_of_le_of_ne (I.nashWelfare_nonneg y) (Ne.symm hne)
            have hsub : y.bundle i₀ ∩ E i₀ ⊆ insert j₀ (ps.cur i₀) := by
              intro g hg
              rcases Finset.mem_union.mp (hy.2.2 i₀ hg) with hc | hr
              · exact Finset.mem_insert_of_mem hc
              · rw [hinter_i0, Finset.mem_singleton] at hr
                subst hr; exact Finset.mem_insert_self _ _
            have h0 : I.val.val i₀ (y.bundle i₀) = 0 :=
              le_antisymm (by rw [hEval i₀]; exact (I.val.mono i₀ hsub).trans hv0'.le)
                (I.val_nonneg i₀ _)
            exact ((I.nashWelfare_pos_iff y).mp hypos).2 i₀ |>.ne' h0
        | none =>
          dsimp only
          have hno5 : ∀ i ∈ ps.remN, I.val.val i (ps.cur i) = 0 → (E i ∩ ps.remM).card = 2 := by
            intro i hiN hv0
            have hpos := hno12 i hiN
            have hle2 : (E i ∩ ps.remM).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_left).trans (hEcard i)
            have hne1 : (activeGoods E ps i).length ≠ 1 := fun hlen1 =>
              (propBool2_eq_true.not.mp (List.find?_eq_none.mp h5 i (hmem_ag i))) ⟨hiN, hv0, hlen1⟩
            rw [activeGoods_length] at hne1
            omega
          -- Match Rule 6 (`K_{2,2}` elimination).
          set pairs := agents.flatMap fun i₁ => agents.map fun i₂ => (i₁, i₂)
          have hmem_pairs : ∀ i₁ i₂ : Fin n, (i₁, i₂) ∈ pairs := fun i₁ i₂ =>
            List.mem_flatMap.mpr ⟨i₁, hmem_ag i₁, List.mem_map.mpr ⟨i₂, hmem_ag i₂, rfl⟩⟩
          cases h6 : pairs.find? fun p =>
              propBool2 (p.1 ∈ ps.remN ∧ p.2 ∈ ps.remN ∧ p.1 ≠ p.2 ∧
                I.val.val p.1 (ps.cur p.1) = 0 ∧ I.val.val p.2 (ps.cur p.2) = 0 ∧
                (activeGoods E ps p.1).length = 2 ∧
                activeGoods E ps p.1 = activeGoods E ps p.2) with
          | none =>
            refine ⟨rfl, ?_⟩
            refine ⟨fun i hiN hvpos => ?_, hno5, fun i₁ hi1 i₂ hi2 hv1 hv2 heq => ?_⟩
            · have hpos := hno12 i hiN
              have hle1 := hcard_le_one_of_pos i hvpos
              omega
            · by_contra hne
              have hlen2 : (activeGoods E ps i₁).length = 2 := by
                rw [activeGoods_length]; exact hno5 i₁ hi1 hv1
              have hlist_eq : activeGoods E ps i₁ = activeGoods E ps i₂ := by
                unfold activeGoods
                congr 1; funext j
                have hiff : (j ∈ E i₁ ∧ j ∈ ps.remM) ↔ (j ∈ E i₂ ∧ j ∈ ps.remM) := by
                  simp only [← Finset.mem_inter, heq]
                exact decide_eq_decide.mpr hiff
              exact (propBool2_eq_true.not.mp (List.find?_eq_none.mp h6 (i₁, i₂)
                (hmem_pairs i₁ i₂))) ⟨hi1, hi2, hne, hv1, hv2, hlen2, hlist_eq⟩
          | some p =>
            rcases p with ⟨i₁, i₂⟩
            dsimp only
            have hp6 := List.find?_some h6
            obtain ⟨hi1N, hi2N, hne_i, hv1_0, hv2_0, hlen2, hlist_eq⟩ := propBool2_eq_true.mp hp6
            dsimp only at hi1N hi2N hne_i hv1_0 hv2_0 hlen2 hlist_eq
            obtain ⟨j₁, j₂, hj_eq⟩ := List.length_eq_two.mp hlen2
            rw [hj_eq]; dsimp only
            have hj_ne : j₁ ≠ j₂ := by
              have hnd := activeGoods_nodup E ps i₁
              rw [hj_eq, List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
            have hinter1 : E i₁ ∩ ps.remM = {j₁, j₂} := by
              ext g; rw [← mem_activeGoods_iff, hj_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
                Finset.mem_singleton]
            have hinter2 : E i₂ ∩ ps.remM = {j₁, j₂} := by
              ext g; rw [← mem_activeGoods_iff, ← hlist_eq, hj_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
                Finset.mem_singleton]
            have hj1_E1 : j₁ ∈ E i₁ :=
              (Finset.mem_inter.mp (hinter1 ▸ Finset.mem_insert_self j₁ {j₂})).1
            have hj2_E1 : j₂ ∈ E i₁ :=
              (Finset.mem_inter.mp (hinter1 ▸ Finset.mem_insert_of_mem
                (Finset.mem_singleton_self j₂))).1
            have hj1_E2 : j₁ ∈ E i₂ :=
              (Finset.mem_inter.mp (hinter2 ▸ Finset.mem_insert_self j₁ {j₂})).1
            have hj2_E2 : j₂ ∈ E i₂ :=
              (Finset.mem_inter.mp (hinter2 ▸ Finset.mem_insert_of_mem
                (Finset.mem_singleton_self j₂))).1
            have hj1_M : j₁ ∈ ps.remM :=
              (Finset.mem_inter.mp (hinter1 ▸ Finset.mem_insert_self j₁ {j₂})).2
            have hj2_M : j₂ ∈ ps.remM :=
              (Finset.mem_inter.mp (hinter1 ▸ Finset.mem_insert_of_mem
                (Finset.mem_singleton_self j₂))).2
            -- In any positive-NW extension `y`, `{j₁, j₂}` must be split 1-to-1 between `i₁, i₂`!
            have hsplit : ∀ y : BundleAllocation n m, Extends E ps y → 0 < I.nashWelfare y →
                (j₁ ∈ y.bundle i₁ ∧ j₂ ∈ y.bundle i₂) ∨
                (j₂ ∈ y.bundle i₁ ∧ j₁ ∈ y.bundle i₂) := by
              intro y hy hypos
              have hne1 : ∃ g ∈ ({j₁, j₂} : Finset (Fin m)), g ∈ y.bundle i₁ := by
                by_contra hno; push Not at hno
                have hsub : y.bundle i₁ ∩ E i₁ ⊆ ps.cur i₁ := by
                  intro g hg
                  rcases Finset.mem_union.mp (hy.2.2 i₁ hg) with hc | hr
                  · exact hc
                  · rw [hinter1] at hr; exact absurd (Finset.mem_inter.mp hg).1 (hno g hr)
                have h0 : I.val.val i₁ (y.bundle i₁) = 0 :=
                  le_antisymm (by rw [hEval i₁]; exact (I.val.mono i₁ hsub).trans hv1_0.le)
                    (I.val_nonneg i₁ _)
                exact ((I.nashWelfare_pos_iff y).mp hypos).2 i₁ |>.ne' h0
              have hne2 : ∃ g ∈ ({j₁, j₂} : Finset (Fin m)), g ∈ y.bundle i₂ := by
                by_contra hno; push Not at hno
                have hsub : y.bundle i₂ ∩ E i₂ ⊆ ps.cur i₂ := by
                  intro g hg
                  rcases Finset.mem_union.mp (hy.2.2 i₂ hg) with hc | hr
                  · exact hc
                  · rw [hinter2] at hr; exact absurd (Finset.mem_inter.mp hg).1 (hno g hr)
                have h0 : I.val.val i₂ (y.bundle i₂) = 0 :=
                  le_antisymm (by rw [hEval i₂]; exact (I.val.mono i₂ hsub).trans hv2_0.le)
                    (I.val_nonneg i₂ _)
                exact ((I.nashWelfare_pos_iff y).mp hypos).2 i₂ |>.ne' h0
              obtain ⟨a, ha_m, ha_b⟩ := hne1
              obtain ⟨b, hb_m, hb_b⟩ := hne2
              have hab : a ≠ b := fun hEq =>
                Finset.disjoint_left.mp (y.pairwiseDisjoint hne_i) (hEq ▸ ha_b) hb_b
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_m hb_m
              rcases ha_m with rfl | rfl <;> rcases hb_m with rfl | rfl
              · exact absurd rfl hab
              · exact Or.inl ⟨ha_b, hb_b⟩
              · exact Or.inr ⟨ha_b, hb_b⟩
              · exact absurd rfl hab
            set sA := (I.val.val i₁ (insert j₁ (ps.cur i₁))) ^ (I.η i₁) *
              (I.val.val i₂ (insert j₂ (ps.cur i₂))) ^ (I.η i₂)
            set sB := (I.val.val i₁ (insert j₂ (ps.cur i₁))) ^ (I.η i₁) *
              (I.val.val i₂ (insert j₁ (ps.cur i₂))) ^ (I.η i₂)
            set gg := if propBool2 (sB ≤ sA) then (j₁, j₂) else (j₂, j₁)
            set g₁ := gg.1
            set g₂ := gg.2
            have hgg_pair : (g₁ = j₁ ∧ g₂ = j₂ ∧ sB ≤ sA) ∨ (g₁ = j₂ ∧ g₂ = j₁ ∧ sA ≤ sB) := by
              by_cases hBA : sB ≤ sA
              · left
                have hEq : gg = (j₁, j₂) := ite_eq_left (propBool2_eq_true.mpr hBA)
                exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq, hBA⟩
              · right
                have hEq : gg = (j₂, j₁) := ite_eq_right (propBool2_eq_true.not.mpr hBA)
                exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq, le_of_not_ge hBA⟩
            have hwin_ge : ∀ a b : Fin m, ((a = j₁ ∧ b = j₂) ∨ (a = j₂ ∧ b = j₁)) →
                (I.val.val i₁ (insert a (ps.cur i₁))) ^ (I.η i₁) *
                  (I.val.val i₂ (insert b (ps.cur i₂))) ^ (I.η i₂) ≤
                (I.val.val i₁ (insert g₁ (ps.cur i₁))) ^ (I.η i₁) *
                  (I.val.val i₂ (insert g₂ (ps.cur i₂))) ^ (I.η i₂) := by
              rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
                rcases hgg_pair with ⟨h1', h2', hle'⟩ | ⟨h1', h2', hle'⟩ <;>
                simp only [h1', h2']
              · exact le_rfl
              · exact hle'
              · exact hle'
              · exact le_rfl
            have hg_ne : g₁ ≠ g₂ := by
              rcases hgg_pair with ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ <;> rw [h1', h2']
              · exact hj_ne
              · exact hj_ne.symm
            have hset_g : ({g₁, g₂} : Finset (Fin m)) = {j₁, j₂} := by
              rcases hgg_pair with ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ <;> rw [h1', h2']
              exact Finset.pair_comm j₂ j₁
            have hg1_E1 : g₁ ∈ E i₁ := by
              rcases hgg_pair with ⟨h1', _, _⟩ | ⟨h1', _, _⟩ <;> rw [h1'] <;> assumption
            have hg2_E2 : g₂ ∈ E i₂ := by
              rcases hgg_pair with ⟨_, h2', _⟩ | ⟨_, h2', _⟩ <;> rw [h2'] <;> assumption
            have hg1_M : g₁ ∈ ps.remM := by
              rcases hgg_pair with ⟨h1', _, _⟩ | ⟨h1', _, _⟩ <;> rw [h1'] <;> assumption
            have hg2_M : g₂ ∈ ps.remM := by
              rcases hgg_pair with ⟨_, h2', _⟩ | ⟨_, h2', _⟩ <;> rw [h2'] <;> assumption
            have herase_eq : (ps.remM.erase j₁).erase j₂ = (ps.remM.erase g₁).erase g₂ := by
              rcases hgg_pair with ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ <;> rw [h1', h2']
              exact Finset.erase_right_comm
            by_cases hboth_pos : 0 < I.val.val i₁ (insert g₁ (ps.cur i₁)) ∧
                0 < I.val.val i₂ (insert g₂ (ps.cur i₂))
            · rw [ite_eq_left (propBool2_eq_true.mpr hboth_pos)]
              refine ⟨?_, ?_⟩
              · refine
                  { cur_sub_E := fun k => by
                      dsimp only; split_ifs with h1' h2'
                      · subst h1'; exact Finset.insert_subset hg1_E1 (hinv.cur_sub_E k)
                      · subst h2'; exact Finset.insert_subset hg2_E2 (hinv.cur_sub_E k)
                      · exact hinv.cur_sub_E k
                    cur_disj := fun a b hab => by
                      dsimp only
                      have hng1 : ∀ k, g₁ ∉ ps.cur k := fun k hm =>
                        Finset.disjoint_left.mp (hinv.cur_disj_remM k) hm hg1_M
                      have hng2 : ∀ k, g₂ ∉ ps.cur k := fun k hm =>
                        Finset.disjoint_left.mp (hinv.cur_disj_remM k) hm hg2_M
                      by_cases ha1 : a = i₁
                      · subst ha1; rw [ite_eq_left rfl, ite_eq_right hab.symm]
                        by_cases hb2 : b = i₂
                        · subst hb2; rw [ite_eq_left rfl]
                          exact Finset.disjoint_insert_left.mpr
                            ⟨by simp [hg_ne, hng1],
                              Finset.disjoint_insert_right.mpr ⟨hng2 _, hinv.cur_disj _ _ hab⟩⟩
                        · rw [ite_eq_right hb2]
                          exact Finset.disjoint_insert_left.mpr ⟨hng1 b, hinv.cur_disj _ _ hab⟩
                      · rw [ite_eq_right ha1]
                        by_cases ha2 : a = i₂
                        · subst ha2; rw [ite_eq_left rfl]
                          by_cases hb1 : b = i₁
                          · subst hb1; rw [ite_eq_left rfl]
                            exact Finset.disjoint_insert_left.mpr
                              ⟨by simp [hg_ne.symm, hng2],
                                Finset.disjoint_insert_right.mpr ⟨hng1 _, hinv.cur_disj _ _ hab⟩⟩
                          · rw [ite_eq_right hb1, ite_eq_right hab.symm]
                            exact Finset.disjoint_insert_left.mpr ⟨hng2 b, hinv.cur_disj _ _ hab⟩
                        · rw [ite_eq_right ha2]
                          by_cases hb1 : b = i₁
                          · subst hb1; rw [ite_eq_left rfl]
                            exact Finset.disjoint_insert_right.mpr ⟨hng1 a, hinv.cur_disj _ _ hab⟩
                          · rw [ite_eq_right hb1]
                            by_cases hb2 : b = i₂
                            · subst hb2; rw [ite_eq_left rfl]
                              exact Finset.disjoint_insert_right.mpr ⟨hng2 a, hinv.cur_disj _ _ hab⟩
                            · rw [ite_eq_right hb2]
                              exact hinv.cur_disj a b hab
                    cur_disj_remM := fun k => by
                      dsimp only
                      have hsub_m : (ps.remM.erase j₁).erase j₂ ⊆ ps.remM :=
                        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
                      rw [herase_eq]
                      split_ifs with h1' h2'
                      · subst h1'
                        exact Finset.disjoint_insert_left.mpr
                          ⟨fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl,
                            (hinv.cur_disj_remM k).mono_right (herase_eq ▸ hsub_m)⟩
                      · subst h2'
                        exact Finset.disjoint_insert_left.mpr
                          ⟨Finset.notMem_erase g₂ _,
                            (hinv.cur_disj_remM k).mono_right (herase_eq ▸ hsub_m)⟩
                      · exact (hinv.cur_disj_remM k).mono_right (herase_eq ▸ hsub_m)
                    inactive_done := fun k hk => by
                      dsimp only
                      have hsub_m : (ps.remM.erase j₁).erase j₂ ⊆ ps.remM :=
                        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
                      by_cases hk1 : k = i₁
                      · subst hk1; rw [ite_eq_left rfl]
                        refine ⟨hboth_pos.1, Finset.disjoint_left.mpr fun g hgE hgM => ?_⟩
                        have hm1 : g ∈ ps.remM := hsub_m hgM
                        have hpair : g ∈ ({j₁, j₂} : Finset (Fin m)) :=
                          hinter1 ▸ Finset.mem_inter.mpr ⟨hgE, hm1⟩
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
                        rcases hpair with rfl | rfl
                        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hgM)).1 rfl
                        · exact (Finset.mem_erase.mp hgM).1 rfl
                      · by_cases hk2 : k = i₂
                        · subst hk2; rw [ite_eq_right hk1, ite_eq_left rfl]
                          refine ⟨hboth_pos.2, Finset.disjoint_left.mpr fun g hgE hgM => ?_⟩
                          have hm1 : g ∈ ps.remM := hsub_m hgM
                          have hpair : g ∈ ({j₁, j₂} : Finset (Fin m)) :=
                            hinter2 ▸ Finset.mem_inter.mpr ⟨hgE, hm1⟩
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
                          rcases hpair with rfl | rfl
                          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hgM)).1 rfl
                          · exact (Finset.mem_erase.mp hgM).1 rfl
                        · rw [ite_eq_right hk1, ite_eq_right hk2]
                          have hk_old : k ∉ ps.remN := fun hm =>
                            hk (Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, hm⟩⟩)
                          exact ⟨(hinv.inactive_done k hk_old).1,
                            (hinv.inactive_done k hk_old).2.mono_right hsub_m⟩
                    opt_pres := fun x hx hpos => by
                      obtain ⟨y, hy, hle⟩ := hinv.opt_pres x hx hpos
                      have hypos : 0 < I.nashWelfare y := lt_of_lt_of_le hpos hle
                      have hn_pos : 0 < n := ((I.nashWelfare_pos_iff y).mp hypos).1
                      have hsp : (g₁ ∈ y.bundle i₁ ∧ g₂ ∈ y.bundle i₂) ∨
                          (g₂ ∈ y.bundle i₁ ∧ g₁ ∈ y.bundle i₂) := by
                        rcases hsplit y hy hypos with hA | hB
                        · rcases hgg_pair with ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ <;> rw [h1', h2']
                          · exact Or.inl hA
                          · exact Or.inr hA
                        · rcases hgg_pair with ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ <;> rw [h1', h2']
                          · exact Or.inr hB
                          · exact Or.inl hB
                      -- Helper: if `y'` assigns `g₁ → i₁`, `g₂ → i₂`, and matches `y` outside
                      -- `{i₁, i₂}`, then `y'` satisfies `Extends` for the updated state.
                      have hcheck_ext : ∀ y' : BundleAllocation n m, y'.IsComplete →
                          (∀ k, k ≠ i₁ → k ≠ i₂ → y'.bundle k = y.bundle k) →
                          ps.cur i₁ ⊆ y'.bundle i₁ → ps.cur i₂ ⊆ y'.bundle i₂ →
                          g₁ ∈ y'.bundle i₁ → g₂ ∈ y'.bundle i₂ →
                          y'.bundle i₁ ∩ E i₁ ⊆ insert g₁ (ps.cur i₁) →
                          y'.bundle i₂ ∩ E i₂ ⊆ insert g₂ (ps.cur i₂) →
                          Extends E
                            { cur := fun k =>
                                if k = i₁ then insert g₁ (ps.cur i₁)
                                else if k = i₂ then insert g₂ (ps.cur i₂)
                                else ps.cur k
                              remM := (ps.remM.erase j₁).erase j₂
                              remN := (ps.remN.erase i₁).erase i₂ } y' := by
                        intro y' hc' hsame hc1 hc2 hg1' hg2' he1 he2
                        refine ⟨hc', fun k => ?_, fun k => ?_⟩
                        · dsimp only; split_ifs with hk1 hk2
                          · subst hk1; exact Finset.insert_subset hg1' hc1
                          · subst hk2; exact Finset.insert_subset hg2' hc2
                          · rw [hsame k hk1 hk2]; exact hy.2.1 k
                        · dsimp only; split_ifs with hk1 hk2
                          · subst hk1; exact he1.trans Finset.subset_union_left
                          · subst hk2; exact he2.trans Finset.subset_union_left
                          · rw [hsame k hk1 hk2]
                            intro g hg
                            rcases Finset.mem_union.mp (hy.2.2 k hg) with hc | hr
                            · exact Finset.mem_union_left _ hc
                            · have hg_ne1 : g ≠ g₁ := fun hEq =>
                                Finset.disjoint_left.mp (y'.pairwiseDisjoint hk1)
                                  (by rw [hsame k hk1 hk2, ← hEq]; exact (Finset.mem_inter.mp hg).1)
                                  hg1'
                              have hg_ne2 : g ≠ g₂ := fun hEq =>
                                Finset.disjoint_left.mp (y'.pairwiseDisjoint hk2)
                                  (by rw [hsame k hk1 hk2, ← hEq]; exact (Finset.mem_inter.mp hg).1)
                                  hg2'
                              rw [herase_eq]
                              exact Finset.mem_union_right _
                                (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr).1,
                                  Finset.mem_erase.mpr ⟨hg_ne2,
                                    Finset.mem_erase.mpr ⟨hg_ne1, (Finset.mem_inter.mp hr).2⟩⟩⟩)
                      rcases hsp with ⟨hg1_in, hg2_in⟩ | ⟨hg2_in, hg1_in⟩
                      · refine ⟨y, hcheck_ext y hy.1 (fun _ _ _ => rfl) (hy.2.1 i₁) (hy.2.1 i₂)
                          hg1_in hg2_in ?_ ?_, hle⟩
                        · intro g hg
                          rcases Finset.mem_union.mp (hy.2.2 i₁ hg) with hc | hr
                          · exact Finset.mem_insert_of_mem hc
                          · rw [hinter1, ← hset_g, Finset.mem_insert, Finset.mem_singleton] at hr
                            rcases hr with rfl | rfl
                            · exact Finset.mem_insert_self _ _
                            · exact absurd (Finset.mem_inter.mp hg).1
                                (fun hm => Finset.disjoint_left.mp (y.pairwiseDisjoint hne_i)
                                  hm hg2_in)
                        · intro g hg
                          rcases Finset.mem_union.mp (hy.2.2 i₂ hg) with hc | hr
                          · exact Finset.mem_insert_of_mem hc
                          · rw [hinter2, ← hset_g, Finset.mem_insert, Finset.mem_singleton] at hr
                            rcases hr with rfl | rfl
                            · exact absurd (Finset.mem_inter.mp hg).1
                                (fun hm => Finset.disjoint_left.mp (y.pairwiseDisjoint hne_i.symm)
                                  hm hg1_in)
                            · exact Finset.mem_insert_self _ _
                      · -- Swap `g₁` and `g₂` between `i₁` and `i₂`!
                        set y' := swapTwoGoods y hne_i hg_ne hg1_in hg2_in
                        have hsub_c1 : ps.cur i₁ ⊆ y'.bundle i₁ := by
                          intro g hg
                          simp only [y', swapTwoGoods, ↓reduceIte]
                          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                            ⟨fun hEq => Finset.disjoint_left.mp (hinv.cur_disj_remM i₁)
                                (hEq ▸ hg) hg2_M, hy.2.1 i₁ hg⟩)
                        have hsub_c2 : ps.cur i₂ ⊆ y'.bundle i₂ := by
                          intro g hg
                          simp only [y', swapTwoGoods, ite_eq_right hne_i.symm]
                          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                            ⟨fun hEq => Finset.disjoint_left.mp (hinv.cur_disj_remM i₂)
                                (hEq ▸ hg) hg1_M, hy.2.1 i₂ hg⟩)
                        have hg1_in' : g₁ ∈ y'.bundle i₁ := by simp [y', swapTwoGoods]
                        have hg2_in' : g₂ ∈ y'.bundle i₂ := by
                          simp [y', swapTwoGoods, hne_i.symm]
                        have he1' : y'.bundle i₁ ∩ E i₁ ⊆ insert g₁ (ps.cur i₁) := by
                          intro g hg
                          obtain ⟨hgb, hgE⟩ := Finset.mem_inter.mp hg
                          simp only [y', swapTwoGoods] at hgb
                          rcases Finset.mem_insert.mp hgb with rfl | hgb'
                          · exact Finset.mem_insert_self _ _
                          · obtain ⟨hg_ne2, hgb''⟩ := Finset.mem_erase.mp hgb'
                            rcases Finset.mem_union.mp (hy.2.2 i₁
                                (Finset.mem_inter.mpr ⟨hgb'', hgE⟩)) with hc | hr
                            · exact Finset.mem_insert_of_mem hc
                            · rw [hinter1, ← hset_g, Finset.mem_insert, Finset.mem_singleton] at hr
                              rcases hr with rfl | rfl
                              · exact Finset.mem_insert_self _ _
                              · exact absurd rfl hg_ne2
                        have he2' : y'.bundle i₂ ∩ E i₂ ⊆ insert g₂ (ps.cur i₂) := by
                          intro g hg
                          obtain ⟨hgb, hgE⟩ := Finset.mem_inter.mp hg
                          simp only [y', swapTwoGoods, ite_eq_right hne_i.symm] at hgb
                          rcases Finset.mem_insert.mp hgb with rfl | hgb'
                          · exact Finset.mem_insert_self _ _
                          · obtain ⟨hg_ne1, hgb''⟩ := Finset.mem_erase.mp hgb'
                            rcases Finset.mem_union.mp (hy.2.2 i₂
                                (Finset.mem_inter.mpr ⟨hgb'', hgE⟩)) with hc | hr
                            · exact Finset.mem_insert_of_mem hc
                            · rw [hinter2, ← hset_g, Finset.mem_insert, Finset.mem_singleton] at hr
                              rcases hr with rfl | rfl
                              · exact absurd rfl hg_ne1
                              · exact Finset.mem_insert_self _ _
                        refine ⟨y', hcheck_ext y'
                          (swapTwoGoods_isComplete hy.1 hne_i hg_ne hg1_in hg2_in)
                          (fun k hk1 hk2 => by simp [y', swapTwoGoods, hk1, hk2])
                          hsub_c1 hsub_c2 hg1_in' hg2_in' he1' he2', ?_⟩
                        -- Show `NW(y) ≤ NW(y')` via product comparison on `{i₁, i₂}`!
                        have hy1_eq : y.bundle i₁ ∩ E i₁ = insert g₂ (ps.cur i₁) := by
                          apply le_antisymm
                          · intro g hg
                            rcases Finset.mem_union.mp (hy.2.2 i₁ hg) with hc | hr
                            · exact Finset.mem_insert_of_mem hc
                            · rw [hinter1, ← hset_g, Finset.mem_insert, Finset.mem_singleton] at hr
                              rcases hr with rfl | rfl
                              · exact absurd (Finset.mem_inter.mp hg).1
                                  (fun hm => Finset.disjoint_left.mp (y.pairwiseDisjoint hne_i)
                                    hm hg1_in)
                              · exact Finset.mem_insert_self _ _
                          · exact Finset.insert_subset (Finset.mem_inter.mpr ⟨hg2_in, by
                              rcases hgg_pair with ⟨_, h2', _⟩ | ⟨_, h2', _⟩ <;>
                                rw [h2'] <;> assumption⟩)
                              (Finset.subset_inter (hy.2.1 i₁) (hinv.cur_sub_E i₁))
                        have hy2_eq : y.bundle i₂ ∩ E i₂ = insert g₁ (ps.cur i₂) := by
                          apply le_antisymm
                          · intro g hg
                            rcases Finset.mem_union.mp (hy.2.2 i₂ hg) with hc | hr
                            · exact Finset.mem_insert_of_mem hc
                            · rw [hinter2, ← hset_g, Finset.mem_insert, Finset.mem_singleton] at hr
                              rcases hr with rfl | rfl
                              · exact Finset.mem_insert_self _ _
                              · exact absurd (Finset.mem_inter.mp hg).1
                                  (fun hm => Finset.disjoint_left.mp (y.pairwiseDisjoint hne_i.symm)
                                    hm hg2_in)
                          · exact Finset.insert_subset (Finset.mem_inter.mpr ⟨hg1_in, by
                              rcases hgg_pair with ⟨h1', _, _⟩ | ⟨h1', _, _⟩ <;>
                                rw [h1'] <;> assumption⟩)
                              (Finset.subset_inter (hy.2.1 i₂) (hinv.cur_sub_E i₂))
                        have hy1'_eq : y'.bundle i₁ ∩ E i₁ = insert g₁ (ps.cur i₁) :=
                          le_antisymm he1' (Finset.insert_subset
                            (Finset.mem_inter.mpr ⟨hg1_in', hg1_E1⟩)
                            (Finset.subset_inter hsub_c1 (hinv.cur_sub_E i₁)))
                        have hy2'_eq : y'.bundle i₂ ∩ E i₂ = insert g₂ (ps.cur i₂) :=
                          le_antisymm he2' (Finset.insert_subset
                            (Finset.mem_inter.mpr ⟨hg2_in', hg2_E2⟩)
                            (Finset.subset_inter hsub_c2 (hinv.cur_sub_E i₂)))
                        have hprod_le :
                            ∏ k : Fin n, (I.val.val k (y.bundle k)) ^ (I.η k) ≤
                            ∏ k : Fin n, (I.val.val k (y'.bundle k)) ^ (I.η k) := by
                          have hsplit_p : ∀ f : Fin n → ℝ,
                              ∏ k : Fin n, f k =
                                (f i₁ * f i₂) * ∏ k ∈ (Finset.univ.erase i₁).erase i₂, f k := by
                            intro f
                            rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₁),
                              ← Finset.mul_prod_erase (Finset.univ.erase i₁) f
                                (Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_univ i₂⟩),
                              mul_assoc]
                          rw [hsplit_p, hsplit_p]
                          have hrest_eq :
                              ∏ k ∈ (Finset.univ.erase i₁).erase i₂,
                                (I.val.val k (y.bundle k)) ^ (I.η k) =
                              ∏ k ∈ (Finset.univ.erase i₁).erase i₂,
                                (I.val.val k (y'.bundle k)) ^ (I.η k) := by
                            refine Finset.prod_congr rfl fun k hk => ?_
                            have hk2 : k ≠ i₂ := (Finset.mem_erase.mp hk).1
                            have hk1 : k ≠ i₁ :=
                              (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
                            simp [y', swapTwoGoods, hk1, hk2]
                          rw [hrest_eq]
                          apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun k _ =>
                            Real.rpow_nonneg (I.val_nonneg k _) _)
                          rw [hEval i₁ (y.bundle i₁), hy1_eq, hEval i₂ (y.bundle i₂), hy2_eq,
                            hEval i₁ (y'.bundle i₁), hy1'_eq, hEval i₂ (y'.bundle i₂), hy2'_eq]
                          exact hwin_ge g₂ g₁ (by
                            rcases hgg_pair with ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ <;> rw [h1', h2']
                            · exact Or.inr ⟨rfl, rfl⟩
                            · exact Or.inl ⟨rfl, rfl⟩)
                        refine hle.trans ?_
                        rw [I.nashWelfare_eq_of_pos hn_pos y, I.nashWelfare_eq_of_pos hn_pos y']
                        exact Real.rpow_le_rpow
                          (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (I.val_nonneg k _) _)
                          hprod_le (by have := I.totalWeight_pos hn_pos; positivity) }
              · have hlt1 : ((ps.remN.erase i₁).erase i₂).card < ps.remN.card :=
                  lt_of_le_of_lt (Finset.card_erase_le) (Finset.card_erase_lt_of_mem hi1N)
                have hlt2 : ((ps.remM.erase j₁).erase j₂).card < ps.remM.card :=
                  lt_of_le_of_lt (Finset.card_erase_le) (Finset.card_erase_lt_of_mem hj1_M)
                dsimp only; omega
            · rw [ite_eq_right (propBool2_eq_true.not.mpr hboth_pos)]
              -- Both pairings yield product `0`, so no positive-NW allocation can extend `ps`!
              have hwin0 : (I.val.val i₁ (insert g₁ (ps.cur i₁))) ^ (I.η i₁) *
                  (I.val.val i₂ (insert g₂ (ps.cur i₂))) ^ (I.η i₂) = 0 := by
                rcases not_and_or.mp hboth_pos with h1 | h2
                · have h0 : I.val.val i₁ (insert g₁ (ps.cur i₁)) = 0 :=
                    le_antisymm (not_lt.mp h1) (I.val_nonneg i₁ _)
                  rw [h0, Real.zero_rpow (I.η_pos i₁).ne', zero_mul]
                · have h0 : I.val.val i₂ (insert g₂ (ps.cur i₂)) = 0 :=
                    le_antisymm (not_lt.mp h2) (I.val_nonneg i₂ _)
                  rw [h0, Real.zero_rpow (I.η_pos i₂).ne', mul_zero]
              refine hzero_of_no_ext fun y hy => ?_
              by_contra hne
              have hypos : 0 < I.nashWelfare y :=
                lt_of_le_of_ne (I.nashWelfare_nonneg y) (Ne.symm hne)
              obtain ⟨_, hall⟩ := (I.nashWelfare_pos_iff y).mp hypos
              have hle0 : ∀ a b : Fin m, ((a = j₁ ∧ b = j₂) ∨ (a = j₂ ∧ b = j₁)) →
                  a ∈ y.bundle i₁ → b ∈ y.bundle i₂ → False := by
                intro a b hab ha_in hb_in
                have hsub1 : y.bundle i₁ ∩ E i₁ ⊆ insert a (ps.cur i₁) := by
                  intro g hg
                  rcases Finset.mem_union.mp (hy.2.2 i₁ hg) with hc | hr
                  · exact Finset.mem_insert_of_mem hc
                  · rw [hinter1, Finset.mem_insert, Finset.mem_singleton] at hr
                    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with rfl | rfl
                    · exact Finset.mem_insert_self _ _
                    · exact absurd (Finset.mem_inter.mp hg).1 (fun hm =>
                        Finset.disjoint_left.mp (y.pairwiseDisjoint hne_i) hm hb_in)
                    · exact absurd (Finset.mem_inter.mp hg).1 (fun hm =>
                        Finset.disjoint_left.mp (y.pairwiseDisjoint hne_i) hm hb_in)
                    · exact Finset.mem_insert_self _ _
                have hsub2 : y.bundle i₂ ∩ E i₂ ⊆ insert b (ps.cur i₂) := by
                  intro g hg
                  rcases Finset.mem_union.mp (hy.2.2 i₂ hg) with hc | hr
                  · exact Finset.mem_insert_of_mem hc
                  · rw [hinter2, Finset.mem_insert, Finset.mem_singleton] at hr
                    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with rfl | rfl
                    · exact absurd (Finset.mem_inter.mp hg).1 (fun hm =>
                        Finset.disjoint_left.mp (y.pairwiseDisjoint hne_i.symm) hm ha_in)
                    · exact Finset.mem_insert_self _ _
                    · exact Finset.mem_insert_self _ _
                    · exact absurd (Finset.mem_inter.mp hg).1 (fun hm =>
                        Finset.disjoint_left.mp (y.pairwiseDisjoint hne_i.symm) hm ha_in)
                have hp1 : 0 < I.val.val i₁ (insert a (ps.cur i₁)) :=
                  lt_of_lt_of_le (by rw [← hEval i₁]; exact hall i₁) (I.val.mono i₁ hsub1)
                have hp2 : 0 < I.val.val i₂ (insert b (ps.cur i₂)) :=
                  lt_of_lt_of_le (by rw [← hEval i₂]; exact hall i₂) (I.val.mono i₂ hsub2)
                have hprod_pos : 0 < (I.val.val i₁ (insert a (ps.cur i₁))) ^ (I.η i₁) *
                    (I.val.val i₂ (insert b (ps.cur i₂))) ^ (I.η i₂) :=
                  mul_pos (Real.rpow_pos_of_pos hp1 _) (Real.rpow_pos_of_pos hp2 _)
                linarith [hwin_ge a b hab]
              rcases hsplit y hy hypos with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact hle0 j₁ j₂ (Or.inl ⟨rfl, rfl⟩) h1' h2'
              · exact hle0 j₂ j₁ (Or.inr ⟨rfl, rfl⟩) h1' h2'

/-- Iterated fixpoint preprocessing loop with fuel `fuel`, charging `(n + m + 1) ^ 3` steps per
round. -/
noncomputable def preprocessLoop {n m : ℕ} (I : WeightedInstance n m)
    (E : Fin n → Finset (Fin m)) : ℕ → PreState n m → StepM (Option (PreState n m))
  | 0, ps => StepM.pure (some ps)
  | fuel + 1, ps =>
    let roundCost := (n + m + 1) ^ 3
    match preStep I E ps with
    | .zeroNW => StepM.tick roundCost none
    | .reduced ps' => StepM.tick roundCost (some ps')
    | .progress ps' => StepM.addSteps roundCost (preprocessLoop I E fuel ps')

/-- Specification of `preprocessLoop`: with `ps.remN.card + ps.remM.card < fuel`, it returns either
`none` (certifying `NW(x) = 0` for all complete allocations) or `some ps'` satisfying both `PreInv`
and `Reduced`, in at most `fuel * (n + m + 1) ^ 3` steps. -/
theorem preprocessLoop_spec {n m : ℕ} {I : WeightedInstance n m}
    {E : Fin n → Finset (Fin m)} (hEcard : ∀ i, (E i).card ≤ 2)
    (hEval : ∀ i S, I.val.val i S = I.val.val i (S ∩ E i)) :
    ∀ (fuel : ℕ) (ps : PreState n m),
      PreInv I E ps →
      ps.remN.card + ps.remM.card < fuel →
      let r := preprocessLoop I E fuel ps
      (match r.val with
       | none => ∀ x : BundleAllocation n m, x.IsComplete → I.nashWelfare x = 0
       | some ps' => PreInv I E ps' ∧ Reduced I E ps') ∧
      r.steps ≤ fuel * (n + m + 1) ^ 3 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro ps hinv hlt
    unfold preprocessLoop
    have hsp := preStep_spec hEcard hEval hinv
    cases hres : preStep I E ps with
    | zeroNW =>
      rw [hres] at hsp
      exact ⟨hsp, by simp [Nat.succ_mul]⟩
    | reduced ps' =>
      rw [hres] at hsp
      obtain ⟨rfl, hred⟩ := hsp
      exact ⟨⟨hinv, hred⟩, by simp [Nat.succ_mul]⟩
    | progress ps' =>
      rw [hres] at hsp
      obtain ⟨hinv', hdrop⟩ := hsp
      obtain ⟨hval', hsteps'⟩ := ih ps' hinv' (by omega)
      refine ⟨hval', ?_⟩
      simp only [StepM.addSteps_steps]
      calc (preprocessLoop I E fuel ps').steps + (n + m + 1) ^ 3
          ≤ fuel * (n + m + 1) ^ 3 + (n + m + 1) ^ 3 := Nat.add_le_add_right hsteps' _
        _ = (fuel + 1) * (n + m + 1) ^ 3 := by ring


end Papers.arxiv_2112_10199
