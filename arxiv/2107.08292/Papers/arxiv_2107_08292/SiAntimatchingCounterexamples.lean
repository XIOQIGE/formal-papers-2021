module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mislav Blažević, Stefan Canzar, Khaled
   Elbassioni, Domagoj Matijević, "Anti Tai Mapping for Unordered Labeled Trees",
   arXiv:2107.08292, https://arxiv.org/abs/2107.08292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08292.SiAntimatchingDP

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to the Literal Statement of Theorem 2.3 (`thmdp`)

This module constructs concrete, strictly positive integer-weighted counterexamples demonstrating
that both directions of the literal dynamic programming equality in Theorem 2.3
(`main.tex:375-385`) fail, and that both components of the sharp repair in `SiAntimatchingDP.lean`
are independently necessary:

- `thmdp_literal_gt_opt_counterexample`: on `cherryTree3` vs. `pathGraph 2` with strictly positive
  unit weights `w ≡ 1`, `maxWeightSiAntimatching = 2 < 4 ≤ siDPLiteralOpt`.
- `thmdp_literal_lt_opt_counterexample`: on `cherryTree3` vs. `cherryTree3` with strictly positive
  weights `cherryCounterWeight` (`100` on `{(1, 0), (2, 1), (2, 2)}` and `1` elsewhere),
  `siDPLiteralOpt = 202 < 300 ≤ maxWeightSiAntimatching`, and even the half-repaired DP
  `siDPHalfMaxStrictAux` (fixing `α` to `α_max` while keeping `v' ∈ τ(v) \ {v}`) satisfies
  `≤ 200 < 300`.
-/

public section

namespace Papers.arxiv_2107_08292

open SimpleGraph

/-- **Counterexample 1 to literal Theorem 2.3 (`main.tex:375-385`) — RHS strictly exceeds LHS**:
On the 3-vertex cherry `T₁ = cherryTree3` and the 2-vertex path `T₂ = pathGraph 2` with strictly
positive unit weights `w _ _ = 1 : ℕ`, every si-antimatching has weight at most `2` (attained by
`{(1, 0), (2, 1)}`), whereas the literal DP evaluates to at least `4` because `alphaSum₁` sums
weights over both vertices of `[0, 1]`. -/
theorem thmdp_literal_gt_opt_counterexample :
    let hT₁ := isTree_cherryTree3
    let hT₂ := isTree_pathGraph_add_one 1
    let w : Fin 3 → Fin 2 → ℕ := fun _ _ ↦ 1
    (∀ x y, 0 < w x y) ∧
    maxWeightSiAntimatching hT₁ 0 hT₂ 0 w = 2 ∧
    4 ≤ siDPLiteralOpt hT₁ 0 hT₂ 0 w := by
  classical
  intro hT₁ hT₂ w
  refine ⟨fun _ _ ↦ Nat.zero_lt_one, ?_, ?_⟩
  · apply le_antisymm
    · refine maxWeightSiAntimatching_le (Nat.zero_le 2) fun M hM ↦ ?_
      have huniq : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q := by
        intro p hp q hq hfst
        by_contra hpq
        have hcomp1 : TreeComparable hT₁ 0 p.1 q.1 := hfst ▸ treeComparable_refl hT₁ 0 p.1
        have hcomp2 : TreeComparable hT₂ 0 p.2 q.2 := by
          rw [treeComparable_iff, isAncestor_pathGraph2_iff, isAncestor_pathGraph2_iff]
          exact le_total p.2 q.2
        exact (hM.comparable_iff hp hq hpq).mp hcomp1 hcomp2
      have hcard_fst : (M.image Prod.fst).card ≤ 2 := by
        by_cases h0 : (0 : Fin 3) ∈ M.image Prod.fst
        · have hsub : M.image Prod.fst ⊆ {0} := by
            intro x hx
            rw [Finset.mem_singleton]
            by_contra hx0
            rw [Finset.mem_image] at h0 hx
            obtain ⟨p, hpM, hp0⟩ := h0
            obtain ⟨q, hqM, hqx⟩ := hx
            have hne : p ≠ q := fun h ↦ hx0 (hqx.symm.trans ((congrArg Prod.fst h).symm.trans hp0))
            have hcomp1 : TreeComparable hT₁ 0 p.1 q.1 :=
              Or.inl (hp0.symm ▸ hT₁.isAncestor_root 0 q.1)
            have hcomp2 : TreeComparable hT₂ 0 p.2 q.2 := by
              rw [treeComparable_iff, isAncestor_pathGraph2_iff, isAncestor_pathGraph2_iff]
              exact le_total p.2 q.2
            exact (hM.comparable_iff hpM hqM hne).mp hcomp1 hcomp2
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : M.image Prod.fst ⊆ {1, 2} := by
            intro x hx
            fin_cases x
            · exact (h0 hx).elim
            · simp
            · simp
          exact (Finset.card_le_card hsub).trans (by decide)
      have hcard_eq : M.card = (M.image Prod.fst).card :=
        (Finset.card_image_of_injOn fun p hp q hq h ↦ huniq p hp q hq h).symm
      rw [mappingWeight_eq_sum]
      simpa [w, hcard_eq] using hcard_fst
    · let M₀ : Finset (Fin 3 × Fin 2) := {(1, 0), (2, 1)}
      have hM₀ : IsSiAntimatching hT₁ 0 hT₂ 0 (M₀ : Set (Fin 3 × Fin 2)) := by
        rw [isSiAntimatching_iff]
        intro p hp q hq hpq
        simp only [M₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact (hpq rfl).elim
        · simp only [treeComparable_iff, isAncestor_cherryTree3_iff, isAncestor_pathGraph2_iff]
          decide
        · simp only [treeComparable_iff, isAncestor_cherryTree3_iff, isAncestor_pathGraph2_iff]
          decide
        · exact (hpq rfl).elim
      have hwM₀ : mappingWeight w M₀ = 2 := by
        rw [mappingWeight_eq_sum]
        decide
      calc
        2 = mappingWeight w M₀ := hwM₀.symm
        _ ≤ maxWeightSiAntimatching hT₁ 0 hT₂ 0 w :=
          mappingWeight_le_maxWeightSiAntimatching w hM₀
  · rw [siDPLiteralOpt_eq]
    refine le_trans ?_ (le_max_left _ _)
    rw [siDPLiteralAux_false_eq]
    refine le_trans ?_ (le_max_right _ _)
    have h1 : (1 : Fin 2) ∈ sectorFinset hT₂ 0 0 :=
      (mem_sectorFinset_iff hT₂).mpr (hT₂.isAncestor_root 0 1)
    refine le_trans ?_ (le_maxFinset h1 _)
    have hI : pathIntervalFinset hT₂ 0 0 1 = Finset.univ := by
      ext z
      simp only [mem_pathIntervalFinset_iff, isAncestor_pathGraph2_iff, Finset.mem_univ, iff_true]
      fin_cases z <;> decide
    have hsum : ∑ y ∈ ({1, 2} : Finset (Fin 3)),
        ∑ z ∈ pathIntervalFinset hT₂ 0 0 1, w y z = 4 := by
      rw [hI]
      decide
    rw [← hsum, alphaSum₁_eq]
    refine sum_le_maxAntichainWeight hT₁ 0 0 _ (fun y _ ↦ hT₁.isAncestor_root 0 y) ?_
    intro a ha b hb hab hanc
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rw [isAncestor_cherryTree3_iff] at hanc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

/-- Strictly positive integer weight function for Counterexample 2 on `cherryTree3 × cherryTree3`:
weight `100` on `{(1, 0), (2, 1), (2, 2)}` and weight `1` on all other pairs. -/
@[expose] def cherryCounterWeight (x y : Fin 3) : ℕ :=
  if (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 2 ∧ y = 2) then 100 else 1

private theorem pathIntervalFinset_cherryTree3 (u v : Fin 3) :
    pathIntervalFinset isTree_cherryTree3 0 u v =
      Finset.univ.filter (fun z : Fin 3 ↦ (u = 0 ∨ u = z) ∧ (z = 0 ∨ z = v)) := by
  ext z
  simp [isAncestor_cherryTree3_iff]

private theorem sectorFinset_cherryTree3 (u : Fin 3) :
    sectorFinset isTree_cherryTree3 0 u =
      Finset.univ.filter (fun z : Fin 3 ↦ u = 0 ∨ u = z) := by
  ext z
  simp [isAncestor_cherryTree3_iff]

private theorem strictSectorFinset_cherryTree3 (u : Fin 3) :
    strictSectorFinset isTree_cherryTree3 0 u =
      Finset.univ.filter (fun z : Fin 3 ↦ u = 0 ∧ u ≠ z) := by
  ext z
  simp only [mem_strictSectorFinset_iff, strictAncestor_iff, isAncestor_cherryTree3_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h0 | h, hne⟩
    · exact ⟨h0, hne⟩
    · exact (hne h).elim
  · rintro ⟨h0, hne⟩
    exact ⟨Or.inl h0, hne⟩

private theorem sideChildrenFin_cherryTree3_root (u' : Fin 3) (hu' : u' ≠ 0) :
    sideChildrenFin isTree_cherryTree3 0 0 u' 0 =
      Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ u') := by
  ext y
  simp only [mem_sideChildrenFin_iff, SimpleGraph.IsTree.isChild_def, cherryTree3_adj_iff,
    isAncestor_cherryTree3_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases u' <;> fin_cases y <;> simp_all

private theorem maxAntichainWeight_cherryTree3 (x : Fin 3) (g : Fin 3 → ℕ) :
    maxAntichainWeight isTree_cherryTree3 0 x g =
      if x = 0 then max (g 0) (g 1 + g 2) else g x := by
  classical
  fin_cases x
  · apply le_antisymm
    · refine maxAntichainWeight_le isTree_cherryTree3 0 0 g (Nat.zero_le _) fun A _ hanti ↦ ?_
      by_cases h0 : (0 : Fin 3) ∈ A
      · have hAeq : A = {0} := by
          ext y
          simp only [Finset.mem_singleton]
          refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ h0⟩
          by_contra hy0
          exact hanti h0 hy (Ne.symm hy0) (isTree_cherryTree3.isAncestor_root 0 y)
        rw [hAeq, Finset.sum_singleton]
        exact le_max_left _ _
      · have hsub : A ⊆ ({1, 2} : Finset (Fin 3)) := by
          intro y hy
          fin_cases y
          · exact (h0 hy).elim
          · simp
          · simp
        calc
          ∑ y ∈ A, g y ≤ ∑ y ∈ ({1, 2} : Finset (Fin 3)), g y :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
          _ = g 1 + g 2 := by simp
          _ ≤ max (g 0) (g 1 + g 2) := le_max_right _ _
    · refine max_le ?_ ?_
      · have h0 := sum_le_maxAntichainWeight isTree_cherryTree3 0 0 g (A := {0})
          (fun _ _ ↦ isTree_cherryTree3.isAncestor_root 0 _)
          (by rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.isAntichain _)
        simpa using h0
      · have h12 := sum_le_maxAntichainWeight isTree_cherryTree3 0 0 g (A := {1, 2})
          (fun _ _ ↦ isTree_cherryTree3.isAncestor_root 0 _) (by
            intro a ha b hb hab hanc
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at ha hb
            rw [isAncestor_cherryTree3_iff] at hanc
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all)
        simpa using h12
  · apply le_antisymm
    · refine maxAntichainWeight_le isTree_cherryTree3 0 1 g (Nat.zero_le _) fun A hsub _ ↦ ?_
      have hAsub : A ⊆ ({1} : Finset (Fin 3)) := by
        intro y hy
        have hanc := hsub y hy
        rw [isAncestor_cherryTree3_iff] at hanc
        fin_cases y <;> simp_all
      calc
        ∑ y ∈ A, g y ≤ ∑ y ∈ ({1} : Finset (Fin 3)), g y :=
          Finset.sum_le_sum_of_subset_of_nonneg hAsub fun _ _ _ ↦ Nat.zero_le _
        _ = g 1 := by simp
    · simpa using sum_le_maxAntichainWeight isTree_cherryTree3 0 1 g (A := {1})
        (fun y hy ↦ by
          rw [Finset.mem_singleton.mp hy]
          exact isTree_cherryTree3.isAncestor_refl 0 1)
        (by rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.isAntichain _)
  · apply le_antisymm
    · refine maxAntichainWeight_le isTree_cherryTree3 0 2 g (Nat.zero_le _) fun A hsub _ ↦ ?_
      have hAsub : A ⊆ ({2} : Finset (Fin 3)) := by
        intro y hy
        have hanc := hsub y hy
        rw [isAncestor_cherryTree3_iff] at hanc
        fin_cases y <;> simp_all
      calc
        ∑ y ∈ A, g y ≤ ∑ y ∈ ({2} : Finset (Fin 3)), g y :=
          Finset.sum_le_sum_of_subset_of_nonneg hAsub fun _ _ _ ↦ Nat.zero_le _
        _ = g 2 := by simp
    · simpa using sum_le_maxAntichainWeight isTree_cherryTree3 0 2 g (A := {2})
        (fun y hy ↦ by
          rw [Finset.mem_singleton.mp hy]
          exact isTree_cherryTree3.isAncestor_refl 0 2)
        (by rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.isAntichain _)

/-- **Counterexample 2 to literal Theorem 2.3 (`main.tex:375-385`) — RHS strictly below LHS**:
On two copies of `cherryTree3` with strictly positive integer weights `cherryCounterWeight` (`100`
on `{(1, 0), (2, 1), (2, 2)}` and `1` elsewhere), `{(1, 0), (2, 1), (2, 2)}` is a valid
si-antimatching of weight `300`, whereas the literal DP evaluates to `202 < 300`, and even the
half-repaired DP `siDPHalfMaxStrictAux` (which fixes `α` to `α_max` but keeps `v' ∈ τ(v) \ {v}`)
evaluates to at most `200 < 300`. -/
theorem thmdp_literal_lt_opt_counterexample :
    let hT := isTree_cherryTree3
    (∀ x y, 0 < cherryCounterWeight x y) ∧
    300 ≤ maxWeightSiAntimatching hT 0 hT 0 cherryCounterWeight ∧
    siDPLiteralOpt hT 0 hT 0 cherryCounterWeight = 202 ∧
    max (siDPHalfMaxStrictAux hT 0 hT 0 cherryCounterWeight false 0 0)
        (siDPHalfMaxStrictAux hT 0 hT 0 cherryCounterWeight true 0 0) ≤ 200 := by
  classical
  intro hT
  have hpos : ∀ x y, 0 < cherryCounterWeight x y := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide
  have hM300 : 300 ≤ maxWeightSiAntimatching hT 0 hT 0 cherryCounterWeight := by
    let M₀ : Finset (Fin 3 × Fin 3) := {(1, 0), (2, 1), (2, 2)}
    have hM₀ : IsSiAntimatching hT 0 hT 0 (M₀ : Set (Fin 3 × Fin 3)) := by
      rw [isSiAntimatching_iff]
      intro p hp q hq hpq
      simp only [M₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · simp only [treeComparable_iff, isAncestor_cherryTree3_iff]; decide
      · simp only [treeComparable_iff, isAncestor_cherryTree3_iff]; decide
      · simp only [treeComparable_iff, isAncestor_cherryTree3_iff]; decide
      · exact (hpq rfl).elim
      · simp only [treeComparable_iff, isAncestor_cherryTree3_iff]; decide
      · simp only [treeComparable_iff, isAncestor_cherryTree3_iff]; decide
      · simp only [treeComparable_iff, isAncestor_cherryTree3_iff]; decide
      · exact (hpq rfl).elim
    have hwM₀ : mappingWeight cherryCounterWeight M₀ = 300 := by
      rw [mappingWeight_eq_sum]
      decide
    rw [← hwM₀]
    exact mappingWeight_le_maxWeightSiAntimatching cherryCounterWeight hM₀
  have hleaf_lit : ∀ side (u' v' : Fin 3), u' ≠ 0 → v' ≠ 0 →
      siDPLiteralAux hT 0 hT 0 cherryCounterWeight side u' v' = cherryCounterWeight u' v' := by
    intro side u' v' hu' hv'
    have hs1 : strictSectorFinset hT 0 u' = ∅ := by
      rw [strictSectorFinset_cherryTree3]; ext z; simp [hu']
    have hs2 : strictSectorFinset hT 0 v' = ∅ := by
      rw [strictSectorFinset_cherryTree3]; ext z; simp [hv']
    have hsec1 : sectorFinset hT 0 u' = {u'} := by
      rw [sectorFinset_cherryTree3]; ext z; simp [hu', eq_comm]
    have hsec2 : sectorFinset hT 0 v' = {v'} := by
      rw [sectorFinset_cherryTree3]; ext z; simp [hv', eq_comm]
    cases side with
    | false =>
      rw [siDPLiteralAux_false_eq, hs1, hs2, hsec2]
      simp [alphaSum₁_eq, maxAntichainWeight_cherryTree3, hu']
    | true =>
      rw [siDPLiteralAux_true_eq, hs1, hs2, hsec1]
      simp [alphaSum₂_eq, maxAntichainWeight_cherryTree3, hv']
  have hparent : ∀ u' : Fin 3, u' ≠ 0 → hT.treeParent 0 u' = 0 := by
    intro u' hu'
    rw [hT.treeParent_eq_iff hu', SimpleGraph.IsTree.isChild_def]
    refine ⟨?_, hT.isAncestor_root 0 u'⟩
    rw [cherryTree3_adj_iff]
    fin_cases u' <;> simp_all
  have hlit_false : siDPLiteralAux hT 0 hT 0 cherryCounterWeight false 0 0 = 202 := by
    rw [siDPLiteralAux_false_eq]
    have hb1 : maxFinset (strictSectorFinset hT 0 0 ×ˢ strictSectorFinset hT 0 0)
        (fun p ↦ siDPLiteralAux hT 0 hT 0 cherryCounterWeight true p.1 p.2 +
          ∑ x ∈ pathIntervalFinset hT 0 0 (hT.treeParent 0 p.1),
            ∑ y ∈ sideChildrenFin hT 0 0 p.1 x,
              alphaSum₁ hT 0 hT 0 cherryCounterWeight y 0 p.2) ≤ 201 := by
      refine maxFinset_le (Nat.zero_le _) fun p hp ↦ ?_
      rw [Finset.mem_product, strictSectorFinset_cherryTree3] at hp
      have hp1 : p.1 ≠ 0 := Ne.symm (Finset.mem_filter.mp hp.1).2.2
      have hp2 : p.2 ≠ 0 := Ne.symm (Finset.mem_filter.mp hp.2).2.2
      rw [hleaf_lit true p.1 p.2 hp1 hp2, hparent p.1 hp1, pathIntervalFinset_self,
        Finset.sum_singleton, sideChildrenFin_cherryTree3_root p.1 hp1]
      rcases p with ⟨u', v'⟩
      dsimp only at hp1 hp2 ⊢
      fin_cases u' <;> fin_cases v' <;> try exact (hp1 rfl).elim
      all_goals try exact (hp2 rfl).elim
      all_goals
        simp only [alphaSum₁_eq, maxAntichainWeight_cherryTree3, pathIntervalFinset_cherryTree3]
        decide
    have hb2 : maxFinset (sectorFinset hT 0 0)
        (fun v' ↦ alphaSum₁ hT 0 hT 0 cherryCounterWeight 0 0 v') = 202 := by
      rw [sectorFinset_root]
      apply le_antisymm
      · refine maxFinset_le (Nat.zero_le _) fun v' _ ↦ ?_
        simp only [alphaSum₁_eq, maxAntichainWeight_cherryTree3, pathIntervalFinset_cherryTree3]
        fin_cases v' <;> decide
      · refine le_trans ?_ (le_maxFinset (Finset.mem_univ (1 : Fin 3)) _)
        simp only [alphaSum₁_eq, maxAntichainWeight_cherryTree3, pathIntervalFinset_cherryTree3]
        decide
    rw [hb2]
    exact max_eq_right (hb1.trans (by decide))
  have hlit_true : siDPLiteralAux hT 0 hT 0 cherryCounterWeight true 0 0 = 202 := by
    rw [siDPLiteralAux_true_eq]
    have hb1 : maxFinset (strictSectorFinset hT 0 0 ×ˢ strictSectorFinset hT 0 0)
        (fun p ↦ siDPLiteralAux hT 0 hT 0 cherryCounterWeight false p.2 p.1 +
          ∑ x ∈ pathIntervalFinset hT 0 0 (hT.treeParent 0 p.1),
            ∑ y ∈ sideChildrenFin hT 0 0 p.1 x,
              alphaSum₂ hT 0 hT 0 cherryCounterWeight y 0 p.2) ≤ 201 := by
      refine maxFinset_le (Nat.zero_le _) fun p hp ↦ ?_
      rw [Finset.mem_product, strictSectorFinset_cherryTree3] at hp
      have hp1 : p.1 ≠ 0 := Ne.symm (Finset.mem_filter.mp hp.1).2.2
      have hp2 : p.2 ≠ 0 := Ne.symm (Finset.mem_filter.mp hp.2).2.2
      rw [hleaf_lit false p.2 p.1 hp2 hp1, hparent p.1 hp1, pathIntervalFinset_self,
        Finset.sum_singleton, sideChildrenFin_cherryTree3_root p.1 hp1]
      rcases p with ⟨v', u'⟩
      dsimp only at hp1 hp2 ⊢
      fin_cases v' <;> fin_cases u' <;> try exact (hp1 rfl).elim
      all_goals try exact (hp2 rfl).elim
      all_goals
        simp only [alphaSum₂_eq, maxAntichainWeight_cherryTree3, pathIntervalFinset_cherryTree3]
        decide
    have hb2 : maxFinset (sectorFinset hT 0 0)
        (fun u' ↦ alphaSum₂ hT 0 hT 0 cherryCounterWeight 0 0 u') = 202 := by
      rw [sectorFinset_root]
      apply le_antisymm
      · refine maxFinset_le (Nat.zero_le _) fun u' _ ↦ ?_
        simp only [alphaSum₂_eq, maxAntichainWeight_cherryTree3, pathIntervalFinset_cherryTree3]
        fin_cases u' <;> decide
      · refine le_trans ?_ (le_maxFinset (Finset.mem_univ (2 : Fin 3)) _)
        simp only [alphaSum₂_eq, maxAntichainWeight_cherryTree3, pathIntervalFinset_cherryTree3]
        decide
    rw [hb2]
    exact max_eq_right (hb1.trans (by decide))
  have hleaf_half : ∀ side (u' v' : Fin 3), u' ≠ 0 → v' ≠ 0 →
      siDPHalfMaxStrictAux hT 0 hT 0 cherryCounterWeight side u' v' =
        cherryCounterWeight u' v' := by
    intro side u' v' hu' hv'
    have hs1 : strictSectorFinset hT 0 u' = ∅ := by
      rw [strictSectorFinset_cherryTree3]; ext z; simp [hu']
    have hs2 : strictSectorFinset hT 0 v' = ∅ := by
      rw [strictSectorFinset_cherryTree3]; ext z; simp [hv']
    have hsec1 : sectorFinset hT 0 u' = {u'} := by
      rw [sectorFinset_cherryTree3]; ext z; simp [hu', eq_comm]
    have hsec2 : sectorFinset hT 0 v' = {v'} := by
      rw [sectorFinset_cherryTree3]; ext z; simp [hv', eq_comm]
    cases side with
    | false =>
      rw [siDPHalfMaxStrictAux_false_eq, hs1, hs2, hsec2]
      simp [alphaMax₁_eq, maxAntichainWeight_cherryTree3, hu']
    | true =>
      rw [siDPHalfMaxStrictAux_true_eq, hs1, hs2, hsec1]
      simp [alphaMax₂_eq, maxAntichainWeight_cherryTree3, hv']
  have hcw_le100 : ∀ a b : Fin 3, cherryCounterWeight a b ≤ 100 := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have hhalf_false : siDPHalfMaxStrictAux hT 0 hT 0 cherryCounterWeight false 0 0 ≤ 200 := by
    rw [siDPHalfMaxStrictAux_false_eq]
    refine max_le ?_ ?_
    · refine maxFinset_le (Nat.zero_le _) fun p hp ↦ ?_
      rw [Finset.mem_product, strictSectorFinset_cherryTree3] at hp
      have hp1 : p.1 ≠ 0 := Ne.symm (Finset.mem_filter.mp hp.1).2.2
      have hp2 : p.2 ≠ 0 := Ne.symm (Finset.mem_filter.mp hp.2).2.2
      rw [hleaf_half true p.1 p.2 hp1 hp2, hparent p.1 hp1, pathIntervalFinset_self,
        Finset.sum_singleton, sideChildrenFin_cherryTree3_root p.1 hp1]
      rcases p with ⟨u', v'⟩
      dsimp only at hp1 hp2 ⊢
      have hside_le : ∀ y : Fin 3, y ≠ 0 →
          alphaMax₁ hT 0 hT 0 cherryCounterWeight y 0 v' ≤ 100 := by
        intro y hy
        simp only [alphaMax₁_eq, maxAntichainWeight_cherryTree3, hy, ↓reduceIte]
        exact maxFinset_le (Nat.zero_le _) fun z _ ↦ hcw_le100 y z
      have hsum_le : ∑ y ∈ Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ u'),
          alphaMax₁ hT 0 hT 0 cherryCounterWeight y 0 v' ≤ 100 := by
        fin_cases u'
        · exact (hp1 rfl).elim
        · change ∑ y ∈ Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ 1), _ ≤ 100
          have hset : Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ 1) = {2} := by decide
          rw [hset, Finset.sum_singleton]
          exact hside_le 2 (by decide)
        · change ∑ y ∈ Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ 2), _ ≤ 100
          have hset : Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ 2) = {1} := by decide
          rw [hset, Finset.sum_singleton]
          exact hside_le 1 (by decide)
      exact Nat.add_le_add (hcw_le100 u' v') hsum_le
    · rw [sectorFinset_root]
      refine maxFinset_le (Nat.zero_le _) fun v' _ ↦ ?_
      simp only [alphaMax₁_eq, maxAntichainWeight_cherryTree3, ↓reduceIte]
      refine max_le ?_ ?_
      · exact (maxFinset_le (Nat.zero_le _) fun z _ ↦ hcw_le100 0 z).trans (by decide)
      · exact Nat.add_le_add (maxFinset_le (Nat.zero_le _) fun z _ ↦ hcw_le100 1 z)
          (maxFinset_le (Nat.zero_le _) fun z _ ↦ hcw_le100 2 z)
  have hhalf_true : siDPHalfMaxStrictAux hT 0 hT 0 cherryCounterWeight true 0 0 ≤ 200 := by
    rw [siDPHalfMaxStrictAux_true_eq]
    refine max_le ?_ ?_
    · refine maxFinset_le (Nat.zero_le _) fun p hp ↦ ?_
      rw [Finset.mem_product, strictSectorFinset_cherryTree3] at hp
      have hp1 : p.1 ≠ 0 := Ne.symm (Finset.mem_filter.mp hp.1).2.2
      have hp2 : p.2 ≠ 0 := Ne.symm (Finset.mem_filter.mp hp.2).2.2
      rw [hleaf_half false p.2 p.1 hp2 hp1, hparent p.1 hp1, pathIntervalFinset_self,
        Finset.sum_singleton, sideChildrenFin_cherryTree3_root p.1 hp1]
      rcases p with ⟨v', u'⟩
      dsimp only at hp1 hp2 ⊢
      have hside_le : ∀ y : Fin 3, y ≠ 0 →
          alphaMax₂ hT 0 hT 0 cherryCounterWeight y 0 u' ≤ 100 := by
        intro y hy
        simp only [alphaMax₂_eq, maxAntichainWeight_cherryTree3, hy, ↓reduceIte]
        exact maxFinset_le (Nat.zero_le _) fun z _ ↦ hcw_le100 z y
      have hsum_le : ∑ y ∈ Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ v'),
          alphaMax₂ hT 0 hT 0 cherryCounterWeight y 0 u' ≤ 100 := by
        fin_cases v'
        · exact (hp1 rfl).elim
        · change ∑ y ∈ Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ 1), _ ≤ 100
          have hset : Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ 1) = {2} := by decide
          rw [hset, Finset.sum_singleton]
          exact hside_le 2 (by decide)
        · change ∑ y ∈ Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ 2), _ ≤ 100
          have hset : Finset.univ.filter (fun y : Fin 3 ↦ y ≠ 0 ∧ y ≠ 2) = {1} := by decide
          rw [hset, Finset.sum_singleton]
          exact hside_le 1 (by decide)
      exact Nat.add_le_add (hcw_le100 u' v') hsum_le
    · rw [sectorFinset_root]
      refine maxFinset_le (Nat.zero_le _) fun u' _ ↦ ?_
      simp only [alphaMax₂_eq, maxAntichainWeight_cherryTree3, ↓reduceIte]
      refine max_le ?_ ?_
      · exact (maxFinset_le (Nat.zero_le _) fun z _ ↦ hcw_le100 z 0).trans (by decide)
      · exact Nat.add_le_add (maxFinset_le (Nat.zero_le _) fun z _ ↦ hcw_le100 z 1)
          (maxFinset_le (Nat.zero_le _) fun z _ ↦ hcw_le100 z 2)
  exact ⟨hpos, hM300, by rw [siDPLiteralOpt_eq, hlit_false, hlit_true]; simp,
    max_le hhalf_false hhalf_true⟩

end Papers.arxiv_2107_08292
