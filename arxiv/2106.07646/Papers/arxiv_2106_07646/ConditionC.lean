module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Comments on Sen's restricted
   preferences and rational choice", arXiv:2106.07646 (v1), https://arxiv.org/abs/2106.07646.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07646.CyclicRankings

import Mathlib.Tactic.IntervalCases

/-!
# Condition (C) for Acyclic Collective Preferences in Guilbaud Voting Systems

This module formalizes the main problem and theorem of Labib Haddad, *"Comments on Sen's restricted
preferences and rational choice"* (`arXiv:2106.07646v1`), Section "The problem" (lines 189–250):
for three candidates $\{a, b, c\}$ and a Guilbaud voting system $(A, \mathcal{E})$, Condition (C) —
the existence of a profile label $p \in \mathbb{Z}/6\mathbb{Z}$ such that both
$K(p, p + 1, p + 2)$ and $K(p + 1, p + 2, p + 3)$ are efficient — is necessary and sufficient for
the collective preference of the assembly to be a linear ranking rather than a Condorcet cycle.

## Main declarations

- `Papers.arxiv_2106_07646.coalition`, `coalition₂`, `coalition₃`: profile coalitions $K(p)$,
  $K(p, q) = K(p) \cup K(q)$, and $K(p, q, r) = K(p) \cup K(q) \cup K(r)$.
- `Papers.arxiv_2106_07646.ConditionCAt`, `Papers.arxiv_2106_07646.ConditionC`,
  `Papers.arxiv_2106_07646.ConditionCVia`: Condition (C) at a given profile $p$ and existentially
  over $p \in \mathbb{Z}/6\mathbb{Z}$, on `Fin 3` and on an arbitrary three-element type `C`.
- `Papers.arxiv_2106_07646.collectivePref_eq_succ_or_add_two_of_conditionCAt`: sharp sufficiency
  result showing that when `ConditionCAt E prof p` holds, `collectivePref E prof` is forced to be
  either `prefDigraph (ranking (p + 1))` or `prefDigraph (ranking (p + 2))` (covering both Case 1
  for odd $p$ and Case 2 for even $p$).
- `Papers.arxiv_2106_07646.conditionC_iff_isTrans`,
  `Papers.arxiv_2106_07646.conditionC_iff_not_isCyclicThree`,
  `Papers.arxiv_2106_07646.conditionC_iff_exists_ranking`,
  `Papers.arxiv_2106_07646.conditionCVia_iff_isTrans`: necessary and sufficient
  characterization of transitive/acyclic collective preferences in any Guilbaud voting system,
  together with odd and casting-vote majority specializations.

## Source correspondence

- `main.tex`, Section "The problem" (lines 189–250):
  - Coalitions $K(p), K(p, q), K(p, q, r)$ (line 189): `coalition`, `coalition₂`, `coalition₃`.
  - Condition (C) (lines 195–196): `ConditionCAt`, `ConditionC`, `ConditionCVia`.
  - Sufficiency, Cases 1 and 2 (lines 200–241):
    `collectivePref_eq_succ_or_add_two_of_conditionCAt`.
  - Necessity by candidate relabeling to $a > b > c$ (lines 244–246):
    `conditionCAt_zero_of_collectivePref_eq_one`, `conditionC_of_collectivePref_eq_ranking`,
    `conditionC_iff_exists_ranking`, `conditionC_iff_isTrans`,
    `conditionC_iff_not_isCyclicThree`.
  - Majority specializations (line 250): `conditionC_majority_iff_isTrans`,
    `conditionC_castingVoteMajority_iff_isTrans`.

## Formalization Notes

None in this section.
-/

namespace Papers.arxiv_2106_07646

public section

open Set

private lemma finSixCasesC {P : ZMod 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (p : ZMod 6) : P p := by
  rcases p with ⟨i, hi⟩
  interval_cases i
  exacts [h0, h1, h2, h3, h4, h5]

private lemma finThreeCasesC {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) :
    P x := by
  rcases x with ⟨i, hi⟩
  interval_cases i
  exacts [h0, h1, h2]

/-! ### 1. Profile Coalitions and Condition (C) -/

section CoalitionsAndConditionC

variable {A C : Type*}

/-- The coalition `K(p)` of assembly members whose preference profile is `ranking p`. -/
def coalition (prof : A → LinearOrder (Fin 3)) (p : ZMod 6) : Set A :=
  {m : A | prof m = ranking p}

/-- Definitional unfolding of `coalition`. -/
lemma coalition_def (prof : A → LinearOrder (Fin 3)) (p : ZMod 6) :
    coalition prof p = {m : A | prof m = ranking p} := by
  rfl

/-- Membership characterization for `coalition`. -/
@[simp, grind =]
theorem mem_coalition_iff {prof : A → LinearOrder (Fin 3)} {p : ZMod 6} {m : A} :
    m ∈ coalition prof p ↔ prof m = ranking p := by
  exact Iff.rfl

/-- The union coalition `K(p, q) = K(p) ∪ K(q)`. -/
def coalition₂ (prof : A → LinearOrder (Fin 3)) (p q : ZMod 6) : Set A :=
  coalition prof p ∪ coalition prof q

/-- Definitional unfolding of `coalition₂`. -/
lemma coalition₂_def (prof : A → LinearOrder (Fin 3)) (p q : ZMod 6) :
    coalition₂ prof p q = coalition prof p ∪ coalition prof q := by
  rfl

/-- Membership characterization for `coalition₂`. -/
@[simp, grind =]
theorem mem_coalition₂_iff {prof : A → LinearOrder (Fin 3)} {p q : ZMod 6} {m : A} :
    m ∈ coalition₂ prof p q ↔ prof m = ranking p ∨ prof m = ranking q := by
  exact Iff.rfl

/-- The union coalition `K(p, q, r) = K(p) ∪ K(q) ∪ K(r)`. -/
def coalition₃ (prof : A → LinearOrder (Fin 3)) (p q r : ZMod 6) : Set A :=
  coalition prof p ∪ coalition prof q ∪ coalition prof r

/-- Definitional unfolding of `coalition₃`. -/
lemma coalition₃_def (prof : A → LinearOrder (Fin 3)) (p q r : ZMod 6) :
    coalition₃ prof p q r = coalition prof p ∪ coalition prof q ∪ coalition prof r := by
  rfl

/-- Membership characterization for `coalition₃`. -/
@[simp, grind =]
theorem mem_coalition₃_iff {prof : A → LinearOrder (Fin 3)} {p q r : ZMod 6} {m : A} :
    m ∈ coalition₃ prof p q r ↔
      prof m = ranking p ∨ prof m = ranking q ∨ prof m = ranking r := by
  simp only [coalition₃_def, mem_union, mem_coalition_iff, or_assoc]

/-- Condition `(C)` witnessed at a specific profile label `p : ZMod 6`: both
`K(p, p + 1, p + 2)` and `K(p + 1, p + 2, p + 3)` are efficient in `E`. -/
def ConditionCAt (E : Set (Set A)) (prof : A → LinearOrder (Fin 3)) (p : ZMod 6) : Prop :=
  coalition₃ prof p (p + 1) (p + 2) ∈ E ∧ coalition₃ prof (p + 1) (p + 2) (p + 3) ∈ E

/-- Definitional unfolding of `ConditionCAt`. -/
lemma conditionCAt_def (E : Set (Set A)) (prof : A → LinearOrder (Fin 3)) (p : ZMod 6) :
    ConditionCAt E prof p =
      (coalition₃ prof p (p + 1) (p + 2) ∈ E ∧ coalition₃ prof (p + 1) (p + 2) (p + 3) ∈ E) := by
  rfl

/-- Characterization of `ConditionCAt`. -/
@[simp, grind =]
theorem conditionCAt_iff {E : Set (Set A)} {prof : A → LinearOrder (Fin 3)} {p : ZMod 6} :
    ConditionCAt E prof p ↔
      coalition₃ prof p (p + 1) (p + 2) ∈ E ∧ coalition₃ prof (p + 1) (p + 2) (p + 3) ∈ E := by
  exact Iff.rfl

/-- **Condition (C)** of Haddad: there exists `p : ZMod 6` such that both `K(p, p + 1, p + 2)` and
`K(p + 1, p + 2, p + 3)` are efficient coalitions in `E`. -/
def ConditionC (E : Set (Set A)) (prof : A → LinearOrder (Fin 3)) : Prop :=
  ∃ p : ZMod 6, ConditionCAt E prof p

/-- Definitional unfolding of `ConditionC`. -/
lemma conditionC_def (E : Set (Set A)) (prof : A → LinearOrder (Fin 3)) :
    ConditionC E prof = ∃ p : ZMod 6, ConditionCAt E prof p := by
  rfl

/-- Characterization of `ConditionC`. -/
@[simp, grind =]
theorem conditionC_iff {E : Set (Set A)} {prof : A → LinearOrder (Fin 3)} :
    ConditionC E prof ↔ ∃ p : ZMod 6, ConditionCAt E prof p := by
  exact Iff.rfl

/-- Pull back a profile assignment `prof : A → LinearOrder C` along `e : Fin 3 ≃ C`. -/
@[instance_reducible]
def pullbackProf (e : Fin 3 ≃ C) (prof : A → LinearOrder C) (m : A) : LinearOrder (Fin 3) :=
  @LinearOrder.lift' (Fin 3) C (prof m) e e.injective

/-- Condition `(C)` on an arbitrary three-element candidate type `C` (with `e : Fin 3 ≃ C`). -/
def ConditionCVia (E : Set (Set A)) (e : Fin 3 ≃ C) (prof : A → LinearOrder C) : Prop :=
  ConditionC E (pullbackProf e prof)

/-- Definitional unfolding of `ConditionCVia`. -/
lemma conditionCVia_def (E : Set (Set A)) (e : Fin 3 ≃ C) (prof : A → LinearOrder C) :
    ConditionCVia E e prof = ConditionC E (pullbackProf e prof) := by
  rfl

/-- Characterization of `ConditionCVia`. -/
@[simp, grind =]
theorem conditionCVia_iff {E : Set (Set A)} {e : Fin 3 ≃ C} {prof : A → LinearOrder C} :
    ConditionCVia E e prof ↔ ConditionC E (pullbackProf e prof) := by
  exact Iff.rfl

end CoalitionsAndConditionC

/-! ### 2. Coalition-Pairwise Preference Identities and Sufficiency (Cases 1 & 2) -/

section Sufficiency

variable {A : Type*}

private lemma coalition₃_eq_gt_of_caseOne (prof : A → LinearOrder (Fin 3)) {p : ZMod 6}
    (hp : p = 1 ∨ p = 3 ∨ p = 5) :
    coalition₃ prof p (p + 1) (p + 2) =
        {m : A | @LT.lt (Fin 3) (prof m).toLT (secondCand p) (topCand p)} ∧
      coalition₃ prof (p + 1) (p + 2) (p + 3) =
        {m : A | @LT.lt (Fin 3) (prof m).toLT (secondCand p) (bottomCand p)} := by
  constructor <;> ext m <;>
    simp only [mem_coalition₃_iff, mem_ofPred_eq] <;>
    obtain ⟨q, hq, -⟩ := existsUnique_ranking (prof m) <;>
    rw [← hq, ranking_lt_iff] <;>
    rcases hp with rfl | rfl | rfl <;>
    induction q using finSixCasesC <;>
    simp only [ranking_injective.eq_iff, topCand_one, topCand_three, topCand_five,
      secondCand_one, secondCand_three, secondCand_five,
      bottomCand_one, bottomCand_three, bottomCand_five,
      rankScore_zero, rankScore_one, rankScore_two,
      rankScore_three, rankScore_four, rankScore_five] <;>
    decide

private lemma coalition₃_eq_gt_of_caseTwo (prof : A → LinearOrder (Fin 3)) {p : ZMod 6}
    (hp : p = 0 ∨ p = 2 ∨ p = 4) :
    coalition₃ prof p (p + 1) (p + 2) =
        {m : A | @LT.lt (Fin 3) (prof m).toLT (bottomCand p) (secondCand p)} ∧
      coalition₃ prof (p + 1) (p + 2) (p + 3) =
        {m : A | @LT.lt (Fin 3) (prof m).toLT (topCand p) (secondCand p)} := by
  constructor <;> ext m <;>
    simp only [mem_coalition₃_iff, mem_ofPred_eq] <;>
    obtain ⟨q, hq, -⟩ := existsUnique_ranking (prof m) <;>
    rw [← hq, ranking_lt_iff] <;>
    rcases hp with rfl | rfl | rfl <;>
    induction q using finSixCasesC <;>
    simp only [ranking_injective.eq_iff, topCand_zero, topCand_two, topCand_four,
      secondCand_zero, secondCand_two, secondCand_four,
      bottomCand_zero, bottomCand_two, bottomCand_four,
      rankScore_zero, rankScore_one, rankScore_two,
      rankScore_three, rankScore_four, rankScore_five] <;>
    decide

private lemma eq_ranking_of_arcs {D : Digraph (Fin 3)} (hD : D.IsTournament) (r : ZMod 6)
    (h12 : D.Adj (topCand r) (secondCand r))
    (h23 : D.Adj (secondCand r) (bottomCand r))
    (h13 : D.Adj (topCand r) (bottomCand r)) :
    D = prefDigraph (ranking r) := by
  have hasym : ∀ u v : Fin 3, D.Adj u v → ¬ D.Adj v u :=
    fun u v h ↦ hD.isOriented.not_adj_symm h
  have hloop : ∀ u : Fin 3, ¬ D.Adj u u := hD.isLoopless.not_adj_self
  ext u v
  rw [prefDigraph_adj, ranking_lt_iff]
  rcases eq_topCand_or_secondCand_or_bottomCand r u with rfl | rfl | rfl <;>
    rcases eq_topCand_or_secondCand_or_bottomCand r v with rfl | rfl | rfl <;>
    simp [h12, h23, h13, hloop, hasym _ _ h12, hasym _ _ h23, hasym _ _ h13]

private lemma eq_ranking_succ_or_add_two_of_caseOne {D : Digraph (Fin 3)} (hD : D.IsTournament)
    {p : ZMod 6} (hp : p = 1 ∨ p = 3 ∨ p = 5)
    (hxy : D.Adj (topCand p) (secondCand p))
    (hzy : D.Adj (bottomCand p) (secondCand p)) :
    D = prefDigraph (ranking (p + 1)) ∨ D = prefDigraph (ranking (p + 2)) := by
  obtain ⟨⟨ht1, hs1, hb1⟩, ⟨ht2, hs2, hb2⟩, _⟩ := ranking_caseOne_positions hp
  rcases hD.adj_or_adj (topCand_ne_bottomCand p) with hxz | hzx
  · left
    refine eq_ranking_of_arcs hD (p + 1) ?_ ?_ ?_
    · rw [ht1, hs1]; exact hxz
    · rw [hs1, hb1]; exact hzy
    · rw [ht1, hb1]; exact hxy
  · right
    refine eq_ranking_of_arcs hD (p + 2) ?_ ?_ ?_
    · rw [ht2, hs2]; exact hzx
    · rw [hs2, hb2]; exact hxy
    · rw [ht2, hb2]; exact hzy

private lemma eq_ranking_succ_or_add_two_of_caseTwo {D : Digraph (Fin 3)} (hD : D.IsTournament)
    {p : ZMod 6} (hp : p = 0 ∨ p = 2 ∨ p = 4)
    (hyz : D.Adj (secondCand p) (bottomCand p))
    (hyx : D.Adj (secondCand p) (topCand p)) :
    D = prefDigraph (ranking (p + 1)) ∨ D = prefDigraph (ranking (p + 2)) := by
  obtain ⟨⟨ht1, hs1, hb1⟩, ⟨ht2, hs2, hb2⟩, _⟩ := ranking_caseTwo_positions hp
  rcases hD.adj_or_adj (topCand_ne_bottomCand p) with hxz | hzx
  · left
    refine eq_ranking_of_arcs hD (p + 1) ?_ ?_ ?_
    · rw [ht1, hs1]; exact hyx
    · rw [hs1, hb1]; exact hxz
    · rw [ht1, hb1]; exact hyz
  · right
    refine eq_ranking_of_arcs hD (p + 2) ?_ ?_ ?_
    · rw [ht2, hs2]; exact hyz
    · rw [hs2, hb2]; exact hzx
    · rw [ht2, hb2]; exact hyx

/-- **Sufficiency (Cases 1 and 2 of Haddad)**: if `(A, E)` is a Guilbaud voting system and
`ConditionCAt E prof p` holds, then the collective preference `collectivePref E prof` is forced
to be either `prefDigraph (ranking (p + 1))` or `prefDigraph (ranking (p + 2))`. -/
theorem collectivePref_eq_succ_or_add_two_of_conditionCAt {E : Set (Set A)}
    (hE : IsGuilbaudFamily E) (prof : A → LinearOrder (Fin 3)) {p : ZMod 6}
    (hC : ConditionCAt E prof p) :
    collectivePref E prof = prefDigraph (ranking (p + 1)) ∨
      collectivePref E prof = prefDigraph (ranking (p + 2)) := by
  have hT : (collectivePref E prof).IsTournament := isTournament_collectivePref hE prof
  rcases hC with ⟨hK1, hK2⟩
  rcases zmodSix_odd_or_even p with hp | hp
  · obtain ⟨heq1, heq2⟩ := coalition₃_eq_gt_of_caseOne prof hp
    have hadj_xy : (collectivePref E prof).Adj (topCand p) (secondCand p) := by
      rw [collectivePref_adj, ← heq1]
      exact hK1
    have hadj_zy : (collectivePref E prof).Adj (bottomCand p) (secondCand p) := by
      rw [collectivePref_adj, ← heq2]
      exact hK2
    exact eq_ranking_succ_or_add_two_of_caseOne hT hp hadj_xy hadj_zy
  · obtain ⟨heq1, heq2⟩ := coalition₃_eq_gt_of_caseTwo prof hp
    have hadj_yz : (collectivePref E prof).Adj (secondCand p) (bottomCand p) := by
      rw [collectivePref_adj, ← heq1]
      exact hK1
    have hadj_yx : (collectivePref E prof).Adj (secondCand p) (topCand p) := by
      rw [collectivePref_adj, ← heq2]
      exact hK2
    exact eq_ranking_succ_or_add_two_of_caseTwo hT hp hadj_yz hadj_yx

/-- Sufficiency of Condition `(C)`: if `ConditionC E prof` holds in a Guilbaud voting system,
the collective preference is one of the six linear rankings. -/
theorem exists_ranking_of_conditionC {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    (prof : A → LinearOrder (Fin 3)) (hC : ConditionC E prof) :
    ∃ p : ZMod 6, collectivePref E prof = prefDigraph (ranking p) := by
  obtain ⟨p, hp⟩ := hC
  rcases collectivePref_eq_succ_or_add_two_of_conditionCAt hE prof hp with h1 | h2
  exacts [⟨p + 1, h1⟩, ⟨p + 2, h2⟩]

end Sufficiency

/-! ### 3. Necessity via Candidate Relabeling and Main Equivalence Theorem -/

section NecessityAndEquivalence

variable {A : Type*}

private def relabelPerm (q : ZMod 6) : Equiv.Perm (Fin 3) :=
  match q.val with
  | 1 => 1
  | 2 => Equiv.swap 1 2
  | 3 => (finRotate 3)⁻¹
  | 4 => Equiv.swap 0 2
  | 5 => finRotate 3
  | _ => Equiv.swap 0 1

private lemma relabelPerm_apply_zero (q : ZMod 6) : relabelPerm q 0 = topCand q := by
  induction q using finSixCasesC <;> simp only [relabelPerm, topCand_zero, topCand_one,
    topCand_two, topCand_three, topCand_four, topCand_five] <;> decide

private lemma relabelPerm_apply_one (q : ZMod 6) : relabelPerm q 1 = secondCand q := by
  induction q using finSixCasesC <;> simp only [relabelPerm, secondCand_zero, secondCand_one,
    secondCand_two, secondCand_three, secondCand_four, secondCand_five] <;> decide

private lemma relabelPerm_apply_two (q : ZMod 6) : relabelPerm q 2 = bottomCand q := by
  induction q using finSixCasesC <;> simp only [relabelPerm, bottomCand_zero, bottomCand_one,
    bottomCand_two, bottomCand_three, bottomCand_four, bottomCand_five] <;> decide

private def permActionZMod (σ : Equiv.Perm (Fin 3)) (p : ZMod 6) : ZMod 6 :=
  zmodSixEquivLinearOrder.symm (@LinearOrder.lift' (Fin 3) (Fin 3) (ranking p) σ σ.injective)

private lemma ranking_permActionZMod (σ : Equiv.Perm (Fin 3)) (p : ZMod 6) :
    ranking (permActionZMod σ p) =
      @LinearOrder.lift' (Fin 3) (Fin 3) (ranking p) σ σ.injective := by
  dsimp only [permActionZMod]
  have h := zmodSixEquivLinearOrder.apply_symm_apply
    (@LinearOrder.lift' (Fin 3) (Fin 3) (ranking p) σ σ.injective)
  simpa only [zmodSixEquivLinearOrder_apply] using h

private lemma permActionZMod_eq_iff (σ : Equiv.Perm (Fin 3)) (u r : ZMod 6) :
    permActionZMod σ u = r ↔
      ∀ x y : Fin 3, rankScore u (σ x) < rankScore u (σ y) ↔ rankScore r x < rankScore r y := by
  rw [← ranking_injective.eq_iff, ranking_permActionZMod]
  constructor
  · intro h x y
    have hxy := congrArg (fun l : LinearOrder (Fin 3) ↦ @LT.lt (Fin 3) l.toLT x y) h
    exact (ranking_lt_iff u (σ x) (σ y)).symm.trans (hxy.to_iff.trans (ranking_lt_iff r x y))
  · intro h
    refine LinearOrder.ext_lt fun x y ↦ ?_
    exact (ranking_lt_iff u (σ x) (σ y)).trans ((h x y).trans (ranking_lt_iff r x y).symm)

private lemma permActionZMod_relabelPerm_self (q : ZMod 6) :
    permActionZMod (relabelPerm q) q = 1 := by
  rw [permActionZMod_eq_iff]
  intro x y
  induction x using finThreeCasesC <;>
    induction y using finThreeCasesC <;>
    simp [relabelPerm_apply_zero, relabelPerm_apply_one, relabelPerm_apply_two]

private lemma relabelPerm_preserves_conditionCAt_zero (q : ZMod 6) :
    ∃ r : ZMod 6,
      ((∀ u : ZMod 6,
          (u = r ∨ u = r + 1 ∨ u = r + 2) ↔
            (permActionZMod (relabelPerm q) u = 0 ∨
              permActionZMod (relabelPerm q) u = 0 + 1 ∨
              permActionZMod (relabelPerm q) u = 0 + 2)) ∧
        (∀ u : ZMod 6,
          (u = r + 1 ∨ u = r + 2 ∨ u = r + 3) ↔
            (permActionZMod (relabelPerm q) u = 0 + 1 ∨
              permActionZMod (relabelPerm q) u = 0 + 2 ∨
              permActionZMod (relabelPerm q) u = 0 + 3))) ∨
      ((∀ u : ZMod 6,
          (u = r ∨ u = r + 1 ∨ u = r + 2) ↔
            (permActionZMod (relabelPerm q) u = 0 + 1 ∨
              permActionZMod (relabelPerm q) u = 0 + 2 ∨
              permActionZMod (relabelPerm q) u = 0 + 3)) ∧
        (∀ u : ZMod 6,
          (u = r + 1 ∨ u = r + 2 ∨ u = r + 3) ↔
            (permActionZMod (relabelPerm q) u = 0 ∨
              permActionZMod (relabelPerm q) u = 0 + 1 ∨
              permActionZMod (relabelPerm q) u = 0 + 2))) := by
  induction q using finSixCasesC
  · refine ⟨4, .inr ⟨fun u ↦ ?_, fun u ↦ ?_⟩⟩
    all_goals
      induction u using finSixCasesC <;>
      simp only [permActionZMod_eq_iff, relabelPerm, zero_add] <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine ⟨0, .inl ⟨fun u ↦ ?_, fun u ↦ ?_⟩⟩
    all_goals
      induction u using finSixCasesC <;>
      simp only [permActionZMod_eq_iff, relabelPerm, zero_add] <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine ⟨0, .inr ⟨fun u ↦ ?_, fun u ↦ ?_⟩⟩
    all_goals
      induction u using finSixCasesC <;>
      simp only [permActionZMod_eq_iff, relabelPerm, zero_add] <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine ⟨2, .inl ⟨fun u ↦ ?_, fun u ↦ ?_⟩⟩
    all_goals
      induction u using finSixCasesC <;>
      simp only [permActionZMod_eq_iff, relabelPerm, zero_add] <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine ⟨2, .inr ⟨fun u ↦ ?_, fun u ↦ ?_⟩⟩
    all_goals
      induction u using finSixCasesC <;>
      simp only [permActionZMod_eq_iff, relabelPerm, zero_add] <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  · refine ⟨4, .inl ⟨fun u ↦ ?_, fun u ↦ ?_⟩⟩
    all_goals
      induction u using finSixCasesC <;>
      simp only [permActionZMod_eq_iff, relabelPerm, zero_add] <;>
      simp only [rankScore_zero, rankScore_one, rankScore_two,
        rankScore_three, rankScore_four, rankScore_five] <;>
      decide

/-- Necessity base case (`q = 1`, i.e., collective order `a > b > c`): if
`collectivePref E prof = prefDigraph (ranking 1)`, then `ConditionCAt E prof 0` holds, because
`{m | b < m a} = K(1, 2, 3)` and `{m | c < m a} = K(0, 1, 2)` (`K(6, 1, 2)`). -/
theorem conditionCAt_zero_of_collectivePref_eq_one (E : Set (Set A))
    (prof : A → LinearOrder (Fin 3))
    (h1 : collectivePref E prof = prefDigraph (ranking 1)) :
    ConditionCAt E prof 0 := by
  have hadj01 : (collectivePref E prof).Adj 0 1 := by
    rw [h1, prefDigraph_adj, ranking_lt_iff, rankScore_one, rankScore_one]
    decide
  have hadj02 : (collectivePref E prof).Adj 0 2 := by
    rw [h1, prefDigraph_adj, ranking_lt_iff, rankScore_one, rankScore_one]
    decide
  rw [collectivePref_adj] at hadj01 hadj02
  have hset01 : {m : A | @LT.lt (Fin 3) (prof m).toLT 1 0} = coalition₃ prof 1 2 3 := by
    ext m
    simp only [mem_ofPred_eq, mem_coalition₃_iff]
    obtain ⟨q, hq, -⟩ := existsUnique_ranking (prof m)
    rw [← hq, ranking_lt_iff]
    induction q using finSixCasesC <;>
      simp only [ranking_injective.eq_iff, rankScore_zero, rankScore_one,
        rankScore_two, rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  have hset02 : {m : A | @LT.lt (Fin 3) (prof m).toLT 2 0} = coalition₃ prof 0 1 2 := by
    ext m
    simp only [mem_ofPred_eq, mem_coalition₃_iff]
    obtain ⟨q, hq, -⟩ := existsUnique_ranking (prof m)
    rw [← hq, ranking_lt_iff]
    induction q using finSixCasesC <;>
      simp only [ranking_injective.eq_iff, rankScore_zero, rankScore_one,
        rankScore_two, rankScore_three, rankScore_four, rankScore_five] <;>
      decide
  rw [hset01] at hadj01
  rw [hset02] at hadj02
  exact ⟨hadj02, hadj01⟩

/-- Necessity for any linear ranking `q : ZMod 6`: if
`collectivePref E prof = prefDigraph (ranking q)`, then `ConditionC E prof` holds. -/
theorem conditionC_of_collectivePref_eq_ranking (E : Set (Set A))
    (prof : A → LinearOrder (Fin 3)) (q : ZMod 6)
    (hq : collectivePref E prof = prefDigraph (ranking q)) :
    ConditionC E prof := by
  let σ : Equiv.Perm (Fin 3) := relabelPerm q
  let prof' : A → LinearOrder (Fin 3) := fun m ↦
    @LinearOrder.lift' (Fin 3) (Fin 3) (prof m) σ σ.injective
  have hprof'_of_eq : ∀ m : A, ∀ u : ZMod 6,
      prof m = ranking u → prof' m = ranking (permActionZMod σ u) := by
    intro m u h
    rw [ranking_permActionZMod]
    dsimp only [prof']
    rw [h]
  have hcoll' : collectivePref E prof' = prefDigraph (ranking 1) := by
    ext x y
    rw [collectivePref_adj, prefDigraph_adj, ← permActionZMod_relabelPerm_self q,
      ranking_permActionZMod]
    have hadj : (collectivePref E prof).Adj (σ x) (σ y) ↔
        (prefDigraph (ranking q)).Adj (σ x) (σ y) := by
      rw [hq]
    rw [collectivePref_adj, prefDigraph_adj] at hadj
    exact hadj
  have hC0 : ConditionCAt E prof' 0 := conditionCAt_zero_of_collectivePref_eq_one E prof' hcoll'
  obtain ⟨r, ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩⟩ := relabelPerm_preserves_conditionCAt_zero q
  · refine ⟨r, ?_, ?_⟩
    · have heq : coalition₃ prof r (r + 1) (r + 2) = coalition₃ prof' 0 (0 + 1) (0 + 2) := by
        ext m
        simp only [mem_coalition₃_iff]
        obtain ⟨u, hu, -⟩ := existsUnique_ranking (prof m)
        have hu' : prof' m = ranking (permActionZMod σ u) := hprof'_of_eq m u hu.symm
        rw [← hu, hu']
        simp only [ranking_injective.eq_iff]
        exact hr1 u
      rw [heq]
      exact hC0.1
    · have heq : coalition₃ prof (r + 1) (r + 2) (r + 3) =
          coalition₃ prof' (0 + 1) (0 + 2) (0 + 3) := by
        ext m
        simp only [mem_coalition₃_iff]
        obtain ⟨u, hu, -⟩ := existsUnique_ranking (prof m)
        have hu' : prof' m = ranking (permActionZMod σ u) := hprof'_of_eq m u hu.symm
        rw [← hu, hu']
        simp only [ranking_injective.eq_iff]
        exact hr2 u
      rw [heq]
      exact hC0.2
  · refine ⟨r, ?_, ?_⟩
    · have heq : coalition₃ prof r (r + 1) (r + 2) =
          coalition₃ prof' (0 + 1) (0 + 2) (0 + 3) := by
        ext m
        simp only [mem_coalition₃_iff]
        obtain ⟨u, hu, -⟩ := existsUnique_ranking (prof m)
        have hu' : prof' m = ranking (permActionZMod σ u) := hprof'_of_eq m u hu.symm
        rw [← hu, hu']
        simp only [ranking_injective.eq_iff]
        exact hr1 u
      rw [heq]
      exact hC0.2
    · have heq : coalition₃ prof (r + 1) (r + 2) (r + 3) =
          coalition₃ prof' 0 (0 + 1) (0 + 2) := by
        ext m
        simp only [mem_coalition₃_iff]
        obtain ⟨u, hu, -⟩ := existsUnique_ranking (prof m)
        have hu' : prof' m = ranking (permActionZMod σ u) := hprof'_of_eq m u hu.symm
        rw [← hu, hu']
        simp only [ranking_injective.eq_iff]
        exact hr2 u
      rw [heq]
      exact hC0.1

/-- **Main Theorem (Haddad, `arXiv:2106.07646v1`)**: in a Guilbaud voting system `(A, E)` on
three candidates `Fin 3`, Condition `(C)` holds if and only if the collective preference is one
of the six linear rankings. -/
theorem conditionC_iff_exists_ranking {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    (prof : A → LinearOrder (Fin 3)) :
    ConditionC E prof ↔ ∃ p : ZMod 6, collectivePref E prof = prefDigraph (ranking p) :=
  ⟨exists_ranking_of_conditionC hE prof,
    fun ⟨q, hq⟩ ↦ conditionC_of_collectivePref_eq_ranking E prof q hq⟩

/-- **Main Theorem (transitivity form)**: in a Guilbaud voting system `(A, E)` on three
candidates `Fin 3`, Condition `(C)` holds if and only if `collectivePref E prof` is transitive.
-/
theorem conditionC_iff_isTrans {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    (prof : A → LinearOrder (Fin 3)) :
    ConditionC E prof ↔ IsTrans (Fin 3) (collectivePref E prof).Adj := by
  rw [conditionC_iff_exists_ranking hE prof,
    ← isTrans_iff_exists_ranking (isTournament_collectivePref hE prof)]

/-- **Main Theorem (acyclic / non-Condorcet-cycle form)**: in a Guilbaud voting system `(A, E)` on
three candidates `Fin 3`, Condition `(C)` holds if and only if `collectivePref E prof` has no
directed $3$-cycle. -/
theorem conditionC_iff_not_isCyclicThree {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    (prof : A → LinearOrder (Fin 3)) :
    ConditionC E prof ↔ ¬ IsCyclicThree (collectivePref E prof) := by
  rw [conditionC_iff_isTrans hE prof,
    isTrans_iff_not_isCyclicThree (isTournament_collectivePref hE prof)]

/-- **Main Theorem on an arbitrary three-element candidate type `C`** (`e : Fin 3 ≃ C`):
`ConditionCVia E e prof` holds if and only if `collectivePref E prof` is transitive (equivalently
free of directed $3$-cycles). -/
theorem conditionCVia_iff_isTrans {C : Type*} {E : Set (Set A)} (hE : IsGuilbaudFamily E)
    (e : Fin 3 ≃ C) (prof : A → LinearOrder C) :
    ConditionCVia E e prof ↔ IsTrans C (collectivePref E prof).Adj := by
  have hadj_iff : ∀ i j : Fin 3,
      (collectivePref E (pullbackProf e prof)).Adj i j ↔
        (collectivePref E prof).Adj (e i) (e j) := by
    intro i j
    simp only [collectivePref_adj]
    rfl
  rw [conditionCVia_iff, conditionC_iff_isTrans hE (pullbackProf e prof)]
  refine ⟨fun ht ↦ ⟨fun x y z h1 h2 ↦ ?_⟩, fun ht ↦ ⟨fun i j k h1 h2 ↦ ?_⟩⟩
  · obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    obtain ⟨k, rfl⟩ := e.surjective z
    exact (hadj_iff i k).mp (ht.trans i j k ((hadj_iff i j).mpr h1) ((hadj_iff j k).mpr h2))
  · exact (hadj_iff i k).mpr
      (ht.trans (e i) (e j) (e k) ((hadj_iff i j).mp h1) ((hadj_iff j k).mp h2))

/-- Specialization to strict majority on an odd finite assembly (`main.tex`, line 250). -/
theorem conditionC_majority_iff_isTrans [Fintype A] (hodd : Odd (Fintype.card A))
    (prof : A → LinearOrder (Fin 3)) :
    ConditionC (majorityFamily A) prof ↔
      IsTrans (Fin 3) (collectivePref (majorityFamily A) prof).Adj :=
  conditionC_iff_isTrans (isGuilbaudFamily_majority_of_odd hodd) prof

/-- Specialization to casting-vote majority on any finite assembly (odd or even). -/
theorem conditionC_castingVoteMajority_iff_isTrans [Fintype A] (a₀ : A)
    (prof : A → LinearOrder (Fin 3)) :
    ConditionC (castingVoteMajorityFamily a₀) prof ↔
      IsTrans (Fin 3) (collectivePref (castingVoteMajorityFamily a₀) prof).Adj :=
  conditionC_iff_isTrans (isGuilbaudFamily_castingVoteMajority a₀) prof

end NecessityAndEquivalence

end

end Papers.arxiv_2106_07646
