module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ulrickson, "Autonomous Domination",
   arXiv:2109.06779 (v1), https://arxiv.org/abs/2109.06779. Original paper copyright (c) 2021
   Peter Ulrickson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2109_06779.ComputationalMethods

/-!
# Introductory Examples, Converse Counterexample, and Chromatic Separation

Formalizes the two introductory separation examples of Section 1.2, the $P_4$ vacuity counterexample
and $K_3$-with-two-leaves converse witness of Section 3.2, and the complement-chromatic separation
of Section 3.4 from Peter Ulrickson, "Autonomous Domination" (`arXiv:2109.06779v1`).

## Main declarations

- **Four-vertex path $P_4$ separation and vacuity witness**:
  `dominationNumber_pathGraph_four`, `autonomousDominationNumber_pathGraph_four`,
  `autonomousDominationNumber_lt_foolproof_pathGraph_four`,
  `exists_forall_isSecureDominatingSet_card_one_and_lt_autonomousDominationNumber`.
- **Converse counterexample ($K_3$ with two leaves)**:
  `Papers.arxiv_2109_06779.triangleTwoLeavesGraph`,
  `Papers.arxiv_2109_06779.triangleTwoLeavesGraph_adj`,
  `Papers.arxiv_2109_06779.isDominatingSet_triangle_triangleTwoLeavesGraph`,
  `Papers.arxiv_2109_06779.not_isSecureDominatingSet_triangle_triangleTwoLeavesGraph`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_triangleTwoLeavesGraph`.
- **Master-planner example and complement-chromatic separation**:
  `Papers.arxiv_2109_06779.plannerExampleGraph`,
  `Papers.arxiv_2109_06779.plannerExampleGraph_adj`,
  `Papers.arxiv_2109_06779.colorable_compl_plannerExampleGraph`,
  `Papers.arxiv_2109_06779.eternalDominationNumber_plannerExampleGraph`,
  `Papers.arxiv_2109_06779.isSetEternalDominatingSet_plannerExampleGraph`,
  `Papers.arxiv_2109_06779.isEternalDominatingSet_plannerExampleGraph`,
  `Papers.arxiv_2109_06779.isSecureDominatingSet_plannerExampleGraph`,
  `Papers.arxiv_2109_06779.not_isAutonomousDominatingSet_plannerExampleGraph`,
  `Papers.arxiv_2109_06779.autonomousDominationNumber_plannerExampleGraph`.

## Source correspondence

Formalizes Section 1.2 (``), Section 3.2 remarks, and Section 3.4 of
`autonomousDomination.tex` (`arXiv:2109.06779v1`):
- `` (`autonomousDomination.tex:51-174`):
  `dominationNumber_pathGraph_four`, `autonomousDominationNumber_pathGraph_four`,
  `autonomousDominationNumber_lt_foolproof_pathGraph_four`, `plannerExampleGraph`,
  `eternalDominationNumber_plannerExampleGraph`, `isSetEternalDominatingSet_plannerExampleGraph`,
  `isEternalDominatingSet_plannerExampleGraph`,
  `not_isAutonomousDominatingSet_plannerExampleGraph`,
  `autonomousDominationNumber_plannerExampleGraph`.
- `` vacuity and converse witnesses (`autonomousDomination.tex:279-288`):
  `exists_forall_isSecureDominatingSet_card_one_and_lt_autonomousDominationNumber`,
  `triangleTwoLeavesGraph`, `isDominatingSet_triangle_triangleTwoLeavesGraph`,
  `not_isSecureDominatingSet_triangle_triangleTwoLeavesGraph`,
  `autonomousDominationNumber_triangleTwoLeavesGraph`.
- Section 3.4 chromatic relation (`autonomousDomination.tex:313-318`):
  `colorable_compl_plannerExampleGraph`, `autonomousDominationNumber_plannerExampleGraph`.

## Formalization Notes

`exists_forall_isSecureDominatingSet_card_one_and_lt_autonomousDominationNumber` witnesses that
`` requires $\gamma(G) \le k$: on the connected graph $P_4$ with $k = 1$,
every dominating set of cardinality $1$ is vacuously secure dominating while
$\gamma_{\mathrm{aut}}(P_4) = 2 > 1$.
-/

public section

namespace Papers.arxiv_2109_06779

open SimpleGraph

/-! ### 1. Four-Vertex Path $P_4$: Separation from Foolproof Domination and Vacuity Witness -/

/-- The $4$-vertex path graph $P_4$ has domination number `2`. -/
theorem dominationNumber_pathGraph_four : (pathGraph 4).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · exact ((pathGraph 4).dominationNumber_le_of_isDominatingSet
      (S := {0, 3}) (by decide)).trans_eq (by decide)
  · obtain ⟨S, hS, hcard⟩ := (pathGraph 4).exists_isDominatingSet_card_eq_dominationNumber
    have hno : ∀ T : Finset (Fin 4), T.card ≤ 1 →
        ¬ (pathGraph 4).IsDominatingSet (T : Set (Fin 4)) := by decide
    by_contra hlt
    exact hno S (by omega) hS

/-- The $4$-vertex path graph $P_4$ has autonomous domination number `2`. -/
theorem autonomousDominationNumber_pathGraph_four :
    autonomousDominationNumber (pathGraph 4) = 2 := by
  refine le_antisymm ?_
    (eternalDominationNumber_pathGraph_four.symm.trans_le
      (eternalDominationNumber_le_autonomousDominationNumber (pathGraph 4)))
  exact autonomousDominationNumber_le_of_forall_isSecureDominatingSet
    dominationNumber_pathGraph_four.le (by decide)

/-- On $P_4$, the autonomous domination number `2` is strictly less than the foolproof eternal
domination number `3`. -/
theorem autonomousDominationNumber_lt_foolproof_pathGraph_four :
    autonomousDominationNumber (pathGraph 4) < (pathGraph 4).foolproofEternalDominationNumber := by
  rw [autonomousDominationNumber_pathGraph_four, foolproofEternalDominationNumber_pathGraph_four]
  omega

/-- Without the hypothesis `G.dominationNumber ≤ k`, the condition that every dominating set of
cardinality `k` is secure dominating holds vacuously on the connected graph $P_4$ at `k = 1`, while
`autonomousDominationNumber (pathGraph 4) = 2 > 1`. -/
theorem exists_forall_isSecureDominatingSet_card_one_and_lt_autonomousDominationNumber :
    (pathGraph 4).Connected ∧
      (∀ S : Finset (Fin 4), S.card = 1 →
        (pathGraph 4).IsDominatingSet (S : Set (Fin 4)) →
        (pathGraph 4).IsGuardSecureDominatingSet (S : Set (Fin 4))) ∧
      1 < autonomousDominationNumber (pathGraph 4) := by
  refine ⟨?_, by decide, by rw [autonomousDominationNumber_pathGraph_four]; omega⟩
  have hreach : ∀ v : Fin 4, (pathGraph 4).Reachable 0 v := by
    have h01 : (pathGraph 4).Reachable 0 1 := Adj.reachable (by decide)
    have h12 : (pathGraph 4).Reachable 1 2 := Adj.reachable (by decide)
    have h23 : (pathGraph 4).Reachable 2 3 := Adj.reachable (by decide)
    intro v; fin_cases v
    · exact Reachable.refl 0
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-! ### 2. Triangle with Two Leaves: Converse Counterexample for Uniform Secure Domination -/

/-- The $5$-vertex graph formed by a triangle $K_3$ on `{0, 1, 2}` together with two leaves `3` and
`4` attached to vertex `0`. -/
def triangleTwoLeavesGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨
    (u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩)
    fun h2 ↦ Or.inr (h2.elim Or.inr Or.inl)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem triangleTwoLeavesGraph_adj (u v : Fin 5) :
    triangleTwoLeavesGraph.Adj u v ↔
      u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨
        (u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 3 ∨ u = 4))) := by
  rfl

/-- Decidable adjacency relation on `triangleTwoLeavesGraph`. -/
local instance instDecidableRelTriangleTwoLeavesGraphAdj :
    DecidableRel triangleTwoLeavesGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (triangleTwoLeavesGraph_adj u v)

/-- The triangle `{0, 1, 2}` of cardinality `3` dominates `triangleTwoLeavesGraph`. -/
theorem isDominatingSet_triangle_triangleTwoLeavesGraph :
    triangleTwoLeavesGraph.IsDominatingSet (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
  decide

/-- The triangle `{0, 1, 2}` is not a secure dominating set of `triangleTwoLeavesGraph` (moving `0`
to leaf `3` exposes leaf `4`). -/
theorem not_isSecureDominatingSet_triangle_triangleTwoLeavesGraph :
    ¬ triangleTwoLeavesGraph.IsGuardSecureDominatingSet
      (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
  decide

private lemma not_adjacentDominatingSets_triangle_triangleTwoLeavesGraph (T : Set (Fin 5)) :
    ¬ triangleTwoLeavesGraph.AdjacentDominatingSets
      (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) T := by
  intro hadj
  obtain ⟨A, rfl, _⟩ := exists_finset_card_eq_of_reflTransGen_adjacentDominatingSets
    (Relation.ReflTransGen.single hadj)
  have hdomA : triangleTwoLeavesGraph.IsDominatingSet (A : Set (Fin 5)) :=
    hadj.isDominatingSet_right
  obtain ⟨u, _, v, hv, hadjuv, rfl⟩ :=
    (triangleTwoLeavesGraph.adjacentSets_coe_iff {0, 1, 2} A).mp hadj.adjacentSets
  revert hv hadjuv hdomA
  fin_cases u <;> fin_cases v <;> decide

/-- `triangleTwoLeavesGraph` has autonomous domination number `3`, refuting the converse of the
uniform secure-domination bound since `{0, 1, 2}` dominates at cardinality `3` without being secure
dominating. -/
theorem autonomousDominationNumber_triangleTwoLeavesGraph :
    autonomousDominationNumber triangleTwoLeavesGraph = 3 := by
  refine le_antisymm ?_ ?_
  · let ℱ : Set (Set (Fin 5)) := {T | triangleTwoLeavesGraph.IsDominatingSet T ∧
      ∃ S : Finset (Fin 5), (S : Set (Fin 5)) = T ∧ S.card = 3 ∧ S ≠ {0, 1, 2}}
    have hsec_all : ∀ S : Finset (Fin 5), S.card = 3 → S ≠ {0, 1, 2} →
        triangleTwoLeavesGraph.IsDominatingSet (S : Set (Fin 5)) →
        triangleTwoLeavesGraph.IsGuardSecureDominatingSet (S : Set (Fin 5)) := by decide
    have hclosed : ∀ S : Finset (Fin 5), S.card = 3 → S ≠ {0, 1, 2} → ∀ T',
        triangleTwoLeavesGraph.AdjacentDominatingSets (S : Set (Fin 5)) T' → T' ∈ ℱ := by
      intro S hSc _ T' hadj
      obtain ⟨A, rfl, hAc⟩ := exists_finset_card_eq_of_reflTransGen_adjacentDominatingSets
        (Relation.ReflTransGen.single hadj)
      refine ⟨hadj.isDominatingSet_right, A, rfl, hAc.trans hSc, fun hA ↦ ?_⟩
      subst hA
      exact not_adjacentDominatingSets_triangle_triangleTwoLeavesGraph (S : Set (Fin 5)) hadj.symm
    have h013_dom : triangleTwoLeavesGraph.IsDominatingSet
        (({0, 1, 3} : Finset (Fin 5)) : Set (Fin 5)) := by decide
    have hℱ : IsAutonomousDominatingFamily triangleTwoLeavesGraph ℱ := by
      refine (isAutonomousDominatingFamily_iff triangleTwoLeavesGraph ℱ).mpr
        ⟨⟨(({0, 1, 3} : Finset (Fin 5)) : Set (Fin 5)), h013_dom, {0, 1, 3}, rfl,
          by decide, by decide⟩, fun _ hT ↦ hT.1, ?_, ?_⟩
      · rintro _ ⟨hdom, S, rfl, hSc, hSne⟩ v hv
        obtain ⟨_, hstep⟩ :=
          (triangleTwoLeavesGraph.isGuardSecureDominatingSet_iff (S : Set (Fin 5))).mp
            (hsec_all S hSc hSne hdom)
        obtain ⟨T', hadj, hvT'⟩ := hstep v hv
        exact ⟨T', hclosed S hSc hSne T' hadj, hadj, hvT'⟩
      · rintro _ ⟨_, S, rfl, hSc, hSne⟩ T' hadj
        exact hclosed S hSc hSne T' hadj
    exact (autonomousDominationNumber_le_of_isAutonomousDominatingSet
      (S := {0, 1, 3})
      ((isAutonomousDominatingSet_iff triangleTwoLeavesGraph _).mpr
        ⟨ℱ, hℱ, h013_dom, {0, 1, 3}, rfl, by decide, by decide⟩)).trans_eq
      (by decide)
  · have hI : triangleTwoLeavesGraph.IsIndepSet (({1, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro u hu v hv hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        revert hne <;> decide
    simpa using card_le_autonomousDominationNumber_of_isIndepSet hI

/-! ### 3. Six-Vertex Master-Planner Graph and Complement-Chromatic Separation -/

/-- The $6$-vertex master-planner example graph on `Fin 6`, where `0` and `1` are universal
vertices and `2` is additionally adjacent to `3` (while `4` and `5` have degree `2`). -/
def plannerExampleGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧
    (u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1 ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem plannerExampleGraph_adj (u v : Fin 6) :
    plannerExampleGraph.Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1 ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) := by
  rfl

/-- Decidable adjacency relation on `plannerExampleGraph`. -/
local instance instDecidableRelPlannerExampleGraphAdj : DecidableRel plannerExampleGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (plannerExampleGraph_adj u v)

/-- The complement of `plannerExampleGraph` is $3$-colorable (with color classes `{0, 4}`, `{1, 5}`,
and `{2, 3}`). -/
theorem colorable_compl_plannerExampleGraph : plannerExampleGraphᶜ.Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk ![0, 1, 2, 2, 0, 1] ?_⟩
  intro u v hadj
  have h := (plannerExampleGraph.compl_adj u v).mp hadj
  revert h
  fin_cases u <;> fin_cases v <;> decide

private lemma isIndepSet_245_plannerExampleGraph :
    plannerExampleGraph.IsIndepSet (({2, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
  intro u hu v hv hne
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    revert hne <;> decide

/-- `plannerExampleGraph` has eternal domination number `3`. -/
theorem eternalDominationNumber_plannerExampleGraph :
    plannerExampleGraph.eternalDominationNumber = 3 :=
  le_antisymm
    (plannerExampleGraph.eternalDominationNumber_le_of_colorable_compl
      colorable_compl_plannerExampleGraph)
    (by simpa using isIndepSet_245_plannerExampleGraph.card_le_eternalDominationNumber)

/-- `{0, 1, 2}` is an eternal dominating set of `plannerExampleGraph` (guarded by the clique
transversals of `{0, 4}`, `{1, 5}`, and `{2, 3}`). -/
theorem isSetEternalDominatingSet_plannerExampleGraph :
    plannerExampleGraph.IsSetEternalDominatingSet (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
  let C : Fin 3 → Finset (Fin 6) := ![{0, 4}, {1, 5}, {2, 3}]
  let ℱ : Set (Set (Fin 6)) := {T | ∃ S : Finset (Fin 6), (S : Set (Fin 6)) = T ∧ S.card = 3 ∧
    ∀ i : Fin 3, (S ∩ C i).Nonempty}
  have hdom : ∀ S : Finset (Fin 6), (∀ i : Fin 3, (S ∩ C i).Nonempty) →
      plannerExampleGraph.IsDominatingSet (S : Set (Fin 6)) := by
    intro S hS
    refine (plannerExampleGraph.isDominatingSet_iff (S : Set (Fin 6))).mpr fun x hxS ↦ ?_
    have h0 := hS 0; have h1 := hS 1; have h2 := hS 2
    obtain ⟨a, ha⟩ := h0; obtain ⟨b, hb⟩ := h1; obtain ⟨c, hc⟩ := h2
    simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha hb hc
    obtain ⟨haS, haC⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbS, hbC⟩ := Finset.mem_inter.mp hb
    obtain ⟨hcS, hcC⟩ := Finset.mem_inter.mp hc
    fin_cases x
    · exact ⟨a, haS, by revert haC hxS; fin_cases a <;> simp_all⟩
    · exact ⟨b, hbS, by revert hbC hxS; fin_cases b <;> simp_all⟩
    · exact ⟨c, hcS, by revert hcC hxS; fin_cases c <;> simp_all⟩
    · exact ⟨c, hcS, by revert hcC hxS; fin_cases c <;> simp_all⟩
    · exact ⟨a, haS, by revert haC hxS; fin_cases a <;> simp_all⟩
    · exact ⟨b, hbS, by revert hbC hxS; fin_cases b <;> simp_all⟩
  have hℱ : plannerExampleGraph.IsSetEternalDominatingFamily ℱ := by
    refine (plannerExampleGraph.isSetEternalDominatingFamily_iff ℱ).mpr
      ⟨⟨(({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)), {0, 1, 2}, rfl, by decide, by decide⟩,
        by rintro _ ⟨S, rfl, _, hS⟩; exact hdom S hS, ?_⟩
    rintro _ ⟨S, rfl, hSc, hS⟩ v hv
    have hv' : v ∉ S := hv
    let idx : Fin 6 → Fin 3 := ![0, 1, 2, 2, 0, 1]
    obtain ⟨u, huI⟩ := hS (idx v)
    obtain ⟨huS, huC⟩ := Finset.mem_inter.mp huI
    let S' : Finset (Fin 6) := insert v (S.erase u)
    have huv_ne : u ≠ v := fun h ↦ hv' (h ▸ huS)
    have hadjuv : plannerExampleGraph.Adj u v := by
      revert huC huv_ne
      fin_cases v <;> fin_cases u <;> decide
    have hS'_inter : ∀ i : Fin 3, (S' ∩ C i).Nonempty := fun i ↦ by
      by_cases hi : i = idx v
      · subst hi
        refine ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v _, ?_⟩⟩
        fin_cases v <;> decide
      · obtain ⟨w, hwI⟩ := hS i
        obtain ⟨hwS, hwC⟩ := Finset.mem_inter.mp hwI
        have hwu : w ≠ u := fun h ↦ by
          subst h
          revert hwC huC hi
          fin_cases i <;> fin_cases v <;> fin_cases w <;> decide
        exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, hwS⟩), hwC⟩⟩
    have hv_er : v ∉ S.erase u := fun hm ↦ hv' (Finset.mem_of_mem_erase hm)
    have hS'_card : S'.card = 3 := by
      rw [Finset.card_insert_of_notMem hv_er, Finset.card_erase_of_mem huS,
        Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨u, huS⟩), hSc]
    have hadjS : plannerExampleGraph.AdjacentSets (S : Set (Fin 6)) (S' : Set (Fin 6)) :=
      (plannerExampleGraph.adjacentSets_coe_iff S S').mpr ⟨u, huS, v, hv', hadjuv, rfl⟩
    exact ⟨(S' : Set (Fin 6)), ⟨S', rfl, hS'_card, hS'_inter⟩,
      (plannerExampleGraph.adjacentDominatingSets_iff _ _).mpr
        ⟨hdom S hS, hdom S' hS'_inter, hadjS⟩,
      Finset.mem_coe.mpr (Finset.mem_insert_self v _)⟩
  exact (plannerExampleGraph.isSetEternalDominatingSet_iff _).mpr
    ⟨ℱ, hℱ, {0, 1, 2}, rfl, by decide, by decide⟩

/-- `{0, 1, 2}` is a canonical eternal dominating finset of `plannerExampleGraph`. -/
theorem isEternalDominatingSet_plannerExampleGraph :
    plannerExampleGraph.IsEternalDominatingSet {0, 1, 2} :=
  (plannerExampleGraph.isSetEternalDominatingSet_coe_iff_isEternalDominatingSet {0, 1, 2}).mp
    isSetEternalDominatingSet_plannerExampleGraph

/-- `{0, 1, 2}` is a secure dominating set of `plannerExampleGraph`. -/
theorem isSecureDominatingSet_plannerExampleGraph :
    plannerExampleGraph.IsGuardSecureDominatingSet (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) :=
  isSetEternalDominatingSet_plannerExampleGraph.isGuardSecureDominatingSet

private lemma adjDom_step_planner {A B : Finset (Fin 6)} {u v : Fin 6}
    (hdomA : plannerExampleGraph.IsDominatingSet (A : Set (Fin 6)))
    (hdomB : plannerExampleGraph.IsDominatingSet (B : Set (Fin 6)))
    (hu : u ∈ A) (hv : v ∉ A) (hadj : plannerExampleGraph.Adj u v)
    (heq : B = insert v (A.erase u)) :
    plannerExampleGraph.AdjacentDominatingSets (A : Set (Fin 6)) (B : Set (Fin 6)) :=
  (plannerExampleGraph.adjacentDominatingSets_iff _ _).mpr
    ⟨hdomA, hdomB, (plannerExampleGraph.adjacentSets_coe_iff A B).mpr ⟨u, hu, v, hv, hadj, heq⟩⟩

/-- `{0, 1, 2}` is **not** an autonomous dominating set of `plannerExampleGraph` (the legal guard
move `0 → 3` reaches `{1, 2, 3}`, which is not secure dominating against an attack at `4`). -/
theorem not_isAutonomousDominatingSet_plannerExampleGraph :
    ¬ IsAutonomousDominatingSet plannerExampleGraph
      (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
  intro haut
  obtain ⟨_, hsec⟩ := isAutonomousDominatingSet_iff_forall_reflTransGen_isSecure.mp haut
  have hadj : plannerExampleGraph.AdjacentDominatingSets
      (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))
      (({1, 2, 3} : Finset (Fin 6)) : Set (Fin 6)) :=
    adjDom_step_planner (by decide) (by decide) (u := 0) (v := 3)
      (by decide) (by decide) (by decide) (by decide)
  have hnsec : ¬ plannerExampleGraph.IsGuardSecureDominatingSet
      (({1, 2, 3} : Finset (Fin 6)) : Set (Fin 6)) := by decide
  exact hnsec (hsec _ (Relation.ReflTransGen.single hadj))

/-- `plannerExampleGraph` has autonomous domination number `4`, strictly exceeding the chromatic
number `3` of its complement and its eternal domination number `3`. -/
theorem autonomousDominationNumber_plannerExampleGraph :
    autonomousDominationNumber plannerExampleGraph = 4 := by
  refine le_antisymm ?_ ?_
  · have hmin : 2 ≤ plannerExampleGraph.minDegree :=
      plannerExampleGraph.le_minDegree_of_forall_le_degree 2 fun v ↦ by fin_cases v <;> decide
    have hle := autonomousDominationNumber_le_card_sub_minDegree plannerExampleGraph
    rw [Fintype.card_fin] at hle; omega
  · rw [Nat.succ_le_iff, lt_autonomousDominationNumber_iff]
    intro S hSc hS
    have hge3 : 3 ≤ S.card := by
      have h := eternalDominationNumber_le_autonomousDominationNumber plannerExampleGraph
      rw [eternalDominationNumber_plannerExampleGraph] at h
      exact h.trans (autonomousDominationNumber_le_of_isAutonomousDominatingSet hS)
    have hcard3 : S.card = 3 := by omega
    obtain ⟨S', hrel, hsub, hS'c⟩ :=
      hS.exists_reflTransGen_superset_of_isIndepSet isIndepSet_245_plannerExampleGraph
    have hS'_eq : S' = {2, 4, 5} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hS'c, hcard3]; decide)).symm
    subst hS'_eq
    have haut_245 := hS.of_reflTransGen hrel
    have hstep1 : plannerExampleGraph.AdjacentDominatingSets
        (({2, 4, 5} : Finset (Fin 6)) : Set (Fin 6))
        (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) :=
      adjDom_step_planner (by decide) (by decide) (u := 5) (v := 0)
        (by decide) (by decide) (by decide) (by decide)
    have hstep2 : plannerExampleGraph.AdjacentDominatingSets
        (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6))
        (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) :=
      adjDom_step_planner (by decide) (by decide) (u := 4) (v := 1)
        (by decide) (by decide) (by decide) (by decide)
    exact not_isAutonomousDominatingSet_plannerExampleGraph
      ((haut_245.of_reflTransGen (Relation.ReflTransGen.single hstep1)).of_reflTransGen
        (Relation.ReflTransGen.single hstep2))

end Papers.arxiv_2109_06779
