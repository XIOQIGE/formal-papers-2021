module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ulrickson, "Autonomous Domination",
   arXiv:2109.06779 (v1), https://arxiv.org/abs/2109.06779. Original paper copyright (c) 2021
   Peter Ulrickson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2109_06779.PathsAndCycles

/-!
# Section 6 Counterexamples: Edge Addition and Excess Guards

Formalizes all edge-addition non-monotonicity and non-super-hereditarity counterexamples from
Section 6 (``, `autonomousDomination.tex:401-469`) of Peter Ulrickson,
"Autonomous Domination" (`arXiv:2109.06779v1`), under standard Lean axioms.

## Main declarations

- **Edge addition decreasing $\gamma_{\mathrm{aut}}$**: `pathGraph_three_le_top`,
  `autonomousDominationNumber_top_lt_pathGraph_three`.
- **Two-prism diagonal edge-addition counterexample (``)**: `houseLeftGraph`,
  `houseLeftGraph_adj`, `houseRightGraph`, `houseRightGraph_adj`,
  `houseLeftGraph_lt_houseRightGraph`, `autonomousDominationNumber_houseLeftGraph`,
  `autonomousDominationNumber_houseRightGraph`,
  `autonomousDominationNumber_houseLeftGraph_lt_houseRightGraph`.
- **Disjoint union $C_5 \oplus K_3$ and bridged counterexample**:
  `autonomousDominationNumber_cycleGraph_five_sum_top`, `bridgedCycleFiveTriangleGraph`,
  `bridgedCycleFiveTriangleGraph_adj`, `cycleGraph_five_sum_top_lt_bridgedCycleFiveTriangleGraph`,
  `autonomousDominationNumber_bridgedCycleFiveTriangleGraph`,
  `autonomousDominationNumber_cycleGraph_five_sum_top_lt_bridged`.
- **Excess guards and non-super-hereditarity (``)**:
  `houseWithConnectionGraph`, `houseWithConnectionGraph_adj`,
  `dominationNumber_houseWithConnectionGraph`,
  `eternalDominationNumber_houseWithConnectionGraph`,
  `autonomousDominationNumber_houseWithConnectionGraph`,
  `not_isAutonomousDominatingSet_card_three_houseWithConnectionGraph`,
  `exists_isAutonomousDominatingSet_not_superHereditary`.

## Source correspondence

- Section 6.1 ($P_3$ vs $K_3$, `autonomousDomination.tex:410`):
  `pathGraph_three_le_top`, `autonomousDominationNumber_top_lt_pathGraph_three` (using
  `autonomousDominationNumber_pathGraph_three` from `PathsAndCycles`).
- Section 6.1 (``, `autonomousDomination.tex:414-435`):
  `houseLeftGraph`, `houseRightGraph`, `houseLeftGraph_lt_houseRightGraph`,
  `autonomousDominationNumber_houseLeftGraph`, `autonomousDominationNumber_houseRightGraph`,
  `autonomousDominationNumber_houseLeftGraph_lt_houseRightGraph`.
- Section 6.1 ($C_5 \oplus K_3$ vs bridged union, `autonomousDomination.tex:437`):
  `autonomousDominationNumber_cycleGraph_five_sum_top` (using
  `autonomousDominationNumber_cycleGraph_five` from `PathsAndCycles`),
  `bridgedCycleFiveTriangleGraph`, `cycleGraph_five_sum_top_lt_bridgedCycleFiveTriangleGraph`,
  `autonomousDominationNumber_bridgedCycleFiveTriangleGraph`,
  `autonomousDominationNumber_cycleGraph_five_sum_top_lt_bridged`.
- Section 6.2 (``, `autonomousDomination.tex:440-469`):
  `houseWithConnectionGraph`, `dominationNumber_houseWithConnectionGraph`,
  `eternalDominationNumber_houseWithConnectionGraph`,
  `autonomousDominationNumber_houseWithConnectionGraph`,
  `not_isAutonomousDominatingSet_card_three_houseWithConnectionGraph`,
  `exists_isAutonomousDominatingSet_not_superHereditary`.

## Formalization Notes

In Section 6.1 (`autonomousDomination.tex:437`), the prose asserts that the disjoint union
$C_5 \amalg K_3$ has autonomous domination number $5$ by disjoint-union additivity. Since
$\gamma_{\mathrm{aut}}(C_5) = 3$ and $\gamma_{\mathrm{aut}}(K_3) = 1$, additivity yields
$\gamma_{\mathrm{aut}}(C_5 \oplus K_3) = 3 + 1 = 4 \ne 5$
(`autonomousDominationNumber_cycleGraph_five_sum_top`). Adding the bridge edge raises
$\gamma_{\mathrm{aut}}$ from $4$ to $6$, so the edge-addition counterexample remains valid.
-/

public section

namespace Papers.arxiv_2109_06779

open SimpleGraph Function

private lemma of_adjDom_step {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (haut : IsAutonomousDominatingSet G (A : Set V)) {u v : V}
    (hdomA : G.IsDominatingSet (A : Set V)) (hdomB : G.IsDominatingSet (B : Set V))
    (hu : u ∈ A) (hv : v ∉ A) (hadj : G.Adj u v) (heq : B = insert v (A.erase u)) :
    IsAutonomousDominatingSet G (B : Set V) :=
  haut.of_reflTransGen (Relation.ReflTransGen.single
    ((G.adjacentDominatingSets_iff _ _).mpr
      ⟨hdomA, hdomB, (G.adjacentSets_coe_iff A B).mpr ⟨u, hu, v, hv, hadj, heq⟩⟩))

/-! ### 1. Edge Addition Decreasing Autonomous Domination ($P_3 \le K_3$) -/

section PathThreeToTop

/-- The $3$-vertex path $P_3$ is a spanning subgraph of the complete graph $K_3$. -/
theorem pathGraph_three_le_top : pathGraph 3 ≤ (⊤ : SimpleGraph (Fin 3)) :=
  le_top

/-- Adding the missing edge `{0, 2}` to $P_3$ to form $K_3$ strictly decreases the autonomous
domination number from `2` to `1`. -/
theorem autonomousDominationNumber_top_lt_pathGraph_three :
    autonomousDominationNumber (⊤ : SimpleGraph (Fin 3)) <
      autonomousDominationNumber (pathGraph 3) := by
  rw [autonomousDominationNumber_top, autonomousDominationNumber_pathGraph_three]; omega

end PathThreeToTop

/-! ### 2. Edge Addition Increasing Autonomous Domination: Two-Prism Graph Pair -/

section HousePair

/-- The $6$-vertex triangular prism separating into a lower $K_3$ (`Sum.inl`) and an upper $K_3$
(`Sum.inr`) joined by a vertical matching `.inl i -- .inr i`. -/
def houseLeftGraph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj x y := match x, y with
    | .inl i, .inl j => i ≠ j
    | .inr i, .inr j => i ≠ j
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
  symm := ⟨fun x y h ↦ match x, y with
    | .inl _, .inl _ => h.symm | .inr _, .inr _ => h.symm
    | .inl _, .inr _ => h.symm | .inr _, .inl _ => h.symm⟩
  loopless := ⟨fun x h ↦ match x with | .inl _ => h rfl | .inr _ => h rfl⟩

@[simp, grind =]
theorem houseLeftGraph_adj (x y : Fin 3 ⊕ Fin 3) :
    houseLeftGraph.Adj x y ↔ match x, y with
      | .inl i, .inl j => i ≠ j
      | .inr i, .inr j => i ≠ j
      | .inl i, .inr j => i = j
      | .inr i, .inl j => i = j := by
  rfl

/-- Decidable adjacency relation for `houseLeftGraph`. -/
local instance instDecidableRelHouseLeftGraphAdj : DecidableRel houseLeftGraph.Adj
  | .inl i, .inl j => decidable_of_iff' (i ≠ j) (houseLeftGraph_adj _ _)
  | .inr i, .inr j => decidable_of_iff' (i ≠ j) (houseLeftGraph_adj _ _)
  | .inl i, .inr j => decidable_of_iff' (i = j) (houseLeftGraph_adj _ _)
  | .inr i, .inl j => decidable_of_iff' (i = j) (houseLeftGraph_adj _ _)

/-- The graph obtained from `houseLeftGraph` by adding the single diagonal edge between the
upper-left vertex `.inr 0` and the lower-right vertex `.inl 2`. -/
def houseRightGraph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj x y := houseLeftGraph.Adj x y ∨ (x = .inr 0 ∧ y = .inl 2) ∨ (x = .inl 2 ∧ y = .inr 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
    fun h2 ↦ Or.inr (h2.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩))⟩
  loopless := ⟨fun x h ↦ h.elim (houseLeftGraph.loopless.irrefl x)
    fun h2 ↦ h2.elim (fun ⟨hx, hy⟩ ↦ by cases hx.symm.trans hy)
      (fun ⟨hx, hy⟩ ↦ by cases hx.symm.trans hy)⟩

@[simp, grind =]
theorem houseRightGraph_adj (x y : Fin 3 ⊕ Fin 3) :
    houseRightGraph.Adj x y ↔
      houseLeftGraph.Adj x y ∨ (x = .inr 0 ∧ y = .inl 2) ∨ (x = .inl 2 ∧ y = .inr 0) := by
  rfl

/-- Decidable adjacency relation for `houseRightGraph`. -/
local instance instDecidableRelHouseRightGraphAdj : DecidableRel houseRightGraph.Adj :=
  fun x y ↦ decidable_of_iff' _ (houseRightGraph_adj x y)

/-- `houseLeftGraph` is a proper spanning subgraph of `houseRightGraph`. -/
theorem houseLeftGraph_lt_houseRightGraph : houseLeftGraph < houseRightGraph :=
  lt_of_le_of_ne (fun _ _ h ↦ Or.inl h) fun heq ↦
    absurd (show houseLeftGraph.Adj (.inr 0) (.inl 2) by rw [heq]; simp) (by decide)

/-- The triangular prism `houseLeftGraph` has autonomous domination number `2`. -/
theorem autonomousDominationNumber_houseLeftGraph :
    autonomousDominationNumber houseLeftGraph = 2 := by
  let S : Bool → Set (Fin 3 ⊕ Fin 3) := fun b ↦ if b then Set.range Sum.inl else Set.range Sum.inr
  have hdisj : Pairwise (Disjoint on S) := fun a b hab ↦ by
    cases a <;> cases b <;> first | exact absurd rfl hab |
      (refine Set.disjoint_left.mpr ?_; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; cases hj)
  have hcov : (⋃ b, S b) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    rcases x with i | i
    · exact Set.mem_iUnion.mpr ⟨true, ⟨i, rfl⟩⟩
    · exact Set.mem_iUnion.mpr ⟨false, ⟨i, rfl⟩⟩
  have hclique : ∀ b, houseLeftGraph.IsClique (S b) := fun b u hu v hv hne ↦ by
    cases b <;> simp only [S, Bool.false_eq_true, ↓reduceIte, Set.mem_range] at hu hv <;>
      obtain ⟨i, rfl⟩ := hu <;> obtain ⟨j, rfl⟩ := hv <;> simpa using fun h ↦ hne (congrArg _ h)
  have hsize : ∀ b, Fintype.card Bool < (S b).ncard := fun b ↦ by
    have hnc : (S b).ncard = 3 := by
      cases b <;> simp only [S, Bool.false_eq_true, ↓reduceIte, ← Set.image_univ]
      · rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_fin]
      · rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, Nat.card_fin]
    rw [hnc, Fintype.card_bool]; omega
  have hbarrier : ∀ a b, a ≠ b → ∀ u ∈ S a, (houseLeftGraph.neighborSet u ∩ S b).Subsingleton := by
    intro a b hab u hu x hx y hy
    cases a <;> cases b <;> first | exact absurd rfl hab |
      (obtain ⟨i, rfl⟩ := hu; obtain ⟨hxadj, j, rfl⟩ := hx; obtain ⟨hyadj, k, rfl⟩ := hy
       have hij : i = j := by simpa using hxadj
       have hik : i = k := by simpa using hyadj
       rw [← hij, ← hik])
  simpa using autonomousDominationNumber_eq_of_clique_partition hdisj hcov hclique hsize hbarrier

/-- Adding the single diagonal edge `.inr 0 -- .inl 2` increases the autonomous domination
number from `2` to `3`. -/
theorem autonomousDominationNumber_houseRightGraph :
    autonomousDominationNumber houseRightGraph = 3 := by
  refine le_antisymm ?_ ?_
  · have hmin : 3 ≤ houseRightGraph.minDegree :=
      houseRightGraph.le_minDegree_of_forall_le_degree 3 fun v ↦ by
        rcases v with i | i <;> fin_cases i <;> decide
    have hle := autonomousDominationNumber_le_card_sub_minDegree houseRightGraph
    rw [Fintype.card_sum, Fintype.card_fin] at hle; omega
  · rw [le_autonomousDominationNumber_iff]
    intro S hSc hS
    have hI : houseRightGraph.IsIndepSet
        (({.inr 0, .inl 1} : Finset (Fin 3 ⊕ Fin 3)) : Set (Fin 3 ⊕ Fin 3)) := by
      intro u hu v hv hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert hne <;> decide
    obtain ⟨S', hrel, hsub, _⟩ := hS.exists_reflTransGen_superset_of_isIndepSet hI
    have hcard_I : ({.inr 0, .inl 1} : Finset (Fin 3 ⊕ Fin 3)).card = 2 := by decide
    have hS'_eq : S' = {.inr 0, .inl 1} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    subst hS'_eq
    have haut1 := of_adjDom_step (B := {.inr 0, .inr 1}) (hS.of_reflTransGen hrel)
      (by decide) (by decide) (u := .inl 1) (v := .inr 1)
      (by decide) (by decide) (by decide) (by decide)
    exact (by decide : ¬ houseRightGraph.IsGuardSecureDominatingSet
      (({.inr 0, .inr 1} : Finset (Fin 3 ⊕ Fin 3)) : Set _)) haut1.isSecureDominatingSet

/-- Strict increase in autonomous domination number under adding the diagonal edge to the
triangular prism. -/
theorem autonomousDominationNumber_houseLeftGraph_lt_houseRightGraph :
    autonomousDominationNumber houseLeftGraph < autonomousDominationNumber houseRightGraph := by
  rw [autonomousDominationNumber_houseLeftGraph, autonomousDominationNumber_houseRightGraph]; omega

end HousePair

/-! ### 3. Disjoint Union $C_5 \oplus K_3$ and Bridged Graph Counterexample -/

section CycleTriangleBridge

/-- The disjoint union $C_5 \oplus K_3$ has autonomous domination number `4` (correcting the
arithmetic slip `5` in the source prose). -/
theorem autonomousDominationNumber_cycleGraph_five_sum_top :
    autonomousDominationNumber (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 3))) = 4 := by
  rw [autonomousDominationNumber_sum, autonomousDominationNumber_cycleGraph_five,
    autonomousDominationNumber_top]

/-- The graph obtained from $C_5 \oplus K_3$ by adding the single bridge edge `.inl 0 -- .inr 0`.
-/
def bridgedCycleFiveTriangleGraph : SimpleGraph (Fin 5 ⊕ Fin 3) where
  Adj x y := (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 3))).Adj x y ∨
    (x = .inl 0 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
    fun h2 ↦ Or.inr (h2.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩))⟩
  loopless := ⟨fun x h ↦ h.elim ((cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 3))).loopless.irrefl x)
    fun h2 ↦ h2.elim (fun ⟨hx, hy⟩ ↦ by cases hx.symm.trans hy)
      (fun ⟨hx, hy⟩ ↦ by cases hx.symm.trans hy)⟩

@[simp, grind =]
theorem bridgedCycleFiveTriangleGraph_adj (x y : Fin 5 ⊕ Fin 3) :
    bridgedCycleFiveTriangleGraph.Adj x y ↔
      (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 3))).Adj x y ∨
        (x = .inl 0 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 0) := by rfl

/-- Decidable adjacency relation for `bridgedCycleFiveTriangleGraph`. -/
local instance instDecidableRelBridgedCycleFiveTriangleGraphAdj :
    DecidableRel bridgedCycleFiveTriangleGraph.Adj :=
  fun x y ↦ decidable_of_iff' _ (bridgedCycleFiveTriangleGraph_adj x y)

/-- $C_5 \oplus K_3$ is a proper spanning subgraph of `bridgedCycleFiveTriangleGraph`. -/
theorem cycleGraph_five_sum_top_lt_bridgedCycleFiveTriangleGraph :
    (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 3))) < bridgedCycleFiveTriangleGraph :=
  lt_of_le_of_ne (fun _ _ h ↦ Or.inl h) fun heq ↦ by
    have hadj : (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 3))).Adj (.inl 0) (.inr 0) := by
      rw [heq]; simp
    simp at hadj

private abbrev V₅₃ := Fin 5 ⊕ Fin 3

private lemma isIndepSet_bridge_I :
    bridgedCycleFiveTriangleGraph.IsIndepSet
      (({.inl 1, .inl 3, .inr 1} : Finset V₅₃) : Set V₅₃) := by
  intro u hu v hv hne
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> revert hne <;> decide

private lemma isDominatingSet_bridge_I :
    bridgedCycleFiveTriangleGraph.IsDominatingSet
      (({.inl 1, .inl 3, .inr 1} : Finset V₅₃) : Set V₅₃) := by decide

private lemma step_bridge_I {S T : Finset V₅₃}
    (haut : IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph (S : Set V₅₃))
    (hIS : ({.inl 1, .inl 3, .inr 1} : Finset V₅₃) ⊆ S) {u v : V₅₃} (huS : u ∈ S)
    (huI : u ∉ ({.inl 1, .inl 3, .inr 1} : Finset V₅₃)) (hvS : v ∉ S)
    (hadj : bridgedCycleFiveTriangleGraph.Adj u v) (heq : T = insert v (S.erase u)) :
    IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph (T : Set V₅₃) := by
  have hIS' : ({.inl 1, .inl 3, .inr 1} : Finset V₅₃) ⊆ T := heq ▸ fun x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hxu ↦ huI (hxu ▸ hx), hIS hx⟩)
  exact of_adjDom_step haut (isDominatingSet_bridge_I.mono (Finset.coe_subset.mpr hIS))
    (isDominatingSet_bridge_I.mono (Finset.coe_subset.mpr hIS')) huS hvS hadj heq

private lemma clear_inl2_bridge {S₁ : Finset V₅₃}
    (haut₁ : IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph (S₁ : Set V₅₃))
    (hIS₁ : ({.inl 1, .inl 3, .inr 1} : Finset V₅₃) ⊆ S₁) (ha hb hc : V₅₃)
    (hdom_b : bridgedCycleFiveTriangleGraph.IsDominatingSet
      (({hb, hc, .inr 1} : Finset V₅₃) : Set V₅₃))
    (hIeq : ({.inl 1, .inl 3, .inr 1} : Finset V₅₃) = {ha, hc, .inr 1})
    (ha_ne_c : ha ≠ hc) (ha_ne_R1 : ha ≠ .inr 1) (ha_ne_2 : ha ≠ .inl 2) (hc_ne_2 : hc ≠ .inl 2)
    (hbS₁ : hb ∉ S₁) (hadj_ab : bridgedCycleFiveTriangleGraph.Adj ha hb)
    (hadj_2a : bridgedCycleFiveTriangleGraph.Adj (.inl 2) ha) (h2 : .inl 2 ∈ S₁) :
    ∃ S₂ : Finset V₅₃,
      IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph (S₂ : Set V₅₃) ∧
        ({.inl 1, .inl 3, .inr 1} : Finset V₅₃) ⊆ S₂ ∧ .inl 2 ∉ S₂ ∧ S₂.card = S₁.card := by
  let S₁' : Finset V₅₃ := insert hb (S₁.erase ha)
  let S₂ : Finset V₅₃ := insert ha (S₁'.erase (.inl 2))
  have haS₁ : ha ∈ S₁ := hIS₁ (hIeq ▸ Finset.mem_insert_self _ _)
  have hcS₁' : hc ∈ S₁' := Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨ha_ne_c.symm, hIS₁ (hIeq ▸ by simp)⟩)
  have hR1S₁' : .inr 1 ∈ S₁' := Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨ha_ne_R1.symm, hIS₁ (by decide)⟩)
  have hdom₁' : bridgedCycleFiveTriangleGraph.IsDominatingSet (S₁' : Set V₅₃) :=
    hdom_b.mono (Finset.coe_subset.mpr fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> first | exact Finset.mem_insert_self _ _ | assumption)
  have hIS₂ : ({.inl 1, .inl 3, .inr 1} : Finset V₅₃) ⊆ S₂ := fun x hx ↦ by
    rw [hIeq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hc_ne_2, hcS₁'⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by decide, hR1S₁'⟩)
  have h2S₁' : .inl 2 ∈ S₁' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha_ne_2.symm, h2⟩)
  have haS₁' : ha ∉ S₁' := fun hm ↦ (Finset.mem_insert.mp hm).elim
    (fun h ↦ hbS₁ (h ▸ haS₁)) fun hm' ↦ (Finset.mem_erase.mp hm').1 rfl
  have hS₁pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨ha, haS₁⟩
  have haut₁' := of_adjDom_step haut₁ haut₁.isDominatingSet hdom₁' haS₁ hbS₁ hadj_ab rfl
  refine ⟨S₂, of_adjDom_step haut₁' hdom₁'
    (isDominatingSet_bridge_I.mono (Finset.coe_subset.mpr hIS₂)) h2S₁' haS₁' hadj_2a rfl,
    hIS₂, by simp [S₂, ha_ne_2.symm], ?_⟩
  rw [Finset.card_insert_of_notMem fun hm ↦ haS₁' (Finset.mem_of_mem_erase hm),
    Finset.card_erase_of_mem h2S₁',
    Finset.card_insert_of_notMem fun hm ↦ hbS₁ (Finset.mem_of_mem_erase hm),
    Finset.card_erase_of_mem haS₁]; omega

private lemma slide_single_pebble_bridge {B S : Finset V₅₃}
    (haut : IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph (S : Set V₅₃))
    (hIB : ({.inl 1, .inl 3, .inr 1} : Finset V₅₃) ⊆ B) (hBS : B ⊆ S)
    (hB_sub : B ⊆ {.inl 1, .inl 3, .inr 1, .inr 2}) (h2 : .inl 2 ∉ S)
    (hcard : S.card = B.card + 1) :
    IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph
      ((insert (.inr 0) B : Finset V₅₃) : Set V₅₃) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hBS, hcard]; omega)
  obtain ⟨hxS, hxB⟩ := Finset.mem_sdiff.mp hx
  have hS_eq : S = insert x B := (Finset.eq_of_subset_of_card_le
    (fun z hz ↦ (Finset.mem_insert.mp hz).elim (· ▸ hxS) (hBS ·))
    (by rw [Finset.card_insert_of_notMem hxB, hcard])).symm
  subst hS_eq
  have hIS : ∀ z, ({.inl 1, .inl 3, .inr 1} : Finset V₅₃) ⊆ insert z B := fun _ ↦
    hIB.trans (Finset.subset_insert _ _)
  have h0not : (.inl 0 : V₅₃) ∉ B := fun hm ↦ absurd (hB_sub hm) (by decide)
  have hR0not : (.inr 0 : V₅₃) ∉ B := fun hm ↦ absurd (hB_sub hm) (by decide)
  have htoR0 : ∀ {z : V₅₃}, z ∉ B → bridgedCycleFiveTriangleGraph.Adj z (.inr 0) →
      IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph
        ((insert z B : Finset V₅₃) : Set V₅₃) →
      IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph
        ((insert (.inr 0) B : Finset V₅₃) : Set V₅₃) :=
    fun {z} hzB hadj haut' ↦ step_bridge_I haut' (hIS _) (Finset.mem_insert_self _ _)
      (fun h ↦ hzB (hIB h)) (fun hm ↦ (Finset.mem_insert.mp hm).elim
        (fun h ↦ bridgedCycleFiveTriangleGraph.loopless.irrefl _ (h ▸ hadj)) hR0not)
      hadj (by rw [Finset.erase_insert hzB])
  rcases x with i | j
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact htoR0 h0not (by decide) haut
    · exact absurd (hIB (by decide)) hxB
    · exact absurd (Finset.mem_insert_self _ _) h2
    · exact absurd (hIB (by decide)) hxB
    · have h4not : (.inl 4 : V₅₃) ∉ B := fun hm ↦ absurd (hB_sub hm) (by decide)
      exact htoR0 h0not (by decide) (step_bridge_I (T := insert (.inl 0) B) haut (hIS _)
        (u := .inl 4) (v := .inl 0) (Finset.mem_insert_self _ _) (by decide)
        (fun hm ↦ (Finset.mem_insert.mp hm).elim (by decide) h0not) (by decide)
        (by rw [Finset.erase_insert h4not]))
  · have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl
    · exact haut
    · exact absurd (hIB (by decide)) hxB
    · exact htoR0 hxB (by decide) haut

private lemma slide_two_to_triangle {S : Finset V₅₃}
    (haut : IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph (S : Set V₅₃))
    (hIS : ({.inl 1, .inl 3, .inr 1} : Finset V₅₃) ⊆ S) (h2 : .inl 2 ∉ S) (hc5 : S.card = 5) :
    IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph
      (({.inl 1, .inl 3, .inr 0, .inr 1, .inr 2} : Finset V₅₃) : Set V₅₃) := by
  have hex2 : ∃ S' : Finset V₅₃,
      IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph (S' : Set V₅₃) ∧
        ({.inl 1, .inl 3, .inr 1} : Finset V₅₃) ⊆ S' ∧ .inl 2 ∉ S' ∧ S'.card = 5 ∧ .inr 2 ∈ S' := by
    by_cases h2R : .inr 2 ∈ S
    · exact ⟨S, haut, hIS, h2, hc5, h2R⟩
    · by_cases h0R : .inr 0 ∈ S
      · refine ⟨insert (.inr 2) (S.erase (.inr 0)),
          step_bridge_I haut hIS h0R (by decide) h2R (by decide) rfl, fun x hx ↦
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h ↦ by subst h; exact absurd hx (by decide), hIS hx⟩),
          fun hm ↦ (Finset.mem_insert.mp hm).elim (by decide)
            fun h ↦ h2 (Finset.mem_of_mem_erase h), ?_, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem (fun hm ↦ h2R (Finset.mem_of_mem_erase hm)),
          Finset.card_erase_of_mem h0R, hc5]
      · have hSe : S = {.inl 1, .inl 3, .inr 1, .inl 4, .inl 0} := Finset.eq_of_subset_of_card_le
          (fun x hx ↦ by
            rcases x with i | j <;> [fin_cases i; fin_cases j] <;>
              first | decide | exact absurd hx h2 | exact absurd hx h0R | exact absurd hx h2R)
          (by rw [hc5]; decide)
        have h1 := step_bridge_I (T := {.inl 1, .inl 3, .inr 1, .inl 4, .inr 0}) (hSe ▸ haut)
          (by decide) (u := .inl 0) (v := .inr 0) (by decide) (by decide) (by decide) (by decide)
          (by decide)
        exact ⟨{.inl 1, .inl 3, .inr 1, .inl 4, .inr 2}, step_bridge_I h1 (by decide)
          (u := .inr 0) (v := .inr 2) (by decide) (by decide) (by decide) (by decide) (by decide),
          by decide, by decide, by decide, by decide⟩
  obtain ⟨S', haut', hIS', h2', hc5', hinr2⟩ := hex2
  have hbase : ({.inl 1, .inl 3, .inr 1, .inr 2} : Finset V₅₃) ⊆ S' := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact hIS' (by decide) | exact hinr2
  exact (show insert (.inr 0) ({.inl 1, .inl 3, .inr 1, .inr 2} : Finset V₅₃) =
    {.inl 1, .inl 3, .inr 0, .inr 1, .inr 2} by decide) ▸ slide_single_pebble_bridge haut'
      (by decide) hbase (Finset.Subset.refl _) h2' (by rw [hc5']; decide)

/-- Adding a bridge edge between $C_5$ and $K_3$ yields autonomous domination number `6`. -/
theorem autonomousDominationNumber_bridgedCycleFiveTriangleGraph :
    autonomousDominationNumber bridgedCycleFiveTriangleGraph = 6 := by
  refine le_antisymm ?_ ?_
  · have hmin : 2 ≤ bridgedCycleFiveTriangleGraph.minDegree :=
      bridgedCycleFiveTriangleGraph.le_minDegree_of_forall_le_degree 2 fun v ↦ by
        rcases v with i | i <;> fin_cases i <;> decide
    have hle := autonomousDominationNumber_le_card_sub_minDegree bridgedCycleFiveTriangleGraph
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle; omega
  · rw [le_autonomousDominationNumber_iff]
    intro S hSc hS
    let I : Finset V₅₃ := {.inl 1, .inl 3, .inr 1}
    obtain ⟨S₁, hrel₁, hIS₁, hS₁c⟩ :=
      hS.exists_reflTransGen_superset_of_isIndepSet isIndepSet_bridge_I
    have haut₁ := hS.of_reflTransGen hrel₁
    have hS₂_ex : ∃ S₂ : Finset V₅₃,
        IsAutonomousDominatingSet bridgedCycleFiveTriangleGraph (S₂ : Set V₅₃) ∧
          I ⊆ S₂ ∧ .inl 2 ∉ S₂ ∧ S₂.card = S₁.card := by
      by_cases h2 : .inl 2 ∈ S₁
      · have h04 : .inl 0 ∉ S₁ ∨ .inl 4 ∉ S₁ := by
          by_contra hboth; rw [not_or, not_not, not_not] at hboth
          have hcard6 := Finset.card_le_card
            (s := ({.inl 0, .inl 2, .inl 4, .inl 1, .inl 3, .inr 1} : Finset V₅₃)) fun x hx ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
                first | exact hboth.1 | exact h2 | exact hboth.2 | exact hIS₁ (by decide)
          have hc : ({.inl 0, .inl 2, .inl 4, .inl 1, .inl 3, .inr 1} : Finset V₅₃).card = 6 := by
            decide
          omega
        rcases h04 with h0 | h4
        · exact clear_inl2_bridge haut₁ hIS₁ (.inl 1) (.inl 0) (.inl 3) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) h0 (by decide) (by decide) h2
        · exact clear_inl2_bridge haut₁ hIS₁ (.inl 3) (.inl 4) (.inl 1) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) h4 (by decide) (by decide) h2
      · exact ⟨S₁, haut₁, hIS₁, h2, rfl⟩
    obtain ⟨S₂, haut₂, hIS₂, h2not, hS₂c⟩ := hS₂_ex
    have hIcard : I.card ≤ S₂.card := Finset.card_le_card hIS₂
    have hIc : I.card = 3 := by decide
    rcases (by omega : S₂.card = 3 ∨ S₂.card = 4 ∨ S₂.card = 5) with hc3 | hc4 | hc5
    · rw [(Finset.eq_of_subset_of_card_le hIS₂ (by omega)).symm] at haut₂
      have h1 := of_adjDom_step (B := {.inl 1, .inl 3, .inr 0}) haut₂ (by decide) (by decide)
        (u := .inr 1) (v := .inr 0) (by decide) (by decide) (by decide) (by decide)
      have h2 := of_adjDom_step (B := {.inl 2, .inl 3, .inr 0}) h1 (by decide) (by decide)
        (u := .inl 1) (v := .inl 2) (by decide) (by decide) (by decide) (by decide)
      exact (by decide : ¬ bridgedCycleFiveTriangleGraph.IsGuardSecureDominatingSet
        (({.inl 2, .inl 3, .inr 0} : Finset V₅₃) : Set V₅₃)) h2.isSecureDominatingSet
    · have h0 := slide_single_pebble_bridge haut₂ (Finset.Subset.refl _) hIS₂ (by decide) h2not
        (by rw [hc4]; decide)
      have h1 := of_adjDom_step (B := {.inl 2, .inl 3, .inr 0, .inr 1}) h0 (by decide) (by decide)
        (u := .inl 1) (v := .inl 2) (by decide) (by decide) (by decide) (by decide)
      have h2 := of_adjDom_step (B := {.inl 2, .inl 4, .inr 0, .inr 1}) h1 (by decide) (by decide)
        (u := .inl 3) (v := .inl 4) (by decide) (by decide) (by decide) (by decide)
      have h3 := of_adjDom_step (B := {.inl 0, .inl 2, .inr 0, .inr 1}) h2 (by decide) (by decide)
        (u := .inl 4) (v := .inl 0) (by decide) (by decide) (by decide) (by decide)
      exact (by decide : ¬ bridgedCycleFiveTriangleGraph.IsGuardSecureDominatingSet
        (({.inl 0, .inl 2, .inr 0, .inr 1} : Finset V₅₃) : Set V₅₃)) h3.isSecureDominatingSet
    · have h0 := slide_two_to_triangle haut₂ hIS₂ h2not hc5
      have h1 := of_adjDom_step (B := {.inl 2, .inl 3, .inr 0, .inr 1, .inr 2}) h0 (by decide)
        (by decide) (u := .inl 1) (v := .inl 2) (by decide) (by decide) (by decide) (by decide)
      have h2 := of_adjDom_step (B := {.inl 2, .inl 4, .inr 0, .inr 1, .inr 2}) h1 (by decide)
        (by decide) (u := .inl 3) (v := .inl 4) (by decide) (by decide) (by decide) (by decide)
      have h3 := of_adjDom_step (B := {.inl 0, .inl 2, .inr 0, .inr 1, .inr 2}) h2 (by decide)
        (by decide) (u := .inl 4) (v := .inl 0) (by decide) (by decide) (by decide) (by decide)
      exact (by decide : ¬ bridgedCycleFiveTriangleGraph.IsGuardSecureDominatingSet
        (({.inl 0, .inl 2, .inr 0, .inr 1, .inr 2} : Finset V₅₃) : Set V₅₃))
        h3.isSecureDominatingSet

/-- Strict increase in autonomous domination number when adding a bridge between $C_5$ and $K_3$.
-/
theorem autonomousDominationNumber_cycleGraph_five_sum_top_lt_bridged :
    autonomousDominationNumber (cycleGraph 5 ⊕g (⊤ : SimpleGraph (Fin 3))) <
      autonomousDominationNumber bridgedCycleFiveTriangleGraph := by
  rw [autonomousDominationNumber_cycleGraph_five_sum_top,
    autonomousDominationNumber_bridgedCycleFiveTriangleGraph]; omega

end CycleTriangleBridge

/-! ### 4. Failure Through Excess of Guards and Non-Super-Hereditarity -/

section HouseWithConnection

/-- The $9$-vertex graph on `Fin 4 ⊕ Fin 5` consisting of a lower clique $K_4$ (`Sum.inl`,
vertices $a_1,\dots,a_4$) and an upper clique $K_5$ (`Sum.inr`, vertices $b_1,\dots,b_5$), with
matching edges `(a_i, b_i)` for `i : Fin 4` together with the extra diagonal edge `(b_1, a_2)`. -/
def houseWithConnectionGraph : SimpleGraph (Fin 4 ⊕ Fin 5) where
  Adj x y := match x, y with
    | .inl i, .inl j => i ≠ j
    | .inr i, .inr j => i ≠ j
    | .inl i, .inr j => i.castSucc = j ∨ (i = 1 ∧ j = 0)
    | .inr j, .inl i => i.castSucc = j ∨ (i = 1 ∧ j = 0)
  symm := ⟨fun x y h ↦ match x, y with
    | .inl _, .inl _ => h.symm | .inr _, .inr _ => h.symm
    | .inl _, .inr _ => h | .inr _, .inl _ => h⟩
  loopless := ⟨fun x h ↦ match x with | .inl _ => h rfl | .inr _ => h rfl⟩

@[simp, grind =]
theorem houseWithConnectionGraph_adj (x y : Fin 4 ⊕ Fin 5) :
    houseWithConnectionGraph.Adj x y ↔ match x, y with
      | .inl i, .inl j => i ≠ j
      | .inr i, .inr j => i ≠ j
      | .inl i, .inr j => i.castSucc = j ∨ (i = 1 ∧ j = 0)
      | .inr j, .inl i => i.castSucc = j ∨ (i = 1 ∧ j = 0) := by rfl

/-- Decidable adjacency relation for `houseWithConnectionGraph`. -/
local instance instDecidableRelHouseWithConnectionGraphAdj :
    DecidableRel houseWithConnectionGraph.Adj
  | .inl i, .inl j => decidable_of_iff' (i ≠ j) (houseWithConnectionGraph_adj _ _)
  | .inr i, .inr j => decidable_of_iff' (i ≠ j) (houseWithConnectionGraph_adj _ _)
  | .inl i, .inr j =>
      decidable_of_iff' (i.castSucc = j ∨ (i = 1 ∧ j = 0)) (houseWithConnectionGraph_adj _ _)
  | .inr j, .inl i =>
      decidable_of_iff' (i.castSucc = j ∨ (i = 1 ∧ j = 0)) (houseWithConnectionGraph_adj _ _)

private lemma isDominatingSet_pair_houseWithConnection (i : Fin 4) (j : Fin 5) :
    houseWithConnectionGraph.IsDominatingSet
      (({.inl i, .inr j} : Finset (Fin 4 ⊕ Fin 5)) : Set (Fin 4 ⊕ Fin 5)) :=
  (houseWithConnectionGraph.isDominatingSet_iff _).mpr fun x hx ↦ match x with
    | .inl i' => ⟨.inl i, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
        (houseWithConnectionGraph_adj (.inl i') (.inl i)).mpr fun h ↦ hx (by simp [h])⟩
    | .inr j' => ⟨.inr j,
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        (houseWithConnectionGraph_adj (.inr j') (.inr j)).mpr fun h ↦ hx (by simp [h])⟩

private lemma isDominatingSet_card_two_houseWithConnection_eq {S : Finset (Fin 4 ⊕ Fin 5)}
    (hSc : S.card = 2) (hdom : houseWithConnectionGraph.IsDominatingSet (S : Set _)) :
    ∃ (i : Fin 4) (j : Fin 5), S = {.inl i, .inr j} := by
  have hexR : ∃ j : Fin 5, .inr j ∈ S := by
    by_contra hno; push Not at hno
    obtain ⟨u, huS, hadj⟩ := (houseWithConnectionGraph.isDominatingSet_iff _).mp hdom (.inr 4)
      (fun hm ↦ hno 4 (Finset.mem_coe.mp hm))
    rcases u with i | j
    · revert hadj; fin_cases i <;> decide
    · exact hno j (Finset.mem_coe.mp huS)
  have hexL : ∃ i : Fin 4, .inl i ∈ S := by
    by_contra hno; push Not at hno
    have hmem : ∀ (i : Fin 4) (j : Fin 5),
        (∀ k : Fin 5, houseWithConnectionGraph.Adj (.inl i) (.inr k) → k = j) → .inr j ∈ S := by
      intro i j huniq
      obtain ⟨u, huS, hadj⟩ := (houseWithConnectionGraph.isDominatingSet_iff _).mp hdom (.inl i)
        (fun hm ↦ hno i (Finset.mem_coe.mp hm))
      exact u.recOn (fun i' hu _ ↦ absurd (Finset.mem_coe.mp hu) (hno i'))
        (fun j' hu ha ↦ huniq j' ha ▸ Finset.mem_coe.mp hu) huS hadj
    have h0 := hmem 0 0 (fun k ↦ by fin_cases k <;> decide)
    have h2 := hmem 2 2 (fun k ↦ by fin_cases k <;> decide)
    have h3 := hmem 3 3 (fun k ↦ by fin_cases k <;> decide)
    have hcard3 := Finset.card_le_card (s := ({.inr 0, .inr 2, .inr 3} : Finset (Fin 4 ⊕ Fin 5)))
      fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({.inr 0, .inr 2, .inr 3} : Finset (Fin 4 ⊕ Fin 5)).card = 3 := by decide
    omega
  obtain ⟨i, hi⟩ := hexL; obtain ⟨j, hj⟩ := hexR
  refine ⟨i, j, (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair (by simp), hSc]

private lemma isSecureDominatingSet_pair_houseWithConnection (i : Fin 4) (j : Fin 5) :
    houseWithConnectionGraph.IsGuardSecureDominatingSet
      (({.inl i, .inr j} : Finset (Fin 4 ⊕ Fin 5)) : Set (Fin 4 ⊕ Fin 5)) := by
  refine (houseWithConnectionGraph.isGuardSecureDominatingSet_coe_iff _).mpr fun v hv ↦ ?_
  rcases v with i' | j'
  · refine ⟨.inl i, Finset.mem_insert_self _ _,
      (houseWithConnectionGraph_adj (.inl i) (.inl i')).mpr (fun h ↦ hv (by simp [h])), ?_⟩
    have heq : insert (.inl i') (({.inl i, .inr j} : Finset (Fin 4 ⊕ Fin 5)).erase (.inl i)) =
        {.inl i', .inr j} := by ext x; aesop
    exact heq ▸ isDominatingSet_pair_houseWithConnection i' j
  · refine ⟨.inr j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      (houseWithConnectionGraph_adj (.inr j) (.inr j')).mpr (fun h ↦ hv (by simp [h])), ?_⟩
    have heq : insert (.inr j') (({.inl i, .inr j} : Finset (Fin 4 ⊕ Fin 5)).erase (.inr j)) =
        {.inl i, .inr j'} := by ext x; aesop
    exact heq ▸ isDominatingSet_pair_houseWithConnection i j'

/-- `houseWithConnectionGraph` has domination number `2`. -/
theorem dominationNumber_houseWithConnectionGraph :
    houseWithConnectionGraph.dominationNumber = 2 := by
  refine le_antisymm ((houseWithConnectionGraph.dominationNumber_le_of_isDominatingSet
    (isDominatingSet_pair_houseWithConnection 0 0)).trans_eq (by decide)) ?_
  obtain ⟨S, hS, hcard⟩ := houseWithConnectionGraph.exists_isDominatingSet_card_eq_dominationNumber
  by_contra hlt
  rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1) with ⟨v, hsub⟩
  have hv := hS.mono (Finset.coe_subset.mpr hsub)
  rcases v with i | j <;> [fin_cases i; fin_cases j] <;> exact absurd hv (by decide)

/-- `houseWithConnectionGraph` has autonomous domination number `2`. -/
theorem autonomousDominationNumber_houseWithConnectionGraph :
    autonomousDominationNumber houseWithConnectionGraph = 2 :=
  le_antisymm (autonomousDominationNumber_le_of_forall_isSecureDominatingSet
    dominationNumber_houseWithConnectionGraph.le fun _ hSc hdom ↦
      let ⟨i, j, hS⟩ := isDominatingSet_card_two_houseWithConnection_eq hSc hdom
      hS ▸ isSecureDominatingSet_pair_houseWithConnection i j)
    (dominationNumber_houseWithConnectionGraph.symm.trans_le
      (dominationNumber_le_autonomousDominationNumber houseWithConnectionGraph))

/-- `houseWithConnectionGraph` has eternal domination number `2`. -/
theorem eternalDominationNumber_houseWithConnectionGraph :
    houseWithConnectionGraph.eternalDominationNumber = 2 :=
  le_antisymm ((eternalDominationNumber_le_autonomousDominationNumber _).trans_eq
    autonomousDominationNumber_houseWithConnectionGraph)
    (dominationNumber_houseWithConnectionGraph.symm.trans_le
      houseWithConnectionGraph.dominationNumber_le_eternalDominationNumber)

/-- No $3$-element vertex subset is an autonomous dominating set of `houseWithConnectionGraph`. -/
theorem not_isAutonomousDominatingSet_card_three_houseWithConnectionGraph :
    ∀ S : Finset (Fin 4 ⊕ Fin 5), S.card = 3 →
      ¬ IsAutonomousDominatingSet houseWithConnectionGraph (S : Set (Fin 4 ⊕ Fin 5)) := by
  intro S hSc hS
  let I : Finset (Fin 4 ⊕ Fin 5) := {.inl 2, .inr 4}
  have hI_indep : houseWithConnectionGraph.IsIndepSet (I : Set (Fin 4 ⊕ Fin 5)) := by
    intro u hu v hv hne
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert hne <;> decide
  have hcompl : (houseWithConnectionGraph.induce (I : Set (Fin 4 ⊕ Fin 5))ᶜ).Preconnected := by
    let U : Set (Fin 4 ⊕ Fin 5) := (I : Set (Fin 4 ⊕ Fin 5))ᶜ
    let H := houseWithConnectionGraph.induce U
    have hreach : ∀ x : U, H.Reachable ⟨.inr 0, by decide⟩ x := fun ⟨x, hx⟩ ↦ by
      have hx' : x ∉ I := fun hm ↦ hx (Finset.mem_coe.mpr hm)
      have h0L : H.Reachable ⟨.inr 0, by decide⟩ ⟨.inl 0, by decide⟩ :=
        Adj.reachable (show houseWithConnectionGraph.Adj (.inr 0) (.inl 0) by decide)
      rcases x with i | j
      · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi with rfl | rfl | rfl | rfl
        · exact h0L
        · exact h0L.trans (Adj.reachable (show houseWithConnectionGraph.Adj (.inl 0) (.inl 1)
            by decide))
        · exact absurd (by decide : (.inl 2 : Fin 4 ⊕ Fin 5) ∈ I) hx'
        · exact h0L.trans (Adj.reachable (show houseWithConnectionGraph.Adj (.inl 0) (.inl 3)
            by decide))
      · have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · exact Reachable.refl _
        · exact Adj.reachable (show houseWithConnectionGraph.Adj (.inr 0) (.inr 1) by decide)
        · exact Adj.reachable (show houseWithConnectionGraph.Adj (.inr 0) (.inr 2) by decide)
        · exact Adj.reachable (show houseWithConnectionGraph.Adj (.inr 0) (.inr 3) by decide)
        · exact absurd (by decide : (.inr 4 : Fin 4 ⊕ Fin 5) ∈ I) hx'
    exact fun u v ↦ (hreach u).symm.trans (hreach v)
  have hrel := hS.reflTransGen_of_superset_isIndepSet hI_indep (by decide) hcompl
    (T := {.inr 0, .inl 2, .inr 4}) (by decide) (by rw [hSc]; decide)
  have h1 := of_adjDom_step (B := {.inr 0, .inl 2, .inr 3}) (hS.of_reflTransGen hrel)
    (by decide) (by decide) (u := .inr 4) (v := .inr 3)
    (by decide) (by decide) (by decide) (by decide)
  have h2 := of_adjDom_step (B := {.inr 0, .inr 2, .inr 3}) h1
    (by decide) (by decide) (u := .inl 2) (v := .inr 2)
    (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬ houseWithConnectionGraph.IsGuardSecureDominatingSet
    (({.inr 0, .inr 2, .inr 3} : Finset (Fin 4 ⊕ Fin 5)) : Set _)) h2.isSecureDominatingSet

/-- Autonomous domination is not super-hereditary: in `houseWithConnectionGraph`, the minimal
autonomous dominating set `{.inl 0, .inr 0}` has a $3$-element superset `{.inl 0, .inl 1, .inr 0}`
that fails to be autonomous dominating. -/
theorem exists_isAutonomousDominatingSet_not_superHereditary :
    ∃ (S T : Finset (Fin 4 ⊕ Fin 5)), S ⊂ T ∧
      IsAutonomousDominatingSet houseWithConnectionGraph (S : Set (Fin 4 ⊕ Fin 5)) ∧
      ¬ IsAutonomousDominatingSet houseWithConnectionGraph (T : Set (Fin 4 ⊕ Fin 5)) := by
  let S : Finset (Fin 4 ⊕ Fin 5) := {.inl 0, .inr 0}
  let T : Finset (Fin 4 ⊕ Fin 5) := {.inl 0, .inl 1, .inr 0}
  refine ⟨S, T, by decide, isAutonomousDominatingSet_iff_forall_reflTransGen_isSecure.mpr
    ⟨isDominatingSet_pair_houseWithConnection 0 0, fun T' hrel ↦ ?_⟩,
    not_isAutonomousDominatingSet_card_three_houseWithConnectionGraph T (by decide)⟩
  obtain ⟨B, rfl, hBc⟩ := exists_finset_card_eq_of_reflTransGen_adjacentDominatingSets hrel
  have hdomB : houseWithConnectionGraph.IsDominatingSet (B : Set _) :=
    hrel.rec (isDominatingSet_pair_houseWithConnection 0 0) fun _ hstep _ ↦
      hstep.isDominatingSet_right
  obtain ⟨i, j, rfl⟩ := isDominatingSet_card_two_houseWithConnection_eq (hBc.trans (by decide))
    hdomB
  exact isSecureDominatingSet_pair_houseWithConnection i j

end HouseWithConnection

end Papers.arxiv_2109_06779
