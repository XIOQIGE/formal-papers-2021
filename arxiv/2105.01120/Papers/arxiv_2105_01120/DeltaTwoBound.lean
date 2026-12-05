module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, Pierre Hauweele, "Upper bounds on the average number of colors in
   the non-equivalent colorings of a graph", arXiv:2105.01120v1,
   https://arxiv.org/abs/2105.01120, DOI: https://doi.org/10.1007/s00373-023-02637-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2105_01120.Basic

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Inequalities
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Papers.arxiv_2105_01120.ComponentSplit
import Papers.arxiv_2105_01120.CycleReduction
import Papers.arxiv_2105_01120.TableInequalities
import Papers.arxiv_2105_01120.TriangleSquare
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Tight Upper Bound on Average Color Count for Maximum Degree Two (`arXiv:2105.01120v1`)

Tight upper bound and extremal characterization for finite simple graphs of order `n ≥ 3` and
maximum degree `2`, proved from connected-component classification (`ComponentSplit`), path-merging
dominance (`ComponentSplit`), cycle-splitting dominance (`CycleReduction`), the eleven
small-component comparison inequalities (`TableInequalities`), and the triangle–square comparison
(`TriangleSquare`), corresponding to Theorem 4.9 (``) of Alain Hertz, Hadrien
Mélot, Sébastien Bonte, Gauvain Devillez, and Pierre Hauweele, *Upper bounds on the average number
of colors in the non-equivalent colorings of a graph* (`arXiv:2105.01120v1`).

All results in this module are proved under the standard Lean axioms.

## Main declarations

- `avgColorCount_le_deltaTwoExtremalGraph_of_maxDegree_eq_two`: for every finite simple graph `G`
  of order `n = Fintype.card V ≥ 3` and `G.maxDegree = 2`,
  `G.avgColorCount ≤ (deltaTwoExtremalGraph n).avgColorCount`, with equality if and only if
  `Nonempty (G ≃g deltaTwoExtremalGraph n)`.
- `deltaTwo_witness`: concrete non-vacuity and sharpness witnesses for `n = 4, 5, 6, 7, 10`.

## Source correspondence

Corresponds to `avcolUB.tex` (`arXiv:2105.01120v1`, Section 4,
Theorem 4.9, ``, lines 930–945):
`avgColorCount_le_deltaTwoExtremalGraph_of_maxDegree_eq_two` and `deltaTwo_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01120

open SimpleGraph

section DeltaTwoUpperBound

private lemma degree_induce_connectedComponent_supp {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype C.supp] [DecidableRel (G.induce C.supp).Adj] (u : C.supp) :
    (G.induce C.supp).degree u = G.degree u.1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have himg : Subtype.val '' (G.induce C.supp).neighborSet u = G.neighborSet u.1 := by
    ext y
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists]
    exact ⟨fun ⟨x, _, hux, hxy⟩ ↦ hxy ▸ hux,
      fun huy ↦ ⟨y, C.mem_supp_of_adj_mem_supp u.2 huy, huy, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma maxDegree_cycleGraph_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).maxDegree = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact IsRegularOfDegree.maxDegree_eq (G := cycleGraph (m + 3)) fun _ ↦ cycleGraph_degree_three_le

private lemma maxDegree_cycleGraph_le_two {k : ℕ} (hk : 3 ≤ k) : (cycleGraph k).maxDegree ≤ 2 :=
  (maxDegree_cycleGraph_of_three_le hk).le

private lemma degree_pathGraph_le_two (k : ℕ) (v : Fin k) : (pathGraph k).degree v ≤ 2 := by
  rcases lt_or_ge k 3 with hk3 | hk3
  · rcases k with _ | _ | k
    · exact Fin.elim0 v
    · fin_cases v; decide
    · obtain rfl : k = 0 := by omega
      fin_cases v <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    calc (pathGraph (m + 3)).degree v
        ≤ (cycleGraph (m + 3)).degree v := degree_le_of_le (pathGraph_le_cycleGraph (n := m + 3))
      _ = 2 := cycleGraph_degree_three_le

private lemma maxDegree_pathGraph_le_two (k : ℕ) : (pathGraph k).maxDegree ≤ 2 :=
  maxDegree_le_of_forall_degree_le _ 2 (degree_pathGraph_le_two k)

private lemma maxDegree_pathGraph_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (pathGraph k).maxDegree = 2 := by
  refine le_antisymm (maxDegree_pathGraph_le_two k) ?_
  let v : Fin k := ⟨1, by omega⟩
  let u₀ : Fin k := ⟨0, by omega⟩
  let u₂ : Fin k := ⟨2, by omega⟩
  have hsub : ({u₀, u₂} : Finset (Fin k)) ⊆ (pathGraph k).neighborFinset v := fun x hx ↦ by
    rw [mem_neighborFinset, pathGraph_adj]
    rcases Finset.mem_insert.1 hx with rfl | hx2
    exacts [Or.inr rfl, Finset.mem_singleton.1 hx2 ▸ Or.inl rfl]
  have h2 : 2 ≤ (pathGraph k).degree v := by
    rw [← card_neighborFinset_eq_degree]
    have hc : ({u₀, u₂} : Finset (Fin k)).card = 2 :=
      Finset.card_pair (by simp [u₀, u₂, Fin.ext_iff])
    exact hc ▸ Finset.card_le_card hsub
  exact h2.trans ((pathGraph k).degree_le_maxDegree v)

private def pathGraphOneIsoTop : pathGraph 1 ≃g (⊤ : SimpleGraph (Fin 1)) where
  toEquiv := Equiv.refl (Fin 1)
  map_rel_iff' := fun {u v} ↦ by obtain rfl := Subsingleton.elim u v; simp

private def pathGraphTwoIsoTop : pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := fun {u v} ↦ by
    simp only [Equiv.refl_apply, top_adj, pathGraph_adj]; have := u.isLt; have := v.isLt; omega

private def emptySumRightIso {U W : Type*} [IsEmpty U] (G : SimpleGraph U) (H : SimpleGraph W) :
    G ⊕g H ≃g H where
  toEquiv := Equiv.emptySum U W
  map_rel_iff' := by
    rintro (a | _) (b | _) <;> first | exact isEmptyElim a | exact isEmptyElim b | simp

private lemma avgColorCount_deltaTwoExtremalGraph_four :
    (deltaTwoExtremalGraph 4).avgColorCount = 13 / 4 := by
  obtain ⟨eU4⟩ := deltaTwoExtremalGraph_iso_four_or_seven (n := 4) (Or.inl rfl)
  rw [eU4.avgColorCount_eq,
    (Iso.sumCongr (replicateGraphOneIso (⊤ : SimpleGraph (Fin 3))) Iso.refl).avgColorCount_eq,
    avgColorCount_top_fin_three_sum_top_fin_one]

private lemma maxDegree_decidable_congr {X : Type*} [Fintype X] (G : SimpleGraph X)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.maxDegree X G _ d₁ = @SimpleGraph.maxDegree X G _ d₂ := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma not_exists_better_graph_same_card {n : ℕ} {H : SimpleGraph (Fin n)}
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount)
    {Y : Type*} [Fintype Y] (M : SimpleGraph Y) [DecidableRel M.Adj]
    (hcard : Fintype.card Y = n) (hMdeg : M.maxDegree = 2)
    (hlt : H.avgColorCount < M.avgColorCount) : False := by
  classical
  let eY : Fin n ≃ Y := (Fintype.equivFinOfCardEq hcard).symm
  let eKM : M.comap eY.toEmbedding ≃g M := { toEquiv := eY, map_rel_iff' := Iff.rfl }
  have hle := hopt (M.comap eY.toEmbedding) ((Iso.maxDegree_eq eKM).trans hMdeg)
  rw [eKM.avgColorCount_eq] at hle
  exact not_lt_of_ge hle hlt

private lemma replace_one_component_false {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount)
    (C₀ : H.ConnectedComponent) {XA XB : Type*} [Fintype XA] [Fintype XB]
    {A : SimpleGraph XA} {B : SimpleGraph XB} [DecidableRel B.Adj]
    (eA : H.induce C₀.supp ≃g A) (hcard : Fintype.card XB = Fintype.card XA)
    (hB2 : B.maxDegree = 2)
    (hlt : (H.induce {x : Fin n | H.connectedComponentMk x ≠ C₀} ⊕g A).avgColorCount <
      (H.induce {x : Fin n | H.connectedComponentMk x ≠ C₀} ⊕g B).avgColorCount) : False := by
  classical
  let R := H.induce {x : Fin n | H.connectedComponentMk x ≠ C₀}
  let eSplit : H ≃g R ⊕g A := (splitOneComponentIso H C₀).trans (Iso.sumCongr Iso.refl eA)
  have hRmax : max R.maxDegree A.maxDegree = 2 := by
    have heq := Iso.maxDegree_eq eSplit
    rw [maxDegree_decidable_congr H _ ‹DecidableRel H.Adj›, hmax, maxDegree_sum] at heq
    exact heq.symm
  have hRBdeg : (R ⊕g B).maxDegree = 2 := by
    rw [maxDegree_sum, maxDegree_decidable_congr B _ ‹DecidableRel B.Adj›, hB2]; omega
  have hRBcard : Fintype.card ({x : Fin n | H.connectedComponentMk x ≠ C₀} ⊕ XB) = n := by
    have hc := Fintype.card_congr eSplit.toEquiv
    rw [Fintype.card_fin, Fintype.card_sum] at hc; rw [Fintype.card_sum, hcard]; exact hc.symm
  exact not_exists_better_graph_same_card hopt (R ⊕g B) hRBcard hRBdeg
    (by rwa [eSplit.avgColorCount_eq])

private lemma replace_two_components_false {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount)
    {C₁ C₂ : H.ConnectedComponent} (h12 : C₁ ≠ C₂)
    {XA₁ XA₂ XB : Type*} [Fintype XA₁] [Fintype XA₂] [Fintype XB]
    {A₁ : SimpleGraph XA₁} {A₂ : SimpleGraph XA₂} {B : SimpleGraph XB}
    [DecidableRel A₁.Adj] [DecidableRel A₂.Adj] [DecidableRel B.Adj]
    (eA₁ : H.induce C₁.supp ≃g A₁) (eA₂ : H.induce C₂.supp ≃g A₂)
    (hcard : Fintype.card XB = Fintype.card XA₁ + Fintype.card XA₂)
    (hBle : B.maxDegree ≤ 2) (hA₁ : A₁.maxDegree ≤ B.maxDegree) (hA₂ : A₂.maxDegree ≤ B.maxDegree)
    (hlt :
      (H.induce {x : Fin n | H.connectedComponentMk x ≠ C₁ ∧ H.connectedComponentMk x ≠ C₂} ⊕g
          (A₁ ⊕g A₂)).avgColorCount <
        (H.induce {x : Fin n | H.connectedComponentMk x ≠ C₁ ∧ H.connectedComponentMk x ≠ C₂} ⊕g
          B).avgColorCount) : False := by
  classical
  let R := H.induce {x : Fin n | H.connectedComponentMk x ≠ C₁ ∧ H.connectedComponentMk x ≠ C₂}
  let eSplit : H ≃g R ⊕g (A₁ ⊕g A₂) :=
    (splitTwoComponentsIso H h12).trans (Iso.sumCongr Iso.refl (Iso.sumCongr eA₁ eA₂))
  have hRmax : max R.maxDegree (max A₁.maxDegree A₂.maxDegree) = 2 := by
    have heq := Iso.maxDegree_eq eSplit
    rw [maxDegree_decidable_congr H _ ‹DecidableRel H.Adj›, hmax, maxDegree_sum,
      maxDegree_sum] at heq
    rw [maxDegree_decidable_congr A₁ _ ‹DecidableRel A₁.Adj›,
      maxDegree_decidable_congr A₂ _ ‹DecidableRel A₂.Adj›] at heq
    exact heq.symm
  have hRBdeg : (R ⊕g B).maxDegree = 2 := by
    rw [maxDegree_sum, maxDegree_decidable_congr B _ ‹DecidableRel B.Adj›]; omega
  have hRBcard : Fintype.card
      ({x : Fin n | H.connectedComponentMk x ≠ C₁ ∧ H.connectedComponentMk x ≠ C₂} ⊕ XB) = n := by
    have hc := Fintype.card_congr eSplit.toEquiv
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_sum] at hc
    rw [Fintype.card_sum, hcard]; exact hc.symm
  exact not_exists_better_graph_same_card hopt (R ⊕g B) hRBcard hRBdeg
    (by rwa [eSplit.avgColorCount_eq])

private lemma replace_two_components_eq_two {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount)
    {C₁ C₂ : H.ConnectedComponent} (h12 : C₁ ≠ C₂)
    {XA₁ XA₂ XB : Type*} [Fintype XA₁] [Fintype XA₂] [Fintype XB]
    {A₁ : SimpleGraph XA₁} {A₂ : SimpleGraph XA₂} {B : SimpleGraph XB}
    [DecidableRel A₁.Adj] [DecidableRel A₂.Adj] [DecidableRel B.Adj]
    (eA₁ : H.induce C₁.supp ≃g A₁) (eA₂ : H.induce C₂.supp ≃g A₂)
    (hcard : Fintype.card XB = Fintype.card XA₁ + Fintype.card XA₂)
    (hB2 : B.maxDegree = 2) (hA₁ : A₁.maxDegree ≤ 2) (hA₂ : A₂.maxDegree ≤ 2)
    (hlt :
      (H.induce {x : Fin n | H.connectedComponentMk x ≠ C₁ ∧ H.connectedComponentMk x ≠ C₂} ⊕g
          (A₁ ⊕g A₂)).avgColorCount <
        (H.induce {x : Fin n | H.connectedComponentMk x ≠ C₁ ∧ H.connectedComponentMk x ≠ C₂} ⊕g
          B).avgColorCount) :
    False :=
  replace_two_components_false hmax hopt h12 eA₁ eA₂ hcard hB2.le (hA₁.trans hB2.symm.le)
    (hA₂.trans hB2.symm.le) hlt

private lemma maxDegree_two_C3 : (replicateGraph 2 (cycleGraph 3)).maxDegree = 2 := by
  rw [maxDegree_replicateGraph (by decide), maxDegree_cycleGraph_of_three_le (le_refl 3)]

private lemma maxDegree_three_C3 : (replicateGraph 3 (cycleGraph 3)).maxDegree = 2 := by
  rw [maxDegree_replicateGraph (by decide), maxDegree_cycleGraph_of_three_le (le_refl 3)]

private lemma no_two_paths_of_isMax {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount)
    {C₁ C₂ : H.ConnectedComponent} (h12 : C₁ ≠ C₂) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (e₁ : H.induce C₁.supp ≃g pathGraph k) (e₂ : H.induce C₂.supp ≃g pathGraph k') : False := by
  have hle : ∀ m, 1 ≤ m → m ≤ k + k' → (m = 1 ∧ k + k' = 2 ∨ 3 ≤ k + k') →
      (pathGraph m).maxDegree ≤ (pathGraph (k + k')).maxDegree := by
    rintro m _ _ (⟨rfl, h2⟩ | hge3)
    exacts [by rw [h2]; decide,
      (maxDegree_pathGraph_of_three_le hge3).symm ▸ maxDegree_pathGraph_le_two m]
  exact replace_two_components_false hmax hopt h12 e₁ e₂ (by simp)
    (maxDegree_pathGraph_le_two (k + k'))
    (hle k hk (by omega) (by omega)) (hle k' hk' (by omega) (by omega))
    (avgColorCount_sum_pathGraph_sum_pathGraph_lt _ hk hk')

private lemma no_long_path_of_isMax {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount)
    (C₀ : H.ConnectedComponent) {k : ℕ} (hk : 3 ≤ k)
    (e₀ : H.induce C₀.supp ≃g pathGraph k) : False := by
  classical
  let Rset := {x : Fin n | H.connectedComponentMk x ≠ C₀}
  by_cases hk4 : k ≠ 4
  · exact replace_one_component_false hmax hopt C₀ e₀ (by simp)
      (maxDegree_cycleGraph_of_three_le hk)
      (avgColorCount_sum_pathGraph_lt_cycleGraph_of_nonempty_or_ne_four
        (H.induce Rset) hk (Or.inr hk4))
  · push Not at hk4; subst hk4
    rcases isEmpty_or_nonempty Rset with hE | hNE
    · let eSplit : H ≃g pathGraph 4 :=
        ((splitOneComponentIso H C₀).trans (Iso.sumCongr Iso.refl e₀)).trans
          (emptySumRightIso (H.induce Rset) (pathGraph 4))
      have hn4 : n = 4 := by simpa [Fintype.card_fin] using Fintype.card_congr eSplit.toEquiv
      subst hn4
      have hle := hopt (deltaTwoExtremalGraph 4) (maxDegree_deltaTwoExtremalGraph (by decide))
      rw [avgColorCount_deltaTwoExtremalGraph_four, eSplit.avgColorCount_eq,
        pathGraph_four_invariants.2.2.2.2.2] at hle
      norm_num at hle
    · exact replace_one_component_false hmax hopt C₀ e₀ (by simp)
        (maxDegree_cycleGraph_of_three_le (by decide))
        (avgColorCount_sum_pathGraph_lt_cycleGraph (H.induce Rset) (by decide))

private lemma no_long_cycle_of_isMax {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount)
    (C₀ : H.ConnectedComponent) {k : ℕ} (hk : 6 ≤ k)
    (e₀ : H.induce C₀.supp ≃g cycleGraph k) : False := by
  have hB2 : (cycleGraph (k - 3) ⊕g cycleGraph 3).maxDegree = 2 := by
    rw [maxDegree_sum, maxDegree_cycleGraph_of_three_le (by omega),
      maxDegree_cycleGraph_of_three_le (le_refl 3), max_self]
  exact replace_one_component_false hmax hopt C₀ e₀
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) hB2
    (avgColorCount_sum_cycleGraph_lt_sub_three_add_three _ hk)

private lemma component_small_of_isMax {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount)
    (C : H.ConnectedComponent) [Fintype C.supp] :
    (Fintype.card C.supp = 1 ∧ Nonempty (H.induce C.supp ≃g pathGraph 1)) ∨
      (Fintype.card C.supp = 2 ∧ Nonempty (H.induce C.supp ≃g pathGraph 2)) ∨
      (Fintype.card C.supp = 3 ∧ Nonempty (H.induce C.supp ≃g cycleGraph 3)) ∨
      (Fintype.card C.supp = 4 ∧ Nonempty (H.induce C.supp ≃g cycleGraph 4)) ∨
      (Fintype.card C.supp = 5 ∧ Nonempty (H.induce C.supp ≃g cycleGraph 5)) := by
  classical
  have hconn : (H.induce C.supp).Connected := C.connected_toSimpleGraph
  have hdeg : ∀ u : C.supp, (H.induce C.supp).degree u ≤ 2 := fun u ↦ by
    rw [degree_induce_connectedComponent_supp]; exact (H.degree_le_maxDegree u.1).trans hmax.le
  rcases connected_degree_le_two_iso_cycleGraph_or_pathGraph hconn hdeg with
    ⟨hk3, _, ⟨eC⟩⟩ | ⟨hk1, _, _, ⟨eP⟩⟩
  · have hk5 : Fintype.card C.supp ≤ 5 :=
      by_contra fun hgt ↦ no_long_cycle_of_isMax hmax hopt C (by omega) eC
    rcases show Fintype.card C.supp = 3 ∨ Fintype.card C.supp = 4 ∨ Fintype.card C.supp = 5 by
      omega with hc | hc | hc
    exacts [Or.inr (Or.inr (Or.inl ⟨hc, ⟨hc ▸ eC⟩⟩)),
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, ⟨hc ▸ eC⟩⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, ⟨hc ▸ eC⟩⟩)))]
  · have hk2 : Fintype.card C.supp ≤ 2 :=
      by_contra fun hgt ↦ no_long_path_of_isMax hmax hopt C (by omega) eP
    rcases show Fintype.card C.supp = 1 ∨ Fintype.card C.supp = 2 by omega with hc | hc
    exacts [Or.inl ⟨hc, ⟨hc ▸ eP⟩⟩, Or.inr (Or.inl ⟨hc, ⟨hc ▸ eP⟩⟩)]

private lemma exists_cycle_component_of_isMax {n : ℕ} (hn : 3 ≤ n) {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount) :
    ∃ C : H.ConnectedComponent,
      Nonempty (H.induce C.supp ≃g cycleGraph 3) ∨
        Nonempty (H.induce C.supp ≃g cycleGraph 4) ∨
        Nonempty (H.induce C.supp ≃g cycleGraph 5) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
  let C := H.connectedComponentMk v
  have hvdeg : (H.induce C.supp).degree ⟨v, ConnectedComponent.connectedComponentMk_mem⟩ = 2 := by
    rw [degree_induce_connectedComponent_supp, ← hv, hmax]
  have hmaxC : 2 ≤ (H.induce C.supp).maxDegree :=
    hvdeg ▸ (H.induce C.supp).degree_le_maxDegree _
  rcases component_small_of_isMax hmax hopt C with
    ⟨_, ⟨e1⟩⟩ | ⟨_, ⟨e2⟩⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩
  · rw [Iso.maxDegree_eq e1] at hmaxC; exact absurd hmaxC (by decide)
  · rw [Iso.maxDegree_eq e2] at hmaxC; exact absurd hmaxC (by decide)
  · exact ⟨C, Or.inl h3⟩
  · exact ⟨C, Or.inr (Or.inl h4)⟩
  · exact ⟨C, Or.inr (Or.inr h5)⟩

private lemma component_one_three_four_five_of_isMax {n : ℕ} (hn : 3 ≤ n)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount)
    (C : H.ConnectedComponent) [Fintype C.supp] :
    (Fintype.card C.supp = 1 ∧ Nonempty (H.induce C.supp ≃g (⊤ : SimpleGraph (Fin 1)))) ∨
      (Fintype.card C.supp = 3 ∧ Nonempty (H.induce C.supp ≃g (⊤ : SimpleGraph (Fin 3)))) ∨
      (Fintype.card C.supp = 4 ∧ Nonempty (H.induce C.supp ≃g cycleGraph 4)) ∨
      (Fintype.card C.supp = 5 ∧ Nonempty (H.induce C.supp ≃g cycleGraph 5)) := by
  classical
  rcases component_small_of_isMax hmax hopt C with
    ⟨hc, ⟨e1⟩⟩ | ⟨hc, ⟨e2⟩⟩ | ⟨hc, ⟨e3⟩⟩ | ⟨hc, h4⟩ | ⟨hc, h5⟩
  · exact Or.inl ⟨hc, ⟨e1.trans pathGraphOneIsoTop⟩⟩
  · exfalso
    have eK2 : H.induce C.supp ≃g (⊤ : SimpleGraph (Fin 2)) := e2.trans pathGraphTwoIsoTop
    obtain ⟨Cc, hCc⟩ := exists_cycle_component_of_isMax hn hmax hopt
    have hne_of : ∀ {m : ℕ}, 3 ≤ m → (H.induce Cc.supp ≃g cycleGraph m) → Cc ≠ C :=
      fun hm ec h ↦ by
        subst h; have hcm := Fintype.card_congr ec.toEquiv; rw [hc, Fintype.card_fin] at hcm; omega
    rcases hCc with ⟨⟨ec3⟩⟩ | ⟨⟨ec4⟩⟩ | ⟨⟨ec5⟩⟩
    · exact replace_two_components_eq_two hmax hopt (hne_of (le_refl 3) ec3) ec3 eK2 (by decide)
        (maxDegree_cycleGraph_of_three_le (by decide)) (maxDegree_cycleGraph_le_two (le_refl 3))
        (by decide) (avgColorCount_sum_C3_K2_lt_C5 _)
    · exact replace_two_components_eq_two hmax hopt (hne_of (by decide) ec4) ec4 eK2 (by decide)
        maxDegree_two_C3 (maxDegree_cycleGraph_le_two (by decide)) (by decide)
        (avgColorCount_sum_C4_K2_lt_two_C3 _)
    · have hB : (cycleGraph 3 ⊕g cycleGraph 4).maxDegree = 2 := by
        rw [maxDegree_sum, maxDegree_cycleGraph_of_three_le (le_refl 3),
          maxDegree_cycleGraph_of_three_le (by decide), max_self]
      exact replace_two_components_eq_two hmax hopt (hne_of (by decide) ec5) ec5 eK2 (by decide)
        hB (maxDegree_cycleGraph_le_two (by decide)) (by decide)
        (avgColorCount_sum_C5_K2_lt_C3_C4 _)
  · exact Or.inr (Or.inl ⟨hc, ⟨e3.trans cycleGraphThreeIsoTop⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hc, h4⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hc, h5⟩))

private lemma unique_non_triangle_component_of_isMax {n : ℕ} (hn : 3 ≤ n)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount)
    {C₁ C₂ : H.ConnectedComponent} (h12 : C₁ ≠ C₂)
    (h₁ : ¬ Nonempty (H.induce C₁.supp ≃g (⊤ : SimpleGraph (Fin 3))))
    (h₂ : ¬ Nonempty (H.induce C₂.supp ≃g (⊤ : SimpleGraph (Fin 3)))) : False := by
  classical
  have h145 : ∀ C : H.ConnectedComponent,
      ¬ Nonempty (H.induce C.supp ≃g (⊤ : SimpleGraph (Fin 3))) →
        Nonempty (H.induce C.supp ≃g (⊤ : SimpleGraph (Fin 1))) ∨
          Nonempty (H.induce C.supp ≃g cycleGraph 4) ∨
          Nonempty (H.induce C.supp ≃g cycleGraph 5) := fun C hnot ↦ by
    rcases component_one_three_four_five_of_isMax hn hmax hopt C with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    exacts [Or.inl h, (hnot h).elim, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have hc4_k1 : ∀ {A B : H.ConnectedComponent}, A ≠ B →
      (H.induce A.supp ≃g cycleGraph 4) → (H.induce B.supp ≃g (⊤ : SimpleGraph (Fin 1))) → False :=
    fun hAB eA eB ↦ replace_two_components_eq_two hmax hopt hAB eA eB (by decide)
      (maxDegree_cycleGraph_of_three_le (by decide)) (maxDegree_cycleGraph_le_two (by decide))
      (by decide) (avgColorCount_sum_C4_K1_lt_C5 _)
  have hc5_k1 : ∀ {A B : H.ConnectedComponent}, A ≠ B →
      (H.induce A.supp ≃g cycleGraph 5) → (H.induce B.supp ≃g (⊤ : SimpleGraph (Fin 1))) → False :=
    fun hAB eA eB ↦ replace_two_components_eq_two hmax hopt hAB eA eB (by decide) maxDegree_two_C3
      (maxDegree_cycleGraph_le_two (by decide)) (by decide) (avgColorCount_sum_C5_K1_lt_two_C3 _)
  have hc4_c5 : ∀ {A B : H.ConnectedComponent}, A ≠ B →
      (H.induce A.supp ≃g cycleGraph 4) → (H.induce B.supp ≃g cycleGraph 5) → False :=
    fun hAB eA eB ↦ replace_two_components_eq_two hmax hopt hAB eA eB (by decide)
      maxDegree_three_C3 (maxDegree_cycleGraph_le_two (by decide))
      (maxDegree_cycleGraph_le_two (by decide)) (avgColorCount_sum_C4_C5_lt_three_C3 _)
  rcases h145 C₁ h₁ with ⟨⟨e1⟩⟩ | ⟨⟨e1⟩⟩ | ⟨⟨e1⟩⟩ <;>
    rcases h145 C₂ h₂ with ⟨⟨e2⟩⟩ | ⟨⟨e2⟩⟩ | ⟨⟨e2⟩⟩
  · exact no_two_paths_of_isMax hmax hopt h12 (le_refl 1) (le_refl 1)
      (e1.trans pathGraphOneIsoTop.symm) (e2.trans pathGraphOneIsoTop.symm)
  · exact hc4_k1 h12.symm e2 e1
  · exact hc5_k1 h12.symm e2 e1
  · exact hc4_k1 h12 e1 e2
  · have hB : (cycleGraph 3 ⊕g cycleGraph 5).maxDegree = 2 := by
      rw [maxDegree_sum, maxDegree_cycleGraph_of_three_le (le_refl 3),
        maxDegree_cycleGraph_of_three_le (by decide), max_self]
    exact replace_two_components_eq_two hmax hopt h12 e1 e2 (by decide) hB
      (maxDegree_cycleGraph_le_two (by decide)) (maxDegree_cycleGraph_le_two (by decide))
      (by rw [← (Iso.sumCongr Iso.refl (replicateGraphTwoIso (cycleGraph 4))).avgColorCount_eq]
          exact avgColorCount_sum_two_C4_lt_C3_C5 _)
  · exact hc4_c5 h12 e1 e2
  · exact hc5_k1 h12 e1 e2
  · exact hc4_c5 h12.symm e2 e1
  · have hB : (replicateGraph 2 (cycleGraph 3) ⊕g cycleGraph 4).maxDegree = 2 := by
      rw [maxDegree_sum, maxDegree_two_C3, maxDegree_cycleGraph_of_three_le (by decide), max_self]
    exact replace_two_components_eq_two hmax hopt h12 e1 e2 (by decide) hB
      (maxDegree_cycleGraph_le_two (by decide)) (maxDegree_cycleGraph_le_two (by decide))
      (by rw [← (Iso.sumCongr Iso.refl (replicateGraphTwoIso (cycleGraph 5))).avgColorCount_eq]
          exact avgColorCount_sum_two_C5_lt_two_C3_C4 _)

private lemma iso_deltaTwoExtremalGraph_of_isMax_on_fin {n : ℕ} (hn : 3 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hmax : H.maxDegree = 2)
    (hopt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H.avgColorCount) :
    Nonempty (H ≃g deltaTwoExtremalGraph n) := by
  classical
  by_cases hall : ∀ C : H.ConnectedComponent,
      Nonempty (H.induce C.supp ≃g (⊤ : SimpleGraph (Fin 3)))
  · obtain ⟨eH⟩ := nonempty_iso_replicateGraph_of_forall_component_iso H _ hall
    let p := Nat.card H.ConnectedComponent
    have hcard : n = p * 3 := by
      simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr eH.toEquiv
    obtain ⟨eU⟩ := deltaTwoExtremalGraph_iso_mod_zero hn (by omega)
    rw [show n / 3 = p by omega] at eU
    exact ⟨eH.trans eU.symm⟩
  · rw [not_forall] at hall
    obtain ⟨C₀, hC₀_not⟩ := hall
    have hrest : ∀ C : H.ConnectedComponent, C ≠ C₀ →
        Nonempty (H.induce C.supp ≃g (⊤ : SimpleGraph (Fin 3))) := fun C hne ↦ by
      by_contra hC_not
      exact unique_non_triangle_component_of_isMax hn hmax hopt hne hC_not hC₀_not
    let p := Nat.card {C : H.ConnectedComponent // C ≠ C₀}
    rcases component_one_three_four_five_of_isMax hn hmax hopt C₀ with
      ⟨_, hK1⟩ | ⟨_, hK3⟩ | ⟨_, hC4⟩ | ⟨_, hC5⟩
    · obtain ⟨eH⟩ :=
        nonempty_iso_replicateGraph_sum_of_forall_ne_component_iso H _ _ C₀ hK1 hrest
      have hcard : n = p * 3 + 1 := by
        simpa only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod] using
          Fintype.card_congr eH.toEquiv
      by_cases h47 : n = 4 ∨ n = 7
      · obtain ⟨eU⟩ := deltaTwoExtremalGraph_iso_four_or_seven h47
        rw [show (n - 1) / 3 = p by omega] at eU
        exact ⟨eH.trans eU.symm⟩
      · exfalso
        obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        obtain ⟨eU⟩ := deltaTwoExtremalGraph_iso_mod_one (n := n) (by omega) (by omega)
        rw [show (n - 4) / 3 = q by omega] at eU
        change H ≃g replicateGraph p (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1)) at eH
        rw [hq] at eH
        exact not_lt_of_ge (hopt (deltaTwoExtremalGraph n) (maxDegree_deltaTwoExtremalGraph hn))
          (avgColorCount_lt_of_iso_triangles_sum_K1_lt_C4 (by omega) eH eU)
    · exact (hC₀_not hK3).elim
    · obtain ⟨eH⟩ := nonempty_iso_replicateGraph_sum_of_forall_ne_component_iso H _ _ C₀ hC4 hrest
      have hcard : n = p * 3 + 4 := by
        simpa only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod] using
          Fintype.card_congr eH.toEquiv
      rcases lt_or_ge p 2 with hp2 | hp2
      · exfalso
        obtain ⟨eU⟩ := deltaTwoExtremalGraph_iso_four_or_seven (by omega : n = 4 ∨ n = 7)
        rw [show (n - 1) / 3 = p + 1 by omega] at eU
        exact not_lt_of_ge (hopt (deltaTwoExtremalGraph n) (maxDegree_deltaTwoExtremalGraph hn))
          (avgColorCount_lt_of_iso_triangles_sum_C4_lt_two (by omega) eH eU)
      · obtain ⟨eU⟩ := deltaTwoExtremalGraph_iso_mod_one (n := n) (by omega) (by omega)
        rw [show (n - 4) / 3 = p by omega] at eU; exact ⟨eH.trans eU.symm⟩
    · obtain ⟨eH⟩ := nonempty_iso_replicateGraph_sum_of_forall_ne_component_iso H _ _ C₀ hC5 hrest
      have hcard : n = p * 3 + 5 := by
        simpa only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod] using
          Fintype.card_congr eH.toEquiv
      obtain ⟨eU⟩ := deltaTwoExtremalGraph_iso_mod_two (n := n) (by omega) (by omega)
      rw [show (n - 5) / 3 = p by omega] at eU; exact ⟨eH.trans eU.symm⟩

/-- Tight upper bound and extremal characterization for maximum degree `2`:
if `G` is a finite simple graph on `n = Fintype.card V ≥ 3` vertices with `G.maxDegree = 2`, then
`G.avgColorCount ≤ (deltaTwoExtremalGraph n).avgColorCount`, with equality if and only if
`Nonempty (G ≃g deltaTwoExtremalGraph n)`. -/
theorem avgColorCount_le_deltaTwoExtremalGraph_of_maxDegree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hmax : G.maxDegree = 2) :
    G.avgColorCount ≤ (deltaTwoExtremalGraph (Fintype.card V)).avgColorCount ∧
      (G.avgColorCount = (deltaTwoExtremalGraph (Fintype.card V)).avgColorCount ↔
        Nonempty (G ≃g deltaTwoExtremalGraph (Fintype.card V))) := by
  classical
  let n := Fintype.card V; let eV : V ≃ Fin n := Fintype.equivFin V
  let G₀ : SimpleGraph (Fin n) := G.comap eV.symm.toEmbedding
  let eGG₀ : G ≃g G₀ := { toEquiv := eV, map_rel_iff' := fun {x y} ↦ by simp [G₀] }
  have hG₀_deg : G₀.maxDegree = 2 := (Iso.maxDegree_eq eGG₀).symm.trans hmax
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun K ↦ K.maxDegree = 2
  have hU_mem : deltaTwoExtremalGraph n ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by convert maxDegree_deltaTwoExtremalGraph hn⟩
  obtain ⟨H_star, hH_mem, hH_max⟩ :=
    Finset.exists_max_image S (fun K ↦ K.avgColorCount) ⟨deltaTwoExtremalGraph n, hU_mem⟩
  have hH_opt : ∀ K : SimpleGraph (Fin n), ∀ [DecidableRel K.Adj],
      K.maxDegree = 2 → K.avgColorCount ≤ H_star.avgColorCount := fun K _ hK ↦
    hH_max K (Finset.mem_filter.2 ⟨Finset.mem_univ K, by convert hK⟩)
  obtain ⟨eStar⟩ := iso_deltaTwoExtremalGraph_of_isMax_on_fin hn H_star
    (Finset.mem_filter.1 hH_mem).2 hH_opt
  have hStar_eq : H_star.avgColorCount = (deltaTwoExtremalGraph n).avgColorCount :=
    eStar.avgColorCount_eq
  refine ⟨by rw [eGG₀.avgColorCount_eq, ← hStar_eq]; exact hH_opt G₀ hG₀_deg,
    ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.avgColorCount_eq⟩⟩
  obtain ⟨e₀⟩ := iso_deltaTwoExtremalGraph_of_isMax_on_fin hn G₀ hG₀_deg fun K _ hK ↦ by
    rw [← eGG₀.avgColorCount_eq, heq, ← hStar_eq]; exact hH_opt K hK
  exact ⟨eGG₀.trans e₀⟩

end DeltaTwoUpperBound

section Witness

/-- Concrete non-vacuity and sharpness witnesses for maximum degree `2` across orders
`n = 4, 5, 6, 7, 10`:
- `n = 4`: `pathGraph 4` and `cycleGraph 4` lie strictly below `deltaTwoExtremalGraph 4`;
- `n = 5`: `cycleGraph 5` is isomorphic to `deltaTwoExtremalGraph 5` and attains equality;
- `n = 6`: `cycleGraph 6` lies strictly below `deltaTwoExtremalGraph 6`;
- `n = 7`: `K₃ ⊕g C₄` lies strictly below `deltaTwoExtremalGraph 7` (`2 K₃ ⊕g K₁`);
- `n = 10`: `3 K₃ ⊕g K₁` lies strictly below `deltaTwoExtremalGraph 10` (`2 K₃ ⊕g C₄`). -/
theorem deltaTwo_witness :
    (pathGraph 4).avgColorCount < (deltaTwoExtremalGraph 4).avgColorCount ∧
      (cycleGraph 4).avgColorCount < (deltaTwoExtremalGraph 4).avgColorCount ∧
      Nonempty (cycleGraph 5 ≃g deltaTwoExtremalGraph 5) ∧
      (cycleGraph 5).avgColorCount = (deltaTwoExtremalGraph 5).avgColorCount ∧
      (cycleGraph 6).avgColorCount < (deltaTwoExtremalGraph 6).avgColorCount ∧
      ((⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount <
        (deltaTwoExtremalGraph 7).avgColorCount ∧
      (replicateGraph 3 (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).avgColorCount <
        (deltaTwoExtremalGraph 10).avgColorCount := by
  have hP4 : (pathGraph 4).avgColorCount < (deltaTwoExtremalGraph 4).avgColorCount := by
    rw [pathGraph_four_invariants.2.2.2.2.2, avgColorCount_deltaTwoExtremalGraph_four]; norm_num
  have hC4 : (cycleGraph 4).avgColorCount < (deltaTwoExtremalGraph 4).avgColorCount := by
    rw [avgColorCount_cycleGraph_four, avgColorCount_deltaTwoExtremalGraph_four]; norm_num
  obtain ⟨eU5⟩ := deltaTwoExtremalGraph_iso_mod_two (n := 5) (le_refl 5) (by decide)
  have eC5 : cycleGraph 5 ≃g deltaTwoExtremalGraph 5 := by
    have : IsEmpty (Fin 0 × Fin 3) := replicateGraph_zero_isEmpty (Fin 3)
    exact (emptySumRightIso (replicateGraph 0 (⊤ : SimpleGraph (Fin 3)))
      (cycleGraph 5)).symm.trans eU5.symm
  have hC5_eq : (cycleGraph 5).avgColorCount = (deltaTwoExtremalGraph 5).avgColorCount :=
    (avgColorCount_le_deltaTwoExtremalGraph_of_maxDegree_eq_two (G := cycleGraph 5) (by decide)
      (maxDegree_cycleGraph_of_three_le (by decide))).2.2 ⟨eC5⟩
  obtain ⟨eU6⟩ := deltaTwoExtremalGraph_iso_mod_zero (n := 6) (by decide) (by decide)
  have hC6 : (cycleGraph 6).avgColorCount < (deltaTwoExtremalGraph 6).avgColorCount := by
    have hlt := avgColorCount_sum_C6_lt_two_C3 (⊥ : SimpleGraph Empty)
    rw [(emptySumRightIso (⊥ : SimpleGraph Empty) (cycleGraph 6)).avgColorCount_eq,
      (emptySumRightIso (⊥ : SimpleGraph Empty)
        (replicateGraph 2 (cycleGraph 3))).avgColorCount_eq,
      (replicateGraphCongr 2 cycleGraphThreeIsoTop).avgColorCount_eq,
      ← eU6.avgColorCount_eq] at hlt
    exact hlt
  obtain ⟨eU7⟩ := deltaTwoExtremalGraph_iso_four_or_seven (n := 7) (Or.inr rfl)
  have h7 : ((⊤ : SimpleGraph (Fin 3)) ⊕g cycleGraph 4).avgColorCount <
      (deltaTwoExtremalGraph 7).avgColorCount :=
    avgColorCount_lt_of_iso_triangles_sum_C4_lt_two (p := 1) (Or.inr rfl)
      (Iso.sumCongr (replicateGraphOneIso (⊤ : SimpleGraph (Fin 3))).symm Iso.refl) eU7
  obtain ⟨eU10⟩ := deltaTwoExtremalGraph_iso_mod_one (n := 10) (le_refl 10) (by decide)
  have h10 :
      (replicateGraph 3 (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 1))).avgColorCount <
        (deltaTwoExtremalGraph 10).avgColorCount :=
    avgColorCount_lt_of_iso_triangles_sum_K1_lt_C4 (p := 2) (le_refl 2) Iso.refl eU10
  exact ⟨hP4, hC4, ⟨eC5⟩, hC5_eq, hC6, h7, h10⟩

end Witness

end Papers.arxiv_2105_01120
