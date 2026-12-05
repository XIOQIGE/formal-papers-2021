module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Coudert, André Nusser, Laurent
   Viennot, "Enumeration of Far-Apart Pairs by Decreasing Distance for Faster Hyperbolicity
   Computation", arXiv:2104.12523, https://arxiv.org/abs/2104.12523. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.Rev
public import Papers.arxiv_2104_12523.PrunedBFS

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Time-Space Trade-offs (Appendix A) and Ground Witnesses

This module formalizes Appendix A (`sec:tradeoffs`, `main.tex:889-912`) of Coudert, Nusser, and
Viennot (2021), *Enumeration of Far-Apart Pairs by Decreasing Distance for Faster Hyperbolicity
Computation* (`arXiv:2104.12523`), together with concrete intended-domain ground witnesses.

## Main definitions

* `leftCrossingSet`, `rightCrossingSet`, `storedSet`: the active vertex sets stored at iteration
  `i` under a linear vertex ordering `π : V ≃ Fin (Fintype.card V)` (`main.tex:904`).
* `vertexSepOfOrdering`, `vertexSeparation`: the linear-ordering vertex separation `p(G, π)` and
  its minimum over all vertex orderings (`main.tex:906`).
* `dilation`, `graphBandwidth`: the ordering bandwidth `b(G, π) = max_{uv ∈ E} |π(u) - π(v)|`
  and graph bandwidth `bw(G) = min_π b(G, π)` (`main.tex:911`).

## Main results

* `vertexSeparation_eq_pathwidth`: Kinnersley's equivalence between the linear-ordering vertex
  separation of `main.tex:906` and canonical `SimpleGraph.pathwidth` from
  `PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`.
* `mem_storedSet_iff_rev` and `card_storedSet_le_vertexSep_add_rev`: exact decomposition of the
  stored set at iteration `i` and sharp upper bound
  `|S(G, π, i)| ≤ p(G, π) + p(G, π.trans Fin.revPerm) + 1`.
* `degree_add_one_le_card_storedSet`, `pathwidth_starGraph_eq_one`,
  `starGraph_storedSet_card_at_center`, and `starGraph_refutes_appendixA_pathwidth_bound`:
  formal refutation of the claim at `main.tex:907` that `|S(G, π, i)| ≤ 2 p(G, π) + 1` (and
  `≤ 2 pw(G) + 1` for some ordering), witnessed by every star graph `K_{1, k}` (`k ≥ 3`), which
  has `pw(K_{1, k}) = 1` yet satisfies `|S(K_{1, k}, π, π(0))| = k + 1 > 3` for every ordering `π`.
* `stored_interval_span_le_two_mul_dilation`,
  `card_iterations_storing_le_two_mul_dilation_add_one`,
  `card_storedSet_le_two_mul_dilation_add_one`, and `exists_ordering_bandwidth_storage_bound`:
  the bandwidth storage and live-interval bounds of `main.tex:911`.
* `hyperbolicity_cycleGraph4`, `hyperbolicity_cycleGraph5`, `alg1_and_alg2_cycleGraph4`,
  `alg1_and_alg2_cycleGraph5`, and `cycleGraph4_joint_witness`: unconditional intended-domain
  witnesses on `C₄` (`δ = 1`) and `C₅` (`δ = 1 / 2`).
-/

public section

namespace Papers.arxiv_2104_12523

open SimpleGraph

/-! ### Appendix A: Vertex Separation, Pathwidth, and Bandwidth Storage Trade-offs -/

section AppendixATradeoffs

variable {V : Type*}

/-- Left-crossing vertices at iteration `i` under ordering `π`:
`{u ∈ V | ∃ v, G.Adj u v ∧ π u < i ∧ i ≤ π v}` (`main.tex:904, 906`). -/
noncomputable def leftCrossingSet [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ ∃ v : V, G.Adj u v ∧ π u < i ∧ i ≤ π v

/-- Membership characterization for `leftCrossingSet`. -/
theorem mem_leftCrossingSet [Fintype V] {G : SimpleGraph V}
    {π : V ≃ Fin (Fintype.card V)} {i : Fin (Fintype.card V)} {u : V} :
    u ∈ leftCrossingSet G π i ↔ ∃ v : V, G.Adj u v ∧ π u < i ∧ i ≤ π v := by
  classical
  simp [leftCrossingSet]

/-- Right-crossing vertices at iteration `i` under ordering `π`:
`{v ∈ V | ∃ u, G.Adj u v ∧ π u ≤ i ∧ i ≤ π v}` (`main.tex:904`). -/
noncomputable def rightCrossingSet [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ ∃ u : V, G.Adj u v ∧ π u ≤ i ∧ i ≤ π v

/-- Membership characterization for `rightCrossingSet`. -/
theorem mem_rightCrossingSet [Fintype V] {G : SimpleGraph V}
    {π : V ≃ Fin (Fintype.card V)} {i : Fin (Fintype.card V)} {v : V} :
    v ∈ rightCrossingSet G π i ↔ ∃ u : V, G.Adj u v ∧ π u ≤ i ∧ i ≤ π v := by
  classical
  simp [rightCrossingSet]

/-- Set of vertices whose BFS distance vectors are stored at iteration `i` (`main.tex:904`):
`{u | ∃ uv ∈ E, π(u) < i ≤ π(v)} ∪ {π⁻¹(i)} ∪ {v | ∃ uv ∈ E, π(u) ≤ i ≤ π(v)}`. -/
noncomputable def storedSet [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) : Finset V := by
  classical
  exact leftCrossingSet G π i ∪ {π.symm i} ∪ rightCrossingSet G π i

/-- Membership characterization for `storedSet`. -/
theorem mem_storedSet [Fintype V] {G : SimpleGraph V}
    {π : V ≃ Fin (Fintype.card V)} {i : Fin (Fintype.card V)} {w : V} :
    w ∈ storedSet G π i ↔
      w ∈ leftCrossingSet G π i ∨ w = π.symm i ∨ w ∈ rightCrossingSet G π i := by
  classical
  simp only [storedSet, Finset.mem_union, Finset.mem_singleton]
  tauto

/-- Vertex separation `p(G, π)` of a linear vertex ordering `π` (`main.tex:906`). -/
noncomputable def vertexSepOfOrdering [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) : ℕ :=
  Finset.univ.sup fun i ↦ (leftCrossingSet G π i).card

/-- Every iteration's left-crossing set has size at most `vertexSepOfOrdering G π`. -/
theorem card_leftCrossingSet_le_vertexSepOfOrdering [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) :
    (leftCrossingSet G π i).card ≤ vertexSepOfOrdering G π :=
  Finset.le_sup (f := fun j ↦ (leftCrossingSet G π j).card) (Finset.mem_univ i)

/-- Linear-ordering vertex separation `min_{π ∈ Π(V)} p(G, π)` (`main.tex:906`). -/
noncomputable def vertexSeparation [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ π : V ≃ Fin (Fintype.card V), vertexSepOfOrdering G π ≤ k}

/-- There exists a linear vertex ordering achieving `vertexSeparation G`. -/
theorem exists_ordering_vertexSeparation [Fintype V] (G : SimpleGraph V) :
    ∃ π : V ≃ Fin (Fintype.card V), vertexSepOfOrdering G π = vertexSeparation G := by
  have hne : {k : ℕ | ∃ π : V ≃ Fin (Fintype.card V), vertexSepOfOrdering G π ≤ k}.Nonempty := by
    let e := Fintype.equivFin V
    exact ⟨vertexSepOfOrdering G e, e, le_rfl⟩
  obtain ⟨π, hle⟩ := Nat.sInf_mem hne
  refine ⟨π, le_antisymm hle (Nat.sInf_le ⟨π, le_rfl⟩)⟩

/-- `vertexSeparation G ≤ k` iff some linear ordering has `vertexSepOfOrdering G π ≤ k`. -/
theorem vertexSeparation_le_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    vertexSeparation G ≤ k ↔ ∃ π : V ≃ Fin (Fintype.card V), vertexSepOfOrdering G π ≤ k := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := exists_ordering_vertexSeparation G
    exact ⟨π, hπ.le.trans h⟩
  · intro h
    exact Nat.sInf_le h

/-- **Kinnersley's equivalence** (`main.tex:906`): the linear-ordering vertex separation
`min_{π ∈ Π(V)} p(G, π)` equals canonical `SimpleGraph.pathwidth` from
`PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`. -/
theorem vertexSeparation_eq_pathwidth [Fintype V] (G : SimpleGraph V) :
    vertexSeparation G = G.pathwidth := by
  classical
  by_cases hempty : IsEmpty V
  · have hG : G = ⊥ := by
      ext u; exact hempty.elim u
    have hpw : G.pathwidth = 0 := by
      rw [hG]; exact SimpleGraph.pathwidth_bot
    have hvs : vertexSeparation G = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [vertexSeparation_le_iff]
      refine ⟨Fintype.equivFin V, ?_⟩
      unfold vertexSepOfOrdering
      refine Finset.sup_le fun i _ ↦ ?_
      exact hempty.elim ((Fintype.equivFin V).symm i)
    rw [hvs, hpw]
  · rw [not_isEmpty_iff] at hempty
    apply le_antisymm
    · -- Direction 1: `vertexSeparation G ≤ G.pathwidth` via first-bag ordering.
      rw [vertexSeparation_le_iff]
      set k := G.pathwidth
      have hhas : G.HasPathwidthLe k := SimpleGraph.hasPathwidthLe_pathwidth G
      rw [SimpleGraph.hasPathwidthLe_iff] at hhas
      obtain ⟨m', X', hPD', hwidth'⟩ : ∃ (m' : ℕ) (X' : Fin m' → Set V),
          G.IsPathDecomposition X' ∧ ∀ i : Fin m', (X' i).Finite ∧ (X' i).ncard ≤ k + 1 := by
        obtain ⟨m', X', h⟩ := hhas
        exact ⟨m', X', (SimpleGraph.isPathDecompositionOfWidthLe_iff.mp h).1,
          (SimpleGraph.isPathDecompositionOfWidthLe_iff.mp h).2⟩
      let bagFinset : V → Finset (Fin m') := fun v ↦ Finset.univ.filter fun j : Fin m' ↦ v ∈ X' j
      have hbag_ne : ∀ v : V, (bagFinset v).Nonempty := fun v ↦ by
        obtain ⟨j, hj⟩ := hPD'.exists_mem_of_vertex v
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let firstBag : V → Fin m' := fun v ↦ (bagFinset v).min' (hbag_ne v)
      have hfirst_mem : ∀ v : V, v ∈ X' (firstBag v) := fun v ↦
        (Finset.mem_filter.mp (Finset.min'_mem (bagFinset v) (hbag_ne v))).2
      have hfirst_le : ∀ {v : V} {j : Fin m'}, v ∈ X' j → firstBag v ≤ j := fun {v j} hvj ↦
        Finset.min'_le (bagFinset v) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩)
      -- Order vertices by `(firstBag v, e₀ v)` lexicographically.
      let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      let key : V → Fin m' ×ₗ Fin (Fintype.card V) := fun v ↦ toLex (firstBag v, e₀ v)
      have hkey_inj : Function.Injective key := fun u v huv ↦ by
        have hpair : (firstBag u, e₀ u) = (firstBag v, e₀ v) := toLex.injective huv
        exact e₀.injective (Prod.mk.inj hpair).2
      let img : Finset (Fin m' ×ₗ Fin (Fintype.card V)) := Finset.univ.image key
      have himg_card : img.card = Fintype.card V := by
        rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
      let ordIso : Fin (Fintype.card V) ≃o img := img.orderIsoOfFin himg_card
      let keyEquiv : V ≃ img :=
        { toFun := fun v ↦ ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩
          invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.2)
          left_inv := fun v ↦ by
            have hspec := Classical.choose_spec
              (Finset.mem_image.mp (Finset.mem_image_of_mem key (Finset.mem_univ v)))
            exact hkey_inj hspec.2
          right_inv := fun y ↦ by
            apply Subtype.ext
            exact (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
      let π : V ≃ Fin (Fintype.card V) := keyEquiv.trans ordIso.symm.toEquiv
      have hπ_mono : ∀ {u v : V}, π u ≤ π v → firstBag u ≤ firstBag v := fun {u v} hle ↦ by
        have h1 : ordIso (π u) ≤ ordIso (π v) := ordIso.monotone hle
        have h2 : key u ≤ key v := by
          simpa [π, keyEquiv] using h1
        rcases Prod.Lex.le_iff.mp h2 with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      refine ⟨π, Finset.sup_le fun i _ ↦ ?_⟩
      let w : V := π.symm i
      have hsub : insert w (leftCrossingSet G π i : Set V) ⊆ X' (firstBag w) := by
        intro u hu
        rcases hu with rfl | hu
        · exact hfirst_mem w
        · rw [Finset.mem_coe, mem_leftCrossingSet] at hu
          obtain ⟨v, hadj, hu_lt, hv_ge⟩ := hu
          obtain ⟨b, hub, hvb⟩ := hPD'.exists_bag_of_adj hadj
          have h1 : firstBag u ≤ firstBag w := hπ_mono (by simpa [w] using hu_lt.le)
          have h2 : firstBag w ≤ firstBag v := hπ_mono (by simpa [w] using hv_ge)
          have h3 : firstBag v ≤ b := hfirst_le hvb
          exact hPD'.inter_subset_of_le h1 (h2.trans h3) ⟨hfirst_mem u, hub⟩
      have hw_not_mem : w ∉ leftCrossingSet G π i := by
        rw [mem_leftCrossingSet]
        rintro ⟨_, _, hlt, _⟩
        simp [w] at hlt
      have hcard_le : (leftCrossingSet G π i).card + 1 ≤ (X' (firstBag w)).ncard := by
        have hfin : (X' (firstBag w)).Finite := (hwidth' (firstBag w)).1
        have hnc := Set.ncard_le_ncard hsub hfin
        rw [Set.ncard_insert_of_notMem (by simpa using hw_not_mem) (Finset.finite_toSet _),
          Set.ncard_coe_finset] at hnc
        exact hnc
      have hbag_le : (X' (firstBag w)).ncard ≤ k + 1 := (hwidth' (firstBag w)).2
      omega
    · -- Direction 2: `G.pathwidth ≤ vertexSeparation G` via crossing-set bags.
      obtain ⟨π, hπ⟩ := exists_ordering_vertexSeparation G
      rw [SimpleGraph.pathwidth_le_iff, SimpleGraph.hasPathwidthLe_iff]
      refine ⟨Fintype.card V,
        fun i ↦ insert (π.symm i) (leftCrossingSet G π i : Set V),
        SimpleGraph.isPathDecompositionOfWidthLe_iff.mpr ⟨?_, ?_⟩⟩
      · rw [SimpleGraph.isPathDecomposition_iff]
        refine ⟨Fintype.card_pos, ?_, ?_, ?_⟩
        · ext v
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          exact ⟨π v, Or.inl (by simp)⟩
        · intro u v hadj
          have hne : π u ≠ π v := fun h ↦ hadj.ne (π.injective h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨π v, Or.inr ?_, Or.inl (by simp)⟩
            rw [Finset.mem_coe, mem_leftCrossingSet]
            exact ⟨v, hadj, hlt, le_rfl⟩
          · refine ⟨π u, Or.inl (by simp), Or.inr ?_⟩
            rw [Finset.mem_coe, mem_leftCrossingSet]
            exact ⟨u, hadj.symm, hgt, le_rfl⟩
        · intro i j l hij hjl w ⟨hwi, hwl⟩
          have hw_le_i : π w ≤ i := by
            rcases hwi with rfl | hwi
            · simp
            · rw [Finset.mem_coe, mem_leftCrossingSet] at hwi
              obtain ⟨_, _, hlt, _⟩ := hwi
              exact hlt.le
          have hw_le_j : π w ≤ j := hw_le_i.trans hij
          rcases eq_or_lt_of_le hw_le_j with heq | hlt
          · exact Or.inl (by rw [← heq]; simp)
          · rcases hwl with rfl | hwl
            · exfalso
              simp only [Equiv.apply_symm_apply] at hlt
              exact not_lt_of_ge hjl hlt
            · rw [Finset.mem_coe, mem_leftCrossingSet] at hwl
              obtain ⟨v, hadj, _, hv_ge⟩ := hwl
              refine Or.inr ?_
              rw [Finset.mem_coe, mem_leftCrossingSet]
              exact ⟨v, hadj, hlt, hjl.trans hv_ge⟩
      · intro i
        refine ⟨Set.toFinite _, ?_⟩
        have hle := Set.ncard_insert_le (π.symm i) (leftCrossingSet G π i : Set V)
        rw [Set.ncard_coe_finset] at hle
        have hsep := card_leftCrossingSet_le_vertexSepOfOrdering G π i
        omega

/-- Exact membership decomposition of `storedSet G π i` (`main.tex:904`): the right-crossing set
modulo `π.symm i` is the left-crossing set of the reversed ordering `π.trans Fin.revPerm` at
`Fin.revPerm i`. -/
theorem mem_storedSet_iff_rev [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) (w : V) :
    w ∈ storedSet G π i ↔
      w ∈ leftCrossingSet G π i ∨ w = π.symm i ∨
        w ∈ leftCrossingSet G (π.trans Fin.revPerm) (Fin.revPerm i) := by
  simp only [mem_storedSet, mem_leftCrossingSet, mem_rightCrossingSet]
  constructor
  · rintro (hl | rfl | hr)
    · exact Or.inl hl
    · exact Or.inr (Or.inl rfl)
    · by_cases hwi : w = π.symm i
      · exact Or.inr (Or.inl hwi)
      · obtain ⟨u, hadj, hu_le, hw_ge⟩ := hr
        have hw_gt : i < π w := lt_of_le_of_ne hw_ge fun heq ↦
          hwi (by rw [heq]; simp)
        refine Or.inr (Or.inr ⟨u, hadj.symm, ?_, ?_⟩)
        · simp only [Equiv.trans_apply, Fin.revPerm_apply]
          exact Fin.rev_lt_rev.mpr hw_gt
        · simp only [Equiv.trans_apply, Fin.revPerm_apply]
          exact Fin.rev_le_rev.mpr hu_le
  · rintro (hl | rfl | hr)
    · exact Or.inl hl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨u, hadj, hw_rev_lt, hu_rev_ge⟩ := hr
      simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
        Fin.rev_le_rev] at hw_rev_lt hu_rev_ge
      exact Or.inr (Or.inr ⟨u, hadj.symm, hu_rev_ge, hw_rev_lt.le⟩)

/-- **Sharp repaired storage bound for Appendix A (`main.tex:904-907`)**: at every iteration `i`
under any ordering `π`, the number of stored distance vectors is at most
`p(G, π) + p(G, π.trans Fin.revPerm) + 1`. -/
theorem card_storedSet_le_vertexSep_add_rev [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) :
    (storedSet G π i).card ≤
      vertexSepOfOrdering G π + vertexSepOfOrdering G (π.trans Fin.revPerm) + 1 := by
  classical
  have heq : storedSet G π i =
      leftCrossingSet G π i ∪ {π.symm i} ∪
        leftCrossingSet G (π.trans Fin.revPerm) (Fin.revPerm i) := by
    ext w
    simp only [mem_storedSet_iff_rev, Finset.mem_union, Finset.mem_singleton]
    tauto
  rw [heq]
  have h1 := Finset.card_union_le
    (leftCrossingSet G π i ∪ {π.symm i})
    (leftCrossingSet G (π.trans Fin.revPerm) (Fin.revPerm i))
  have h2 := Finset.card_union_le (leftCrossingSet G π i) ({π.symm i} : Finset V)
  have h3 : ({π.symm i} : Finset V).card = 1 := Finset.card_singleton _
  have h4 := card_leftCrossingSet_le_vertexSepOfOrdering G π i
  have h5 := card_leftCrossingSet_le_vertexSepOfOrdering G (π.trans Fin.revPerm) (Fin.revPerm i)
  omega

/-- Universal closed-neighborhood lower bound on `storedSet G π i`: at iteration `i`, the stored
set always contains `π⁻¹(i)` together with all of its neighbors in `G`. -/
theorem closedNeighborhood_subset_storedSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) :
    insert (π.symm i) (G.neighborFinset (π.symm i)) ⊆ storedSet G π i := by
  intro w hw
  rw [Finset.mem_insert] at hw
  rw [mem_storedSet]
  rcases hw with rfl | hw
  · exact Or.inr (Or.inl rfl)
  · rw [SimpleGraph.mem_neighborFinset] at hw
    have hne : π w ≠ i := fun heq ↦ hw.ne.symm (by rw [← heq]; simp)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Or.inl ?_
      rw [mem_leftCrossingSet]
      exact ⟨π.symm i, hw.symm, hlt, by simp⟩
    · refine Or.inr (Or.inr ?_)
      rw [mem_rightCrossingSet]
      exact ⟨π.symm i, hw, by simp, hgt.le⟩

/-- At every iteration `i` under every ordering `π`, at least `deg_G(π⁻¹(i)) + 1` vertices are
stored in `storedSet G π i`. -/
theorem degree_add_one_le_card_storedSet [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) :
    G.degree (π.symm i) + 1 ≤ (storedSet G π i).card := by
  classical
  have hsub := closedNeighborhood_subset_storedSet G π i
  have hnotmem : π.symm i ∉ G.neighborFinset (π.symm i) := by
    simp [SimpleGraph.mem_neighborFinset]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact hcard

/-- Every star graph `K_{1, k}` (`SimpleGraph.starGraph (0 : Fin (k + 1))`) with `k ≥ 1` has
canonical pathwidth `1`. -/
theorem pathwidth_starGraph_eq_one {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.starGraph (0 : Fin (k + 1))).pathwidth = 1 := by
  apply le_antisymm
  · have hstep := SimpleGraph.pathwidth_le_induce_compl_singleton_add_one
      (SimpleGraph.starGraph (0 : Fin (k + 1))) 0
    have hind : (SimpleGraph.starGraph (0 : Fin (k + 1))).induce
        ({0}ᶜ : Set (Fin (k + 1))) = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj, SimpleGraph.bot_adj,
        iff_false, not_and, not_or]
      intro _
      exact ⟨hu, hv⟩
    rw [hind, SimpleGraph.pathwidth_bot] at hstep
    exact hstep
  · by_contra hlt
    have hzero : (SimpleGraph.starGraph (0 : Fin (k + 1))).pathwidth = 0 := by omega
    rw [SimpleGraph.pathwidth_eq_zero_iff] at hzero
    have hadj : (SimpleGraph.starGraph (0 : Fin (k + 1))).Adj 0 ⟨1, by omega⟩ := by
      rw [SimpleGraph.starGraph_adj_center_iff]
      exact Fin.ext_iff.ne.mpr (by dsimp; omega)
    rw [hzero] at hadj
    exact hadj

/-- Every star graph `K_{1, k}` (`k ≥ 1`) has linear-ordering vertex separation `1`. -/
theorem vertexSeparation_starGraph_eq_one {k : ℕ} (hk : 1 ≤ k) :
    vertexSeparation (SimpleGraph.starGraph (0 : Fin (k + 1))) = 1 := by
  rw [vertexSeparation_eq_pathwidth, pathwidth_starGraph_eq_one hk]

/-- For EVERY linear ordering `π` of `K_{1, k}`, at the center's iteration `i = π 0`, the stored
set `storedSet (starGraph 0) π (π 0)` contains all `k + 1` vertices. -/
theorem starGraph_storedSet_card_at_center {k : ℕ}
    (π : Fin (k + 1) ≃ Fin (Fintype.card (Fin (k + 1)))) :
    (storedSet (SimpleGraph.starGraph (0 : Fin (k + 1))) π (π 0)).card = k + 1 := by
  apply le_antisymm
  · simpa using Finset.card_le_univ (storedSet (SimpleGraph.starGraph (0 : Fin (k + 1))) π (π 0))
  · have hdeg := degree_add_one_le_card_storedSet
      (SimpleGraph.starGraph (0 : Fin (k + 1))) π (π 0)
    rw [Equiv.symm_apply_apply, SimpleGraph.degree_starGraph_center] at hdeg
    have hcard : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin (k + 1)
    omega

/-- **Refutation of the Appendix A pathwidth storage claim (`main.tex:907`)**:
for every `k ≥ 3`, the star graph `G = K_{1, k}` (`SimpleGraph.starGraph (0 : Fin (k + 1))`) is a
finite connected tree with `G.pathwidth = vertexSeparation G = 1`, yet:
1. for **every** linear ordering `π`, there exists an iteration `i` where
   `2 * G.pathwidth + 1 < (storedSet G π i).card` (namely `3 < k + 1`); and
2. for the pathwidth-optimal ordering `π₀` (placing the center `0` first, achieving
   `vertexSepOfOrdering G π₀ = 1 = G.pathwidth`), at iteration `i = π₀ 0`,
   `2 * vertexSepOfOrdering G π₀ + 1 < (storedSet G π₀ i).card`. -/
theorem starGraph_refutes_appendixA_pathwidth_bound {k : ℕ} (hk : 3 ≤ k) :
    let G := SimpleGraph.starGraph (0 : Fin (k + 1))
    G.IsTree ∧ G.pathwidth = 1 ∧ vertexSeparation G = 1 ∧
      (∀ π : Fin (k + 1) ≃ Fin (Fintype.card (Fin (k + 1))),
        ∃ i : Fin (Fintype.card (Fin (k + 1))),
          2 * G.pathwidth + 1 < (storedSet G π i).card) ∧
      (∃ π : Fin (k + 1) ≃ Fin (Fintype.card (Fin (k + 1))),
        vertexSepOfOrdering G π = G.pathwidth ∧
        ∃ i : Fin (Fintype.card (Fin (k + 1))),
          2 * vertexSepOfOrdering G π + 1 < (storedSet G π i).card) := by
  intro G
  have htree : G.IsTree := SimpleGraph.isTree_starGraph 0
  have hpw : G.pathwidth = 1 := pathwidth_starGraph_eq_one (by omega)
  have hvs : vertexSeparation G = 1 := vertexSeparation_starGraph_eq_one (by omega)
  refine ⟨htree, hpw, hvs, ?_, ?_⟩
  · intro π
    refine ⟨π 0, ?_⟩
    rw [hpw, starGraph_storedSet_card_at_center]
    omega
  · let π₀ : Fin (k + 1) ≃ Fin (Fintype.card (Fin (k + 1))) :=
      (Fin.castOrderIso (Fintype.card_fin (k + 1)).symm).toEquiv
    have hsep_le : vertexSepOfOrdering G π₀ ≤ 1 := by
      unfold vertexSepOfOrdering
      refine Finset.sup_le fun i _ ↦ ?_
      have hsub : leftCrossingSet G π₀ i ⊆ {0} := by
        intro u hu
        rw [mem_leftCrossingSet] at hu
        rw [Finset.mem_singleton]
        obtain ⟨v, hadj, hu_lt, hv_ge⟩ := hu
        rw [SimpleGraph.starGraph_adj] at hadj
        rcases hadj.2 with rfl | rfl
        · rfl
        · exfalso
          have h0 : (π₀ 0).val = 0 := by simp [π₀]
          have hlt_val : (π₀ u).val < (π₀ 0).val := lt_of_lt_of_le hu_lt hv_ge
          omega
      exact (Finset.card_le_card hsub).trans (by simp)
    have hsep_ge : 1 ≤ vertexSepOfOrdering G π₀ := by
      have hle : vertexSeparation G ≤ vertexSepOfOrdering G π₀ :=
        vertexSeparation_le_iff.mpr ⟨π₀, le_rfl⟩
      omega
    have hsep_eq : vertexSepOfOrdering G π₀ = G.pathwidth := by omega
    refine ⟨π₀, hsep_eq, π₀ 0, ?_⟩
    rw [hsep_eq, hpw, starGraph_storedSet_card_at_center]
    omega

/-- Ordering bandwidth (dilation) `b(G, π) = max_{uv ∈ E} |π(u) - π(v)|` (`main.tex:911`). -/
noncomputable def dilation [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) : ℕ := by
  classical
  exact Finset.univ.sup fun p : V × V ↦
    if G.Adj p.1 p.2 then Int.natAbs ((π p.1 : ℤ) - (π p.2 : ℤ)) else 0

/-- Every edge `{u, v}` has index gap at most `dilation G π`. -/
theorem natAbs_sub_le_dilation [Fintype V] {G : SimpleGraph V}
    (π : V ≃ Fin (Fintype.card V)) {u v : V} (hadj : G.Adj u v) :
    Int.natAbs ((π u : ℤ) - (π v : ℤ)) ≤ dilation G π := by
  classical
  have hle := Finset.le_sup (f := fun p : V × V ↦
    if G.Adj p.1 p.2 then Int.natAbs ((π p.1 : ℤ) - (π p.2 : ℤ)) else 0)
    (Finset.mem_univ (u, v))
  simpa [dilation, hadj] using hle

/-- Graph bandwidth `bw(G) = min_{π ∈ Π(V)} b(G, π)` (`main.tex:911`). -/
noncomputable def graphBandwidth [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {b : ℕ | ∃ π : V ≃ Fin (Fintype.card V), dilation G π ≤ b}

/-- There exists a linear ordering achieving `graphBandwidth G`. -/
theorem exists_ordering_graphBandwidth [Fintype V] (G : SimpleGraph V) :
    ∃ π : V ≃ Fin (Fintype.card V), dilation G π = graphBandwidth G := by
  have hne : {b : ℕ | ∃ π : V ≃ Fin (Fintype.card V), dilation G π ≤ b}.Nonempty := by
    let e := Fintype.equivFin V
    exact ⟨dilation G e, e, le_rfl⟩
  obtain ⟨π, hle⟩ := Nat.sInf_mem hne
  exact ⟨π, le_antisymm hle (Nat.sInf_le ⟨π, le_rfl⟩)⟩

/-- Whenever vertex `u` is stored at iteration `i`, we have `|i - π(u)| ≤ dilation G π`. -/
theorem natAbs_sub_le_dilation_of_mem_storedSet [Fintype V] {G : SimpleGraph V}
    {π : V ≃ Fin (Fintype.card V)} {i : Fin (Fintype.card V)} {u : V}
    (hu : u ∈ storedSet G π i) :
    Int.natAbs ((i : ℤ) - (π u : ℤ)) ≤ dilation G π := by
  rw [mem_storedSet] at hu
  rcases hu with hl | rfl | hr
  · rw [mem_leftCrossingSet] at hl
    obtain ⟨v, hadj, hu_lt, hv_ge⟩ := hl
    have hd := natAbs_sub_le_dilation π hadj
    have h1 : (π u).val < i.val := hu_lt
    have h2 : i.val ≤ (π v).val := hv_ge
    omega
  · simp
  · rw [mem_rightCrossingSet] at hr
    obtain ⟨v, hadj, hv_le, hu_ge⟩ := hr
    have hd := natAbs_sub_le_dilation π hadj
    have h1 : (π v).val ≤ i.val := hv_le
    have h2 : i.val ≤ (π u).val := hu_ge
    omega

/-- Any two iterations `i, j` at which vertex `u` is stored are at most `2 * b(G, π)` apart. -/
theorem stored_interval_span_le_two_mul_dilation [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (u : V) {i j : Fin (Fintype.card V)}
    (hi : u ∈ storedSet G π i) (hj : u ∈ storedSet G π j) :
    Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 2 * dilation G π := by
  have h1 := natAbs_sub_le_dilation_of_mem_storedSet hi
  have h2 := natAbs_sub_le_dilation_of_mem_storedSet hj
  omega

/-- The set of iterations `i` during which vertex `u`'s distance vector is stored under `π`. -/
noncomputable def storingIterations [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (u : V) : Finset (Fin (Fintype.card V)) := by
  classical
  exact Finset.univ.filter fun i : Fin (Fintype.card V) ↦ u ∈ storedSet G π i

/-- Membership characterization for `storingIterations`. -/
theorem mem_storingIterations [Fintype V] {G : SimpleGraph V}
    {π : V ≃ Fin (Fintype.card V)} {u : V} {i : Fin (Fintype.card V)} :
    i ∈ storingIterations G π u ↔ u ∈ storedSet G π i := by
  classical
  simp [storingIterations]

/-- **Bandwidth live-interval bound (`main.tex:911`)**: under ordering `π`, distances from each
vertex `u` are stored for at most `2 * b(G, π) + 1` iterations. -/
theorem card_iterations_storing_le_two_mul_dilation_add_one [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (u : V) :
    (storingIterations G π u).card ≤ 2 * dilation G π + 1 := by
  classical
  let b := dilation G π
  let lo : ℕ := (π u).val - b
  let hi : ℕ := (π u).val + b
  have hsub : (storingIterations G π u).image Fin.val ⊆ Finset.Icc lo hi := by
    intro k hk
    obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hk
    have hu : u ∈ storedSet G π i := mem_storingIterations.mp hi_mem
    have hd := natAbs_sub_le_dilation_of_mem_storedSet hu
    rw [Finset.mem_Icc]
    dsimp only [lo, hi, b]
    omega
  have hcard_eq : ((storingIterations G π u).image Fin.val).card =
      (storingIterations G π u).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have hcard_le := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
  rw [hcard_eq] at hcard_le
  dsimp only [lo, hi, b] at hcard_le
  omega

/-- **Bandwidth per-iteration storage bound**: under ordering `π`, at every iteration `i` the
stored set `storedSet G π i` has cardinality at most `2 * b(G, π) + 1`. -/
theorem card_storedSet_le_two_mul_dilation_add_one [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (i : Fin (Fintype.card V)) :
    (storedSet G π i).card ≤ 2 * dilation G π + 1 := by
  classical
  let b := dilation G π
  let lo : ℕ := i.val - b
  let hi : ℕ := i.val + b
  have hsub : (storedSet G π i).image (fun u ↦ (π u).val) ⊆ Finset.Icc lo hi := by
    intro k hk
    obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hk
    have hd := natAbs_sub_le_dilation_of_mem_storedSet hu_mem
    rw [Finset.mem_Icc]
    dsimp only [lo, hi, b]
    omega
  have hinj : Function.Injective (fun u : V ↦ (π u).val) :=
    Fin.val_injective.comp π.injective
  have hcard_eq : ((storedSet G π i).image (fun u ↦ (π u).val)).card = (storedSet G π i).card :=
    Finset.card_image_of_injective _ hinj
  have hcard_le := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
  rw [hcard_eq] at hcard_le
  dsimp only [lo, hi, b] at hcard_le
  omega

/-- **Optimal-bandwidth storage theorem (`main.tex:911`)**: there exists a vertex ordering `π`
such that every vertex's distances are stored for at most `2 * bw(G) + 1` iterations and at most
`2 * bw(G) + 1` vertices are stored at any iteration. -/
theorem exists_ordering_bandwidth_storage_bound [Fintype V] (G : SimpleGraph V) :
    ∃ π : V ≃ Fin (Fintype.card V),
      (∀ u : V, (storingIterations G π u).card ≤ 2 * graphBandwidth G + 1) ∧
      (∀ i : Fin (Fintype.card V), (storedSet G π i).card ≤ 2 * graphBandwidth G + 1) := by
  obtain ⟨π, hπ⟩ := exists_ordering_graphBandwidth G
  refine ⟨π, fun u ↦ ?_, fun i ↦ ?_⟩
  · rw [← hπ]; exact card_iterations_storing_le_two_mul_dilation_add_one G π u
  · rw [← hπ]; exact card_storedSet_le_two_mul_dilation_add_one G π i

end AppendixATradeoffs

/-! ### Concrete Intended-Domain Ground Witnesses and Joint Non-Vacuity -/

section GroundWitnesses

/-- Exact distance formula in the `4`-cycle `cycleGraph 4`. -/
theorem dist_cycleGraph4_eq (u v : Fin 4) :
    (SimpleGraph.cycleGraph 4).dist u v =
      if u = v then 0 else if (SimpleGraph.cycleGraph 4).Adj u v then 1 else 2 := by
  have hconn : (SimpleGraph.cycleGraph 4).Connected := SimpleGraph.connected_cycleGraph_add_one
  split_ifs with h1 h2
  · subst h1; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr h2
  · have hge2 : 2 ≤ (SimpleGraph.cycleGraph 4).dist u v := by
      have hne0 : (SimpleGraph.cycleGraph 4).dist u v ≠ 0 :=
        SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.not.mpr (by
          push Not; exact ⟨h1, hconn u v⟩)
      have hne1 : (SimpleGraph.cycleGraph 4).dist u v ≠ 1 :=
        mt SimpleGraph.dist_eq_one_iff_adj.mp h2
      omega
    have hle2 : (SimpleGraph.cycleGraph 4).dist u v ≤ 2 := by
      have hadj1 : (SimpleGraph.cycleGraph 4).Adj u (u + 1) := by
        rw [SimpleGraph.cycleGraph_adj]; right; simp
      have hstep2 : ∀ a b : Fin 4, a ≠ b → ¬(SimpleGraph.cycleGraph 4).Adj a b →
          (SimpleGraph.cycleGraph 4).Adj (a + 1) b := by decide
      have hadj2 : (SimpleGraph.cycleGraph 4).Adj (u + 1) v := hstep2 u v h1 h2
      exact (SimpleGraph.dist_le
        (SimpleGraph.Walk.cons hadj1
          (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil))).trans (by simp)
    omega

/-- Exact hyperbolicity of `cycleGraph 4`: `twiceHyperbolicity = 2` and `hyperbolicity = 1`. -/
theorem twiceHyperbolicity_cycleGraph4 :
    twiceHyperbolicity (SimpleGraph.cycleGraph 4) = 2 := by
  apply le_antisymm
  · obtain ⟨u, v, x, y, hmax⟩ :=
      exists_twiceDeltaFour_eq_twiceHyperbolicity (SimpleGraph.cycleGraph 4)
    rw [← hmax, twiceDeltaFour_le_iff, fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq]
    clear hmax
    simp only [dist_cycleGraph4_eq]
    revert u v x y
    decide
  · have h0213 : twiceDeltaFour (SimpleGraph.cycleGraph 4) 0 2 1 3 = 2 := by
      have h12 : fourPointSum₂ (SimpleGraph.cycleGraph 4) 0 2 1 3 ≤
          fourPointSum₁ (SimpleGraph.cycleGraph 4) 0 2 1 3 := by
        rw [fourPointSum₁_eq, fourPointSum₂_eq]
        simp only [dist_cycleGraph4_eq]; decide
      have h13 : fourPointSum₃ (SimpleGraph.cycleGraph 4) 0 2 1 3 ≤
          fourPointSum₁ (SimpleGraph.cycleGraph 4) 0 2 1 3 := by
        rw [fourPointSum₁_eq, fourPointSum₃_eq]
        simp only [dist_cycleGraph4_eq]; decide
      rw [twiceDeltaFour_eq_of_sum₁_max h12 h13, fourPointSum₁_eq, fourPointSum₂_eq,
        fourPointSum₃_eq]
      simp only [dist_cycleGraph4_eq]; decide
    exact h0213 ▸ twiceDeltaFour_le_twiceHyperbolicity (SimpleGraph.cycleGraph 4) 0 2 1 3

/-- The `4`-cycle has exact Gromov hyperbolicity `1`. -/
theorem hyperbolicity_cycleGraph4 :
    hyperbolicity (SimpleGraph.cycleGraph 4) = 1 := by
  rw [hyperbolicity_eq_twiceHyperbolicity_div_two, twiceHyperbolicity_cycleGraph4]
  norm_num

/-- Both Algorithm 1 (`borassiHyperbolicity`) and Algorithm 2 (`coudertNusserViennotHyperbolicity`)
evaluate to `1` on `cycleGraph 4`. -/
theorem alg1_and_alg2_cycleGraph4 :
    borassiHyperbolicity (SimpleGraph.cycleGraph 4)
        (enumerateFarApartPairs (SimpleGraph.cycleGraph 4)) 0 = 1 ∧
      coudertNusserViennotHyperbolicity (SimpleGraph.cycleGraph 4) 0 0 2 = 1 := by
  have hconn : (SimpleGraph.cycleGraph 4).Connected := SimpleGraph.connected_cycleGraph_add_one
  refine ⟨?_, ?_⟩
  · rw [borassiHyperbolicity_enumerateFarApartPairs_eq hconn, hyperbolicity_cycleGraph4]
  · rw [coudertNusserViennotHyperbolicity_eq_hyperbolicity hconn 0
      (by rw [hyperbolicity_cycleGraph4]; norm_num) 2, hyperbolicity_cycleGraph4]

/-- Exact distance formula in the `5`-cycle `cycleGraph 5`. -/
theorem dist_cycleGraph5_eq (u v : Fin 5) :
    (SimpleGraph.cycleGraph 5).dist u v =
      if u = v then 0 else if (SimpleGraph.cycleGraph 5).Adj u v then 1 else 2 := by
  have hconn : (SimpleGraph.cycleGraph 5).Connected := SimpleGraph.connected_cycleGraph_add_one
  split_ifs with h1 h2
  · subst h1; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr h2
  · have hge2 : 2 ≤ (SimpleGraph.cycleGraph 5).dist u v := by
      have hne0 : (SimpleGraph.cycleGraph 5).dist u v ≠ 0 :=
        SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.not.mpr (by
          push Not; exact ⟨h1, hconn u v⟩)
      have hne1 : (SimpleGraph.cycleGraph 5).dist u v ≠ 1 :=
        mt SimpleGraph.dist_eq_one_iff_adj.mp h2
      omega
    have hle2 : (SimpleGraph.cycleGraph 5).dist u v ≤ 2 := by
      by_cases hm : (SimpleGraph.cycleGraph 5).Adj (u + 1) v
      · have hadj1 : (SimpleGraph.cycleGraph 5).Adj u (u + 1) := by
          rw [SimpleGraph.cycleGraph_adj]; right; simp
        exact (SimpleGraph.dist_le
          (SimpleGraph.Walk.cons hadj1
            (SimpleGraph.Walk.cons hm SimpleGraph.Walk.nil))).trans (by simp)
      · have hadj1 : (SimpleGraph.cycleGraph 5).Adj u (u - 1) := by
          rw [SimpleGraph.cycleGraph_adj]; left; simp
        have hstep2 : ∀ a b : Fin 5, a ≠ b → ¬(SimpleGraph.cycleGraph 5).Adj a b →
            ¬(SimpleGraph.cycleGraph 5).Adj (a + 1) b →
            (SimpleGraph.cycleGraph 5).Adj (a - 1) b := by decide
        have hadj2 : (SimpleGraph.cycleGraph 5).Adj (u - 1) v := hstep2 u v h1 h2 hm
        exact (SimpleGraph.dist_le
          (SimpleGraph.Walk.cons hadj1
            (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil))).trans (by simp)
    omega

/-- Exact hyperbolicity of `cycleGraph 5`: `twiceHyperbolicity = 1` (witnessing genuine
half-integer hyperbolicity `δ(C₅) = 1 / 2`). -/
theorem twiceHyperbolicity_cycleGraph5 :
    twiceHyperbolicity (SimpleGraph.cycleGraph 5) = 1 := by
  apply le_antisymm
  · obtain ⟨u, v, x, y, hmax⟩ :=
      exists_twiceDeltaFour_eq_twiceHyperbolicity (SimpleGraph.cycleGraph 5)
    rw [← hmax, twiceDeltaFour_le_iff, fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq]
    have hle2 : ∀ a b : Fin 5, (SimpleGraph.cycleGraph 5).dist a b ≤ 2 := fun a b ↦ by
      rw [dist_cycleGraph5_eq]; split_ifs <;> omega
    have hno_k22 : ∀ a b c d : Fin 5,
        (SimpleGraph.cycleGraph 5).dist a b = 2 →
        (SimpleGraph.cycleGraph 5).dist c d = 2 →
        (SimpleGraph.cycleGraph 5).dist a c + (SimpleGraph.cycleGraph 5).dist b d ≤ 2 →
        (SimpleGraph.cycleGraph 5).dist a d + (SimpleGraph.cycleGraph 5).dist b c ≤ 2 →
        False := by
      intro a b c d hab hcd h1 h2
      have hne_ac : a ≠ c := by
        rintro rfl
        have hc := (SimpleGraph.cycleGraph 5).dist_comm (u := b) (v := a)
        omega
      have hne_bd : b ≠ d := by
        rintro rfl
        have hc := (SimpleGraph.cycleGraph 5).dist_comm (u := b) (v := c)
        omega
      have hne_ad : a ≠ d := by
        rintro rfl
        have hc1 := (SimpleGraph.cycleGraph 5).dist_comm (u := a) (v := c)
        have hc2 := (SimpleGraph.cycleGraph 5).dist_comm (u := b) (v := a)
        omega
      have hne_bc : b ≠ c := by
        rintro rfl
        omega
      have hpos : ∀ p q : Fin 5, p ≠ q → 1 ≤ (SimpleGraph.cycleGraph 5).dist p q := fun p q h ↦ by
        rw [dist_cycleGraph5_eq]; split_ifs <;> omega
      have hac1 : (SimpleGraph.cycleGraph 5).Adj a c := by
        have h1' := hpos a c hne_ac; have h2' := hpos b d hne_bd
        exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      have hbd1 : (SimpleGraph.cycleGraph 5).Adj b d := by
        have h1' := hpos a c hne_ac; have h2' := hpos b d hne_bd
        exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      have had1 : (SimpleGraph.cycleGraph 5).Adj a d := by
        have h1' := hpos a d hne_ad; have h2' := hpos b c hne_bc
        exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      have hbc1 : (SimpleGraph.cycleGraph 5).Adj b c := by
        have h1' := hpos a d hne_ad; have h2' := hpos b c hne_bc
        exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      have hne_ab : a ≠ b := by
        rintro rfl; rw [SimpleGraph.dist_self] at hab; omega
      have hne_cd : c ≠ d := by
        rintro rfl; rw [SimpleGraph.dist_self] at hcd; omega
      have hdec : ∀ a b c d : Fin 5, a ≠ b → c ≠ d →
          (SimpleGraph.cycleGraph 5).Adj a c → (SimpleGraph.cycleGraph 5).Adj b d →
          (SimpleGraph.cycleGraph 5).Adj a d → (SimpleGraph.cycleGraph 5).Adj b c → False := by
        decide
      exact hdec a b c d hne_ab hne_cd hac1 hbd1 had1 hbc1
    have hconn : (SimpleGraph.cycleGraph 5).Connected := SimpleGraph.connected_cycleGraph_add_one
    have hcase : ∀ a b c d : Fin 5,
        fourPointSum₂ (SimpleGraph.cycleGraph 5) a b c d ≤
          fourPointSum₁ (SimpleGraph.cycleGraph 5) a b c d →
        fourPointSum₃ (SimpleGraph.cycleGraph 5) a b c d ≤
          fourPointSum₁ (SimpleGraph.cycleGraph 5) a b c d →
        fourPointSum₁ (SimpleGraph.cycleGraph 5) a b c d -
          max (fourPointSum₂ (SimpleGraph.cycleGraph 5) a b c d)
            (fourPointSum₃ (SimpleGraph.cycleGraph 5) a b c d) ≤ 1 := by
      intro a b c d h12 h13
      by_contra hgt
      have hmin := twiceDeltaFour_le_min_of_sum₁_max hconn h12 h13
      rw [twiceDeltaFour_eq_of_sum₁_max h12 h13] at hmin
      have ha := hle2 a b; have hb := hle2 c d
      have h1 : (SimpleGraph.cycleGraph 5).dist a b = 2 := by omega
      have h2 : (SimpleGraph.cycleGraph 5).dist c d = 2 := by omega
      rw [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at hgt
      exact hno_k22 a b c d h1 h2 (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · by_cases hle : max ((SimpleGraph.cycleGraph 5).dist u x + (SimpleGraph.cycleGraph 5).dist v y)
          ((SimpleGraph.cycleGraph 5).dist u y + (SimpleGraph.cycleGraph 5).dist v x) ≤
          (SimpleGraph.cycleGraph 5).dist u v + (SimpleGraph.cycleGraph 5).dist x y
      · have h := hcase u v x y (by rw [fourPointSum₁_eq, fourPointSum₂_eq]; omega)
          (by rw [fourPointSum₁_eq, fourPointSum₃_eq]; omega)
        rw [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h; omega
      · omega
    · by_cases hle : max ((SimpleGraph.cycleGraph 5).dist u v + (SimpleGraph.cycleGraph 5).dist x y)
          ((SimpleGraph.cycleGraph 5).dist u y + (SimpleGraph.cycleGraph 5).dist v x) ≤
          (SimpleGraph.cycleGraph 5).dist u x + (SimpleGraph.cycleGraph 5).dist v y
      · have hc := (SimpleGraph.cycleGraph 5).dist_comm (u := v) (v := x)
        have h := hcase u x v y (by rw [fourPointSum₁_eq, fourPointSum₂_eq]; omega)
          (by rw [fourPointSum₁_eq, fourPointSum₃_eq]; omega)
        rw [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h; omega
      · omega
    · by_cases hle : max ((SimpleGraph.cycleGraph 5).dist u v + (SimpleGraph.cycleGraph 5).dist x y)
          ((SimpleGraph.cycleGraph 5).dist u x + (SimpleGraph.cycleGraph 5).dist v y) ≤
          (SimpleGraph.cycleGraph 5).dist u y + (SimpleGraph.cycleGraph 5).dist v x
      · have hc1 := (SimpleGraph.cycleGraph 5).dist_comm (u := v) (v := y)
        have hc2 := (SimpleGraph.cycleGraph 5).dist_comm (u := x) (v := y)
        have h := hcase u y v x (by rw [fourPointSum₁_eq, fourPointSum₂_eq]; omega)
          (by rw [fourPointSum₁_eq, fourPointSum₃_eq]; omega)
        rw [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h; omega
      · omega
  · have h0213 : twiceDeltaFour (SimpleGraph.cycleGraph 5) 0 2 1 3 = 1 := by
      have h12 : fourPointSum₂ (SimpleGraph.cycleGraph 5) 0 2 1 3 ≤
          fourPointSum₁ (SimpleGraph.cycleGraph 5) 0 2 1 3 := by
        rw [fourPointSum₁_eq, fourPointSum₂_eq]
        simp only [dist_cycleGraph5_eq]; decide
      have h13 : fourPointSum₃ (SimpleGraph.cycleGraph 5) 0 2 1 3 ≤
          fourPointSum₁ (SimpleGraph.cycleGraph 5) 0 2 1 3 := by
        rw [fourPointSum₁_eq, fourPointSum₃_eq]
        simp only [dist_cycleGraph5_eq]; decide
      rw [twiceDeltaFour_eq_of_sum₁_max h12 h13, fourPointSum₁_eq, fourPointSum₂_eq,
        fourPointSum₃_eq]
      simp only [dist_cycleGraph5_eq]; decide
    exact h0213 ▸ twiceDeltaFour_le_twiceHyperbolicity (SimpleGraph.cycleGraph 5) 0 2 1 3

/-- The `5`-cycle has exact half-integer Gromov hyperbolicity `1 / 2`. -/
theorem hyperbolicity_cycleGraph5 :
    hyperbolicity (SimpleGraph.cycleGraph 5) = 1 / 2 := by
  rw [hyperbolicity_eq_twiceHyperbolicity_div_two, twiceHyperbolicity_cycleGraph5]
  norm_num

/-- Both Algorithm 1 and Algorithm 2 evaluate to `1 / 2` on `cycleGraph 5`. -/
theorem alg1_and_alg2_cycleGraph5 :
    borassiHyperbolicity (SimpleGraph.cycleGraph 5)
        (enumerateFarApartPairs (SimpleGraph.cycleGraph 5)) 0 = 1 / 2 ∧
      coudertNusserViennotHyperbolicity (SimpleGraph.cycleGraph 5) 0 0 2 = 1 / 2 := by
  have hconn : (SimpleGraph.cycleGraph 5).Connected := SimpleGraph.connected_cycleGraph_add_one
  refine ⟨?_, ?_⟩
  · rw [borassiHyperbolicity_enumerateFarApartPairs_eq hconn, hyperbolicity_cycleGraph5]
  · rw [coudertNusserViennotHyperbolicity_eq_hyperbolicity hconn 0
      (by rw [hyperbolicity_cycleGraph5]; norm_num) 2, hyperbolicity_cycleGraph5]

/-- **Joint intended-domain non-vacuity witness** on `cycleGraph 4`: simultaneously inhabits
`IsFarApart`, `IsAcceptable`, `IsValuable`, `prunedBfsSet`, `CacheValid`, and `deltaFour = 1`
on a connected finite graph with nontrivial positive hyperbolicity. -/
theorem cycleGraph4_joint_witness :
    let G := SimpleGraph.cycleGraph 4
    let seen : Finset (Sym2 (Fin 4)) := {s(0, 2)}
    G.Connected ∧
      IsFarApart G 0 2 ∧
      IsFarApart G 1 3 ∧
      deltaFour G 1 3 0 2 = 1 ∧
      IsAcceptable G seen 1 3 0 0 ∧
      IsAcceptable G seen 1 3 0 2 ∧
      (IsValuable G seen 1 1 3 0 0 ∨ IsValuable G seen 1 1 3 0 2) ∧
      0 ∈ prunedBfsSet G 1 3 0 ∧
      2 ∈ prunedBfsSet G 1 3 0 ∧
      CacheValid G (G.dist 1 3) 0 (emptyBfsCache 2) := by
  intro G seen
  have hconn : G.Connected := SimpleGraph.connected_cycleGraph_add_one
  have hfa02 : IsFarApart G 0 2 := by
    rw [isFarApart_iff, isFar_iff, isFar_iff]
    constructor <;> (intro w hw; simp only [G, dist_cycleGraph4_eq] at hw ⊢; revert w hw; decide)
  have hfa13 : IsFarApart G 1 3 := by
    rw [isFarApart_iff, isFar_iff, isFar_iff]
    constructor <;> (intro w hw; simp only [G, dist_cycleGraph4_eq] at hw ⊢; revert w hw; decide)
  have h12 : fourPointSum₂ G 1 3 0 2 ≤ fourPointSum₁ G 1 3 0 2 := by
    rw [fourPointSum₁_eq, fourPointSum₂_eq]
    simp only [G, dist_cycleGraph4_eq]; decide
  have h13 : fourPointSum₃ G 1 3 0 2 ≤ fourPointSum₁ G 1 3 0 2 := by
    rw [fourPointSum₁_eq, fourPointSum₃_eq]
    simp only [G, dist_cycleGraph4_eq]; decide
  have hdelta : deltaFour G 1 3 0 2 = 1 := by
    rw [deltaFour_eq_twiceDeltaFour_div_two, twiceDeltaFour_eq_of_sum₁_max h12 h13,
      fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq]
    have hval : (G.dist 1 3 + G.dist 0 2) -
        max (G.dist 1 0 + G.dist 3 2) (G.dist 1 2 + G.dist 3 0) = 2 := by
      simp only [G, dist_cycleGraph4_eq]; decide
    rw [hval]; norm_num
  have hseen : s((0 : Fin 4), 2) ∈ seen := Finset.mem_singleton_self _
  have hgt : ((0 : ℕ) : ℝ) / 2 < deltaFour G 1 3 0 2 := by rw [hdelta]; norm_num
  obtain ⟨hacc0, hacc2⟩ := isAcceptable_both_of_deltaFour_gt hconn hseen h12 h13 hgt
  have hval := exists_isValuable_of_deltaFour_gt hconn 1 hseen h12 h13 hgt
  simp only [Nat.cast_zero, zero_div] at hacc0 hacc2 hval
  exact ⟨hconn, hfa02, hfa13, hdelta, hacc0, hacc2, hval,
    acceptable_subset_prunedBfsSet hconn hacc0,
    acceptable_subset_prunedBfsSet hconn hacc2,
    cacheValid_empty G (G.dist 1 3) 0 2⟩

end GroundWitnesses

end Papers.arxiv_2104_12523
