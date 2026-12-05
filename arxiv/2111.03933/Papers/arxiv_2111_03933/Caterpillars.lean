module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Jiaxi Nie, Jacques
   Verstraëte, Alexandra Wesolek, "On Asymptotic Packing of Geometric Graphs", arXiv:2111.03933,
   https://arxiv.org/abs/2111.03933. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03933.StrongPacking

import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# Section 4.4: Paths and Plane Convex Caterpillars

Formalizes Section 4.4 (`sec:Paths`) of Cranston, Nie, Verstraëte, and Wesolek (*On Asymptotic
Packing of Geometric Graphs*, `arXiv:2111.03933`) under standard Lean axioms:

- **Plane paths and extremal edges (`pathGraph`, `IsPlanePath`, `extremalEdges`)**: Upper bound
  `f(k) ≤ 2√k` (`maxPackableExtremalEdges_le_two_sqrt`) via Proposition 6 (`prop:MaximalConvexSet`),
  together with **Conjecture 10** (`Conjecture2 : Prop`) asserting `f(k) = (2 - o(1))√k`.
- **Plane convex caterpillars (`caterpillarGraph`)**: Canonical convex geometric graph realization
  of a caterpillar with spine `v_1, …, v_{s+1}` in clockwise order and `a_i` leaves incident to
  each `v_i` in counterclockwise order, planarity (`isPlaneCGG_caterpillarGraph`), edge count
  (`cggEdgeCount_caterpillarGraph`), and reflection step (`isStronglyPackable_reflectPathStep`).
- **Theorem 11 (`thm:CaterpillarWithLegsAtEndpoints`)**:
  `isStronglyPackable_caterpillar_endpoints` — if all leaves are incident to `v_1` or `v_{s+1}` and
  `s(s + 3) ≤ 2 e(G)`, then `G` is strongly packable (yielding `f(k) ≥ (1 - o(1))√(2k)`).
- **Theorem 12 (`thm:Caterpillar`)**:
  `isStronglyPackable_caterpillar` — if there exists a permutation `σ` of `{1, …, s}` with
  `σ_i ≤ min {a_i, a_{i+1}}`, then `G` is strongly packable (again yielding
  `f(k) ≥ (1 - o(1))√(2k)`).

## Source correspondence

- Section 4.4 (`sec:Paths`, Conjecture 10, `thm:CaterpillarWithLegsAtEndpoints`, `thm:Caterpillar`)
  of `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

- Lemma 9 (`lem:reflection`), invoked in Section 4.4 when reflecting a plane path into a plane
  convex caterpillar, requires that the reflection chord `{v_0, v_t}` not be crossed by any edge of
  the CGG (`IsStronglyPackable.reflectAlongEdge`, proved in `StrongPackingCore.lean`). In the
  plane path reduction (`reflectPathStep`), each chosen boundary chord `{v_0, v_t}` separates the
  initial path prefix from the remaining suffix and is uncrossed.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Finset Filter Topology

/-! ### Part 1: Plane Paths, Extremal Edges, and Conjecture 10 -/

section PlanePathsAndExtremalBound

/-- The standard abstract path graph on `Fin m` with edges `{i, i + 1}`. -/
def pathGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

theorem pathGraph_adj_iff (m : ℕ) (i j : Fin m) :
    (pathGraph m).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  Iff.rfl

/-- A plane path on `Fin m` is a plane CGG abstractly isomorphic to `pathGraph m`. -/
def IsPlanePath {m : ℕ} (P : SimpleGraph (Fin m)) : Prop :=
  IsPlaneCGG P ∧ Nonempty (P ≃g pathGraph m)

theorem IsPlanePath_def {m : ℕ} (P : SimpleGraph (Fin m)) :
    IsPlanePath P ↔ IsPlaneCGG P ∧ Nonempty (P ≃g pathGraph m) :=
  Iff.rfl

/-- The set of extremal (outer-hull, cyclic length `1`) edges of a CGG `G`. -/
def extremalEdges {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    Finset (Sym2 (Fin m)) :=
  G.edgeFinset.filter (fun e ↦ edgeCyclicLen e = 1)

theorem extremalEdges_def {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    extremalEdges G = G.edgeFinset.filter (fun e ↦ edgeCyclicLen e = 1) :=
  rfl

theorem mem_extremalEdges {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (e : Sym2 (Fin m)) :
    e ∈ extremalEdges G ↔ e ∈ G.edgeFinset ∧ edgeCyclicLen e = 1 :=
  Finset.mem_filter

/-- Every edge of cyclic length `1` has an empty open arc, so the set of all extremal edges of
`G` is a convex edge set. -/
theorem isConvexEdgeSet_extremalEdges {m : ℕ}
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    IsConvexEdgeSet G (extremalEdges G) :=
  isConvexEdgeSet_of_isExtremalPair
    (fun _ he ↦ SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
    (fun _ he ↦ (Finset.mem_filter.mp he).2)

/-- Any CGG with more than `2√(e(G))` extremal edges is not convex-packable (Proposition 6 applied
to `extremalEdges G`). -/
theorem not_isConvexPackable_of_extremalEdges_sq_gt {m : ℕ}
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hgt : 4 * cggEdgeCount G < (extremalEdges G).card ^ 2) :
    ¬ IsConvexPackable G :=
  not_isConvexPackable_of_card_sq_gt (isConvexEdgeSet_extremalEdges G) hgt

/-- If `G` is convex-packable, then `|extremalEdges G| ≤ 2√(e(G))`. -/
theorem extremalEdges_card_le_two_sqrt_of_isConvexPackable {m : ℕ}
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hpack : IsConvexPackable G) :
    ((extremalEdges G).card : ℝ) ≤ 2 * Real.sqrt (cggEdgeCount G) := by
  have hle : (extremalEdges G).card ^ 2 ≤ 4 * cggEdgeCount G := by
    by_contra hgt; exact not_isConvexPackable_of_extremalEdges_sq_gt G (by omega) hpack
  have hreal : ((extremalEdges G).card : ℝ) ^ 2 ≤ (2 * Real.sqrt (cggEdgeCount G)) ^ 2 := by
    have hsq : (Real.sqrt (cggEdgeCount G)) ^ 2 = (cggEdgeCount G : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have h2 : (2 * Real.sqrt (cggEdgeCount G)) ^ 2 = 4 * (Real.sqrt (cggEdgeCount G)) ^ 2 := by
      ring
    calc ((extremalEdges G).card : ℝ) ^ 2
        = (((extremalEdges G).card ^ 2 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((4 * cggEdgeCount G : ℕ) : ℝ) := by exact_mod_cast hle
      _ = 4 * (cggEdgeCount G : ℝ) := by push_cast; ring
      _ = (2 * Real.sqrt (cggEdgeCount G)) ^ 2 := by linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) (extremalEdges G).card,
    Real.sqrt_nonneg (cggEdgeCount G)]

/-- `f(k)`: the maximum number of extremal edges of a convex-packable plane path with `k` edges. -/
noncomputable def maxPackableExtremalEdges (k : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ (P : SimpleGraph (Fin (k + 1))) (_ : DecidableRel P.Adj),
    IsPlanePath P ∧ IsConvexPackable P ∧ (extremalEdges P).card = r}

theorem maxPackableExtremalEdges_bddAbove (k : ℕ) :
    BddAbove {r : ℕ | ∃ (P : SimpleGraph (Fin (k + 1))) (_ : DecidableRel P.Adj),
      IsPlanePath P ∧ IsConvexPackable P ∧ (extremalEdges P).card = r} := by
  refine ⟨(Finset.univ : Finset (Sym2 (Fin (k + 1)))).card, ?_⟩
  rintro r ⟨P, inst, _, _, rfl⟩
  exact Finset.card_le_univ _

/-- Upper bound `f(k) ≤ 2√k` for all `k` (Section 4.4). -/
theorem maxPackableExtremalEdges_le_two_sqrt (k : ℕ) :
    (maxPackableExtremalEdges k : ℝ) ≤ 2 * Real.sqrt k := by
  have hbdd := maxPackableExtremalEdges_bddAbove k
  by_cases hne : {r : ℕ | ∃ (P : SimpleGraph (Fin (k + 1))) (_ : DecidableRel P.Adj),
      IsPlanePath P ∧ IsConvexPackable P ∧ (extremalEdges P).card = r}.Nonempty
  · have hmem : maxPackableExtremalEdges k ∈
        {r : ℕ | ∃ (P : SimpleGraph (Fin (k + 1))) (_ : DecidableRel P.Adj),
          IsPlanePath P ∧ IsConvexPackable P ∧ (extremalEdges P).card = r} :=
      Nat.sSup_mem hne hbdd
    rcases hmem with ⟨P, inst, hplane, hpack, hcard⟩
    have hedge : cggEdgeCount P = k := by
      obtain ⟨iso⟩ := hplane.2
      let _instPath : DecidableRel (pathGraph (k + 1)).Adj := Classical.decRel _
      have hbij : P.edgeFinset.card = (pathGraph (k + 1)).edgeFinset.card := by
        refine Finset.card_bij (fun e _ ↦ Sym2.map iso e) ?_ ?_ ?_
        · intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with | _ u v => exact iso.map_rel_iff.mpr he
        · intro _ _ _ _ h; exact Sym2.map.injective iso.injective h
        · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
          refine ⟨Sym2.map iso.symm e, ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset]
            induction e using Sym2.ind with | _ u v => exact iso.symm.map_rel_iff.mpr he
          · induction e using Sym2.ind with | _ u v => simp
      have hpcard : (pathGraph (k + 1)).edgeFinset.card = k := by
        let f : Fin k → Sym2 (Fin (k + 1)) := fun i ↦ s(i.castSucc, i.succ)
        have hf_inj : Function.Injective f := fun i j hij ↦ by
          rw [Sym2.eq_iff] at hij
          rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Fin.ext (by simpa using congrArg Fin.val h1)
          · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
            simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'; omega
        have heq : (pathGraph (k + 1)).edgeFinset = Finset.univ.image f := by
          ext e; induction e using Sym2.ind with
          | _ u v =>
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathGraph_adj_iff,
              Finset.mem_image, Finset.mem_univ, true_and, f, Sym2.eq_iff]
            constructor
            · rintro (h | h)
              · exact ⟨⟨u.val, by omega⟩, Or.inl ⟨Fin.ext rfl, Fin.ext (by simp [h])⟩⟩
              · exact ⟨⟨v.val, by omega⟩, Or.inr ⟨Fin.ext rfl, Fin.ext (by simp [h])⟩⟩
            · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [Fin.val_castSucc, Fin.val_succ]
        rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      rw [cggEdgeCount_eq_card_edgeFinset P, hbij, hpcard]
    have hbound := extremalEdges_card_le_two_sqrt_of_isConvexPackable P hpack
    rw [hcard, hedge] at hbound
    exact hbound
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp only [maxPackableExtremalEdges, hne, csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    positivity

/-- **Conjecture 10** (`Conjecture2`, Section 4.4 of Cranston, Nie, Verstraëte, and Wesolek):
the maximum number of
extremal edges `f(k)` of a convex-packable plane path with `k` edges satisfies
`f(k) = (2 - o(1))√k` as `k → ∞`. -/
def Conjecture2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (2 - ε) * Real.sqrt k ≤ (maxPackableExtremalEdges k : ℝ)

end PlanePathsAndExtremalBound

/-! ### Part 2: Plane Convex Caterpillars and Reflection Equivalence with Plane Paths -/

section PlaneConvexCaterpillars

/-- Number of leaves attached to spine vertices strictly after `i` in `Fin (s + 1)`. -/
def leafPrefix {s : ℕ} (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j), a j

theorem leafPrefix_def {s : ℕ} (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) :
    leafPrefix a i = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j), a j :=
  rfl

/-- Number of leaves attached to spine vertices strictly before `i` in `Fin (s + 1)`. -/
def leafBefore {s : ℕ} (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i), a j

theorem leafBefore_def {s : ℕ} (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) :
    leafBefore a i = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i), a j :=
  rfl

/-- Total number of vertices of a caterpillar with `s + 1` spine vertices and leaf counts `a`. -/
def caterpillarNumVertices (s : ℕ) (a : Fin (s + 1) → ℕ) : ℕ :=
  (s + 1) + ∑ i : Fin (s + 1), a i

theorem caterpillarNumVertices_def (s : ℕ) (a : Fin (s + 1) → ℕ) :
    caterpillarNumVertices s a = (s + 1) + ∑ i : Fin (s + 1), a i :=
  rfl

/-- Total number of edges of a caterpillar with `s` spine edges and leaf counts `a`. -/
def caterpillarEdgeCount (s : ℕ) (a : Fin (s + 1) → ℕ) : ℕ :=
  s + ∑ i : Fin (s + 1), a i

theorem caterpillarEdgeCount_def (s : ℕ) (a : Fin (s + 1) → ℕ) :
    caterpillarEdgeCount s a = s + ∑ i : Fin (s + 1), a i :=
  rfl

lemma leafPrefix_add_le_sum {s : ℕ} (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) :
    leafPrefix a i + a i ≤ ∑ j : Fin (s + 1), a j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j)) {i} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
  have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j) ∪ {i} ⊆ Finset.univ :=
    Finset.subset_univ _
  calc leafPrefix a i + a i
      = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j) ∪ {i}, a j := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton]; rfl
    _ ≤ ∑ j : Fin (s + 1), a j := Finset.sum_le_sum_of_subset hsub

lemma leafBefore_add_le_sum {s : ℕ} (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) :
    leafBefore a i + a i ≤ ∑ j : Fin (s + 1), a j := by
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i)) {i} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
  have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i) ∪ {i} ⊆ Finset.univ :=
    Finset.subset_univ _
  calc leafBefore a i + a i
      = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i) ∪ {i}, a j := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton]; rfl
    _ ≤ ∑ j : Fin (s + 1), a j := Finset.sum_le_sum_of_subset hsub

lemma leafPrefix_succ_add {s : ℕ} (a : Fin (s + 1) → ℕ) (i : Fin s) :
    leafPrefix a i.succ + a i.succ = leafPrefix a i.castSucc := by
  have hset : Finset.univ.filter (fun j : Fin (s + 1) ↦ i.castSucc < j) =
      Finset.univ.filter (fun j : Fin (s + 1) ↦ i.succ < j) ∪ {i.succ} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ i.succ < j)) {i.succ} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
  unfold leafPrefix
  rw [hset, Finset.sum_union hdisj, Finset.sum_singleton]

lemma leafBefore_add_eq_succ {s : ℕ} (a : Fin (s + 1) → ℕ) (i : Fin s) :
    leafBefore a i.castSucc + a i.castSucc = leafBefore a i.succ := by
  have hset : Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i.succ) =
      Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i.castSucc) ∪ {i.castSucc} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i.castSucc))
      {i.castSucc} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
  unfold leafBefore
  rw [hset, Finset.sum_union hdisj, Finset.sum_singleton]

lemma leafBefore_add_leafPrefix {s : ℕ} (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) :
    leafBefore a i + a i + leafPrefix a i = ∑ j : Fin (s + 1), a j := by
  have hset : (Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i) ∪ {i}) ∪
      Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j) = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, iff_true, Fin.lt_def, Fin.ext_iff]; omega
  have hd1 : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i)) {i} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
  have hd2 : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ j < i) ∪ {i})
      (Finset.univ.filter (fun j : Fin (s + 1) ↦ i < j)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Fin.lt_def] at hj1 hj2
    omega
  unfold leafBefore leafPrefix
  rw [← Finset.sum_singleton a i, ← Finset.sum_union hd1, ← Finset.sum_union hd2, hset]

lemma leafPrefix_last {s : ℕ} (a : Fin (s + 1) → ℕ) :
    leafPrefix a (Fin.last s) = 0 := by
  have hemp : Finset.univ.filter (fun j : Fin (s + 1) ↦ Fin.last s < j) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, Fin.lt_def, Fin.val_last]; omega
  unfold leafPrefix; rw [hemp, Finset.sum_empty]

lemma leafPrefix_zero_add {s : ℕ} (a : Fin (s + 1) → ℕ) :
    leafPrefix a 0 + a 0 = ∑ j : Fin (s + 1), a j := by
  have h0 : leafBefore a 0 = 0 := by
    have hemp : Finset.univ.filter (fun j : Fin (s + 1) ↦ j < (0 : Fin (s + 1))) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Fin.lt_def, Fin.val_zero]; omega
    unfold leafBefore; rw [hemp, Finset.sum_empty]
  have h := leafBefore_add_leafPrefix a 0; omega

/-- The `i`-th spine vertex `v_{i+1}` (`0 ≤ i ≤ s`) in clockwise order around the outer circle. -/
def spineVertex (s : ℕ) (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) :
    Fin (caterpillarNumVertices s a) :=
  ⟨i.val, by unfold caterpillarNumVertices; omega⟩

theorem spineVertex_val (s : ℕ) (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) :
    (spineVertex s a i).val = i.val :=
  rfl

/-- The `t`-th leaf (`0 ≤ t < a i`) attached to spine vertex `v_{i+1}` in counterclockwise order
around `v_{i+1}` (so decreasing `t` moves clockwise around the outer circle). -/
def leafVertex (s : ℕ) (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) (t : Fin (a i)) :
    Fin (caterpillarNumVertices s a) :=
  ⟨(s + 1) + leafPrefix a i + (a i - 1 - t.val), by
    have hle := leafPrefix_add_le_sum a i
    have ht := t.isLt
    unfold caterpillarNumVertices; omega⟩

theorem leafVertex_val (s : ℕ) (a : Fin (s + 1) → ℕ) (i : Fin (s + 1)) (t : Fin (a i)) :
    (leafVertex s a i t).val = (s + 1) + leafPrefix a i + (a i - 1 - t.val) :=
  rfl

/-- The canonical plane convex caterpillar `G` on `Fin (caterpillarNumVertices s a)` with spine
`v_1, …, v_{s+1}` in clockwise order and `a_i` leaves incident to `v_i` in counterclockwise
order. -/
def caterpillarGraph (s : ℕ) (a : Fin (s + 1) → ℕ) :
    SimpleGraph (Fin (caterpillarNumVertices s a)) where
  Adj u v :=
    (∃ i : Fin s,
      (u = spineVertex s a i.castSucc ∧ v = spineVertex s a i.succ) ∨
      (u = spineVertex s a i.succ ∧ v = spineVertex s a i.castSucc)) ∨
    (∃ (i : Fin (s + 1)) (t : Fin (a i)),
      (u = spineVertex s a i ∧ v = leafVertex s a i t) ∨
      (u = leafVertex s a i t ∧ v = spineVertex s a i))
  symm := ⟨by
    intro u v h
    rcases h with ⟨i, h | h⟩ | ⟨i, t, h | h⟩
    · exact Or.inl ⟨i, Or.inr ⟨h.2, h.1⟩⟩
    · exact Or.inl ⟨i, Or.inl ⟨h.2, h.1⟩⟩
    · exact Or.inr ⟨i, t, Or.inr ⟨h.2, h.1⟩⟩
    · exact Or.inr ⟨i, t, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨i, h | h⟩ | ⟨i, t, h | h⟩
    · have := congrArg Fin.val (h.1.symm.trans h.2); simp [spineVertex] at this
    · have := congrArg Fin.val (h.1.symm.trans h.2); simp [spineVertex] at this
    · have := congrArg Fin.val (h.1.symm.trans h.2); simp [spineVertex, leafVertex] at this; omega
    · have := congrArg Fin.val (h.1.symm.trans h.2); simp [spineVertex, leafVertex] at this; omega⟩

theorem caterpillarGraph_adj_iff (s : ℕ) (a : Fin (s + 1) → ℕ)
    (u v : Fin (caterpillarNumVertices s a)) :
    (caterpillarGraph s a).Adj u v ↔
      (∃ i : Fin s,
        (u = spineVertex s a i.castSucc ∧ v = spineVertex s a i.succ) ∨
        (u = spineVertex s a i.succ ∧ v = spineVertex s a i.castSucc)) ∨
      (∃ (i : Fin (s + 1)) (t : Fin (a i)),
        (u = spineVertex s a i ∧ v = leafVertex s a i t) ∨
        (u = leafVertex s a i t ∧ v = spineVertex s a i)) :=
  Iff.rfl

/-- One reflection step transforming a plane path along an uncrossed chord `{0, t}` via
`reflectAlongEdge`, preserving strong packability (`IsStronglyPackable.reflectAlongEdge`). -/
theorem isStronglyPackable_reflectPathStep {m : ℕ} {G : SimpleGraph (Fin m)}
    (hstrong : IsStronglyPackable G) (t : Fin m)
    (hnc : ∀ u v : Fin m, G.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v) :
    IsStronglyPackable (reflectAlongEdge G t) :=
  hstrong.reflectAlongEdge t hnc

/-- Reflecting a plane CGG along any chord `{0, t}` preserves planarity. -/
theorem isPlaneCGG_reflectPathStep {m : ℕ} {G : SimpleGraph (Fin m)}
    (hplane : IsPlaneCGG G) (t : Fin m) :
    IsPlaneCGG (reflectAlongEdge G t) :=
  isPlaneCGG_reflectAlongEdge hplane t

/-- Reflecting a CGG along an uncrossed chord `{0, t}` preserves its number of extremal edges. -/
theorem extremalEdges_card_reflectPathStep {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (t : Fin m) [DecidableRel (reflectAlongEdge G t).Adj]
    (hnc : ∀ u v : Fin m, G.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v) :
    (extremalEdges (reflectAlongEdge G t)).card = (extremalEdges G).card :=
  card_edgeFinset_filter_edgeCyclicLen_reflectAlongEdge G t hnc 1

/-- Clockwise rotation by `s` induces a convex isomorphism `G.comap (finShiftEquiv m s) ≃ G`. -/
def convexIso_comap_finShift (m s : ℕ) (G : SimpleGraph (Fin m)) :
    ConvexIso (G.comap (finShiftEquiv m s)) G where
  toEquiv := finShiftEquiv m s
  map_cyclicLen u v := by simp only [finShiftEquiv_apply, cyclicLen_finShift]
  map_adj_iff' := Iff.rfl

theorem isStronglyPackable_comap_finShift {m : ℕ} (s : ℕ) {G : SimpleGraph (Fin m)}
    (h : IsStronglyPackable G) : IsStronglyPackable (G.comap (finShiftEquiv m s)) :=
  (AreConvexIso.isStronglyPackable_iff ⟨convexIso_comap_finShift m s G⟩).mpr h

theorem isConvexPackable_comap_finShift {m : ℕ} (s : ℕ) {G : SimpleGraph (Fin m)}
    (h : IsConvexPackable G) : IsConvexPackable (G.comap (finShiftEquiv m s)) :=
  (AreConvexIso.isConvexPackable_iff ⟨convexIso_comap_finShift m s G⟩).mpr h

theorem isPlaneCGG_comap_finShift {m : ℕ} (s : ℕ) {G : SimpleGraph (Fin m)}
    (h : IsPlaneCGG G) : IsPlaneCGG (G.comap (finShiftEquiv m s)) := by
  intro u v x y huv hxy hcr
  have hcr' : CyclicCrosses (finShift s u) (finShift s v) (finShift s x) (finShift s y) :=
    (cyclicCrosses_finShift s u v x y).mpr hcr
  exact h huv hxy hcr'

theorem extremalEdges_card_comap_finShift {m : ℕ} (s : ℕ) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel (G.comap (finShiftEquiv m s)).Adj] :
    (extremalEdges (G.comap (finShiftEquiv m s))).card = (extremalEdges G).card := by
  refine Finset.card_bij (fun e _ ↦ Sym2.map (finShift s) e) ?_ ?_ ?_
  · intro e he
    rw [mem_extremalEdges, SimpleGraph.mem_edgeFinset] at he
    rw [mem_extremalEdges, SimpleGraph.mem_edgeFinset]
    refine ⟨?_, ?_⟩
    · induction e using Sym2.ind with
      | _ u v => exact he.1
    · rw [edgeCyclicLen_map_finShift]; exact he.2
  · intro e₁ _ e₂ _ h; exact Sym2.map.injective (finShift_injective s) h
  · intro e he
    rw [mem_extremalEdges, SimpleGraph.mem_edgeFinset] at he
    refine ⟨Sym2.map (finShiftEquiv m s).symm e, ?_, ?_⟩
    · rw [mem_extremalEdges, SimpleGraph.mem_edgeFinset]
      refine ⟨?_, ?_⟩
      · induction e using Sym2.ind with
        | _ u v =>
          change G.Adj (finShift s ((finShiftEquiv m s).symm u))
            (finShift s ((finShiftEquiv m s).symm v))
          have h1 : finShift s ((finShiftEquiv m s).symm u) = u :=
            (finShiftEquiv m s).apply_symm_apply u
          have h2 : finShift s ((finShiftEquiv m s).symm v) = v :=
            (finShiftEquiv m s).apply_symm_apply v
          rw [h1, h2]; exact he.1
      · have hmap : Sym2.map (finShift s) (Sym2.map (finShiftEquiv m s).symm e) = e := by
          induction e using Sym2.ind with
          | _ u v =>
            change s(finShift s ((finShiftEquiv m s).symm u),
              finShift s ((finShiftEquiv m s).symm v)) = s(u, v)
            have h1 : finShift s ((finShiftEquiv m s).symm u) = u :=
              (finShiftEquiv m s).apply_symm_apply u
            have h2 : finShift s ((finShiftEquiv m s).symm v) = v :=
              (finShiftEquiv m s).apply_symm_apply v
            rw [h1, h2]
        rw [← edgeCyclicLen_map_finShift s, hmap]; exact he.2
    · induction e using Sym2.ind with
      | _ u v =>
        change s(finShift s ((finShiftEquiv m s).symm u),
          finShift s ((finShiftEquiv m s).symm v)) = s(u, v)
        have h1 : finShift s ((finShiftEquiv m s).symm u) = u :=
          (finShiftEquiv m s).apply_symm_apply u
        have h2 : finShift s ((finShiftEquiv m s).symm v) = v :=
          (finShiftEquiv m s).apply_symm_apply v
        rw [h1, h2]

/-- Iterative reflection of an endpoint star-fan `{0-1, ..., 0-r}` in a plane CGG whose remaining
vertices `{0, r + 1, ..., N - 1}` induce a path ending at `0`, producing a convex-packable
plane path with the same number of extremal edges (Section 4.4 reflection construction). -/
theorem exists_planePath_of_endpointFan {N r : ℕ} (hr : 1 ≤ r) (hrN : r + 1 < N)
    (H₀ : SimpleGraph (Fin N)) [DecidableRel H₀.Adj]
    (hplane : IsPlaneCGG H₀) (hstrong : IsStronglyPackable H₀)
    (hfan : ∀ u : Fin N, 1 ≤ u.val → u.val ≤ r → ∀ v : Fin N, H₀.Adj u v ↔ v.val = 0)
    (hrest : ∃ pRest : Fin (N - r) ≃ {u : Fin N // u.val = 0 ∨ r < u.val},
      (pRest ⟨0, by omega⟩).1.val = 0 ∧
      ∀ i j : Fin (N - r), H₀.Adj (pRest i).1 (pRest j).1 ↔ (pathGraph (N - r)).Adj i j) :
    ∃ (P : SimpleGraph (Fin N)) (_ : DecidableRel P.Adj),
      IsPlanePath P ∧ IsConvexPackable P ∧
      (extremalEdges P).card = (extremalEdges H₀).card := by
  classical
  have hind : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      ∃ H : SimpleGraph (Fin N),
        IsPlaneCGG H ∧ IsStronglyPackable H ∧
        (by classical exact (extremalEdges H).card) =
          (by classical exact (extremalEdges H₀).card) ∧
        (∀ u v : Fin N, u.val ≤ j → j < v.val → H.Adj u v → u.val = 0) ∧
        (∃ pLeft : Fin (j + 1) ≃ {u : Fin N // u.val ≤ j},
          (pLeft (Fin.last j)).1.val = 0 ∧
          ∀ a b : Fin (j + 1), H.Adj (pLeft a).1 (pLeft b).1 ↔ (pathGraph (j + 1)).Adj a b) ∧
        (∀ u : Fin N, j < u.val → u.val ≤ r → ∀ v : Fin N, H.Adj u v ↔ v.val = 0) ∧
        (∀ u v : Fin N, (u.val = 0 ∨ r < u.val) → (v.val = 0 ∨ r < v.val) →
          (H.Adj u v ↔ H₀.Adj u v)) := by
    intro j hj1
    induction j with
    | zero => omega
    | succ d ih =>
      intro hdr
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨H₀, hplane, hstrong, by convert rfl, ?_, ?_, ?_, fun _ _ _ _ ↦ Iff.rfl⟩
        · intro u v hu hv huv
          by_contra hu0
          have hu1 : u.val = 1 := by omega
          have hv0 := (hfan u (by omega) (by omega) v).mp huv
          omega
        · let pLeft : Fin 2 ≃ {u : Fin N // u.val ≤ 1} :=
            { toFun := fun a ↦ if a.val = 0 then ⟨⟨1, by omega⟩, by dsimp only; omega⟩
                else ⟨⟨0, by omega⟩, by dsimp only; omega⟩
              invFun := fun u ↦ if u.1.val = 1 then 0 else 1
              left_inv := fun a ↦ by fin_cases a <;> rfl
              right_inv := fun ⟨u, hu⟩ ↦ by
                ext; dsimp only
                by_cases h1 : u.val = 1
                · simp only [h1, ↓reduceIte, Fin.val_zero]
                · simp only [h1, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]; omega }
          refine ⟨pLeft, rfl, fun a b ↦ ?_⟩
          fin_cases a <;> fin_cases b
          · simp [pLeft]
          · change H₀.Adj ⟨1, by omega⟩ ⟨0, by omega⟩ ↔ (pathGraph 2).Adj 0 1
            rw [pathGraph_adj_iff]
            exact iff_of_true ((hfan ⟨1, by omega⟩ (by omega) hr ⟨0, by omega⟩).mpr rfl) (by decide)
          · change H₀.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ↔ (pathGraph 2).Adj 1 0
            rw [pathGraph_adj_iff]
            exact iff_of_true
              (((hfan ⟨1, by omega⟩ (by omega) hr ⟨0, by omega⟩).mpr rfl).symm) (by decide)
          · simp [pLeft]
        · exact fun u hu1 hur v ↦ hfan u (by omega) hur v
      · have hd1 : 1 ≤ d := by omega
        obtain ⟨H, hHp, hHs, hHext, hHcut, ⟨pL, hpL0, hpL_adj⟩, hHfan, hHrest⟩ :=
          ih hd1 (by omega)
        let t : Fin N := ⟨d + 1, by omega⟩
        let H' := reflectAlongEdge H t
        have hnc : ∀ u v : Fin N, H.Adj u v → ¬ CyclicCrosses ⟨0, t.pos⟩ t u v := by
          intro u v huv hcr
          rw [CyclicCrosses_def, inOpenCwArc_iff_lt, inOpenCwArc_iff_lt,
            inOpenCwArc_iff_lt, inOpenCwArc_iff_lt] at hcr
          simp only [Fin.lt_def, t] at hcr
          rcases hcr with ⟨hu_arc, hv_arc⟩ | ⟨hv_arc, hu_arc⟩
          · rcases hu_arc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rcases hv_arc with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> try omega
            exact absurd (hHcut u v (by omega) (by omega) huv) (by omega)
          · rcases hv_arc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rcases hu_arc with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> try omega
            exact absurd (hHcut v u (by omega) (by omega) huv.symm) (by omega)
        have hH'p : IsPlaneCGG H' := isPlaneCGG_reflectAlongEdge hHp t
        have hH's : IsStronglyPackable H' := hHs.reflectAlongEdge t hnc
        have hH'ext :
            (by classical exact (extremalEdges H').card) =
              (by classical exact (extremalEdges H₀).card) := by
          let _instH : DecidableRel H.Adj := Classical.decRel _
          let _instH' : DecidableRel H'.Adj := Classical.decRel _
          have hstep := extremalEdges_card_reflectPathStep H t hnc
          convert hstep.trans hHext
        have hH'le : ∀ u v : Fin N, u.val ≤ d + 1 → v.val ≤ d + 1 →
            (H'.Adj u v ↔
              H.Adj ⟨d + 1 - u.val, by omega⟩ ⟨d + 1 - v.val, by omega⟩) := by
          intro u v hu hv
          rw [reflectAlongEdge_adj_iff]
          constructor
          · rintro (⟨_, _, h⟩ | ⟨hu', hv', h⟩)
            · exact h
            · by_cases huv : u = v
              · subst huv; exact False.elim (H.loopless.irrefl _ h)
              · have hcases : (u.val = 0 ∧ v.val = d + 1) ∨ (u.val = d + 1 ∧ v.val = 0) := by
                  have : u.val ≠ v.val := fun e ↦ huv (Fin.ext e); dsimp only [t] at *; omega
                rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩
                · have heq1 : (⟨d + 1 - u.val, by omega⟩ : Fin N) = v :=
                    Fin.ext (by dsimp only; omega)
                  have heq2 : (⟨d + 1 - v.val, by omega⟩ : Fin N) = u :=
                    Fin.ext (by dsimp only; omega)
                  rw [heq1, heq2]; exact h.symm
                · have heq1 : (⟨d + 1 - u.val, by omega⟩ : Fin N) = v :=
                    Fin.ext (by dsimp only; omega)
                  have heq2 : (⟨d + 1 - v.val, by omega⟩ : Fin N) = u :=
                    Fin.ext (by dsimp only; omega)
                  rw [heq1, heq2]; exact h.symm
          · intro h; exact Or.inl ⟨hu, hv, h⟩
        have hH'out : ∀ u v : Fin N, (u.val = 0 ∨ d + 1 < u.val) →
            (v.val = 0 ∨ d + 1 < v.val) → (H'.Adj u v ↔ H.Adj u v) := by
          intro u v hu hv
          rw [reflectAlongEdge_adj_iff]
          constructor
          · rintro (⟨hu1, hv1, h⟩ | ⟨_, _, h⟩)
            · have hu0 : u.val = 0 := by dsimp only [t] at *; omega
              have hv0 : v.val = 0 := by dsimp only [t] at *; omega
              have huv : u = v := Fin.ext (by omega)
              subst huv; exact False.elim (H.loopless.irrefl _ h)
            · exact h
          · intro h; exact Or.inr ⟨by dsimp only [t]; omega, by dsimp only [t]; omega, h⟩
        have hH'cut : ∀ u v : Fin N, u.val ≤ d + 1 → d + 1 < v.val → H'.Adj u v → u.val = 0 := by
          intro u v hu hv huv
          rw [reflectAlongEdge_adj_iff] at huv
          rcases huv with ⟨_, hv1, _⟩ | ⟨hu', _, h⟩
          · dsimp only [t] at hv1; omega
          · rcases hu' with hu0 | hut
            · exact hu0
            · have hud : u.val = d + 1 := by dsimp only [t] at hut; omega
              have hv0 := (hHfan u (by omega) (by omega) v).mp h
              omega
        let pL'_toFun : Fin (d + 2) → {u : Fin N // u.val ≤ d + 1} := fun a ↦
          if ha : a.val ≤ d then
            ⟨⟨d + 1 - (pL ⟨a.val, by omega⟩).1.val, by omega⟩, by dsimp only; omega⟩
          else ⟨⟨0, by omega⟩, Nat.zero_le _⟩
        let pL' : Fin (d + 2) ≃ {u : Fin N // u.val ≤ d + 1} :=
          { toFun := pL'_toFun
            invFun := fun u ↦
              if hu0 : u.1.val = 0 then Fin.last (d + 1)
              else (pL.symm ⟨⟨d + 1 - u.1.val, by omega⟩, by
                have := u.2; dsimp only; omega⟩).castSucc
            left_inv := fun a ↦ by
              dsimp only [pL'_toFun]
              by_cases ha : a.val ≤ d
              · have hne0 : d + 1 - (pL ⟨a.val, by omega⟩).1.val ≠ 0 := by
                  have := (pL ⟨a.val, by omega⟩).2; omega
                simp only [ha, ↓reduceDIte, hne0]
                have heq : (⟨⟨d + 1 - (d + 1 - (pL ⟨a.val, by omega⟩).1.val), by omega⟩,
                    by have := (pL ⟨a.val, by omega⟩).2; dsimp only; omega⟩ :
                    {u : Fin N // u.val ≤ d}) = pL ⟨a.val, by omega⟩ := by
                  ext; dsimp only; have := (pL ⟨a.val, by omega⟩).2; omega
                rw [heq, Equiv.symm_apply_apply]; ext; rfl
              · have ha_last : a = Fin.last (d + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
                simp only [ha, ↓reduceDIte]; exact ha_last.symm
            right_inv := fun ⟨u, hu⟩ ↦ by
              ext; dsimp only [pL'_toFun]
              by_cases hu0 : u.val = 0
              · simp only [hu0, ↓reduceDIte, Fin.val_last]
                have hnot : ¬ d + 1 ≤ d := by omega
                simp only [hnot, ↓reduceDIte]
              · simp only [hu0, ↓reduceDIte, Fin.val_castSucc]
                have hlt : (pL.symm ⟨⟨d + 1 - u.val, by omega⟩,
                    by dsimp only; omega⟩).val ≤ d :=
                  Nat.lt_succ_iff.mp (pL.symm _).isLt
                simp only [hlt, ↓reduceDIte]
                have hp : (pL ⟨(pL.symm ⟨⟨d + 1 - u.val, by omega⟩,
                    by dsimp only; omega⟩).val, by omega⟩).1.val = d + 1 - u.val := by
                  have heq : (⟨(pL.symm ⟨⟨d + 1 - u.val, by omega⟩,
                      by dsimp only; omega⟩).val, by omega⟩ : Fin (d + 1)) =
                      pL.symm ⟨⟨d + 1 - u.val, by omega⟩, by dsimp only; omega⟩ := Fin.ext rfl
                  rw [heq, Equiv.apply_symm_apply]
                rw [hp]; omega }
        have hpL'_apply (a : Fin (d + 2)) : pL' a = pL'_toFun a := rfl
        have hpL'0 : (pL' (Fin.last (d + 1))).1.val = 0 := by
          rw [hpL'_apply]; dsimp only [pL'_toFun]
          have hnot : ¬ (Fin.last (d + 1)).val ≤ d := by simp
          simp only [hnot, ↓reduceDIte]
        have hpL'_adj : ∀ a b : Fin (d + 2),
            H'.Adj (pL' a).1 (pL' b).1 ↔ (pathGraph (d + 2)).Adj a b := by
          intro a b
          rw [hH'le _ _ (pL' a).2 (pL' b).2, pathGraph_adj_iff]
          by_cases ha : a.val ≤ d <;> by_cases hb : b.val ≤ d
          · have ha' : (pL' a).1.val = d + 1 - (pL ⟨a.val, by omega⟩).1.val := by
              rw [hpL'_apply]; dsimp only [pL'_toFun]; simp only [ha, ↓reduceDIte]
            have hb' : (pL' b).1.val = d + 1 - (pL ⟨b.val, by omega⟩).1.val := by
              rw [hpL'_apply]; dsimp only [pL'_toFun]; simp only [hb, ↓reduceDIte]
            have hsub_a : (⟨d + 1 - (pL' a).1.val, by omega⟩ : Fin N) =
                (pL ⟨a.val, by omega⟩).1 := by
              ext; dsimp only; rw [ha']; have := (pL ⟨a.val, by omega⟩).2; omega
            have hsub_b : (⟨d + 1 - (pL' b).1.val, by omega⟩ : Fin N) =
                (pL ⟨b.val, by omega⟩).1 := by
              ext; dsimp only; rw [hb']; have := (pL ⟨b.val, by omega⟩).2; omega
            rw [hsub_a, hsub_b, hpL_adj, pathGraph_adj_iff]
          · have hb_eq : b.val = d + 1 := by omega
            have hb' : (pL' b).1.val = 0 := by
              rw [hpL'_apply]; dsimp only [pL'_toFun]; simp only [hb, ↓reduceDIte]
            have ha' : (pL' a).1.val = d + 1 - (pL ⟨a.val, by omega⟩).1.val := by
              rw [hpL'_apply]; dsimp only [pL'_toFun]; simp only [ha, ↓reduceDIte]
            have hsub_a : (⟨d + 1 - (pL' a).1.val, by omega⟩ : Fin N) =
                (pL ⟨a.val, by omega⟩).1 := by
              ext; dsimp only; rw [ha']; have := (pL ⟨a.val, by omega⟩).2; omega
            have hsub_b : (⟨d + 1 - (pL' b).1.val, by omega⟩ : Fin N) = t := by
              ext; dsimp only [t]; rw [hb']; omega
            have ht_gt : d < t.val := by dsimp only [t]; omega
            have ht_le : t.val ≤ r := by dsimp only [t]; omega
            rw [hsub_a, hsub_b,
              (SimpleGraph.adj_comm H (pL ⟨a.val, by omega⟩).1 t).trans
                (hHfan t ht_gt ht_le (pL ⟨a.val, by omega⟩).1)]
            constructor
            · intro hv0
              have heq_p : pL ⟨a.val, by omega⟩ = pL (Fin.last d) := by ext; rw [hv0, hpL0]
              have ha_last : (⟨a.val, by omega⟩ : Fin (d + 1)) = Fin.last d := pL.injective heq_p
              have ha_d : a.val = d := by
                have := congrArg Fin.val ha_last; simp only [Fin.val_last] at this; exact this
              left; omega
            · rintro (h | h)
              · have ha_last : (⟨a.val, by omega⟩ : Fin (d + 1)) = Fin.last d :=
                  Fin.ext (by simp only [Fin.val_last]; omega)
                rw [ha_last, hpL0]
              · omega
          · have ha_eq : a.val = d + 1 := by omega
            have ha' : (pL' a).1.val = 0 := by
              rw [hpL'_apply]; dsimp only [pL'_toFun]; simp only [ha, ↓reduceDIte]
            have hb' : (pL' b).1.val = d + 1 - (pL ⟨b.val, by omega⟩).1.val := by
              rw [hpL'_apply]; dsimp only [pL'_toFun]; simp only [hb, ↓reduceDIte]
            have hsub_a : (⟨d + 1 - (pL' a).1.val, by omega⟩ : Fin N) = t := by
              ext; dsimp only [t]; rw [ha']; omega
            have hsub_b : (⟨d + 1 - (pL' b).1.val, by omega⟩ : Fin N) =
                (pL ⟨b.val, by omega⟩).1 := by
              ext; dsimp only; rw [hb']; have := (pL ⟨b.val, by omega⟩).2; omega
            have ht_gt : d < t.val := by dsimp only [t]; omega
            have ht_le : t.val ≤ r := by dsimp only [t]; omega
            rw [hsub_a, hsub_b, hHfan t ht_gt ht_le (pL ⟨b.val, by omega⟩).1]
            constructor
            · intro hv0
              have heq_p : pL ⟨b.val, by omega⟩ = pL (Fin.last d) := by ext; rw [hv0, hpL0]
              have hb_last : (⟨b.val, by omega⟩ : Fin (d + 1)) = Fin.last d := pL.injective heq_p
              have hb_d : b.val = d := by
                have := congrArg Fin.val hb_last; simp only [Fin.val_last] at this; exact this
              right; omega
            · rintro (h | h)
              · omega
              · have hb_last : (⟨b.val, by omega⟩ : Fin (d + 1)) = Fin.last d :=
                  Fin.ext (by simp only [Fin.val_last]; omega)
                rw [hb_last, hpL0]
          · have ha_eq : a.val = d + 1 := by omega
            have hb_eq : b.val = d + 1 := by omega
            have ha' : (pL' a).1.val = 0 := by
              rw [hpL'_apply]; dsimp only [pL'_toFun]; simp only [ha, ↓reduceDIte]
            have hb' : (pL' b).1.val = 0 := by
              rw [hpL'_apply]; dsimp only [pL'_toFun]; simp only [hb, ↓reduceDIte]
            have heq : (⟨d + 1 - (pL' a).1.val, by omega⟩ : Fin N) =
                ⟨d + 1 - (pL' b).1.val, by omega⟩ := Fin.ext (by dsimp only; rw [ha', hb'])
            rw [heq]; exact iff_of_false (H.loopless.irrefl _) (by omega)
        refine ⟨H', hH'p, hH's, hH'ext, hH'cut, ⟨pL', hpL'0, hpL'_adj⟩, ?_, ?_⟩
        · intro u hu1 hur v
          by_cases hv : v.val = 0 ∨ d + 1 < v.val
          · rw [hH'out u v (Or.inr hu1) hv]; exact hHfan u (by omega) hur v
          · constructor
            · intro huv
              rw [reflectAlongEdge_adj_iff] at huv
              rcases huv with ⟨hu_le, _, _⟩ | ⟨_, hv', h⟩
              · dsimp only [t] at hu_le; omega
              · have hv0 := (hHfan u (by omega) hur v).mp h; exact False.elim (hv (Or.inl hv0))
            · intro hv0; exact False.elim (hv (Or.inl hv0))
        · intro u v hu hv
          have hu' : u.val = 0 ∨ d + 1 < u.val := hu.imp id (fun h ↦ by omega)
          have hv' : v.val = 0 ∨ d + 1 < v.val := hv.imp id (fun h ↦ by omega)
          exact (hH'out u v hu' hv').trans (hHrest u v hu hv)
  obtain ⟨H, hHp, hHs, hHext, hHcut, ⟨pL, hpL0, hpL_adj⟩, _, hHrest⟩ := hind r hr le_rfl
  obtain ⟨pR, hpR0, hpR_adj⟩ := hrest
  let q_toFun : Fin N → Fin N := fun i ↦
    if hi : i.val ≤ r then (pL ⟨i.val, by omega⟩).1
    else (pR ⟨i.val - r, by omega⟩).1
  let q : Fin N ≃ Fin N :=
    { toFun := q_toFun
      invFun := fun u ↦
        if hu : u.val = 0 then ⟨r, by omega⟩
        else if hu_le : u.val ≤ r then ⟨(pL.symm ⟨u, hu_le⟩).val, by omega⟩
        else ⟨r + (pR.symm ⟨u, Or.inr (by omega)⟩).val, by
          have := (pR.symm ⟨u, Or.inr (by omega)⟩).isLt; omega⟩
      left_inv := fun i ↦ by
        ext; dsimp only [q_toFun]
        by_cases hir : i.val = r
        · have hle : i.val ≤ r := by omega
          simp only [hle, ↓reduceDIte]
          have hp0 : (pL ⟨i.val, by omega⟩).1.val = 0 := by
            have heq : (⟨i.val, by omega⟩ : Fin (r + 1)) = Fin.last r :=
              Fin.ext (by simp only [Fin.val_last]; exact hir)
            rw [heq, hpL0]
          simp only [hp0, ↓reduceDIte]; exact hir.symm
        · by_cases hlt : i.val < r
          · have hle : i.val ≤ r := by omega
            simp only [hle, ↓reduceDIte]
            have hne0 : (pL ⟨i.val, by omega⟩).1.val ≠ 0 := by
              intro h0
              have heq_p : pL ⟨i.val, by omega⟩ = pL (Fin.last r) := by ext; rw [h0, hpL0]
              have := congrArg Fin.val (pL.injective heq_p)
              simp only [Fin.val_last] at this; omega
            have hu_le : (pL ⟨i.val, by omega⟩).1.val ≤ r := (pL ⟨i.val, by omega⟩).2
            simp only [hne0, hu_le, ↓reduceDIte]
            have hsym : pL.symm ⟨(pL ⟨i.val, by omega⟩).1, hu_le⟩ = ⟨i.val, by omega⟩ := by
              have heq : (⟨(pL ⟨i.val, by omega⟩).1, hu_le⟩ : {u : Fin N // u.val ≤ r}) =
                  pL ⟨i.val, by omega⟩ := by ext; rfl
              rw [heq, Equiv.symm_apply_apply]
            exact congrArg Fin.val hsym
          · have hgt : r < i.val := by omega
            have hnot : ¬ i.val ≤ r := by omega
            simp only [hnot, ↓reduceDIte]
            have hne0 : (pR ⟨i.val - r, by omega⟩).1.val ≠ 0 := by
              intro h0
              have heq_p : pR ⟨i.val - r, by omega⟩ = pR ⟨0, by omega⟩ := by ext; rw [h0, hpR0]
              have := congrArg Fin.val (pR.injective heq_p); dsimp at this; omega
            have hnot_le : ¬ (pR ⟨i.val - r, by omega⟩).1.val ≤ r := by
              rcases (pR ⟨i.val - r, by omega⟩).2 with h0 | hgt'
              · exact absurd h0 hne0
              · omega
            simp only [hne0, hnot_le, ↓reduceDIte]
            have hsym : pR.symm ⟨(pR ⟨i.val - r, by omega⟩).1, Or.inr (by omega)⟩ =
                ⟨i.val - r, by omega⟩ := by
              have heq : (⟨(pR ⟨i.val - r, by omega⟩).1, Or.inr (by omega)⟩ :
                  {u : Fin N // u.val = 0 ∨ r < u.val}) = pR ⟨i.val - r, by omega⟩ := by ext; rfl
              rw [heq, Equiv.symm_apply_apply]
            have hval := congrArg Fin.val hsym
            dsimp only at hval; rw [hval]; omega
      right_inv := fun u ↦ by
        ext; dsimp only [q_toFun]
        by_cases hu0 : u.val = 0
        · simp only [hu0, le_rfl, ↓reduceDIte]
          have h1 : (pL ⟨r, by omega⟩).1.val = 0 := by
            have heq : (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp)
            rw [heq, hpL0]
          exact h1
        · by_cases hu_le : u.val ≤ r
          · simp only [hu0, hu_le, ↓reduceDIte]
            have hle : (pL.symm ⟨u, hu_le⟩).val ≤ r := Nat.lt_succ_iff.mp (pL.symm _).isLt
            simp only [hle, ↓reduceDIte]
            have h1 : pL ⟨(pL.symm ⟨u, hu_le⟩).val, by omega⟩ = ⟨u, hu_le⟩ := by
              have heq : (⟨(pL.symm ⟨u, hu_le⟩).val, by omega⟩ : Fin (r + 1)) =
                  pL.symm ⟨u, hu_le⟩ := by ext; rfl
              rw [heq, Equiv.apply_symm_apply]
            exact congrArg (fun x ↦ x.1.val) h1
          · simp only [hu0, hu_le, ↓reduceDIte]
            have hpos_r : 0 < (pR.symm ⟨u, Or.inr (by omega)⟩).val := by
              by_contra h0
              have heq_0 : pR.symm ⟨u, Or.inr (by omega)⟩ = ⟨0, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have heq_u : (⟨u, Or.inr (by omega)⟩ :
                  {v : Fin N // v.val = 0 ∨ r < v.val}) = pR ⟨0, by omega⟩ := by
                rw [← heq_0, Equiv.apply_symm_apply]
              have := congrArg (fun x ↦ x.1.val) heq_u; dsimp at this; omega
            have hnot : ¬ r + (pR.symm ⟨u, Or.inr (by omega)⟩).val ≤ r := by omega
            simp only [hnot, ↓reduceDIte]
            have h1 : pR ⟨r + (pR.symm ⟨u, Or.inr (by omega)⟩).val - r, by omega⟩ =
                ⟨u, Or.inr (by omega)⟩ := by
              have heq : (⟨r + (pR.symm ⟨u, Or.inr (by omega)⟩).val - r, by omega⟩ :
                  Fin (N - r)) = pR.symm ⟨u, Or.inr (by omega)⟩ := by
                ext; dsimp only; omega
              rw [heq, Equiv.apply_symm_apply]
            exact congrArg (fun x ↦ x.1.val) h1 }
  have hq_apply (i : Fin N) : q i = q_toFun i := rfl
  have hq_iso : H ≃g pathGraph N :=
    { toEquiv := q.symm
      map_rel_iff' := by
        intro u v
        suffices ∀ i j : Fin N, (pathGraph N).Adj i j ↔ H.Adj (q i) (q j) by
          simpa using this (q.symm u) (q.symm v)
        intro i j
        have hqr : q ⟨r, by omega⟩ = (pR ⟨0, by omega⟩).1 := by
          rw [hq_apply]; dsimp only [q_toFun]; simp only [le_rfl, ↓reduceDIte]
          ext
          have heq : (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp)
          rw [heq, hpL0, hpR0]
        by_cases hi : i.val ≤ r <;> by_cases hj : j.val ≤ r
        · have hq_i : q i = (pL ⟨i.val, by omega⟩).1 := by
            rw [hq_apply]; dsimp only [q_toFun]; simp only [hi, ↓reduceDIte]
          have hq_j : q j = (pL ⟨j.val, by omega⟩).1 := by
            rw [hq_apply]; dsimp only [q_toFun]; simp only [hj, ↓reduceDIte]
          rw [hq_i, hq_j, hpL_adj, pathGraph_adj_iff, pathGraph_adj_iff]
        · have hj_gt : r < j.val := by omega
          have hj_out : (pR ⟨j.val - r, by omega⟩).1.val ≠ 0 := by
            intro h0
            have heq_p : pR ⟨j.val - r, by omega⟩ = pR ⟨0, by omega⟩ := by ext; rw [h0, hpR0]
            have := congrArg Fin.val (pR.injective heq_p); dsimp at this; omega
          have hj_gt_r : r < (pR ⟨j.val - r, by omega⟩).1.val := by
            rcases (pR ⟨j.val - r, by omega⟩).2 with h0 | hgt'
            · exact absurd h0 hj_out
            · exact hgt'
          by_cases hir : i.val = r
          · have hi_eq : i = ⟨r, by omega⟩ := Fin.ext hir
            rw [hi_eq, hqr]
            have hq_j : q j = (pR ⟨j.val - r, by omega⟩).1 := by
              rw [hq_apply]; dsimp only [q_toFun]; simp only [hj, ↓reduceDIte]
            rw [hq_j, hHrest _ _ (Or.inl hpR0) (Or.inr hj_gt_r), hpR_adj,
              pathGraph_adj_iff, pathGraph_adj_iff]
            dsimp only; omega
          · have hq_i : q i = (pL ⟨i.val, by omega⟩).1 := by
              rw [hq_apply]; dsimp only [q_toFun]; simp only [hi, ↓reduceDIte]
            have hq_j : q j = (pR ⟨j.val - r, by omega⟩).1 := by
              rw [hq_apply]; dsimp only [q_toFun]; simp only [hj, ↓reduceDIte]
            rw [hq_i, hq_j]
            have hi_ne0 : (pL ⟨i.val, by omega⟩).1.val ≠ 0 := by
              intro h0
              have heq_p : pL ⟨i.val, by omega⟩ = pL (Fin.last r) := by ext; rw [h0, hpL0]
              have := congrArg Fin.val (pL.injective heq_p)
              simp only [Fin.val_last] at this; omega
            rw [pathGraph_adj_iff]
            constructor
            · intro h; omega
            · intro hadj; exact absurd (hHcut _ _ (pL ⟨i.val, by omega⟩).2 hj_gt_r hadj) hi_ne0
        · have hi_gt : r < i.val := by omega
          have hi_out : (pR ⟨i.val - r, by omega⟩).1.val ≠ 0 := by
            intro h0
            have heq_p : pR ⟨i.val - r, by omega⟩ = pR ⟨0, by omega⟩ := by ext; rw [h0, hpR0]
            have := congrArg Fin.val (pR.injective heq_p); dsimp at this; omega
          have hi_gt_r : r < (pR ⟨i.val - r, by omega⟩).1.val := by
            rcases (pR ⟨i.val - r, by omega⟩).2 with h0 | hgt'
            · exact absurd h0 hi_out
            · exact hgt'
          by_cases hjr : j.val = r
          · have hj_eq : j = ⟨r, by omega⟩ := Fin.ext hjr
            rw [hj_eq, hqr]
            have hq_i : q i = (pR ⟨i.val - r, by omega⟩).1 := by
              rw [hq_apply]; dsimp only [q_toFun]; simp only [hi, ↓reduceDIte]
            rw [hq_i, hHrest _ _ (Or.inr hi_gt_r) (Or.inl hpR0), hpR_adj,
              pathGraph_adj_iff, pathGraph_adj_iff]
            dsimp only; omega
          · have hq_i : q i = (pR ⟨i.val - r, by omega⟩).1 := by
              rw [hq_apply]; dsimp only [q_toFun]; simp only [hi, ↓reduceDIte]
            have hq_j : q j = (pL ⟨j.val, by omega⟩).1 := by
              rw [hq_apply]; dsimp only [q_toFun]; simp only [hj, ↓reduceDIte]
            rw [hq_i, hq_j]
            have hj_ne0 : (pL ⟨j.val, by omega⟩).1.val ≠ 0 := by
              intro h0
              have heq_p : pL ⟨j.val, by omega⟩ = pL (Fin.last r) := by ext; rw [h0, hpL0]
              have := congrArg Fin.val (pL.injective heq_p)
              simp only [Fin.val_last] at this; omega
            rw [pathGraph_adj_iff]
            constructor
            · intro h; omega
            · intro hadj
              exact absurd (hHcut _ _ (pL ⟨j.val, by omega⟩).2 hi_gt_r hadj.symm) hj_ne0
        · have hi_eq : (q i) = (pR ⟨i.val - r, by omega⟩).1 := by
            rw [hq_apply]; dsimp only [q_toFun]; simp only [hi, ↓reduceDIte]
          have hj_eq : (q j) = (pR ⟨j.val - r, by omega⟩).1 := by
            rw [hq_apply]; dsimp only [q_toFun]; simp only [hj, ↓reduceDIte]
          rw [hi_eq, hj_eq, hHrest _ _ (pR _).2 (pR _).2, hpR_adj,
            pathGraph_adj_iff, pathGraph_adj_iff]
          dsimp only; omega }
  let _instH : DecidableRel H.Adj := Classical.decRel _
  refine ⟨H, _instH, ⟨hHp, ⟨hq_iso⟩⟩, hHs.isConvexPackable, ?_⟩
  convert hHext

theorem cggEdgeCount_caterpillarGraph (s : ℕ) (a : Fin (s + 1) → ℕ) :
    cggEdgeCount (caterpillarGraph s a) = caterpillarEdgeCount s a := by
  classical
  let N := caterpillarNumVertices s a
  let spineEdges : Finset (Sym2 (Fin N)) :=
    Finset.univ.image (fun i : Fin s ↦ s(spineVertex s a i.castSucc, spineVertex s a i.succ))
  let leafEdges : Finset (Sym2 (Fin N)) :=
    (Finset.univ.sigma (fun i : Fin (s + 1) ↦ (Finset.univ : Finset (Fin (a i))))).image
      (fun p ↦ s(spineVertex s a p.1, leafVertex s a p.1 p.2))
  have hedge : (caterpillarGraph s a).edgeFinset = spineEdges ∪ leafEdges := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, caterpillarGraph_adj_iff,
        Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sigma,
        Sym2.eq_iff, spineEdges, leafEdges]
      constructor
      · rintro (⟨i, h | h⟩ | ⟨i, t, h | h⟩)
        · exact Or.inl ⟨i, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
        · exact Or.inl ⟨i, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
        · exact Or.inr ⟨⟨i, t⟩, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
        · exact Or.inr ⟨⟨i, t⟩, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
      · rintro (⟨i, h | h⟩ | ⟨⟨i, t⟩, h | h⟩)
        · exact Or.inl ⟨i, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
        · exact Or.inl ⟨i, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
        · exact Or.inr ⟨i, t, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
        · exact Or.inr ⟨i, t, Or.inr ⟨h.2.symm, h.1.symm⟩⟩
  have hdisj : Disjoint spineEdges leafEdges := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨⟨j, t⟩, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    · have := congrArg Fin.val h2; simp [spineVertex, leafVertex] at this; omega
  have hspine_card : spineEdges.card = s := by
    rw [Finset.card_image_of_injective _ (fun i j hij ↦ by
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · ext; have := congrArg Fin.val h1; simpa [spineVertex] using this
      · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
        simp [spineVertex] at h1' h2'; omega), Finset.card_univ, Fintype.card_fin]
  have hleaf_card : leafEdges.card = ∑ i : Fin (s + 1), a i := by
    rw [Finset.card_image_of_injective _ (fun ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ hij ↦ by
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi : i₁ = i₂ := Fin.ext (by simpa [spineVertex] using congrArg Fin.val h1)
        subst hi
        have ht : t₁ = t₂ := Fin.ext (by
          have := congrArg Fin.val h2; simp [leafVertex] at this; omega)
        rw [ht]
      · have := congrArg Fin.val h1; simp [spineVertex, leafVertex] at this; omega),
      Finset.card_sigma]
    simp [Finset.card_univ, Fintype.card_fin]
  rw [cggEdgeCount_eq_card_edgeFinset, hedge, Finset.card_union_of_disjoint hdisj,
    hspine_card, hleaf_card, caterpillarEdgeCount_def]

/-- Every canonical caterpillar `caterpillarGraph s a` is a plane CGG. -/
theorem isPlaneCGG_caterpillarGraph (s : ℕ) (a : Fin (s + 1) → ℕ) :
    IsPlaneCGG (caterpillarGraph s a) := by
  intro u v x y huv hxy hcr
  have horder : ∀ (p q : Fin (caterpillarNumVertices s a)),
      (caterpillarGraph s a).Adj p q →
      (∃ i : Fin s, (p = spineVertex s a i.castSucc ∧ q = spineVertex s a i.succ) ∨
        (q = spineVertex s a i.castSucc ∧ p = spineVertex s a i.succ)) ∨
      (∃ (i : Fin (s + 1)) (t : Fin (a i)),
        (p = spineVertex s a i ∧ q = leafVertex s a i t) ∨
        (q = spineVertex s a i ∧ p = leafVertex s a i t)) := by
    intro p q hpq
    rcases hpq with ⟨i, h | h⟩ | ⟨i, t, h | h⟩
    · exact Or.inl ⟨i, Or.inl h⟩
    · exact Or.inl ⟨i, Or.inr ⟨h.2, h.1⟩⟩
    · exact Or.inr ⟨i, t, Or.inl h⟩
    · exact Or.inr ⟨i, t, Or.inr ⟨h.2, h.1⟩⟩
  have hno_cross : ∀ (a₁ b₁ a₂ b₂ : Fin (caterpillarNumVertices s a)),
      (caterpillarGraph s a).Adj a₁ b₁ → a₁.val < b₁.val →
      (caterpillarGraph s a).Adj a₂ b₂ → a₂.val < b₂.val →
      ¬ (a₁.val < a₂.val ∧ a₂.val < b₁.val ∧ b₁.val < b₂.val) := by
    intro a₁ b₁ a₂ b₂ hadj1 hlt1 hadj2 hlt2 ⟨h12, h21, h12'⟩
    rcases horder a₁ b₁ hadj1 with
      ⟨i₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i₁, t₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases horder a₂ b₂ hadj2 with ⟨i₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i₂, t₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    all_goals
      simp only [spineVertex, leafVertex, Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2 h12 h21 h12'
      try omega
    · by_cases hi : i₁ = i₂
      · subst hi; omega
      · by_cases hilt : i₁ < i₂
        · have hle : leafPrefix a i₂ + a i₂ ≤ leafPrefix a i₁ := by
            have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ i₂ < j) ∪ {i₂} ⊆
                Finset.univ.filter (fun j : Fin (s + 1) ↦ i₁ < j) := by
              intro j hj
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hj
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases hj with ⟨_, h⟩ | rfl
              · exact lt_trans hilt h
              · exact hilt
            have hd : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ i₂ < j)) {i₂} := by
              rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
            calc leafPrefix a i₂ + a i₂
                = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ i₂ < j) ∪ {i₂}, a j := by
                    rw [Finset.sum_union hd, Finset.sum_singleton]; rfl
              _ ≤ leafPrefix a i₁ := Finset.sum_le_sum_of_subset hsub
          omega
        · have hgt : i₂ < i₁ := lt_of_le_of_ne (not_lt.mp hilt) (Ne.symm hi)
          have hle : leafPrefix a i₁ + a i₁ ≤ leafPrefix a i₂ := by
            have hsub : Finset.univ.filter (fun j : Fin (s + 1) ↦ i₁ < j) ∪ {i₁} ⊆
                Finset.univ.filter (fun j : Fin (s + 1) ↦ i₂ < j) := by
              intro j hj
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hj
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases hj with ⟨_, h⟩ | rfl
              · exact lt_trans hgt h
              · exact hgt
            have hd : Disjoint (Finset.univ.filter (fun j : Fin (s + 1) ↦ i₁ < j)) {i₁} := by
              rw [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
            calc leafPrefix a i₁ + a i₁
                = ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) ↦ i₁ < j) ∪ {i₁}, a j := by
                    rw [Finset.sum_union hd, Finset.sum_singleton]; rfl
              _ ≤ leafPrefix a i₂ := Finset.sum_le_sum_of_subset hsub
          omega
  rcases lt_or_gt_of_ne huv.ne with huv_lt | hvu_lt <;>
    rcases lt_or_gt_of_ne hxy.ne with hxy_lt | hyx_lt
  · rw [cyclicCrosses_iff_lt huv_lt hxy_lt] at hcr
    rcases hcr with h | h
    · exact hno_cross u v x y huv huv_lt hxy hxy_lt h
    · exact hno_cross x y u v hxy hxy_lt huv huv_lt h
  · rw [cyclicCrosses_swap_right, cyclicCrosses_iff_lt huv_lt hyx_lt] at hcr
    rcases hcr with h | h
    · exact hno_cross u v y x huv huv_lt hxy.symm hyx_lt h
    · exact hno_cross y x u v hxy.symm hyx_lt huv huv_lt h
  · rw [cyclicCrosses_swap_left, cyclicCrosses_iff_lt hvu_lt hxy_lt] at hcr
    rcases hcr with h | h
    · exact hno_cross v u x y huv.symm hvu_lt hxy hxy_lt h
    · exact hno_cross x y v u hxy hxy_lt huv.symm hvu_lt h
  · rw [cyclicCrosses_swap_left, cyclicCrosses_swap_right,
      cyclicCrosses_iff_lt hvu_lt hyx_lt] at hcr
    rcases hcr with h | h
    · exact hno_cross v u y x huv.symm hvu_lt hxy.symm hyx_lt h
    · exact hno_cross y x v u hxy.symm hyx_lt huv.symm hvu_lt h

end PlaneConvexCaterpillars

end Papers.arxiv_2111_03933
