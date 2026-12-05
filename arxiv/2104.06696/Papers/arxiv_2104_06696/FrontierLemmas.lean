module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Sasaki, "Cost-constrained Minimal
   Steiner Tree Enumeration by Binary Decision Diagram", arXiv:2104.06696,
   https://arxiv.org/abs/2104.06696. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06696.Defs
public import Papers.arxiv_2104_06696.SteinerTrees

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Frontier Equivalence and Sink-Predicate Soundness (Lemmas 1–2)

This module formalizes Lemmas 1 and 2 of Section 3.2 in Yuya Sasaki, *Cost-constrained Minimal
Steiner Tree Enumeration by Binary Decision Diagram* (`arXiv:2104.06696`, `main.tex:578-669`):

- **Lemma 1 (`mergeNode_equivalence`, `main.tex:578-588`)**: two locally valid partial states
  with identical `FrontierEquiv` attributes at step `i` admit identical minimal Steiner tree
  extensions over `unprocessedEdges edges i`, and merging costs by `min` preserves lower bounds
  (`main.tex:602-603`).
- **Lemma 2 (`main.tex:643-669`)**:
  - `isZeroSink_sound`: all six pruning rules of `isZeroSink` exclude only states with no
    cost-constrained minimal Steiner tree completion.
  - `not_isOneSink_false`: excluding the current edge from a locally valid state never produces
    a Steiner tree.
  - Compiling Case-1 counterexamples (`paperIsOneSink_unsound_nonminimal_C4`,
    `paperIsOneSink_unsound_disconnected_C5`, `paperIsOneSink_incomplete_empty_frontier`) to the
    literal `paperIsOneSink` formula (`main.tex:613-619`) together with the sharp repair
    `repairedIsOneSink_iff_isCostConstrainedMinimalSteinerTree`.

## Main results

* `Papers.arxiv_2104_06696.mergeNode_equivalence`
* `Papers.arxiv_2104_06696.isZeroSink_sound`
* `Papers.arxiv_2104_06696.paperIsOneSink_unsound_nonminimal_C4`,
  `Papers.arxiv_2104_06696.paperIsOneSink_unsound_disconnected_C5`,
  `Papers.arxiv_2104_06696.paperIsOneSink_incomplete_empty_frontier`
* `Papers.arxiv_2104_06696.repairedIsOneSink_iff_isMinimalSteinerTree_and_cost`,
  `Papers.arxiv_2104_06696.repairedIsOneSink_iff_isCostConstrainedMinimalSteinerTree`
-/

public section

namespace Papers.arxiv_2104_06696

open SimpleGraph

section GraphFrontierHelpers

variable {V : Type*} [DecidableEq V] {m : ℕ}

omit [DecidableEq V] in
private def walkDrop {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b) (k : ℕ), k ≤ w.length → G.Walk (w.getVert k) b
  | _, _, w, 0, _ => w.copy (Walk.getVert_zero w).symm rfl
  | _, _, .nil, _ + 1, hk => absurd hk (by simp)
  | _, _, .cons _ q, k + 1, hk => walkDrop q k (Nat.le_of_succ_le_succ hk)

omit [DecidableEq V] in
private lemma length_walkDrop {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b) (k : ℕ) (hk : k ≤ w.length),
      (walkDrop w k hk).length = w.length - k
  | _, _, _, 0, _ => by simp [walkDrop]
  | _, _, .nil, _ + 1, hk => absurd hk (by simp)
  | _, _, .cons _ q, k + 1, hk => by
    simp only [walkDrop, Walk.length_cons, Nat.succ_sub_succ_eq_sub]
    exact length_walkDrop q k (Nat.le_of_succ_le_succ hk)

omit [DecidableEq V] in
private lemma walk_getVert_adj {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b) {j : ℕ}, j < w.length → G.Adj (w.getVert j) (w.getVert (j + 1))
  | _, _, .nil, _, hj => absurd hj (by simp)
  | _, _, .cons hab p, 0, _ => by simpa [Walk.getVert_zero, Walk.getVert_cons_succ] using hab
  | _, _, .cons _ q, j + 1, hj => walk_getVert_adj q (Nat.lt_of_succ_lt_succ hj)

omit [DecidableEq V] in
/-- Reachability in `fromEdgeSet` is monotone in the edge set. -/
theorem sameComp_mono {S₁ S₂ : Finset (Sym2 V)} (h : S₁ ⊆ S₂) {u v : V}
    (hr : SameComp S₁ u v) : SameComp S₂ u v := by
  rw [sameComp_iff] at hr ⊢
  obtain ⟨w⟩ := hr
  exact ⟨w.map (SimpleGraph.Hom.ofLE (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)))⟩

omit [DecidableEq V] in
/-- Endpoints of an edge in `S` lie in the same connected component of `S`. -/
theorem sameComp_of_mem_edge {S : Finset (Sym2 V)} {u v : V} (he : s(u, v) ∈ S) :
    SameComp S u v := by
  by_cases huv : u = v
  · subst huv; exact sameComp_refl S u
  · rw [sameComp_iff]
    exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj (s := _)).mpr ⟨he, huv⟩)

/-- Distinct vertices in the same component of `S` both have positive present degree. -/
theorem presentDeg_pos_of_sameComp_ne {S : Finset (Sym2 V)} {u v : V}
    (hr : SameComp S u v) (hne : u ≠ v) :
    0 < presentDeg S u ∧ 0 < presentDeg S v := by
  have h1 : ∀ {a b : V}, SameComp S a b → a ≠ b → 0 < presentDeg S a := by
    intro a b hab hne'
    obtain ⟨w⟩ := sameComp_iff.mp hab
    cases w with
    | nil => exact absurd rfl hne'
    | cons hadj _ =>
      have he := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hadj).1
      exact incidentCount_pos_iff.mpr ⟨_, he, by simp⟩
  exact ⟨h1 hr hne, h1 (sameComp_symm hr) hne.symm⟩

/-- Any vertex in the same component of `S` as an edge endpoint has positive present degree. -/
theorem presentDeg_pos_of_mem_edgeVerts_sameComp {S : Finset (Sym2 V)} {u v : V}
    (hu : u ∈ edgeVerts S) (hr : SameComp S u v) : 0 < presentDeg S v := by
  by_cases huv : u = v
  · subst huv
    obtain ⟨e, heS, hue⟩ := mem_edgeVerts.mp hu
    exact incidentCount_pos_iff.mpr ⟨e, heS, hue⟩
  · exact (presentDeg_pos_of_sameComp_ne hr huv).2

/-- A vertex of positive present degree in `S` belongs to `edgeVerts S`. -/
theorem mem_edgeVerts_of_presentDeg_pos {S : Finset (Sym2 V)} {v : V}
    (h : 0 < presentDeg S v) : v ∈ edgeVerts S := by
  obtain ⟨e, he, hve⟩ := incidentCount_pos_iff.mp h
  exact mem_edgeVerts.mpr ⟨e, he, hve⟩

/-- A vertex outside `edgeVerts S` is only connected to itself in `S`. -/
theorem sameComp_eq_of_not_mem_edgeVerts {S : Finset (Sym2 V)} {u v : V}
    (hu : u ∉ edgeVerts S) : SameComp S u v ↔ u = v := by
  constructor
  · intro hr
    by_contra hne
    exact hu (mem_edgeVerts_of_presentDeg_pos (presentDeg_pos_of_sameComp_ne hr hne).1)
  · rintro rfl; exact sameComp_refl S u

omit [DecidableEq V] in
/-- Reachability in `(fromEdgeSet S).induce (treeVerts T S)` coincides with `SameComp S`. -/
theorem induce_treeVerts_reachable_iff {T : Finset V} {S : Finset (Sym2 V)}
    {a b : treeVerts T S} :
    ((SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).induce (treeVerts T S)).Reachable a b ↔
      SameComp S a.1 b.1 := by
  rw [sameComp_iff]
  constructor
  · rintro ⟨w⟩
    exact ⟨w.map (SimpleGraph.Embedding.induce (treeVerts T S)).toHom⟩
  · rintro ⟨w⟩
    have hsupp : ∀ {u v : V} (p : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Walk u v),
        u ∈ treeVerts T S → ∀ x ∈ p.support, x ∈ treeVerts T S := by
      intro u v p hu x hx
      induction p with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ hu
      | @cons u' b' _ hab p' ih =>
        have he : s(u', b') ∈ S := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hab).1
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact hu
        · exact ih (Or.inr ⟨s(u', b'), he, by simp⟩) hrest
    exact ⟨w.induce (treeVerts T S) (hsupp w a.2)⟩

/-- A vertex incident to both a processed subset `S` and an unprocessed subset `R` lies on the
frontier. -/
theorem mem_frontier_of_mem_edgeVerts {edges : Fin m → Sym2 V} {i : ℕ}
    {S R : Finset (Sym2 V)} (hS : S ⊆ processedEdges edges i) (hR : R ⊆ unprocessedEdges edges i)
    {v : V} (hvS : v ∈ edgeVerts S) (hvR : v ∈ edgeVerts R) :
    v ∈ frontier edges i := by
  rw [mem_frontier_iff]
  obtain ⟨e₁, he₁, hve₁⟩ := mem_edgeVerts.mp hvS
  obtain ⟨e₂, he₂, hve₂⟩ := mem_edgeVerts.mp hvR
  exact ⟨⟨e₁, hS he₁, hve₁⟩, ⟨e₂, hR he₂, hve₂⟩⟩

private lemma frontier_succ_subset {edges : Fin m → Sym2 V} {i : ℕ} (hi : i < m)
    {u v : V} (he : edges ⟨i, hi⟩ = s(u, v)) :
    frontier edges (i + 1) ⊆ insert u (insert v (frontier edges i)) := by
  intro w hw
  rw [mem_frontier_iff] at hw
  obtain ⟨⟨e₁, he₁, hwe₁⟩, ⟨e₂, he₂, hwe₂⟩⟩ := hw
  rw [processedEdges_succ edges hi, Finset.mem_insert, he] at he₁
  have he₂' : e₂ ∈ unprocessedEdges edges i := by
    rw [unprocessedEdges_eq_insert_succ edges hi]
    exact Finset.mem_insert_of_mem he₂
  rcases he₁ with rfl | he₁
  · rcases Sym2.mem_iff.mp hwe₁ with rfl | rfl <;> simp
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (mem_frontier_iff.mpr ⟨⟨e₁, he₁, hwe₁⟩, ⟨e₂, he₂', hwe₂⟩⟩))

/-- Reachability on `frontier edges i ∪ edgeVerts R` transfers across frontier-equivalent
processed prefixes. -/
theorem sameComp_union_transfer {edges : Fin m → Sym2 V} {i : ℕ}
    {S₁ S₂ R : Finset (Sym2 V)}
    (hS₁ : S₁ ⊆ processedEdges edges i) (hR : R ⊆ unprocessedEdges edges i)
    (hEq : ∀ f₁ ∈ frontier edges i, ∀ f₂ ∈ frontier edges i, SameComp S₁ f₁ f₂ → SameComp S₂ f₁ f₂)
    {a b : V} (ha : a ∈ frontier edges i ∨ a ∈ edgeVerts R)
    (hb : b ∈ frontier edges i ∨ b ∈ edgeVerts R)
    (hr : SameComp (S₁ ∪ R) a b) :
    SameComp (S₂ ∪ R) a b := by
  classical
  let H₁ := SimpleGraph.fromEdgeSet ((S₁ ∪ R : Finset (Sym2 V)) : Set (Sym2 V))
  let H₂ := SimpleGraph.fromEdgeSet ((S₂ ∪ R : Finset (Sym2 V)) : Set (Sym2 V))
  obtain ⟨w⟩ := sameComp_iff.mp hr
  rw [sameComp_iff]
  suffices ∀ n : ℕ, ∀ (x y : V),
      (x ∈ frontier edges i ∨ x ∈ edgeVerts R) →
      (y ∈ frontier edges i ∨ y ∈ edgeVerts R) →
      ∀ (p : H₁.Walk x y), p.length ≤ n → H₂.Reachable x y from
    this w.length a b ha hb w le_rfl
  intro n
  induction n with
  | zero =>
    intro x y _ _ p hp
    cases p with
    | nil => exact Reachable.refl x
    | cons _ _ => simp at hp
  | succ n ih =>
    intro x y hx hy p hp
    cases p with
    | nil => exact Reachable.refl x
    | @cons _ c _ hxc q =>
      have hmem : s(x, c) ∈ S₁ ∪ R := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hxc).1
      have hne : x ≠ c := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hxc).2
      rcases Finset.mem_union.mp hmem with hS1 | hR1
      · have hxS : x ∈ edgeVerts S₁ := mem_edgeVerts.mpr ⟨s(x, c), hS1, by simp⟩
        have hxF : x ∈ frontier edges i :=
          hx.elim id fun hxR => mem_frontier_of_mem_edgeVerts hS₁ hR hxS hxR
        let P : ℕ → Prop := fun k =>
          0 < k ∧ k ≤ (Walk.cons hxc q).length ∧
            ((Walk.cons hxc q).getVert k ∈ frontier edges i ∨
              (Walk.cons hxc q).getVert k ∈ edgeVerts R)
        have hPex : ∃ k, P k := ⟨(Walk.cons hxc q).length, by simp, le_rfl, by simpa using hy⟩
        let k := Nat.find hPex
        have hkP : P k := Nat.find_spec hPex
        have hk_pos : 0 < k := hkP.1
        have hk_le : k ≤ (Walk.cons hxc q).length := hkP.2.1
        have hk_min : ∀ j, 0 < j → j < k →
            (Walk.cons hxc q).getVert j ∉ frontier edges i ∧
              (Walk.cons hxc q).getVert j ∉ edgeVerts R := by
          intro j hjpos hjlt
          have hnot := Nat.find_min hPex hjlt
          simp only [P, not_and, not_or] at hnot
          exact hnot hjpos (le_trans hjlt.le hk_le)
        have hedgeS1 : ∀ j < k,
            s((Walk.cons hxc q).getVert j, (Walk.cons hxc q).getVert (j + 1)) ∈ S₁ := by
          intro j hj
          cases j with
          | zero => simpa using hS1
          | succ j' =>
            have hadj_j := walk_getVert_adj (Walk.cons hxc q) (lt_of_lt_of_le hj hk_le)
            have hmem_j := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hadj_j).1
            rcases Finset.mem_union.mp hmem_j with h | h
            · exact h
            · exfalso
              exact (hk_min (j' + 1) (Nat.succ_pos j') hj).2
                (mem_edgeVerts.mpr ⟨_, h, by simp⟩)
        have hd_in_S1 : (Walk.cons hxc q).getVert k ∈ edgeVerts S₁ := by
          have hk1 : k - 1 < k := Nat.sub_lt hk_pos Nat.zero_lt_one
          have he := hedgeS1 (k - 1) hk1
          rw [Nat.sub_add_cancel hk_pos] at he
          exact mem_edgeVerts.mpr ⟨_, he, by simp⟩
        have hdF : (Walk.cons hxc q).getVert k ∈ frontier edges i :=
          hkP.2.2.elim id fun hdR => mem_frontier_of_mem_edgeVerts hS₁ hR hd_in_S1 hdR
        have hreachS1 : ∀ m' ≤ k, SameComp S₁ x ((Walk.cons hxc q).getVert m') := by
          intro m'
          induction m' with
          | zero => intro _; exact sameComp_refl S₁ x
          | succ m' ihm =>
            intro hm'
            have hprev := ihm (Nat.le_of_succ_le hm')
            exact sameComp_trans hprev (sameComp_of_mem_edge (hedgeS1 m' hm'))
        have hreachS2 : SameComp S₂ x ((Walk.cons hxc q).getVert k) :=
          hEq x hxF _ hdF (hreachS1 k le_rfl)
        have h1 : H₂.Reachable x ((Walk.cons hxc q).getVert k) :=
          sameComp_iff.mp (sameComp_mono Finset.subset_union_left hreachS2)
        have hdrop_len : (walkDrop (Walk.cons hxc q) k hk_le).length ≤ n := by
          rw [length_walkDrop]
          simp only [Walk.length_cons] at hp ⊢
          omega
        have h2 : H₂.Reachable ((Walk.cons hxc q).getVert k) y :=
          ih _ y (Or.inl hdF) hy (walkDrop (Walk.cons hxc q) k hk_le) hdrop_len
        exact h1.trans h2
      · have hcR : c ∈ edgeVerts R := mem_edgeVerts.mpr ⟨s(x, c), hR1, by simp⟩
        have hxc2 : H₂.Adj x c :=
          (SimpleGraph.fromEdgeSet_adj (s := _)).mpr ⟨Finset.mem_union_right S₂ hR1, hne⟩
        have hrest : H₂.Reachable c y :=
          ih c y (Or.inr hcR) hy q (Nat.le_of_succ_le_succ hp)
        exact hxc2.reachable.trans hrest

/-- Acyclicity of `S ∪ R` transfers across frontier-equivalent acyclic processed prefixes. -/
theorem isAcyclic_union_of_frontierEquiv {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) {T : Finset V} {i : ℕ}
    {S₁ S₂ R : Finset (Sym2 V)}
    (hS₁ : S₁ ⊆ processedEdges edges i) (hS₂ : S₂ ⊆ processedEdges edges i)
    (hR : R ⊆ unprocessedEdges edges i)
    (hAc₂ : (SimpleGraph.fromEdgeSet (S₂ : Set (Sym2 V))).IsAcyclic)
    (hEq : FrontierEquiv edges T i S₁ S₂)
    (hAc₁R : (SimpleGraph.fromEdgeSet ((S₁ ∪ R : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic) :
    (SimpleGraph.fromEdgeSet ((S₂ ∪ R : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := by
  let H₁ := SimpleGraph.fromEdgeSet ((S₁ ∪ R : Finset (Sym2 V)) : Set (Sym2 V))
  let H₂ := SimpleGraph.fromEdgeSet ((S₂ ∪ R : Finset (Sym2 V)) : Set (Sym2 V))
  have hdisj₁ : Disjoint S₁ R :=
    (disjoint_processedEdges_unprocessedEdges hinj i).mono hS₁ hR
  have hdisj₂ : Disjoint S₂ R :=
    (disjoint_processedEdges_unprocessedEdges hinj i).mono hS₂ hR
  have hbridgeR : ∀ e ∈ R, e ∈ H₂.edgeSet → H₂.IsBridge e := by
    intro e heR heEdge
    induction e using Sym2.ind with
    | _ x y =>
      have hadj₂ : H₂.Adj x y := (SimpleGraph.mem_edgeSet _).mp heEdge
      have hne : x ≠ y := hadj₂.ne
      rw [SimpleGraph.isBridge_iff]
      intro hreach
      have hle : H₂.deleteEdges {s(x, y)} ≤
          SimpleGraph.fromEdgeSet ((S₂ ∪ R.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V)) := by
        intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
        refine ⟨?_, hab.1.2⟩
        rcases Finset.mem_union.mp hab.1.1 with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hab.2, h⟩)
      obtain ⟨w⟩ := hreach
      have hr2 : SameComp (S₂ ∪ R.erase s(x, y)) x y :=
        sameComp_iff.mpr ⟨w.map (SimpleGraph.Hom.ofLE hle)⟩
      have hx_deg : 0 < presentDeg (S₂ ∪ R.erase s(x, y)) x :=
        (presentDeg_pos_of_sameComp_ne hr2 hne).1
      have hy_deg : 0 < presentDeg (S₂ ∪ R.erase s(x, y)) y :=
        (presentDeg_pos_of_sameComp_ne hr2 hne).2
      have hmem_or : ∀ z, z ∈ edgeVerts R → 0 < presentDeg (S₂ ∪ R.erase s(x, y)) z →
          z ∈ frontier edges i ∨ z ∈ edgeVerts (R.erase s(x, y)) := by
        intro z hzR hzdeg
        obtain ⟨e', he', hze'⟩ := incidentCount_pos_iff.mp hzdeg
        rcases Finset.mem_union.mp he' with h | h
        · exact Or.inl (mem_frontier_of_mem_edgeVerts hS₂ hR
            (mem_edgeVerts.mpr ⟨e', h, hze'⟩) hzR)
        · exact Or.inr (mem_edgeVerts.mpr ⟨e', h, hze'⟩)
      have hx_mem := hmem_or x (mem_edgeVerts.mpr ⟨s(x, y), heR, by simp⟩) hx_deg
      have hy_mem := hmem_or y (mem_edgeVerts.mpr ⟨s(x, y), heR, by simp⟩) hy_deg
      have hr1 : SameComp (S₁ ∪ R.erase s(x, y)) x y :=
        sameComp_union_transfer hS₂ ((Finset.erase_subset _ R).trans hR)
          (fun f₁ hf₁ f₂ hf₂ h => (hEq.sameComp_iff f₁ hf₁ f₂ hf₂).mpr h)
          hx_mem hy_mem hr2
      have hle1 : SimpleGraph.fromEdgeSet
          ((S₁ ∪ R.erase s(x, y) : Finset (Sym2 V)) : Set (Sym2 V)) ≤
          H₁.deleteEdges {s(x, y)} := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]
        rcases Finset.mem_union.mp hab.1 with h | h
        · refine ⟨⟨Finset.mem_union_left _ h, hab.2⟩, fun hEq' => ?_⟩
          exact Finset.disjoint_left.mp hdisj₁ h (hEq' ▸ heR)
        · exact ⟨⟨Finset.mem_union_right _ (Finset.mem_of_mem_erase h), hab.2⟩,
            (Finset.mem_erase.mp h).1⟩
      obtain ⟨w₁⟩ := sameComp_iff.mp hr1
      have hreach1 : (H₁.deleteEdges {s(x, y)}).Reachable x y :=
        ⟨w₁.map (SimpleGraph.Hom.ofLE hle1)⟩
      have hadj₁ : H₁.Adj x y :=
        (SimpleGraph.fromEdgeSet_adj (s := _)).mpr ⟨Finset.mem_union_right S₁ heR, hne⟩
      have hbr₁ : H₁.IsBridge s(x, y) :=
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAc₁R) hadj₁
      exact SimpleGraph.isBridge_iff.mp hbr₁ hreach1
  intro v c hc
  by_cases hall : ∀ e ∈ c.edges, e ∈ (SimpleGraph.fromEdgeSet (S₂ : Set (Sym2 V))).edgeSet
  · exact hAc₂ (c.transfer (SimpleGraph.fromEdgeSet (S₂ : Set (Sym2 V))) hall) (hc.transfer hall)
  · push Not at hall
    obtain ⟨e, hec, henot⟩ := hall
    have heH2 : e ∈ H₂.edgeSet := Walk.edges_subset_edgeSet c hec
    have heR : e ∈ R := by
      induction e using Sym2.ind with
      | _ a b =>
        have hadj := (SimpleGraph.fromEdgeSet_adj (s := _)).mp ((SimpleGraph.mem_edgeSet _).mp heH2)
        rcases Finset.mem_union.mp hadj.1 with h | h
        · exact absurd ((SimpleGraph.fromEdgeSet_adj (s := _)).mpr ⟨h, hadj.2⟩) henot
        · exact h
    exact (SimpleGraph.isBridge_iff_forall_cycle_notMem heH2).mp (hbridgeR e heR heH2) c hc hec

end GraphFrontierHelpers

/-! ### Section 1: Lemma 1 (`mergeNode` Equivalence, `main.tex:578-588`) -/

section Lemma1

variable {V : Type*} [DecidableEq V] {m : ℕ}

/-- `FrontierEquiv` is reflexive. -/
theorem frontierEquiv_refl (edges : Fin m → Sym2 V) (T : Finset V) (i : ℕ)
    (S : Finset (Sym2 V)) : FrontierEquiv edges T i S S :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => rfl⟩

/-- `FrontierEquiv` is symmetric. -/
theorem frontierEquiv_symm {edges : Fin m → Sym2 V} {T : Finset V} {i : ℕ}
    {S₁ S₂ : Finset (Sym2 V)} (h : FrontierEquiv edges T i S₁ S₂) :
    FrontierEquiv edges T i S₂ S₁ :=
  ⟨fun f₁ hf₁ f₂ hf₂ => (h.sameComp_iff f₁ hf₁ f₂ hf₂).symm,
    fun f hf => (h.terminalCount_pos_iff f hf).symm,
    fun f hf => (h.presentDeg_eq f hf).symm⟩

/-- `FrontierEquiv` is transitive. -/
theorem frontierEquiv_trans {edges : Fin m → Sym2 V} {T : Finset V} {i : ℕ}
    {S₁ S₂ S₃ : Finset (Sym2 V)}
    (h₁₂ : FrontierEquiv edges T i S₁ S₂) (h₂₃ : FrontierEquiv edges T i S₂ S₃) :
    FrontierEquiv edges T i S₁ S₃ :=
  ⟨fun f₁ hf₁ f₂ hf₂ => (h₁₂.sameComp_iff f₁ hf₁ f₂ hf₂).trans (h₂₃.sameComp_iff f₁ hf₁ f₂ hf₂),
    fun f hf => (h₁₂.terminalCount_pos_iff f hf).trans (h₂₃.terminalCount_pos_iff f hf),
    fun f hf => (h₁₂.presentDeg_eq f hf).trans (h₂₃.presentDeg_eq f hf)⟩

private lemma isMinimalSteinerTree_union_imp {G : SimpleGraph V} {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) (hedges : ∀ j, edges j ∈ G.edgeSet)
    {T : Finset V} (hT : 2 ≤ T.card) {i : ℕ} {S₁ S₂ : Finset (Sym2 V)}
    (hV₁ : LocallyValid edges T i S₁) (hV₂ : LocallyValid edges T i S₂)
    (hEq : FrontierEquiv edges T i S₁ S₂)
    {R : Finset (Sym2 V)} (hR : R ⊆ unprocessedEdges edges i)
    (hM₁ : IsMinimalSteinerTree G T (S₁ ∪ R)) :
    IsMinimalSteinerTree G T (S₂ ∪ R) := by
  have hsubG : ((S₂ ∪ R : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rw [Finset.mem_coe, Finset.mem_union] at he
    rcases he with h | h
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hV₂.subset_processed h)
      exact hedges j
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hR h)
      exact hedges j
  have hAc₁R : (SimpleGraph.fromEdgeSet ((S₁ ∪ R : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic :=
    (isAcyclic_fromEdgeSet_iff_induce_treeVerts T hM₁.isSteinerTree.subset_edgeSet).mpr
      hM₁.isSteinerTree.isTree.isAcyclic
  have hAc₂R : (SimpleGraph.fromEdgeSet ((S₂ ∪ R : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic :=
    isAcyclic_union_of_frontierEquiv hinj hV₁.subset_processed hV₂.subset_processed hR
      hV₂.acyclic hEq hAc₁R
  -- Every terminal reaches a boundary witness in `frontier edges i ∪ edgeVerts R` that reaches
  -- some terminal in `S₁`.
  have hterm_wit : ∀ t ∈ T, ∃ w, (w ∈ frontier edges i ∨ w ∈ edgeVerts R) ∧
      SameComp S₂ t w ∧ ∃ t' ∈ T, SameComp S₁ w t' := by
    intro t ht
    by_cases hproc : ∃ e ∈ processedEdges edges i, t ∈ e
    · obtain ⟨f, hf, htf⟩ := hV₂.past_terminals_reach_frontier t ht hproc
      have hpos₂ : 0 < terminalCount T S₂ f := terminalCount_pos_iff.mpr ⟨t, ht, sameComp_symm htf⟩
      have hpos₁ : 0 < terminalCount T S₁ f := (hEq.terminalCount_pos_iff f hf).mpr hpos₂
      obtain ⟨t', ht', hft'⟩ := terminalCount_pos_iff.mp hpos₁
      exact ⟨f, Or.inl hf, htf, t', ht', hft'⟩
    · have hpos := incidentCount_pos_of_isSteinerTree hT hM₁.isSteinerTree
        (mem_treeVerts_of_mem_terminals ht)
      obtain ⟨e, he, hte⟩ := incidentCount_pos_iff.mp hpos
      have heR : e ∈ R := by
        rcases Finset.mem_union.mp he with h | h
        · exact absurd ⟨e, hV₁.subset_processed h, hte⟩ hproc
        · exact h
      exact ⟨t, Or.inr (mem_edgeVerts.mpr ⟨e, heR, hte⟩), sameComp_refl S₂ t, t, ht,
        sameComp_refl S₁ t⟩
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨w₀, hw₀, ht₀w₀, t₀', ht₀', hw₀t₀'⟩ := hterm_wit t₀ ht₀
  have hreach_t₀ : ∀ v ∈ treeVerts T (S₂ ∪ R), SameComp (S₂ ∪ R) v t₀ := by
    intro v hv
    rcases hv with hvT | ⟨e, he, hve⟩
    · obtain ⟨w, hw, hvw, t', ht', hwt'⟩ := hterm_wit v hvT
      have h1 : SameComp (S₁ ∪ R) w w₀ := by
        have h1a : SameComp (S₁ ∪ R) w t' := sameComp_mono Finset.subset_union_left hwt'
        have h1b : SameComp (S₁ ∪ R) t' t₀' := induce_treeVerts_reachable_iff.mp
          (hM₁.isSteinerTree.isTree.connected ⟨t', mem_treeVerts_of_mem_terminals ht'⟩
            ⟨t₀', mem_treeVerts_of_mem_terminals ht₀'⟩)
        have h1c : SameComp (S₁ ∪ R) t₀' w₀ :=
          sameComp_symm (sameComp_mono Finset.subset_union_left hw₀t₀')
        exact sameComp_trans h1a (sameComp_trans h1b h1c)
      have h2 : SameComp (S₂ ∪ R) w w₀ :=
        sameComp_union_transfer hV₁.subset_processed hR
          (fun f₁ hf₁ f₂ hf₂ h => (hEq.sameComp_iff f₁ hf₁ f₂ hf₂).mp h) hw hw₀ h1
      exact sameComp_trans (sameComp_mono Finset.subset_union_left hvw)
        (sameComp_trans h2 (sameComp_symm (sameComp_mono Finset.subset_union_left ht₀w₀)))
    · rcases Finset.mem_union.mp he with heS₂ | heR
      · obtain ⟨f, hf, hvf⟩ := hV₂.edges_reach_frontier e heS₂
        have hfdeg₂ : 0 < presentDeg S₂ f :=
          presentDeg_pos_of_mem_edgeVerts_sameComp (mem_edgeVerts.mpr ⟨e, heS₂, hve⟩) (hvf v hve)
        have hfdeg₁ : 0 < presentDeg S₁ f := by rwa [hEq.presentDeg_eq f hf]
        have hf_in₁ : f ∈ treeVerts T (S₁ ∪ R) :=
          Or.inr (mem_edgeVerts.mp (mem_edgeVerts_of_presentDeg_pos hfdeg₁) |> fun ⟨e', he', h⟩ =>
            ⟨e', Finset.mem_union_left R he', h⟩)
        have h1 : SameComp (S₁ ∪ R) f w₀ :=
          sameComp_trans
            (induce_treeVerts_reachable_iff.mp
              (hM₁.isSteinerTree.isTree.connected ⟨f, hf_in₁⟩
                ⟨t₀', mem_treeVerts_of_mem_terminals ht₀'⟩))
            (sameComp_symm (sameComp_mono Finset.subset_union_left hw₀t₀'))
        have h2 : SameComp (S₂ ∪ R) f w₀ :=
          sameComp_union_transfer hV₁.subset_processed hR
            (fun f₁ hf₁ f₂ hf₂ h => (hEq.sameComp_iff f₁ hf₁ f₂ hf₂).mp h) (Or.inl hf) hw₀ h1
        exact sameComp_trans (sameComp_mono Finset.subset_union_left (hvf v hve))
          (sameComp_trans h2 (sameComp_symm (sameComp_mono Finset.subset_union_left ht₀w₀)))
      · have hv_in₁ : v ∈ treeVerts T (S₁ ∪ R) :=
          Or.inr ⟨e, Finset.mem_union_right S₁ heR, hve⟩
        have h1 : SameComp (S₁ ∪ R) v w₀ :=
          sameComp_trans
            (induce_treeVerts_reachable_iff.mp
              (hM₁.isSteinerTree.isTree.connected ⟨v, hv_in₁⟩
                ⟨t₀', mem_treeVerts_of_mem_terminals ht₀'⟩))
            (sameComp_symm (sameComp_mono Finset.subset_union_left hw₀t₀'))
        have h2 : SameComp (S₂ ∪ R) v w₀ :=
          sameComp_union_transfer hV₁.subset_processed hR
            (fun f₁ hf₁ f₂ hf₂ h => (hEq.sameComp_iff f₁ hf₁ f₂ hf₂).mp h)
            (Or.inr (mem_edgeVerts.mpr ⟨e, heR, hve⟩)) hw₀ h1
        exact sameComp_trans h2 (sameComp_symm (sameComp_mono Finset.subset_union_left ht₀w₀))
  have hSteiner₂ : IsSteinerTree G T (S₂ ∪ R) := by
    have _ : Nonempty (treeVerts T (S₂ ∪ R)) := ⟨⟨t₀, mem_treeVerts_of_mem_terminals ht₀⟩⟩
    exact ⟨hsubG, ⟨⟨fun a b => induce_treeVerts_reachable_iff.mpr
        (sameComp_trans (hreach_t₀ a.1 a.2) (sameComp_symm (hreach_t₀ b.1 b.2)))⟩, hAc₂R.induce _⟩⟩
  rw [isMinimalSteinerTree_iff_leaves_subset_terminals hT hSteiner₂]
  intro v hdeg
  have hdisj₁ : Disjoint S₁ R :=
    (disjoint_processedEdges_unprocessedEdges hinj i).mono hV₁.subset_processed hR
  have hdisj₂ : Disjoint S₂ R :=
    (disjoint_processedEdges_unprocessedEdges hinj i).mono hV₂.subset_processed hR
  rw [incidentCount_union hdisj₂] at hdeg
  have hleaves₁ := (isMinimalSteinerTree_iff_leaves_subset_terminals hT hM₁.isSteinerTree).mp hM₁
  by_cases hvF : v ∈ frontier edges i
  · apply hleaves₁ v
    rw [incidentCount_union hdisj₁]
    have hpeq := hEq.presentDeg_eq v hvF
    change incidentCount S₁ v = incidentCount S₂ v at hpeq
    omega
  · by_contra hvT
    by_cases hvR : 0 < incidentCount R v
    · have hS2zero : presentDeg S₂ v = 0 := by
        by_contra hpos
        exact hvF (mem_frontier_of_mem_edgeVerts hV₂.subset_processed hR
          (mem_edgeVerts_of_presentDeg_pos (Nat.pos_of_ne_zero hpos))
          (mem_edgeVerts_of_presentDeg_pos hvR))
      have hS1zero : presentDeg S₁ v = 0 := by
        by_contra hpos
        exact hvF (mem_frontier_of_mem_edgeVerts hV₁.subset_processed hR
          (mem_edgeVerts_of_presentDeg_pos (Nat.pos_of_ne_zero hpos))
          (mem_edgeVerts_of_presentDeg_pos hvR))
      have h1 : incidentCount (S₁ ∪ R) v = 1 := by
        rw [incidentCount_union hdisj₁]
        change incidentCount S₁ v = 0 at hS1zero
        change incidentCount S₂ v = 0 at hS2zero
        omega
      exact hvT (hleaves₁ v h1)
    · have hRzero : incidentCount R v = 0 := by omega
      have hS2one : presentDeg S₂ v = 1 := by
        change incidentCount S₂ v = 1; omega
      exact hV₂.no_past_nonterminal_leaf v hvF hvT hS2one

/-- **Lemma 1 (`main.tex:578-588`)**: if two locally valid partial states `S₁, S₂` at step `i`
satisfy `FrontierEquiv edges T i S₁ S₂`, then for every extension `R ⊆ unprocessedEdges edges i`,
`S₁ ∪ R` is a minimal Steiner tree if and only if `S₂ ∪ R` is. -/
theorem mergeNode_equivalence {G : SimpleGraph V} {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) (hedges : ∀ j, edges j ∈ G.edgeSet)
    {T : Finset V} (hT : 2 ≤ T.card) {i : ℕ} {S₁ S₂ : Finset (Sym2 V)}
    (hV₁ : LocallyValid edges T i S₁) (hV₂ : LocallyValid edges T i S₂)
    (hEq : FrontierEquiv edges T i S₁ S₂)
    {R : Finset (Sym2 V)} (hR : R ⊆ unprocessedEdges edges i) :
    IsMinimalSteinerTree G T (S₁ ∪ R) ↔ IsMinimalSteinerTree G T (S₂ ∪ R) :=
  ⟨isMinimalSteinerTree_union_imp hinj hedges hT hV₁ hV₂ hEq hR,
    isMinimalSteinerTree_union_imp hinj hedges hT hV₂ hV₁ (frontierEquiv_symm hEq) hR⟩

/-- Merging two nodes by taking `min c₁ c₂` (`main.tex:602-603`) preserves lower bounds on the
actual prefix costs of both merged states. -/
theorem mergeNode_minCost_le {c₁ c₂ a₁ a₂ : ℕ} (h₁ : c₁ ≤ a₁) (h₂ : c₂ ≤ a₂) :
    min c₁ c₂ ≤ a₁ ∧ min c₁ c₂ ≤ a₂ :=
  ⟨le_trans (min_le_left c₁ c₂) h₁, le_trans (min_le_right c₁ c₂) h₂⟩

end Lemma1

/-! ### Section 2: Lemma 2, Case-1 Counterexamples to `paperIsOneSink`, and Sharp Repair -/

section Lemma2

variable {V : Type*} [DecidableEq V] {m : ℕ}

/-- For an injective edge ordering, `edges ⟨i, hi⟩` has not yet been processed at step `i`. -/
theorem mem_edges_not_mem_processed {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) {i : ℕ} (hi : i < m) :
    edges ⟨i, hi⟩ ∉ processedEdges edges i := by
  intro hmem
  exact Finset.disjoint_left.mp (disjoint_processedEdges_unprocessedEdges hinj i) hmem
    (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)

private lemma mem_edges_not_mem_unprocessed_succ {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) {i : ℕ} (hi : i < m) :
    edges ⟨i, hi⟩ ∉ unprocessedEdges edges (i + 1) := by
  intro hmem
  exact Finset.disjoint_left.mp (disjoint_processedEdges_unprocessedEdges hinj (i + 1))
    (by rw [processedEdges_succ edges hi]; exact Finset.mem_insert_self _ _) hmem

/-- **Lemma 2 (`isZeroSink` soundness, `main.tex:624-669`)**: whenever `isZeroSink` fires for
decision `b` on edge `edges ⟨i, hi⟩ = s(u, v)` from a locally valid state `S` with lower bound
`minCost ≤ steinerCost c S`, no completion `R ⊆ unprocessedEdges edges (i + 1)` yields a
cost-constrained minimal Steiner tree. -/
theorem isZeroSink_sound {G : SimpleGraph V} {edges : Fin m → Sym2 V}
    (hinj : Function.Injective edges) (hedges : ∀ j, edges j ∈ G.edgeSet)
    {T : Finset V} (hT : 2 ≤ T.card) {c : Sym2 V → ℕ} {θ minCost : ℕ}
    {i : ℕ} (hi : i < m) {S : Finset (Sym2 V)} {u v : V}
    (he : edges ⟨i, hi⟩ = s(u, v))
    (hV : LocallyValid edges T i S) (hcost : minCost ≤ steinerCost c S)
    {b : Bool} (hz : isZeroSink edges T c θ i S minCost u v b)
    {R : Finset (Sym2 V)} (hR : R ⊆ unprocessedEdges edges (i + 1)) :
    ¬ IsCostConstrainedMinimalSteinerTree G T c θ
        ((if b then insert s(u, v) S else S) ∪ R) := by
  classical
  have huv_ne : u ≠ v := by
    have hmemG : s(u, v) ∈ G.edgeSet := he ▸ hedges ⟨i, hi⟩
    exact G.ne_of_adj ((SimpleGraph.mem_edgeSet _).mp hmemG)
  have he_notS : s(u, v) ∉ S := fun h =>
    mem_edges_not_mem_processed hinj hi (he.symm ▸ hV.subset_processed h)
  have he_notR : s(u, v) ∉ R := fun h =>
    mem_edges_not_mem_unprocessed_succ hinj hi (he.symm ▸ hR h)
  have hS_sub_succ : S ⊆ processedEdges edges (i + 1) := by
    intro e' he'
    rw [processedEdges_succ edges hi]
    exact Finset.mem_insert_of_mem (hV.subset_processed he')
  have hR_sub_i : R ⊆ unprocessedEdges edges i := by
    intro e' he'
    rw [unprocessedEdges_eq_insert_succ edges hi]
    exact Finset.mem_insert_of_mem (hR he')
  have hdisjSR : Disjoint S R :=
    (disjoint_processedEdges_unprocessedEdges hinj i).mono hV.subset_processed hR_sub_i
  have hdisjInsR : Disjoint (insert s(u, v) S) R :=
    Finset.disjoint_insert_left.mpr ⟨he_notR, hdisjSR⟩
  have hnotF_noR : ∀ w, w ∈ s(u, v) → w ∉ frontier edges (i + 1) → incidentCount R w = 0 := by
    intro w hw hnotF
    by_contra hpos
    obtain ⟨e', he'R, hwe'⟩ := incidentCount_pos_iff.mp (Nat.pos_of_ne_zero hpos)
    refine hnotF (mem_frontier_iff.mpr ⟨⟨s(u, v), ?_, hw⟩, ⟨e', hR he'R, hwe'⟩⟩)
    rw [processedEdges_succ edges hi, he]
    exact Finset.mem_insert_self _ _
  have hnotF_noS : ∀ w, w ∈ s(u, v) → w ∉ frontier edges i → incidentCount S w = 0 := by
    intro w hw hnotF
    by_contra hpos
    obtain ⟨e', he'S, hwe'⟩ := incidentCount_pos_iff.mp (Nat.pos_of_ne_zero hpos)
    refine hnotF (mem_frontier_iff.mpr ⟨⟨e', hV.subset_processed he'S, hwe'⟩, ⟨s(u, v), ?_, hw⟩⟩)
    rw [unprocessedEdges_eq_insert_succ edges hi, he]
    exact Finset.mem_insert_self _ _
  intro hCM
  have hM := hCM.isMinimalSteinerTree
  have hleaves := (isMinimalSteinerTree_iff_leaves_subset_terminals hT hM.isSteinerTree).mp hM
  cases b
  · -- `b = false`
    simp only [Bool.false_eq_true, ↓reduceIte] at hCM hM hleaves
    rw [isZeroSink_false_iff] at hz
    have hcase_iso : ∀ w, w ∈ s(u, v) →
        w ∉ frontier edges (i + 1) → w ∉ frontier edges i → w ∈ T → False := by
      intro w hw h1 h2 hwT
      have hpos := incidentCount_pos_of_isSteinerTree hT hM.isSteinerTree
        (mem_treeVerts_of_mem_terminals hwT)
      rw [incidentCount_union hdisjSR, hnotF_noS w hw h2, hnotF_noR w hw h1] at hpos
      omega
    have hcase_u1 : ∀ w, w ∈ s(u, v) →
        0 < terminalCount T S w → unprocessedCount edges i S w = 1 → False := by
      intro w hw htpos hu1
      obtain ⟨t₁, ht₁, hwt₁⟩ := terminalCount_pos_iff.mp htpos
      have hlt : terminalCount T S w < T.card := hV.not_complete w
      have hne_all : ¬ ∀ t ∈ T, SameComp S w t := by
        intro hall
        have := terminalCount_eq_card_iff.mpr hall
        omega
      push Not at hne_all
      obtain ⟨t₂, ht₂, hwt₂⟩ := hne_all
      have hwF : w ∈ frontier edges i := by
        by_contra hnotF
        have hS0 : incidentCount S w = 0 := hnotF_noS w hw hnotF
        have hnotE : w ∉ edgeVerts S := fun h => by
          obtain ⟨e', he', hwe'⟩ := mem_edgeVerts.mp h
          have : 0 < incidentCount S w := incidentCount_pos_iff.mpr ⟨e', he', hwe'⟩
          omega
        have hemp : (frontier edges i).filter (SameComp S w ·) = ∅ := by
          ext f
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hf hwf
          exact hnotF (((sameComp_eq_of_not_mem_edgeVerts hnotE).mp hwf) ▸ hf)
        rw [unprocessedCount_eq_sum, hemp, Finset.sum_empty] at hu1
        omega
      -- Walk from `w` to `t₂` in `S ∪ R` must cross an edge of `R` leaving `w`'s `S`-component.
      have hreach_wt2 : SameComp (S ∪ R) w t₂ :=
        sameComp_trans (sameComp_mono Finset.subset_union_left hwt₁)
          (induce_treeVerts_reachable_iff.mp (hM.isSteinerTree.isTree.connected
            ⟨t₁, mem_treeVerts_of_mem_terminals ht₁⟩ ⟨t₂, mem_treeVerts_of_mem_terminals ht₂⟩))
      obtain ⟨walk⟩ := sameComp_iff.mp hreach_wt2
      have hcross : ∃ a b', SameComp S w a ∧ ¬ SameComp S w b' ∧ s(a, b') ∈ R := by
        have haux : ∀ {x y : V}
            (p : (SimpleGraph.fromEdgeSet ((S ∪ R : Finset (Sym2 V)) : Set (Sym2 V))).Walk x y),
            SameComp S w x → ¬ SameComp S w y →
            ∃ a b', SameComp S w a ∧ ¬ SameComp S w b' ∧ s(a, b') ∈ R := by
          intro x y p
          induction p with
          | nil => intro h1 h2; exact absurd h1 h2
          | @cons x' c _ hadj q ih =>
            intro hwx hnoty
            by_cases hwc : SameComp S w c
            · exact ih hwc hnoty
            · have hmem := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hadj).1
              rcases Finset.mem_union.mp hmem with hS' | hR'
              · exact absurd (sameComp_trans hwx (sameComp_of_mem_edge hS')) hwc
              · exact ⟨x', c, hwx, hwc, hR'⟩
        exact haux walk (sameComp_refl S w) hwt₂
      obtain ⟨a, b', hwa, _, habR⟩ := hcross
      have hab_ne : s(a, b') ≠ s(u, v) := fun hEq => he_notR (hEq ▸ habR)
      have hab_unproc : s(a, b') ∈ unprocessedEdges edges i := hR_sub_i habR
      have huv_unproc : s(u, v) ∈ unprocessedEdges edges i := by
        rw [unprocessedEdges_eq_insert_succ edges hi, he]; exact Finset.mem_insert_self _ _
      by_cases haw : a = w
      · subst haw
        have h2le : 2 ≤ incidentCount (unprocessedEdges edges i) a := by
          have hsub2 : ({s(a, b'), s(u, v)} : Finset (Sym2 V)) ⊆
              (unprocessedEdges edges i).filter (a ∈ ·) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact Finset.mem_filter.mpr ⟨hab_unproc, by simp⟩
            · rw [Finset.mem_singleton.mp hx]
              exact Finset.mem_filter.mpr ⟨huv_unproc, hw⟩
          calc 2 = ({s(a, b'), s(u, v)} : Finset (Sym2 V)).card := (Finset.card_pair hab_ne).symm
            _ ≤ ((unprocessedEdges edges i).filter (a ∈ ·)).card := Finset.card_le_card hsub2
        have hle_sum :
            incidentCount (unprocessedEdges edges i) a ≤ unprocessedCount edges i S a := by
          rw [unprocessedCount_eq_sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨hwF, sameComp_refl S a⟩)
        omega
      · have haS : a ∈ edgeVerts S :=
          mem_edgeVerts_of_presentDeg_pos (presentDeg_pos_of_sameComp_ne hwa (Ne.symm haw)).2
        have haF : a ∈ frontier edges i :=
          mem_frontier_of_mem_edgeVerts hV.subset_processed hR_sub_i haS
            (mem_edgeVerts.mpr ⟨s(a, b'), habR, by simp⟩)
        have hsub2 : ({w, a} : Finset V) ⊆ (frontier edges i).filter (SameComp S w ·) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxw | hx
          · rw [hxw]; exact Finset.mem_filter.mpr ⟨hwF, sameComp_refl S w⟩
          · rw [Finset.mem_singleton.mp hx]
            exact Finset.mem_filter.mpr ⟨haF, hwa⟩
        have hsum_ge :
            incidentCount (unprocessedEdges edges i) w +
              incidentCount (unprocessedEdges edges i) a ≤ unprocessedCount edges i S w := by
          rw [unprocessedCount_eq_sum]
          calc incidentCount (unprocessedEdges edges i) w +
                incidentCount (unprocessedEdges edges i) a
              = ∑ f ∈ ({w, a} : Finset V), incidentCount (unprocessedEdges edges i) f := by
                  rw [Finset.sum_pair (Ne.symm haw)]
            _ ≤ ∑ f ∈ (frontier edges i).filter (SameComp S w ·),
                  incidentCount (unprocessedEdges edges i) f :=
                Finset.sum_le_sum_of_subset hsub2
        have hw1 : 1 ≤ incidentCount (unprocessedEdges edges i) w :=
          incidentCount_pos_iff.mpr ⟨s(u, v), huv_unproc, hw⟩
        have ha1 : 1 ≤ incidentCount (unprocessedEdges edges i) a :=
          incidentCount_pos_iff.mpr ⟨s(a, b'), hab_unproc, by simp⟩
        omega
    have hcase_leaf : ∀ w, w ∈ s(u, v) →
        w ∉ frontier edges (i + 1) → presentDeg S w = 1 → w ∉ T → False := by
      intro w hw hnotF hdeg hwT
      have h1 : incidentCount (S ∪ R) w = 1 := by
        rw [incidentCount_union hdisjSR, hnotF_noR w hw hnotF]
        change incidentCount S w = 1 at hdeg
        omega
      exact hwT (hleaves w h1)
    rcases hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hcase_iso u (by simp) h1 h2 h3
    · exact hcase_iso v (by simp) h1 h2 h3
    · exact hcase_u1 u (by simp) h1 h2
    · exact hcase_u1 v (by simp) h1 h2
    · exact hcase_leaf u (by simp) h1 h2 h3
    · exact hcase_leaf v (by simp) h1 h2 h3
  · -- `b = true`
    simp only [↓reduceIte] at hCM hM hleaves
    rw [isZeroSink_true_iff] at hz
    rcases hz with hsame | ⟨hnotF, hdeg0, huT⟩ | ⟨hnotF, hdeg0, hvT⟩ | hgt
    · -- `SameComp S u v` creates a cycle in `insert s(u, v) S ∪ R`
      have hsub_ins : ((insert s(u, v) S ∪ R : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet :=
        hM.isSteinerTree.subset_edgeSet
      let H := SimpleGraph.fromEdgeSet ((insert s(u, v) S ∪ R : Finset (Sym2 V)) : Set (Sym2 V))
      let K := H.induce (treeVerts T (insert s(u, v) S ∪ R))
      have hu_in : u ∈ treeVerts T (insert s(u, v) S ∪ R) :=
        mem_treeVerts_of_mem_edge (Finset.mem_union_left R (Finset.mem_insert_self _ _)) (by simp)
      have hv_in : v ∈ treeVerts T (insert s(u, v) S ∪ R) :=
        mem_treeVerts_of_mem_edge (Finset.mem_union_left R (Finset.mem_insert_self _ _)) (by simp)
      have huv_adj : K.Adj ⟨u, hu_in⟩ ⟨v, hv_in⟩ :=
        (fromEdgeSet_adj_iff_of_subset hsub_ins).mpr
          (Finset.mem_union_left R (Finset.mem_insert_self _ _))
      have hbr : K.IsBridge s(⟨u, hu_in⟩, ⟨v, hv_in⟩) :=
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hM.isSteinerTree.isTree.isAcyclic) huv_adj
      obtain ⟨w⟩ := sameComp_iff.mp hsame
      have hleS : SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) ≤ H.deleteEdges {s(u, v)} := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]
        exact ⟨⟨Finset.mem_union_left R (Finset.mem_insert_of_mem hab.1), hab.2⟩,
          fun hEq => he_notS (hEq ▸ hab.1)⟩
      have hw_supp : ∀ z ∈ w.support, z ∈ treeVerts T (insert s(u, v) S ∪ R) := by
        have hstep : ∀ {p₁ p₂ : V}
            (p : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Walk p₁ p₂),
            p₁ ∈ treeVerts T (insert s(u, v) S ∪ R) →
            ∀ x ∈ p.support, x ∈ treeVerts T (insert s(u, v) S ∪ R) := by
          intro p₁ p₂ p hp₁ x hx
          induction p with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hx
            exact hx ▸ hp₁
          | @cons u' b' _ hab p' ih =>
            have he' := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hab).1
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact hp₁
            · exact ih (mem_treeVerts_of_mem_edge
                (Finset.mem_union_left R (Finset.mem_insert_of_mem he')) (by simp)) hrest
        exact hstep w hu_in
      let wK : (K.deleteEdges {s(⟨u, hu_in⟩, ⟨v, hv_in⟩)}).Walk ⟨u, hu_in⟩ ⟨v, hv_in⟩ :=
        (w.induce (treeVerts T (insert s(u, v) S ∪ R)) hw_supp).map
          { toFun := id
            map_rel' := by
              intro a b hab
              have h1 := hleS hab
              rw [SimpleGraph.deleteEdges_adj] at h1 ⊢
              exact ⟨h1.1, fun hEq => h1.2 (by simpa using congrArg (Sym2.map Subtype.val) hEq)⟩ }
      exact SimpleGraph.isBridge_iff.mp hbr ⟨wK⟩
    · have h1 : incidentCount (insert s(u, v) S ∪ R) u = 1 := by
        rw [incidentCount_union hdisjInsR, incidentCount_insert he_notS,
          hnotF_noR u (by simp) hnotF]
        change incidentCount S u = 0 at hdeg0
        simp [hdeg0]
      exact huT (hleaves u h1)
    · have h1 : incidentCount (insert s(u, v) S ∪ R) v = 1 := by
        rw [incidentCount_union hdisjInsR, incidentCount_insert he_notS,
          hnotF_noR v (by simp) hnotF]
        change incidentCount S v = 0 at hdeg0
        simp [hdeg0]
      exact hvT (hleaves v h1)
    · have hle_cost : minCost + c s(u, v) ≤ steinerCost c (insert s(u, v) S ∪ R) := by
        rw [steinerCost_union c hdisjInsR, steinerCost_insert c he_notS]
        omega
      have hcm_le := hCM.cost_le
      omega

/-- Excluding the current edge from a locally valid state never immediately yields a Steiner tree
(`main.tex:619, 655`). -/
theorem not_isOneSink_false {G : SimpleGraph V} {edges : Fin m → Sym2 V}
    {T : Finset V} (hT : T.Nonempty) {i : ℕ} {S : Finset (Sym2 V)}
    (hV : LocallyValid edges T i S) :
    ¬ IsSteinerTree G T S := by
  intro hS
  obtain ⟨t₀, ht₀⟩ := hT
  have hall : ∀ t ∈ T, SameComp S t₀ t := fun t ht =>
    induce_treeVerts_reachable_iff.mp
      (hS.isTree.connected ⟨t₀, mem_treeVerts_of_mem_terminals ht₀⟩
        ⟨t, mem_treeVerts_of_mem_terminals ht⟩)
  have hcard : terminalCount T S t₀ = T.card := terminalCount_eq_card_iff.mpr hall
  have hlt := hV.not_complete t₀
  omega

/-- **Sharp repair of Lemma 2 (`repairedIsOneSink`)** at arbitrary lower bound `minCost`:
`repairedIsOneSink` holds for `x = true` if and only if `insert s(u, v) S` is a minimal Steiner
tree and `minCost + c s(u, v) ≤ θ`. -/
theorem repairedIsOneSink_iff_isMinimalSteinerTree_and_cost {G : SimpleGraph V}
    {edges : Fin m → Sym2 V} (hinj : Function.Injective edges) (hedges : ∀ j, edges j ∈ G.edgeSet)
    {T : Finset V} (hT : 2 ≤ T.card) {c : Sym2 V → ℕ} {θ minCost : ℕ}
    {i : ℕ} (hi : i < m) {S : Finset (Sym2 V)} {u v : V}
    (he : edges ⟨i, hi⟩ = s(u, v)) (hV : LocallyValid edges T i S) :
    repairedIsOneSink edges T c θ i S minCost u v true ↔
      IsMinimalSteinerTree G T (insert s(u, v) S) ∧ minCost + c s(u, v) ≤ θ := by
  have he_notS : s(u, v) ∉ S := fun h =>
    mem_edges_not_mem_processed hinj hi (he.symm ▸ hV.subset_processed h)
  have hsubG : ((insert s(u, v) S : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e' he'
    rw [Finset.mem_coe, Finset.mem_insert] at he'
    rcases he' with rfl | h
    · exact he ▸ hedges ⟨i, hi⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hV.subset_processed h)
      exact hedges j
  have huv_ne : u ≠ v := G.ne_of_adj ((SimpleGraph.mem_edgeSet _).mp (he ▸ hedges ⟨i, hi⟩))
  have hacyc_iff : ¬ SameComp S u v ↔
      (SimpleGraph.fromEdgeSet
        ((insert s(u, v) S : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := by
    let H := SimpleGraph.fromEdgeSet ((insert s(u, v) S : Finset (Sym2 V)) : Set (Sym2 V))
    let HS := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
    have hdel : H.deleteEdges {s(u, v)} = HS := by
      ext a b
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj]
      simp only [Finset.mem_coe, Finset.mem_insert, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hEq | hS, hne⟩, hne'⟩
        · exact absurd hEq hne'
        · exact ⟨hS, hne⟩
      · rintro ⟨hS, hne⟩
        exact ⟨⟨Or.inr hS, hne⟩, fun hEq => he_notS (hEq ▸ hS)⟩
    constructor
    · intro hnot w c_walk hc
      by_cases hmem : s(u, v) ∈ c_walk.edges
      · have hbr : H.IsBridge s(u, v) := by
          rw [SimpleGraph.isBridge_iff, hdel]; exact fun hr => hnot (sameComp_iff.mpr hr)
        exact (SimpleGraph.isBridge_iff_forall_cycle_notMem
          ((SimpleGraph.fromEdgeSet_adj (s := _)).mpr ⟨Finset.mem_insert_self _ _, huv_ne⟩)).mp
          hbr c_walk hc hmem
      · have hall : ∀ e' ∈ c_walk.edges, e' ∈ HS.edgeSet := by
          intro e' he'
          rw [← hdel, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨Walk.edges_subset_edgeSet c_walk he', fun hEq => hmem (hEq ▸ he')⟩
        exact hV.acyclic (c_walk.transfer HS hall) (hc.transfer hall)
    · intro hAc hsame
      have hadj : H.Adj u v :=
        (SimpleGraph.fromEdgeSet_adj (s := _)).mpr ⟨Finset.mem_insert_self _ _, huv_ne⟩
      have hbr : H.IsBridge s(u, v) :=
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAc) hadj
      rw [SimpleGraph.isBridge_iff, hdel] at hbr
      exact hbr (sameComp_iff.mp hsame)
  rw [repairedIsOneSink_iff]
  constructor
  · rintro ⟨-, hnot, htc, hnodisj, hleavesF, hle⟩
    refine ⟨?_, hle⟩
    have hAc : (SimpleGraph.fromEdgeSet
        ((insert s(u, v) S : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := hacyc_iff.mp hnot
    have hallT : ∀ t ∈ T, SameComp (insert s(u, v) S) u t := terminalCount_eq_card_iff.mp htc
    have hreach_u : ∀ w ∈ treeVerts T (insert s(u, v) S), SameComp (insert s(u, v) S) w u := by
      intro w hw
      rcases hw with hwT | ⟨e', he', hwe'⟩
      · exact sameComp_symm (hallT w hwT)
      · rcases Finset.mem_insert.mp he' with rfl | he'S
        · rcases Sym2.mem_iff.mp hwe' with rfl | rfl
          · exact sameComp_refl _ _
          · exact sameComp_symm (sameComp_of_mem_edge (Finset.mem_insert_self _ _))
        · obtain ⟨f, hf, hwf⟩ := hV.edges_reach_frontier e' he'S
          have hwf' : SameComp (insert s(u, v) S) w f :=
            sameComp_mono (Finset.subset_insert _ _) (hwf w hwe')
          have hfu : SameComp (insert s(u, v) S) f u := by
            by_cases hfF1 : f ∈ frontier edges (i + 1)
            · by_contra hnotfu
              have hdeg0 := hnodisj f hfF1 hnotfu
              have hpos : 0 < presentDeg (insert s(u, v) S) f :=
                presentDeg_pos_of_mem_edgeVerts_sameComp
                  (mem_edgeVerts.mpr ⟨e', Finset.mem_insert_of_mem he'S, hwe'⟩) hwf'
              omega
            · -- `f ∈ frontier edges i \ frontier edges (i + 1)` forces `f ∈ {u, v}`!
              have hf_unp := (mem_frontier_iff.mp hf).2
              obtain ⟨e₀, he₀, hfe₀⟩ := hf_unp
              rw [unprocessedEdges_eq_insert_succ edges hi, Finset.mem_insert, he] at he₀
              rcases he₀ with rfl | he₀
              · rcases Sym2.mem_iff.mp hfe₀ with rfl | rfl
                · exact sameComp_refl _ _
                · exact sameComp_symm (sameComp_of_mem_edge (Finset.mem_insert_self _ _))
              · exfalso
                have hf_proc := (mem_frontier_iff.mp hf).1
                obtain ⟨e₁, he₁, hfe₁⟩ := hf_proc
                refine hfF1 (mem_frontier_iff.mpr ⟨⟨e₁, ?_, hfe₁⟩, ⟨e₀, he₀, hfe₀⟩⟩)
                rw [processedEdges_succ edges hi]
                exact Finset.mem_insert_of_mem he₁
          exact sameComp_trans hwf' hfu
    have hSteiner : IsSteinerTree G T (insert s(u, v) S) := by
      have _ : Nonempty (treeVerts T (insert s(u, v) S)) :=
        ⟨⟨u, mem_treeVerts_of_mem_edge (Finset.mem_insert_self _ _) (by simp)⟩⟩
      exact ⟨hsubG, ⟨⟨fun a b => induce_treeVerts_reachable_iff.mpr
          (sameComp_trans (hreach_u a.1 a.2) (sameComp_symm (hreach_u b.1 b.2)))⟩, hAc.induce _⟩⟩
    rw [isMinimalSteinerTree_iff_leaves_subset_terminals hT hSteiner]
    intro w hdeg
    by_contra hwT
    by_cases hw_case : w ∈ frontier edges (i + 1) ∨ w = u ∨ w = v
    · exact hleavesF w hw_case hwT hdeg
    · push Not at hw_case
      obtain ⟨hnotF1, hwu, hwv⟩ := hw_case
      have hnot_in_e : w ∉ s(u, v) := by simp [hwu, hwv]
      have hnotF0 : w ∉ frontier edges i := by
        intro hwF0
        obtain ⟨⟨e₁, he₁, hwe₁⟩, ⟨e₂, he₂, hwe₂⟩⟩ := mem_frontier_iff.mp hwF0
        rw [unprocessedEdges_eq_insert_succ edges hi, Finset.mem_insert, he] at he₂
        rcases he₂ with rfl | he₂
        · exact hnot_in_e hwe₂
        · refine hnotF1 (mem_frontier_iff.mpr ⟨⟨e₁, ?_, hwe₁⟩, ⟨e₂, he₂, hwe₂⟩⟩)
          rw [processedEdges_succ edges hi]
          exact Finset.mem_insert_of_mem he₁
      have hdegS : presentDeg S w = 1 := by
        change incidentCount (insert s(u, v) S) w = 1 at hdeg
        simp only [incidentCount_insert he_notS, hnot_in_e, ↓reduceIte, Nat.add_zero] at hdeg
        exact hdeg
      exact hV.no_past_nonterminal_leaf w hnotF0 hwT hdegS
  · rintro ⟨hM, hle⟩
    have hAc : (SimpleGraph.fromEdgeSet
        ((insert s(u, v) S : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic :=
      (isAcyclic_fromEdgeSet_iff_induce_treeVerts T hM.isSteinerTree.subset_edgeSet).mpr
        hM.isSteinerTree.isTree.isAcyclic
    have hu_in : u ∈ treeVerts T (insert s(u, v) S) :=
      mem_treeVerts_of_mem_edge (Finset.mem_insert_self _ _) (by simp)
    refine ⟨rfl, hacyc_iff.mpr hAc, ?_, ?_, ?_, hle⟩
    · exact terminalCount_eq_card_iff.mpr fun t ht =>
        induce_treeVerts_reachable_iff.mp
          (hM.isSteinerTree.isTree.connected ⟨u, hu_in⟩ ⟨t, mem_treeVerts_of_mem_terminals ht⟩)
    · intro f _ hnotfu
      by_contra hpos
      have hf_in : f ∈ treeVerts T (insert s(u, v) S) :=
        Or.inr (mem_edgeVerts.mp (mem_edgeVerts_of_presentDeg_pos (Nat.pos_of_ne_zero hpos)))
      exact hnotfu (induce_treeVerts_reachable_iff.mp
        (hM.isSteinerTree.isTree.connected ⟨f, hf_in⟩ ⟨u, hu_in⟩))
    · intro w _ hwT hdeg
      exact hwT
        ((isMinimalSteinerTree_iff_leaves_subset_terminals hT hM.isSteinerTree).mp hM w hdeg)

/-- **Sharp repair of Lemma 2 (`repairedIsOneSink`)** at exact prefix cost `steinerCost c S`:
`repairedIsOneSink` holds for `x = true` if and only if `insert s(u, v) S` is a cost-constrained
minimal Steiner tree. -/
theorem repairedIsOneSink_iff_isCostConstrainedMinimalSteinerTree {G : SimpleGraph V}
    {edges : Fin m → Sym2 V} (hinj : Function.Injective edges) (hedges : ∀ j, edges j ∈ G.edgeSet)
    {T : Finset V} (hT : 2 ≤ T.card) {c : Sym2 V → ℕ} {θ : ℕ}
    {i : ℕ} (hi : i < m) {S : Finset (Sym2 V)} {u v : V}
    (he : edges ⟨i, hi⟩ = s(u, v)) (hV : LocallyValid edges T i S) :
    repairedIsOneSink edges T c θ i S (steinerCost c S) u v true ↔
      IsCostConstrainedMinimalSteinerTree G T c θ (insert s(u, v) S) := by
  have he_notS : s(u, v) ∉ S := fun h =>
    mem_edges_not_mem_processed hinj hi (he.symm ▸ hV.subset_processed h)
  rw [repairedIsOneSink_iff_isMinimalSteinerTree_and_cost hinj hedges hT hi he hV,
    Nat.add_comm, ← steinerCost_insert c he_notS]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.isMinimalSteinerTree, h.cost_le⟩⟩

/-! #### Case 1 Compiling Counterexamples to Literal `paperIsOneSink` (`main.tex:613-619`) -/

/-- The empty edge set induces an acyclic graph. -/
theorem isAcyclic_fromEdgeSet_empty {V : Type*} :
    (SimpleGraph.fromEdgeSet (∅ : Set (Sym2 V))).IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | cons hadj _ => simp at hadj

private lemma isAcyclic_fromEdgeSet_singleton {V : Type*} (u v : V) :
    (SimpleGraph.fromEdgeSet ({s(u, v)} : Set (Sym2 V))).IsAcyclic := by
  intro x c hc
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | @cons _ b _ hab q =>
    cases q with
    | nil => exact hab.ne rfl
    | @cons _ d _ hbd r =>
      have h1 : s(x, b) = s(u, v) := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hab).1
      have h2 : s(b, d) = s(u, v) := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hbd).1
      have h12 : s(x, b) = s(b, d) := h1.trans h2.symm
      have hed := hc.edges_nodup
      rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons, h12] at hed
      exact hed.1 (List.mem_cons_self ..)

private lemma isAcyclic_fromEdgeSet_pair_disjoint {V : Type*} {a b c d : V}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (SimpleGraph.fromEdgeSet ({s(a, b), s(c, d)} : Set (Sym2 V))).IsAcyclic := by
  intro x w hw
  cases w with
  | nil => exact absurd Walk.Nil.nil hw.not_nil
  | @cons _ y _ hxy q =>
    cases q with
    | nil => exact hxy.ne rfl
    | @cons _ z _ hyz r =>
      have h1 : s(x, y) = s(a, b) ∨ s(x, y) = s(c, d) :=
        ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hxy).1
      have h2 : s(y, z) = s(a, b) ∨ s(y, z) = s(c, d) :=
        ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hyz).1
      have heq : s(x, y) = s(y, z) := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h1.trans h2.symm
        · exfalso
          have hy1 : y ∈ s(a, b) := h1 ▸ by simp
          have hy2 : y ∈ s(c, d) := h2 ▸ by simp
          rcases Sym2.mem_iff.mp hy1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hy2 with h | h <;>
            (first | exact hac h | exact had h | exact hbc h | exact hbd h)
        · exfalso
          have hy1 : y ∈ s(c, d) := h1 ▸ by simp
          have hy2 : y ∈ s(a, b) := h2 ▸ by simp
          rcases Sym2.mem_iff.mp hy1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hy2 with h | h <;>
            (first | exact hac h.symm | exact had h.symm | exact hbc h.symm | exact hbd h.symm)
        · exact h1.trans h2.symm
      have hed := hw.edges_nodup
      rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at hed
      exact hed.1 (by simp [heq])

/-- Counterexample 1 (non-minimality, `main.tex:613-619`, `arXiv:2104.06696`): on the 4-cycle
`0-1-2-3-0` with terminals `{1, 2}` and edge order `01, 12, 03, 23`, after processing `{01}` and
adding `12`, the state is locally valid and literal `paperIsOneSink` returns `true` (at frontier
vertex `2`), yet `{01, 12}` has a non-terminal leaf `0` and is not a minimal Steiner tree. -/
theorem paperIsOneSink_unsound_nonminimal_C4 :
    ∃ (G : SimpleGraph (Fin 4)) (edges : Fin 4 → Sym2 (Fin 4)) (T : Finset (Fin 4))
      (S : Finset (Sym2 (Fin 4))),
      Function.Injective edges ∧
      (∀ j, edges j ∈ G.edgeSet) ∧
      2 ≤ T.card ∧
      LocallyValid edges T 1 S ∧
      paperIsOneSink edges T 1 S (edges 1) true ∧
      ¬ IsMinimalSteinerTree G T (insert (edges 1) S) := by
  let edges : Fin 4 → Sym2 (Fin 4) := ![s(0, 1), s(1, 2), s(0, 3), s(2, 3)]
  let G : SimpleGraph (Fin 4) :=
    SimpleGraph.fromEdgeSet ({s(0, 1), s(1, 2), s(0, 3), s(2, 3)} : Set (Sym2 (Fin 4)))
  let T : Finset (Fin 4) := {1, 2}
  let S : Finset (Sym2 (Fin 4)) := {s(0, 1)}
  refine ⟨G, edges, T, S, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [edges] at h ⊢
  · intro j
    fin_cases j <;> simp [G, edges]
  · -- `LocallyValid edges T 1 S`
    have h0F : (0 : Fin 4) ∈ frontier edges 1 := by
      rw [mem_frontier_iff]
      exact ⟨⟨s(0, 1), Finset.mem_image.mpr ⟨0, by decide, rfl⟩, by simp⟩,
        ⟨s(0, 3), Finset.mem_image.mpr ⟨2, by decide, rfl⟩, by simp⟩⟩
    have h1F : (1 : Fin 4) ∈ frontier edges 1 := by
      rw [mem_frontier_iff]
      exact ⟨⟨s(0, 1), Finset.mem_image.mpr ⟨0, by decide, rfl⟩, by simp⟩,
        ⟨s(1, 2), Finset.mem_image.mpr ⟨1, by decide, rfl⟩, by simp⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_singleton.mp he]
      exact Finset.mem_image.mpr ⟨0, by decide, rfl⟩
    · simpa [S] using isAcyclic_fromEdgeSet_singleton (0 : Fin 4) 1
    · intro v hvF _
      have hv0 : v ≠ 0 := fun h => hvF (h ▸ h0F)
      have hv1 : v ≠ 1 := fun h => hvF (h ▸ h1F)
      have h0 : presentDeg S v = 0 := by
        fin_cases v <;> simp_all [S, presentDeg_eq_incidentCount, incidentCount_eq_card_filter]
      omega
    · intro t ht hproc
      obtain ⟨e, he, hte⟩ := hproc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      have hj0 : j = 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        fin_cases j <;> simp_all
      subst hj0
      fin_cases t <;> simp [T, edges] at ht hte
      exact ⟨1, h1F, sameComp_refl S 1⟩
    · intro e he
      rw [Finset.mem_singleton.mp he]
      refine ⟨1, h1F, fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact sameComp_of_mem_edge (Finset.mem_singleton_self _)
      · exact sameComp_refl S 1
    · intro v
      have h2not : (2 : Fin 4) ∉ edgeVerts S := by
        intro h
        obtain ⟨e, he, h2e⟩ := mem_edgeVerts.mp h
        rw [Finset.mem_singleton.mp he] at h2e
        simp at h2e
      have hnotall : ¬ ∀ t ∈ T, SameComp S v t := by
        intro hall
        have h12 : SameComp S 2 1 :=
          sameComp_trans (sameComp_symm (hall 2 (by simp [T]))) (hall 1 (by simp [T]))
        have : (2 : Fin 4) = 1 := (sameComp_eq_of_not_mem_edgeVerts h2not).mp h12
        exact absurd this (by decide)
      have hle : terminalCount T S v ≤ T.card := terminalCount_le_card
      have hne : terminalCount T S v ≠ T.card := fun h => hnotall (terminalCount_eq_card_iff.mp h)
      omega
  · -- `paperIsOneSink edges T 1 S (edges 1) true`
    rw [paperIsOneSink_iff]
    refine ⟨rfl, 2, ?_, ?_⟩
    · rw [mem_frontier_iff]
      exact ⟨⟨s(1, 2), Finset.mem_image.mpr ⟨1, by decide, rfl⟩, by simp⟩,
        ⟨s(2, 3), Finset.mem_image.mpr ⟨3, by decide, rfl⟩, by simp⟩⟩
    · apply terminalCount_eq_card_iff.mpr
      intro t ht
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact sameComp_symm (sameComp_of_mem_edge (Finset.mem_insert_self _ _))
      · exact sameComp_refl _ _
  · -- `¬ IsMinimalSteinerTree G T (insert (edges 1) S)`
    intro hM
    have hleaves := (isMinimalSteinerTree_iff_leaves_subset_terminals (by decide : 2 ≤ T.card)
      hM.isSteinerTree).mp hM
    have hdeg0 : incidentCount (insert (edges 1) S) (0 : Fin 4) = 1 := by
      decide
    have h0T : (0 : Fin 4) ∈ T := hleaves 0 hdeg0
    simp [T] at h0T

/-- Counterexample 2 (disconnectedness, `main.tex:613-619`, `arXiv:2104.06696`): on the 5-cycle
`0-1-2-3-4-0` with terminals `{0, 1, 2}` and edge order `34, 01, 12, 04, 23`, after processing
`{34, 01}` and adding `12`, the state is locally valid and literal `paperIsOneSink` returns `true`
(at frontier vertex `2`), yet `{34, 01, 12}` is disconnected and therefore not a Steiner tree. -/
theorem paperIsOneSink_unsound_disconnected_C5 :
    ∃ (G : SimpleGraph (Fin 5)) (edges : Fin 5 → Sym2 (Fin 5)) (T : Finset (Fin 5))
      (S : Finset (Sym2 (Fin 5))),
      Function.Injective edges ∧
      (∀ j, edges j ∈ G.edgeSet) ∧
      2 ≤ T.card ∧
      LocallyValid edges T 2 S ∧
      paperIsOneSink edges T 2 S (edges 2) true ∧
      ¬ IsSteinerTree G T (insert (edges 2) S) := by
  let edges : Fin 5 → Sym2 (Fin 5) := ![s(3, 4), s(0, 1), s(1, 2), s(0, 4), s(2, 3)]
  let G : SimpleGraph (Fin 5) :=
    SimpleGraph.fromEdgeSet ({s(3, 4), s(0, 1), s(1, 2), s(0, 4), s(2, 3)} : Set (Sym2 (Fin 5)))
  let T : Finset (Fin 5) := {0, 1, 2}
  let S : Finset (Sym2 (Fin 5)) := {s(3, 4), s(0, 1)}
  refine ⟨G, edges, T, S, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [edges] at h ⊢
  · intro j
    fin_cases j <;> simp [G, edges]
  · -- `LocallyValid edges T 2 S`
    have h0F : (0 : Fin 5) ∈ frontier edges 2 :=
      mem_frontier_iff.mpr ⟨⟨s(0, 1), Finset.mem_image.mpr ⟨1, by decide, rfl⟩, by simp⟩,
        ⟨s(0, 4), Finset.mem_image.mpr ⟨3, by decide, rfl⟩, by simp⟩⟩
    have h1F : (1 : Fin 5) ∈ frontier edges 2 :=
      mem_frontier_iff.mpr ⟨⟨s(0, 1), Finset.mem_image.mpr ⟨1, by decide, rfl⟩, by simp⟩,
        ⟨s(1, 2), Finset.mem_image.mpr ⟨2, by decide, rfl⟩, by simp⟩⟩
    have h3F : (3 : Fin 5) ∈ frontier edges 2 :=
      mem_frontier_iff.mpr ⟨⟨s(3, 4), Finset.mem_image.mpr ⟨0, by decide, rfl⟩, by simp⟩,
        ⟨s(2, 3), Finset.mem_image.mpr ⟨4, by decide, rfl⟩, by simp⟩⟩
    have h4F : (4 : Fin 5) ∈ frontier edges 2 :=
      mem_frontier_iff.mpr ⟨⟨s(3, 4), Finset.mem_image.mpr ⟨0, by decide, rfl⟩, by simp⟩,
        ⟨s(0, 4), Finset.mem_image.mpr ⟨3, by decide, rfl⟩, by simp⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact Finset.mem_image.mpr ⟨0, by decide, rfl⟩
      · rw [Finset.mem_singleton.mp he]
        exact Finset.mem_image.mpr ⟨1, by decide, rfl⟩
    · simpa [S] using isAcyclic_fromEdgeSet_pair_disjoint
        (a := (3 : Fin 5)) (b := 4) (c := 0) (d := 1)
        (by decide) (by decide) (by decide) (by decide)
    · intro v hvF hvT
      fin_cases v
      · exact absurd h0F hvF
      · exact absurd h1F hvF
      · exact absurd (by simp [T] : (2 : Fin 5) ∈ T) hvT
      · exact absurd h3F hvF
      · exact absurd h4F hvF
    · intro t ht hproc
      obtain ⟨e, he, hte⟩ := hproc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      fin_cases t <;> simp [T] at ht
      · exact ⟨0, h0F, sameComp_refl S 0⟩
      · exact ⟨1, h1F, sameComp_refl S 1⟩
      · exfalso
        fin_cases j <;> simp [edges] at hj hte
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · refine ⟨3, h3F, fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact sameComp_refl S 3
        · exact sameComp_symm (sameComp_of_mem_edge (Finset.mem_insert_self _ _))
      · rw [Finset.mem_singleton.mp he]
        refine ⟨0, h0F, fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact sameComp_refl S 0
        · exact sameComp_symm (sameComp_of_mem_edge
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · intro v
      have h2not : (2 : Fin 5) ∉ edgeVerts S := by
        intro h
        obtain ⟨e, he, h2e⟩ := mem_edgeVerts.mp h
        rcases Finset.mem_insert.mp he with rfl | he
        · simp at h2e
        · rw [Finset.mem_singleton.mp he] at h2e; simp at h2e
      have hnotall : ¬ ∀ t ∈ T, SameComp S v t := by
        intro hall
        have h20 : SameComp S 2 0 :=
          sameComp_trans (sameComp_symm (hall 2 (by simp [T]))) (hall 0 (by simp [T]))
        exact absurd ((sameComp_eq_of_not_mem_edgeVerts h2not).mp h20) (by decide)
      have hle : terminalCount T S v ≤ T.card := terminalCount_le_card
      have hne : terminalCount T S v ≠ T.card := fun h => hnotall (terminalCount_eq_card_iff.mp h)
      omega
  · -- `paperIsOneSink edges T 2 S (edges 2) true`
    rw [paperIsOneSink_iff]
    refine ⟨rfl, 2, ?_, ?_⟩
    · exact mem_frontier_iff.mpr ⟨⟨s(1, 2), Finset.mem_image.mpr ⟨2, by decide, rfl⟩, by simp⟩,
        ⟨s(2, 3), Finset.mem_image.mpr ⟨4, by decide, rfl⟩, by simp⟩⟩
    · apply terminalCount_eq_card_iff.mpr
      intro t ht
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact sameComp_trans
          (sameComp_symm (sameComp_of_mem_edge (Finset.mem_insert_self _ _)))
          (sameComp_symm (sameComp_of_mem_edge
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · exact sameComp_symm (sameComp_of_mem_edge (Finset.mem_insert_self _ _))
      · exact sameComp_refl _ _
  · -- `¬ IsSteinerTree G T (insert (edges 2) S)`
    intro hSt
    have h3in : (3 : Fin 5) ∈ treeVerts T (insert (edges 2) S) :=
      mem_treeVerts_of_mem_edge (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (by simp)
    have h0in : (0 : Fin 5) ∈ treeVerts T (insert (edges 2) S) :=
      mem_treeVerts_of_mem_terminals (by simp [T])
    have hreach : SameComp (insert (edges 2) S) 3 0 :=
      induce_treeVerts_reachable_iff.mp (hSt.isTree.connected ⟨3, h3in⟩ ⟨0, h0in⟩)
    obtain ⟨w⟩ := sameComp_iff.mp hreach
    have hinv : ∀ {x y : Fin 5},
        (SimpleGraph.fromEdgeSet
          ((insert (edges 2) S : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))).Walk x y →
        (x = 3 ∨ x = 4) → (y = 3 ∨ y = 4) := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons a b _ hab _ ih =>
        intro ha
        apply ih
        have hmem := ((SimpleGraph.fromEdgeSet_adj (s := _)).mp hab).1
        have he2 : edges 2 = s(1, 2) := rfl
        rw [he2, Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases ha with rfl | rfl <;>
          (rcases hmem with h | h | h <;> rw [Sym2.eq_iff] at h <;> omega)
    rcases hinv w (Or.inl rfl) with h | h <;> exact absurd h (by decide)

/-- Counterexample 3 (incompleteness on empty frontier, `main.tex:613-619`, `arXiv:2104.06696`):
on `K_2` with terminals `{0, 1}` and single edge `01`, `{01}` is a minimal Steiner tree and the
initial state `∅` is locally valid, yet `frontier edges 1 = ∅` so literal `paperIsOneSink`
returns `false`. -/
theorem paperIsOneSink_incomplete_empty_frontier :
    ∃ (G : SimpleGraph (Fin 2)) (edges : Fin 1 → Sym2 (Fin 2)) (T : Finset (Fin 2))
      (S : Finset (Sym2 (Fin 2))),
      Function.Injective edges ∧
      (∀ j, edges j ∈ G.edgeSet) ∧
      2 ≤ T.card ∧
      LocallyValid edges T 0 S ∧
      IsMinimalSteinerTree G T (insert (edges 0) S) ∧
      ¬ paperIsOneSink edges T 0 S (edges 0) true := by
  let edges : Fin 1 → Sym2 (Fin 2) := ![s(0, 1)]
  let G : SimpleGraph (Fin 2) := SimpleGraph.fromEdgeSet ({s(0, 1)} : Set (Sym2 (Fin 2)))
  let T : Finset (Fin 2) := {0, 1}
  refine ⟨G, edges, T, ∅, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · intro i j _; fin_cases i; fin_cases j; rfl
  · intro j; fin_cases j; simp [G, edges]
  · refine ⟨by simp, by simp, fun v _ _ => by simp,
      fun _ _ ⟨_, he, _⟩ => by simp at he, fun _ he => by simp at he, fun v => ?_⟩
    classical
    have hle : terminalCount T ∅ v ≤ 1 := by
      rw [terminalCount_eq_card_filter]
      have hsub : T.filter (SameComp ∅ v ·) ⊆ {v} := by
        intro t ht
        have hr := (Finset.mem_filter.mp ht).2
        have hnot : v ∉ edgeVerts (∅ : Finset (Sym2 (Fin 2))) := by simp
        exact Finset.mem_singleton.mpr ((sameComp_eq_of_not_mem_edgeVerts hnot).mp hr).symm
      exact (Finset.card_le_card hsub).trans (by simp)
    have hTc : T.card = 2 := by decide
    omega
  · have hSt : IsSteinerTree G T {s(0, 1)} := by
      have : Nonempty (treeVerts T ({s(0, 1)} : Finset (Sym2 (Fin 2)))) :=
        ⟨⟨0, mem_treeVerts_of_mem_terminals (by simp [T])⟩⟩
      have hAc : (SimpleGraph.fromEdgeSet
          (({s(0, 1)} : Finset (Sym2 (Fin 2))) : Set (Sym2 (Fin 2)))).IsAcyclic := by
        simpa using isAcyclic_fromEdgeSet_singleton (0 : Fin 2) 1
      refine ⟨by simp [G], ⟨⟨fun a b => induce_treeVerts_reachable_iff.mpr ?_⟩, hAc.induce _⟩⟩
      rcases a with ⟨a, -⟩
      rcases b with ⟨b, -⟩
      fin_cases a <;> fin_cases b
      · exact sameComp_refl _ _
      · exact sameComp_of_mem_edge (Finset.mem_singleton_self _)
      · exact sameComp_symm (sameComp_of_mem_edge (Finset.mem_singleton_self _))
      · exact sameComp_refl _ _
    have hMin : IsMinimalSteinerTree G T {s(0, 1)} := by
      rw [isMinimalSteinerTree_iff_leaves_subset_terminals (by decide : 2 ≤ T.card) hSt]
      intro v _; fin_cases v <;> simp [T]
    simpa [edges] using hMin
  · rw [paperIsOneSink_iff]
    rintro ⟨-, f, hf, -⟩
    rw [frontier_self] at hf
    exact Finset.notMem_empty f hf

end Lemma2

end Papers.arxiv_2104_06696

end
