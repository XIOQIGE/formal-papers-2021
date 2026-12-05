module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Diego Ponce, Justo Puerto,
   Antonio M. Rodríguez-Chía, "A Branch-and-price procedure for clustering data that are graph
   connected", arXiv:2104.05454 (v1), https://arxiv.org/abs/2104.05454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2104_05454.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flow-Based Formulations for the MGCSC Pricing Problem

Formalizes the flow-based MILP formulations for `MGCSC` in `namespace Papers.arxiv_2104_05454`:
digraph flow balance (`connected_induce_of_pos_netInflow`), BFS spanning-tree flows (`bfsParent`,
`bfsSubtree`, `bfsTreeFlow`), literal `(F_{flow})` (`IsFlowSolOrig`) with `(n - 2)(x_j - 1)` and
counterexamples on `Fin 2` and `Fin 3`, repaired `(F_{flow})` (`IsFlowSol`) with Appendix B.1
valid inequalities (`SatisfiesFlowValidIneqs`), and Appendix A.1 `(F^0_{flow})` (`auxDigraph`,
`IsAuxFlowSol`) on `Option V`.

## Source correspondence
- `main.tex` (`arXiv:2104.05454v1`): Section 3.1
  (``), Appendix A.1 (``), Appendix B.1
  (``).

## Formalization Notes
In Section 3.1, `\eqref{f2:1}` writes `(n - 2)(x_j - 1)` instead of `(n - 1)(x_j - 1)`, rejecting
connected sets of size `n - 1` omitting `max V` (e.g. `{0}` on `Fin 2`, `{0, 1}` on `Fin 3`).
-/

public section

namespace Papers.arxiv_2104_05454

open SimpleGraph

section DigraphFlows
variable {W : Type*}

/-- Total flow leaving vertex `v` along outgoing arcs of digraph `D`. -/
noncomputable def outflow [Finite W] (D : Digraph W) (f : W → W → ℝ) (v : W) : ℝ :=
  let _ := Fintype.ofFinite W; let _ := Classical.decRel D.Adj; ∑ w : W with D.Adj v w, f v w
/-- Definitional unfolding of `outflow`. -/
theorem outflow_def [Fintype W] (D : Digraph W) [DecidableRel D.Adj] (f : W → W → ℝ) (v : W) :
    outflow D f v = ∑ w : W with D.Adj v w, f v w := by rw [outflow]; congr 1; ext w; simp
/-- Expansion of `outflow` as a full sum with an indicator condition. -/
theorem outflow_eq_sum_ite [Fintype W] (D : Digraph W) [DecidableRel D.Adj] (f : W → W → ℝ)
    (v : W) : outflow D f v = ∑ w : W, if D.Adj v w then f v w else 0 := by
  rw [outflow_def, Finset.sum_filter]
/-- Total flow entering vertex `v` along incoming arcs of digraph `D`. -/
noncomputable def inflow [Finite W] (D : Digraph W) (f : W → W → ℝ) (v : W) : ℝ :=
  let _ := Fintype.ofFinite W; let _ := Classical.decRel D.Adj; ∑ u : W with D.Adj u v, f u v
/-- Definitional unfolding of `inflow`. -/
theorem inflow_def [Fintype W] (D : Digraph W) [DecidableRel D.Adj] (f : W → W → ℝ) (v : W) :
    inflow D f v = ∑ u : W with D.Adj u v, f u v := by rw [inflow]; congr 1; ext u; simp
/-- Expansion of `inflow` as a full sum with an indicator condition. -/
theorem inflow_eq_sum_ite [Fintype W] (D : Digraph W) [DecidableRel D.Adj] (f : W → W → ℝ)
    (v : W) : inflow D f v = ∑ u : W, if D.Adj u v then f u v else 0 := by
  rw [inflow_def, Finset.sum_filter]
/-- Net flow absorbed at vertex `v` in digraph `D`: `inflow D f v - outflow D f v`. -/
noncomputable def netInflow [Finite W] (D : Digraph W) (f : W → W → ℝ) (v : W) : ℝ :=
  inflow D f v - outflow D f v
/-- Definitional unfolding of `netInflow`. -/
theorem netInflow_def [Finite W] (D : Digraph W) (f : W → W → ℝ) (v : W) :
    netInflow D f v = inflow D f v - outflow D f v := by rw [netInflow]
/-- Outflow is nonnegative whenever flow is nonnegative on outgoing arcs. -/
theorem outflow_nonneg [Finite W] {D : Digraph W} {f : W → W → ℝ} {v : W}
    (hf : ∀ w, D.Adj v w → 0 ≤ f v w) : 0 ≤ outflow D f v := by
  let _ := Fintype.ofFinite W; let _ := Classical.decRel D.Adj; rw [outflow_def]
  exact Finset.sum_nonneg fun w hw ↦ hf w (Finset.mem_filter.1 hw).2
/-- Inflow is nonnegative whenever flow is nonnegative on incoming arcs. -/
theorem inflow_nonneg [Finite W] {D : Digraph W} {f : W → W → ℝ} {v : W}
    (hf : ∀ u, D.Adj u v → 0 ≤ f u v) : 0 ≤ inflow D f v := by
  let _ := Fintype.ofFinite W; let _ := Classical.decRel D.Adj; rw [inflow_def]
  exact Finset.sum_nonneg fun u hu ↦ hf u (Finset.mem_filter.1 hu).2
/-- Outflow vanishes when flow vanishes on all outgoing arcs from `v`. -/
theorem outflow_eq_zero_of_forall [Finite W] {D : Digraph W} {f : W → W → ℝ} {v : W}
    (hf : ∀ w, D.Adj v w → f v w = 0) : outflow D f v = 0 := by
  let _ := Fintype.ofFinite W; let _ := Classical.decRel D.Adj; rw [outflow_def]
  exact Finset.sum_eq_zero fun w hw ↦ hf w (Finset.mem_filter.1 hw).2
/-- Inflow vanishes when flow vanishes on all incoming arcs into `v`. -/
theorem inflow_eq_zero_of_forall [Finite W] {D : Digraph W} {f : W → W → ℝ} {v : W}
    (hf : ∀ u, D.Adj u v → f u v = 0) : inflow D f v = 0 := by
  let _ := Fintype.ofFinite W; let _ := Classical.decRel D.Adj; rw [inflow_def]
  exact Finset.sum_eq_zero fun u hu ↦ hf u (Finset.mem_filter.1 hu).2

private lemma adj_eq_zero_of_outflow_nonpos [Finite W] {D : Digraph W} {f : W → W → ℝ}
    (hf : ∀ u v, D.Adj u v → 0 ≤ f u v) {u v : W} (hu : outflow D f u ≤ 0) (huv : D.Adj u v) :
    f u v = 0 := by
  let _ := Fintype.ofFinite W; let _ := Classical.decRel D.Adj
  have hle : f u v ≤ outflow D f u := by
    rw [outflow_def]; exact Finset.single_le_sum (fun w hw ↦ hf u w (Finset.mem_filter.1 hw).2)
      (Finset.mem_filter.2 ⟨Finset.mem_univ v, huv⟩)
  linarith [hf u v huv]

/-- Global flow conservation: the sum of `netInflow` over all vertices is `0`. -/
theorem sum_netInflow_eq_zero [Fintype W] (D : Digraph W) (f : W → W → ℝ) :
    ∑ v : W, netInflow D f v = 0 := by
  let _ := Classical.decRel D.Adj
  simp_rw [netInflow_def, inflow_eq_sum_ite, outflow_eq_sum_ite, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun v u ↦ if D.Adj u v then f u v else 0)]; exact sub_self _

/-- If a nonnegative digraph flow on `G.toDigraph` vanishes outside `S` and delivers strictly
positive net inflow to every vertex of `S \ {r}`, then `G.induce (S : Set V)` is connected. -/
theorem connected_induce_of_pos_netInflow {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Finset V} {r : V} (hr : r ∈ S) {f : V → V → ℝ}
    (hf_nonneg : ∀ u v, G.toDigraph.Adj u v → 0 ≤ f u v)
    (hf_out : ∀ u, u ∉ S → ∀ v, G.toDigraph.Adj u v → f u v = 0)
    (hf_pos : ∀ k ∈ S, k ≠ r → 0 < netInflow G.toDigraph f k) :
    (G.induce (S : Set V)).Connected := by
  let _ := Fintype.ofFinite V
  classical
  let H := G.induce (S : Set V); let r₀ : (S : Set V) := ⟨r, hr⟩
  let C : Finset V := S.filter fun v ↦ ∃ hv : v ∈ S, H.Reachable r₀ ⟨v, hv⟩
  let T : Finset V := S \ C; have hrC : r ∈ C := Finset.mem_filter.2 ⟨hr, hr, Reachable.refl r₀⟩
  have hT_empty : T = ∅ := by
    by_contra hne
    have hpos : 0 < ∑ k ∈ T, netInflow G.toDigraph f k := Finset.sum_pos (fun k hk ↦
      hf_pos k (Finset.mem_sdiff.1 hk).1 fun h ↦ (Finset.mem_sdiff.1 hk).2 (h ▸ hrC))
      (Finset.nonempty_iff_ne_empty.2 hne)
    have hcut : ∀ k ∈ T, ∀ i ∉ T, G.toDigraph.Adj i k → f i k = 0 := by
      intro k hk i hiT hadj; by_cases hiS : i ∈ S
      · have hiC : i ∈ C := by by_contra h; exact hiT (Finset.mem_sdiff.2 ⟨hiS, h⟩)
        obtain ⟨hiS', hreach⟩ := (Finset.mem_filter.1 hiC).2
        have hkS := (Finset.mem_sdiff.1 hk).1
        have hH : H.Adj ⟨i, hiS'⟩ ⟨k, hkS⟩ := (SimpleGraph.toDigraph_adj G i k).1 hadj
        exact absurd (Finset.mem_filter.2 ⟨hkS, hkS, hreach.trans hH.reachable⟩)
          (Finset.mem_sdiff.1 hk).2
      · exact hf_out i hiS k hadj
    have hin : ∀ k ∈ T, inflow G.toDigraph f k =
        ∑ i ∈ T, if G.toDigraph.Adj i k then f i k else 0 := fun k hk ↦ by
      rw [inflow_eq_sum_ite, ← Finset.sum_subset (Finset.subset_univ T)]
      intro i _ hiT; split_ifs with hadj; exacts [hcut k hk i hiT hadj, rfl]
    have hle : ∑ k ∈ T, netInflow G.toDigraph f k ≤ 0 := by
      simp_rw [netInflow_def, Finset.sum_sub_distrib, Finset.sum_congr rfl hin]
      rw [Finset.sum_comm, sub_nonpos]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [outflow_eq_sum_ite]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun j _ _ ↦ by
        split_ifs with h; exacts [hf_nonneg i j h, le_rfl]
    linarith
  have hS_sub : S ⊆ C := Finset.sdiff_eq_empty_iff_subset.1 hT_empty
  have hneS : Nonempty (S : Set V) := ⟨r₀⟩
  exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (Finset.mem_filter.1 (hS_sub hx)).2.2.symm.trans
    (Finset.mem_filter.1 (hS_sub hy)).2.2⟩

end DigraphFlows

section BFSTreeFlow
variable {V : Type*}

private lemma exists_parent_dist_add_one {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    (r₀ v : W) (hv : v ≠ r₀) : ∃ u : W, H.Adj u v ∧ H.dist r₀ u + 1 = H.dist r₀ v := by
  obtain ⟨p, _⟩ := hH.exists_walk_length_eq_dist r₀ v
  have hnil : ¬p.Nil := Walk.not_nil_of_ne hv.symm; have hadj := p.adj_penultimate hnil
  have hdrop := SimpleGraph.dist_le p.dropLast; have hlen := Walk.length_dropLast_add_one hnil
  have htri := hH.dist_triangle (u := r₀) (v := p.penultimate) (w := v)
  have h1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj; exact ⟨p.penultimate, hadj, by omega⟩

/-- Shortest-path BFS parent pointer on `G.induce (S : Set V)` rooted at `r ∈ S`. -/
noncomputable def bfsParent (G : SimpleGraph V) (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) (v : V) : V := by
  classical
  exact if hv : v ∈ S then if hne : v ≠ r then (exists_parent_dist_add_one hS ⟨r, hr⟩ ⟨v, hv⟩
    fun h ↦ hne (congrArg Subtype.val h)).choose.1 else v else v

private lemma bfsParent_spec {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V}
    (hv : v ∈ S) (hne : v ≠ r) :
    ∃ hp : bfsParent G S hS hr v ∈ S, G.Adj (bfsParent G S hS hr v) v ∧
      (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨bfsParent G S hS hr v, hp⟩ + 1 =
        (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨v, hv⟩ := by
  have hne' : (⟨v, hv⟩ : (S : Set V)) ≠ ⟨r, hr⟩ := fun h ↦ hne (congrArg Subtype.val h)
  let w := (exists_parent_dist_add_one hS ⟨r, hr⟩ ⟨v, hv⟩ hne').choose
  have hspec := (exists_parent_dist_add_one hS ⟨r, hr⟩ ⟨v, hv⟩ hne').choose_spec
  have hpeq : bfsParent G S hS hr v = w.1 := by rw [bfsParent]; split_ifs; rfl
  refine ⟨hpeq ▸ w.2, hpeq ▸ hspec.1, ?_⟩
  have hsub : (⟨bfsParent G S hS hr v, hpeq ▸ w.2⟩ : (S : Set V)) = w := Subtype.ext hpeq
  rw [hsub]; exact hspec.2

/-- For `v ∈ S` with `v ≠ r`, `bfsParent G S hS hr v` lies in `S`. -/
theorem bfsParent_mem {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V}
    (hv : v ∈ S) (hne : v ≠ r) : bfsParent G S hS hr v ∈ S := (bfsParent_spec hS hr hv hne).1
/-- For `v ∈ S` with `v ≠ r`, `bfsParent G S hS hr v` is adjacent to `v` in `G`. -/
theorem bfsParent_adj {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V}
    (hv : v ∈ S) (hne : v ≠ r) : G.Adj (bfsParent G S hS hr v) v :=
  (bfsParent_spec hS hr hv hne).2.1
/-- For `v ∈ S` with `v ≠ r`, `bfsParent G S hS hr v` decreases induced distance to `r` by `1`. -/
theorem bfsParent_dist {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V}
    (hv : v ∈ S) (hne : v ≠ r) :
    (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨bfsParent G S hS hr v, bfsParent_mem hS hr hv hne⟩ + 1 =
      (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨v, hv⟩ := (bfsParent_spec hS hr hv hne).2.2

private noncomputable def bfsDist (G : SimpleGraph V) (S : Finset V) {r : V} (hr : r ∈ S)
    (v : V) : ℕ :=
  let _ := Classical.decPred (· ∈ S)
  if hv : v ∈ S then (G.induce (S : Set V)).dist ⟨r, hr⟩ ⟨v, hv⟩ else 0
private lemma bfsDist_parent {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V}
    (hv : v ∈ S) (hne : v ≠ r) :
    bfsDist G S hr (bfsParent G S hS hr v) + 1 = bfsDist G S hr v := by
  simp only [bfsDist, hv, bfsParent_mem hS hr hv hne, ↓reduceDIte]
  exact bfsParent_dist hS hr hv hne
private def bfsStep (G : SimpleGraph V) (S : Finset V) (hS : (G.induce (S : Set V)).Connected)
    {r : V} (hr : r ∈ S) (a b : V) : Prop := b ∈ S ∧ b ≠ r ∧ a = bfsParent G S hS hr b
private lemma bfsDist_le_and_lt_of_step {G : SimpleGraph V} {S : Finset V}
    {hS : (G.induce (S : Set V)).Connected} {r : V} {hr : r ∈ S} {a b : V}
    (h : Relation.ReflTransGen (bfsStep G S hS hr) a b) :
    bfsDist G S hr a ≤ bfsDist G S hr b ∧ (a ≠ b → bfsDist G S hr a < bfsDist G S hr b) := by
  induction h with
  | refl => exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩
  | @tail z w _ hzw ih =>
    have hd := bfsDist_parent hS hr hzw.1 hzw.2.1; rw [← hzw.2.2] at hd
    exact ⟨by omega, fun _ ↦ by omega⟩
private lemma reflTransGen_bfsStep_total {G : SimpleGraph V} {S : Finset V}
    {hS : (G.induce (S : Set V)).Connected} {r : V} {hr : r ∈ S} {x y w : V}
    (hxw : Relation.ReflTransGen (bfsStep G S hS hr) x w)
    (hyw : Relation.ReflTransGen (bfsStep G S hS hr) y w) :
    Relation.ReflTransGen (bfsStep G S hS hr) x y ∨
      Relation.ReflTransGen (bfsStep G S hS hr) y x := by
  induction hxw with
  | refl => exact Or.inr hyw
  | @tail z u hxz hzu ih =>
    rcases Relation.ReflTransGen.cases_tail hyw with rfl | ⟨z', hyz', hz'u⟩
    · exact Or.inl (Relation.ReflTransGen.tail hxz hzu)
    · have hz_eq : z' = z := hz'u.2.2.trans hzu.2.2.symm; subst hz_eq; exact ih hyz'

/-- Children of vertex `v` in the BFS spanning tree rooted at `r ∈ S`. -/
noncomputable def bfsChildren (G : SimpleGraph V) (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) (v : V) : Finset V :=
  let _ := Classical.decEq V; S.filter fun c ↦ c ≠ r ∧ bfsParent G S hS hr c = v
/-- Membership characterization for `bfsChildren`. -/
@[simp, grind =] theorem mem_bfsChildren_iff {G : SimpleGraph V} {S : Finset V}
    {hS : (G.induce (S : Set V)).Connected} {r : V} {hr : r ∈ S} {v c : V} :
    c ∈ bfsChildren G S hS hr v ↔ c ∈ S ∧ c ≠ r ∧ bfsParent G S hS hr c = v := by
  let _ := Classical.decEq V; rw [bfsChildren, Finset.mem_filter]
/-- Subtree of descendants of `v` (including `v` when `v ∈ S`) in the BFS spanning tree. -/
noncomputable def bfsSubtree (G : SimpleGraph V) (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) (v : V) : Finset V :=
  let _ := Classical.decPred fun w ↦ v ∈ S ∧ Relation.ReflTransGen (bfsStep G S hS hr) v w
  S.filter fun w ↦ v ∈ S ∧ Relation.ReflTransGen (bfsStep G S hS hr) v w
private lemma mem_bfsSubtree_iff {G : SimpleGraph V} {S : Finset V}
    {hS : (G.induce (S : Set V)).Connected} {r : V} {hr : r ∈ S} {v w : V} :
    w ∈ bfsSubtree G S hS hr v ↔
      w ∈ S ∧ v ∈ S ∧ Relation.ReflTransGen (bfsStep G S hS hr) v w := by
  let _ := Classical.decPred fun w ↦ v ∈ S ∧ Relation.ReflTransGen (bfsStep G S hS hr) v w
  rw [bfsSubtree, Finset.mem_filter]
/-- Every BFS subtree is a subset of `S`. -/
theorem bfsSubtree_subset {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) (v : V) :
    bfsSubtree G S hS hr v ⊆ S := fun _ hw ↦ (mem_bfsSubtree_iff.1 hw).1
/-- Every vertex `v ∈ S` belongs to its own BFS subtree. -/
theorem mem_bfsSubtree_self {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V} (hv : v ∈ S) :
    v ∈ bfsSubtree G S hS hr v := mem_bfsSubtree_iff.2 ⟨hv, hv, Relation.ReflTransGen.refl⟩

/-- Cardinality recursion for `bfsSubtree`: `|subtree(v)| = 1 + ∑ c ∈ children(v), |subtree(c)|`.
-/
theorem bfsSubtree_card_eq {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V} (hv : v ∈ S) :
    (bfsSubtree G S hS hr v).card =
      1 + ∑ c ∈ bfsChildren G S hS hr v, (bfsSubtree G S hS hr c).card := by
  classical
  have hpart : bfsSubtree G S hS hr v =
      insert v ((bfsChildren G S hS hr v).biUnion (bfsSubtree G S hS hr)) := by
    ext w
    simp only [mem_bfsSubtree_iff, Finset.mem_insert, Finset.mem_biUnion, mem_bfsChildren_iff]
    constructor
    · rintro ⟨hwS, -, hvw⟩
      rcases Relation.ReflTransGen.cases_head hvw with rfl | ⟨c, hvc, hcw⟩
      exacts [Or.inl rfl, Or.inr ⟨c, ⟨hvc.1, hvc.2.1, hvc.2.2.symm⟩, hwS, hvc.1, hcw⟩]
    · rintro (rfl | ⟨c, ⟨hcS, hcr, hcp⟩, hwS, -, hcw⟩)
      exacts [⟨hv, hv, Relation.ReflTransGen.refl⟩,
        ⟨hwS, hv, Relation.ReflTransGen.head ⟨hcS, hcr, hcp.symm⟩ hcw⟩]
  have hnot : v ∉ (bfsChildren G S hS hr v).biUnion (bfsSubtree G S hS hr) := by
    rw [Finset.mem_biUnion]; rintro ⟨c, hc, hvc⟩
    rw [mem_bfsChildren_iff] at hc; rw [mem_bfsSubtree_iff] at hvc
    have d1 := bfsDist_parent hS hr hc.1 hc.2.1; rw [hc.2.2] at d1
    have d2 := (bfsDist_le_and_lt_of_step hvc.2.2).1; omega
  have hdisj : Set.PairwiseDisjoint (bfsChildren G S hS hr v : Set V) (bfsSubtree G S hS hr) := by
    intro c₁ hc₁ c₂ hc₂ hne; rw [Finset.mem_coe, mem_bfsChildren_iff] at hc₁ hc₂
    change Disjoint (bfsSubtree G S hS hr c₁) (bfsSubtree G S hS hr c₂)
    rw [Finset.disjoint_left]; intro w hw₁ hw₂; rw [mem_bfsSubtree_iff] at hw₁ hw₂
    have d1 := bfsDist_parent hS hr hc₁.1 hc₁.2.1; rw [hc₁.2.2] at d1
    have d2 := bfsDist_parent hS hr hc₂.1 hc₂.2.1; rw [hc₂.2.2] at d2
    rcases reflTransGen_bfsStep_total hw₁.2.2 hw₂.2.2 with h12 | h21
    · have := (bfsDist_le_and_lt_of_step h12).2 hne; omega
    · have := (bfsDist_le_and_lt_of_step h21).2 hne.symm; omega
  rw [hpart, Finset.card_insert_of_notMem hnot, Finset.card_biUnion hdisj]; omega

/-- The root `r` does not belong to the BFS subtree of any other vertex `v ≠ r`. -/
theorem root_notMem_bfsSubtree {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V} (hne : v ≠ r) :
    r ∉ bfsSubtree G S hS hr v := by
  rw [mem_bfsSubtree_iff]; rintro ⟨-, hvS, hvr⟩
  have hle := (bfsDist_le_and_lt_of_step hvr).1; have h0 : bfsDist G S hr r = 0 := by
    simp [bfsDist, hr]
  have hpos : 0 < bfsDist G S hr v := by
    simp only [bfsDist, hvS, ↓reduceDIte]
    exact hS.pos_dist_of_ne fun h ↦ hne (congrArg Subtype.val h).symm
  omega

/-- Every non-root vertex `v ∈ S \ {r}` has BFS subtree cardinality at most `S.card - 1`. -/
theorem bfsSubtree_card_le {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V} (hne : v ≠ r) :
    (bfsSubtree G S hS hr v).card ≤ S.card - 1 := by
  let _ := Classical.decEq V
  calc (bfsSubtree G S hS hr v).card ≤ (S.erase r).card := Finset.card_le_card fun w hw ↦
        Finset.mem_erase.2 ⟨fun h ↦ root_notMem_bfsSubtree hS hr hne (h ▸ hw),
          bfsSubtree_subset hS hr v hw⟩
    _ = S.card - 1 := Finset.card_erase_of_mem hr

/-- The BFS subtree of the root `r` equals the entire connected set `S`. -/
theorem bfsSubtree_root_eq {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) :
    bfsSubtree G S hS hr r = S := by
  refine Finset.Subset.antisymm (bfsSubtree_subset hS hr r) fun w hw ↦ ?_
  suffices h : ∀ k : ℕ, ∀ u (hu : u ∈ S),
      bfsDist G S hr u = k → u ∈ bfsSubtree G S hS hr r from h _ w hw rfl
  intro k; induction k with
  | zero =>
    intro u hu hd
    simp only [bfsDist, hu, ↓reduceDIte] at hd
    have hr_eq : r = u := congrArg Subtype.val
      ((hS.dist_eq_zero_iff (u := ⟨r, hr⟩) (v := ⟨u, hu⟩)).1 hd)
    subst hr_eq; exact mem_bfsSubtree_self hS hr hr
  | succ k ih =>
    intro u hu hd; have hur : u ≠ r := by rintro rfl; simp [bfsDist, hr] at hd
    have hp := ih _ (bfsParent_mem hS hr hu hur) (by have := bfsDist_parent hS hr hu hur; omega)
    rw [mem_bfsSubtree_iff] at hp ⊢
    exact ⟨hu, hr, Relation.ReflTransGen.tail hp.2.2 ⟨hu, hur, rfl⟩⟩

/-- Spanning-tree flow `f_{uv}` assigning `(bfsSubtree v).card` to `(bfsParent v, v)`. -/
noncomputable def bfsTreeFlow (G : SimpleGraph V) (S : Finset V)
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) (u v : V) : ℝ := by
  classical
  exact if v ∈ S ∧ v ≠ r ∧ bfsParent G S hS hr v = u then
    ((bfsSubtree G S hS hr v).card : ℝ) else 0
/-- `bfsTreeFlow` is everywhere nonnegative. -/
theorem bfsTreeFlow_nonneg {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) (u v : V) :
    0 ≤ bfsTreeFlow G S hS hr u v := by
  rw [bfsTreeFlow]; split_ifs; exacts [Nat.cast_nonneg _, le_rfl]
/-- `bfsTreeFlow` vanishes whenever the tail `u` is outside `S`. -/
theorem bfsTreeFlow_eq_zero_of_notMem_left {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {u : V} (hu : u ∉ S) (v : V) :
    bfsTreeFlow G S hS hr u v = 0 := by
  rw [bfsTreeFlow]; split_ifs with h
  exacts [absurd (h.2.2 ▸ bfsParent_mem hS hr h.1 h.2.1) hu, rfl]
/-- `bfsTreeFlow` vanishes whenever the head `v` is outside `S`. -/
theorem bfsTreeFlow_eq_zero_of_notMem_right {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) (u : V) {v : V} (hv : v ∉ S) :
    bfsTreeFlow G S hS hr u v = 0 := by
  rw [bfsTreeFlow]; split_ifs with h; exacts [absurd h.1 hv, rfl]
/-- `bfsTreeFlow` vanishes on non-arcs of `G.toDigraph`. -/
theorem bfsTreeFlow_eq_zero_of_not_adj {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {u v : V}
    (hnadj : ¬ G.toDigraph.Adj u v) : bfsTreeFlow G S hS hr u v = 0 := by
  rw [bfsTreeFlow]; split_ifs with h
  exacts [absurd ((SimpleGraph.toDigraph_adj G u v).2 (h.2.2 ▸ bfsParent_adj hS hr h.1 h.2.1))
    hnadj, rfl]

/-- On `{u, v}`, `bfsTreeFlow` sends flow in at most one direction and at most `|S| - 1`. -/
theorem bfsTreeFlow_add_symm_le_card {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) (u v : V) :
    bfsTreeFlow G S hS hr u v + bfsTreeFlow G S hS hr v u ≤ (S.card : ℝ) - 1 := by
  have hle_of : ∀ {a : V}, a ≠ r → ((bfsSubtree G S hS hr a).card : ℝ) ≤ (S.card : ℝ) - 1 := by
    intro a har; have hc : ((bfsSubtree G S hS hr a).card : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast bfsSubtree_card_le hS hr har
    rwa [Nat.cast_sub (Finset.card_pos.2 ⟨r, hr⟩), Nat.cast_one] at hc
  have hS1 : (0 : ℝ) ≤ (S.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨r, hr⟩
    linarith
  rw [bfsTreeFlow, bfsTreeFlow]; split_ifs with huv hvu hvu'
  · exfalso; have d1 := bfsDist_parent hS hr huv.1 huv.2.1
    have d2 := bfsDist_parent hS hr hvu.1 hvu.2.1; rw [huv.2.2] at d1; rw [hvu.2.2] at d2; omega
  · rw [add_zero]; exact hle_of huv.2.1
  · rw [zero_add]; exact hle_of hvu'.2.1
  · rw [add_zero]; exact hS1

/-- Upper bound `f_{uv} + f_{vu} ≤ Fintype.card V - 1` for `bfsTreeFlow`. -/
theorem bfsTreeFlow_add_symm_le_card_univ [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) (u v : V) :
    bfsTreeFlow G S hS hr u v + bfsTreeFlow G S hS hr v u ≤ (Fintype.card V : ℝ) - 1 := by
  have hle : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ S
  linarith [bfsTreeFlow_add_symm_le_card hS hr u v]

private lemma bfsTreeFlow_inflow_eq [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V}
    (hv : v ∈ S) (hne : v ≠ r) :
    inflow G.toDigraph (bfsTreeFlow G S hS hr) v = ((bfsSubtree G S hS hr v).card : ℝ) := by
  let _ := Fintype.ofFinite V
  classical
  rw [inflow_def, Finset.sum_eq_single (bfsParent G S hS hr v)]
  · rw [bfsTreeFlow]; simp [hv, hne]
  · intro u _ hu; rw [bfsTreeFlow]; split_ifs with h; exacts [absurd h.2.2.symm hu, rfl]
  · intro hnot
    have hm : bfsParent G S hS hr v ∈ Finset.univ.filter (fun u ↦ G.toDigraph.Adj u v) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (SimpleGraph.toDigraph_adj G _ v).2 (bfsParent_adj hS hr hv hne)⟩
    exact absurd hm hnot

private lemma bfsTreeFlow_outflow_eq [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V} (hv : v ∈ S) :
    outflow G.toDigraph (bfsTreeFlow G S hS hr) v + 1 = ((bfsSubtree G S hS hr v).card : ℝ) := by
  let _ := Fintype.ofFinite V
  classical
  have hout : outflow G.toDigraph (bfsTreeFlow G S hS hr) v =
      ∑ c ∈ bfsChildren G S hS hr v, ((bfsSubtree G S hS hr c).card : ℝ) := by
    rw [outflow_eq_sum_ite, ← Finset.sum_subset (Finset.subset_univ (bfsChildren G S hS hr v))]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_; have h := mem_bfsChildren_iff.1 hc
      have hadj : G.toDigraph.Adj v c :=
        (SimpleGraph.toDigraph_adj G v c).2 (h.2.2 ▸ bfsParent_adj hS hr h.1 h.2.1)
      simp only [hadj, ↓reduceIte, bfsTreeFlow]; simp [h.1, h.2.1, h.2.2]
    · intro c _ hc; split_ifs with hadj
      · rw [bfsTreeFlow]; split_ifs with h; exacts [absurd (mem_bfsChildren_iff.2 h) hc, rfl]
      · rfl
  have hc : ((bfsSubtree G S hS hr v).card : ℝ) =
      1 + ∑ c ∈ bfsChildren G S hS hr v, ((bfsSubtree G S hS hr c).card : ℝ) := by
    exact_mod_cast bfsSubtree_card_eq hS hr hv
  linarith

/-- At the root `r`, the BFS tree flow has zero inflow. -/
theorem bfsTreeFlow_inflow_root [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) :
    inflow G.toDigraph (bfsTreeFlow G S hS hr) r = 0 :=
  inflow_eq_zero_of_forall fun _ _ ↦ by rw [bfsTreeFlow]; simp
/-- At the root `r`, the BFS tree flow sends out `|S| - 1` units of flow. -/
theorem bfsTreeFlow_outflow_root [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) :
    outflow G.toDigraph (bfsTreeFlow G S hS hr) r = (S.card : ℝ) - 1 := by
  have h := bfsTreeFlow_outflow_eq hS hr hr; rw [bfsSubtree_root_eq hS hr] at h; linarith
/-- At the root `r`, the BFS tree flow has net inflow `-(|S| - 1)`. -/
theorem bfsTreeFlow_netInflow_root [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) :
    netInflow G.toDigraph (bfsTreeFlow G S hS hr) r = -((S.card : ℝ) - 1) := by
  rw [netInflow_def, bfsTreeFlow_inflow_root hS hr, bfsTreeFlow_outflow_root hS hr, zero_sub]
/-- Every non-root vertex `v ∈ S \ {r}` absorbs `1` unit of net inflow in `bfsTreeFlow`. -/
theorem bfsTreeFlow_netInflow_eq_one [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V}
    (hv : v ∈ S) (hne : v ≠ r) : netInflow G.toDigraph (bfsTreeFlow G S hS hr) v = 1 := by
  have ho := bfsTreeFlow_outflow_eq hS hr hv
  rw [netInflow_def, bfsTreeFlow_inflow_eq hS hr hv hne]; linarith
/-- Outside `S`, the BFS tree flow has zero outflow. -/
theorem bfsTreeFlow_outflow_eq_zero_of_notMem [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V} (hv : v ∉ S) :
    outflow G.toDigraph (bfsTreeFlow G S hS hr) v = 0 :=
  outflow_eq_zero_of_forall fun w _ ↦ bfsTreeFlow_eq_zero_of_notMem_left hS hr hv w
/-- Outside `S`, the BFS tree flow has zero net inflow. -/
theorem bfsTreeFlow_netInflow_eq_zero_of_notMem [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V} (hv : v ∉ S) :
    netInflow G.toDigraph (bfsTreeFlow G S hS hr) v = 0 := by
  rw [netInflow_def,
    inflow_eq_zero_of_forall fun u _ ↦ bfsTreeFlow_eq_zero_of_notMem_right hS hr u hv,
    bfsTreeFlow_outflow_eq_zero_of_notMem hS hr hv, sub_zero]
/-- For every `v ∈ S`, the BFS tree flow has outflow at most `|S| - 1`. -/
theorem bfsTreeFlow_outflow_le_card_sub_one [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) {r : V} (hr : r ∈ S) {v : V} (hv : v ∈ S) :
    outflow G.toDigraph (bfsTreeFlow G S hS hr) v ≤ (S.card : ℝ) - 1 := by
  by_cases hne : v = r
  · subst hne; exact (bfsTreeFlow_outflow_root hS hr).le
  · have ho := bfsTreeFlow_outflow_eq hS hr hv
    have hc : ((bfsSubtree G S hS hr v).card : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast bfsSubtree_card_le hS hr hne
    rw [Nat.cast_sub (Finset.card_pos.2 ⟨r, hr⟩), Nat.cast_one] at hc; linarith

end BFSTreeFlow

section IndicatorsAndObj
variable {V : Type*}

/-- Characteristic vector `x_S : V → ℝ` of a vertex subset `S : Finset V`. -/
noncomputable def clusterIndicator (S : Finset V) (i : V) : ℝ := by
  classical exact if i ∈ S then 1 else 0
/-- Definitional unfolding of `clusterIndicator`. -/
theorem clusterIndicator_def (S : Finset V) (i : V) :
    clusterIndicator S i = by classical exact if i ∈ S then 1 else 0 := by rw [clusterIndicator]
/-- Evaluation of `clusterIndicator S` at a member of `S`. -/
@[simp, grind =] theorem clusterIndicator_of_mem {S : Finset V} {i : V} (hi : i ∈ S) :
    clusterIndicator S i = 1 := by rw [clusterIndicator_def]; split_ifs; rfl
/-- Evaluation of `clusterIndicator S` outside `S`. -/
@[simp, grind =] theorem clusterIndicator_of_notMem {S : Finset V} {i : V} (hi : i ∉ S) :
    clusterIndicator S i = 0 := by rw [clusterIndicator_def]; split_ifs; rfl
/-- Every entry of `clusterIndicator S` is `0` or `1`. -/
theorem clusterIndicator_zero_or_one (S : Finset V) (i : V) :
    clusterIndicator S i = 0 ∨ clusterIndicator S i = 1 := by by_cases hi : i ∈ S <;> simp [hi]
/-- `clusterIndicator S i = 1` holds if and only if `i ∈ S`. -/
@[simp] theorem clusterIndicator_eq_one_iff (S : Finset V) (i : V) :
    clusterIndicator S i = 1 ↔ i ∈ S := by by_cases hi : i ∈ S <;> simp [hi]
/-- Sum of `clusterIndicator S` over all vertices equals `S.card`. -/
theorem sum_clusterIndicator [Fintype V] (S : Finset V) :
    ∑ i : V, clusterIndicator S i = (S.card : ℝ) := by
  let _ := Classical.decEq V
  have h1 : (∑ i : V, clusterIndicator S i) = ∑ i ∈ S, (1 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    exacts [Finset.sum_congr rfl fun i hi ↦ clusterIndicator_of_mem hi,
      fun i _ hi ↦ clusterIndicator_of_notMem hi]
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Vertex subset extracted from a binary vector `x : V → ℝ` as `{i | x i = 1}`. -/
noncomputable def clusterOf [Fintype V] (x : V → ℝ) : Finset V :=
  let _ := Classical.decPred fun i ↦ x i = 1; Finset.univ.filter fun i ↦ x i = 1
/-- Membership in `clusterOf x` holds iff `x i = 1`. -/
@[simp, grind =] theorem mem_clusterOf_iff [Fintype V] (x : V → ℝ) (i : V) :
    i ∈ clusterOf x ↔ x i = 1 := by
  let _ := Classical.decPred fun i ↦ x i = 1; simp [clusterOf]
/-- Recovering a `{0, 1}`-valued vector `x` from `clusterIndicator (clusterOf x)`. -/
theorem clusterIndicator_clusterOf [Fintype V] {x : V → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    clusterIndicator (clusterOf x) = x := by ext i; rcases hx i with h | h <;> simp [h]
/-- Round-trip identity: `clusterOf (clusterIndicator S) = S`. -/
@[simp] theorem clusterOf_clusterIndicator [Fintype V] (S : Finset V) :
    clusterOf (clusterIndicator S) = S := by ext i; simp

/-- Objective function `\eqref{fo:1}` of the flow-based `MGCSC` pricing formulations. -/
def flowObj [Fintype V] [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) (x : V → ℝ)
    (z : V → V → ℝ) : ℝ :=
  (∑ i : V, ∑ j : V with i < j, c i j * z i j) - ∑ i : V, γ i * x i
/-- Definitional unfolding of `flowObj`. -/
theorem flowObj_def [Fintype V] [LinearOrder V] (c : V → V → ℝ) (γ : V → ℝ) (x : V → ℝ)
    (z : V → V → ℝ) :
    flowObj c γ x z = (∑ i : V, ∑ j : V with i < j, c i j * z i j) - ∑ i : V, γ i * x i := by
  rw [flowObj]

private lemma z_eq_mul_of_clique [LT V] {x : V → ℝ} {z : V → V → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hz0 : ∀ i j, i < j → 0 ≤ z i j) (h1 : ∀ i j, i < j → z i j ≤ x i)
    (h2 : ∀ i j, i < j → z i j ≤ x j) (h3 : ∀ i j, i < j → x i + x j - 1 ≤ z i j)
    {i j : V} (hij : i < j) : z i j = x i * x j := by
  have := hz0 i j hij; have := h1 i j hij; have := h2 i j hij; have := h3 i j hij
  rcases hx i with hi | hi <;> rcases hx j with hj | hj <;>
    simp only [hi, hj, mul_zero, mul_one] at * <;> linarith

private lemma clique_lin_of_indicator [LT V] (S : Finset V) :
    (∀ i j, i < j → clusterIndicator S i * clusterIndicator S j ≤ clusterIndicator S i) ∧
    (∀ i j, i < j → clusterIndicator S i * clusterIndicator S j ≤ clusterIndicator S j) ∧
    (∀ i j, i < j → clusterIndicator S i + clusterIndicator S j - 1 ≤
      clusterIndicator S i * clusterIndicator S j) ∧
    (∀ i j, i < j → 0 ≤ clusterIndicator S i * clusterIndicator S j) := by
  refine ⟨fun i j _ ↦ ?_, fun i j _ ↦ ?_, fun i j _ ↦ ?_, fun i j _ ↦ ?_⟩ <;>
    (by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj])

private lemma flowObj_eq_mgcscObj_of_clique [Fintype V] [LinearOrder V] (c : V → V → ℝ)
    (γ : V → ℝ) {x : V → ℝ} {z : V → V → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hz0 : ∀ i j, i < j → 0 ≤ z i j) (h1 : ∀ i j, i < j → z i j ≤ x i)
    (h2 : ∀ i j, i < j → z i j ≤ x j) (h3 : ∀ i j, i < j → x i + x j - 1 ≤ z i j) :
    flowObj c γ x z = mgcscObj c γ (clusterOf x) := by
  let _ := Classical.decEq V; set S := clusterOf x
  have hnot : ∀ k ∉ S, x k = 0 :=
    fun k hk ↦ (hx k).resolve_right fun h ↦ hk ((mem_clusterOf_iff x k).2 h)
  have h1' : (∑ i : V, ∑ j : V with i < j, c i j * z i j) = clusterCost c S := by
    rw [clusterCost_def]; simp_rw [Finset.sum_filter]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hiS ↦ ?_; rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j hjS ↦ ?_; split_ifs with hij
        · rw [z_eq_mul_of_clique hx hz0 h1 h2 h3 hij, (mem_clusterOf_iff x i).1 hiS,
            (mem_clusterOf_iff x j).1 hjS, mul_one, mul_one]
        · rfl
      · intro j _ hjS; split_ifs with hij
        exacts [by rw [z_eq_mul_of_clique hx hz0 h1 h2 h3 hij, hnot j hjS, mul_zero, mul_zero], rfl]
    · intro i _ hiS; refine Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs with hij
      exacts [by rw [z_eq_mul_of_clique hx hz0 h1 h2 h3 hij, hnot i hiS, zero_mul, mul_zero], rfl]
  have h2' : ∑ i : V, γ i * x i = ∑ i ∈ S, γ i := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    exacts [Finset.sum_congr rfl fun i hi ↦ by rw [(mem_clusterOf_iff x i).1 hi, mul_one],
      fun i _ hiS ↦ by rw [hnot i hiS, mul_zero]]
  rw [flowObj_def, mgcscObj_def, h1', h2']

private lemma sum_z_deg_eq_of_clique [Fintype V] [LinearOrder V] {x : V → ℝ} {z : V → V → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hz0 : ∀ i j, i < j → 0 ≤ z i j)
    (h1 : ∀ i j, i < j → z i j ≤ x i) (h2 : ∀ i j, i < j → z i j ≤ x j)
    (h3 : ∀ i j, i < j → x i + x j - 1 ≤ z i j) (i : V) :
    (∑ j : V with j < i, z j i) + ∑ j : V with i < j, z i j =
      if i ∈ clusterOf x then ((clusterOf x).card : ℝ) - 1 else 0 := by
  let _ := Classical.decEq V; set S := clusterOf x
  have hnot : ∀ k ∉ S, x k = 0 :=
    fun k hk ↦ (hx k).resolve_right fun h ↦ hk ((mem_clusterOf_iff x k).2 h)
  have hzx : ∀ {a b : V}, a < b → z a b = if a ∈ S ∧ b ∈ S then 1 else 0 := by
    intro a b hab; rw [z_eq_mul_of_clique hx hz0 h1 h2 h3 hab]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb, (mem_clusterOf_iff x a).1 ha, (mem_clusterOf_iff x b).1 hb]
    · simp [ha, hb, hnot b hb]
    · simp [ha, hb, hnot a ha]
    · simp [ha, hb, hnot a ha]
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  have hterm : ∀ j : V, (if j < i then z j i else 0) + (if i < j then z i j else 0) =
      if i ∈ S ∧ j ∈ S ∧ j ≠ i then (1 : ℝ) else 0 := fun j ↦ by
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp [hji, not_lt_of_gt hji, hzx hji, hji.ne, and_comm]
    · simp
    · simp [hij, not_lt_of_gt hij, hzx hij, hij.ne']
  simp_rw [hterm]; split_ifs with hiS
  · have hsum : (∑ j : V, if i ∈ S ∧ j ∈ S ∧ j ≠ i then (1 : ℝ) else 0) =
        ∑ _ ∈ S.erase i, (1 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (S.erase i))]
      · exact Finset.sum_congr rfl fun j hj ↦ by
          simp [hiS, (Finset.mem_erase.1 hj).1, (Finset.mem_erase.1 hj).2]
      · intro j _ hj; simp [hiS, show ¬(j ∈ S ∧ j ≠ i) from fun h ↦ hj (Finset.mem_erase.2 h.symm)]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hiS,
      Nat.cast_sub (Finset.card_pos.2 ⟨i, hiS⟩), Nat.cast_one]
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [hiS]

private lemma connected_of_clique_flow [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {x : V → ℝ} {z f : V → V → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hz0 : ∀ i j, i < j → 0 ≤ z i j) (h1 : ∀ i j, i < j → z i j ≤ x i)
    (h2 : ∀ i j, i < j → z i j ≤ x j) (h3 : ∀ i j, i < j → x i + x j - 1 ≤ z i j)
    (hf23 : ∀ i, outflow G.toDigraph f i ≤
      (∑ j : V with j < i, z j i) + ∑ j : V with i < j, z i j)
    (hf0 : ∀ i j, G.toDigraph.Adj i j → 0 ≤ f i j) (hne : (clusterOf x).Nonempty)
    (hf_pos : ∀ k ∈ clusterOf x, k < (clusterOf x).max' hne → 0 < netInflow G.toDigraph f k) :
    (G.induce (clusterOf x : Set V)).Connected := by
  refine connected_induce_of_pos_netInflow (Finset.max'_mem _ hne) hf0 (fun u hu v huv ↦ ?_)
    (fun k hk hkr ↦ hf_pos k hk (lt_of_le_of_ne (Finset.le_max' _ k hk) hkr))
  have hout0 : outflow G.toDigraph f u ≤ 0 := by
    have hle := hf23 u; have hsum := sum_z_deg_eq_of_clique hx hz0 h1 h2 h3 u
    simp only [hu, ↓reduceIte] at hsum; linarith
  exact adj_eq_zero_of_outflow_nonpos hf0 hout0 huv

end IndicatorsAndObj

section LiteralFlowFormulation
variable {V : Type*}

/-- Literal Section 3.1 `(F_{flow})` feasibility predicate (`\eqref{f1:1}`–`\eqref{f1:3}`,
`\eqref{f2:1}` with `(n - 2)(x_j - 1)`, `\eqref{f2:3}`, `\eqref{z_dom}`, `\eqref{f_dom}`,
`\eqref{x_dom}`). -/
def IsFlowSolOrig [Fintype V] [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z f : V → V → ℝ) : Prop :=
  (∀ i j : V, i < j → z i j ≤ x i) ∧ (∀ i j : V, i < j → z i j ≤ x j) ∧
  (∀ i j : V, i < j → x i + x j - 1 ≤ z i j) ∧ (∀ k j : V, k < j →
    x k + ((Fintype.card V : ℝ) - 2) * (x j - 1) ≤ netInflow G.toDigraph f k) ∧
  (∀ i : V, outflow G.toDigraph f i ≤ (∑ j with j < i, z j i) + ∑ j with i < j, z i j) ∧
  (∀ i j : V, i < j → 0 ≤ z i j) ∧ (∀ i j : V, G.toDigraph.Adj i j → 0 ≤ f i j) ∧
  (∀ i : V, x i = 0 ∨ x i = 1)
/-- Definitional unfolding of `IsFlowSolOrig`. -/
theorem isFlowSolOrig_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z f : V → V → ℝ) : IsFlowSolOrig G x z f =
      ((∀ i j : V, i < j → z i j ≤ x i) ∧ (∀ i j : V, i < j → z i j ≤ x j) ∧
      (∀ i j : V, i < j → x i + x j - 1 ≤ z i j) ∧ (∀ k j : V, k < j →
        x k + ((Fintype.card V : ℝ) - 2) * (x j - 1) ≤ netInflow G.toDigraph f k) ∧
      (∀ i : V, outflow G.toDigraph f i ≤ (∑ j with j < i, z j i) + ∑ j with i < j, z i j) ∧
      (∀ i j : V, i < j → 0 ≤ z i j) ∧ (∀ i j : V, G.toDigraph.Adj i j → 0 ≤ f i j) ∧
      (∀ i : V, x i = 0 ∨ x i = 1)) := by rw [IsFlowSolOrig]
/-- Logical characterization of `IsFlowSolOrig`. -/
@[simp, grind =] theorem isFlowSolOrig_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (x : V → ℝ) (z f : V → V → ℝ) : IsFlowSolOrig G x z f ↔
      (∀ i j : V, i < j → z i j ≤ x i) ∧ (∀ i j : V, i < j → z i j ≤ x j) ∧
      (∀ i j : V, i < j → x i + x j - 1 ≤ z i j) ∧ (∀ k j : V, k < j →
        x k + ((Fintype.card V : ℝ) - 2) * (x j - 1) ≤ netInflow G.toDigraph f k) ∧
      (∀ i : V, outflow G.toDigraph f i ≤ (∑ j with j < i, z j i) + ∑ j with i < j, z i j) ∧
      (∀ i j : V, i < j → 0 ≤ z i j) ∧ (∀ i j : V, G.toDigraph.Adj i j → 0 ≤ f i j) ∧
      (∀ i : V, x i = 0 ∨ x i = 1) := by rw [isFlowSolOrig_def]

/-- The objective `flowObj` of any `IsFlowSolOrig` solution equals `mgcscObj` on `clusterOf x`. -/
theorem IsFlowSolOrig.flowObj_eq_mgcscObj [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ} {x : V → ℝ} {z f : V → V → ℝ}
    (h : IsFlowSolOrig G x z f) : flowObj c γ x z = mgcscObj c γ (clusterOf x) := by
  obtain ⟨h1, h2, h3, -, -, hz0, -, hx⟩ := (isFlowSolOrig_iff G x z f).1 h
  exact flowObj_eq_mgcscObj_of_clique c γ hx hz0 h1 h2 h3
/-- Soundness of literal `(F_{flow})`: nonempty `IsFlowSolOrig` implies connected `clusterOf x`. -/
theorem IsFlowSolOrig.connected [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {x : V → ℝ} {z f : V → V → ℝ} (h : IsFlowSolOrig G x z f) (hne : (clusterOf x).Nonempty) :
    (G.induce (clusterOf x : Set V)).Connected := by
  obtain ⟨h1, h2, h3, hf21, hf23, hz0, hf0, hx⟩ := (isFlowSolOrig_iff G x z f).1 h
  refine connected_of_clique_flow hx hz0 h1 h2 h3 hf23 hf0 hne fun k hk hkr ↦ ?_
  have hk1 : x k = 1 := (mem_clusterOf_iff x k).1 hk
  have hr1 : x ((clusterOf x).max' hne) = 1 :=
    (mem_clusterOf_iff x ((clusterOf x).max' hne)).1 (Finset.max'_mem _ hne)
  have hineq := hf21 k ((clusterOf x).max' hne) hkr; rw [hk1, hr1] at hineq; linarith
/-- Soundness specialized to `clusterIndicator S` for nonempty `S`. -/
theorem IsFlowSolOrig.connected_induce [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {S : Finset V} (hSne : S.Nonempty) {z f : V → V → ℝ}
    (h : IsFlowSolOrig G (clusterIndicator S) z f) : (G.induce (S : Set V)).Connected := by
  have hconn := h.connected (by rw [clusterOf_clusterIndicator]; exact hSne)
  rwa [clusterOf_clusterIndicator] at hconn

/-- Erratum counterexample on `Fin 2`: connected `S = {0}` has no feasible `(F_{flow})` solution. -/
theorem not_isFlowSolOrig_fin_two_singleton (G : SimpleGraph (Fin 2)) :
    (G.induce (({0} : Finset (Fin 2)) : Set (Fin 2))).Connected ∧
      ¬ ∃ z f, IsFlowSolOrig G (clusterIndicator ({0} : Finset (Fin 2))) z f := by
  refine ⟨connected_induce_singleton G 0, ?_⟩; rintro ⟨z, f, h⟩
  obtain ⟨-, h2, -, hf21, hf23, -, hf0, -⟩ := (isFlowSolOrig_iff G _ z f).1 h
  have h01 := hf21 0 1 (by decide)
  have hx0 : clusterIndicator ({0} : Finset (Fin 2)) 0 = 1 := by simp
  have hx1 : clusterIndicator ({0} : Finset (Fin 2)) 1 = 0 := by simp
  rw [hx0, hx1, Fintype.card_fin] at h01
  have hz01 : z 0 1 ≤ 0 := by simpa [hx1] using h2 0 1 (by decide)
  have hout1 : outflow G.toDigraph f 1 ≤ 0 := by
    have h1 := hf23 1
    have hs1 : (Finset.univ.filter fun j : Fin 2 ↦ j < 1) = {0} := by decide
    have hs2 : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
    rw [hs1, hs2, Finset.sum_singleton, Finset.sum_empty] at h1; linarith
  have hin0 : inflow G.toDigraph f 0 = 0 := inflow_eq_zero_of_forall fun u hu ↦ by
    fin_cases u
    · exact absurd ((SimpleGraph.toDigraph_adj G 0 0).1 hu) (G.loopless.irrefl 0)
    · exact adj_eq_zero_of_outflow_nonpos hf0 hout1 hu
  have hout0 : 0 ≤ outflow G.toDigraph f 0 := outflow_nonneg fun w hw ↦ hf0 0 w hw
  rw [netInflow_def, hin0] at h01; norm_num at h01; linarith

/-- Erratum counterexample on `Fin 3`: connected `S = {0, 1}` in `⊤` has no literal `(F_{flow})`. -/
theorem not_isFlowSolOrig_fin_three_pair :
    ((⊤ : SimpleGraph (Fin 3)).induce (({0, 1} : Finset (Fin 3)) : Set (Fin 3))).Connected ∧
      ¬ ∃ z f, IsFlowSolOrig (⊤ : SimpleGraph (Fin 3))
        (clusterIndicator ({0, 1} : Finset (Fin 3))) z f := by
  refine ⟨(connected_induce_top_iff ({0, 1} : Finset (Fin 3))).2 ⟨0, by simp⟩, ?_⟩
  rintro ⟨z, f, h⟩; let x := clusterIndicator ({0, 1} : Finset (Fin 3))
  obtain ⟨-, h2, -, hf21, hf23, -, hf0, -⟩ :=
    (isFlowSolOrig_iff (⊤ : SimpleGraph (Fin 3)) x z f).1 h
  have hx0 : x 0 = 1 := by simp [x]
  have hx1 : x 1 = 1 := by simp [x]
  have hx2 : x 2 = 0 := by simp [x]
  have hnet0 : 1 ≤ netInflow (⊤ : SimpleGraph (Fin 3)).toDigraph f 0 := by
    have h01 := hf21 0 1 (by decide); rw [hx0, hx1] at h01; linarith
  have hnet1 : 0 ≤ netInflow (⊤ : SimpleGraph (Fin 3)).toDigraph f 1 := by
    have h12 := hf21 1 2 (by decide); rw [hx1, hx2, Fintype.card_fin] at h12; norm_num at h12
    exact h12
  have hz02 : z 0 2 ≤ 0 := by simpa [hx2] using h2 0 2 (by decide)
  have hz12 : z 1 2 ≤ 0 := by simpa [hx2] using h2 1 2 (by decide)
  have hout2 : outflow (⊤ : SimpleGraph (Fin 3)).toDigraph f 2 ≤ 0 := by
    have h23 := hf23 2
    have hs1 : (Finset.univ.filter fun j : Fin 3 ↦ j < 2) = {0, 1} := by decide
    have hs2 : (Finset.univ.filter fun j : Fin 3 ↦ (2 : Fin 3) < j) = ∅ := by decide
    rw [hs1, hs2, Finset.sum_pair (by decide), Finset.sum_empty] at h23; linarith
  have hnet2 : 0 ≤ netInflow (⊤ : SimpleGraph (Fin 3)).toDigraph f 2 := by
    rw [netInflow_def]; linarith [inflow_nonneg fun u hu ↦ hf0 u 2 hu]
  have hsum := sum_netInflow_eq_zero (⊤ : SimpleGraph (Fin 3)).toDigraph f
  rw [Fin.sum_univ_three] at hsum; linarith

end LiteralFlowFormulation

section RepairedFlowFormulation
variable {V : Type*}

/-- Repaired `(F_{flow})` predicate replacing `(n - 2)(x_j - 1)` in `\eqref{f2:1}` by
`(n - 1)(x_j - 1)`. -/
def IsFlowSol [Fintype V] [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z f : V → V → ℝ) : Prop :=
  (∀ i j : V, i < j → z i j ≤ x i) ∧ (∀ i j : V, i < j → z i j ≤ x j) ∧
  (∀ i j : V, i < j → x i + x j - 1 ≤ z i j) ∧ (∀ k j : V, k < j →
    x k + ((Fintype.card V : ℝ) - 1) * (x j - 1) ≤ netInflow G.toDigraph f k) ∧
  (∀ i : V, outflow G.toDigraph f i ≤ (∑ j with j < i, z j i) + ∑ j with i < j, z i j) ∧
  (∀ i j : V, i < j → 0 ≤ z i j) ∧ (∀ i j : V, G.toDigraph.Adj i j → 0 ≤ f i j) ∧
  (∀ i : V, x i = 0 ∨ x i = 1)
/-- Definitional unfolding of `IsFlowSol`. -/
theorem isFlowSol_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z f : V → V → ℝ) : IsFlowSol G x z f =
      ((∀ i j : V, i < j → z i j ≤ x i) ∧ (∀ i j : V, i < j → z i j ≤ x j) ∧
      (∀ i j : V, i < j → x i + x j - 1 ≤ z i j) ∧ (∀ k j : V, k < j →
        x k + ((Fintype.card V : ℝ) - 1) * (x j - 1) ≤ netInflow G.toDigraph f k) ∧
      (∀ i : V, outflow G.toDigraph f i ≤ (∑ j with j < i, z j i) + ∑ j with i < j, z i j) ∧
      (∀ i j : V, i < j → 0 ≤ z i j) ∧ (∀ i j : V, G.toDigraph.Adj i j → 0 ≤ f i j) ∧
      (∀ i : V, x i = 0 ∨ x i = 1)) := by rw [IsFlowSol]
/-- Logical characterization of `IsFlowSol`. -/
@[simp, grind =] theorem isFlowSol_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z f : V → V → ℝ) : IsFlowSol G x z f ↔
      (∀ i j : V, i < j → z i j ≤ x i) ∧ (∀ i j : V, i < j → z i j ≤ x j) ∧
      (∀ i j : V, i < j → x i + x j - 1 ≤ z i j) ∧ (∀ k j : V, k < j →
        x k + ((Fintype.card V : ℝ) - 1) * (x j - 1) ≤ netInflow G.toDigraph f k) ∧
      (∀ i : V, outflow G.toDigraph f i ≤ (∑ j with j < i, z j i) + ∑ j with i < j, z i j) ∧
      (∀ i j : V, i < j → 0 ≤ z i j) ∧ (∀ i j : V, G.toDigraph.Adj i j → 0 ≤ f i j) ∧
      (∀ i : V, x i = 0 ∨ x i = 1) := by rw [isFlowSol_def]

/-- Appendix B.1 valid inequalities `\eqref{f2:2}`, `\eqref{f2:4}`, `\eqref{f2:5}` for
`(F_{flow})`. -/
def SatisfiesFlowValidIneqs [Fintype V] [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z f : V → V → ℝ) : Prop :=
  (∀ i : V, (∑ k with k ≤ i, x k) - x i - (Fintype.card V : ℝ) * (∑ k with i < k, z i k) -
      (Fintype.card V : ℝ) * (1 - x i) ≤ outflow G.toDigraph f i) ∧
  (∀ i j : V, i < j → G.toDigraph.Adj i j → f i j + f j i ≤ ((Fintype.card V : ℝ) - 1) * z i j) ∧
  (∀ i j : V, i < j → G.toDigraph.Adj i j →
    f i j + f j i ≤ ((Fintype.card V : ℝ) - 2) * z i j + ∑ k with i < k, z i k)
/-- Definitional unfolding of `SatisfiesFlowValidIneqs`. -/
theorem satisfiesFlowValidIneqs_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z f : V → V → ℝ) : SatisfiesFlowValidIneqs G x z f =
      ((∀ i : V, (∑ k with k ≤ i, x k) - x i - (Fintype.card V : ℝ) * (∑ k with i < k, z i k) -
          (Fintype.card V : ℝ) * (1 - x i) ≤ outflow G.toDigraph f i) ∧
      (∀ i j : V, i < j → G.toDigraph.Adj i j →
        f i j + f j i ≤ ((Fintype.card V : ℝ) - 1) * z i j) ∧
      (∀ i j : V, i < j → G.toDigraph.Adj i j →
        f i j + f j i ≤ ((Fintype.card V : ℝ) - 2) * z i j + ∑ k with i < k, z i k)) := by
  rw [SatisfiesFlowValidIneqs]
/-- Logical characterization of `SatisfiesFlowValidIneqs`. -/
@[simp, grind =] theorem satisfiesFlowValidIneqs_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (x : V → ℝ) (z f : V → V → ℝ) : SatisfiesFlowValidIneqs G x z f ↔
      (∀ i : V, (∑ k with k ≤ i, x k) - x i - (Fintype.card V : ℝ) * (∑ k with i < k, z i k) -
          (Fintype.card V : ℝ) * (1 - x i) ≤ outflow G.toDigraph f i) ∧
      (∀ i j : V, i < j → G.toDigraph.Adj i j →
        f i j + f j i ≤ ((Fintype.card V : ℝ) - 1) * z i j) ∧
      (∀ i j : V, i < j → G.toDigraph.Adj i j →
        f i j + f j i ≤ ((Fintype.card V : ℝ) - 2) * z i j + ∑ k with i < k, z i k) := by
  rw [satisfiesFlowValidIneqs_def]

/-- The objective `flowObj` of any `IsFlowSol` solution equals `mgcscObj` on `clusterOf x`. -/
theorem IsFlowSol.flowObj_eq_mgcscObj [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ} {x : V → ℝ} {z f : V → V → ℝ}
    (h : IsFlowSol G x z f) : flowObj c γ x z = mgcscObj c γ (clusterOf x) := by
  obtain ⟨h1, h2, h3, -, -, hz0, -, hx⟩ := (isFlowSol_iff G x z f).1 h
  exact flowObj_eq_mgcscObj_of_clique c γ hx hz0 h1 h2 h3
/-- Soundness of repaired `(F_{flow})`: nonempty `IsFlowSol` implies connected `clusterOf x`. -/
theorem IsFlowSol.connected [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {x : V → ℝ} {z f : V → V → ℝ} (h : IsFlowSol G x z f) (hne : (clusterOf x).Nonempty) :
    (G.induce (clusterOf x : Set V)).Connected := by
  obtain ⟨h1, h2, h3, hf21, hf23, hz0, hf0, hx⟩ := (isFlowSol_iff G x z f).1 h
  refine connected_of_clique_flow hx hz0 h1 h2 h3 hf23 hf0 hne fun k hk hkr ↦ ?_
  have hk1 : x k = 1 := (mem_clusterOf_iff x k).1 hk
  have hr1 : x ((clusterOf x).max' hne) = 1 :=
    (mem_clusterOf_iff x ((clusterOf x).max' hne)).1 (Finset.max'_mem _ hne)
  have hineq := hf21 k ((clusterOf x).max' hne) hkr; rw [hk1, hr1] at hineq; linarith
/-- Soundness specialized to `clusterIndicator S` for nonempty `S`. -/
theorem IsFlowSol.connected_induce [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {S : Finset V} (hSne : S.Nonempty) {z f : V → V → ℝ}
    (h : IsFlowSol G (clusterIndicator S) z f) : (G.induce (S : Set V)).Connected := by
  have hconn := h.connected (by rw [clusterOf_clusterIndicator]; exact hSne)
  rwa [clusterOf_clusterIndicator] at hconn

/-- Completeness witness: connected `S` admits BFS tree flow satisfying `IsFlowSol` and valid
inequalities. -/
theorem bfsTreeFlow_isFlowSol_and_validIneqs [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {S : Finset V} (hS : (G.induce (S : Set V)).Connected) :
    ∃ z f, IsFlowSol G (clusterIndicator S) z f ∧
      SatisfiesFlowValidIneqs G (clusterIndicator S) z f := by
  let _ := Classical.decEq V
  have hSne : S.Nonempty := by obtain ⟨⟨v, hv⟩⟩ := hS.nonempty; exact ⟨v, hv⟩
  set r := S.max' hSne; have hr : r ∈ S := Finset.max'_mem S hSne
  let x : V → ℝ := clusterIndicator S; let z : V → V → ℝ := fun i j ↦ x i * x j
  let f := bfsTreeFlow G S hS hr; have hx := clusterIndicator_zero_or_one S
  obtain ⟨hf1, hf2, hf3, hz0⟩ := clique_lin_of_indicator S
  have hzero : ∀ {i j : V}, (i ∉ S ∨ j ∉ S) → z i j = 0 ∧ f i j = 0 ∧ f j i = 0 := by
    rintro i j (hi | hj)
    · exact ⟨by simp [z, x, hi], bfsTreeFlow_eq_zero_of_notMem_left hS hr hi j,
        bfsTreeFlow_eq_zero_of_notMem_right hS hr j hi⟩
    · exact ⟨by simp [z, x, hj], bfsTreeFlow_eq_zero_of_notMem_right hS hr i hj,
        bfsTreeFlow_eq_zero_of_notMem_left hS hr hj i⟩
  refine ⟨z, f, (isFlowSol_iff G x z f).2 ⟨hf1, hf2, hf3, ?_, ?_, hz0, ?_, hx⟩,
    (satisfiesFlowValidIneqs_iff G x z f).2 ⟨?_, ?_, ?_⟩⟩
  · intro k j hkj
    have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.one_lt_card_iff.2 ⟨k, j, Finset.mem_univ k, Finset.mem_univ j, hkj.ne⟩
    have hxj : ((Fintype.card V : ℝ) - 1) * (x j - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by rcases hx j with h | h <;> linarith)
    by_cases hkS : k ∈ S
    · by_cases hkr : k = r
      · subst hkr; have hjS : j ∉ S := fun hj ↦ not_lt_of_ge (Finset.le_max' S j hj) hkj
        have hlt : S ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.2 fun h ↦ hjS (h ▸ Finset.mem_univ j)
        have hc : (S.card : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Finset.card_lt_card hlt
        rw [show x r = 1 from clusterIndicator_of_mem hr,
          show x j = 0 from clusterIndicator_of_notMem hjS]
        have hnet := bfsTreeFlow_netInflow_root hS hr; dsimp only [f]; rw [hnet]; linarith
      · have := bfsTreeFlow_netInflow_eq_one hS hr hkS hkr
        have hxk : x k = 1 := clusterIndicator_of_mem hkS; dsimp only [f]; linarith
    · have := bfsTreeFlow_netInflow_eq_zero_of_notMem hS hr hkS
      have hxk : x k = 0 := clusterIndicator_of_notMem hkS; dsimp only [f]; linarith
  · intro i; have hsum := sum_z_deg_eq_of_clique hx hz0 hf1 hf2 hf3 i
    rw [show clusterOf x = S from clusterOf_clusterIndicator S] at hsum; rw [hsum]
    split_ifs with hiS
    exacts [bfsTreeFlow_outflow_le_card_sub_one hS hr hiS,
      (bfsTreeFlow_outflow_eq_zero_of_notMem hS hr hiS).le]
  · exact fun u v _ ↦ bfsTreeFlow_nonneg hS hr u v
  · intro i
    have hsum_le : (∑ k : V with k ≤ i, x k) - x i ≤ (Fintype.card V : ℝ) - 1 := by
      let s : Finset V := Finset.univ.filter fun k : V ↦ k ≤ i
      have his : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ i, le_rfl⟩
      change (∑ k ∈ s, x k) - x i ≤ (Fintype.card V : ℝ) - 1
      rw [← Finset.sum_erase_eq_sub his]
      have hle : ∑ k ∈ s.erase i, x k ≤ ((s.erase i).card : ℝ) := by
        simpa using Finset.sum_le_card_nsmul (s.erase i) x 1 fun k _ ↦ by
          rcases hx k with h | h <;> linarith
      have hlt : s.erase i ⊂ Finset.univ := Finset.ssubset_univ_iff.2 fun h ↦
        (Finset.notMem_erase i s) (h.symm ▸ Finset.mem_univ i)
      have hc : ((s.erase i).card : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Finset.card_lt_card hlt
      linarith
    have hV0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hz_sum0 : 0 ≤ ∑ k : V with i < k, z i k :=
      Finset.sum_nonneg fun k hk ↦ hz0 i k (Finset.mem_filter.1 hk).2
    by_cases hiS : i ∈ S
    · by_cases hir : i = r
      · subst hir
        have hz0r : ∑ k : V with r < k, z r k = 0 := Finset.sum_eq_zero fun k hk ↦
          (hzero (Or.inr fun h ↦ not_lt_of_ge (Finset.le_max' S k h)
            (Finset.mem_filter.1 hk).2)).1
        have hall : ∑ k : V with k ≤ r, x k = (S.card : ℝ) := by
          rw [← sum_clusterIndicator S, ← Finset.sum_subset (Finset.subset_univ _)]
          exact fun k _ hn ↦ clusterIndicator_of_notMem fun hk ↦
            hn (Finset.mem_filter.2 ⟨Finset.mem_univ k, Finset.le_max' S k hk⟩)
        dsimp only [f]; rw [show x r = 1 from clusterIndicator_of_mem hr, hz0r, hall,
          bfsTreeFlow_outflow_root hS hr]; linarith
      · have hir_lt : i < r := lt_of_le_of_ne (Finset.le_max' S i hiS) hir
        have h1_le : 1 ≤ ∑ k : V with i < k, z i k := by
          have hzr : z i r = 1 := by simp [z, x, hiS, hr]
          calc (1 : ℝ) = z i r := hzr.symm
            _ ≤ _ := Finset.single_le_sum (fun k hk ↦ hz0 i k (Finset.mem_filter.1 hk).2)
                (Finset.mem_filter.2 ⟨Finset.mem_univ r, hir_lt⟩)
        have hmul : (Fintype.card V : ℝ) * 1 ≤ (Fintype.card V : ℝ) * ∑ k : V with i < k, z i k :=
          mul_le_mul_of_nonneg_left h1_le hV0
        have hout0 : 0 ≤ outflow G.toDigraph f i :=
          outflow_nonneg fun w _ ↦ bfsTreeFlow_nonneg hS hr i w
        rw [show x i = 1 from clusterIndicator_of_mem hiS] at hsum_le ⊢
        rw [sub_self, mul_zero]; linarith
    · have hmul : 0 ≤ (Fintype.card V : ℝ) * ∑ k : V with i < k, z i k := mul_nonneg hV0 hz_sum0
      have hout0 := bfsTreeFlow_outflow_eq_zero_of_notMem hS hr hiS
      rw [show x i = 0 from clusterIndicator_of_notMem hiS] at hsum_le ⊢; dsimp only [f]; linarith
  · intro i j _ _
    by_cases hijS : i ∈ S ∧ j ∈ S
    · have hzij : z i j = 1 := by simp [z, x, hijS.1, hijS.2]
      rw [hzij, mul_one]; exact bfsTreeFlow_add_symm_le_card_univ hS hr i j
    · obtain ⟨hz_eq, hf1_eq, hf2_eq⟩ := hzero (not_and_or.1 hijS)
      rw [hz_eq, hf1_eq, hf2_eq, mul_zero, add_zero]
  · intro i j hij _
    by_cases hijS : i ∈ S ∧ j ∈ S
    · have hzij : z i j = 1 := by simp [z, x, hijS.1, hijS.2]
      have hle : z i j ≤ ∑ k : V with i < k, z i k := Finset.single_le_sum
        (fun k hk ↦ hz0 i k (Finset.mem_filter.1 hk).2)
        (Finset.mem_filter.2 ⟨Finset.mem_univ j, hij⟩)
      have hcard := bfsTreeFlow_add_symm_le_card_univ hS hr i j; rw [hzij] at hle ⊢; linarith
    · obtain ⟨hz_eq, hf1_eq, hf2_eq⟩ := hzero (not_and_or.1 hijS)
      simp only [hz_eq, hf1_eq, hf2_eq, mul_zero, zero_add, add_zero]
      exact Finset.sum_nonneg fun k hk ↦ hz0 i k (Finset.mem_filter.1 hk).2

/-- Exact equivalence of repaired `(F_{flow})` for nonempty vertex subsets `S`. -/
theorem connected_induce_iff_exists_isFlowSol [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {S : Finset V} (hSne : S.Nonempty) :
    (G.induce (S : Set V)).Connected ↔ ∃ z f, IsFlowSol G (clusterIndicator S) z f :=
  ⟨fun hS ↦ let ⟨z, f, hsol, _⟩ := bfsTreeFlow_isFlowSol_and_validIneqs hS; ⟨z, f, hsol⟩,
   fun ⟨_, _, hsol⟩ ↦ hsol.connected_induce hSne⟩
/-- Exact equivalence of repaired `(F_{flow})` with Appendix B.1 valid inequalities for nonempty
`S`. -/
theorem connected_induce_iff_exists_isFlowSol_and_validIneqs [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) {S : Finset V} (hSne : S.Nonempty) :
    (G.induce (S : Set V)).Connected ↔
      ∃ z f, IsFlowSol G (clusterIndicator S) z f ∧
        SatisfiesFlowValidIneqs G (clusterIndicator S) z f :=
  ⟨bfsTreeFlow_isFlowSol_and_validIneqs, fun ⟨_, _, hsol, _⟩ ↦ hsol.connected_induce hSne⟩

/-- A nonempty feasible `(F_{flow})` solution yields an optimal `MGCSC` cluster iff it minimizes
`flowObj` among all nonempty feasible `(F_{flow})` solutions. -/
theorem isMGCSCOptimal_clusterOf_iff [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ} {x : V → ℝ} {z f : V → V → ℝ}
    (h : IsFlowSol G x z f) (hne : (clusterOf x).Nonempty) :
    IsMGCSCOptimal G c γ (clusterOf x) ↔
      ∀ x' z' f', IsFlowSol G x' z' f' → (clusterOf x').Nonempty →
        flowObj c γ x z ≤ flowObj c γ x' z' := by
  rw [isMGCSCOptimal_iff]; constructor
  · intro ⟨_, hm⟩ x' z' f' h' hn'; rw [h.flowObj_eq_mgcscObj, h'.flowObj_eq_mgcscObj]
    exact hm _ (h'.connected hn')
  · intro hm; refine ⟨h.connected hne, fun T hT ↦ ?_⟩
    obtain ⟨v, hv⟩ := hT.nonempty; obtain ⟨z', f', h', -⟩ := bfsTreeFlow_isFlowSol_and_validIneqs hT
    have hle := hm _ z' f' h' (by rw [clusterOf_clusterIndicator]; exact ⟨v, hv⟩)
    rwa [h.flowObj_eq_mgcscObj, h'.flowObj_eq_mgcscObj, clusterOf_clusterIndicator] at hle

/-- Equivalence between `MGCSC` optimality of `S` and minimizing `flowObj` over nonempty `IsFlowSol`
solutions. -/
theorem isMGCSCOptimal_iff_isFlowSol [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (c : V → V → ℝ) (γ : V → ℝ) (S : Finset V) :
    IsMGCSCOptimal G c γ S ↔ S.Nonempty ∧ ∃ z f, IsFlowSol G (clusterIndicator S) z f ∧
      ∀ x' z' f', IsFlowSol G x' z' f' → (clusterOf x').Nonempty →
        flowObj c γ (clusterIndicator S) z ≤ flowObj c γ x' z' := by
  constructor
  · intro hS; obtain ⟨v, hv⟩ := ((isMGCSCOptimal_iff _ _ _ _).1 hS).1.nonempty
    obtain ⟨z, f, hz, -⟩ := bfsTreeFlow_isFlowSol_and_validIneqs
      ((isMGCSCOptimal_iff _ _ _ _).1 hS).1
    have hS' : IsMGCSCOptimal G c γ (clusterOf (clusterIndicator S)) := by
      rwa [clusterOf_clusterIndicator]
    exact ⟨⟨v, hv⟩, z, f, hz, (isMGCSCOptimal_clusterOf_iff hz
      (by rw [clusterOf_clusterIndicator]; exact ⟨v, hv⟩)).1 hS'⟩
  · rintro ⟨hSne, z, f, hz, hm⟩
    have hS' := (isMGCSCOptimal_clusterOf_iff hz
      (by rw [clusterOf_clusterIndicator]; exact hSne)).2 hm
    rwa [clusterOf_clusterIndicator] at hS'

/-- Unconstrained pricing query equivalence for repaired `(F_{flow})` (Section 3): a feasible
`(F_{flow})` solution with `flowObj c γ x z < 0` exists iff some connected cluster in
`connectedClusters G` has strictly negative `mgcscObj` (since `clusterOf x = ∅` gives `0`). -/
theorem exists_isFlowSol_flowObj_neg_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (c : V → V → ℝ) (γ : V → ℝ) :
    (∃ x z f, IsFlowSol G x z f ∧ flowObj c γ x z < 0) ↔
      ∃ S ∈ connectedClusters G, mgcscObj c γ S < 0 := by
  constructor
  · rintro ⟨x, z, f, h, hneg⟩
    rw [h.flowObj_eq_mgcscObj] at hneg
    have hne : (clusterOf x).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro heq; rw [heq, mgcscObj_empty] at hneg; exact lt_irrefl 0 hneg
    exact ⟨clusterOf x, (mem_connectedClusters_iff G _).2 (h.connected hne), hneg⟩
  · rintro ⟨S, hS, hneg⟩
    obtain ⟨z, f, hsol, -⟩ := bfsTreeFlow_isFlowSol_and_validIneqs
      ((mem_connectedClusters_iff G S).1 hS)
    refine ⟨clusterIndicator S, z, f, hsol, ?_⟩
    rwa [hsol.flowObj_eq_mgcscObj, clusterOf_clusterIndicator]

end RepairedFlowFormulation

section AuxFlowFormulation
variable {V : Type*}

/-- Digraph `G_D = (V ∪ {0}, A)` on `Option V` with `none` as auxiliary node `0`. -/
def auxDigraph (G : SimpleGraph V) : Digraph (Option V) where
  Adj u v := match u, v with
    | none, some _ => True | some a, some b => G.toDigraph.Adj a b | _, none => False
/-- Definitional unfolding of `auxDigraph`. -/
theorem auxDigraph_def (G : SimpleGraph V) :
    auxDigraph G = ⟨fun u v ↦ match u, v with
      | none, some _ => True | some a, some b => G.toDigraph.Adj a b | _, none => False⟩ := by
  ext u v; rcases u with _ | a <;> rcases v with _ | b <;> rw [auxDigraph]
/-- Auxiliary source `none` has an arc to every `some v`. -/
@[simp, grind =] theorem auxDigraph_adj_none_some (G : SimpleGraph V) (v : V) :
    (auxDigraph G).Adj none (some v) ↔ True := by rw [auxDigraph]
/-- Arcs between `some u` and `some v` in `auxDigraph G` coincide with `G.toDigraph.Adj u v`. -/
@[simp, grind =] theorem auxDigraph_adj_some_some (G : SimpleGraph V) (u v : V) :
    (auxDigraph G).Adj (some u) (some v) ↔ G.toDigraph.Adj u v := by rw [auxDigraph]
/-- No arc in `auxDigraph G` enters the auxiliary source `none`. -/
@[simp, grind =] theorem auxDigraph_adj_none (G : SimpleGraph V) (u : Option V) :
    (auxDigraph G).Adj u none ↔ False := by cases u <;> rw [auxDigraph]

/-- Total outflow from auxiliary node `0` (`none`) in `auxDigraph G` is `∑ i : V, f 0 i`. -/
theorem outflow_auxDigraph_none [Fintype V] (G : SimpleGraph V) (f : Option V → Option V → ℝ) :
    outflow (auxDigraph G) f none = ∑ i : V, f none (some i) := by
  classical
  rw [outflow_eq_sum_ite, Fintype.sum_option]; simp
/-- Net inflow at `some i` in `auxDigraph G` equals `f 0 i` plus its net inflow in `G.toDigraph`. -/
theorem netInflow_auxDigraph_some [Finite V] (G : SimpleGraph V) (f : Option V → Option V → ℝ)
    (i : V) :
    netInflow (auxDigraph G) f (some i) =
      f none (some i) + netInflow G.toDigraph (fun a b ↦ f (some a) (some b)) i := by
  let _ := Fintype.ofFinite V
  classical
  rw [netInflow_def, inflow_eq_sum_ite, outflow_eq_sum_ite, Fintype.sum_option, Fintype.sum_option]
  simp [netInflow_def, inflow_eq_sum_ite, outflow_eq_sum_ite]; ring

/-- Appendix A.1 `(F^0_{flow})` predicate on `Option V` (`\eqref{f1:1}`–`\eqref{f1:3}`,
`\eqref{f1:4}`, `\eqref{f1:6}`–`\eqref{f1:11}`, `\eqref{z_dom}`, `\eqref{f_dom}`, `\eqref{x_dom}`).
-/
def IsAuxFlowSol [Fintype V] [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z : V → V → ℝ) (z0 : V → ℝ) (f : Option V → Option V → ℝ) : Prop :=
  (∀ i j : V, i < j → z i j ≤ x i) ∧ (∀ i j : V, i < j → z i j ≤ x j) ∧
  (∀ i j : V, i < j → x i + x j - 1 ≤ z i j) ∧ (∀ i j : V, i < j → G.toDigraph.Adj i j →
    f (some i) (some j) + f (some j) (some i) ≤ ((Fintype.card V : ℝ) - 1) * z i j) ∧
  (outflow (auxDigraph G) f none = ∑ i : V, x i) ∧
  (∀ i : V, netInflow (auxDigraph G) f (some i) = x i) ∧ (∀ i : V, z0 i ≤ x i) ∧
  (∀ i : V, f none (some i) ≤ (Fintype.card V : ℝ) * z0 i) ∧ (∑ i : V, z0 i ≤ 1) ∧
  (∀ i : V, z0 i = 0 ∨ z0 i = 1) ∧ (∀ i j : V, i < j → 0 ≤ z i j) ∧
  (∀ u v : Option V, (auxDigraph G).Adj u v → 0 ≤ f u v) ∧ (∀ i : V, x i = 0 ∨ x i = 1)
/-- Definitional unfolding of `IsAuxFlowSol`. -/
theorem isAuxFlowSol_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) (x : V → ℝ)
    (z : V → V → ℝ) (z0 : V → ℝ) (f : Option V → Option V → ℝ) : IsAuxFlowSol G x z z0 f =
      ((∀ i j : V, i < j → z i j ≤ x i) ∧ (∀ i j : V, i < j → z i j ≤ x j) ∧
      (∀ i j : V, i < j → x i + x j - 1 ≤ z i j) ∧ (∀ i j : V, i < j → G.toDigraph.Adj i j →
        f (some i) (some j) + f (some j) (some i) ≤ ((Fintype.card V : ℝ) - 1) * z i j) ∧
      (outflow (auxDigraph G) f none = ∑ i : V, x i) ∧
      (∀ i : V, netInflow (auxDigraph G) f (some i) = x i) ∧ (∀ i : V, z0 i ≤ x i) ∧
      (∀ i : V, f none (some i) ≤ (Fintype.card V : ℝ) * z0 i) ∧ (∑ i : V, z0 i ≤ 1) ∧
      (∀ i : V, z0 i = 0 ∨ z0 i = 1) ∧ (∀ i j : V, i < j → 0 ≤ z i j) ∧
      (∀ u v : Option V, (auxDigraph G).Adj u v → 0 ≤ f u v) ∧ (∀ i : V, x i = 0 ∨ x i = 1)) := by
  rw [IsAuxFlowSol]
/-- Logical characterization of `IsAuxFlowSol`. -/
@[simp, grind =] theorem isAuxFlowSol_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (x : V → ℝ) (z : V → V → ℝ) (z0 : V → ℝ) (f : Option V → Option V → ℝ) :
    IsAuxFlowSol G x z z0 f ↔
      (∀ i j : V, i < j → z i j ≤ x i) ∧ (∀ i j : V, i < j → z i j ≤ x j) ∧
      (∀ i j : V, i < j → x i + x j - 1 ≤ z i j) ∧ (∀ i j : V, i < j → G.toDigraph.Adj i j →
        f (some i) (some j) + f (some j) (some i) ≤ ((Fintype.card V : ℝ) - 1) * z i j) ∧
      (outflow (auxDigraph G) f none = ∑ i : V, x i) ∧
      (∀ i : V, netInflow (auxDigraph G) f (some i) = x i) ∧ (∀ i : V, z0 i ≤ x i) ∧
      (∀ i : V, f none (some i) ≤ (Fintype.card V : ℝ) * z0 i) ∧ (∑ i : V, z0 i ≤ 1) ∧
      (∀ i : V, z0 i = 0 ∨ z0 i = 1) ∧ (∀ i j : V, i < j → 0 ≤ z i j) ∧
      (∀ u v : Option V, (auxDigraph G).Adj u v → 0 ≤ f u v) ∧ (∀ i : V, x i = 0 ∨ x i = 1) := by
  rw [isAuxFlowSol_def]

/-- Nonnegativity `0 ≤ f_{0i}` extracted from `(auxDigraph G).Adj none (some i)`. -/
theorem IsAuxFlowSol.f0_nonneg [Fintype V] [LinearOrder V] {G : SimpleGraph V} {x : V → ℝ}
    {z : V → V → ℝ} {z0 : V → ℝ} {f : Option V → Option V → ℝ}
    (h : IsAuxFlowSol G x z z0 f) (i : V) : 0 ≤ f none (some i) :=
  ((isAuxFlowSol_iff G x z z0 f).1 h).2.2.2.2.2.2.2.2.2.2.2.1 none (some i)
    ((auxDigraph_adj_none_some G i).2 trivial)
/-- The objective `flowObj` of any `IsAuxFlowSol` solution equals `mgcscObj` on `clusterOf x`. -/
theorem IsAuxFlowSol.flowObj_eq_mgcscObj [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ} {x : V → ℝ} {z : V → V → ℝ} {z0 : V → ℝ}
    {f : Option V → Option V → ℝ} (h : IsAuxFlowSol G x z z0 f) :
    flowObj c γ x z = mgcscObj c γ (clusterOf x) := by
  obtain ⟨h1, h2, h3, -, -, -, -, -, -, -, hz0, -, hx⟩ := (isAuxFlowSol_iff G x z z0 f).1 h
  exact flowObj_eq_mgcscObj_of_clique c γ hx hz0 h1 h2 h3

/-- Soundness of `(F^0_{flow})`: nonempty `IsAuxFlowSol` implies connected `clusterOf x`. -/
theorem IsAuxFlowSol.connected [Fintype V] [LinearOrder V] {G : SimpleGraph V} {x : V → ℝ}
    {z : V → V → ℝ} {z0 : V → ℝ} {f : Option V → Option V → ℝ}
    (h : IsAuxFlowSol G x z z0 f) (hne : (clusterOf x).Nonempty) :
    (G.induce (clusterOf x : Set V)).Connected := by
  obtain ⟨h1, h2, h3, hf14, hf16, hf17, hf18, hf19, hf110, hz0_bin, hz0, hf0, hx⟩ :=
    (isAuxFlowSol_iff G x z z0 f).1 h
  have hf0_pos : 0 < ∑ i : V, f none (some i) := by
    have hsum_x : (0 : ℝ) < ∑ i : V, x i := by
      rw [← clusterIndicator_clusterOf hx, sum_clusterIndicator]
      exact_mod_cast Finset.card_pos.2 hne
    rwa [← outflow_auxDigraph_none G f, hf16]
  have ⟨r, hr_pos⟩ : ∃ r : V, 0 < f none (some r) := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hnone i]
  have hz0_nn : ∀ i, 0 ≤ z0 i := fun i ↦ by rcases hz0_bin i with h0 | h1 <;> linarith
  have hz0_r : z0 r = 1 := by
    have hle := hf19 r
    rcases hz0_bin r with h0 | h1; exacts [by rw [h0, mul_zero] at hle; linarith, h1]
  have hr_mem : r ∈ clusterOf x := by
    have hle := hf18 r; rw [hz0_r] at hle
    exact (mem_clusterOf_iff x r).2 ((hx r).resolve_left fun h0 ↦ by linarith)
  have hf0_other : ∀ k : V, k ≠ r → f none (some k) = 0 := fun k hkr ↦ by
    have hsum2 : z0 r + z0 k ≤ ∑ i : V, z0 i := by
      rw [← Finset.sum_pair hkr.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hz0_nn i
    have hz0_k : z0 k = 0 := by linarith [hz0_nn k]
    have hle := hf19 k; rw [hz0_k, mul_zero] at hle; exact le_antisymm hle (h.f0_nonneg k)
  refine connected_induce_of_pos_netInflow hr_mem
    (fun u v huv ↦ hf0 (some u) (some v) ((auxDigraph_adj_some_some G u v).2 huv))
    (fun u hu v huv ↦ ?_) (fun k hk hkr ↦ ?_)
  · have hne_uv : u ≠ v := (G.loopless.irrefl u <| · ▸ (SimpleGraph.toDigraph_adj G u v).1 huv)
    have hxu : x u = 0 := (hx u).resolve_right fun h1' ↦ hu ((mem_clusterOf_iff x u).2 h1')
    have hvu : G.toDigraph.Adj v u :=
      (SimpleGraph.toDigraph_adj G v u).2 ((SimpleGraph.toDigraph_adj G u v).1 huv).symm
    have hfa := hf0 (some u) (some v) ((auxDigraph_adj_some_some G u v).2 huv)
    have hfb := hf0 (some v) (some u) ((auxDigraph_adj_some_some G v u).2 hvu)
    rcases lt_or_gt_of_ne hne_uv with hlt | hgt
    · have hz_eq : z u v = 0 := le_antisymm (by linarith [h1 u v hlt]) (hz0 u v hlt)
      have hbd := hf14 u v hlt huv; rw [hz_eq, mul_zero] at hbd; linarith
    · have hz_eq : z v u = 0 := le_antisymm (by linarith [h2 v u hgt]) (hz0 v u hgt)
      have hbd := hf14 v u hgt hvu; rw [hz_eq, mul_zero] at hbd; linarith
  · have hnet := hf17 k
    rw [netInflow_auxDigraph_some, hf0_other k hkr, zero_add, (mem_clusterOf_iff x k).1 hk] at hnet
    linarith

/-- Soundness of `(F^0_{flow})` specialized to `clusterIndicator S` for nonempty `S`. -/
theorem IsAuxFlowSol.connected_induce [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {S : Finset V} (hSne : S.Nonempty) {z : V → V → ℝ} {z0 : V → ℝ}
    {f : Option V → Option V → ℝ} (h : IsAuxFlowSol G (clusterIndicator S) z z0 f) :
    (G.induce (S : Set V)).Connected := by
  have hconn := h.connected (by rw [clusterOf_clusterIndicator]; exact hSne)
  rwa [clusterOf_clusterIndicator] at hconn

/-- Completeness witness for `(F^0_{flow})`: connected `S` admits a feasible `(z, z0, f)`. -/
theorem bfsTreeFlow_isAuxFlowSol [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {S : Finset V} (hS : (G.induce (S : Set V)).Connected) :
    ∃ z z0 f, IsAuxFlowSol G (clusterIndicator S) z z0 f := by
  let _ := Classical.decEq V
  have hSne : S.Nonempty := by obtain ⟨⟨v, hv⟩⟩ := hS.nonempty; exact ⟨v, hv⟩
  set r := S.max' hSne; have hr : r ∈ S := Finset.max'_mem S hSne
  let x : V → ℝ := clusterIndicator S; let z : V → V → ℝ := fun i j ↦ x i * x j
  let z0 : V → ℝ := clusterIndicator ({r} : Finset V)
  let f : Option V → Option V → ℝ := fun u v ↦ match u, v with
    | none, some j => if j = r then (S.card : ℝ) else 0
    | some a, some b => bfsTreeFlow G S hS hr a b | _, none => 0
  have hx := clusterIndicator_zero_or_one S
  obtain ⟨hf1, hf2, hf3, hz0_nn⟩ := clique_lin_of_indicator S
  refine ⟨z, z0, f, (isAuxFlowSol_iff G x z z0 f).2 ⟨hf1, hf2, hf3, ?_, ?_, ?_, ?_, ?_, ?_,
    clusterIndicator_zero_or_one {r}, hz0_nn, ?_, hx⟩⟩
  · intro i j _ _
    by_cases hij : i ∈ S ∧ j ∈ S
    · have hzij : z i j = 1 := by simp [z, x, hij.1, hij.2]
      rw [hzij, mul_one]; exact bfsTreeFlow_add_symm_le_card_univ hS hr i j
    · rcases not_and_or.1 hij with hi | hj
      · have hzij : z i j = 0 := by simp [z, x, hi]
        rw [hzij, mul_zero]; simp only [f, bfsTreeFlow_eq_zero_of_notMem_left hS hr hi j,
          bfsTreeFlow_eq_zero_of_notMem_right hS hr j hi, add_zero]; rfl
      · have hzij : z i j = 0 := by simp [z, x, hj]
        rw [hzij, mul_zero]; simp only [f, bfsTreeFlow_eq_zero_of_notMem_right hS hr i hj,
          bfsTreeFlow_eq_zero_of_notMem_left hS hr hj i, add_zero]; rfl
  · rw [outflow_auxDigraph_none, sum_clusterIndicator]; simp [f]
  · intro i; rw [netInflow_auxDigraph_some]
    by_cases hiS : i ∈ S
    · by_cases hir : i = r
      · subst hir; simp only [f, ↓reduceIte, show x r = 1 from clusterIndicator_of_mem hr]
        rw [bfsTreeFlow_netInflow_root hS hr]; ring
      · simp only [f, hir, ↓reduceIte, show x i = 1 from clusterIndicator_of_mem hiS]
        rw [bfsTreeFlow_netInflow_eq_one hS hr hiS hir, zero_add]
    · have hir : i ≠ r := fun h ↦ hiS (h ▸ hr)
      simp only [f, hir, ↓reduceIte, show x i = 0 from clusterIndicator_of_notMem hiS]
      rw [bfsTreeFlow_netInflow_eq_zero_of_notMem hS hr hiS, add_zero]
  · intro i; by_cases hir : i = r
    · subst hir; simp [z0, x, hr]
    · simp only [z0, clusterIndicator_of_notMem (by simp [hir] : i ∉ ({r} : Finset V))]
      rcases hx i with h | h <;> linarith
  · intro i; by_cases hir : i = r
    · subst hir
      have hc : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ S
      simpa [f, z0] using hc
    · simp [f, z0, hir]
  · rw [sum_clusterIndicator {r}]; norm_num
  · rintro (_ | u) (_ | v) hadj
    · simp at hadj
    · simp only [f]; split_ifs <;> positivity
    · simp at hadj
    · exact bfsTreeFlow_nonneg hS hr u v

/-- Exact equivalence of Appendix A.1 `(F^0_{flow})` for nonempty vertex subsets `S`. -/
theorem connected_induce_iff_exists_isAuxFlowSol [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {S : Finset V} (hSne : S.Nonempty) :
    (G.induce (S : Set V)).Connected ↔ ∃ z z0 f, IsAuxFlowSol G (clusterIndicator S) z z0 f :=
  ⟨bfsTreeFlow_isAuxFlowSol, fun ⟨_, _, _, hsol⟩ ↦ hsol.connected_induce hSne⟩

/-- A nonempty feasible `(F^0_{flow})` solution yields an optimal `MGCSC` cluster iff it minimizes
`flowObj` among all nonempty feasible `(F^0_{flow})` solutions. -/
theorem isMGCSCOptimal_clusterOf_aux_iff [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {c : V → V → ℝ} {γ : V → ℝ} {x : V → ℝ} {z : V → V → ℝ} {z0 : V → ℝ}
    {f : Option V → Option V → ℝ} (h : IsAuxFlowSol G x z z0 f) (hne : (clusterOf x).Nonempty) :
    IsMGCSCOptimal G c γ (clusterOf x) ↔
      ∀ x' z' z0' f', IsAuxFlowSol G x' z' z0' f' → (clusterOf x').Nonempty →
        flowObj c γ x z ≤ flowObj c γ x' z' := by
  rw [isMGCSCOptimal_iff]; constructor
  · intro ⟨_, hm⟩ x' z' z0' f' h' hn'; rw [h.flowObj_eq_mgcscObj, h'.flowObj_eq_mgcscObj]
    exact hm _ (h'.connected hn')
  · intro hm; refine ⟨h.connected hne, fun T hT ↦ ?_⟩
    obtain ⟨v, hv⟩ := hT.nonempty; obtain ⟨z', z0', f', h'⟩ := bfsTreeFlow_isAuxFlowSol hT
    have hle := hm _ z' z0' f' h' (by rw [clusterOf_clusterIndicator]; exact ⟨v, hv⟩)
    rwa [h.flowObj_eq_mgcscObj, h'.flowObj_eq_mgcscObj, clusterOf_clusterIndicator] at hle

/-- Equivalence between `MGCSC` optimality of `S` and minimizing `flowObj` over nonempty
`IsAuxFlowSol` solutions. -/
theorem isMGCSCOptimal_iff_isAuxFlowSol [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (c : V → V → ℝ) (γ : V → ℝ) (S : Finset V) :
    IsMGCSCOptimal G c γ S ↔ S.Nonempty ∧ ∃ z z0 f, IsAuxFlowSol G (clusterIndicator S) z z0 f ∧
      ∀ x' z' z0' f', IsAuxFlowSol G x' z' z0' f' → (clusterOf x').Nonempty →
        flowObj c γ (clusterIndicator S) z ≤ flowObj c γ x' z' := by
  constructor
  · intro hS; obtain ⟨v, hv⟩ := ((isMGCSCOptimal_iff _ _ _ _).1 hS).1.nonempty
    obtain ⟨z, z0, f, hz⟩ := bfsTreeFlow_isAuxFlowSol ((isMGCSCOptimal_iff _ _ _ _).1 hS).1
    have hS' : IsMGCSCOptimal G c γ (clusterOf (clusterIndicator S)) := by
      rwa [clusterOf_clusterIndicator]
    exact ⟨⟨v, hv⟩, z, z0, f, hz, (isMGCSCOptimal_clusterOf_aux_iff hz
      (by rw [clusterOf_clusterIndicator]; exact ⟨v, hv⟩)).1 hS'⟩
  · rintro ⟨hSne, z, z0, f, hz, hm⟩
    have hS' := (isMGCSCOptimal_clusterOf_aux_iff hz
      (by rw [clusterOf_clusterIndicator]; exact hSne)).2 hm
    rwa [clusterOf_clusterIndicator] at hS'

/-- Unconstrained pricing query equivalence for Appendix A.1 `(F^0_{flow})`: a feasible
`(F^0_{flow})` solution with `flowObj c γ x z < 0` exists iff some connected cluster in
`connectedClusters G` has strictly negative `mgcscObj`. -/
theorem exists_isAuxFlowSol_flowObj_neg_iff [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (c : V → V → ℝ) (γ : V → ℝ) :
    (∃ x z z0 f, IsAuxFlowSol G x z z0 f ∧ flowObj c γ x z < 0) ↔
      ∃ S ∈ connectedClusters G, mgcscObj c γ S < 0 := by
  constructor
  · rintro ⟨x, z, z0, f, h, hneg⟩
    rw [h.flowObj_eq_mgcscObj] at hneg
    have hne : (clusterOf x).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro heq; rw [heq, mgcscObj_empty] at hneg; exact lt_irrefl 0 hneg
    exact ⟨clusterOf x, (mem_connectedClusters_iff G _).2 (h.connected hne), hneg⟩
  · rintro ⟨S, hS, hneg⟩
    obtain ⟨z, z0, f, hsol⟩ := bfsTreeFlow_isAuxFlowSol
      ((mem_connectedClusters_iff G S).1 hS)
    refine ⟨clusterIndicator S, z, z0, f, hsol, ?_⟩
    rwa [hsol.flowObj_eq_mgcscObj, clusterOf_clusterIndicator]

end AuxFlowFormulation

end Papers.arxiv_2104_05454
