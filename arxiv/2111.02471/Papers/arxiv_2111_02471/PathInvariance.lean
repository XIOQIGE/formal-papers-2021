module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02471.CollapseReduction

import Mathlib.Data.Set.Finite.List
import Papers.arxiv_2111_02471.ChineseRemainder

/-!
# Invariance of Path-GCD Least Common Multiples under Graph Collapsing

Formalizes the edge-weight GCD `walkWeightGcd` of a multigraph walk and the least common multiple
`lcmGcdPaths` of `walkWeightGcd` over all simple paths between two vertices, and proves that
`lcmGcdPaths` is invariant under star-clique replacement, parallel-edge collapse, and iterated
vertex collapse (Section 5 of Lauren L. Rose and Jeff Suzuki, *Generalized Integer Splines on
Arbitrary Graphs*, `arXiv:2111.02471`, `journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.walkWeightGcd`, `Papers.arxiv_2111_02471.walkWeightGcd_def`,
  `Papers.arxiv_2111_02471.walkWeightGcd_nil`, `Papers.arxiv_2111_02471.walkWeightGcd_cons`,
  `Papers.arxiv_2111_02471.walkWeightGcd_copy`,
  `Papers.arxiv_2111_02471.walkWeightGcd_toWalk`,
  `Papers.arxiv_2111_02471.walkWeightGcd_append`,
  `Papers.arxiv_2111_02471.dvd_walkWeightGcd_iff`,
  `Papers.arxiv_2111_02471.walkWeightGcd_dvd_of_mem_edges`,
  `Papers.arxiv_2111_02471.walkWeightGcd_dvd_walkWeightGcd_of_edges_subset`,
  `Papers.arxiv_2111_02471.walkWeightGcd_reverse`,
  `Papers.arxiv_2111_02471.walkWeightGcd_pos_of_length_pos`,
  `Papers.arxiv_2111_02471.walkWeightGcd_congr`: GCD of edge weights along a multigraph walk and
  its divisibility and positivity API.
* `Papers.arxiv_2111_02471.finite_isPath`, `Papers.arxiv_2111_02471.lcmGcdPaths`,
  `Papers.arxiv_2111_02471.lcmGcdPaths_eq_lcm_of_finite`,
  `Papers.arxiv_2111_02471.lcmGcdPaths_of_not_finite`,
  `Papers.arxiv_2111_02471.lcmGcdPaths_eq_lcm`,
  `Papers.arxiv_2111_02471.walkWeightGcd_dvd_lcmGcdPaths_of_isPath`,
  `Papers.arxiv_2111_02471.walkWeightGcd_dvd_lcmGcdPaths`,
  `Papers.arxiv_2111_02471.lcmGcdPaths_dvd_iff`, `Papers.arxiv_2111_02471.lcmGcdPaths_comm`,
  `Papers.arxiv_2111_02471.lcmGcdPaths_self`,
  `Papers.arxiv_2111_02471.lcmGcdPaths_pos_of_ne`,
  `Papers.arxiv_2111_02471.lcmGcdPaths_congr_weights`: finiteness of simple paths in finite
  multigraphs and the LCM of path-weight GCDs between two vertices.
* `Papers.arxiv_2111_02471.lcmGcdPaths_starClique`: invariance of `lcmGcdPaths` under the
  star-clique operation at a vertex distinct from the two endpoints.
* `Papers.arxiv_2111_02471.lcmGcdPaths_edgeCollapseAt`,
  `Papers.arxiv_2111_02471.lcmGcdPaths_collapseMultiEdges`: invariance of `lcmGcdPaths` under
  single parallel-class edge collapse and full parallel-edge simplification.
* `Papers.arxiv_2111_02471.lcmGcdPaths_collapseVertex`,
  `Papers.arxiv_2111_02471.lcmGcdPaths_collapseVertexList`: invariance of `lcmGcdPaths` under
  single and iterated vertex collapsing operations avoiding the two endpoints.

## Source correspondence

Anchored strictly to the compiled text of `journal.tex`
(Section 5, lines 609–715):

* Path-GCD notation `(p)` and LCM-of-path-GCDs notation `[\mathcal{P}]` (lines 615–621):
  `walkWeightGcd`, `finite_isPath`, and `lcmGcdPaths`.
* `\label{lemma:LCM invariance 1}`: `lcmGcdPaths_starClique`.
* `\label{lemma:LCM invariance 2}`: `lcmGcdPaths_edgeCollapseAt` and
  `lcmGcdPaths_collapseMultiEdges`.
* `\label{corollary:lcmgcd}`: `lcmGcdPaths_collapseVertex` and `lcmGcdPaths_collapseVertexList`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section PathGcd

/-- The greatest common divisor of the edge weights along a multigraph walk `p` under `A`,
returning `0` on an empty walk. -/
@[expose]
def walkWeightGcd {α β : Type*} {G : Graph α β} (A : β → ℕ) {w u : α} (p : G.Walk w u) : ℕ :=
  p.edges.foldr (fun e acc ↦ Nat.gcd (A e) acc) 0

/-- Definitional expansion of `walkWeightGcd`. -/
theorem walkWeightGcd_def {α β : Type*} {G : Graph α β} (A : β → ℕ) {w u : α}
    (p : G.Walk w u) :
    walkWeightGcd A p = p.edges.foldr (fun e acc ↦ Nat.gcd (A e) acc) 0 :=
  rfl

@[simp]
theorem walkWeightGcd_nil {α β : Type*} {G : Graph α β} (A : β → ℕ) {w : α} :
    walkWeightGcd A (Walk.nil : G.Walk w w) = 0 := by
  simp [walkWeightGcd_def]

@[simp]
theorem walkWeightGcd_cons {α β : Type*} {G : Graph α β} (A : β → ℕ) {w x u : α}
    (e : β) (h : G.IsLink e w x) (p : G.Walk x u) :
    walkWeightGcd A (Walk.cons e h p) = Nat.gcd (A e) (walkWeightGcd A p) := by
  simp [walkWeightGcd_def]

@[simp]
theorem walkWeightGcd_copy {α β : Type*} {G : Graph α β} (A : β → ℕ) {w u w' u' : α}
    (p : G.Walk w u) (hw : w = w') (hu : u = u') :
    walkWeightGcd A (p.copy hw hu) = walkWeightGcd A p := by
  simp [walkWeightGcd_def]

@[simp]
theorem walkWeightGcd_toWalk {α β : Type*} {G : Graph α β} (A : β → ℕ)
    {w u : α} {e : β} (h : G.IsLink e w u) :
    walkWeightGcd A h.toWalk = A e := by
  simp [IsLink.toWalk_eq_cons]

@[simp]
theorem walkWeightGcd_append {α β : Type*} {G : Graph α β} (A : β → ℕ) {w x u : α}
    (p : G.Walk w x) (q : G.Walk x u) :
    walkWeightGcd A (p.append q) = Nat.gcd (walkWeightGcd A p) (walkWeightGcd A q) := by
  induction p with
  | nil => simp
  | cons e h p ih => simp [ih, Nat.gcd_assoc]

/-- A natural number divides `walkWeightGcd A p` if and only if it divides `A e` for every edge `e`
traversed by `p`. -/
theorem dvd_walkWeightGcd_iff {α β : Type*} {G : Graph α β} {A : β → ℕ} {w u : α}
    {p : G.Walk w u} {d : ℕ} :
    d ∣ walkWeightGcd A p ↔ ∀ e ∈ p.edges, d ∣ A e := by
  induction p with
  | nil => simp
  | cons e h p ih => simp [Nat.dvd_gcd_iff, ih]

/-- The `walkWeightGcd` of a walk divides the weight of every edge traversed by that walk. -/
theorem walkWeightGcd_dvd_of_mem_edges {α β : Type*} {G : Graph α β} (A : β → ℕ) {w u : α}
    {p : G.Walk w u} {e : β} (he : e ∈ p.edges) :
    walkWeightGcd A p ∣ A e :=
  dvd_walkWeightGcd_iff.mp dvd_rfl e he

/-- If every edge traversed by `p` is also traversed by `q`, then `walkWeightGcd A q` divides
`walkWeightGcd A p`. -/
theorem walkWeightGcd_dvd_walkWeightGcd_of_edges_subset {α β : Type*} {G : Graph α β}
    (A : β → ℕ) {w₁ u₁ w₂ u₂ : α} {p : G.Walk w₁ u₁} {q : G.Walk w₂ u₂}
    (h : p.edges ⊆ q.edges) :
    walkWeightGcd A q ∣ walkWeightGcd A p :=
  dvd_walkWeightGcd_iff.mpr fun _ he ↦ walkWeightGcd_dvd_of_mem_edges A (h he)

@[simp]
theorem walkWeightGcd_reverse {α β : Type*} {G : Graph α β} (A : β → ℕ) {w u : α}
    (p : G.Walk w u) :
    walkWeightGcd A p.reverse = walkWeightGcd A p :=
  Nat.dvd_antisymm
    (walkWeightGcd_dvd_walkWeightGcd_of_edges_subset A (by simp))
    (walkWeightGcd_dvd_walkWeightGcd_of_edges_subset A (by simp))

/-- Any positive-length walk in a positively weighted graph has strictly positive
`walkWeightGcd`. -/
theorem walkWeightGcd_pos_of_length_pos {α β : Type*} {G : Graph α β} {A : β → ℕ} {w u : α}
    {p : G.Walk w u} (hp : 0 < p.length) (hA : IsPosWeight G A) :
    0 < walkWeightGcd A p := by
  cases p with
  | nil => simp at hp
  | cons e h q =>
    rw [walkWeightGcd_cons]
    exact Nat.gcd_pos_of_pos_left _ (hA.pos h.edge_mem)

/-- `walkWeightGcd` depends only on the values of the weight function `A` on `E(G)`. -/
theorem walkWeightGcd_congr {α β : Type*} {G : Graph α β} {A₁ A₂ : β → ℕ} {w u : α}
    (p : G.Walk w u) (hA : ∀ e ∈ E(G), A₁ e = A₂ e) :
    walkWeightGcd A₁ p = walkWeightGcd A₂ p := by
  induction p with
  | nil => simp
  | cons e h p ih => simp [hA e h.edge_mem, ih]

end PathGcd

section LcmGcdPaths

/-- In a multigraph with finitely many actual vertices and edges, there are only finitely many
simple paths between any two given points. -/
theorem finite_isPath {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)] (w u : α) :
    Set.Finite {p : G.Walk w u | p.IsPath} := by
  have hinj : Function.Injective (fun p : G.Walk w u ↦ p.edgesAttach) := fun p q h ↦
    Walk.ext_edges (by simpa using congrArg List.unattach h)
  refine ((List.finite_length_le E(G) (Nat.card V(G))).preimage hinj.injOn).subset fun p hp ↦ ?_
  change p.edgesAttach.length ≤ Nat.card V(G)
  have hlen : p.edgesAttach.length = p.length := by
    rw [← List.length_unattach, Walk.edgesAttach_unattach, Walk.length_edges]
  rw [hlen]
  cases p with
  | nil => simp
  | cons e h q =>
    let p' := Walk.cons e h q
    have hp' : p'.IsPath := hp
    let f : Fin p'.support.length → V(G) := fun i ↦
      ⟨p'.support[i], p'.support_subset_vertexSet_of_pos (by simp [p']) _ (List.getElem_mem _)⟩
    have hfinj : Function.Injective f := fun i j hij ↦
      List.nodup_iff_injective_getElem.mp hp'.support_nodup (congrArg Subtype.val hij)
    have hcard : p'.support.length ≤ Nat.card V(G) := by
      simpa [Nat.card_fin] using Nat.card_le_card_of_injective f hfinj
    have hsup : p'.support.length = p'.length + 1 := Walk.length_support p'
    have hplen : (Walk.cons e h q).length = p'.length := rfl
    omega

/-- The least common multiple of `walkWeightGcd A p` over all simple paths `p` from `w` to `u` in
`G`, defaulting to `1` when infinitely many such paths exist. -/
noncomputable def lcmGcdPaths {α β : Type*} (G : Graph α β) (A : β → ℕ) (w u : α) : ℕ := by
  classical
  exact if h : Set.Finite {p : G.Walk w u | p.IsPath} then
    h.toFinset.lcm (fun p ↦ walkWeightGcd A p) else 1

/-- Evaluation of `lcmGcdPaths` given an explicit finiteness witness for simple paths. -/
theorem lcmGcdPaths_eq_lcm_of_finite {α β : Type*} (G : Graph α β) (A : β → ℕ) {w u : α}
    (h : Set.Finite {p : G.Walk w u | p.IsPath}) :
    lcmGcdPaths G A w u = h.toFinset.lcm (fun p ↦ walkWeightGcd A p) := by
  classical
  change (if h' : Set.Finite {p : G.Walk w u | p.IsPath} then
    h'.toFinset.lcm (fun p ↦ walkWeightGcd A p) else 1) = _
  simp [h]

/-- Evaluation of `lcmGcdPaths` when infinitely many simple paths exist. -/
theorem lcmGcdPaths_of_not_finite {α β : Type*} (G : Graph α β) (A : β → ℕ) {w u : α}
    (h : ¬ Set.Finite {p : G.Walk w u | p.IsPath}) :
    lcmGcdPaths G A w u = 1 := by
  classical
  change (if h' : Set.Finite {p : G.Walk w u | p.IsPath} then
    h'.toFinset.lcm (fun p ↦ walkWeightGcd A p) else 1) = 1
  simp [h]

/-- Evaluation of `lcmGcdPaths` as a `Finset.lcm` over simple paths when actual vertices and edges
are finite. -/
theorem lcmGcdPaths_eq_lcm {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (A : β → ℕ) (w u : α) :
    lcmGcdPaths G A w u =
      (finite_isPath G w u).toFinset.lcm (fun p ↦ walkWeightGcd A p) :=
  lcmGcdPaths_eq_lcm_of_finite G A (finite_isPath G w u)

/-- Every simple path `p` from `w` to `u` has `walkWeightGcd A p` dividing
`lcmGcdPaths G A w u`. -/
theorem walkWeightGcd_dvd_lcmGcdPaths_of_isPath {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (A : β → ℕ) {w u : α} {p : G.Walk w u} (hp : p.IsPath) :
    walkWeightGcd A p ∣ lcmGcdPaths G A w u := by
  rw [lcmGcdPaths_eq_lcm G A w u]
  exact Finset.dvd_lcm ((finite_isPath G w u).mem_toFinset.mpr hp)

/-- Every walk `q` from `w` to `u` has `walkWeightGcd A q` dividing `lcmGcdPaths G A w u`. -/
theorem walkWeightGcd_dvd_lcmGcdPaths {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (A : β → ℕ) {w u : α} (q : G.Walk w u) :
    walkWeightGcd A q ∣ lcmGcdPaths G A w u := by
  classical
  exact (walkWeightGcd_dvd_walkWeightGcd_of_edges_subset A q.edges_bypass_subset_edges).trans
    (walkWeightGcd_dvd_lcmGcdPaths_of_isPath A q.bypass_isPath)

/-- Divisibility characterization of `lcmGcdPaths`: `lcmGcdPaths G A w u ∣ k` if and only if
`walkWeightGcd A p ∣ k` for every simple path `p` from `w` to `u`. -/
theorem lcmGcdPaths_dvd_iff {α β : Type*} {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (A : β → ℕ) {w u : α} {k : ℕ} :
    lcmGcdPaths G A w u ∣ k ↔ ∀ p : G.Walk w u, p.IsPath → walkWeightGcd A p ∣ k := by
  rw [lcmGcdPaths_eq_lcm G A w u, Finset.lcm_dvd_iff]
  simp only [(finite_isPath G w u).mem_toFinset, Set.mem_ofPred_eq]

/-- Symmetry of `lcmGcdPaths` in its two endpoints. -/
theorem lcmGcdPaths_comm {α β : Type*} (G : Graph α β) (A : β → ℕ) (w u : α) :
    lcmGcdPaths G A w u = lcmGcdPaths G A u w := by
  by_cases hw : Set.Finite {p : G.Walk w u | p.IsPath}
  · have hu : Set.Finite {p : G.Walk u w | p.IsPath} := by
      have hsub : {p : G.Walk u w | p.IsPath} ⊆ Walk.reverse '' {p : G.Walk w u | p.IsPath} :=
        fun q hq ↦ ⟨q.reverse, (Walk.isPath_reverse q).mpr hq, Walk.reverse_reverse q⟩
      exact (hw.image Walk.reverse).subset hsub
    rw [lcmGcdPaths_eq_lcm_of_finite G A hw, lcmGcdPaths_eq_lcm_of_finite G A hu]
    apply Nat.dvd_antisymm <;> rw [Finset.lcm_dvd_iff]
    · intro p hp
      rw [hw.mem_toFinset, Set.mem_ofPred_eq] at hp
      rw [← walkWeightGcd_reverse A p]
      exact Finset.dvd_lcm (hu.mem_toFinset.mpr ((Walk.isPath_reverse p).mpr hp))
    · intro q hq
      rw [hu.mem_toFinset, Set.mem_ofPred_eq] at hq
      rw [← walkWeightGcd_reverse A q]
      exact Finset.dvd_lcm (hw.mem_toFinset.mpr ((Walk.isPath_reverse q).mpr hq))
  · have hu : ¬ Set.Finite {p : G.Walk u w | p.IsPath} := fun hu ↦ hw <| by
      have hsub : {p : G.Walk w u | p.IsPath} ⊆ Walk.reverse '' {p : G.Walk u w | p.IsPath} :=
        fun p hp ↦ ⟨p.reverse, (Walk.isPath_reverse p).mpr hp, Walk.reverse_reverse p⟩
      exact (hu.image Walk.reverse).subset hsub
    rw [lcmGcdPaths_of_not_finite G A hw, lcmGcdPaths_of_not_finite G A hu]

/-- At identical endpoints, the only simple path is the empty walk of `walkWeightGcd = 0`, so
`lcmGcdPaths G A w w = 0`. -/
@[simp]
theorem lcmGcdPaths_self {α β : Type*} (G : Graph α β) (A : β → ℕ) (w : α) :
    lcmGcdPaths G A w w = 0 := by
  have hset : {p : G.Walk w w | p.IsPath} = {Walk.nil} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ (Walk.isPath_iff_nil.mp hp).eq_nil, fun hp ↦ hp ▸ by simp [Walk.isPath_iff_nil]⟩
  have hfin : Set.Finite {p : G.Walk w w | p.IsPath} := by
    rw [hset]
    exact Set.finite_singleton Walk.nil
  have hto : hfin.toFinset = {Walk.nil} := by
    ext p
    simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
    rw [hset, Set.mem_singleton_iff]
  rw [lcmGcdPaths_eq_lcm_of_finite G A hfin, hto, Finset.lcm_singleton, walkWeightGcd_nil,
    normalize_eq]

/-- On a positively weighted graph, `lcmGcdPaths G A w u` is strictly positive whenever `w ≠ u`. -/
theorem lcmGcdPaths_pos_of_ne {α β : Type*} (G : Graph α β) {A : β → ℕ} {w u : α}
    (hne : w ≠ u) (hA : IsPosWeight G A) :
    0 < lcmGcdPaths G A w u := by
  by_cases h : Set.Finite {p : G.Walk w u | p.IsPath}
  · rw [lcmGcdPaths_eq_lcm_of_finite G A h]
    refine finsetLcm_pos fun p hp ↦ ?_
    have hlen : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0)
    exact walkWeightGcd_pos_of_length_pos hlen hA
  · rw [lcmGcdPaths_of_not_finite G A h]
    exact Nat.one_pos

/-- `lcmGcdPaths` depends only on the values of the weight function `A` on `E(G)`. -/
theorem lcmGcdPaths_congr_weights {α β : Type*} (G : Graph α β) {A₁ A₂ : β → ℕ}
    (hA : ∀ e ∈ E(G), A₁ e = A₂ e) (w u : α) :
    lcmGcdPaths G A₁ w u = lcmGcdPaths G A₂ w u := by
  by_cases h : Set.Finite {p : G.Walk w u | p.IsPath}
  · rw [lcmGcdPaths_eq_lcm_of_finite G A₁ h, lcmGcdPaths_eq_lcm_of_finite G A₂ h]
    exact Finset.lcm_congr rfl fun p _ ↦ walkWeightGcd_congr p hA
  · rw [lcmGcdPaths_of_not_finite G A₁ h, lcmGcdPaths_of_not_finite G A₂ h]

end LcmGcdPaths

section Invariance

private theorem walk_starClique_of_isPath {α β : Type*} {G : Graph α β} [G.Simple]
    (A : β → ℕ) (v : α) :
    ∀ {x y : α} (p : G.Walk x y), p.IsPath → x ≠ v → y ≠ v →
      ∃ q : (starClique G v).Walk x y, walkWeightGcd (starCliqueWeight G A v) q = walkWeightGcd A p
  | _, _, .nil, _, _, _ => ⟨.nil, by simp⟩
  | x, y, .cons e h .nil, _, hxv, hyv => by
    have hstep : (starClique G v).IsLink (Sum.inl e) x y :=
      (starClique_isLink_inl G v e x y).mpr ⟨h, hxv, hyv⟩
    exact ⟨.cons (Sum.inl e) hstep .nil, by simp [starCliqueWeight_inl]⟩
  | x, y, .cons (y := z) e h (.cons (y := w) f hf r), hp, hxv, hyv => by
    by_cases hzv : z = v
    · subst z
      have hnodup := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
      have hxw : x ≠ w := fun hEq ↦ hnodup.1.2 (hEq ▸ r.start_mem_support)
      have hwv : w ≠ v := fun hEq ↦ hnodup.2.1 (hEq ▸ r.start_mem_support)
      have hstep : (starClique G v).IsLink (Sum.inr s(x, w)) x w :=
        (starClique_isLink_inr G v s(x, w) x w).mpr
          ⟨hxw, rfl, h.symm.adj, hf.adj, hxv, hwv⟩
      have hr_path : r.IsPath := ((Walk.isPath_cons _ _ _).mp ((Walk.isPath_cons _ _ _).mp hp).1).1
      obtain ⟨q, hq⟩ := walk_starClique_of_isPath A v r hr_path hwv hyv
      refine ⟨.cons (Sum.inr s(x, w)) hstep q, ?_⟩
      rw [walkWeightGcd_cons, starCliqueWeight_inr_of_isLink A h.symm hf, hq,
        Nat.gcd_assoc, ← walkWeightGcd_cons, ← walkWeightGcd_cons]
    · have hq_path : (Walk.cons f hf r).IsPath := ((Walk.isPath_cons _ _ _).mp hp).1
      have hstep : (starClique G v).IsLink (Sum.inl e) x z :=
        (starClique_isLink_inl G v e x z).mpr ⟨h, hxv, hzv⟩
      obtain ⟨q, hq⟩ := walk_starClique_of_isPath A v (.cons f hf r) hq_path hzv hyv
      refine ⟨.cons (Sum.inl e) hstep q, ?_⟩
      rw [walkWeightGcd_cons, starCliqueWeight_inl, hq, ← walkWeightGcd_cons]

private theorem walk_of_starClique_walk {α β : Type*} {G : Graph α β} [G.Simple]
    (A : β → ℕ) (v : α) :
    ∀ {x y : α} (q : (starClique G v).Walk x y),
      ∃ r : G.Walk x y, walkWeightGcd A r = walkWeightGcd (starCliqueWeight G A v) q
  | _, _, .nil => ⟨.nil, by simp⟩
  | x, y, .cons e h q => by
    obtain ⟨r, hr⟩ := walk_of_starClique_walk A v q
    cases e with
    | inl e₀ =>
      rw [starClique_isLink_inl] at h
      refine ⟨.cons e₀ h.1 r, ?_⟩
      rw [walkWeightGcd_cons, hr, walkWeightGcd_cons, starCliqueWeight_inl]
    | inr p =>
      rw [starClique_isLink_inr] at h
      obtain ⟨_, rfl, hx, hz, _, _⟩ := h
      obtain ⟨e₁, he₁⟩ := hx
      obtain ⟨e₂, he₂⟩ := hz
      refine ⟨.cons e₁ he₁.symm (.cons e₂ he₂ r), ?_⟩
      rw [walkWeightGcd_cons, walkWeightGcd_cons, hr, ← Nat.gcd_assoc,
        ← starCliqueWeight_inr_of_isLink A he₁ he₂, ← walkWeightGcd_cons]

/-- Invariance of `lcmGcdPaths` under the star-clique operation at a vertex `v` distinct from
both endpoints `w` and `u`. For simple finite-vertex graphs, simple paths in `G` map to walks in
`starClique G v` with equal `walkWeightGcd`, while any walk in `starClique G v` expands to a walk
in `G` with equal `walkWeightGcd`, whose bypassed path has `walkWeightGcd` divisible by the walk's
`walkWeightGcd`. -/
theorem lcmGcdPaths_starClique {α β : Type*} (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) {v w u : α} (hw : w ≠ v) (hu : u ≠ v) :
    lcmGcdPaths (starClique G v) (starCliqueWeight G A v) w u = lcmGcdPaths G A w u := by
  have hEG : Finite E(G) := finite_edgeSet_of_simple_of_finite G
  have hV' : Finite V(starClique G v) := starClique_finite_vertexSet G v
  have hE' : Finite E(starClique G v) := starClique_finite_edgeSet_of_simple G v
  refine Nat.dvd_antisymm ?_ ?_
  · rw [lcmGcdPaths_dvd_iff]
    intro q _
    obtain ⟨r, hr⟩ := walk_of_starClique_walk A v q
    rw [← hr]
    exact walkWeightGcd_dvd_lcmGcdPaths A r
  · rw [lcmGcdPaths_dvd_iff]
    intro p hp
    obtain ⟨q, hq⟩ := walk_starClique_of_isPath A v p hp hw hu
    rw [← hq]
    exact walkWeightGcd_dvd_lcmGcdPaths (starCliqueWeight G A v) q

private theorem walk_edgeCollapseAt_of_walk {α β : Type*} {G : Graph α β} (A : β → ℕ)
    {x y : α} (F : Finset β) (hF : F.Nonempty) (hlink : ∀ e ∈ F, G.IsLink e x y) :
    ∀ {a b : α} (p : G.Walk a b),
      ∃ q : (edgeCollapseAt G x y F hF hlink).Walk a b,
        walkWeightGcd A p ∣ walkWeightGcd (edgeCollapseWeight A F) q
  | _, _, .nil => ⟨.nil, by simp⟩
  | a, _, .cons (y := c) e h p => by
    classical
    obtain ⟨q, hq⟩ := walk_edgeCollapseAt_of_walk A F hF hlink p
    by_cases he : e ∈ F
    · have hnone : (edgeCollapseAt G x y F hF hlink).IsLink none a c :=
        (edgeCollapseAt_isLink_none G x y F hF hlink a c).mpr
          (((hlink e he).eq_and_eq_or_eq_and_eq h).imp
            (fun h1 ↦ ⟨h1.1.symm, h1.2.symm⟩) (fun h1 ↦ ⟨h1.2.symm, h1.1.symm⟩))
      refine ⟨.cons none hnone q, ?_⟩
      rw [walkWeightGcd_cons, walkWeightGcd_cons, edgeCollapseWeight_none]
      exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Finset.dvd_lcm he))
        ((Nat.gcd_dvd_right _ _).trans hq)
    · have hsome : (edgeCollapseAt G x y F hF hlink).IsLink (some e) a c :=
        (edgeCollapseAt_isLink_some G x y F hF hlink e a c).mpr ⟨h, he⟩
      refine ⟨.cons (some e) hsome q, ?_⟩
      rw [walkWeightGcd_cons, walkWeightGcd_cons, edgeCollapseWeight_some]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hq)

private theorem walk_of_edgeCollapseAt_of_none_not_mem {α β : Type*} {G : Graph α β} (A : β → ℕ)
    {x y : α} {F : Finset β} {hF : F.Nonempty} {hlink : ∀ e ∈ F, G.IsLink e x y} :
    ∀ {a b : α} (q : (edgeCollapseAt G x y F hF hlink).Walk a b),
      none ∉ q.edges →
        ∃ p : G.Walk a b, walkWeightGcd A p = walkWeightGcd (edgeCollapseWeight A F) q
  | _, _, .nil, _ => ⟨.nil, by simp⟩
  | _, _, .cons e h q, hnone => by
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hnone
    cases e with
    | none => exact absurd rfl hnone.1
    | some e₀ =>
      rw [edgeCollapseAt_isLink_some] at h
      obtain ⟨p, hp⟩ := walk_of_edgeCollapseAt_of_none_not_mem A q hnone.2
      refine ⟨.cons e₀ h.1 p, ?_⟩
      rw [walkWeightGcd_cons, hp, walkWeightGcd_cons, edgeCollapseWeight_some]

/-- Invariance of `lcmGcdPaths` under collapsing a nonempty finite set `F` of parallel edges
between `x` and `y` into a single edge weighted by `F.lcm A`. -/
theorem lcmGcdPaths_edgeCollapseAt {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (A : β → ℕ) {x y : α} (F : Finset β) (hF : F.Nonempty) (hlink : ∀ e ∈ F, G.IsLink e x y)
    (w u : α) :
    lcmGcdPaths (edgeCollapseAt G x y F hF hlink) (edgeCollapseWeight A F) w u =
      lcmGcdPaths G A w u := by
  classical
  let G' := edgeCollapseAt G x y F hF hlink
  let A' := edgeCollapseWeight A F
  have hV' : Finite V(G') := by
    change Finite V(edgeCollapseAt G x y F hF hlink)
    rw [vertexSet_edgeCollapseAt]
    infer_instance
  have hE' : Finite E(G') := edgeCollapseAt_finite_edgeSet G x y F hF hlink
  refine Nat.dvd_antisymm ?_ ?_
  · rw [lcmGcdPaths_dvd_iff]
    intro q hq
    by_cases hnone : none ∈ q.edges
    · obtain ⟨a, b, hlink_none, q₁, q₂, rfl⟩ := Walk.mem_edges_iff_exists_append.mp hnone
      have hsup : (q₁.support ++ q₂.support).Nodup := by
        simpa only [Walk.support_append, Walk.support_cons, List.tail_cons] using hq.support_nodup
      have hdisj : q₁.support.Disjoint q₂.support :=
        fun z hz₁ hz₂ ↦ (List.nodup_append.mp hsup).2.2 z hz₁ z hz₂ rfl
      have hq₁_none : none ∉ q₁.edges := fun hm ↦
        hdisj (q₁.mem_support_of_isLink_of_mem_edges hlink_none.symm hm) q₂.start_mem_support
      have hq₂_none : none ∉ q₂.edges := fun hm ↦
        hdisj q₁.end_mem_support (q₂.mem_support_of_isLink_of_mem_edges hlink_none hm)
      obtain ⟨p₁, hp₁⟩ := walk_of_edgeCollapseAt_of_none_not_mem A q₁ hq₁_none
      obtain ⟨p₂, hp₂⟩ := walk_of_edgeCollapseAt_of_none_not_mem A q₂ hq₂_none
      let d := Nat.gcd (walkWeightGcd A' q₁) (walkWeightGcd A' q₂)
      have hdiv_all : ∀ e ∈ F, Nat.gcd (A e) d ∣ lcmGcdPaths G A w u := by
        intro e he
        have he_ab : G.IsLink e a b := by
          rcases (edgeCollapseAt_isLink_none G x y F hF hlink a b).mp hlink_none with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlink e he
          · exact (hlink e he).symm
        have hdvd := walkWeightGcd_dvd_lcmGcdPaths A (p₁.append (Walk.cons e he_ab p₂))
        have hwg : walkWeightGcd A (p₁.append (Walk.cons e he_ab p₂)) = Nat.gcd (A e) d := by
          rw [walkWeightGcd_append, walkWeightGcd_cons, hp₁, hp₂]
          exact Nat.gcd_left_comm (walkWeightGcd A' q₁) (A e) (walkWeightGcd A' q₂)
        rwa [hwg] at hdvd
      have hlcm : Nat.gcd (F.lcm A) d ∣ lcmGcdPaths G A w u := by
        rw [finset_gcd_lcm_right, Finset.lcm_dvd_iff]
        exact hdiv_all
      have hq_wg : walkWeightGcd A' (q₁.append (Walk.cons none hlink_none q₂)) =
          Nat.gcd (F.lcm A) d := by
        rw [walkWeightGcd_append, walkWeightGcd_cons]
        dsimp only [A']
        rw [edgeCollapseWeight_none]
        exact Nat.gcd_left_comm (walkWeightGcd A' q₁) (F.lcm A) (walkWeightGcd A' q₂)
      rwa [hq_wg]
    · obtain ⟨p, hp⟩ := walk_of_edgeCollapseAt_of_none_not_mem A q hnone
      rw [← hp]
      exact walkWeightGcd_dvd_lcmGcdPaths A p
  · rw [lcmGcdPaths_dvd_iff]
    intro p _
    obtain ⟨q, hq⟩ := walk_edgeCollapseAt_of_walk A F hF hlink p
    exact hq.trans (walkWeightGcd_dvd_lcmGcdPaths A' q)

private theorem walk_collapseMultiEdges_of_isPath {α β : Type*} (G : Graph α β) [Finite E(G)]
    (A : β → ℕ) :
    ∀ {a b : α} (p : G.Walk a b), p.IsPath →
      ∃ q : (collapseMultiEdges G).Walk a b,
        walkWeightGcd A p ∣ walkWeightGcd (collapseMultiEdgesWeight G A) q
  | _, _, .nil, _ => ⟨.nil, by simp⟩
  | a, _, .cons (y := c) e h p, hp => by
    have hp_cons := (Walk.isPath_cons e h p).mp hp
    have hac : a ≠ c := fun hEq ↦ hp_cons.2 (hEq ▸ p.start_mem_support)
    have hlink' : (collapseMultiEdges G).IsLink s(a, c) a c :=
      (collapseMultiEdges_isLink G s(a, c) a c).mpr ⟨hac, rfl, h.adj⟩
    obtain ⟨q, hq⟩ := walk_collapseMultiEdges_of_isPath G A p hp_cons.1
    refine ⟨.cons s(a, c) hlink' q, ?_⟩
    have hfin : (linkEdgeSet G a c).Finite := finite_linkEdgeSet G a c
    have he_dvd : A e ∣ collapseMultiEdgesWeight G A s(a, c) := by
      rw [collapseMultiEdgesWeight_mk G A hfin]
      exact Finset.dvd_lcm (hfin.mem_toFinset.mpr ((mem_linkEdgeSet_iff G a c e).mpr h))
    rw [walkWeightGcd_cons, walkWeightGcd_cons]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans he_dvd) ((Nat.gcd_dvd_right _ _).trans hq)

private theorem collapseMultiEdges_walk_gcd_dvd {α β : Type*} (G : Graph α β) [Finite E(G)]
    (A : β → ℕ) (k : ℕ) :
    ∀ {a b : α} (q : (collapseMultiEdges G).Walk a b) (d : ℕ),
      (∀ r : G.Walk a b, r.support = q.support → Nat.gcd (walkWeightGcd A r) d ∣ k) →
      Nat.gcd (walkWeightGcd (collapseMultiEdgesWeight G A) q) d ∣ k
  | a, _, .nil, d, H => by
    simpa only [walkWeightGcd_nil] using H Walk.nil (by simp)
  | a, b, .cons (y := c) e h q, d, H => by
    rcases (collapseMultiEdges_isLink G e a c).mp h with ⟨_, rfl, _⟩
    have hfin : (linkEdgeSet G a c).Finite := finite_linkEdgeSet G a c
    have hlcm :
        Nat.gcd (hfin.toFinset.lcm A)
          (Nat.gcd (walkWeightGcd (collapseMultiEdgesWeight G A) q) d) ∣ k := by
      rw [finset_gcd_lcm_right, Finset.lcm_dvd_iff]
      intro e₀ he₀
      have he₀_link : G.IsLink e₀ a c :=
        (mem_linkEdgeSet_iff G a c e₀).mp (hfin.mem_toFinset.mp he₀)
      have hstep := collapseMultiEdges_walk_gcd_dvd G A k q (Nat.gcd (A e₀) d) fun r hr ↦ by
        have hsup : (Walk.cons e₀ he₀_link r).support =
            (Walk.cons s(a, c) h q).support := by
          simp [hr]
        have hHr := H (Walk.cons e₀ he₀_link r) hsup
        rw [walkWeightGcd_cons] at hHr
        rwa [← Nat.gcd_assoc, Nat.gcd_comm (walkWeightGcd A r) (A e₀)]
      exact (Nat.gcd_left_comm (A e₀) (walkWeightGcd (collapseMultiEdgesWeight G A) q) d) ▸ hstep
    rw [walkWeightGcd_cons, collapseMultiEdgesWeight_mk G A hfin]
    rwa [Nat.gcd_assoc]

/-- Invariance of `lcmGcdPaths` under full parallel-edge simplification `collapseMultiEdges`.
Holds for arbitrary multigraphs with finitely many actual vertices and edges (including graphs with
loops, as simple paths do not traverse loops). -/
theorem lcmGcdPaths_collapseMultiEdges {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (A : β → ℕ) (w u : α) :
    lcmGcdPaths (collapseMultiEdges G) (collapseMultiEdgesWeight G A) w u =
      lcmGcdPaths G A w u := by
  have hV' : Finite V(collapseMultiEdges G) := by
    rw [vertexSet_collapseMultiEdges]
    infer_instance
  have hE' : Finite E(collapseMultiEdges G) := collapseMultiEdges_finite_edgeSet G
  refine Nat.dvd_antisymm ?_ ?_
  · rw [lcmGcdPaths_dvd_iff]
    intro q _
    have hdvd := collapseMultiEdges_walk_gcd_dvd G A (lcmGcdPaths G A w u) q 0 fun r _ ↦ by
      simpa only [Nat.gcd_zero_right] using walkWeightGcd_dvd_lcmGcdPaths A r
    simpa only [Nat.gcd_zero_right] using hdvd
  · rw [lcmGcdPaths_dvd_iff]
    intro p hp
    obtain ⟨q, hq⟩ := walk_collapseMultiEdges_of_isPath G A p hp
    exact hq.trans (walkWeightGcd_dvd_lcmGcdPaths (collapseMultiEdgesWeight G A) q)

/-- Invariance of `lcmGcdPaths` under the combined vertex-collapse operation `collapseVertex` at a
vertex `v` distinct from both endpoints `w` and `u`. -/
theorem lcmGcdPaths_collapseVertex {α β : Type*} (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) {v w u : α} (hw : w ≠ v) (hu : u ≠ v) :
    lcmGcdPaths (collapseVertex G v) (collapseVertexWeight G A v) w u =
      lcmGcdPaths G A w u := by
  have hV' : Finite V(starClique G v) := starClique_finite_vertexSet G v
  have hE' : Finite E(starClique G v) := starClique_finite_edgeSet_of_simple G v
  rw [collapseVertex_def, collapseVertexWeight_def,
    lcmGcdPaths_collapseMultiEdges (starClique G v) (starCliqueWeight G A v) w u,
    lcmGcdPaths_starClique G A hw hu]

private theorem foldl_collapseStep_lcmGcdPaths {α : Type*} (L : List α)
    (p : Graph α (Sym2 α) × (Sym2 α → ℕ)) (hpS : p.1.Simple) (hpV : Finite V(p.1))
    {w u : α} (hw : w ∉ L) (hu : u ∉ L) :
    lcmGcdPaths (L.foldl collapseStep p).1 (L.foldl collapseStep p).2 w u =
      lcmGcdPaths p.1 p.2 w u := by
  induction L generalizing p with
  | nil => simp
  | cons v L ih =>
    simp only [List.mem_cons, not_or] at hw hu
    rw [List.foldl_cons]
    have hV' : Finite V((collapseStep p v).1) := by
      rw [collapseStep_def]
      dsimp only
      rw [vertexSet_collapseVertex]
      exact Set.Finite.to_subtype (Set.finite_coe_iff.mp hpV).sdiff
    have hS' : (collapseStep p v).1.Simple := by
      rw [collapseStep_def]
      exact collapseVertex_simple p.1 v
    rw [ih (collapseStep p v) hS' hV' hw.2 hu.2, collapseStep_def]
    exact lcmGcdPaths_collapseVertex p.1 p.2 hw.1 hu.1

/-- Invariance of `lcmGcdPaths` under iterated vertex collapse `collapseVertexList` along any
vertex list `L` avoiding both endpoints `w` and `u`. -/
theorem lcmGcdPaths_collapseVertexList {α β : Type*} (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) (L : List α) {w u : α} (hw : w ∉ L) (hu : u ∉ L) :
    lcmGcdPaths (collapseVertexList G A L).1 (collapseVertexList G A L).2 w u =
      lcmGcdPaths G A w u := by
  have hEG : Finite E(G) := finite_edgeSet_of_simple_of_finite G
  have hS : (collapseMultiEdges G).Simple := collapseMultiEdges_simple G
  have hV : Finite V(collapseMultiEdges G) := by
    rw [vertexSet_collapseMultiEdges]
    infer_instance
  rw [collapseVertexList_def,
    foldl_collapseStep_lcmGcdPaths L
      (collapseMultiEdges G, collapseMultiEdgesWeight G A) hS hV hw hu,
    lcmGcdPaths_collapseMultiEdges G A w u]

end Invariance

end Papers.arxiv_2111_02471

end
