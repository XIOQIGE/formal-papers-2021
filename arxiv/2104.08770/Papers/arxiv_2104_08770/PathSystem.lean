module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cizma, Nati Linial, "Irreducible
   nonmetrizable path systems in graphs", arXiv:2104.08770, https://arxiv.org/abs/2104.08770,
   DOI: https://doi.org/10.1002/jgt.22854. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Path Systems, Consistency, Metrizability, and Irreducibility

This module formalizes the foundational notions of symmetric path systems in undirected simple
graphs from Sections 1 and 2 of Cizma and Linial (`arXiv:2104.08770`):
- `PathSystem G`: an undirected collection of simple paths `P_{u,v}` connecting every pair of
  vertices `(u, v)` in `G`, trivial on the diagonal (`P_{u,u} = nil`) and symmetric under path
  reversal (`P_{v,u} = P_{u,v}.reverse`).
- `PathSystem.IsConsistent`: closure of `P` under taking subpaths, together with an equivalence
  with the `Walk.takeUntil` / `Walk.dropUntil` subpath characterization.
- `walkWeight` and `PathSystem.IsMetrizable`: realizability of every `P_{u,v}` as a
  minimum-weight `uv`-path for some strictly positive edge-weight function `w : Sym2 V → ℝ`.
- `PathSystem.IsReduction` and `PathSystem.IsIrreducible`: partitions `V = A ⊔ B` (`A, B ≠ ∅`)
  closed under `P` on `A` and on `B`, and absence of any such reduction.
- `petersenPathSystem`: the explicit consistent path system on `SimpleGraph.petersenGraph` from
  Figure 1 (``), together with proofs that it is consistent, reducible
  along the outer 5-cycle / inner pentagram bipartition, and non-metrizable.

## Main declarations

- `Papers.arxiv_2104_08770.PathSystem`
- `Papers.arxiv_2104_08770.PathSystem.IsConsistent`
- `Papers.arxiv_2104_08770.PathSystem.isConsistent_iff_takeUntil_dropUntil`
- `Papers.arxiv_2104_08770.walkWeight`
- `Papers.arxiv_2104_08770.PathSystem.IsMetrizable`
- `Papers.arxiv_2104_08770.PathSystem.IsReduction`
- `Papers.arxiv_2104_08770.PathSystem.IsIrreducible`
- `Papers.arxiv_2104_08770.petersenPathSystem`
- `Papers.arxiv_2104_08770.petersenPathSystem_isConsistent`
- `Papers.arxiv_2104_08770.petersenPathSystem_isReduction`
- `Papers.arxiv_2104_08770.not_petersenPathSystem_isIrreducible`
- `Papers.arxiv_2104_08770.not_petersenPathSystem_isMetrizable`

## Source correspondence

- `PaleySystems.tex`:
  - Section 1 & Section 2 (``, ``): `PathSystem`,
    `PathSystem.IsConsistent`, `walkWeight`, `PathSystem.IsMetrizable`,
    `PathSystem.IsReduction`, `PathSystem.IsIrreducible`.
  - Section 1 (``): `petersenPathSystem`,
    `petersenPathSystem_isConsistent`, `petersenPathSystem_isReduction`,
    `not_petersenPathSystem_isIrreducible`, `not_petersenPathSystem_isMetrizable`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2104_08770

section Definitions

variable {V : Type*}

/-- A symmetric path system in an undirected simple graph `G`: a choice of simple path
`P_{u,v}` between every pair of vertices `u, v : V`, trivial on the diagonal and invariant under
path reversal. -/
@[ext]
structure PathSystem (G : SimpleGraph V) where
  /-- The designated simple path connecting `u` to `v`. -/
  path : ∀ u v : V, G.Path u v
  /-- The designated path from `u` to `u` is the trivial empty walk. -/
  path_self : ∀ u : V, path u u = Path.nil
  /-- Undirected symmetry: the designated path from `v` to `u` is the reversal of `path u v`. -/
  path_symm : ∀ u v : V, path v u = (path u v).reverse

attribute [simp] PathSystem.path_self

lemma PathSystem.path_val_self {G : SimpleGraph V} (P : PathSystem G) (u : V) :
    (P.path u u).1 = Walk.nil := by
  simp

lemma PathSystem.path_val_symm {G : SimpleGraph V} (P : PathSystem G) (u v : V) :
    (P.path v u).1 = (P.path u v).1.reverse := by
  rw [P.path_symm u v]; rfl

lemma PathSystem.mem_support_path_symm {G : SimpleGraph V} (P : PathSystem G) (u v x : V) :
    x ∈ (P.path v u).1.support ↔ x ∈ (P.path u v).1.support := by
  rw [P.path_val_symm, Walk.support_reverse, List.mem_reverse]

/-- A path system `P` is *consistent* if every subpath of a designated path `P_{u,v}` coincides
with the designated path between its endpoints. -/
@[expose]
def PathSystem.IsConsistent {G : SimpleGraph V} (P : PathSystem G) : Prop :=
  ∀ (u v : V) (i j : ℕ), i ≤ j → j ≤ (P.path u v).1.length →
    ((P.path u v).1.take j).drop i =
      (P.path (((P.path u v).1.take j).getVert i) ((P.path u v).1.getVert j)).1

lemma PathSystem.isConsistent_def {G : SimpleGraph V} (P : PathSystem G) :
    P.IsConsistent =
      (∀ (u v : V) (i j : ℕ), i ≤ j → j ≤ (P.path u v).1.length →
        ((P.path u v).1.take j).drop i =
          (P.path (((P.path u v).1.take j).getVert i) ((P.path u v).1.getVert j)).1) := rfl

lemma PathSystem.isConsistent_iff {G : SimpleGraph V} (P : PathSystem G) :
    P.IsConsistent ↔
      ∀ (u v : V) (i j : ℕ), i ≤ j → j ≤ (P.path u v).1.length →
        ((P.path u v).1.take j).drop i =
          (P.path (((P.path u v).1.take j).getVert i) ((P.path u v).1.getVert j)).1 := Iff.rfl

private lemma idxOf_getVert_eq {G : SimpleGraph V} [DecidableEq V]
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i : ℕ} (hi : i ≤ p.length) :
    p.support.idxOf (p.getVert i) = i := by
  have hx : p.getVert i ∈ p.support := Walk.getVert_mem_support p i
  have hlt1 : p.support.idxOf (p.getVert i) < p.support.length := List.idxOf_lt_length_of_mem hx
  have hlt2 : i < p.support.length := p.length_support ▸ Nat.lt_add_one_of_le hi
  exact (hp.support_nodup.getElem_inj_iff (hi := hlt1) (hj := hlt2)).mp (by
    rw [List.getElem_idxOf hlt1, ← Walk.getVert_eq_support_getElem p hi])

private lemma path_copy_eq_of_eq {G : SimpleGraph V} (P : PathSystem G)
    {u₁ u₂ v₁ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂) :
    (P.path u₁ v₁).1.copy hu hv = (P.path u₂ v₂).1 := by
  subst hu; subst hv; rfl

private lemma walk_take_drop_eq_dropUntil_takeUntil {G : SimpleGraph V} [DecidableEq V]
    {u v : V} (p : G.Walk u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (hp : p.IsPath) :
    ∃ (hx : p.getVert i ∈ p.support)
      (hy : p.getVert j ∈ (p.dropUntil (p.getVert i) hx).support),
      ((p.take j).drop i).copy (by simp [hij]) rfl =
        (p.dropUntil (p.getVert i) hx).takeUntil (p.getVert j) hy := by
  have hx : p.getVert i ∈ p.support := Walk.getVert_mem_support p i
  have hidx_i : p.support.idxOf (p.getVert i) = i := idxOf_getVert_eq hp (hij.trans hj)
  have hdrop_supp : (p.dropUntil (p.getVert i) hx).support = p.support.drop i := by
    rw [Walk.dropUntil_eq_drop, Walk.support_copy, Walk.drop_support_eq_support_drop_min,
      hidx_i, min_eq_left (hij.trans hj)]
  have hmem_q : p.getVert j ∈ (p.dropUntil (p.getVert i) hx).support := by
    rw [hdrop_supp, Walk.getVert_eq_support_getElem p hj]
    have hlen_sub : j - i < (p.support.drop i).length := by
      rw [List.length_drop, p.length_support]; omega
    have h_eq : (p.support.drop i)[j - i]'hlen_sub =
        p.support[j]'(p.length_support ▸ Nat.lt_add_one_of_le hj) := by
      rw [List.getElem_drop]
      congr 1; omega
    rw [← h_eq]
    exact List.getElem_mem hlen_sub
  refine ⟨hx, hmem_q, ?_⟩
  apply Walk.ext_support
  have hidx_j : (p.dropUntil (p.getVert i) hx).support.idxOf (p.getVert j) = j - i := by
    have hq_nodup : (p.dropUntil (p.getVert i) hx).support.Nodup :=
      (hp.dropUntil hx).support_nodup
    have hlen : j - i < (p.dropUntil (p.getVert i) hx).support.length := by
      rw [hdrop_supp, List.length_drop, p.length_support]; omega
    have hlt1 : (p.dropUntil (p.getVert i) hx).support.idxOf (p.getVert j) <
        (p.dropUntil (p.getVert i) hx).support.length := List.idxOf_lt_length_of_mem hmem_q
    refine (hq_nodup.getElem_inj_iff (hi := hlt1) (hj := hlen)).mp ?_
    rw [List.getElem_idxOf hlt1]
    simp_rw [hdrop_supp, List.getElem_drop, Walk.getVert_eq_support_getElem p hj]
    congr 1; omega
  rw [Walk.support_copy, Walk.takeUntil_eq_take, Walk.support_copy, Walk.support_take,
    hidx_j, hdrop_supp, Walk.drop_support_eq_support_drop_min, Walk.support_take,
    Walk.take_length, min_eq_left hj, min_eq_left hij, List.drop_take]
  congr 1; omega

/-- Equivalence between index-based consistency and the `Walk.dropUntil` / `Walk.takeUntil`
subpath characterization ("any `xy`-subpath of `P_{u,v}` coincides with `P_{x,y}`"). -/
theorem PathSystem.isConsistent_iff_takeUntil_dropUntil {G : SimpleGraph V} [DecidableEq V]
    (P : PathSystem G) :
    P.IsConsistent ↔
      ∀ (u v x y : V) (hx : x ∈ (P.path u v).1.support)
        (hy : y ∈ ((P.path u v).1.dropUntil x hx).support),
        ((P.path u v).1.dropUntil x hx).takeUntil y hy = (P.path x y).1 := by
  constructor
  · intro hcons u v x y hx hy
    set p := (P.path u v).1
    set i := p.support.idxOf x
    have hi_len : i ≤ p.length := by
      have := List.idxOf_lt_length_of_mem hx
      rw [p.length_support] at this; omega
    have hxi : p.getVert i = x := p.getVert_support_idxOf hx
    have hdrop_eq : p.dropUntil x hx = (p.drop i).copy hxi rfl := Walk.dropUntil_eq_drop p hx
    set q := p.dropUntil x hx
    set k := q.support.idxOf y
    have hq_len : k ≤ q.length := by
      have := List.idxOf_lt_length_of_mem hy
      rw [q.length_support] at this; omega
    have hyk : q.getVert k = y := q.getVert_support_idxOf hy
    have hql : q.length = p.length - i := by rw [hdrop_eq, Walk.length_copy, Walk.drop_length]
    have hk_len : i + k ≤ p.length := by omega
    have hpk : p.getVert (i + k) = y := by
      rw [← p.drop_getVert i k]
      have hq_vert : (p.drop i).getVert k = q.getVert k := by rw [hdrop_eq]; simp
      exact hq_vert.trans hyk
    have hvi : (p.take (i + k)).getVert i = x := by
      rw [Walk.take_getVert, min_eq_right (Nat.le_add_right i k), hxi]
    have hsub := congrArg (fun w ↦ w.copy hvi hpk)
      (hcons u v i (i + k) (Nat.le_add_right i k) hk_len)
    rw [path_copy_eq_of_eq P hvi hpk] at hsub
    rw [← hsub]
    apply Walk.ext_support
    have hk_eq : k = (p.support.drop i).idxOf y := by
      simp only [k, q, hdrop_eq, Walk.support_copy, Walk.drop_support_eq_support_drop_min,
        min_eq_left hi_len]
    change (q.takeUntil y hy).support = (((p.take (i + k)).drop i).copy hvi hpk).support
    rw [Walk.takeUntil_eq_take, Walk.support_copy, Walk.support_take, hdrop_eq, Walk.support_copy,
      Walk.drop_support_eq_support_drop_min, min_eq_left hi_len, Walk.support_copy,
      Walk.drop_support_eq_support_drop_min, Walk.take_length, min_eq_left hk_len,
      min_eq_left (Nat.le_add_right i k), Walk.support_take, List.drop_take, ← hk_eq]
    congr 1; omega
  · intro h u v i j hij hj
    obtain ⟨hx, hy, heq⟩ :=
      walk_take_drop_eq_dropUntil_takeUntil (P.path u v).1 hij hj (P.path u v).2
    have hsub := h u v ((P.path u v).1.getVert i) ((P.path u v).1.getVert j) hx hy
    have hvi : ((P.path u v).1.take j).getVert i = (P.path u v).1.getVert i := by
      rw [Walk.take_getVert, min_eq_right hij]
    have hcopy : (((P.path u v).1.take j).drop i).copy hvi rfl =
        (P.path ((P.path u v).1.getVert i) ((P.path u v).1.getVert j)).1 := heq.trans hsub
    have hrhs : (P.path (((P.path u v).1.take j).getVert i) ((P.path u v).1.getVert j)).1 =
        (P.path ((P.path u v).1.getVert i) ((P.path u v).1.getVert j)).1.copy hvi.symm rfl :=
      (path_copy_eq_of_eq P hvi.symm rfl).symm
    rw [hrhs, ← hcopy]
    apply Walk.ext_support
    simp

/-- The total weight of a walk `p` with respect to an edge-weight function `w : Sym2 V → ℝ`. -/
@[expose]
def walkWeight {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.darts.map fun d ↦ w s(d.fst, d.snd)).sum

lemma walkWeight_def {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    walkWeight w p = (p.darts.map fun d ↦ w s(d.fst, d.snd)).sum := rfl

@[simp]
lemma walkWeight_nil {G : SimpleGraph V} (w : Sym2 V → ℝ) (u : V) :
    walkWeight w (Walk.nil : G.Walk u u) = 0 := rfl

@[simp]
lemma walkWeight_cons {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v z : V} (h : G.Adj u v)
    (p : G.Walk v z) :
    walkWeight w (Walk.cons h p) = w s(u, v) + walkWeight w p := rfl

@[simp]
lemma walkWeight_copy {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkWeight w (p.copy hu hv) = walkWeight w p := by
  subst hu; subst hv; rfl

lemma walkWeight_append {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  simp [walkWeight, Walk.darts_append]

lemma walkWeight_reverse {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    walkWeight w p.reverse = walkWeight w p := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    rw [Walk.reverse_cons, walkWeight_append, ih, walkWeight_cons, walkWeight_cons,
      walkWeight_nil, add_zero, Sym2.eq_swap, add_comm]

lemma walkWeight_nonneg {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {u v : V} (p : G.Walk u v) :
    0 ≤ walkWeight w p := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    rw [walkWeight_cons]
    exact add_nonneg (hw s(x, y) h) ih

lemma walkWeight_add {G : SimpleGraph V} (w₁ w₂ : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    walkWeight (fun e ↦ w₁ e + w₂ e) p = walkWeight w₁ p + walkWeight w₂ p := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    simp only [walkWeight_cons, ih]; ring

lemma walkWeight_sum {G : SimpleGraph V} {ι : Type*} (s : Finset ι) (f : ι → Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) :
    walkWeight (fun e ↦ ∑ i ∈ s, f i e) p = ∑ i ∈ s, walkWeight (f i) p := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    simp only [walkWeight_cons, ih, Finset.sum_add_distrib]

lemma walkWeight_map {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (w : Sym2 W → ℝ) {u v : V} (p : G.Walk u v) :
    walkWeight w (p.map f) = walkWeight (fun e ↦ w (Sym2.map f e)) p := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    simp only [Walk.map_cons, walkWeight_cons, ih, Sym2.map_mk]

/-- A path system `P` is *metrizable* if there exists a strictly positive edge-weight function
`w : Sym2 V → ℝ` such that every designated path `P_{u,v}` minimizes `walkWeight w` among all
simple paths from `u` to `v`. -/
@[expose]
def PathSystem.IsMetrizable {G : SimpleGraph V} (P : PathSystem G) : Prop :=
  ∃ w : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < w e) ∧
    ∀ (u v : V) (q : G.Path u v), walkWeight w (P.path u v).1 ≤ walkWeight w q.1

lemma PathSystem.isMetrizable_def {G : SimpleGraph V} (P : PathSystem G) :
    P.IsMetrizable =
      (∃ w : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < w e) ∧
        ∀ (u v : V) (q : G.Path u v), walkWeight w (P.path u v).1 ≤ walkWeight w q.1) := rfl

lemma PathSystem.isMetrizable_iff {G : SimpleGraph V} (P : PathSystem G) :
    P.IsMetrizable ↔
      ∃ w : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < w e) ∧
        ∀ (u v : V) (q : G.Path u v), walkWeight w (P.path u v).1 ≤ walkWeight w q.1 := Iff.rfl

/-- A partition `V = A ⊔ B` with `A, B ≠ ∅` is a *reduction* of `P` if every designated path
between vertices of `A` remains inside `A`, and every designated path between vertices of `B`
remains inside `B`. -/
@[expose]
def PathSystem.IsReduction {G : SimpleGraph V} (P : PathSystem G) (A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = Set.univ ∧ A.Nonempty ∧ B.Nonempty ∧
    (∀ u ∈ A, ∀ v ∈ A, ∀ x ∈ (P.path u v).1.support, x ∈ A) ∧
    (∀ u ∈ B, ∀ v ∈ B, ∀ x ∈ (P.path u v).1.support, x ∈ B)

lemma PathSystem.isReduction_def {G : SimpleGraph V} (P : PathSystem G) (A B : Set V) :
    P.IsReduction A B =
      (Disjoint A B ∧ A ∪ B = Set.univ ∧ A.Nonempty ∧ B.Nonempty ∧
        (∀ u ∈ A, ∀ v ∈ A, ∀ x ∈ (P.path u v).1.support, x ∈ A) ∧
        (∀ u ∈ B, ∀ v ∈ B, ∀ x ∈ (P.path u v).1.support, x ∈ B)) := rfl

lemma PathSystem.isReduction_iff {G : SimpleGraph V} (P : PathSystem G) (A B : Set V) :
    P.IsReduction A B ↔
      Disjoint A B ∧ A ∪ B = Set.univ ∧ A.Nonempty ∧ B.Nonempty ∧
        (∀ u ∈ A, ∀ v ∈ A, ∀ x ∈ (P.path u v).1.support, x ∈ A) ∧
        (∀ u ∈ B, ∀ v ∈ B, ∀ x ∈ (P.path u v).1.support, x ∈ B) := Iff.rfl

/-- A path system is *irreducible* if it admits no reduction `V = A ⊔ B`. -/
@[expose]
def PathSystem.IsIrreducible {G : SimpleGraph V} (P : PathSystem G) : Prop :=
  ¬ ∃ A B : Set V, P.IsReduction A B

lemma PathSystem.isIrreducible_def {G : SimpleGraph V} (P : PathSystem G) :
    P.IsIrreducible = (¬ ∃ A B : Set V, P.IsReduction A B) := rfl

lemma PathSystem.isIrreducible_iff {G : SimpleGraph V} (P : PathSystem G) :
    P.IsIrreducible ↔ ¬ ∃ A B : Set V, P.IsReduction A B := Iff.rfl

end Definitions

section WalkFromSupport

private def walkOfListAux {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (t : List V) (v : V),
      (u :: t).IsChain G.Adj → (u :: t).getLast (List.cons_ne_nil u t) = v → G.Walk u v
  | u, [], _v, _, hlast => (List.getLast_singleton (List.cons_ne_nil u []) ▸ hlast) ▸ Walk.nil
  | _u, w :: t, v, hchain, hlast =>
    Walk.cons (List.isChain_cons_cons.mp hchain).1
      (walkOfListAux w t v (List.isChain_cons_cons.mp hchain).2 hlast)

private lemma walkOfListAux_support {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (t : List V) (v : V) (hchain : (u :: t).IsChain G.Adj)
      (hlast : (u :: t).getLast (List.cons_ne_nil u t) = v),
      (walkOfListAux u t v hchain hlast).support = u :: t
  | u, [], v, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast; rfl
  | u, w :: t, v, hchain, hlast => by
    unfold walkOfListAux
    rw [Walk.support_cons]
    congr 1
    exact walkOfListAux_support w t v (List.isChain_cons_cons.mp hchain).2 hlast

private def walkOfList {V : Type*} {G : SimpleGraph V} (l : List V) (u v : V)
    (hne : l ≠ []) (hhead : l.head hne = u) (hlast : l.getLast hne = v)
    (hchain : l.IsChain G.Adj) : G.Walk u v :=
  match l, hne, hhead, hlast, hchain with
  | x :: t, _, hhead, hlast, hchain =>
    (hhead : x = u) ▸ walkOfListAux x t v hchain hlast

private lemma walkOfList_support {V : Type*} {G : SimpleGraph V} (l : List V) (u v : V)
    (hne : l ≠ []) (hhead : l.head hne = u) (hlast : l.getLast hne = v)
    (hchain : l.IsChain G.Adj) :
    (walkOfList l u v hne hhead hlast hchain).support = l := by
  cases l with
  | nil => contradiction
  | cons x t =>
    simp only [List.head_cons] at hhead
    subst hhead
    exact walkOfListAux_support x t v hchain hlast

end WalkFromSupport

section PetersenExample

/-! ### Reducible Non-Metrizable Path System on the Petersen Graph (``) -/

private abbrev PetV := Fin 5 × Bool

private def petSupportHalf : PetV → PetV → List PetV
  | (i, false), (j, false) =>
    if j = i then [(i, false)]
    else if j = i + 1 then [(i, false), (i + 1, false)]
    else if j = i - 1 then [(i, false), (i - 1, false)]
    else if j = i + 2 then [(i, false), (i + 1, false), (i + 2, false)]
    else [(i, false), (i - 1, false), (i - 2, false)]
  | (i, true), (j, true) =>
    if j = i then [(i, true)]
    else if j = i + 2 then [(i, true), (i + 2, true)]
    else if j = i - 2 then [(i, true), (i - 2, true)]
    else if j = i + 1 then [(i, true), (i - 2, true), (i + 1, true)]
    else [(i, true), (i + 2, true), (i - 1, true)]
  | (i, false), (j, true) =>
    if j = i then [(i, false), (i, true)]
    else if j = i + 1 then [(i, false), (i - 1, false), (i - 1, true), (i + 1, true)]
    else if j = i - 1 then [(i, false), (i - 1, false), (i - 1, true)]
    else if j = i + 2 then [(i, false), (i, true), (i + 2, true)]
    else [(i, false), (i, true), (i - 2, true)]
  | (_, true), (_, false) => []

private def petSupport : PetV → PetV → List PetV
  | (i, true), (j, false) => (petSupportHalf (j, false) (i, true)).reverse
  | u, v => petSupportHalf u v

private lemma petSupport_ne_nil (u v : PetV) : petSupport u v ≠ [] := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> decide

private lemma petSupport_head (u v : PetV) :
    (petSupport u v).head (petSupport_ne_nil u v) = u := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> decide

private lemma petSupport_getLast (u v : PetV) :
    (petSupport u v).getLast (petSupport_ne_nil u v) = v := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> decide

private lemma petSupport_isChain (u v : PetV) :
    (petSupport u v).IsChain petersenGraph.Adj := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> decide

private lemma petSupport_nodup (u v : PetV) : (petSupport u v).Nodup := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> decide

private lemma petSupport_self (u : PetV) : petSupport u u = [u] := by
  rcases u with ⟨i, b⟩; cases b <;> fin_cases i <;> decide

private lemma petSupport_symm (u v : PetV) : petSupport v u = (petSupport u v).reverse := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> decide

private def petWalk (u v : PetV) : petersenGraph.Walk u v :=
  walkOfList (petSupport u v) u v (petSupport_ne_nil u v)
    (petSupport_head u v) (petSupport_getLast u v) (petSupport_isChain u v)

@[simp]
private lemma petWalk_support (u v : PetV) : (petWalk u v).support = petSupport u v :=
  walkOfList_support _ _ _ _ _ _ _

/-- The reducible non-metrizable path system on `SimpleGraph.petersenGraph` (`Fin 5 × Bool`),
where pairs inside the outer 5-cycle `(i, false)` or inside the inner pentagram `(i, true)`
use paths remaining inside their respective 5-cycles, and the five exceptional pairs
`((i, false), (i + 1, true))` use the five colored 3-paths of Figure 1. -/
def petersenPathSystem : PathSystem petersenGraph where
  path u v :=
    ⟨petWalk u v, (Walk.isPath_def _).mpr (by rw [petWalk_support]; exact petSupport_nodup u v)⟩
  path_self u := Subtype.ext (Walk.ext_support (by simp [petSupport_self]))
  path_symm u v := Subtype.ext (Walk.ext_support (by
    change (petWalk v u).support = (petWalk u v).reverse.support
    rw [Walk.support_reverse, petWalk_support, petWalk_support, petSupport_symm]))

private lemma petersenPathSystem_path_val (u v : PetV) :
    (petersenPathSystem.path u v).1 = petWalk u v := rfl

private lemma petSupport_length_le_four (u v : PetV) : (petSupport u v).length ≤ 4 := by
  rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> fin_cases i <;> fin_cases j <;> decide

private lemma petSupport_subpath_fin :
    ∀ (b₁ b₂ : Bool) (a b : Fin 5) (i j : Fin 4),
      i.1 ≤ j.1 → j.1 ≤ (petSupport (a, b₁) (b, b₂)).length - 1 →
      ((petSupport (a, b₁) (b, b₂)).take (j.1 + 1)).drop i.1 =
        petSupport ((petSupport (a, b₁) (b, b₂)).getD i.1 (a, b₁))
          ((petSupport (a, b₁) (b, b₂)).getD j.1 (a, b₁)) := by
  intro b₁ b₂ a
  cases b₁ <;> cases b₂ <;> fin_cases a <;> decide

private lemma petSupport_subpath (u v : PetV) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ (petSupport u v).length - 1) :
    ((petSupport u v).take (j + 1)).drop i =
      petSupport ((petSupport u v).getD i u) ((petSupport u v).getD j u) := by
  have hlen : (petSupport u v).length ≤ 4 := petSupport_length_le_four u v
  have hj4 : j < 4 := by omega
  have hi4 : i < 4 := by omega
  rcases u with ⟨a, b₁⟩; rcases v with ⟨b, b₂⟩
  exact petSupport_subpath_fin b₁ b₂ a b ⟨i, hi4⟩ ⟨j, hj4⟩ hij hj

/-- The Petersen graph path system `petersenPathSystem` is consistent. -/
theorem petersenPathSystem_isConsistent : petersenPathSystem.IsConsistent := by
  intro u v i j hij hj
  simp only [petersenPathSystem_path_val] at hj ⊢
  apply Walk.ext_support
  have hlen : (petWalk u v).length + 1 = (petSupport u v).length := by
    rw [← Walk.length_support, petWalk_support]
  have hj' : j ≤ (petSupport u v).length - 1 := by omega
  have htake_drop : (((petWalk u v).take j).drop i).support =
      ((petSupport u v).take (j + 1)).drop i := by
    rw [Walk.drop_support_eq_support_drop_min, Walk.support_take, Walk.take_length,
      petWalk_support, min_eq_left hj, min_eq_left hij]
  have hi_vert : ((petWalk u v).take j).getVert i = (petSupport u v).getD i u := by
    have hlt : i < (petSupport u v).length := by omega
    rw [Walk.take_getVert, Nat.min_eq_right hij,
      Walk.getVert_eq_support_getElem _ (hij.trans hj)]
    simp only [petWalk_support]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  have hj_vert : (petWalk u v).getVert j = (petSupport u v).getD j u := by
    have hlt : j < (petSupport u v).length := by omega
    rw [Walk.getVert_eq_support_getElem _ hj]
    simp only [petWalk_support]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  rw [htake_drop, petWalk_support, hi_vert, hj_vert]
  exact petSupport_subpath u v i j hij hj'

private lemma petSupport_closed_false :
    ∀ (i j : Fin 5), ∀ x ∈ petSupport (i, false) (j, false), x.2 = false := by
  decide

private lemma petSupport_closed_true :
    ∀ (i j : Fin 5), ∀ x ∈ petSupport (i, true) (j, true), x.2 = true := by
  decide

/-- The partition of the Petersen graph into outer 5-cycle vertices `A = {(i, false)}` and
inner pentagram vertices `B = {(i, true)}` is a reduction of `petersenPathSystem`. -/
theorem petersenPathSystem_isReduction :
    petersenPathSystem.IsReduction {v : Fin 5 × Bool | v.2 = false}
      {v : Fin 5 × Bool | v.2 = true} := by
  refine ⟨?_, ?_, ⟨(0, false), rfl⟩, ⟨(0, true), rfl⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx1 hx2; simp_all
  · ext ⟨i, b⟩; cases b <;> simp
  · intro u hu v hv x hx
    rw [petersenPathSystem_path_val, petWalk_support] at hx
    rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
    cases b₁ <;> cases b₂ <;> simp at hu hv
    exact petSupport_closed_false i j x hx
  · intro u hu v hv x hx
    rw [petersenPathSystem_path_val, petWalk_support] at hx
    rcases u with ⟨i, b₁⟩; rcases v with ⟨j, b₂⟩
    cases b₁ <;> cases b₂ <;> simp at hu hv
    exact petSupport_closed_true i j x hx

/-- Consequently, `petersenPathSystem` is not irreducible. -/
theorem not_petersenPathSystem_isIrreducible : ¬ petersenPathSystem.IsIrreducible :=
  fun h ↦ h ⟨_, _, petersenPathSystem_isReduction⟩

private lemma pet_adj_outer (i : Fin 5) : petersenGraph.Adj (i, false) (i + 1, false) := by
  rw [petersenGraph_adj]; left; rfl

private lemma pet_adj_inner (i : Fin 5) : petersenGraph.Adj (i, true) (i + 2, true) := by
  rw [petersenGraph_adj]; dsimp; left; rfl

private lemma pet_adj_spoke (i : Fin 5) : petersenGraph.Adj (i, false) (i, true) := by
  rw [petersenGraph_adj]

private lemma walkWeight_of_three_edges {u v x y : PetV}
    (h1 : petersenGraph.Adj u x) (h2 : petersenGraph.Adj x y) (h3 : petersenGraph.Adj y v)
    (w : Sym2 PetV → ℝ) (p : petersenGraph.Walk u v) (hp : p.support = [u, x, y, v]) :
    walkWeight w p = w s(u, x) + w s(x, y) + w s(y, v) := by
  have hwalk : p = Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)) := by
    apply Walk.ext_support; simp [hp]
  rw [hwalk, walkWeight_cons, walkWeight_cons, walkWeight_cons, walkWeight_nil, add_zero,
    add_assoc]

private lemma petWalk_exceptional_weight (w : Sym2 PetV → ℝ) (i : Fin 5) :
    walkWeight w (petersenPathSystem.path (i, false) (i + 1, true)).1 =
      w s((i, false), (i - 1, false)) + w s((i - 1, false), (i - 1, true)) +
        w s((i - 1, true), (i + 1, true)) := by
  have hsupp : (petersenPathSystem.path (i, false) (i + 1, true)).1.support =
      [(i, false), (i - 1, false), (i - 1, true), (i + 1, true)] := by
    rw [petersenPathSystem_path_val, petWalk_support]
    fin_cases i <;> decide
  have h3 : petersenGraph.Adj (i - 1, true) (i + 1, true) := by
    have h := pet_adj_inner (i - 1)
    have heq : (i - 1) + 2 = i + 1 := by fin_cases i <;> rfl
    rwa [heq] at h
  have h1 : petersenGraph.Adj (i, false) (i - 1, false) := by
    have h := (pet_adj_outer (i - 1)).symm
    have heq : (i - 1 : Fin 5) + 1 = i := sub_add_cancel i 1
    rwa [heq] at h
  exact walkWeight_of_three_edges h1 (pet_adj_spoke (i - 1)) h3 w _ hsupp

/-- The path system `petersenPathSystem` is not metrizable: summing the five exceptional 3-path
inequalities `w(P_{(i, false), (i + 1, true)}) ≤ w(Q_i)` against the two-edge paths
`Q_i = ((i, false), (i + 1, false), (i + 1, true))` yields a strict contradiction for any
positive edge-weight function `w`. -/
theorem not_petersenPathSystem_isMetrizable : ¬ petersenPathSystem.IsMetrizable := by
  rintro ⟨w, hw_pos, hw_min⟩
  let altWalk : ∀ i : Fin 5, petersenGraph.Walk (i, false) (i + 1, true) := fun i ↦
    Walk.cons (pet_adj_outer i) (Walk.cons (pet_adj_spoke (i + 1)) Walk.nil)
  have altIsPath : ∀ i : Fin 5, (altWalk i).IsPath := fun i ↦ by
    rw [Walk.isPath_def]
    simp only [altWalk, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true,
      and_true, List.nodup_nil]
    intro h
    exact (by fin_cases i <;> decide : i ≠ i + 1) h
  have h_ineq : ∀ i : Fin 5,
      w s((i, false), (i - 1, false)) + w s((i - 1, false), (i - 1, true)) +
        w s((i - 1, true), (i + 1, true)) ≤
      w s((i, false), (i + 1, false)) + w s((i + 1, false), (i + 1, true)) := by
    intro i
    have h := hw_min (i, false) (i + 1, true) ⟨altWalk i, altIsPath i⟩
    rw [petWalk_exceptional_weight] at h
    simpa [altWalk, walkWeight_cons, walkWeight_nil] using h
  have h0 := h_ineq 0
  have h1 := h_ineq 1
  have h2 := h_ineq 2
  have h3 := h_ineq 3
  have h4 := h_ineq 4
  have hsub0 : (0 - 1 : Fin 5) = 4 := rfl
  have hsub1 : (1 - 1 : Fin 5) = 0 := rfl
  have hsub2 : (2 - 1 : Fin 5) = 1 := rfl
  have hsub3 : (3 - 1 : Fin 5) = 2 := rfl
  have hsub4 : (4 - 1 : Fin 5) = 3 := rfl
  have hadd0 : (0 + 1 : Fin 5) = 1 := rfl
  have hadd1 : (1 + 1 : Fin 5) = 2 := rfl
  have hadd2 : (2 + 1 : Fin 5) = 3 := rfl
  have hadd3 : (3 + 1 : Fin 5) = 4 := rfl
  have hadd4 : (4 + 1 : Fin 5) = 0 := rfl
  have hsym : ∀ a b : Fin 5,
      s((a, false), (b, false)) = s((b, false), (a, false)) := fun _ _ ↦ Sym2.eq_swap
  rw [hsub0, hadd0] at h0
  rw [hsub1, hadd1, hsym 1 0] at h1
  rw [hsub2, hadd2, hsym 2 1] at h2
  rw [hsub3, hadd3, hsym 3 2] at h3
  rw [hsub4, hadd4, hsym 4 3, hsym 4 0] at h4
  have hi0 : 0 < w s((0, true), (2, true)) := hw_pos _ (pet_adj_inner 0)
  have hi1 : 0 < w s((1, true), (3, true)) := hw_pos _ (pet_adj_inner 1)
  have hi2 : 0 < w s((2, true), (4, true)) := hw_pos _ (pet_adj_inner 2)
  have hi3 : 0 < w s((3, true), (0, true)) := hw_pos _ (pet_adj_inner 3)
  have hi4 : 0 < w s((4, true), (1, true)) := hw_pos _ (pet_adj_inner 4)
  linarith

end PetersenExample

end Papers.arxiv_2104_08770
