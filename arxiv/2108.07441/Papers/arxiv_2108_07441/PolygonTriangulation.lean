module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2108_07441.PlanarTriangleGeo
public import Papers.arxiv_2108_07441.PolygonDiagonal

import PaperLib.Combinatorics.StructuralDecomposition.PlanarCycle
import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import Papers.arxiv_2108_07441.NestedTrianglesPlanar

/-!
# Simple Polygon Triangulation and Acyclic Dual Tree

Decomposes `filledHull (polyCurve P)` for any simple Euclidean `m`-gon `P : Fin m → ℂ` (`3 ≤ m`)
into `m - 2` pairwise interior-disjoint triangles with an acyclic dual graph across internal
diagonals. Used in Theorem 5 (`GridGraphs.lean`).

## Main definitions and results

- `IsTriSide`: predicate that `s(a, b)` is one of the 3 sides of a triangle triple.
- `PolygonTriangulation`: triangulation into `m - 2` triangles with an acyclic dual graph and
  boundary/diagonal side dichotomy.
- `exists_polygonTriangulation`: every simple `m`-gon (`m ≥ 3`) admits a `PolygonTriangulation`.
-/

open Metric Set
open scoped Real

namespace Papers.arxiv_2108_07441

public section

/-! ### 3. Polygon Triangulation Structure and Acyclic Dual Tree -/

/-- Helper predicate: `s(a, b)` is one of the 3 sides of triangle `(u, v, w)`. -/
def IsTriSide {V : Type*} (t : V × V × V) (a b : V) : Prop :=
  s(a, b) = s(t.1, t.2.1) ∨ s(a, b) = s(t.2.1, t.2.2) ∨ s(a, b) = s(t.2.2, t.1)

/-- Characterization of `IsTriSide`. -/
theorem isTriSide_iff {V : Type*} {t : V × V × V} {a b : V} :
    IsTriSide t a b ↔
      s(a, b) = s(t.1, t.2.1) ∨ s(a, b) = s(t.2.1, t.2.2) ∨ s(a, b) = s(t.2.2, t.1) :=
  Iff.rfl

/-- A triangulation of a simple Euclidean `m`-gon `P : Fin m → ℂ` (`3 ≤ m`) into `m - 2` pairwise
interior-disjoint triangles covering `filledHull (polyCurve P)`, equipped with an acyclic dual
graph whose edges correspond to shared internal diagonals. -/
structure PolygonTriangulation {m : ℕ} (hm : 3 ≤ m) (P : Fin m → ℂ) where
  /-- The `m - 2` triangles as ordered triples of polygon vertex indices. -/
  tris : Fin (m - 2) → Fin m × Fin m × Fin m
  /-- Every triangle is non-degenerate (`cross2D ≠ 0`). -/
  cross_ne : ∀ t, SimpleGraph.cross2D (P (tris t).2.1 - P (tris t).1)
    (P (tris t).2.2 - P (tris t).1) ≠ 0
  /-- Distinct triangles have disjoint open Euclidean interiors. -/
  pairwise_disjoint : Pairwise fun t₁ t₂ ↦
    Disjoint (openTriangle (P (tris t₁).1) (P (tris t₁).2.1) (P (tris t₁).2.2))
      (openTriangle (P (tris t₂).1) (P (tris t₂).2.1) (P (tris t₂).2.2))
  /-- Every open triangle lies inside `jordanInside (polyCurve hm P)`. -/
  subset_inside : ∀ t,
    openTriangle (P (tris t).1) (P (tris t).2.1) (P (tris t).2.2) ⊆
      TauCeti.jordanInside (polyCurve hm P)
  /-- The closed triangles cover `filledHull (polyCurve hm P)`. -/
  cover_filledHull : TauCeti.filledHull (polyCurve hm P) ⊆
    ⋃ t : Fin (m - 2), convexHull ℝ ({P (tris t).1, P (tris t).2.1, P (tris t).2.2} : Set ℂ)
  /-- The dual graph on the `m - 2` triangles. -/
  dual : SimpleGraph (Fin (m - 2))
  /-- The dual graph is acyclic (a tree). -/
  dual_acyclic : dual.IsAcyclic
  /-- Every boundary edge of `P` is a side of at least one triangle. -/
  boundary_exists : ∀ a b : Fin m, (polyCycleGraph m).Adj a b →
    ∃ t : Fin (m - 2), IsTriSide (tris t) a b
  /-- Side dichotomy: every side `s(a, b)` of a triangle `t` is either a boundary edge belonging to
  the unique triangle `t`, or an internal diagonal lying in `jordanInside` and shared with a
  dual-adjacent triangle `t' ≠ t`. -/
  side_dichotomy : ∀ (t : Fin (m - 2)) (a b : Fin m), IsTriSide (tris t) a b →
    ((polyCycleGraph m).Adj a b ∧
      ∀ t' : Fin (m - 2), IsTriSide (tris t') a b → t' = t) ∨
    (¬ (polyCycleGraph m).Adj a b ∧
      openSegment ℝ (P a) (P b) ⊆ TauCeti.jordanInside (polyCurve hm P) ∧
      ∃ t' : Fin (m - 2), t' ≠ t ∧ dual.Adj t t' ∧ IsTriSide (tris t') a b)

/-- Gluing two acyclic simple graphs `G₁` on `α` and `G₂` on `β` along a single bridge edge
`(Sum.inl x₁, Sum.inr x₂)` produces an acyclic simple graph on `α ⊕ β`. -/
private def glueBridgeGraph {α β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    (x₁ : α) (x₂ : β) : SimpleGraph (α ⊕ β) where
  Adj u v := match u, v with
    | Sum.inl a, Sum.inl b => G₁.Adj a b
    | Sum.inr a, Sum.inr b => G₂.Adj a b
    | Sum.inl a, Sum.inr b => a = x₁ ∧ b = x₂
    | Sum.inr a, Sum.inl b => a = x₂ ∧ b = x₁
  symm := ⟨fun u v ↦ by
    cases u <;> cases v <;> simp only [and_comm]
    · exact fun h ↦ h.symm
    · exact fun h ↦ h
    · exact fun h ↦ h
    · exact fun h ↦ h.symm⟩
  loopless := ⟨fun u ↦ by
    cases u
    · exact G₁.loopless.irrefl _
    · exact G₂.loopless.irrefl _⟩

private lemma isAcyclic_glueBridgeGraph {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (h1 : G₁.IsAcyclic) (h2 : G₂.IsAcyclic) (x₁ : α) (x₂ : β) :
    (glueBridgeGraph G₁ G₂ x₁ x₂).IsAcyclic := by
  set G := glueBridgeGraph G₁ G₂ x₁ x₂
  -- Helper: any walk in `G` that uses no bridge edges stays entirely on its starting side and
  -- lifts to a walk in `G₁` or `G₂` of the same length!
  have hliftL : ∀ {a b : α} (p : G.Walk (Sum.inl a) (Sum.inl b)),
      s(Sum.inl x₁, Sum.inr x₂) ∉ p.edges →
      ∃ q : G₁.Walk a b, q.length = p.length ∧
        q.edges.map (Sym2.map Sum.inl) = p.edges ∧ q.support.map Sum.inl = p.support := by
    intro a b p hno
    have haux : ∀ {u v : α ⊕ β} (p : G.Walk u v), s(Sum.inl x₁, Sum.inr x₂) ∉ p.edges →
        ∀ {a b : α}, u = Sum.inl a → v = Sum.inl b →
        ∃ q : G₁.Walk a b, q.length = p.length ∧
          q.edges.map (Sym2.map Sum.inl) = p.edges ∧ q.support.map Sum.inl = p.support := by
      intro u v p
      induction p with
      | nil =>
        intro _ a b ha hb; subst ha; injection hb with h; subst h
        exact ⟨.nil, rfl, rfl, rfl⟩
      | @cons u w v huw rest ih =>
        intro hno a b ha hb
        subst ha
        have hnot_head : s(Sum.inl a, w) ≠ s(Sum.inl x₁, Sum.inr x₂) :=
          fun h ↦ hno (h ▸ List.mem_cons_self)
        have hnot_tail : s(Sum.inl x₁, Sum.inr x₂) ∉ rest.edges :=
          fun h ↦ hno (List.mem_cons_of_mem _ h)
        cases w with
        | inl c =>
          obtain ⟨q, hlen, hedges, hsupp⟩ := ih hnot_tail rfl hb
          have hadj : G₁.Adj a c := huw
          exact ⟨.cons hadj q,
            by rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hlen],
            by rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
              hedges]; rfl,
            by rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons,
              hsupp]⟩
        | inr d =>
          rcases huw with ⟨rfl, rfl⟩
          exact absurd rfl hnot_head
    exact haux p hno rfl rfl
  have hliftR : ∀ {a b : β} (p : G.Walk (Sum.inr a) (Sum.inr b)),
      s(Sum.inl x₁, Sum.inr x₂) ∉ p.edges →
      ∃ q : G₂.Walk a b, q.length = p.length ∧
        q.edges.map (Sym2.map Sum.inr) = p.edges ∧ q.support.map Sum.inr = p.support := by
    intro a b p hno
    have haux : ∀ {u v : α ⊕ β} (p : G.Walk u v), s(Sum.inl x₁, Sum.inr x₂) ∉ p.edges →
        ∀ {a b : β}, u = Sum.inr a → v = Sum.inr b →
        ∃ q : G₂.Walk a b, q.length = p.length ∧
          q.edges.map (Sym2.map Sum.inr) = p.edges ∧ q.support.map Sum.inr = p.support := by
      intro u v p
      induction p with
      | nil =>
        intro _ a b ha hb; subst ha; injection hb with h; subst h
        exact ⟨.nil, rfl, rfl, rfl⟩
      | @cons u w v huw rest ih =>
        intro hno a b ha hb
        subst ha
        have hnot_head : s(Sum.inr a, w) ≠ s(Sum.inl x₁, Sum.inr x₂) :=
          fun h ↦ hno (h ▸ List.mem_cons_self)
        have hnot_tail : s(Sum.inl x₁, Sum.inr x₂) ∉ rest.edges :=
          fun h ↦ hno (List.mem_cons_of_mem _ h)
        cases w with
        | inl c =>
          rcases huw with ⟨rfl, rfl⟩
          exact absurd Sym2.eq_swap hnot_head
        | inr d =>
          obtain ⟨q, hlen, hedges, hsupp⟩ := ih hnot_tail rfl hb
          have hadj : G₂.Adj a d := huw
          exact ⟨.cons hadj q,
            by rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hlen],
            by rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
              hedges]; rfl,
            by rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons,
              hsupp]⟩
    exact haux p hno rfl rfl
  -- Any walk from `Sum.inl a` to `Sum.inr b` MUST use the bridge edge `s(Sum.inl x₁, Sum.inr x₂)`!
  have hcross : ∀ {u v : α ⊕ β} (p : G.Walk u v),
      (u.isLeft ≠ v.isLeft) → s(Sum.inl x₁, Sum.inr x₂) ∈ p.edges := by
    intro u v p
    induction p with
    | nil => intro h; exact absurd rfl h
    | @cons u w v huw rest ih =>
      intro hne
      by_cases hside : u.isLeft = w.isLeft
      · exact List.mem_cons_of_mem _ (ih (hside ▸ hne))
      · cases u <;> cases w
        · simp at hside
        · rcases huw with ⟨rfl, rfl⟩; exact List.mem_cons_self
        · rcases huw with ⟨rfl, rfl⟩; rw [Sym2.eq_swap]; exact List.mem_cons_self
        · simp at hside
  -- Any closed trail `c` CANNOT use the bridge edge (because removing the first occurrence of the
  -- bridge edge would yield a walk between `Sum.inl x₁` and `Sum.inr x₂` avoiding the bridge.
  intro u c hc
  have hno_bridge : s(Sum.inl x₁, Sum.inr x₂) ∉ c.edges := by
    intro hmem
    -- Split `c` into `p1.append (.cons hbr p2)` at the occurrence of `s(Sum.inl x₁, Sum.inr x₂)`:
    -- Since `c.IsTrail`, `s(Sum.inl x₁, Sum.inr x₂)` appears ONLY ONCE in `c.edges`!
    -- Therefore `(p2.append p1)` connects `Sum.inl x₁` and `Sum.inr x₂` avoiding the bridge.
    have htr : c.IsTrail := hc.isTrail
    have hsplit : ∀ {a b : α ⊕ β} (w : G.Walk a b), w.IsTrail →
        s(Sum.inl x₁, Sum.inr x₂) ∈ w.edges →
        ∃ (e₁ e₂ : α ⊕ β) (p₁ : G.Walk a e₁) (p₂ : G.Walk e₂ b),
          e₁.isLeft ≠ e₂.isLeft ∧
          s(Sum.inl x₁, Sum.inr x₂) ∉ p₁.edges ∧ s(Sum.inl x₁, Sum.inr x₂) ∉ p₂.edges := by
      intro a b w
      induction w with
      | nil => intro _ hm; simp at hm
      | @cons a m b ham rest ih =>
        intro htr hm
        rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons] at htr
        rcases List.mem_cons.mp hm with heq | htail
        · have hne : a.isLeft ≠ m.isLeft := by
            cases a <;> cases m
            · exfalso; rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            · simp
            · simp
            · exfalso; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          exact ⟨a, m, .nil, rest, hne, by simp, heq ▸ htr.1⟩
        · have htr' : rest.IsTrail := ⟨htr.2⟩
          obtain ⟨e₁, e₂, p₁, p₂, hne, hno1, hno2⟩ := ih htr' htail
          have hne_head : s(a, m) ≠ s(Sum.inl x₁, Sum.inr x₂) := fun h ↦ htr.1 (h ▸ htail)
          exact ⟨e₁, e₂, .cons ham p₁, p₂, hne,
            by
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
              exact ⟨hne_head.symm, hno1⟩,
            hno2⟩
    obtain ⟨e₁, e₂, p₁, p₂, hne, hno1, hno2⟩ := hsplit c htr hmem
    have hmem_comb := hcross (p₂.append p₁) hne.symm
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at hmem_comb
    exact hmem_comb.elim hno2 hno1
  cases u with
  | inl a =>
    obtain ⟨q, hlen, hedges, hsupp⟩ := hliftL c hno_bridge
    have htr : q.IsTrail := ⟨List.Nodup.of_map _ (hedges ▸ hc.edges_nodup)⟩
    have hne : q ≠ .nil := by
      intro h; rw [h] at hlen
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at hlen
    have hnd : q.support.tail.Nodup := List.Nodup.of_map Sum.inl
      (by rw [List.map_tail, hsupp]; exact hc.support_nodup)
    exact h1 q ⟨⟨htr, hne⟩, hnd⟩
  | inr b =>
    obtain ⟨q, hlen, hedges, hsupp⟩ := hliftR c hno_bridge
    have htr : q.IsTrail := ⟨List.Nodup.of_map _ (hedges ▸ hc.edges_nodup)⟩
    have hne : q ≠ .nil := by
      intro h; rw [h] at hlen
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at hlen
    have hnd : q.support.tail.Nodup := List.Nodup.of_map Sum.inr
      (by rw [List.map_tail, hsupp]; exact hc.support_nodup)
    exact h2 q ⟨⟨htr, hne⟩, hnd⟩

/-! ### 4. Splitting a Simple Polygon Along an Interior Diagonal and Existence of Triangulation -/

private lemma mem_edges_walk_iff_exists_idx {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (e : Sym2 V),
      e ∈ p.edges ↔
        ∃ (j : ℕ) (hj : j + 1 < p.support.length), e = s(p.support[j], p.support[j + 1])
  | _, _, .nil, _ => by simp
  | u, _, .cons (v := w) huv rest, e => by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, mem_edges_walk_iff_exists_idx rest]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · refine ⟨0, by simp, ?_⟩
        cases rest <;> simp
      · exact ⟨j + 1, by simp at hj ⊢; omega, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; cases rest <;> simp
      | succ j' => right; exact ⟨j', by simp at hj ⊢; omega, by simp⟩

/-- Splitting a simple `m`-gon (`m ≥ 4`) along an interior diagonal `(0, k)` (`2 ≤ k ≤ m - 2`)
yields two simple sub-polygons whose filled hulls union to the original and whose open interiors
are disjoint subsets of the original interior. -/
private lemma polyCycle_split_crosscut {m : ℕ} (hm : 3 ≤ m) (hm4 : 4 ≤ m) {Q : Fin m → ℂ}
    (hQ : (polyCycleGraph m).IsPlanarDrawing Q (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)))
    (k : Fin m) (hk_range : 2 ≤ k.val ∧ k.val ≤ m - 2)
    (hdiagQ : openSegment ℝ (Q ⟨0, by omega⟩) (Q k) ⊆ TauCeti.jordanInside (polyCurve hm Q)) :
    let m₁ : ℕ := k.val + 1
    let m₂ : ℕ := m - k.val + 1
    let ι₁ : Fin m₁ → Fin m := fun i ↦ ⟨i.val, by have := i.isLt; have := k.isLt; omega⟩
    let ι₂ : Fin m₂ → Fin m := fun i ↦
      if h : k.val + i.val < m then ⟨k.val + i.val, h⟩ else ⟨0, by omega⟩
    let Q₁ : Fin m₁ → ℂ := Q ∘ ι₁
    let Q₂ : Fin m₂ → ℂ := Q ∘ ι₂
    ((polyCycleGraph m₁).IsPlanarDrawing Q₁ (fun u v _ ↦ _root_.Path.segment (Q₁ u) (Q₁ v))) ∧
    ((polyCycleGraph m₂).IsPlanarDrawing Q₂ (fun u v _ ↦ _root_.Path.segment (Q₂ u) (Q₂ v))) ∧
    TauCeti.filledHull (polyCurve hm Q) =
      TauCeti.filledHull (polyCurve (by omega : 3 ≤ m₁) Q₁) ∪
      TauCeti.filledHull (polyCurve (by omega : 3 ≤ m₂) Q₂) ∧
    Disjoint (TauCeti.jordanInside (polyCurve (by omega : 3 ≤ m₁) Q₁))
      (TauCeti.jordanInside (polyCurve (by omega : 3 ≤ m₂) Q₂)) ∧
    TauCeti.jordanInside (polyCurve (by omega : 3 ≤ m₁) Q₁) ⊆
      TauCeti.jordanInside (polyCurve hm Q) ∧
    TauCeti.jordanInside (polyCurve (by omega : 3 ≤ m₂) Q₂) ⊆
      TauCeti.jordanInside (polyCurve hm Q) := by
  intro m₁ m₂ ι₁ ι₂ Q₁ Q₂
  have hm1_ge : 3 ≤ m₁ := by omega
  have hm2_ge : 3 ≤ m₂ := by omega
  have hι₁_inj : Function.Injective ι₁ := fun x y h ↦
    Fin.ext (by simpa [ι₁] using congrArg Fin.val h)
  have hι₂_inj : Function.Injective ι₂ := fun x y h ↦ by
    have hv := congrArg Fin.val h
    simp only [ι₂, apply_dite Fin.val] at hv
    split_ifs at hv <;> (ext; omega)
  -- Form the extended graph `G⁺ = polyCycleGraph m ⊔ edge(0, k)` which is planar under `Q`!
  let Gplus : SimpleGraph (Fin m) :=
    { Adj u v := (polyCycleGraph m).Adj u v ∨
        (u = ⟨0, by omega⟩ ∧ v = k) ∨ (u = k ∧ v = ⟨0, by omega⟩)
      symm := ⟨fun _ _ ↦ by
        rintro (h | h | h)
        · exact Or.inl h.symm
        · tauto
        · tauto⟩
      loopless := ⟨fun x ↦ by
        rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact (polyCycleGraph m).loopless.irrefl _ h
        · have := congrArg Fin.val h; dsimp at this; omega
        · have := congrArg Fin.val h; dsimp at this; omega⟩ }
  have hdiag_disj : Disjoint (openSegment ℝ (Q ⟨0, by omega⟩) (Q k)) (polyCurve hm Q) :=
    (TauCeti.disjoint_jordanInside_self _).mono_left hdiagQ
  have hGplus_draw : Gplus.IsPlanarDrawing Q (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)) := by
    have hQiff := SimpleGraph.isPlanarDrawing_iff.mp hQ
    rw [SimpleGraph.isPlanarDrawing_iff]
    have hseg_inj : ∀ u v : Fin m, u ≠ v →
        Function.Injective (_root_.Path.segment (Q u) (Q v)) := by
      intro u v huv t₁ t₂ heq
      simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] at heq
      have hne : Q v - Q u ≠ 0 := sub_ne_zero.mpr (hQiff.1.ne huv.symm)
      have h0 : ((t₁ : ℝ) - (t₂ : ℝ)) • (Q v - Q u) = 0 := by
        calc ((t₁ : ℝ) - (t₂ : ℝ)) • (Q v - Q u)
            = (1 - (t₁ : ℝ)) • Q u + (t₁ : ℝ) • Q v -
                ((1 - (t₂ : ℝ)) • Q u + (t₂ : ℝ) • Q v) := by module
          _ = 0 := sub_eq_zero.mpr heq
      rcases smul_eq_zero.mp h0 with h | h
      · exact Subtype.ext (by linarith)
      · exact absurd h hne
    have hdiag_no_v : ∀ w : Fin m, Q w ∉ openSegment ℝ (Q ⟨0, by omega⟩) (Q k) := fun w hw ↦
      Set.disjoint_left.mp hdiag_disj hw (vertex_mem_polyCurve hm Q w)
    have hdiag_no_e : ∀ u v : Fin m, (polyCycleGraph m).Adj u v →
        Disjoint (openSegment ℝ (Q ⟨0, by omega⟩) (Q k)) (openSegment ℝ (Q u) (Q v)) :=
      fun u v huv ↦ hdiag_disj.mono_right
        ((openSegment_subset_segment ℝ _ _).trans (segment_subset_polyCurve hm huv))
    refine ⟨hQiff.1, fun u v huv ↦ hseg_inj u v huv.ne,
      fun u v _ ↦ by rw [_root_.Path.range_segment, _root_.Path.range_segment, segment_symm],
      ?_, ?_⟩
    · intro u v huv w
      rw [SimpleGraph.segment_image_Ioo_eq_openSegment]
      rcases huv with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← SimpleGraph.segment_image_Ioo_eq_openSegment]; exact hQiff.2.2.2.1 h w
      · exact hdiag_no_v w
      · rw [openSegment_symm]; exact hdiag_no_v w
    · intro u v u' v' huv hu'v' hne
      rw [SimpleGraph.segment_image_Ioo_eq_openSegment,
        SimpleGraph.segment_image_Ioo_eq_openSegment]
      rcases huv with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hu'v' with h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← SimpleGraph.segment_image_Ioo_eq_openSegment,
          ← SimpleGraph.segment_image_Ioo_eq_openSegment]
        exact hQiff.2.2.2.2 h1 h2 hne
      · exact (hdiag_no_e u v h1).symm
      · rw [openSegment_symm ℝ (Q u')]; exact (hdiag_no_e u v h1).symm
      · exact hdiag_no_e u' v' h2
      · exact absurd rfl hne
      · exact absurd Sym2.eq_swap hne
      · rw [openSegment_symm ℝ (Q u)]; exact hdiag_no_e u' v' h2
      · exact absurd Sym2.eq_swap hne
      · exact absurd rfl hne
  -- Both `Q₁` and `Q₂` are planar drawings of `polyCycleGraph m₁` and `polyCycleGraph m₂`
  -- (copies of `polyCycleGraph m₁` and `polyCycleGraph m₂` inside `Gplus`!)!
  let copy1 : SimpleGraph.Copy (polyCycleGraph m₁) Gplus :=
    { toHom :=
        { toFun := ι₁
          map_rel' := fun {u v} huv ↦ by
            rw [polyCycleGraph_adj] at huv
            rcases huv with ⟨hne, h1 | h2⟩
            · by_cases hu : u.val + 1 < m₁
              · rw [Nat.mod_eq_of_lt hu] at h1
                left; rw [polyCycleGraph_adj]
                exact ⟨hι₁_inj.ne hne,
                  Or.inl (by dsimp [ι₁]; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
              · have hu_eq : u.val = k.val := by have := u.isLt; omega
                rw [show u.val + 1 = m₁ by omega, Nat.mod_self] at h1
                right; right; exact ⟨Fin.ext hu_eq, Fin.ext h1.symm⟩
            · by_cases hv : v.val + 1 < m₁
              · rw [Nat.mod_eq_of_lt hv] at h2
                left; rw [polyCycleGraph_adj]
                exact ⟨hι₁_inj.ne hne,
                  Or.inr (by dsimp [ι₁]; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
              · have hv_eq : v.val = k.val := by have := v.isLt; omega
                rw [show v.val + 1 = m₁ by omega, Nat.mod_self] at h2
                right; left; exact ⟨Fin.ext h2.symm, Fin.ext hv_eq⟩ }
      injective' := hι₁_inj }
  let copy2 : SimpleGraph.Copy (polyCycleGraph m₂) Gplus :=
    { toHom :=
        { toFun := ι₂
          map_rel' := fun {u v} huv ↦ by
            rw [polyCycleGraph_adj] at huv
            rcases huv with ⟨hne, h1 | h2⟩
            · by_cases hu : u.val + 1 < m₂
              · rw [Nat.mod_eq_of_lt hu] at h1
                left; rw [polyCycleGraph_adj]
                refine ⟨hι₂_inj.ne hne, Or.inl ?_⟩
                dsimp only [ι₂]
                have hu_lt : k.val + u.val < m := by omega
                rw [dite_eq_left hu_lt]
                by_cases hv_lt : k.val + v.val < m
                · rw [dite_eq_left hv_lt]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
                · rw [dite_eq_right hv_lt]; dsimp
                  rw [show k.val + u.val + 1 = m by omega, Nat.mod_self]
              · have hu_eq : u.val = m - k.val := by have := u.isLt; omega
                rw [show u.val + 1 = m₂ by omega, Nat.mod_self] at h1
                right; left
                refine ⟨?_, ?_⟩
                · dsimp only [ι₂]; rw [dite_eq_right (by omega)]
                · dsimp only [ι₂]; rw [dite_eq_left (by omega)]; ext; dsimp; omega
            · by_cases hv : v.val + 1 < m₂
              · rw [Nat.mod_eq_of_lt hv] at h2
                left; rw [polyCycleGraph_adj]
                refine ⟨hι₂_inj.ne hne, Or.inr ?_⟩
                dsimp only [ι₂]
                have hv_lt : k.val + v.val < m := by omega
                rw [dite_eq_left hv_lt]
                by_cases hu_lt : k.val + u.val < m
                · rw [dite_eq_left hu_lt]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
                · rw [dite_eq_right hu_lt]; dsimp
                  rw [show k.val + v.val + 1 = m by omega, Nat.mod_self]
              · have hv_eq : v.val = m - k.val := by have := v.isLt; omega
                rw [show v.val + 1 = m₂ by omega, Nat.mod_self] at h2
                right; right
                refine ⟨?_, ?_⟩
                · dsimp only [ι₂]; rw [dite_eq_left (by omega)]; ext; dsimp; omega
                · dsimp only [ι₂]; rw [dite_eq_right (by omega)] }
      injective' := hι₂_inj }
  have hQ₁ : (polyCycleGraph m₁).IsPlanarDrawing Q₁
      (fun u v _ ↦ _root_.Path.segment (Q₁ u) (Q₁ v)) := by
    simpa [Q₁, copy1] using hGplus_draw.comap_copy copy1
  have hQ₂ : (polyCycleGraph m₂).IsPlanarDrawing Q₂
      (fun u v _ ↦ _root_.Path.segment (Q₂ u) (Q₂ v)) := by
    simpa [Q₂, copy2] using hGplus_draw.comap_copy copy2
  -- Apply `IsThetaTriad` crosscut theorem to relate `polyCurve Q`, `Q₁`, `Q₂`.
  have hC_Gplus : ChenYuPlanar.IsSimpleCycle Gplus (List.finRange m) := by
    have hC := isSimpleCycle_finRange hm
    exact ⟨hC.1, hC.2.1, fun i hi ↦ Or.inl (hC.2.2 i hi)⟩
  obtain ⟨P₁, P₂, hP₁, hP₂, hP₁_supp, hP₂_supp, hV₁₂, _, hcovE, hE₁₂⟩ :=
    hC_Gplus.split_at_zero_k (k := k.val) (by omega) (by simp [k.isLt])
  have h0_eq : (List.finRange m)[0]'(by simp; omega) = ⟨0, by omega⟩ := by simp
  have hk_eq : (List.finRange m)[k.val]'(by simp [k.isLt]) = k := by simp
  let P₁' : Gplus.Walk ⟨0, by omega⟩ k := P₁.copy h0_eq hk_eq
  let P₂' : Gplus.Walk ⟨0, by omega⟩ k := P₂.copy h0_eq hk_eq
  have h0k_adj : Gplus.Adj ⟨0, by omega⟩ k := Or.inr (Or.inl ⟨rfl, rfl⟩)
  let R : Gplus.Walk ⟨0, by omega⟩ k := .cons h0k_adj .nil
  have hR_path : R.IsPath := SimpleGraph.Walk.IsPath.cons
    (SimpleGraph.Walk.IsPath.nil)
    (by
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have h0k_ne : (⟨0, by omega⟩ : Fin m) ≠ k := h0k_adj.ne
  have hR_edge_not_C : s((⟨0, by omega⟩ : Fin m), k) ∉
      ChenYuPlanar.cycleEdgeSet (List.finRange m) := by
    rintro ⟨i, hi, heq⟩
    simp only [List.length_finRange, List.getElem_finRange] at hi heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
      rw [← hv1, Nat.mod_eq_of_lt (by omega)] at hv2; omega
    · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
      by_cases hlt : i + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv1; omega
      · omega
  have htriad : TauCeti.IsThetaTriad
      (SimpleGraph.walkPath (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)) P₁')
      (SimpleGraph.walkPath (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)) R)
      (SimpleGraph.walkPath (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)) P₂') := by
    refine ChenYuPlanar.IsPlanarDrawing.isThetaTriad_of_paths hGplus_draw h0k_ne
      (by simpa [P₁'] using hP₁) hR_path (by simpa [P₂'] using hP₂) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x _ hxR; simp only [R, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hxR; exact hxR
    · intro x hxR _; simp only [R, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hxR; exact hxR
    · intro x hx1 hx2
      simpa only [h0_eq, hk_eq] using
        hV₁₂ x (by simpa [P₁'] using hx1) (by simpa [P₂'] using hx2)
    · intro e he1 heR
      simp only [R, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_singleton] at heR
      subst heR
      exact hR_edge_not_C ((hcovE _).mpr (Or.inl (by simpa [P₁'] using he1)))
    · intro e heR he2
      simp only [R, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_singleton] at heR
      subst heR
      exact hR_edge_not_C ((hcovE _).mpr (Or.inr (by simpa [P₂'] using he2)))
    · intro e he1 he2; exact hE₁₂ e (by simpa [P₁'] using he1) (by simpa [P₂'] using he2)
  -- Identify `range α₁ ∪ range α₂ = polyCurve Q`, `range α₁ ∪ range γ = polyCurve Q₁`,
  -- `range α₂ ∪ range γ = polyCurve Q₂`!
  set α₁ := SimpleGraph.walkPath (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)) P₁'
  set γ := SimpleGraph.walkPath (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)) R
  set α₂ := SimpleGraph.walkPath (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)) P₂'
  have hC_eq : polyCurve hm Q = Set.range α₁ ∪ Set.range α₂ := by
    rw [polyCurve_eq_cycleCurve hm Q]
    have heq_cc : ChenYuPlanar.cycleCurve (G := polyCycleGraph m) Q
        (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)) (List.finRange m) =
        ChenYuPlanar.cycleCurve (G := Gplus) Q (fun u v _ ↦ _root_.Path.segment (Q u) (Q v))
        (List.finRange m) := by
      ext z; simp only [ChenYuPlanar.mem_cycleCurve_iff]
      constructor
      · rintro ⟨u, v, huv, he, hz⟩; exact ⟨u, v, Or.inl huv, he, hz⟩
      · rintro ⟨u, v, huv, he, hz⟩
        exact ⟨u, v, (isSimpleCycle_finRange hm).adj_of_mem_cycleEdgeSet he, he, hz⟩
    rw [heq_cc]
    exact ChenYuPlanar.cycleCurve_eq_range_union hGplus_draw h0k_ne
      (P₁ := P₁') (P₂ := P₂') (fun e ↦ by simpa [P₁', P₂'] using hcovE e)
  have hγ_eq : Set.range γ = segment ℝ (Q ⟨0, by omega⟩) (Q k) := by
    simp [γ, R, SimpleGraph.walkPath_cons_nil, _root_.Path.range_segment]
  have hcross : γ '' Set.Ioo (0 : unitInterval) 1 ⊆
      TauCeti.filledHull (Set.range α₁ ∪ Set.range α₂) \ (Set.range α₁ ∪ Set.range α₂) := by
    rw [← hC_eq, ← TauCeti.jordanInside_def]
    simpa only [γ, R, SimpleGraph.walkPath_cons_nil,
      SimpleGraph.segment_image_Ioo_eq_openSegment] using hdiagQ
  have hι₂_zero : ι₂ ⟨0, by omega⟩ = k := by
    ext; dsimp only [ι₂]; rw [dite_eq_left (by simp [k.isLt])]; simp
  have hι₂_last : ι₂ ⟨m - k.val, by omega⟩ = ⟨0, by omega⟩ := by
    ext; dsimp only [ι₂]; rw [dite_eq_right (by omega)]
  have hC1_eq : polyCurve hm1_ge Q₁ = Set.range α₁ ∪ Set.range γ := by
    -- Edges of `P₁'` are `s(i, i+1)` (`0 ≤ i < k`), and `γ` is `s(0, k)`, matching `Q₁`.
    have hP1_edges : ∀ e : Sym2 (Fin m), e ∈ P₁'.edges ↔
        ∃ i : Fin m₁, ∃ hi : i.val + 1 < m₁, e = s(ι₁ i, ι₁ ⟨i.val + 1, hi⟩) := by
      intro e
      have hsupp : P₁'.support = (List.finRange m).take (k.val + 1) := by
        simpa [P₁'] using hP₁_supp
      rw [mem_edges_walk_iff_exists_idx]
      have hlen_supp : P₁'.support.length = k.val + 1 := by
        rw [hsupp, List.length_take, List.length_finRange]; omega
      have hget_supp : ∀ (j : ℕ) (hj : j < P₁'.support.length),
          P₁'.support[j]'hj = ⟨j, by omega⟩ := fun j hj ↦ by
        simp [hsupp]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨j, by omega⟩, by dsimp; omega, ?_⟩
        simp only [hget_supp j (by omega), hget_supp (j + 1) hj, ι₁]
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i.val, by omega, ?_⟩
        simp only [hget_supp i.val (by omega), hget_supp (i.val + 1) (by omega), ι₁]
    ext z
    rw [mem_polyCurve_iff, Set.mem_union,
      ChenYuPlanar.mem_range_walkPath_iff_edges hGplus_draw, hγ_eq]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val + 1 < m₁
      · left; right
        have hmod : (i.val + 1) % m₁ = i.val + 1 := Nat.mod_eq_of_lt hlt
        refine ⟨ι₁ i, ι₁ ⟨i.val + 1, hlt⟩, ?_, (hP1_edges _).mpr ⟨i, hlt, rfl⟩, ?_⟩
        · left; rw [polyCycleGraph_adj]
          exact ⟨by intro h; have := congrArg Fin.val h; dsimp [ι₁] at this; omega,
            Or.inl (by dsimp [ι₁]; rw [Nat.mod_eq_of_lt (by omega)])⟩
        · rw [_root_.Path.range_segment]
          have heq : (⟨(i.val + 1) % m₁, Nat.mod_lt _ (by omega)⟩ : Fin m₁) =
              ⟨i.val + 1, hlt⟩ :=
            Fin.ext hmod
          simpa only [Q₁, Function.comp_apply, heq] using hi
      · right
        have hi_eq : i.val = k.val := by have := i.isLt; omega
        have hmod : (i.val + 1) % m₁ = 0 := by rw [show i.val + 1 = m₁ by omega, Nat.mod_self]
        have h1 : Q₁ i = Q k := congrArg Q (Fin.ext hi_eq)
        have h2 : Q₁ ⟨(i.val + 1) % m₁, Nat.mod_lt _ (by omega)⟩ = Q ⟨0, by omega⟩ :=
          congrArg Q (Fin.ext (by simpa [ι₁] using hmod))
        rw [h1, h2, segment_symm] at hi; exact hi
    · rintro ((rfl | ⟨u, v, huv, he, hz⟩) | hz)
      · exact ⟨⟨0, by omega⟩, left_mem_segment ℝ _ _⟩
      · obtain ⟨i, hi, hsym⟩ := (hP1_edges _).mp he
        rw [_root_.Path.range_segment] at hz
        refine ⟨i, ?_⟩
        have hmod : (⟨(i.val + 1) % m₁, Nat.mod_lt _ (by omega)⟩ : Fin m₁) = ⟨i.val + 1, hi⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi)
        rw [hmod]
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz
        · rwa [segment_symm]
      · refine ⟨⟨k.val, by omega⟩, ?_⟩
        have hmod : (⟨(k.val + 1) % m₁, Nat.mod_lt _ (by omega)⟩ : Fin m₁) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [show k.val + 1 = m₁ by omega, Nat.mod_self]
        rw [hmod]; dsimp only [Q₁, Function.comp_apply, ι₁]; rwa [segment_symm]
  have hC2_eq : polyCurve hm2_ge Q₂ = Set.range α₂ ∪ Set.range γ := by
    -- Edges of `P₂'` are edges of `List.finRange m` outside `P₁'`, i.e. `k ≤ j < m`.
    have hP2_edges : ∀ e : Sym2 (Fin m), e ∈ P₂'.edges ↔
        ∃ i : Fin m₂, ∃ hi : i.val + 1 < m₂, e = s(ι₂ i, ι₂ ⟨i.val + 1, hi⟩) := by
      intro e
      have hP1_e : e ∈ P₁.edges ↔
          ∃ j : ℕ, ∃ hj : j < k.val, e = s(⟨j, by omega⟩, ⟨j + 1, by omega⟩) := by
        rw [mem_edges_walk_iff_exists_idx]
        have hlen : P₁.support.length = k.val + 1 := by
          rw [hP₁_supp, List.length_take, List.length_finRange]; omega
        have hget : ∀ (j : ℕ) (hj : j < P₁.support.length), P₁.support[j]'hj = ⟨j, by omega⟩ :=
          fun j hj ↦ by simp [hP₁_supp]
        constructor
        · rintro ⟨j, hj, rfl⟩
          refine ⟨j, by omega, ?_⟩
          simp only [hget j (by omega), hget (j + 1) hj]
        · rintro ⟨j, hj, rfl⟩
          refine ⟨j, by omega, ?_⟩
          simp only [hget j (by omega), hget (j + 1) (by omega)]
      have hmem_iff : e ∈ P₂'.edges ↔
          e ∈ ChenYuPlanar.cycleEdgeSet (List.finRange m) ∧ e ∉ P₁.edges := by
        have h2 : e ∈ P₂'.edges ↔ e ∈ P₂.edges := by simp [P₂']
        rw [h2]
        constructor
        · intro he; exact ⟨(hcovE e).mpr (Or.inr he), fun h1 ↦ hE₁₂ e h1 he⟩
        · rintro ⟨hc, h1⟩; exact ((hcovE e).mp hc).resolve_left h1
      rw [hmem_iff, hP1_e]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hnot1⟩
        simp only [List.length_finRange, List.getElem_finRange] at hj hnot1 ⊢
        have hj_ge : k.val ≤ j := by
          by_contra hlt; push Not at hlt
          apply hnot1; refine ⟨j, hlt, ?_⟩
          congr 1; ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
        refine ⟨⟨j - k.val, by omega⟩, by dsimp; omega, ?_⟩
        dsimp only [ι₂]
        rw [dite_eq_left (by omega)]
        have h1 : (⟨k.val + (j - k.val), by omega⟩ : Fin m) = ⟨j, hj⟩ :=
          Fin.ext (Nat.add_sub_of_le hj_ge)
        rw [h1]; congr 1
        by_cases hj1 : j + 1 < m
        · rw [dite_eq_left (by omega)]; ext; dsimp; rw [Nat.mod_eq_of_lt hj1]; omega
        · rw [dite_eq_right (by omega)]; ext; dsimp; rw [show j + 1 = m by omega, Nat.mod_self]
      · rintro ⟨i, hi, rfl⟩
        have hu_lt : k.val + i.val < m := by omega
        refine ⟨⟨k.val + i.val, by simp [hu_lt], ?_⟩, ?_⟩
        · simp only [List.length_finRange, List.getElem_finRange]
          dsimp only [ι₂]; rw [dite_eq_left hu_lt]; congr 1
          by_cases hv : k.val + (i.val + 1) < m
          · rw [dite_eq_left hv]; ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [dite_eq_right hv]; ext; dsimp
            rw [show k.val + i.val + 1 = m by omega, Nat.mod_self]
        · rintro ⟨j, hj, hsym⟩
          dsimp only [ι₂] at hsym; rw [dite_eq_left hu_lt] at hsym
          rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
          · have h1' := congrArg Fin.val h1; dsimp at h1'; omega
          · have h1' := congrArg Fin.val h1; dsimp at h1'
            have h2' := congrArg Fin.val h2
            simp only [apply_dite Fin.val] at h2'
            split_ifs at h2' <;> omega
    ext z
    rw [mem_polyCurve_iff, Set.mem_union,
      ChenYuPlanar.mem_range_walkPath_iff_edges hGplus_draw, hγ_eq]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val + 1 < m₂
      · left; right
        have hmod : (i.val + 1) % m₂ = i.val + 1 := Nat.mod_eq_of_lt hlt
        have h1 : (⟨(i.val + 1) % m₂, Nat.mod_lt _ (by omega)⟩ : Fin m₂) = ⟨i.val + 1, hlt⟩ :=
          Fin.ext hmod
        rw [h1] at hi
        refine ⟨ι₂ i, ι₂ ⟨i.val + 1, hlt⟩, copy2.toHom.map_rel ?_,
          (hP2_edges _).mpr ⟨i, hlt, rfl⟩,
          by rw [_root_.Path.range_segment]; exact hi⟩
        rw [polyCycleGraph_adj]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl hmod⟩
      · right
        have hi_eq : i = ⟨m - k.val, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        have hmod : (⟨(i.val + 1) % m₂, Nat.mod_lt _ (by omega)⟩ : Fin m₂) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [hi_eq]; dsimp only
          rw [show m - k.val + 1 = m₂ by omega, Nat.mod_self]
        have hQ2_i : Q₂ i = Q₂ ⟨m - k.val, by omega⟩ := congrArg Q₂ hi_eq
        rw [hmod, hQ2_i] at hi
        simpa only [Q₂, Function.comp_apply, hι₂_last, hι₂_zero] using hi
    · rintro ((rfl | ⟨u, v, huv, he, hz⟩) | hz)
      · refine ⟨⟨m - k.val, by omega⟩, ?_⟩
        have h1 : Q₂ ⟨m - k.val, by omega⟩ = Q ⟨0, by omega⟩ := congrArg Q hι₂_last
        rw [h1]; exact left_mem_segment ℝ _ _
      · obtain ⟨i, hi, hsym⟩ := (hP2_edges _).mp he
        rw [_root_.Path.range_segment] at hz
        refine ⟨i, ?_⟩
        have hmod : (⟨(i.val + 1) % m₂, Nat.mod_lt _ (by omega)⟩ : Fin m₂) = ⟨i.val + 1, hi⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hi)
        rw [hmod]
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz
        · rwa [segment_symm]
      · refine ⟨⟨m - k.val, by omega⟩, ?_⟩
        have hmod : (⟨(m - k.val + 1) % m₂, Nat.mod_lt _ (by omega)⟩ : Fin m₂) =
            ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [show m - k.val + 1 = m₂ by omega, Nat.mod_self]
        rw [hmod]
        simpa only [Q₂, Function.comp_apply, hι₂_last, hι₂_zero] using hz
  -- Crosscut conclusions from `htriad`:
  have hfh_union : TauCeti.filledHull (polyCurve hm Q) =
      TauCeti.filledHull (polyCurve hm1_ge Q₁) ∪ TauCeti.filledHull (polyCurve hm2_ge Q₂) := by
    rw [hC_eq, hC1_eq, hC2_eq]; exact htriad.filledHull_eq_union_of_crosscut hcross
  have hdisj_in : Disjoint (TauCeti.jordanInside (polyCurve hm1_ge Q₁))
      (TauCeti.jordanInside (polyCurve hm2_ge Q₂)) := by
    rw [TauCeti.jordanInside_def, TauCeti.jordanInside_def, hC1_eq, hC2_eq]
    exact htriad.disjoint_inside_of_crosscut hcross
  have hsub_in1 : TauCeti.jordanInside (polyCurve hm1_ge Q₁) ⊆
      TauCeti.jordanInside (polyCurve hm Q) := by
    have hJQ := isJordanCurve_polyCurve hm hQ
    have hJQ1 := isJordanCurve_polyCurve hm1_ge hQ₁
    rw [← hJQ.interior_closure_jordanInside, hJQ.closure_jordanInside]
    exact interior_maximal
      ((TauCeti.jordanInside_subset_filledHull _).trans (hfh_union ▸ Set.subset_union_left))
      hJQ1.isOpen_jordanInside
  have hsub_in2 : TauCeti.jordanInside (polyCurve hm2_ge Q₂) ⊆
      TauCeti.jordanInside (polyCurve hm Q) := by
    have hJQ := isJordanCurve_polyCurve hm hQ
    have hJQ2 := isJordanCurve_polyCurve hm2_ge hQ₂
    rw [← hJQ.interior_closure_jordanInside, hJQ.closure_jordanInside]
    exact interior_maximal
      ((TauCeti.jordanInside_subset_filledHull _).trans (hfh_union ▸ Set.subset_union_right))
      hJQ2.isOpen_jordanInside
  exact ⟨hQ₁, hQ₂, hfh_union, hdisj_in, hsub_in1, hsub_in2⟩

/-- **Existence of an acyclic-dual polygon triangulation**: every simple Euclidean `m`-gon
(`3 ≤ m`) admits a `PolygonTriangulation`. -/
theorem exists_polygonTriangulation {m : ℕ} (hm : 3 ≤ m) {P : Fin m → ℂ}
    (hP : (polyCycleGraph m).IsPlanarDrawing P (fun u v _ ↦ _root_.Path.segment (P u) (P v))) :
    Nonempty (PolygonTriangulation hm P) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm3 : m = 3
    · subst hm3
      have h01 : (polyCycleGraph 3).Adj 0 1 := by rw [polyCycleGraph_adj]; decide
      have h12 : (polyCycleGraph 3).Adj 1 2 := by rw [polyCycleGraph_adj]; decide
      have h20 : (polyCycleGraph 3).Adj 2 0 := by rw [polyCycleGraph_adj]; decide
      have hcr : SimpleGraph.cross2D (P 1 - P 0) (P 2 - P 0) ≠ 0 := by
        have hiff := SimpleGraph.isPlanarDrawing_iff.mp hP
        intro h0
        have h10_ne : P 1 - P 0 ≠ 0 := sub_ne_zero.mpr (hiff.1.ne (by decide))
        obtain ⟨t, ht⟩ := (SimpleGraph.cross2D_eq_zero_iff_exists_smul h10_ne).mp h0
        have h2_eq : P 2 = (1 - t) • P 0 + t • P 1 := by
          calc P 2 = P 0 + (P 2 - P 0) := by abel
            _ = P 0 + t • (P 1 - P 0) := by rw [ht]
            _ = (1 - t) • P 0 + t • P 1 := by module
        rcases lt_trichotomy t 0 with ht0 | rfl | ht0
        · have hmem : P 0 ∈ openSegment ℝ (P 2) (P 1) := by
            refine ⟨1 / (1 - t), -t / (1 - t), div_pos one_pos (by linarith),
              div_pos (by linarith) (by linarith),
              by field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring, ?_⟩
            rw [h2_eq, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
            have h1 : (1 / (1 - t)) * (1 - t) = 1 := by
              field_simp [show (1 - t : ℝ) ≠ 0 by linarith]
            have h2 : (1 / (1 - t)) * t + -t / (1 - t) = 0 := by
              field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring
            rw [h1, h2, one_smul, zero_smul, add_zero]
          rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hmem
          exact hiff.2.2.2.1 h12.symm 0 hmem
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at h2_eq
          exact absurd (hiff.1 h2_eq) (by decide)
        · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
          · have hmem : P 2 ∈ openSegment ℝ (P 0) (P 1) :=
              ⟨1 - t, t, by linarith, ht0, by ring, h2_eq.symm⟩
            rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hmem
            exact hiff.2.2.2.1 h01 2 hmem
          · simp only [sub_self, zero_smul, one_smul, zero_add] at h2_eq
            exact absurd (hiff.1 h2_eq) (by decide)
          · have hmem : P 1 ∈ openSegment ℝ (P 0) (P 2) := by
              refine ⟨1 - 1 / t, 1 / t, sub_pos.mpr ((div_lt_one ht0).mpr ht1),
                by positivity, by ring, ?_⟩
              rw [h2_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
              have h1 : 1 - 1 / t + (1 / t) * (1 - t) = 0 := by field_simp [ht0.ne']; ring
              have h2 : (1 / t) * t = 1 := by field_simp [ht0.ne']
              rw [h1, h2, zero_smul, zero_add, one_smul]
            rw [← SimpleGraph.segment_image_Ioo_eq_openSegment] at hmem
            exact hiff.2.2.2.1 h20.symm 1 hmem
      have hcurve3 : polyCurve hm P =
          segment ℝ (P 0) (P 1) ∪ segment ℝ (P 1) (P 2) ∪ segment ℝ (P 2) (P 0) := by
        ext z; simp only [mem_polyCurve_iff, Set.mem_union]
        constructor
        · rintro ⟨i, hi⟩; fin_cases i
          · exact Or.inl (Or.inl hi)
          · exact Or.inl (Or.inr hi)
          · exact Or.inr hi
        · rintro ((h | h) | h)
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
      have hJ := isJordanCurve_polyCurve hm hP
      rw [hcurve3] at hJ
      obtain ⟨hJin, hJfh⟩ := jordanInside_and_filledHull_triangle hcr hJ
      refine ⟨{
        tris := fun _ ↦ (0, 1, 2)
        cross_ne := fun _ ↦ hcr
        pairwise_disjoint := fun t₁ t₂ hne ↦ absurd (Fin.ext (by omega)) hne
        subset_inside := fun _ ↦ by rw [hcurve3, hJin]
        cover_filledHull := by
          rw [hcurve3, hJfh]
          intro z hz; exact Set.mem_iUnion.mpr ⟨⟨0, by decide⟩, hz⟩
        dual := ⊥
        dual_acyclic := SimpleGraph.isAcyclic_bot
        boundary_exists := fun a b hab ↦ ⟨⟨0, by decide⟩, by
          rw [polyCycleGraph_adj] at hab
          fin_cases a <;> fin_cases b <;> simp [IsTriSide] at hab ⊢⟩
        side_dichotomy := fun t a b hside ↦ Or.inl ⟨by
          rw [polyCycleGraph_adj]
          fin_cases a <;> fin_cases b <;> simp [IsTriSide] at hside ⊢,
          fun t' _ ↦ Fin.ext (by omega)⟩ }⟩
    · -- Inductive step `m ≥ 4`: find an interior diagonal `(a, b)`, split into `P₁` and `P₂`,
      -- apply `ih` to both, and glue along the single shared diagonal bridge!
      have hm4 : 4 ≤ m := by omega
      obtain ⟨a, b, hab, hnadj, hdiag⟩ := exists_interior_diagonal hm4 hP
      -- Rotate so `a = 0` and `2 ≤ b.val ≤ m - 2`!
      let rotF : Fin m → Fin m := fun i ↦ ⟨(a.val + i.val) % m, Nat.mod_lt _ (by omega)⟩
      let invF : Fin m → Fin m := fun i ↦ ⟨(i.val + (m - a.val)) % m, Nat.mod_lt _ (by omega)⟩
      have hrot_inv : Function.LeftInverse invF rotF := fun i ↦ by
        ext; dsimp only [rotF, invF]
        have hi := i.isLt; have ha := a.isLt
        rw [Nat.mod_add_mod, show a.val + i.val + (m - a.val) = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hinv_rot : Function.RightInverse invF rotF := fun i ↦ by
        ext; dsimp only [rotF, invF]
        have hi := i.isLt; have ha := a.isLt
        rw [Nat.add_mod_mod, show a.val + (i.val + (m - a.val)) = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      let e : polyCycleGraph m ≃g polyCycleGraph m :=
        { toEquiv := ⟨rotF, invF, hrot_inv, hinv_rot⟩
          map_rel_iff' := fun {u v} ↦ by
            simp only [Equiv.coe_fn_mk, polyCycleGraph_adj]
            have hne_iff : rotF u ≠ rotF v ↔ u ≠ v :=
              ⟨fun h heq ↦ h (congrArg rotF heq),
               fun h heq ↦ h (by have h1 := congrArg invF heq; rwa [hrot_inv u, hrot_inv v] at h1)⟩
            have hstep : ∀ x y : Fin m, ((rotF x).val + 1) % m = (rotF y).val ↔
                (x.val + 1) % m = y.val := fun x y ↦ by
              dsimp only [rotF]
              rw [Nat.mod_add_mod, add_assoc]
              constructor
              · intro h
                have h1 := congrArg (fun t ↦ (t + (m - a.val)) % m) h
                rw [Nat.mod_add_mod, Nat.mod_add_mod] at h1
                have ha := a.isLt; have hx := x.isLt; have hy := y.isLt
                have hL : a.val + (x.val + 1) + (m - a.val) = x.val + 1 + m := by omega
                have hR : a.val + y.val + (m - a.val) = y.val + m := by omega
                rw [hL, hR, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hy] at h1
                exact h1
              · intro h
                rw [← Nat.add_mod_mod, h]
            rw [hne_iff, hstep u v, hstep v u] }
      let Q : Fin m → ℂ := P ∘ e
      have hQ : (polyCycleGraph m).IsPlanarDrawing Q
          (fun u v _ ↦ _root_.Path.segment (Q u) (Q v)) := by
        simpa [Q] using hP.comap_copy e.toCopy
      have hcurve_Q : polyCurve hm Q = polyCurve hm P := by
        ext z; simp only [mem_polyCurve_iff]
        constructor
        · rintro ⟨i, hi⟩; refine ⟨e i, ?_⟩
          have hnext : e ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ =
              ⟨((e i).val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp [e, rotF]; rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
          simpa [Q, hnext] using hi
        · rintro ⟨j, hj⟩; refine ⟨e.symm j, ?_⟩
          have hnext : e ⟨((e.symm j).val + 1) % m, Nat.mod_lt _ (by omega)⟩ =
              ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
            have hval : (e (e.symm j)).val = j.val := congrArg Fin.val (e.apply_symm_apply j)
            ext; dsimp [e, rotF] at hval ⊢
            rw [Nat.add_mod_mod, ← add_assoc, ← Nat.mod_add_mod, hval]
          simpa [Q, hnext, e.apply_symm_apply] using hj
      set k : Fin m := e.symm b
      have he0 : e ⟨0, by omega⟩ = a := by
        ext; dsimp [e, rotF]; exact Nat.mod_eq_of_lt a.isLt
      have hek : e k = b := e.apply_symm_apply b
      have hk_range : 2 ≤ k.val ∧ k.val ≤ m - 2 := by
        have hk0 : k.val ≠ 0 := fun h ↦ hab (by rw [← he0, ← hek]; congr 1; exact (Fin.ext h).symm)
        have hk1 : k.val ≠ 1 := fun h ↦ hnadj (by
          rw [← he0, ← hek, e.map_rel_iff, polyCycleGraph_adj]
          exact ⟨by intro h'; have := congrArg Fin.val h'; dsimp at this; omega,
            Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩)
        have hkm : k.val ≠ m - 1 := fun h ↦ hnadj (by
          rw [← he0, ← hek, e.map_rel_iff, polyCycleGraph_adj]
          exact ⟨by intro h'; have := congrArg Fin.val h'; dsimp at this; omega,
            Or.inr (by dsimp; rw [h, show m - 1 + 1 = m by omega, Nat.mod_self])⟩)
        have := k.isLt; omega
      -- Now `openSegment (Q 0) (Q k) ⊆ jordanInside (polyCurve Q)` with `2 ≤ k ≤ m - 2`.
      -- Define the two sub-polygons `Q₁ : Fin (k + 1) → ℂ` (`0, 1, ..., k`) and
      -- `Q₂ : Fin (m - k + 1) → ℂ` (`k, k + 1, ..., m - 1, 0`)!
      set m₁ : ℕ := k.val + 1
      set m₂ : ℕ := m - k.val + 1
      have hm1_ge : 3 ≤ m₁ := by omega
      have hm1_lt : m₁ < m := by omega
      have hm2_ge : 3 ≤ m₂ := by omega
      have hm2_lt : m₂ < m := by omega
      let ι₁ : Fin m₁ → Fin m := fun i ↦ ⟨i.val, by have := i.isLt; omega⟩
      let ι₂ : Fin m₂ → Fin m := fun i ↦
        if h : k.val + i.val < m then ⟨k.val + i.val, h⟩ else ⟨0, by omega⟩
      let Q₁ : Fin m₁ → ℂ := Q ∘ ι₁
      let Q₂ : Fin m₂ → ℂ := Q ∘ ι₂
      have hι₁_inj : Function.Injective ι₁ := fun x y h ↦
        Fin.ext (by simpa [ι₁] using congrArg Fin.val h)
      have hι₂_inj : Function.Injective ι₂ := fun x y h ↦ by
        have hv := congrArg Fin.val h
        simp only [ι₂, apply_dite Fin.val] at hv
        split_ifs at hv <;> (ext; omega)
      have hdiagQ : openSegment ℝ (Q ⟨0, by omega⟩) (Q k) ⊆
          TauCeti.jordanInside (polyCurve hm Q) := by
        simpa only [Q, Function.comp_apply, he0, hek, hcurve_Q] using hdiag
      obtain ⟨hQ₁, hQ₂, hfh_union, hdisj_in, hsub_in1, hsub_in2⟩ :=
        polyCycle_split_crosscut hm hm4 hQ k hk_range hdiagQ
      have hι₂_zero : ι₂ ⟨0, by omega⟩ = k := by
        ext; dsimp only [ι₂]; rw [dite_eq_left (by simp [k.isLt])]; simp
      have hι₂_last : ι₂ ⟨m - k.val, by omega⟩ = ⟨0, by omega⟩ := by
        ext; dsimp only [ι₂]; rw [dite_eq_right (by omega)]
      -- Apply strong induction hypothesis to `Q₁` (`m₁ < m`) and `Q₂` (`m₂ < m`)!
      obtain ⟨T₁⟩ := ih m₁ hm1_lt hm1_ge hQ₁
      obtain ⟨T₂⟩ := ih m₂ hm2_lt hm2_ge hQ₂
      -- Find the unique triangles `t₁* ∈ T₁` and `t₂* ∈ T₂` incident to diagonal `(0, k)`.
      have hd1_adj : (polyCycleGraph m₁).Adj ⟨0, by omega⟩ ⟨k.val, by omega⟩ := by
        rw [polyCycleGraph_adj]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
          Or.inr (by dsimp; rw [show k.val + 1 = m₁ by omega, Nat.mod_self])⟩
      have hd2_adj : (polyCycleGraph m₂).Adj ⟨m - k.val, by omega⟩ ⟨0, by omega⟩ := by
        rw [polyCycleGraph_adj]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
          Or.inl (by dsimp; rw [show m - k.val + 1 = m₂ by omega, Nat.mod_self])⟩
      obtain ⟨t₁s, ht₁s⟩ := T₁.boundary_exists ⟨0, by omega⟩ ⟨k.val, by omega⟩ hd1_adj
      obtain ⟨t₂s, ht₂s⟩ := T₂.boundary_exists ⟨m - k.val, by omega⟩ ⟨0, by omega⟩ hd2_adj
      have ht₁s_uniq : ∀ t' : Fin (m₁ - 2), IsTriSide (T₁.tris t') ⟨0, by omega⟩ ⟨k.val, by omega⟩ →
          t' = t₁s := by
        rcases T₁.side_dichotomy t₁s ⟨0, by omega⟩ ⟨k.val, by omega⟩ ht₁s with ⟨_, hu⟩ | ⟨hn, _⟩
        · exact hu
        · exact absurd hd1_adj hn
      have ht₂s_uniq : ∀ t' : Fin (m₂ - 2),
          IsTriSide (T₂.tris t') ⟨m - k.val, by omega⟩ ⟨0, by omega⟩ → t' = t₂s := by
        rcases T₂.side_dichotomy t₂s ⟨m - k.val, by omega⟩ ⟨0, by omega⟩ ht₂s with ⟨_, hu⟩ | ⟨hn, _⟩
        · exact hu
        · exact absurd hd2_adj hn
      -- Combine `Fin (m₁ - 2) ⊕ Fin (m₂ - 2) ≃ Fin (m - 2)`!
      let eIdx : Fin (m₁ - 2) ⊕ Fin (m₂ - 2) ≃ Fin (m - 2) :=
        { toFun := fun x ↦ match x with
            | Sum.inl i => ⟨i.val, by have := i.isLt; omega⟩
            | Sum.inr j => ⟨(m₁ - 2) + j.val, by have := j.isLt; omega⟩
          invFun := fun idx ↦ if h : idx.val < m₁ - 2 then Sum.inl ⟨idx.val, h⟩
            else Sum.inr ⟨idx.val - (m₁ - 2), by have := idx.isLt; omega⟩
          left_inv := fun x ↦ by
            rcases x with i | j
            · simp [i.isLt]
            · simp only [show ¬ ((m₁ - 2) + j.val < m₁ - 2) by omega, ↓reduceDIte]
              congr 1; ext; dsimp; omega
          right_inv := fun idx ↦ by
            by_cases h : idx.val < m₁ - 2
            · simp [h]
            · simp only [h, ↓reduceDIte]; ext; dsimp; omega }
      let mapTri1 : Fin m₁ × Fin m₁ × Fin m₁ → Fin m × Fin m × Fin m :=
        fun t ↦ (e (ι₁ t.1), e (ι₁ t.2.1), e (ι₁ t.2.2))
      let mapTri2 : Fin m₂ × Fin m₂ × Fin m₂ → Fin m × Fin m × Fin m :=
        fun t ↦ (e (ι₂ t.1), e (ι₂ t.2.1), e (ι₂ t.2.2))
      let trisAll : Fin (m - 2) → Fin m × Fin m × Fin m := fun idx ↦
        match eIdx.symm idx with
        | Sum.inl i => mapTri1 (T₁.tris i)
        | Sum.inr j => mapTri2 (T₂.tris j)
      let dualSum := glueBridgeGraph T₁.dual T₂.dual t₁s t₂s
      let dualAll : SimpleGraph (Fin (m - 2)) := dualSum.comap eIdx.symm
      have hdual_acyc : dualAll.IsAcyclic := by
        have hsum_ac := isAcyclic_glueBridgeGraph T₁.dual_acyclic T₂.dual_acyclic t₁s t₂s
        have hiso : dualAll ≃g dualSum :=
          { toEquiv := eIdx.symm
            map_rel_iff' := fun {_ _} ↦ Iff.rfl }
        intro u c hc
        exact hsum_ac (c.map hiso.toHom) (hc.map hiso.injective)
      -- Helpers for `ι₁` and `ι₂` image intersection (`{0, k}`)!
      have himg_inter : ∀ (x : Fin m₁) (y : Fin m₂), ι₁ x = ι₂ y →
          (x = ⟨0, by omega⟩ ∧ y = ⟨m - k.val, by omega⟩) ∨
          (x = ⟨k.val, by omega⟩ ∧ y = ⟨0, by omega⟩) := by
        intro x y hxy
        have hv := congrArg Fin.val hxy
        simp only [ι₁, ι₂, apply_dite Fin.val] at hv
        split_ifs at hv with hy
        · right; exact ⟨Fin.ext (by have := x.isLt; dsimp; omega),
            Fin.ext (by have := x.isLt; dsimp; omega)⟩
        · left; exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by have := y.isLt; dsimp; omega)⟩
      -- Assemble `PolygonTriangulation hm P`!
      refine ⟨{
        tris := trisAll
        cross_ne := fun idx ↦ by
          dsimp only [trisAll]
          cases h : eIdx.symm idx with
          | inl i => simpa only [mapTri1, Q₁, Q, Function.comp_apply] using T₁.cross_ne i
          | inr j => simpa only [mapTri2, Q₂, Q, Function.comp_apply] using T₂.cross_ne j
        pairwise_disjoint := fun t₁ t₂ hne ↦ by
          dsimp only [trisAll]
          have hne' : eIdx.symm t₁ ≠ eIdx.symm t₂ := eIdx.symm.injective.ne hne
          cases h1 : eIdx.symm t₁ <;> cases h2 : eIdx.symm t₂
          · exact T₁.pairwise_disjoint (fun heq ↦ hne' (by rw [h1, h2, heq]))
          · exact hdisj_in.mono (T₁.subset_inside _) (T₂.subset_inside _)
          · exact hdisj_in.symm.mono (T₂.subset_inside _) (T₁.subset_inside _)
          · exact T₂.pairwise_disjoint (fun heq ↦ hne' (by rw [h1, h2, heq]))
        subset_inside := fun idx ↦ by
          rw [← hcurve_Q]; dsimp only [trisAll]
          cases h : eIdx.symm idx with
          | inl i => exact (T₁.subset_inside i).trans hsub_in1
          | inr j => exact (T₂.subset_inside j).trans hsub_in2
        cover_filledHull := by
          rw [← hcurve_Q, hfh_union]
          intro z hz
          rcases hz with hz1 | hz2
          · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (T₁.cover_filledHull hz1)
            refine Set.mem_iUnion.mpr ⟨eIdx (Sum.inl i), ?_⟩
            simpa only [trisAll, Equiv.symm_apply_apply, mapTri1, Q₁, Q,
              Function.comp_apply] using hi
          · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (T₂.cover_filledHull hz2)
            refine Set.mem_iUnion.mpr ⟨eIdx (Sum.inr j), ?_⟩
            simpa only [trisAll, Equiv.symm_apply_apply, mapTri2, Q₂, Q,
              Function.comp_apply] using hj
        dual := dualAll
        dual_acyclic := hdual_acyc
        boundary_exists := fun u v huv ↦ by
          -- Preimage edge `(e.symm u, e.symm v)` is an edge of `polyCycleGraph m`, so it lies in
          -- either `polyCycleGraph m₁` or `polyCycleGraph m₂`!
          have huv' : (polyCycleGraph m).Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
          have hsym_side : ∀ {x y : Fin m₁} {i : Fin (m₁ - 2)},
              IsTriSide (T₁.tris i) x y →
              IsTriSide (trisAll (eIdx (Sum.inl i))) (e (ι₁ x)) (e (ι₁ y)) := by
            intro x y i hs
            simp only [trisAll, Equiv.symm_apply_apply, mapTri1, IsTriSide] at hs ⊢
            rcases hs with h | h | h
            · left; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · right; left; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · right; right; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
          have hsym_side2 : ∀ {x y : Fin m₂} {j : Fin (m₂ - 2)},
              IsTriSide (T₂.tris j) x y →
              IsTriSide (trisAll (eIdx (Sum.inr j))) (e (ι₂ x)) (e (ι₂ y)) := by
            intro x y j hs
            simp only [trisAll, Equiv.symm_apply_apply, mapTri2, IsTriSide] at hs ⊢
            rcases hs with h | h | h
            · left; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · right; left; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · right; right; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
          -- Check which side `(e.symm u, e.symm v)` belongs to!
          set u' := e.symm u; set v' := e.symm v
          rcases (polyCycleGraph_adj.mp huv').2 with hstep | hstep
          · by_cases hlt : u'.val < k.val
            · have hv_eq : v'.val = u'.val + 1 := by rw [← hstep, Nat.mod_eq_of_lt (by omega)]
              have hadj1 : (polyCycleGraph m₁).Adj ⟨u'.val, by omega⟩ ⟨v'.val, by omega⟩ := by
                rw [polyCycleGraph_adj]
                exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                  Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
              obtain ⟨i, hi⟩ := T₁.boundary_exists ⟨u'.val, by omega⟩ ⟨v'.val, by omega⟩ hadj1
              refine ⟨eIdx (Sum.inl i), ?_⟩
              have hu_eq : e (ι₁ ⟨u'.val, by omega⟩) = u := by
                have : ι₁ ⟨u'.val, by omega⟩ = u' := Fin.ext rfl
                rw [this]; exact e.apply_symm_apply u
              have hv_eq' : e (ι₁ ⟨v'.val, by omega⟩) = v := by
                have : ι₁ ⟨v'.val, by omega⟩ = v' := Fin.ext rfl
                rw [this]; exact e.apply_symm_apply v
              rw [← hu_eq, ← hv_eq']; exact hsym_side hi
            · push Not at hlt
              let x : Fin m₂ := ⟨u'.val - k.val, by omega⟩
              let y : Fin m₂ := if h1 : u'.val + 1 < m then ⟨u'.val + 1 - k.val, by omega⟩
                else ⟨m - k.val, by omega⟩
              have hadj2 : (polyCycleGraph m₂).Adj x y := by
                rw [polyCycleGraph_adj]
                refine ⟨by
                    intro h; have := congrArg Fin.val h
                    simp only [x, y, apply_dite Fin.val] at this
                    split_ifs at this <;> omega, Or.inl ?_⟩
                simp only [x, y, apply_dite Fin.val]
                split_ifs <;> (rw [Nat.mod_eq_of_lt (by omega)]; omega)
              obtain ⟨j, hj⟩ := T₂.boundary_exists x y hadj2
              refine ⟨eIdx (Sum.inr j), ?_⟩
              have hu_eq : e (ι₂ x) = u := by
                have : ι₂ x = u' := by
                  ext; simp only [ι₂, x, apply_dite Fin.val]; rw [dite_eq_left (by omega)]; omega
                rw [this]; exact e.apply_symm_apply u
              have hv_eq' : e (ι₂ y) = v := by
                have : ι₂ y = v' := by
                  ext; simp only [ι₂, y, apply_dite Fin.val]
                  split_ifs with h1 h2
                  · rw [← hstep, Nat.mod_eq_of_lt h1]; omega
                  · omega
                  · omega
                  · rw [← hstep, show u'.val + 1 = m by omega, Nat.mod_self]
                rw [this]; exact e.apply_symm_apply v
              rw [← hu_eq, ← hv_eq']; exact hsym_side2 hj
          · by_cases hlt : v'.val < k.val
            · have hu_eq : u'.val = v'.val + 1 := by rw [← hstep, Nat.mod_eq_of_lt (by omega)]
              have hadj1 : (polyCycleGraph m₁).Adj ⟨u'.val, by omega⟩ ⟨v'.val, by omega⟩ := by
                rw [polyCycleGraph_adj]
                exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                  Or.inr (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
              obtain ⟨i, hi⟩ := T₁.boundary_exists ⟨u'.val, by omega⟩ ⟨v'.val, by omega⟩ hadj1
              refine ⟨eIdx (Sum.inl i), ?_⟩
              have hu_eq' : e (ι₁ ⟨u'.val, by omega⟩) = u := by
                have : ι₁ ⟨u'.val, by omega⟩ = u' := Fin.ext rfl
                rw [this]; exact e.apply_symm_apply u
              have hv_eq' : e (ι₁ ⟨v'.val, by omega⟩) = v := by
                have : ι₁ ⟨v'.val, by omega⟩ = v' := Fin.ext rfl
                rw [this]; exact e.apply_symm_apply v
              have hres := hsym_side hi
              rwa [hu_eq', hv_eq'] at hres
            · push Not at hlt
              let y : Fin m₂ := ⟨v'.val - k.val, by omega⟩
              let x : Fin m₂ := if h1 : v'.val + 1 < m then ⟨v'.val + 1 - k.val, by omega⟩
                else ⟨m - k.val, by omega⟩
              have hadj2 : (polyCycleGraph m₂).Adj x y := by
                rw [polyCycleGraph_adj]
                refine ⟨by
                    intro h; have := congrArg Fin.val h
                    simp only [x, y, apply_dite Fin.val] at this
                    split_ifs at this <;> omega, Or.inr ?_⟩
                simp only [x, y, apply_dite Fin.val]
                split_ifs <;> (rw [Nat.mod_eq_of_lt (by omega)]; omega)
              obtain ⟨j, hj⟩ := T₂.boundary_exists x y hadj2
              refine ⟨eIdx (Sum.inr j), ?_⟩
              have hu_eq' : e (ι₂ x) = u := by
                have : ι₂ x = u' := by
                  ext; simp only [ι₂, x, apply_dite Fin.val]
                  split_ifs with h1 h2
                  · rw [← hstep, Nat.mod_eq_of_lt h1]; omega
                  · omega
                  · omega
                  · rw [← hstep, show v'.val + 1 = m by omega, Nat.mod_self]
                rw [this]; exact e.apply_symm_apply u
              have hv_eq' : e (ι₂ y) = v := by
                have : ι₂ y = v' := by
                  ext; simp only [ι₂, y, apply_dite Fin.val]; rw [dite_eq_left (by omega)]; omega
                rw [this]; exact e.apply_symm_apply v
              rw [← hu_eq', ← hv_eq']; exact hsym_side2 hj
        side_dichotomy := fun idx u v hside ↦ by
          -- Helper: pull back `IsTriSide` across `e ∘ ι₁` or `e ∘ ι₂` (both injective!).
          have hpull1 : ∀ {i : Fin (m₁ - 2)} {a' b' : Fin m},
              IsTriSide (mapTri1 (T₁.tris i)) a' b' →
              ∃ x y : Fin m₁, e (ι₁ x) = a' ∧ e (ι₁ y) = b' ∧ IsTriSide (T₁.tris i) x y := by
            intro i a' b' hs
            rcases hs with h | h | h <;>
              (rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨_, _, rfl, rfl, Or.inl rfl⟩
            · exact ⟨_, _, rfl, rfl, Or.inl Sym2.eq_swap⟩
            · exact ⟨_, _, rfl, rfl, Or.inr (Or.inl rfl)⟩
            · exact ⟨_, _, rfl, rfl, Or.inr (Or.inl Sym2.eq_swap)⟩
            · exact ⟨_, _, rfl, rfl, Or.inr (Or.inr rfl)⟩
            · exact ⟨_, _, rfl, rfl, Or.inr (Or.inr Sym2.eq_swap)⟩
          have hpull2 : ∀ {j : Fin (m₂ - 2)} {a' b' : Fin m},
              IsTriSide (mapTri2 (T₂.tris j)) a' b' →
              ∃ x y : Fin m₂, e (ι₂ x) = a' ∧ e (ι₂ y) = b' ∧ IsTriSide (T₂.tris j) x y := by
            intro j a' b' hs
            rcases hs with h | h | h <;>
              (rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨_, _, rfl, rfl, Or.inl rfl⟩
            · exact ⟨_, _, rfl, rfl, Or.inl Sym2.eq_swap⟩
            · exact ⟨_, _, rfl, rfl, Or.inr (Or.inl rfl)⟩
            · exact ⟨_, _, rfl, rfl, Or.inr (Or.inl Sym2.eq_swap)⟩
            · exact ⟨_, _, rfl, rfl, Or.inr (Or.inr rfl)⟩
            · exact ⟨_, _, rfl, rfl, Or.inr (Or.inr Sym2.eq_swap)⟩
          have hpush1 : ∀ {i : Fin (m₁ - 2)} {x y : Fin m₁},
              IsTriSide (T₁.tris i) x y →
              IsTriSide (trisAll (eIdx (Sum.inl i))) (e (ι₁ x)) (e (ι₁ y)) := by
            intro i x y hs
            simp only [trisAll, Equiv.symm_apply_apply, mapTri1, IsTriSide] at hs ⊢
            rcases hs with h | h | h
            · left; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · right; left; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · right; right; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
          have hpush2 : ∀ {j : Fin (m₂ - 2)} {x y : Fin m₂},
              IsTriSide (T₂.tris j) x y →
              IsTriSide (trisAll (eIdx (Sum.inr j))) (e (ι₂ x)) (e (ι₂ y)) := by
            intro j x y hs
            simp only [trisAll, Equiv.symm_apply_apply, mapTri2, IsTriSide] at hs ⊢
            rcases hs with h | h | h
            · left; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · right; left; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            · right; right; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
          dsimp only [trisAll] at hside
          cases hidx : eIdx.symm idx with
          | inl i =>
            rw [hidx] at hside
            obtain ⟨x, y, rfl, rfl, hxy⟩ := hpull1 hside
            rcases T₁.side_dichotomy i x y hxy with
              ⟨hadj1, huniq1⟩ | ⟨hnadj1, hdiag1, i', hi'ne, hadj_d, hi's⟩
            · -- Check if `s(x, y)` is the shared diagonal `s(0, k)` or a boundary edge.
              by_cases hdiag_xy : s(x, y) = s((⟨0, by omega⟩ : Fin m₁), ⟨k.val, by omega⟩)
              · -- Shared diagonal! Crosses bridge `t₁s ↔ t₂s`!
                have hi_eq : i = t₁s := ht₁s_uniq i (by
                  rcases Sym2.eq_iff.mp hdiag_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hxy
                  · rcases hxy with h | h | h
                    · exact Or.inl (Sym2.eq_swap.trans h)
                    · exact Or.inr (Or.inl (Sym2.eq_swap.trans h))
                    · exact Or.inr (Or.inr (Sym2.eq_swap.trans h)))
                right
                have he_xy : s(e (ι₁ x), e (ι₁ y)) = s(a, b) := by
                  rcases Sym2.eq_iff.mp hdiag_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have h0 : e (ι₁ ⟨0, by omega⟩) = a := he0
                    have hk' : e (ι₁ ⟨k.val, by omega⟩) = b := by
                      have : ι₁ ⟨k.val, by omega⟩ = k := Fin.ext rfl; rw [this]; exact hek
                    rw [h0, hk']
                  · have h0 : e (ι₁ ⟨0, by omega⟩) = a := he0
                    have hk' : e (ι₁ ⟨k.val, by omega⟩) = b := by
                      have : ι₁ ⟨k.val, by omega⟩ = k := Fin.ext rfl; rw [this]; exact hek
                    rw [h0, hk', Sym2.eq_swap]
                refine ⟨?_, ?_, eIdx (Sum.inr t₂s), ?_, ?_, ?_⟩
                · intro h; apply hnadj
                  rcases Sym2.eq_iff.mp he_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rwa [← h1, ← h2]
                  · exact (h2 ▸ h1 ▸ h).symm
                · rcases Sym2.eq_iff.mp he_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [h1, h2]; exact hdiag
                  · rw [h1, h2, openSegment_symm]; exact hdiag
                · intro heq; have := congrArg eIdx.symm heq
                  rw [hidx, Equiv.symm_apply_apply] at this; cases this
                · change dualSum.Adj (eIdx.symm idx) (eIdx.symm (eIdx (Sum.inr t₂s)))
                  rw [hidx, Equiv.symm_apply_apply]; exact ⟨hi_eq, rfl⟩
                · have hside2 := hpush2 ht₂s
                  have h2a : e (ι₂ ⟨m - k.val, by omega⟩) = a := by rw [hι₂_last]; exact he0
                  have h2b : e (ι₂ ⟨0, by omega⟩) = b := by rw [hι₂_zero]; exact hek
                  rw [h2a, h2b] at hside2
                  rcases Sym2.eq_iff.mp he_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rwa [h1, h2]
                  · rw [h1, h2]; rcases hside2 with h | h | h
                    · exact Or.inl (Sym2.eq_swap.trans h)
                    · exact Or.inr (Or.inl (Sym2.eq_swap.trans h))
                    · exact Or.inr (Or.inr (Sym2.eq_swap.trans h))
              · -- Original boundary edge on the `T₁` side!
                left
                have hadj_m : (polyCycleGraph m).Adj (e (ι₁ x)) (e (ι₁ y)) := by
                  rw [e.map_rel_iff, polyCycleGraph_adj]
                  rcases (polyCycleGraph_adj.mp hadj1) with ⟨hne, h1 | h2⟩
                  · by_cases hx : x.val + 1 < m₁
                    · rw [Nat.mod_eq_of_lt hx] at h1
                      exact ⟨hι₁_inj.ne hne,
                  Or.inl (by dsimp [ι₁]; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
                    · exfalso; apply hdiag_xy
                      have hx_eq : x.val = k.val := by have := x.isLt; omega
                      rw [show x.val + 1 = m₁ by omega, Nat.mod_self] at h1
                      rw [show x = ⟨k.val, by omega⟩ from Fin.ext hx_eq,
                        show y = ⟨0, by omega⟩ from Fin.ext h1.symm, Sym2.eq_swap]
                  · by_cases hy : y.val + 1 < m₁
                    · rw [Nat.mod_eq_of_lt hy] at h2
                      exact ⟨hι₁_inj.ne hne,
                  Or.inr (by dsimp [ι₁]; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
                    · exfalso; apply hdiag_xy
                      have hy_eq : y.val = k.val := by have := y.isLt; omega
                      rw [show y.val + 1 = m₁ by omega, Nat.mod_self] at h2
                      rw [show y = ⟨k.val, by omega⟩ from Fin.ext hy_eq,
                        show x = ⟨0, by omega⟩ from Fin.ext h2.symm]
                refine ⟨hadj_m, fun idx' hside' ↦ ?_⟩
                dsimp only [trisAll] at hside'
                cases hidx' : eIdx.symm idx' with
                | inl i' =>
                  rw [hidx'] at hside'
                  obtain ⟨x', y', hx', hy', hs'⟩ := hpull1 hside'
                  have hx_eq : x' = x := hι₁_inj (e.injective hx')
                  have hy_eq : y' = y := hι₁_inj (e.injective hy')
                  have hi' : i' = i := huniq1 i' (hx_eq ▸ hy_eq ▸ hs')
                  exact eIdx.symm.injective (by rw [hidx, hidx', hi'])
                | inr j' =>
                  rw [hidx'] at hside'
                  obtain ⟨x', y', hx', hy', _⟩ := hpull2 hside'
                  have h1 := himg_inter x x' (e.injective hx'.symm)
                  have h2 := himg_inter y y' (e.injective hy'.symm)
                  exfalso; apply hdiag_xy
                  rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact absurd rfl hadj1.ne
                  · rfl
                  · exact Sym2.eq_swap
                  · exact absurd rfl hadj1.ne
            · -- Internal diagonal of `T₁`: stays internal diagonal of `P`!
              right
              have hnadj_m : ¬ (polyCycleGraph m).Adj (e (ι₁ x)) (e (ι₁ y)) := by
                intro h; apply hnadj1
                rw [e.map_rel_iff, polyCycleGraph_adj] at h
                rcases h with ⟨hne, h1 | h2⟩
                · rw [polyCycleGraph_adj]
                  refine ⟨fun heq ↦ hne (congrArg ι₁ heq), Or.inl ?_⟩
                  dsimp [ι₁] at h1
                  have hx := x.isLt; have hy := y.isLt
                  rw [Nat.mod_eq_of_lt (by omega)] at h1
                  rw [Nat.mod_eq_of_lt (by omega)]; exact h1
                · rw [polyCycleGraph_adj]
                  refine ⟨fun heq ↦ hne (congrArg ι₁ heq), Or.inr ?_⟩
                  dsimp [ι₁] at h2
                  have hx := x.isLt; have hy := y.isLt
                  rw [Nat.mod_eq_of_lt (by omega)] at h2
                  rw [Nat.mod_eq_of_lt (by omega)]; exact h2
              refine ⟨hnadj_m, (hdiag1.trans hsub_in1).trans (by rw [hcurve_Q]),
                eIdx (Sum.inl i'), ?_, ?_, hpush1 hi's⟩
              · intro heq; apply hi'ne
                have := congrArg eIdx.symm heq; rw [hidx, Equiv.symm_apply_apply] at this
                injection this
              · change dualSum.Adj (eIdx.symm idx) (eIdx.symm (eIdx (Sum.inl i')))
                rw [hidx, Equiv.symm_apply_apply]; exact hadj_d
          | inr j =>
            rw [hidx] at hside
            obtain ⟨x, y, rfl, rfl, hxy⟩ := hpull2 hside
            rcases T₂.side_dichotomy j x y hxy with
              ⟨hadj2, huniq2⟩ | ⟨hnadj2, hdiag2, j', hj'ne, hadj_d, hj's⟩
            · by_cases hdiag_xy : s(x, y) = s((⟨m - k.val, by omega⟩ : Fin m₂), ⟨0, by omega⟩)
              · have hj_eq : j = t₂s := ht₂s_uniq j (by
                  rcases Sym2.eq_iff.mp hdiag_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hxy
                  · rcases hxy with h | h | h
                    · exact Or.inl (Sym2.eq_swap.trans h)
                    · exact Or.inr (Or.inl (Sym2.eq_swap.trans h))
                    · exact Or.inr (Or.inr (Sym2.eq_swap.trans h)))
                right
                have h2a : e (ι₂ ⟨m - k.val, by omega⟩) = a := by rw [hι₂_last]; exact he0
                have h2b : e (ι₂ ⟨0, by omega⟩) = b := by rw [hι₂_zero]; exact hek
                have he_xy : s(e (ι₂ x), e (ι₂ y)) = s(a, b) := by
                  rcases Sym2.eq_iff.mp hdiag_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rw [h2a, h2b]
                  · rw [h2a, h2b, Sym2.eq_swap]
                refine ⟨?_, ?_, eIdx (Sum.inl t₁s), ?_, ?_, ?_⟩
                · intro h; apply hnadj
                  rcases Sym2.eq_iff.mp he_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rwa [← h1, ← h2]
                  · exact (h2 ▸ h1 ▸ h).symm
                · rcases Sym2.eq_iff.mp he_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [h1, h2]; exact hdiag
                  · rw [h1, h2, openSegment_symm]; exact hdiag
                · intro heq; have := congrArg eIdx.symm heq
                  rw [hidx, Equiv.symm_apply_apply] at this; cases this
                · change dualSum.Adj (eIdx.symm idx) (eIdx.symm (eIdx (Sum.inl t₁s)))
                  rw [hidx, Equiv.symm_apply_apply]; exact ⟨hj_eq, rfl⟩
                · have hside1 := hpush1 ht₁s
                  have h1a : e (ι₁ ⟨0, by omega⟩) = a := he0
                  have h1b : e (ι₁ ⟨k.val, by omega⟩) = b := by
                    have : ι₁ ⟨k.val, by omega⟩ = k := Fin.ext rfl; rw [this]; exact hek
                  rw [h1a, h1b] at hside1
                  rcases Sym2.eq_iff.mp he_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rwa [h1, h2]
                  · rw [h1, h2]; rcases hside1 with h | h | h
                    · exact Or.inl (Sym2.eq_swap.trans h)
                    · exact Or.inr (Or.inl (Sym2.eq_swap.trans h))
                    · exact Or.inr (Or.inr (Sym2.eq_swap.trans h))
              · left
                have hadj_m : (polyCycleGraph m).Adj (e (ι₂ x)) (e (ι₂ y)) := by
                  rw [e.map_rel_iff, polyCycleGraph_adj]
                  rcases (polyCycleGraph_adj.mp hadj2) with ⟨hne, h1 | h2⟩
                  · by_cases hx : x.val + 1 < m₂
                    · rw [Nat.mod_eq_of_lt hx] at h1
                      refine ⟨hι₂_inj.ne hne, Or.inl ?_⟩
                      dsimp only [ι₂]; rw [dite_eq_left (by omega)]
                      by_cases hy : k.val + y.val < m
                      · rw [dite_eq_left hy]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
                      · rw [dite_eq_right hy]; dsimp
                        rw [show k.val + x.val + 1 = m by omega, Nat.mod_self]
                    · exfalso; apply hdiag_xy
                      have hx_eq : x.val = m - k.val := by have := x.isLt; omega
                      rw [show x.val + 1 = m₂ by omega, Nat.mod_self] at h1
                      rw [show x = ⟨m - k.val, by omega⟩ from Fin.ext hx_eq,
                        show y = ⟨0, by omega⟩ from Fin.ext h1.symm]
                  · by_cases hy : y.val + 1 < m₂
                    · rw [Nat.mod_eq_of_lt hy] at h2
                      refine ⟨hι₂_inj.ne hne, Or.inr ?_⟩
                      dsimp only [ι₂]; rw [dite_eq_left (by omega)]
                      by_cases hx : k.val + x.val < m
                      · rw [dite_eq_left hx]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
                      · rw [dite_eq_right hx]; dsimp
                        rw [show k.val + y.val + 1 = m by omega, Nat.mod_self]
                    · exfalso; apply hdiag_xy
                      have hy_eq : y.val = m - k.val := by have := y.isLt; omega
                      rw [show y.val + 1 = m₂ by omega, Nat.mod_self] at h2
                      rw [show y = ⟨m - k.val, by omega⟩ from Fin.ext hy_eq,
                        show x = ⟨0, by omega⟩ from Fin.ext h2.symm, Sym2.eq_swap]
                refine ⟨hadj_m, fun idx' hside' ↦ ?_⟩
                dsimp only [trisAll] at hside'
                cases hidx' : eIdx.symm idx' with
                | inl i' =>
                  rw [hidx'] at hside'
                  obtain ⟨x', y', hx', hy', _⟩ := hpull1 hside'
                  have h1 := himg_inter x' x (e.injective hx')
                  have h2 := himg_inter y' y (e.injective hy')
                  exfalso; apply hdiag_xy
                  rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
                  · exact absurd rfl hadj2.ne
                  · rfl
                  · exact Sym2.eq_swap
                  · exact absurd rfl hadj2.ne
                | inr j' =>
                  rw [hidx'] at hside'
                  obtain ⟨x', y', hx', hy', hs'⟩ := hpull2 hside'
                  have hx_eq : x' = x := hι₂_inj (e.injective hx')
                  have hy_eq : y' = y := hι₂_inj (e.injective hy')
                  have hj' : j' = j := huniq2 j' (hx_eq ▸ hy_eq ▸ hs')
                  exact eIdx.symm.injective (by rw [hidx, hidx', hj'])
            · right
              have hnadj_m : ¬ (polyCycleGraph m).Adj (e (ι₂ x)) (e (ι₂ y)) := by
                intro h; apply hnadj2
                rw [e.map_rel_iff, polyCycleGraph_adj] at h
                rcases h with ⟨hne, h1 | h2⟩
                · rw [polyCycleGraph_adj]
                  refine ⟨fun heq ↦ hne (congrArg ι₂ heq), Or.inl ?_⟩
                  simp only [ι₂, apply_dite Fin.val] at h1
                  have hx := x.isLt; have hy := y.isLt
                  split_ifs at h1 with hx_lt hy_lt
                  · by_cases hxm : k.val + x.val + 1 < m
                    · rw [Nat.mod_eq_of_lt hxm] at h1; rw [Nat.mod_eq_of_lt (by omega)]; omega
                    · rw [show k.val + x.val + 1 = m by omega, Nat.mod_self] at h1; omega
                  · by_cases hxm : k.val + x.val + 1 < m
                    · rw [Nat.mod_eq_of_lt hxm] at h1; omega
                    · rw [Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
                · rw [polyCycleGraph_adj]
                  refine ⟨fun heq ↦ hne (congrArg ι₂ heq), Or.inr ?_⟩
                  simp only [ι₂, apply_dite Fin.val] at h2
                  have hx := x.isLt; have hy := y.isLt
                  split_ifs at h2 with hy_lt hx_lt
                  · by_cases hym : k.val + y.val + 1 < m
                    · rw [Nat.mod_eq_of_lt hym] at h2; rw [Nat.mod_eq_of_lt (by omega)]; omega
                    · rw [show k.val + y.val + 1 = m by omega, Nat.mod_self] at h2; omega
                  · by_cases hym : k.val + y.val + 1 < m
                    · rw [Nat.mod_eq_of_lt hym] at h2; omega
                    · rw [Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
              refine ⟨hnadj_m, (hdiag2.trans hsub_in2).trans (by rw [hcurve_Q]),
                eIdx (Sum.inr j'), ?_, ?_, hpush2 hj's⟩
              · intro heq; apply hj'ne
                have := congrArg eIdx.symm heq; rw [hidx, Equiv.symm_apply_apply] at this
                injection this
              · change dualSum.Adj (eIdx.symm idx) (eIdx.symm (eIdx (Sum.inr j')))
                rw [hidx, Equiv.symm_apply_apply]; exact hadj_d }⟩

end

end Papers.arxiv_2108_07441
