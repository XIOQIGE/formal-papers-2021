module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.Defs
public import Papers.arxiv_2101_01945.RAMEnum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.3: Restricted RPQ Classes (`BTRPQ`, `SRPQ`, `AltClosure`) & Semantics

Defines the restricted regular path query classes from Section 7.3:
- `IsSymAlt`: finite alternations of alphabet symbols `(x₁ | ... | x_k)` (`x_i ∈ Σ`).
- `BTRPQStar`, `BTRPQPlus`, `BTRPQ`: basic transitive RPQs `(x₁ | ... | x_k)*` and
  `(x₁ | ... | x_k)⁺`.
- `SRPQ`: short RPQs `(x₁ | ... | x_k)` and `(x₁ | ... | x_k)(y₁ | ... | y_{k'})`.
- `AltClosure Q`: alternation closure `⋁(Q)` of any query class `Q ⊆ RE Σ`.
- Domain-restricted enumeration predicates `RAMEnumerator.EnumeratesOn`,
  `RAMEnumerator.EnumeratesSemiSortedOn`, `RAMEnumerator.HasPrepAndDelayOn`.
- Semantic characterizations of `D.rpqEvalNat q` for `IsSymAlt`, `SRPQ`, `BTRPQStar`, `BTRPQPlus`,
  and `AltClosure`, plus the exact prefix-token structure used by the Word-RAM enumerators.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Domain-Restricted Static Enumeration Predicates -/

namespace RAMEnumerator

/-- `E` enumerates `target x` without duplicates on all inputs `x` satisfying `dom x`. -/
@[expose] def EnumeratesOn {I : Type*} (E : RAMEnumerator) (dom : I → Prop)
    (enc : I → RAMInput) (target : I → Finset (ℕ × ℕ)) : Prop :=
  ∀ x : I, dom x →
    let inp := enc x
    let fuel := (target x).card + 1
    let (st0, sp, mp) := E.prep.exec inp .init
    let (items, _, _, done) := E.runTrace inp fuel st0
    done = true ∧
    items.Nodup ∧
    (∀ p, p ∈ items ↔ p ∈ target x) ∧
    mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
    E.TraceWordBounded inp fuel (1 + sp) st0

theorem EnumeratesOn_iff {I : Type*} (E : RAMEnumerator) (dom : I → Prop) (enc : I → RAMInput)
    (target : I → Finset (ℕ × ℕ)) :
    EnumeratesOn E dom enc target ↔
      ∀ x : I, dom x →
        let inp := enc x
        let fuel := (target x).card + 1
        let (st0, sp, mp) := E.prep.exec inp .init
        let (items, _, _, done) := E.runTrace inp fuel st0
        done = true ∧
        items.Nodup ∧
        (∀ p, p ∈ items ↔ p ∈ target x) ∧
        mp ≤ (inp.baseBound + (1 + sp) + 2) ^ E.wExp ∧
        E.TraceWordBounded inp fuel (1 + sp) st0 := Iff.rfl

/-- `E` enumerates `target x` in semi-sorted order (nondecreasing first coordinate) on `dom`. -/
@[expose] def EnumeratesSemiSortedOn {I : Type*} (E : RAMEnumerator) (dom : I → Prop)
    (enc : I → RAMInput) (target : I → Finset (ℕ × ℕ)) : Prop :=
  E.EnumeratesOn dom enc target ∧
  ∀ x : I, dom x →
    ((E.runAll (enc x) ((target x).card + 1)).1).Pairwise (fun a b ↦ a.1 ≤ b.1)

/-- `E` achieves preprocessing `O(max 1 (p x))` and worst-case delay `O(max 1 (d x))` on `dom`. -/
@[expose] def HasPrepAndDelayOn {I : Type*} (E : RAMEnumerator) (dom : I → Prop)
    (enc : I → RAMInput) (target : I → Finset (ℕ × ℕ)) (p d : I → ℝ) : Prop :=
  (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : I, dom x →
    ((E.runAll (enc x) ((target x).card + 1)).2.1 : ℝ) ≤ C₁ * max 1 (p x)) ∧
  (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x : I, dom x →
    ((E.runAll (enc x) ((target x).card + 1)).2.2.1 : ℝ) ≤ C₂ * max 1 (d x))

end RAMEnumerator

/-! ### 2. Restricted RPQ Classes: `IsSymAlt`, `BTRPQ`, `SRPQ`, `AltClosure` -/

/-- Finite nonempty alternation of alphabet symbols `(x₁ | ... | x_k)` with `x_i ∈ Σ`. -/
inductive IsSymAlt {Sym : Type*} : RE Sym → Prop
  | sym (a : Sym) : IsSymAlt (.atom (some a))
  | alt {α β : RE Sym} : IsSymAlt α → IsSymAlt β → IsSymAlt (.alt α β)

/-- Set of symbols occurring in a regular expression `r` (specifically for `IsSymAlt`). -/
@[expose] def RE.symSet {Sym : Type*} [DecidableEq Sym] : RE Sym → Finset Sym
  | .atom none => ∅
  | .atom (some a) => {a}
  | .concat α β => α.symSet ∪ β.symSet
  | .alt α β => α.symSet ∪ β.symSet
  | .plus α => α.symSet

@[simp] theorem RE.symSet_atom_none {Sym : Type*} [DecidableEq Sym] :
    (RE.atom (none : Option Sym)).symSet = ∅ := rfl
@[simp] theorem RE.symSet_atom_some {Sym : Type*} [DecidableEq Sym] (a : Sym) :
    (RE.atom (some a)).symSet = {a} := rfl
@[simp] theorem RE.symSet_concat {Sym : Type*} [DecidableEq Sym] (α β : RE Sym) :
    (RE.concat α β).symSet = α.symSet ∪ β.symSet := rfl
@[simp] theorem RE.symSet_alt {Sym : Type*} [DecidableEq Sym] (α β : RE Sym) :
    (RE.alt α β).symSet = α.symSet ∪ β.symSet := rfl
@[simp] theorem RE.symSet_plus {Sym : Type*} [DecidableEq Sym] (α : RE Sym) :
    (RE.plus α).symSet = α.symSet := rfl

theorem IsSymAlt.mem_lang_iff {Sym : Type*} [DecidableEq Sym] {r : RE Sym}
    (hr : IsSymAlt r) (w : List Sym) :
    w ∈ r.lang ↔ ∃ a ∈ r.symSet, w = [a] := by
  induction hr with
  | sym a =>
    simp only [RE.lang_atom_some,
      RE.symSet, Finset.mem_singleton, exists_eq_left]
    exact Set.mem_singleton_iff
  | alt _ _ ih₁ ih₂ =>
    simp only [RE.lang_alt,
      RE.symSet, Language.mem_add, Finset.mem_union, ih₁, ih₂]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨a, Or.inl ha, rfl⟩
      · exact ⟨a, Or.inr ha, rfl⟩
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr ⟨a, ha, rfl⟩

/-- Star basic transitive RPQs: `q = (x₁ | ... | x_k)* = RE.star r` with `IsSymAlt r`. -/
@[expose] def BTRPQStar {Sym : Type*} : Set (RE Sym) :=
  { q | ∃ r, IsSymAlt r ∧ q = RE.star r }

/-- Plus basic transitive RPQs: `q = (x₁ | ... | x_k)⁺ = RE.plus r` with `IsSymAlt r`. -/
@[expose] def BTRPQPlus {Sym : Type*} : Set (RE Sym) :=
  { q | ∃ r, IsSymAlt r ∧ q = .plus r }

/-- Basic transitive RPQs `BTRPQ = BTRPQStar ∪ BTRPQPlus`. -/
@[expose] def BTRPQ {Sym : Type*} : Set (RE Sym) :=
  BTRPQStar ∪ BTRPQPlus

/-- Short RPQs `SRPQ`: `(x₁ | ... | x_k)` or `(x₁ | ... | x_k)(y₁ | ... | y_{k'})`. -/
@[expose] def SRPQ {Sym : Type*} : Set (RE Sym) :=
  { q | IsSymAlt q ∨ ∃ r₁ r₂, IsSymAlt r₁ ∧ IsSymAlt r₂ ∧ q = .concat r₁ r₂ }

/-- Alternation closure `⋁(Q)`: finite nonempty alternations of queries from `Q`. -/
inductive AltClosure {Sym : Type*} (Q : Set (RE Sym)) : RE Sym → Prop
  | base {q : RE Sym} : q ∈ Q → AltClosure Q q
  | alt {q₁ q₂ : RE Sym} : AltClosure Q q₁ → AltClosure Q q₂ → AltClosure Q (.alt q₁ q₂)

/-! ### 3. Semantic Characterizations of `D.rpqEvalNat q` -/

/-- Edge relation in `D : AdjGraphDB Sym` filtered to a symbol set `S : Finset Sym`. -/
@[expose] def AdjGraphDB.hasSymEdge {Sym : Type*}
    (D : AdjGraphDB Sym) (S : Finset Sym) (u v : ℕ) : Prop :=
  ∃ (hu : u < D.numVerts) (hv : v < D.numVerts) (a : Sym),
    a ∈ S ∧ (⟨v, hv⟩ : Fin D.numVerts) ∈ D.adj ⟨u, hu⟩ (some a)

theorem AdjGraphDB.hasSymEdge_iff_graph {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (S : Finset Sym) (u v : ℕ) :
    D.hasSymEdge S u v ↔
      ∃ (hu : u < D.numVerts) (hv : v < D.numVerts) (a : Sym),
        a ∈ S ∧ ((⟨u, hu⟩ : Fin D.numVerts), some a, (⟨v, hv⟩ : Fin D.numVerts)) ∈
          D.toGraphDB.graph.edges := by
  simp only [hasSymEdge, AdjGraphDB.toGraphDB_eq, AdjSigmaGraph.mem_toSigmaGraph_edges]

private theorem mem_toGraphDB_verts {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (x : Fin D.numVerts) : x ∈ D.toGraphDB.graph.verts :=
  Finset.mem_univ x

theorem rpqEvalNat_isSymAlt {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) {r : RE Sym} (hr : IsSymAlt r) (u v : ℕ) :
    (u, v) ∈ D.rpqEvalNat r ↔ D.hasSymEdge r.symSet u v := by
  rw [AdjGraphDB.mem_rpqEvalNat_iff, D.hasSymEdge_iff_graph]
  constructor
  · rintro ⟨hu, hv, ⟨_, _, p, hp⟩⟩
    rw [hr.mem_lang_iff] at hp
    rcases hp with ⟨a, ha, hw⟩
    cases p with
    | nil _ => simp at hw
    | @cons _ _ _ c1 he p' =>
      cases c1 with
      | none => exact (D.toGraphDB.no_eps _ _ he).elim
      | some a1 =>
        cases p' with
        | nil _ =>
          simp only [SigmaGraph.Path.word_nil, SigmaGraph.Path.word_cons, Option.toList,
            List.cons_append, List.nil_append, List.cons.injEq, and_true] at hw
          subst hw
          exact ⟨hu, hv, a1, ha, he⟩
        | @cons _ _ _ c2 he2 _ =>
          cases c2 with
          | none => exact (D.toGraphDB.no_eps _ _ he2).elim
          | some _ => simp [Option.toList] at hw
  · rintro ⟨hu, hv, a, ha, he⟩
    refine ⟨hu, hv, mem_toGraphDB_verts D ⟨u, hu⟩, mem_toGraphDB_verts D ⟨v, hv⟩,
      .cons he (.nil (mem_toGraphDB_verts D ⟨v, hv⟩)), ?_⟩
    rw [hr.mem_lang_iff]
    exact ⟨a, ha, rfl⟩

theorem rpqEvalNat_concat_isSymAlt {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) {r₁ r₂ : RE Sym} (h₁ : IsSymAlt r₁) (h₂ : IsSymAlt r₂) (u w : ℕ) :
    (u, w) ∈ D.rpqEvalNat (.concat r₁ r₂) ↔
      ∃ v, D.hasSymEdge r₁.symSet u v ∧ D.hasSymEdge r₂.symSet v w := by
  rw [AdjGraphDB.mem_rpqEvalNat_iff]
  simp only [D.hasSymEdge_iff_graph]
  constructor
  · rintro ⟨hu, hw, ⟨_, _, p, hp⟩⟩
    simp only [RE.lang_concat,
      Language.mem_mul, h₁.mem_lang_iff, h₂.mem_lang_iff] at hp
    rcases hp with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hword⟩
    cases p with
    | nil _ => simp at hword
    | @cons _ v1 _ c1 he1 p1 =>
      cases c1 with
      | none => exact (D.toGraphDB.no_eps _ _ he1).elim
      | some a1 =>
        cases p1 with
        | nil _ => simp [Option.toList] at hword
        | @cons _ _ _ c2 he2 p2 =>
          cases c2 with
          | none => exact (D.toGraphDB.no_eps _ _ he2).elim
          | some b1 =>
            cases p2 with
            | nil _ =>
              simp only [SigmaGraph.Path.word_nil, SigmaGraph.Path.word_cons, Option.toList,
                List.cons_append, List.nil_append, List.cons.injEq, and_true] at hword
              rcases hword with ⟨rfl, rfl⟩
              exact ⟨v1.val, ⟨hu, v1.isLt, a, ha, he1⟩, ⟨v1.isLt, hw, b, hb, he2⟩⟩
            | @cons _ _ _ c3 he3 _ =>
              cases c3 with
              | none => exact (D.toGraphDB.no_eps _ _ he3).elim
              | some _ => simp [Option.toList] at hword
  · rintro ⟨v, ⟨hu, hv, a, ha, he1⟩, ⟨_, hw, b, hb, he2⟩⟩
    refine ⟨hu, hw, mem_toGraphDB_verts D ⟨u, hu⟩, mem_toGraphDB_verts D ⟨w, hw⟩,
      .cons he1 (.cons he2 (.nil (mem_toGraphDB_verts D ⟨w, hw⟩))), ?_⟩
    simp only [RE.lang_concat,
      Language.mem_mul, h₁.mem_lang_iff, h₂.mem_lang_iff]
    exact ⟨[a], ⟨a, ha, rfl⟩, [b], ⟨b, hb, rfl⟩, rfl⟩

private theorem mem_kstar_symAlt_iff {Sym : Type*} [DecidableEq Sym] {r : RE Sym}
    (hr : IsSymAlt r) (w : List Sym) :
    w ∈ KStar.kstar r.lang ↔ ∀ a ∈ w, a ∈ r.symSet := by
  constructor
  · intro hw
    rw [Language.mem_kstar] at hw
    rcases hw with ⟨L, rfl, hL⟩
    intro a ha
    rw [List.mem_flatten] at ha
    rcases ha with ⟨x, hxL, hax⟩
    have hx := (hr.mem_lang_iff x).mp (hL x hxL)
    rcases hx with ⟨b, hb, rfl⟩
    simp only [List.mem_singleton] at hax
    subst hax; exact hb
  · intro h
    rw [Language.mem_kstar]
    refine ⟨w.map (fun a ↦ [a]), ?_, ?_⟩
    · induction w with
      | nil => rfl
      | cons a ws ih =>
        rw [List.map_cons, List.flatten_cons, ← ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))]
        rfl
    · intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨a, haw, rfl⟩
      exact (hr.mem_lang_iff [a]).mpr ⟨a, h a haw, rfl⟩

private theorem path_transGen_hasSymEdge {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (S : Finset Sym) {x y : Fin D.numVerts}
    (p : D.toGraphDB.graph.Path x y) (hall : ∀ c ∈ p.word, c ∈ S) (hne : p.word ≠ []) :
    Relation.TransGen (D.hasSymEdge S) x.val y.val := by
  induction p with
  | nil _ => simp at hne
  | @cons x y z c he p' ih =>
    cases c with
    | none => exact (D.toGraphDB.no_eps _ _ he).elim
    | some a =>
      have hxy : D.hasSymEdge S x.val y.val :=
        (D.hasSymEdge_iff_graph S x.val y.val).mpr
          ⟨x.isLt, y.isLt, a, hall a (by simp [Option.toList]), he⟩
      cases p' with
      | nil _ => exact .single hxy
      | @cons y' w' z' c' he' p'' =>
        have hne' : (SigmaGraph.Path.cons he' p'').word ≠ [] := by
          cases c' with
          | none => exact (D.toGraphDB.no_eps _ _ he').elim
          | some _ => simp [Option.toList]
        have hall' : ∀ d ∈ (SigmaGraph.Path.cons he' p'').word, d ∈ S := fun d hd ↦
          hall d (by simp only [SigmaGraph.Path.word_cons,
            Option.toList, List.cons_append, List.nil_append, List.mem_cons]; exact Or.inr hd)
        exact Relation.TransGen.head hxy (ih hall' hne')

theorem rpqEvalNat_btrpqPlus {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) {r : RE Sym} (hr : IsSymAlt r) (u v : ℕ) :
    (u, v) ∈ D.rpqEvalNat (.plus r) ↔ Relation.TransGen (D.hasSymEdge r.symSet) u v := by
  rw [AdjGraphDB.mem_rpqEvalNat_iff]
  constructor
  · rintro ⟨hu, hv, ⟨_, _, p, hp⟩⟩
    simp only [RE.lang_plus,
      Language.mem_mul, hr.mem_lang_iff, mem_kstar_symAlt_iff hr] at hp
    rcases hp with ⟨_, ⟨a, ha, rfl⟩, w2, hw2, hword⟩
    have hall : ∀ c ∈ p.word, c ∈ r.symSet := by
      intro c hc
      rw [← hword] at hc
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
      rcases hc with rfl | hc2
      · exact ha
      · exact hw2 c hc2
    have hne : p.word ≠ [] := by rw [← hword]; simp
    exact path_transGen_hasSymEdge D r.symSet p hall hne
  · intro htr
    induction htr with
    | single hxy =>
      rcases (D.hasSymEdge_iff_graph r.symSet _ _).mp hxy with ⟨hu, hv, a, ha, he⟩
      refine ⟨hu, hv, mem_toGraphDB_verts D ⟨_, hu⟩, mem_toGraphDB_verts D ⟨_, hv⟩,
        .cons he (.nil (mem_toGraphDB_verts D ⟨_, hv⟩)), ?_⟩
      simp only [
        RE.lang_plus, Language.mem_mul, hr.mem_lang_iff, mem_kstar_symAlt_iff hr]
      exact ⟨[a], ⟨a, ha, rfl⟩, [], by simp, rfl⟩
    | tail _ hbc ih =>
      rcases ih with ⟨hu, hb, _, _, p, hp⟩
      rcases (D.hasSymEdge_iff_graph r.symSet _ _).mp hbc with ⟨_, hc, a, ha, he⟩
      refine ⟨hu, hc, mem_toGraphDB_verts D ⟨_, hu⟩, mem_toGraphDB_verts D ⟨_, hc⟩,
        p.append (.cons he (.nil (mem_toGraphDB_verts D ⟨_, hc⟩))), ?_⟩
      rw [SigmaGraph.Path.word_append]
      simp only [
        RE.lang_plus, Language.mem_mul, hr.mem_lang_iff, mem_kstar_symAlt_iff hr] at hp ⊢
      rcases hp with ⟨_, ⟨a0, ha0, rfl⟩, w2, hw2, hword⟩
      refine ⟨[a0], ⟨a0, ha0, rfl⟩, w2 ++ [a], ?_, ?_⟩
      · intro d hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hw2 d hd
        · exact ha
      · simp [Option.toList, ← hword]

theorem rpqEvalNat_btrpqStar {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) {r : RE Sym} (hr : IsSymAlt r) (u v : ℕ) :
    (u, v) ∈ D.rpqEvalNat (RE.star r) ↔
      u < D.numVerts ∧ Relation.ReflTransGen (D.hasSymEdge r.symSet) u v := by
  have hstar : (u, v) ∈ D.rpqEvalNat (RE.star r) ↔
      (u, v) ∈ D.rpqEvalNat (.plus r) ∨ (u, v) ∈ D.rpqEvalNat (.atom none) := by
    simp only [AdjGraphDB.mem_rpqEvalNat_iff, rpqEval_eq, Set.mem_ofPred_eq, RE.star_eq,
      RE.lang_atom_none, RE.lang_alt, RE.lang_plus,
      Language.mem_add]
    constructor
    · rintro ⟨hu, hv, hs, ht, p, hp | hp⟩
      · exact Or.inl ⟨hu, hv, hs, ht, p, hp⟩
      · exact Or.inr ⟨hu, hv, hs, ht, p, hp⟩
    · rintro (⟨hu, hv, hs, ht, p, hp⟩ | ⟨hu, hv, hs, ht, p, hp⟩)
      · exact ⟨hu, hv, hs, ht, p, Or.inl hp⟩
      · exact ⟨hu, hv, hs, ht, p, Or.inr hp⟩
  have heps : (u, v) ∈ D.rpqEvalNat (.atom none) ↔ u < D.numVerts ∧ u = v := by
    rw [AdjGraphDB.mem_rpqEvalNat_iff]
    constructor
    · rintro ⟨hu, hv, _, _, p, hp⟩
      change p.word = [] at hp
      cases p with
      | nil _ => exact ⟨hu, rfl⟩
      | @cons _ _ _ c he _ =>
        cases c with
        | none => exact (D.toGraphDB.no_eps _ _ he).elim
        | some _ => simp [Option.toList] at hp
    · rintro ⟨hu, rfl⟩
      refine ⟨hu, hu, mem_toGraphDB_verts D ⟨u, hu⟩, mem_toGraphDB_verts D ⟨u, hu⟩,
        .nil (mem_toGraphDB_verts D ⟨u, hu⟩), ?_⟩
      exact rfl
  have htr_lt : ∀ {x y}, Relation.TransGen (D.hasSymEdge r.symSet) x y → x < D.numVerts := by
    intro x y h
    induction h with
    | single h => exact h.1
    | tail _ _ ih => exact ih
  rw [hstar, rpqEvalNat_btrpqPlus D hr, heps, Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · rintro (htr | ⟨hu, rfl⟩)
    · exact ⟨htr_lt htr, Or.inr htr⟩
    · exact ⟨hu, Or.inl rfl⟩
  · rintro ⟨hu, rfl | htr⟩
    · exact Or.inr ⟨hu, rfl⟩
    · exact Or.inl htr

theorem rpqEvalNat_alt {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (α β : RE Sym) (p : ℕ × ℕ) :
    p ∈ D.rpqEvalNat (.alt α β) ↔ p ∈ D.rpqEvalNat α ∨ p ∈ D.rpqEvalNat β := by
  rcases p with ⟨u, v⟩
  simp only [AdjGraphDB.mem_rpqEvalNat_iff, rpqEval_eq, Set.mem_ofPred_eq,
    RE.lang_alt, Language.mem_add]
  constructor
  · rintro ⟨hu, hv, hs, ht, path, h | h⟩
    · exact Or.inl ⟨hu, hv, hs, ht, path, h⟩
    · exact Or.inr ⟨hu, hv, hs, ht, path, h⟩
  · rintro (⟨hu, hv, hs, ht, path, h⟩ | ⟨hu, hv, hs, ht, path, h⟩)
    · exact ⟨hu, hv, hs, ht, path, Or.inl h⟩
    · exact ⟨hu, hv, hs, ht, path, Or.inr h⟩

/-! ### 4. Top-Level Alternation Splitter for `AltClosure (SRPQ ∪ BTRPQ)` -/

/-- Canonical top-level alternation splitter that keeps `RE.star r = .alt (.plus r) (.atom none)`
intact while flattening all other top-level `.alt` nodes into a nonempty list of leaf queries. -/
@[expose] def RE.splitAlt {Sym : Type*} : RE Sym → List (RE Sym)
  | .alt α (.atom none) => [.alt α (.atom none)]
  | .alt α β => α.splitAlt ++ β.splitAlt
  | q => [q]

@[simp] theorem RE.splitAlt_atom {Sym : Type*} (x : Option Sym) :
    (RE.atom x).splitAlt = [.atom x] := rfl
@[simp] theorem RE.splitAlt_concat {Sym : Type*} (α β : RE Sym) :
    (RE.concat α β).splitAlt = [.concat α β] := rfl
@[simp] theorem RE.splitAlt_plus {Sym : Type*} (α : RE Sym) :
    (RE.plus α).splitAlt = [.plus α] := rfl
@[simp] theorem RE.splitAlt_alt_none {Sym : Type*} (α : RE Sym) :
    (RE.alt α (.atom none)).splitAlt = [.alt α (.atom none)] := rfl
@[simp] theorem RE.splitAlt_alt_some {Sym : Type*} (α : RE Sym) (a : Sym) :
    (RE.alt α (.atom (some a))).splitAlt = α.splitAlt ++ (RE.atom (some a)).splitAlt := rfl
@[simp] theorem RE.splitAlt_alt_concat {Sym : Type*} (α β γ : RE Sym) :
    (RE.alt α (.concat β γ)).splitAlt = α.splitAlt ++ (RE.concat β γ).splitAlt := rfl
@[simp] theorem RE.splitAlt_alt_alt {Sym : Type*} (α β γ : RE Sym) :
    (RE.alt α (.alt β γ)).splitAlt = α.splitAlt ++ (RE.alt β γ).splitAlt := rfl
@[simp] theorem RE.splitAlt_alt_plus {Sym : Type*} (α β : RE Sym) :
    (RE.alt α (.plus β)).splitAlt = α.splitAlt ++ (RE.plus β).splitAlt := rfl

theorem RE.splitAlt_nonempty {Sym : Type*} (q : RE Sym) : q.splitAlt ≠ [] := by
  induction q with
  | atom _ => simp [splitAlt]
  | concat _ _ => simp [splitAlt]
  | plus _ => simp [splitAlt]
  | alt α β ih₁ _ =>
    cases β with
    | atom a =>
      cases a with
      | none => simp [splitAlt]
      | some a => simp [splitAlt, ih₁]
    | concat _ _ => simp [splitAlt, ih₁]
    | alt _ _ => simp [splitAlt, ih₁]
    | plus _ => simp [splitAlt, ih₁]

theorem RE.splitAlt_length_le {Sym : Type*} (q : RE Sym) :
    q.splitAlt.length ≤ q.nodeCount := by
  induction q with
  | atom _ => simp [splitAlt, nodeCount]
  | concat _ _ => simp [splitAlt, nodeCount]; omega
  | plus _ => simp [splitAlt, nodeCount]
  | alt α β ih₁ ih₂ =>
    cases β with
    | atom a =>
      cases a with
      | none => simp [splitAlt, nodeCount]
      | some a => simp [splitAlt, nodeCount] at ih₁ ih₂ ⊢; omega
    | concat _ _ => simp [splitAlt, nodeCount] at ih₁ ih₂ ⊢; omega
    | alt _ _ => simp [splitAlt, nodeCount] at ih₁ ih₂ ⊢; omega
    | plus _ => simp [splitAlt, nodeCount] at ih₁ ih₂ ⊢; omega

theorem RE.splitAlt_size_le {Sym : Type*} {q q' : RE Sym} (hq' : q' ∈ q.splitAlt) :
    q'.size ≤ q.size := by
  induction q with
  | atom _ => simp only [splitAlt, List.mem_singleton] at hq'; subst hq'; exact le_rfl
  | concat _ _ => simp only [splitAlt, List.mem_singleton] at hq'; subst hq'; exact le_rfl
  | plus _ => simp only [splitAlt, List.mem_singleton] at hq'; subst hq'; exact le_rfl
  | alt α β ih₁ ih₂ =>
    cases β with
    | atom a =>
      cases a with
      | none => simp only [splitAlt, List.mem_singleton] at hq'; subst hq'; exact le_rfl
      | some a =>
        simp only [splitAlt, List.mem_append] at hq'
        rcases hq' with h1 | h2
        · exact (ih₁ h1).trans (by simp; omega)
        · exact (ih₂ h2).trans (by simp)
    | concat _ _ =>
      simp only [splitAlt, List.mem_append] at hq'
      rcases hq' with h1 | h2
      · exact (ih₁ h1).trans (by simp; omega)
      · exact (ih₂ h2).trans (by simp)
    | alt _ _ =>
      simp only [splitAlt, List.mem_append] at hq'
      rcases hq' with h1 | h2
      · exact (ih₁ h1).trans (by simp; omega)
      · exact (ih₂ h2).trans (by simp)
    | plus _ =>
      simp only [splitAlt, List.mem_append] at hq'
      rcases hq' with h1 | h2
      · exact (ih₁ h1).trans (by simp; omega)
      · exact (ih₂ h2).trans (by simp)

theorem RE.mem_rpqEvalNat_splitAlt {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    (D : AdjGraphDB Sym) (q : RE Sym) (p : ℕ × ℕ) :
    p ∈ D.rpqEvalNat q ↔ ∃ q' ∈ q.splitAlt, p ∈ D.rpqEvalNat q' := by
  induction q with
  | atom _ => simp [splitAlt]
  | concat _ _ => simp [splitAlt]
  | plus _ => simp [splitAlt]
  | alt α β ih₁ ih₂ =>
    cases β with
    | atom a =>
      cases a with
      | none => simp [splitAlt]
      | some a =>
        rw [rpqEvalNat_alt, ih₁, ih₂]
        simp [splitAlt, or_and_right, exists_or]
    | concat _ _ =>
      rw [rpqEvalNat_alt, ih₁, ih₂]
      simp [splitAlt, or_and_right, exists_or]
    | alt _ _ =>
      rw [rpqEvalNat_alt, ih₁, ih₂]
      simp [splitAlt, or_and_right, exists_or]
    | plus _ =>
      rw [rpqEvalNat_alt, ih₁, ih₂]
      simp [splitAlt, or_and_right, exists_or]

theorem IsSymAlt.ne_eps {Sym : Type*} {r : RE Sym} (hr : IsSymAlt r) : r ≠ .atom none := by
  cases hr <;> simp

theorem AltClosure.ne_eps_of_srpq_btrpq {Sym : Type*} {q : RE Sym}
    (hq : AltClosure (SRPQ ∪ BTRPQ) q) : q ≠ .atom none := by
  cases hq with
  | base h =>
    rcases h with (hsa | ⟨_, _, _, _, rfl⟩) | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)
    · exact hsa.ne_eps
    · simp
    · simp [RE.star_eq]
    · simp
  | alt _ _ => simp

theorem RE.splitAlt_mem_srpq_btrpq {Sym : Type*} {q : RE Sym}
    (hq : AltClosure (SRPQ ∪ BTRPQ) q) :
    ∀ q' ∈ q.splitAlt, q' ∈ SRPQ ∪ BTRPQ := by
  induction hq with
  | base h =>
    rcases h with (hsa | ⟨r₁, r₂, h₁, h₂, rfl⟩) | (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · induction hsa with
      | sym a =>
        intro q' hq'
        simp only [splitAlt, List.mem_singleton] at hq'
        subst hq'
        exact Or.inl (Or.inl (.sym a))
      | @alt α β h₁ h₂ ih₁ ih₂ =>
        intro q' hq'
        have hsp : (RE.alt α β).splitAlt = α.splitAlt ++ β.splitAlt := by
          cases h₂ <;> rfl
        rw [hsp, List.mem_append] at hq'
        rcases hq' with hq1 | hq2
        · exact ih₁ q' hq1
        · exact ih₂ q' hq2
    · intro q' hq'
      simp only [splitAlt, List.mem_singleton] at hq'
      subst hq'
      exact Or.inl (Or.inr ⟨r₁, r₂, h₁, h₂, rfl⟩)
    · intro q' hq'
      simp only [RE.star_eq, splitAlt, List.mem_singleton] at hq'
      subst hq'
      exact Or.inr (Or.inl ⟨r, hr, rfl⟩)
    · intro q' hq'
      simp only [splitAlt, List.mem_singleton] at hq'
      subst hq'
      exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
  | @alt q₁ q₂ h₁ h₂ ih₁ ih₂ =>
    intro q' hq'
    have hsp : (RE.alt q₁ q₂).splitAlt = q₁.splitAlt ++ q₂.splitAlt := by
      cases h₂ with
      | base hb =>
        rcases hb with (hsa | ⟨_, _, _, _, rfl⟩) | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)
        · cases hsa <;> rfl
        · rfl
        · rfl
        · rfl
      | alt _ _ => rfl
    rw [hsp, List.mem_append] at hq'
    rcases hq' with hq1 | hq2
    · exact ih₁ q' hq1
    · exact ih₂ q' hq2

/-! ### 5. Prefix-Token Structure of `IsSymAlt`, `BTRPQ`, and `SRPQ` -/

theorem IsSymAlt.prefixTokens_spec {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {r : RE Sym} (hr : IsSymAlt r) :
    (∀ t ∈ r.toPrefixTokens, t = Fintype.card Sym + 3 ∨
      ∃ a ∈ r.symSet, t = 1 + (Fintype.equivFin Sym a).val) ∧
    (∀ a ∈ r.symSet, 1 + (Fintype.equivFin Sym a).val ∈ r.toPrefixTokens) := by
  induction hr with
  | sym a =>
    constructor
    · intro t ht
      simp only [RE.toPrefixTokens_atom_some,
        List.mem_singleton] at ht
      exact Or.inr ⟨a, by simp [RE.symSet], ht⟩
    · intro b hb
      simp only [RE.symSet, Finset.mem_singleton] at hb
      subst hb; simp
  | alt _ _ ih₁ ih₂ =>
    constructor
    · intro t ht
      simp only [
        RE.toPrefixTokens_alt, List.mem_cons,
        List.mem_append] at ht
      rcases ht with rfl | ht1 | ht2
      · exact Or.inl rfl
      · rcases ih₁.1 t ht1 with h | ⟨a, ha, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, Finset.mem_union_left _ ha, rfl⟩
      · rcases ih₂.1 t ht2 with h | ⟨a, ha, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, Finset.mem_union_right _ ha, rfl⟩
    · intro a ha
      simp only [RE.symSet, Finset.mem_union] at ha
      simp only [
        RE.toPrefixTokens_alt, List.mem_cons,
        List.mem_append]
      rcases ha with ha | ha
      · exact Or.inr (Or.inl (ih₁.2 a ha))
      · exact Or.inr (Or.inr (ih₂.2 a ha))

theorem IsSymAlt.token_mem_symSet_iff {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {r : RE Sym} (hr : IsSymAlt r) (a : Sym) :
    1 + (Fintype.equivFin Sym a).val ∈ r.toPrefixTokens ↔ a ∈ r.symSet := by
  constructor
  · intro h
    rcases hr.prefixTokens_spec.1 _ h with hbad | ⟨b, hb, heq⟩
    · have := (Fintype.equivFin Sym a).isLt; omega
    · have hval : Fintype.equivFin Sym a = Fintype.equivFin Sym b := Fin.ext (by omega)
      have hab : a = b := (Fintype.equivFin Sym).injective hval
      subst hab; exact hb
  · exact hr.prefixTokens_spec.2 a

theorem RE.prefixTokens_btrpqStar {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {r : RE Sym} (hr : IsSymAlt r) :
    (RE.star r).toPrefixTokens =
      (Fintype.card Sym + 3) :: (Fintype.card Sym + 1) :: (r.toPrefixTokens ++ [0]) ∧
    (∀ a : Sym, 1 + (Fintype.equivFin Sym a).val ∈ (RE.star r).toPrefixTokens ↔ a ∈ r.symSet) := by
  have heq : (RE.star r).toPrefixTokens =
      (Fintype.card Sym + 3) :: (Fintype.card Sym + 1) :: (r.toPrefixTokens ++ [0]) := by
    simp [RE.star_eq]
  refine ⟨heq, fun a ↦ ?_⟩
  rw [heq]
  have hlt := (Fintype.equivFin Sym a).isLt
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
    show 1 + (Fintype.equivFin Sym a).val ≠ Fintype.card Sym + 3 by omega,
    show 1 + (Fintype.equivFin Sym a).val ≠ Fintype.card Sym + 1 by omega,
    show 1 + (Fintype.equivFin Sym a).val ≠ 0 by omega, false_or, or_false]
  exact hr.token_mem_symSet_iff a

theorem RE.prefixTokens_btrpqPlus {Sym : Type*} [Fintype Sym] [DecidableEq Sym]
    {r : RE Sym} (hr : IsSymAlt r) :
    (RE.plus r).toPrefixTokens = (Fintype.card Sym + 1) :: r.toPrefixTokens ∧
    (∀ a : Sym, 1 + (Fintype.equivFin Sym a).val ∈ (RE.plus r).toPrefixTokens ↔ a ∈ r.symSet) := by
  refine ⟨rfl, fun a ↦ ?_⟩
  have hlt := (Fintype.equivFin Sym a).isLt
  simp only [RE.toPrefixTokens_plus,
    List.mem_cons,
    show 1 + (Fintype.equivFin Sym a).val ≠ Fintype.card Sym + 1 by omega, false_or]
  exact hr.token_mem_symSet_iff a

end

end Papers.arxiv_2101_01945
