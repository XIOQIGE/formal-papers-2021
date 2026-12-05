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

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Thompson NFA and the Product Graph Approach (Section 2.2 & Section 3)

This module constructs the linear-size Thompson NFA `thompsonNFA` for any regular expression
`q : RE Σ` (exact semantic half of Proposition 2.3), defines the product graph
`productGraph D M` (`G_⊠(D, q)` of Section 3), proves the exact size bounds of Lemma 3.2
(`crossProductSizeLemma`), and proves Lemma 3.3 (`reduceEvalToSTTCLemma`):
`(u, v) ∈ q(D) ↔ ((u, p₀), (v, p_f)) ∈ (E_⊠(D, q))*`.

## Main definitions

- `thompsonData`, `thompsonNFA`: linear-size single-start, single-final Thompson NFA on
  `Fin (2 * q.nodeCount)` states with at most `4 * q.nodeCount` edges.
- `productSigmaGraph`, `productGraph`: product `Σ`-graph `G_⊠(D, M)` of a graph database `D` and
  an NFA `M`.

## Main results

- `thompsonNFA_lang`: `(thompsonNFA q).lang = q.lang`.
- `thompsonNFA_size_le`: `(thompsonNFA q).graph.size ≤ 4 * q.size`.
- `card_productSigmaGraph_verts`, `card_productSigmaGraph_edges_le`: cardinality bounds of
  Lemma 3.2 (`crossProductSizeLemma`).
- `reduceEvalToSTTCLemma`: Lemma 3.3 of `arXiv:2101.01945`.
-/

public section

namespace Papers.arxiv_2101_01945

/-! ### Linear-Size Thompson NFA Construction (Proposition 2.3 Semantics) -/

/-- Raw Thompson NFA edge list on `2 * q.nodeCount` vertices (`0..2*q.nodeCount - 1`), with
designated start state `start` and final state `final`. Every recursive subexpression allocates
a disjoint contiguous interval of state indices. -/
structure ThompsonRaw (Sym : Type*) where
  /-- Total number of states in the raw Thompson NFA. -/
  numStates : ℕ
  /-- Designated start state index. -/
  start : ℕ
  /-- Designated final state index. -/
  final : ℕ
  /-- List of labeled or epsilon transitions `(src, lbl, dst)`. -/
  edges : List (ℕ × Option Sym × ℕ)
  hstart : start < numStates
  hfinal : final < numStates
  hedges : ∀ e ∈ edges, e.1 < numStates ∧ e.2.2 < numStates

namespace ThompsonRaw

variable {Sym : Type*}

/-- Shift all state indices in `T` by `off`. -/
@[expose] def shift (off : ℕ) (T : ThompsonRaw Sym) : ThompsonRaw Sym where
  numStates := off + T.numStates
  start := off + T.start
  final := off + T.final
  edges := T.edges.map fun e ↦ (off + e.1, e.2.1, off + e.2.2)
  hstart := Nat.add_lt_add_left T.hstart off
  hfinal := Nat.add_lt_add_left T.hfinal off
  hedges e he := by
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have := T.hedges e₀ he₀
    exact ⟨Nat.add_lt_add_left this.1 off, Nat.add_lt_add_left this.2 off⟩

/-- Convert `ThompsonRaw Σ` into a `SigmaGraph Σ (Fin T.numStates)`. -/
@[expose] def toSigmaGraph [DecidableEq Sym] (T : ThompsonRaw Sym) :
    SigmaGraph Sym (Fin T.numStates) where
  verts := Finset.univ
  edges := (T.edges.attach.map fun ⟨e, he⟩ ↦
    (⟨e.1, (T.hedges e he).1⟩, e.2.1, ⟨e.2.2, (T.hedges e he).2⟩)).toFinset
  edges_wf _ _ := ⟨Finset.mem_univ _, Finset.mem_univ _⟩

theorem toSigmaGraph_eq [DecidableEq Sym] (T : ThompsonRaw Sym) :
    toSigmaGraph T =
      { verts := Finset.univ
        edges := (T.edges.attach.map fun ⟨e, he⟩ ↦
          (⟨e.1, (T.hedges e he).1⟩, e.2.1, ⟨e.2.2, (T.hedges e he).2⟩)).toFinset
        edges_wf := fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩ } := rfl

theorem mem_toSigmaGraph_edges [DecidableEq Sym] (T : ThompsonRaw Sym)
    (u : Fin T.numStates) (x : Option Sym) (v : Fin T.numStates) :
    (u, x, v) ∈ T.toSigmaGraph.edges ↔ (u.val, x, v.val) ∈ T.edges := by
  simp only [toSigmaGraph, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨⟨a, y, b⟩, hmem, heq⟩
    have h1 : a = u.val := congrArg Fin.val (Prod.mk.inj heq).1
    have h2 : y = x := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have h3 : b = v.val := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst h1; subst h2; subst h3
    exact hmem
  · intro h
    refine ⟨(u.val, x, v.val), h, ?_⟩
    ext <;> rfl

/-- Single-start, single-final NFA associated with `T`. -/
@[expose] def toNFA [DecidableEq Sym] (T : ThompsonRaw Sym) : SigmaNFA Sym (Fin T.numStates) :=
  SigmaNFA.single T.toSigmaGraph
    (s := ⟨T.start, T.hstart⟩) (t := ⟨T.final, T.hfinal⟩)
    (show ⟨T.start, T.hstart⟩ ∈ T.toSigmaGraph.verts from Finset.mem_univ _)
    (show ⟨T.final, T.hfinal⟩ ∈ T.toSigmaGraph.verts from Finset.mem_univ _)

theorem toNFA_eq [DecidableEq Sym] (T : ThompsonRaw Sym) :
    toNFA T =
      SigmaNFA.single T.toSigmaGraph
        (s := ⟨T.start, T.hstart⟩) (t := ⟨T.final, T.hfinal⟩)
        (show ⟨T.start, T.hstart⟩ ∈ T.toSigmaGraph.verts from Finset.mem_univ _)
        (show ⟨T.final, T.hfinal⟩ ∈ T.toSigmaGraph.verts from Finset.mem_univ _) := rfl

/-- Recursive Thompson construction following Proposition 2.3 verbatim: each syntax tree node
contributes exactly `2` states (`t₁`, `t₂`) and at most `4` edges, with `start = 0` and
`final = 1` having in-degree `0` (for `start`, except in `plus`) and out-degree `0` (for `final`,
except in `plus`). We place the fresh `(t₁, t₂)` at indices `(0, 1)` and shift subtrees above `2`,
producing exact invariants for both language equivalence and the linear-time RAM pass. -/
@[expose] def ofRE : RE Sym → ThompsonRaw Sym
  | .atom x =>
    { numStates := 2
      start := 0
      final := 1
      edges := [(0, x, 1)]
      hstart := by omega
      hfinal := by omega
      hedges := by intro e he; simp only [List.mem_singleton] at he; subst he; dsimp only; omega }
  | .plus α =>
    let A := ofRE α
    let offA := 2
    let n := 2 + A.numStates
    { numStates := n
      start := 0
      final := 1
      edges := (0, none, offA + A.start) :: (offA + A.final, none, 1) :: (1, none, 0) ::
        A.edges.map fun e ↦ (offA + e.1, e.2.1, offA + e.2.2)
      hstart := by omega
      hfinal := by omega
      hedges := by
        intro e he
        simp only [List.mem_cons, List.mem_map] at he
        rcases he with rfl | rfl | rfl | ⟨e₀, he₀, rfl⟩
        · dsimp only; exact ⟨by omega, by have := A.hstart; omega⟩
        · dsimp only; exact ⟨by have := A.hfinal; omega, by omega⟩
        · dsimp only; omega
        · dsimp only; have := A.hedges e₀ he₀; omega }
  | .concat α β =>
    let A := ofRE α
    let B := ofRE β
    let offA := 2
    let offB := 2 + A.numStates
    let n := 2 + A.numStates + B.numStates
    { numStates := n
      start := 0
      final := 1
      edges := (0, none, offA + A.start) :: (offA + A.final, none, offB + B.start) ::
        (offB + B.final, none, 1) ::
        (A.edges.map (fun e ↦ (offA + e.1, e.2.1, offA + e.2.2)) ++
         B.edges.map (fun e ↦ (offB + e.1, e.2.1, offB + e.2.2)))
      hstart := by omega
      hfinal := by omega
      hedges := by
        intro e he
        simp only [List.mem_cons, List.mem_append, List.mem_map] at he
        rcases he with rfl | rfl | rfl | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
        · dsimp only; exact ⟨by omega, by have := A.hstart; omega⟩
        · dsimp only; exact ⟨by have := A.hfinal; omega, by have := B.hstart; omega⟩
        · dsimp only; exact ⟨by have := B.hfinal; omega, by omega⟩
        · dsimp only; have := A.hedges e₀ he₀; omega
        · dsimp only; have := B.hedges e₀ he₀; omega }
  | .alt α β =>
    let A := ofRE α
    let B := ofRE β
    let offA := 2
    let offB := 2 + A.numStates
    let n := 2 + A.numStates + B.numStates
    { numStates := n
      start := 0
      final := 1
      edges := (0, none, offA + A.start) :: (0, none, offB + B.start) ::
        (offA + A.final, none, 1) :: (offB + B.final, none, 1) ::
        (A.edges.map (fun e ↦ (offA + e.1, e.2.1, offA + e.2.2)) ++
         B.edges.map (fun e ↦ (offB + e.1, e.2.1, offB + e.2.2)))
      hstart := by omega
      hfinal := by omega
      hedges := by
        intro e he
        simp only [List.mem_cons, List.mem_append, List.mem_map] at he
        rcases he with rfl | rfl | rfl | rfl | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
        · dsimp only; exact ⟨by omega, by have := A.hstart; omega⟩
        · dsimp only; exact ⟨by omega, by have := B.hstart; omega⟩
        · dsimp only; exact ⟨by have := A.hfinal; omega, by omega⟩
        · dsimp only; exact ⟨by have := B.hfinal; omega, by omega⟩
        · dsimp only; have := A.hedges e₀ he₀; omega
        · dsimp only; have := B.hedges e₀ he₀; omega }

theorem ofRE_numStates (α : RE Sym) : (ofRE α).numStates = 2 * α.nodeCount := by
  induction α with
  | atom _ => rfl
  | plus _ ih => simp only [ofRE, RE.nodeCount_plus, ih]; omega
  | concat _ _ ih₁ ih₂ => simp only [ofRE, RE.nodeCount_concat, ih₁, ih₂]; omega
  | alt _ _ ih₁ ih₂ => simp only [ofRE, RE.nodeCount_alt, ih₁, ih₂]; omega

theorem ofRE_start (α : RE Sym) : (ofRE α).start = 0 := by
  cases α <;> rfl

theorem ofRE_final (α : RE Sym) : (ofRE α).final = 1 := by
  cases α <;> rfl

theorem ofRE_edges_atom (x : Option Sym) :
    (ofRE (.atom x)).edges = [(0, x, 1)] := rfl

theorem ofRE_edges_plus (α : RE Sym) :
    (ofRE (.plus α)).edges =
      (0, none, 2 + (ofRE α).start) :: (2 + (ofRE α).final, none, 1) :: (1, none, 0) ::
        (ofRE α).edges.map fun e ↦ (2 + e.1, e.2.1, 2 + e.2.2) := rfl

theorem ofRE_edges_concat (α β : RE Sym) :
    (ofRE (.concat α β)).edges =
      (0, none, 2 + (ofRE α).start) ::
        (2 + (ofRE α).final, none, 2 + (ofRE α).numStates + (ofRE β).start) ::
        (2 + (ofRE α).numStates + (ofRE β).final, none, 1) ::
        ((ofRE α).edges.map (fun e ↦ (2 + e.1, e.2.1, 2 + e.2.2)) ++
         (ofRE β).edges.map (fun e ↦
           (2 + (ofRE α).numStates + e.1, e.2.1, 2 + (ofRE α).numStates + e.2.2))) := rfl

theorem ofRE_edges_alt (α β : RE Sym) :
    (ofRE (.alt α β)).edges =
      (0, none, 2 + (ofRE α).start) ::
        (0, none, 2 + (ofRE α).numStates + (ofRE β).start) ::
        (2 + (ofRE α).final, none, 1) ::
        (2 + (ofRE α).numStates + (ofRE β).final, none, 1) ::
        ((ofRE α).edges.map (fun e ↦ (2 + e.1, e.2.1, 2 + e.2.2)) ++
         (ofRE β).edges.map (fun e ↦
           (2 + (ofRE α).numStates + e.1, e.2.1, 2 + (ofRE α).numStates + e.2.2))) := rfl

theorem ofRE_edges_length_le (α : RE Sym) : (ofRE α).edges.length ≤ 4 * α.nodeCount := by
  induction α with
  | atom _ => simp [ofRE]
  | plus _ ih => simp only [ofRE,
    RE.nodeCount_plus, List.length_cons, List.length_map]; omega
  | concat _ _ ih₁ ih₂ =>
    simp only [ofRE, RE.nodeCount_concat,
      List.length_cons, List.length_append, List.length_map]; omega
  | alt _ _ ih₁ ih₂ =>
    simp only [ofRE, RE.nodeCount_alt,
      List.length_cons, List.length_append, List.length_map]; omega

/-- Inductive path predicate on raw edge lists, convenient for decomposing Thompson runs. -/
inductive RawPath (edges : List (ℕ × Option Sym × ℕ)) : ℕ → ℕ → List Sym → Prop
  | nil (u : ℕ) : RawPath edges u u []
  | cons {u v w : ℕ} {a : Option Sym} {ws : List Sym} :
      (u, a, v) ∈ edges → RawPath edges v w ws → RawPath edges u w (a.toList ++ ws)

theorem RawPath.append {edges : List (ℕ × Option Sym × ℕ)} {u v w : ℕ} {w₁ w₂ : List Sym}
    (h₁ : RawPath edges u v w₁) (h₂ : RawPath edges v w w₂) :
    RawPath edges u w (w₁ ++ w₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons he _ ih =>
    rw [List.append_assoc]
    exact .cons he (ih h₂)

theorem RawPath.mono {e₁ e₂ : List (ℕ × Option Sym × ℕ)} (hsub : ∀ x ∈ e₁, x ∈ e₂)
    {u v : ℕ} {w : List Sym} (h : RawPath e₁ u v w) : RawPath e₂ u v w := by
  induction h with
  | nil u => exact .nil u
  | cons he _ ih => exact .cons (hsub _ he) ih

theorem RawPath.shift {edges : List (ℕ × Option Sym × ℕ)} (off : ℕ) {u v : ℕ} {w : List Sym}
    (h : RawPath edges u v w) :
    RawPath (edges.map fun e ↦ (off + e.1, e.2.1, off + e.2.2)) (off + u) (off + v) w := by
  induction h with
  | nil u => exact .nil (off + u)
  | cons he _ ih => exact .cons (List.mem_map.mpr ⟨_, he, rfl⟩) ih

theorem rawPath_iff_path [DecidableEq Sym] (T : ThompsonRaw Sym)
    (u v : Fin T.numStates) (w : List Sym) :
    RawPath T.edges u.val v.val w ↔ ∃ p : T.toSigmaGraph.Path u v, p.word = w := by
  constructor
  · intro h
    suffices hgen : ∀ a b w', RawPath T.edges a b w' →
        ∀ (ha : a < T.numStates) (hb : b < T.numStates),
        ∃ p : T.toSigmaGraph.Path ⟨a, ha⟩ ⟨b, hb⟩, p.word = w' from
      hgen u.val v.val w h u.isLt v.isLt
    clear h
    intro a b w' hab
    induction hab with
    | nil x =>
      intro hx _
      exact ⟨.nil (Finset.mem_univ _), rfl⟩
    | @cons x y z c ws he _ ih =>
      intro hx hz
      have hy : y < T.numStates := (T.hedges _ he).2
      obtain ⟨p, hp⟩ := ih hy hz
      refine ⟨.cons ((T.mem_toSigmaGraph_edges ⟨x, hx⟩ c ⟨y, hy⟩).mpr he) p, ?_⟩
      simp [hp]
  · rintro ⟨p, rfl⟩
    induction p with
    | nil _ => exact .nil _
    | cons he _ ih =>
      exact .cons ((T.mem_toSigmaGraph_edges _ _ _).mp he) ih

/-- Helper: extract a path inside a shifted component `A` starting in `[offA, offA + A.numStates)`
until it first exits that interval, which can only happen via an exit edge from `offA + A.final`. -/
private theorem rawPath_split_component {edges : List (ℕ × Option Sym × ℕ)}
    {A : ThompsonRaw Sym} {offA : ℕ}
    (hin : ∀ e ∈ edges, offA ≤ e.1 ∧ e.1 < offA + A.numStates →
      (∃ e₀ ∈ A.edges, e = (offA + e₀.1, e₀.2.1, offA + e₀.2.2)) ∨
      (e.1 = offA + A.final ∧ e.2.1 = none ∧ ¬ (offA ≤ e.2.2 ∧ e.2.2 < offA + A.numStates)))
    {u v : ℕ} {w : List Sym} (hp : RawPath edges u v w)
    (hu : offA ≤ u ∧ u < offA + A.numStates)
    (hv : ¬ (offA ≤ v ∧ v < offA + A.numStates)) :
    ∃ (w₁ w₂ : List Sym) (x : ℕ),
      w = w₁ ++ w₂ ∧
      RawPath A.edges (u - offA) A.final w₁ ∧
      (offA + A.final, none, x) ∈ edges ∧
      ¬ (offA ≤ x ∧ x < offA + A.numStates) ∧
      RawPath edges x v w₂ := by
  induction hp with
  | nil z => exact absurd hu hv
  | @cons a b c lbl ws he hrest ih =>
    rcases hin _ he hu with ⟨e₀, he₀, heq⟩ | ⟨hsrc, hlbl, hdst⟩
    · have ha : a = offA + e₀.1 := congrArg Prod.fst heq
      have hlbl' : lbl = e₀.2.1 := congrArg (fun t ↦ t.2.1) heq
      have hb : b = offA + e₀.2.2 := congrArg (fun t ↦ t.2.2) heq
      have hbounds := A.hedges e₀ he₀
      have hb_in : offA ≤ b ∧ b < offA + A.numStates := by omega
      obtain ⟨w₁, w₂, x, hw, hA, hexit, hx_out, htail⟩ := ih hb_in hv
      refine ⟨lbl.toList ++ w₁, w₂, x, by simp [hw, List.append_assoc], ?_, hexit, hx_out, htail⟩
      have ha_sub : a - offA = e₀.1 := by omega
      have hb_sub : b - offA = e₀.2.2 := by omega
      rw [ha_sub, hlbl']
      rw [hb_sub] at hA
      exact .cons he₀ hA
    · dsimp only at hsrc hlbl hdst
      refine ⟨[], ws, b, by simp [hlbl], ?_, hsrc ▸ hlbl ▸ he, hdst, hrest⟩
      have : a - offA = A.final := by omega
      rw [this]
      exact .nil _

/-- Length-indexed path predicate on raw edge lists for strong induction on path length. -/
private inductive RawPathN (edges : List (ℕ × Option Sym × ℕ)) : ℕ → ℕ → ℕ → List Sym → Prop
  | nil (u : ℕ) : RawPathN edges 0 u u []
  | cons {k u v w : ℕ} {a : Option Sym} {ws : List Sym} :
      (u, a, v) ∈ edges → RawPathN edges k v w ws → RawPathN edges (k + 1) u w (a.toList ++ ws)

private theorem rawPath_iff_exists_rawPathN {edges : List (ℕ × Option Sym × ℕ)} {u v : ℕ}
    {w : List Sym} : RawPath edges u v w ↔ ∃ k, RawPathN edges k u v w := by
  constructor
  · intro h
    induction h with
    | nil u => exact ⟨0, .nil u⟩
    | cons he _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, .cons he hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | nil u => exact .nil u
    | cons he _ ih => exact .cons he ih

private theorem rawPathN_split_component {edges : List (ℕ × Option Sym × ℕ)}
    {A : ThompsonRaw Sym} {offA : ℕ}
    (hin : ∀ e ∈ edges, offA ≤ e.1 ∧ e.1 < offA + A.numStates →
      (∃ e₀ ∈ A.edges, e = (offA + e₀.1, e₀.2.1, offA + e₀.2.2)) ∨
      (e.1 = offA + A.final ∧ e.2.1 = none ∧ ¬ (offA ≤ e.2.2 ∧ e.2.2 < offA + A.numStates)))
    {k u v : ℕ} {w : List Sym} (hp : RawPathN edges k u v w)
    (hu : offA ≤ u ∧ u < offA + A.numStates)
    (hv : ¬ (offA ≤ v ∧ v < offA + A.numStates)) :
    ∃ (k₂ : ℕ) (w₁ w₂ : List Sym) (x : ℕ),
      k₂ < k ∧
      w = w₁ ++ w₂ ∧
      RawPath A.edges (u - offA) A.final w₁ ∧
      (offA + A.final, none, x) ∈ edges ∧
      ¬ (offA ≤ x ∧ x < offA + A.numStates) ∧
      RawPathN edges k₂ x v w₂ := by
  induction hp with
  | nil z => exact absurd hu hv
  | @cons k' a b c lbl ws he hrest ih =>
    rcases hin _ he hu with ⟨e₀, he₀, heq⟩ | ⟨hsrc, hlbl, hdst⟩
    · have ha : a = offA + e₀.1 := congrArg Prod.fst heq
      have hlbl' : lbl = e₀.2.1 := congrArg (fun t ↦ t.2.1) heq
      have hb : b = offA + e₀.2.2 := congrArg (fun t ↦ t.2.2) heq
      have hbounds := A.hedges e₀ he₀
      have hb_in : offA ≤ b ∧ b < offA + A.numStates := by omega
      obtain ⟨k₂, w₁, w₂, x, hk₂, hw, hA, hexit, hx_out, htail⟩ := ih hb_in hv
      refine ⟨k₂, lbl.toList ++ w₁, w₂, x, by omega, by simp [hw, List.append_assoc],
        ?_, hexit, hx_out, htail⟩
      have ha_sub : a - offA = e₀.1 := by omega
      have hb_sub : b - offA = e₀.2.2 := by omega
      rw [ha_sub, hlbl']
      rw [hb_sub] at hA
      exact .cons he₀ hA
    · dsimp only at hsrc hlbl hdst
      refine ⟨k', [], ws, b, by omega, by simp [hlbl], ?_, hsrc ▸ hlbl ▸ he, hdst, hrest⟩
      have : a - offA = A.final := by omega
      rw [this]
      exact .nil _

/-- Complete language characterization of `ThompsonRaw.ofRE`:
a word `w` labels a path from `start` to `final` in `ofRE α` iff `w ∈ α.lang`. -/
theorem rawPath_ofRE_iff (α : RE Sym) (w : List Sym) :
    RawPath (ofRE α).edges (ofRE α).start (ofRE α).final w ↔ w ∈ α.lang := by
  simp only [ofRE_start, ofRE_final]
  induction α generalizing w with
  | atom x =>
    constructor
    · intro h
      cases h with
      | @cons _ b _ lbl ws he hrest =>
        simp only [ofRE, List.mem_singleton, Prod.mk.injEq] at he
        rcases he with ⟨_, rfl, rfl⟩
        cases hrest with
        | nil =>
          cases lbl
          · exact rfl
          · exact Set.mem_singleton _
        | cons he2 _ =>
          simp [ofRE] at he2
    · intro hw
      cases x with
      | none =>
        simp only [RE.lang_atom_none,
          Language.mem_one] at hw
        subst hw
        exact .cons (a := none) (by simp [ofRE]) (.nil 1)
      | some c =>
        simp only [RE.lang_atom_some] at hw
        subst hw
        exact .cons (a := some c) (by simp [ofRE]) (.nil 1)
  | plus α ih =>
    constructor
    · intro h
      obtain ⟨k, hk⟩ := rawPath_iff_exists_rawPathN.mp h
      have hin : ∀ e ∈ (ofRE (.plus α)).edges,
          2 ≤ e.1 ∧ e.1 < 2 + (ofRE α).numStates →
          (∃ e₀ ∈ (ofRE α).edges, e = (2 + e₀.1, e₀.2.1, 2 + e₀.2.2)) ∨
          (e.1 = 2 + (ofRE α).final ∧ e.2.1 = none ∧
            ¬ (2 ≤ e.2.2 ∧ e.2.2 < 2 + (ofRE α).numStates)) := by
        intro e he' hrange
        simp only [ofRE, List.mem_cons, List.mem_map] at he'
        rcases he' with rfl | rfl | rfl | ⟨e₀, he₀, rfl⟩
        · dsimp only at hrange; omega
        · dsimp only; exact Or.inr ⟨rfl, rfl, by omega⟩
        · dsimp only at hrange; omega
        · exact Or.inl ⟨e₀, he₀, rfl⟩
      suffices hstrong : ∀ n, ∀ m ≤ n, ∀ w,
          (RawPathN (ofRE (.plus α)).edges m 0 1 w → w ∈ α.lang * KStar.kstar α.lang) ∧
          (RawPathN (ofRE (.plus α)).edges m 1 1 w → w ∈ KStar.kstar α.lang) from
        (hstrong k k le_rfl w).1 hk
      intro n
      induction n with
      | zero =>
        intro m hm w'
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hm0
        constructor
        · intro hp; cases hp
        · intro hp; cases hp; exact Language.mem_kstar.mpr ⟨[], rfl, by simp⟩
      | succ n ihn =>
        intro m hm w'
        constructor
        · intro hp
          cases hp with
          | @cons k' _ b _ lbl ws he hrest =>
            simp only [ofRE, List.mem_cons, List.mem_map, Prod.mk.injEq] at he
            rcases he with ⟨_, rfl, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨e₀, _, h0, _⟩
            · obtain ⟨k₂, w₁, w₂, x, hk₂, hw, hA, hexit, hx_out, htail⟩ :=
                rawPathN_split_component hin hrest
                  ⟨by omega, by have := (ofRE α).hstart; omega⟩ (by omega)
              have hA' : RawPath (ofRE α).edges 0 1 w₁ := by
                have hst : 2 + (ofRE α).start - 2 = 0 := by rw [ofRE_start]
                have hfn : (ofRE α).final = 1 := ofRE_final α
                rw [hst, hfn] at hA
                exact hA
              have hw₁ : w₁ ∈ α.lang := (ih w₁).mp hA'
              have hx1 : x = 1 := by
                simp only [ofRE, List.mem_cons, List.mem_map, Prod.mk.injEq] at hexit
                rcases hexit with ⟨h1, _⟩ | ⟨_, _, rfl⟩ | ⟨h1, _⟩ | ⟨e₀, he₀, _, _, hdst⟩
                · omega
                · rfl
                · omega
                · have := (ofRE α).hedges e₀ he₀; omega
              subst hx1
              have hw₂ : w₂ ∈ KStar.kstar α.lang := (ihn k₂ (by omega) w₂).2 htail
              rw [hw]
              exact Language.mem_mul.mpr ⟨w₁, hw₁, w₂, hw₂, by simp⟩
            · omega
            · omega
            · omega
        · intro hp
          cases hp with
          | nil => exact Language.mem_kstar.mpr ⟨[], rfl, by simp⟩
          | @cons k' _ b _ lbl ws he hrest =>
            simp only [ofRE, List.mem_cons, List.mem_map, Prod.mk.injEq] at he
            rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨e₀, _, h1, _⟩
            · omega
            · omega
            · have hmul : ws ∈ α.lang * KStar.kstar α.lang := (ihn k' (by omega) ws).1 hrest
              obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hmul
              obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hv
              exact Language.mem_kstar.mpr ⟨u :: L, by simp, fun y hy ↦ by
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact hu
                · exact hL y hy'⟩
            · omega
    · intro hw
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Language.mem_mul.mp hw
      have hstep : ∀ u ∈ α.lang, RawPath (ofRE (.plus α)).edges 0 1 u := by
        intro u hu
        have hA : RawPath (ofRE α).edges 0 1 u := (ih u).mpr hu
        have hsub : ∀ e ∈ (ofRE α).edges.map (fun e ↦ (2 + e.1, e.2.1, 2 + e.2.2)),
            e ∈ (ofRE (.plus α)).edges := fun e he ↦ by
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
          simp [ofRE, he₀]
        have hmid : RawPath (ofRE (.plus α)).edges (2 + 0) (2 + 1) u :=
          (hA.shift 2).mono hsub
        have h0 : RawPath (ofRE (.plus α)).edges 0 (2 + 0) [] :=
          .cons (a := none) (by simp [ofRE, ofRE_start]) (.nil _)
        have h1 : RawPath (ofRE (.plus α)).edges (2 + 1) 1 [] :=
          .cons (a := none) (by simp [ofRE, ofRE_final]) (.nil _)
        simpa using (h0.append hmid).append h1
      have hstar : ∀ v ∈ KStar.kstar α.lang, RawPath (ofRE (.plus α)).edges 1 1 v := by
        intro v hv
        rw [Language.mem_kstar] at hv
        obtain ⟨L, rfl, hL⟩ := hv
        induction L with
        | nil => exact .nil 1
        | cons x xs ihL =>
          have hx : RawPath (ofRE (.plus α)).edges 1 1 x :=
            .cons (a := none) (by simp [ofRE]) (hstep x (hL x List.mem_cons_self))
          have hxs : RawPath (ofRE (.plus α)).edges 1 1 xs.flatten :=
            ihL (fun y hy ↦ hL y (List.mem_cons_of_mem x hy))
          simpa using hx.append hxs
      exact (hstep w₁ hw₁).append (hstar w₂ hw₂)
  | concat α β ih₁ ih₂ =>
    constructor
    · intro h
      cases h with
      | cons he hrest =>
        simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at he
        rcases he with ⟨_, rfl, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨e₀, _, h0, _⟩ | ⟨e₀, _, h0, _⟩
        · have hinA : ∀ e ∈ (ofRE (.concat α β)).edges,
              2 ≤ e.1 ∧ e.1 < 2 + (ofRE α).numStates →
              (∃ e₀ ∈ (ofRE α).edges, e = (2 + e₀.1, e₀.2.1, 2 + e₀.2.2)) ∨
              (e.1 = 2 + (ofRE α).final ∧ e.2.1 = none ∧
                ¬ (2 ≤ e.2.2 ∧ e.2.2 < 2 + (ofRE α).numStates)) := by
            intro e he' hrange
            simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map] at he'
            rcases he' with rfl | rfl | rfl | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
            · dsimp only at hrange; omega
            · dsimp only; exact Or.inr ⟨rfl, rfl, by have := (ofRE β).hstart; omega⟩
            · dsimp only at hrange; have := (ofRE β).hfinal; omega
            · exact Or.inl ⟨e₀, he₀, rfl⟩
            · dsimp only at hrange; have := (ofRE β).hedges e₀ he₀; omega
          obtain ⟨w₁, w₂, x, hw, hA, hexitA, hx_out, htailA⟩ :=
            rawPath_split_component hinA hrest
              ⟨by omega, by have := (ofRE α).hstart; omega⟩ (by omega)
          have hA' : RawPath (ofRE α).edges 0 1 w₁ := by
            have hst : 2 + (ofRE α).start - 2 = 0 := by rw [ofRE_start]
            have hfn : (ofRE α).final = 1 := ofRE_final α
            rw [hst, hfn] at hA; exact hA
          have hxB : x = 2 + (ofRE α).numStates + (ofRE β).start := by
            simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at hexitA
            rcases hexitA with ⟨h1, _⟩ | ⟨_, _, rfl⟩ | ⟨h1, _⟩ | ⟨e₀, he₀, _, _, hdst⟩ |
                ⟨e₀, _, h1, _⟩
            · omega
            · rfl
            · have := (ofRE α).hfinal; have := (ofRE β).hfinal; omega
            · have := (ofRE α).hedges e₀ he₀; omega
            · have := (ofRE α).hfinal; omega
          subst hxB
          have hinB : ∀ e ∈ (ofRE (.concat α β)).edges,
              2 + (ofRE α).numStates ≤ e.1 ∧ e.1 < 2 + (ofRE α).numStates + (ofRE β).numStates →
              (∃ e₀ ∈ (ofRE β).edges,
                e = (2 + (ofRE α).numStates + e₀.1, e₀.2.1, 2 + (ofRE α).numStates + e₀.2.2)) ∨
              (e.1 = 2 + (ofRE α).numStates + (ofRE β).final ∧ e.2.1 = none ∧
                ¬ (2 + (ofRE α).numStates ≤ e.2.2 ∧
                  e.2.2 < 2 + (ofRE α).numStates + (ofRE β).numStates)) := by
            intro e he' hrange
            simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map] at he'
            rcases he' with rfl | rfl | rfl | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
            · dsimp only at hrange; omega
            · dsimp only at hrange; have := (ofRE α).hfinal; omega
            · dsimp only; exact Or.inr ⟨rfl, rfl, by omega⟩
            · dsimp only at hrange; have := (ofRE α).hedges e₀ he₀; omega
            · exact Or.inl ⟨e₀, he₀, rfl⟩
          obtain ⟨w₂a, w₂b, y, hw₂, hB, hexitB, hy_out, htailB⟩ :=
            rawPath_split_component hinB htailA
              ⟨by omega, by have := (ofRE β).hstart; omega⟩ (by omega)
          have hB' : RawPath (ofRE β).edges 0 1 w₂a := by
            have hst : 2 + (ofRE α).numStates + (ofRE β).start - (2 + (ofRE α).numStates) = 0 := by
              rw [ofRE_start]; omega
            have hfn : (ofRE β).final = 1 := ofRE_final β
            rw [hst, hfn] at hB; exact hB
          have hy1 : y = 1 := by
            simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at hexitB
            rcases hexitB with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, rfl⟩ | ⟨e₀, he₀, h1, _⟩ |
                ⟨e₀, he₀, _, _, hdst⟩
            · omega
            · have := (ofRE α).hfinal; omega
            · rfl
            · have := (ofRE α).hedges e₀ he₀; omega
            · have := (ofRE β).hedges e₀ he₀; omega
          subst hy1
          have hw₂b : w₂b = [] := by
            cases htailB with
            | nil => rfl
            | cons he_end _ =>
              simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map,
                Prod.mk.injEq] at he_end
              rcases he_end with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _⟩ |
                ⟨_, _, h1, _⟩ <;> omega
          subst hw₂b
          simp only [List.append_nil] at hw₂
          rw [hw, hw₂]
          exact Language.mem_mul.mpr ⟨w₁, (ih₁ w₁).mp hA', w₂a, (ih₂ w₂a).mp hB', by simp⟩
        · omega
        · omega
        · omega
        · omega
    · intro hw
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Language.mem_mul.mp hw
      have hA : RawPath (ofRE (.concat α β)).edges (2 + 0) (2 + 1) w₁ :=
        ((ih₁ w₁).mpr hw₁).shift 2 |>.mono fun e he ↦ by
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; simp [ofRE, he₀]
      have hB : RawPath (ofRE (.concat α β)).edges
          (2 + (ofRE α).numStates + 0) (2 + (ofRE α).numStates + 1) w₂ :=
        ((ih₂ w₂).mpr hw₂).shift (2 + (ofRE α).numStates) |>.mono fun e he ↦ by
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; simp [ofRE, he₀]
      have h0 : RawPath (ofRE (.concat α β)).edges 0 (2 + 0) [] :=
        .cons (a := none) (by simp [ofRE, ofRE_start]) (.nil _)
      have hm : RawPath (ofRE (.concat α β)).edges (2 + 1) (2 + (ofRE α).numStates + 0) [] :=
        .cons (a := none) (by simp [ofRE, ofRE_start, ofRE_final]) (.nil _)
      have h1 : RawPath (ofRE (.concat α β)).edges (2 + (ofRE α).numStates + 1) 1 [] :=
        .cons (a := none) (by simp [ofRE, ofRE_final]) (.nil _)
      simpa [List.append_assoc] using (((h0.append hA).append hm).append hB).append h1
  | alt α β ih₁ ih₂ =>
    constructor
    · intro h
      cases h with
      | cons he hrest =>
        simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at he
        rcases he with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
            ⟨e₀, _, h0, _⟩ | ⟨e₀, _, h0, _⟩
        · have hinA : ∀ e ∈ (ofRE (.alt α β)).edges,
              2 ≤ e.1 ∧ e.1 < 2 + (ofRE α).numStates →
              (∃ e₀ ∈ (ofRE α).edges, e = (2 + e₀.1, e₀.2.1, 2 + e₀.2.2)) ∨
              (e.1 = 2 + (ofRE α).final ∧ e.2.1 = none ∧
                ¬ (2 ≤ e.2.2 ∧ e.2.2 < 2 + (ofRE α).numStates)) := by
            intro e he' hrange
            simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map] at he'
            rcases he' with rfl | rfl | rfl | rfl | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
            · dsimp only at hrange; omega
            · dsimp only at hrange; omega
            · dsimp only; exact Or.inr ⟨rfl, rfl, by omega⟩
            · dsimp only at hrange; have := (ofRE β).hfinal; omega
            · exact Or.inl ⟨e₀, he₀, rfl⟩
            · dsimp only at hrange; have := (ofRE β).hedges e₀ he₀; omega
          obtain ⟨w₁, w₂, x, hw, hA, hexitA, hx_out, htailA⟩ :=
            rawPath_split_component hinA hrest
              ⟨by omega, by have := (ofRE α).hstart; omega⟩ (by omega)
          have hx1 : x = 1 := by
            simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at hexitA
            rcases hexitA with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, rfl⟩ | ⟨h1, _⟩ |
                ⟨e₀, he₀, _, _, hdst⟩ | ⟨e₀, _, h1, _⟩
            · omega
            · omega
            · rfl
            · have := (ofRE α).hfinal; omega
            · have := (ofRE α).hedges e₀ he₀; omega
            · have := (ofRE α).hfinal; omega
          subst hx1
          have hw₂ : w₂ = [] := by
            cases htailA with
            | nil => rfl
            | cons he_end _ =>
              simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map,
                Prod.mk.injEq] at he_end
              rcases he_end with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
                ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
          subst hw₂
          have hA' : RawPath (ofRE α).edges 0 1 w₁ := by
            have hst : 2 + (ofRE α).start - 2 = 0 := by rw [ofRE_start]
            have hfn : (ofRE α).final = 1 := ofRE_final α
            rw [hst, hfn] at hA; exact hA
          simp only [List.append_nil] at hw
          rw [hw, RE.lang_alt, Language.mem_add]
          exact Or.inl ((ih₁ w₁).mp hA')
        · have hinB : ∀ e ∈ (ofRE (.alt α β)).edges,
              2 + (ofRE α).numStates ≤ e.1 ∧ e.1 < 2 + (ofRE α).numStates + (ofRE β).numStates →
              (∃ e₀ ∈ (ofRE β).edges,
                e = (2 + (ofRE α).numStates + e₀.1, e₀.2.1, 2 + (ofRE α).numStates + e₀.2.2)) ∨
              (e.1 = 2 + (ofRE α).numStates + (ofRE β).final ∧ e.2.1 = none ∧
                ¬ (2 + (ofRE α).numStates ≤ e.2.2 ∧
                  e.2.2 < 2 + (ofRE α).numStates + (ofRE β).numStates)) := by
            intro e he' hrange
            simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map] at he'
            rcases he' with rfl | rfl | rfl | rfl | ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
            · dsimp only at hrange; omega
            · dsimp only at hrange; omega
            · dsimp only at hrange; have := (ofRE α).hfinal; omega
            · dsimp only; exact Or.inr ⟨rfl, rfl, by omega⟩
            · dsimp only at hrange; have := (ofRE α).hedges e₀ he₀; omega
            · exact Or.inl ⟨e₀, he₀, rfl⟩
          obtain ⟨w₁, w₂, x, hw, hB, hexitB, hx_out, htailB⟩ :=
            rawPath_split_component hinB hrest
              ⟨by omega, by have := (ofRE β).hstart; omega⟩ (by omega)
          have hx1 : x = 1 := by
            simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq] at hexitB
            rcases hexitB with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, rfl⟩ |
                ⟨e₀, he₀, h1, _⟩ | ⟨e₀, he₀, _, _, hdst⟩
            · omega
            · omega
            · have := (ofRE α).hfinal; omega
            · rfl
            · have := (ofRE α).hedges e₀ he₀; omega
            · have := (ofRE β).hedges e₀ he₀; omega
          subst hx1
          have hw₂ : w₂ = [] := by
            cases htailB with
            | nil => rfl
            | cons he_end _ =>
              simp only [ofRE, List.mem_cons, List.mem_append, List.mem_map,
                Prod.mk.injEq] at he_end
              rcases he_end with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
                ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega
          subst hw₂
          have hB' : RawPath (ofRE β).edges 0 1 w₁ := by
            have hst : 2 + (ofRE α).numStates + (ofRE β).start - (2 + (ofRE α).numStates) = 0 := by
              rw [ofRE_start]; omega
            have hfn : (ofRE β).final = 1 := ofRE_final β
            rw [hst, hfn] at hB; exact hB
          simp only [List.append_nil] at hw
          rw [hw, RE.lang_alt, Language.mem_add]
          exact Or.inr ((ih₂ w₁).mp hB')
        · omega
        · omega
        · omega
        · omega
    · rintro (hw | hw)
      · have hA : RawPath (ofRE (.alt α β)).edges (2 + 0) (2 + 1) w :=
          ((ih₁ w).mpr hw).shift 2 |>.mono fun e he ↦ by
            obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; simp [ofRE, he₀]
        have h0 : RawPath (ofRE (.alt α β)).edges 0 (2 + 0) [] :=
          .cons (a := none) (by simp [ofRE, ofRE_start]) (.nil _)
        have h1 : RawPath (ofRE (.alt α β)).edges (2 + 1) 1 [] :=
          .cons (a := none) (by simp [ofRE, ofRE_final]) (.nil _)
        simpa using (h0.append hA).append h1
      · have hB : RawPath (ofRE (.alt α β)).edges
            (2 + (ofRE α).numStates + 0) (2 + (ofRE α).numStates + 1) w :=
          ((ih₂ w).mpr hw).shift (2 + (ofRE α).numStates) |>.mono fun e he ↦ by
            obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; simp [ofRE, he₀]
        have h0 : RawPath (ofRE (.alt α β)).edges 0 (2 + (ofRE α).numStates + 0) [] :=
          .cons (a := none) (by simp [ofRE, ofRE_start]) (.nil _)
        have h1 : RawPath (ofRE (.alt α β)).edges (2 + (ofRE α).numStates + 1) 1 [] :=
          .cons (a := none) (by simp [ofRE, ofRE_final]) (.nil _)
        simpa using (h0.append hB).append h1

end ThompsonRaw

/-- Linear-size Thompson NFA `(G_q, p₀, p_f)` associated with `q : RE Σ`. -/
@[expose] def thompsonNFA {Sym : Type*} [DecidableEq Sym] (q : RE Sym) :
    SigmaNFA Sym (Fin (ThompsonRaw.ofRE q).numStates) :=
  (ThompsonRaw.ofRE q).toNFA

theorem thompsonNFA_eq {Sym : Type*} [DecidableEq Sym] (q : RE Sym) :
    thompsonNFA q = (ThompsonRaw.ofRE q).toNFA := rfl

theorem thompsonNFA_lang {Sym : Type*} [DecidableEq Sym] (q : RE Sym) :
    (thompsonNFA q).lang = q.lang := by
  ext w
  rw [thompsonNFA, ThompsonRaw.toNFA, SigmaNFA.mem_lang_single_iff]
  rw [← ThompsonRaw.rawPath_iff_path]
  exact ThompsonRaw.rawPath_ofRE_iff q w

theorem thompsonNFA_size_le {Sym : Type*} [DecidableEq Sym] (q : RE Sym) :
    (thompsonNFA q).graph.size ≤ 4 * q.size := by
  have h1 : (thompsonNFA q).graph.verts.card = 2 * q.nodeCount := by
    simp [thompsonNFA, ThompsonRaw.toNFA, SigmaNFA.single_eq, ThompsonRaw.toSigmaGraph,
      ThompsonRaw.ofRE_numStates]
  have h2 : (thompsonNFA q).graph.edges.card ≤ 4 * q.nodeCount := by
    calc (thompsonNFA q).graph.edges.card
        ≤ ((ThompsonRaw.ofRE q).edges.attach.map _).length := List.toFinset_card_le _
      _ = (ThompsonRaw.ofRE q).edges.length := by simp
      _ ≤ 4 * q.nodeCount := ThompsonRaw.ofRE_edges_length_le q
  have h3 := q.nodeCount_le_size
  simp only [SigmaGraph.size_eq, max_le_iff]
  omega

/-! ### Section 3: Product Graph `G_⊠(D, M)` and Lemmas 3.2 & 3.3 -/

/-- Product `Σ`-graph `G_⊠(D, M)` of a graph database `D` and an NFA `M` (Section 3):
- vertices: `V_D × V_M`;
- `a`-edges (`a ∈ Σ`): `((u, p), some a, (v, p'))` for `(u, some a, v) ∈ E_D` and
  `(p, some a, p') ∈ E_M`;
- `ε`-edges: `((u, p), none, (u, p'))` for `u ∈ V_D` and `(p, none, p') ∈ E_M`. -/
@[expose] def productSigmaGraph {Sym V Q : Type*} [DecidableEq Sym] [DecidableEq V] [DecidableEq Q]
    (D : GraphDB Sym V) (M : SigmaNFA Sym Q) : SigmaGraph Sym (V × Q) where
  verts := D.verts ×ˢ M.graph.verts
  edges :=
    (((D.edges ×ˢ M.graph.edges).filter (fun e ↦ e.1.2.1 = e.2.2.1 ∧ e.1.2.1.isSome)).image
      (fun e ↦ ((e.1.1, e.2.1), e.1.2.1, (e.1.2.2, e.2.2.2)))) ∪
    ((D.verts ×ˢ (M.graph.edges.filter fun e ↦ e.2.1 = none)).image
      (fun p ↦ ((p.1, p.2.1), none, (p.1, p.2.2.2))))
  edges_wf e he := by
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨⟨⟨u, x, v⟩, ⟨p, y, p'⟩⟩, hmem, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
      obtain ⟨heD, heM⟩ := Finset.mem_product.mp hprod
      exact ⟨Finset.mem_product.mpr ⟨D.graph.fst_mem_verts heD, M.graph.fst_mem_verts heM⟩,
        Finset.mem_product.mpr ⟨D.graph.snd_mem_verts heD, M.graph.snd_mem_verts heM⟩⟩
    · obtain ⟨⟨u, ⟨p, y, p'⟩⟩, hmem, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨hu, heM⟩ := Finset.mem_product.mp hmem
      have heM' := (Finset.mem_filter.mp heM).1
      exact ⟨Finset.mem_product.mpr ⟨hu, M.graph.fst_mem_verts heM'⟩,
        Finset.mem_product.mpr ⟨hu, M.graph.snd_mem_verts heM'⟩⟩

theorem mem_productSigmaGraph_edges {Sym V Q : Type*} [DecidableEq Sym] [DecidableEq V]
    [DecidableEq Q] (D : GraphDB Sym V) (M : SigmaNFA Sym Q) (u v : V) (p p' : Q)
    (x : Option Sym) :
    ((u, p), x, (v, p')) ∈ (productSigmaGraph D M).edges ↔
      (x.isSome ∧ (u, x, v) ∈ D.edges ∧ (p, x, p') ∈ M.graph.edges) ∨
      (x = none ∧ u = v ∧ u ∈ D.verts ∧ (p, none, p') ∈ M.graph.edges) := by
  simp only [productSigmaGraph, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product]
  constructor
  · rintro (⟨⟨⟨u₁, x₁, v₁⟩, ⟨p₁, y₁, p₁'⟩⟩, ⟨⟨heD, heM⟩, hxy, hsome⟩, heq⟩ |
            ⟨⟨u₁, ⟨p₁, y₁, p₁'⟩⟩, ⟨hu, heM, hy⟩, heq⟩)
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      dsimp only at heD heM hxy hsome
      subst hxy
      exact Or.inl ⟨hsome, heD, heM⟩
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      dsimp only at heM hy
      subst hy
      exact Or.inr ⟨rfl, rfl, hu, heM⟩
  · rintro (⟨hsome, heD, heM⟩ | ⟨rfl, rfl, hu, heM⟩)
    · exact Or.inl ⟨((u, x, v), (p, x, p')), ⟨⟨heD, heM⟩, rfl, hsome⟩, rfl⟩
    · exact Or.inr ⟨(u, (p, none, p')), ⟨hu, heM, rfl⟩, rfl⟩

/-- Lemma 3.2 (`crossProductSizeLemma`, vertex bound):
`|V_⊠(D, M)| = |V_D| · |V_M|`. -/
theorem card_productSigmaGraph_verts {Sym V Q : Type*} [DecidableEq Sym] [DecidableEq V]
    [DecidableEq Q] (D : GraphDB Sym V) (M : SigmaNFA Sym Q) :
    (productSigmaGraph D M).verts.card = D.verts.card * M.graph.verts.card :=
  Finset.card_product _ _

/-- Lemma 3.2 (`crossProductSizeLemma`, edge bound):
`|E_⊠(D, M)| ≤ (|E_D| + |V_D|) · |E_M| ≤ 2 |D| |M|`. -/
theorem card_productSigmaGraph_edges_le {Sym V Q : Type*}
    [DecidableEq Sym] [DecidableEq V] [DecidableEq Q]
    (D : GraphDB Sym V) (M : SigmaNFA Sym Q) :
    (productSigmaGraph D M).edges.card ≤
      D.edges.card * M.graph.edges.card + D.verts.card * M.graph.edges.card := by
  unfold productSigmaGraph
  dsimp only
  calc _ ≤ (((D.edges ×ˢ M.graph.edges).filter _).image _).card +
           ((D.verts ×ˢ (M.graph.edges.filter _)).image _).card := Finset.card_union_le _ _
    _ ≤ ((D.edges ×ˢ M.graph.edges).filter _).card +
        (D.verts ×ˢ (M.graph.edges.filter _)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ (D.edges ×ˢ M.graph.edges).card + (D.verts ×ˢ M.graph.edges).card := by
        refine Nat.add_le_add (Finset.card_le_card (Finset.filter_subset _ _)) ?_
        exact Finset.card_le_card (Finset.product_subset_product_right (Finset.filter_subset _ _))
    _ = D.edges.card * M.graph.edges.card + D.verts.card * M.graph.edges.card := by
        rw [Finset.card_product, Finset.card_product]

/-- Lemma 3.3 (`reduceEvalToSTTCLemma`): for any graph database `D`, query `q`, and equivalent
single-start, single-final NFA `M = (G_q, p₀, p_f)`, `(u, v) ∈ q(D)` if and only if
`((u, p₀), (v, p_f)) ∈ (E_⊠(D, q))*`. -/
theorem reduceEvalToSTTCLemma {Sym V Q : Type*} [DecidableEq Sym] [DecidableEq V] [DecidableEq Q]
    (D : GraphDB Sym V) (q : RE Sym) (G_q : SigmaGraph Sym Q) (p₀ p_f : Q)
    (hp₀ : p₀ ∈ G_q.verts) (hp_f : p_f ∈ G_q.verts)
    (hlang : (SigmaNFA.single G_q hp₀ hp_f).lang = q.lang)
    (u v : V) :
    (u, v) ∈ rpqEval D q ↔
      (productSigmaGraph D (SigmaNFA.single G_q hp₀ hp_f)).reaches (u, p₀) (v, p_f) := by
  set M := SigmaNFA.single G_q hp₀ hp_f
  rw [SigmaGraph.reaches_iff_nonempty_path]
  constructor
  · rintro ⟨hu, hv, pD, hw⟩
    rw [← hlang, SigmaNFA.mem_lang_single_iff] at hw
    obtain ⟨pM, hpM⟩ := hw
    suffices hgen : ∀ {u₁ v₁ : V} {p₁ p₂ : Q} (rD : D.graph.Path u₁ v₁) (rM : G_q.Path p₁ p₂),
        rM.word = rD.word → Nonempty ((productSigmaGraph D M).Path (u₁, p₁) (v₁, p₂)) from
      hgen pD pM hpM
    intro u₁ v₁ p₁ p₂ rD rM hword
    induction rM generalizing u₁ with
    | @nil p hp =>
      cases rD with
      | nil hu₁ =>
        exact ⟨.nil (Finset.mem_product.mpr ⟨hu₁, hp⟩)⟩
      | @cons _ _ _ a heD _ =>
        cases a with
        | none => exact absurd heD (D.no_eps _ _)
        | some c => simp at hword
    | @cons p q₁ q₂ a heM rM' ih =>
      cases a with
      | none =>
        obtain ⟨π⟩ := ih rD (by simpa using hword)
        have hstep : ((u₁, p), none, (u₁, q₁)) ∈ (productSigmaGraph D M).edges :=
          (mem_productSigmaGraph_edges D M u₁ u₁ p q₁ none).mpr
            (Or.inr ⟨rfl, rfl, rD.fst_mem, heM⟩)
        exact ⟨.cons hstep π⟩
      | some c =>
        cases rD with
        | nil _ => simp at hword
        | @cons _ w₁ _ aD heD rD' =>
          cases aD with
          | none => exact absurd heD (D.no_eps _ _)
          | some cD =>
            simp only [SigmaGraph.Path.word_cons, Option.toList_some, List.cons_append,
              List.nil_append, List.cons.injEq] at hword
            rcases hword with ⟨rfl, hrest⟩
            obtain ⟨π⟩ := ih rD' hrest
            have hstep : ((u₁, p), some c, (w₁, q₁)) ∈ (productSigmaGraph D M).edges :=
              (mem_productSigmaGraph_edges D M u₁ w₁ p q₁ (some c)).mpr
                (Or.inl ⟨rfl, heD, heM⟩)
            exact ⟨.cons hstep π⟩
  · rintro ⟨π⟩
    suffices hproj : ∀ {x y : V × Q}, (productSigmaGraph D M).Path x y →
        ∃ (pD : D.graph.Path x.1 y.1) (pM : G_q.Path x.2 y.2), pD.word = pM.word by
      obtain ⟨pD, pM, hw⟩ := hproj π
      refine ⟨pD.fst_mem, pD.snd_mem, pD, ?_⟩
      rw [hw, ← hlang, SigmaNFA.mem_lang_single_iff]
      exact ⟨pM, rfl⟩
    intro x y r
    induction r with
    | @nil z hz =>
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
      exact ⟨.nil hz₁, .nil hz₂, rfl⟩
    | @cons z₁ z₂ z₃ a he _ ih =>
      obtain ⟨pD, pM, hw⟩ := ih
      rcases z₁ with ⟨u₁, q₁⟩
      rcases z₂ with ⟨u₂, q₂⟩
      rcases (mem_productSigmaGraph_edges D M u₁ u₂ q₁ q₂ a).mp he with
        ⟨_, heD, heM⟩ | ⟨rfl, rfl, _, heM⟩
      · have heD' : (u₁, a, u₂) ∈ D.graph.edges := heD
        have heM' : (q₁, a, q₂) ∈ G_q.edges := heM
        exact ⟨.cons heD' pD, .cons heM' pM, by simp [hw]⟩
      · have heM' : (q₁, none, q₂) ∈ G_q.edges := heM
        exact ⟨pD, .cons heM' pM, by simp [hw]⟩

end Papers.arxiv_2101_01945
