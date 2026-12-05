module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08003.PlanarThreeTreeLayout
public import Papers.arxiv_2106_08003.TripodStepThree

import Mathlib.Tactic.FinCases

/-!
# Recursive Subtree Tripod Decomposition and Cyclic Branch Separation

This module establishes the recursive `StackTree` decomposition of any `RegionState` and the
abstract cyclic branch-separation theorem (`main.tex:580-587`) used to prove mutual exclusivity of
Cases `(i)` and `(ii)` in Section 4.3 (`sec:planar-refine`) of Bekos, Gronemann, and Raftopoulou,
*On the Queue Number of Planar Graphs* (`arXiv:2106.08003`):

## Main definitions

* `Papers.arxiv_2106_08003.bitsDivergeLt`: strict bit-list order at a `false`/`true` divergence.
* `Papers.arxiv_2106_08003.SubtreeDecomp`: recursive `StackTree` decomposition of a `RegionState`
  preserving BFS-layer injectivity, `(P.8)`, graph adjacency, boundary arc index monotonicity, and
  interior sector support/monotonicity.

## Main results

* `Papers.arxiv_2106_08003.type3ChildFaces_sectorKey_bitsDivergeLt`: distinct Type-3 child faces
  in the same sector diverge at a `false`/`true` bit.
* `Papers.arxiv_2106_08003.no_simultaneous_full_branch_cover`: abstract cyclic-separation theorem
  proving Cases `(i)` and `(ii)` (`main.tex:580-587`) cannot hold simultaneously.
* `Papers.arxiv_2106_08003.exists_subtreeDecomp`: strong-induction construction of
  `SubtreeDecomp R` for every `RegionState R`.
-/

public section

namespace Papers.arxiv_2106_08003

open Equiv Equiv.Perm SimpleGraph

universe u

/-! ### 1. Divergent Sector-Bit Order and Abstract Cyclic Separation (`main.tex:580-587`) -/

section SectorDivergence

/-- Strict bit-list comparison at a genuine divergence (`false` vs `true`), excluding strict
prefixes. -/
@[expose] def bitsDivergeLt : List Bool → List Bool → Prop
  | false :: _, true :: _ => True
  | b₁ :: r₁, b₂ :: r₂ => b₁ = b₂ ∧ bitsDivergeLt r₁ r₂
  | _, _ => False

private lemma bitsDivergeLt_of_bitsLt_cons {a b : Bool} {r₁ r₂ : List Bool}
    (h : bitsLt (a :: r₁) (b :: r₂)) (ih : a = b → bitsLt r₁ r₂ → bitsDivergeLt r₁ r₂) :
    bitsDivergeLt (a :: r₁) (b :: r₂) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hr⟩
  · trivial
  · cases a <;> exact ⟨rfl, ih rfl hr⟩

private lemma type1ChildFaces_bitsDivergeLt :
    ∀ (slot0 : Bool) (t : StackTree) (s : Fin 3) {q₁ q₂ : FacePos t} {b₁ b₂ : List Bool},
      q₁ ∈ type1ChildFaces slot0 t → q₂ ∈ type1ChildFaces slot0 t →
      sectorBits s q₁ = some b₁ → sectorBits s q₂ = some b₂ →
      bitsLt b₁ b₂ → bitsDivergeLt b₁ b₂
  | _, .leaf, _, _, _, _, _, h1, _, _, _, _ => by simp [type1ChildFaces] at h1
  | true, .node t0 t1 t2, s, q₁, q₂, b₁, b₂, h1, h2, hs1, hs2, hlt => by
    simp only [type1ChildFaces, ↓reduceIte, List.mem_append, List.mem_map,
      List.mem_singleton] at h1 h2
    rcases h1 with (⟨r₁, hr₁, rfl⟩ | rfl) | ⟨r₁, hr₁, rfl⟩ <;>
      rcases h2 with (⟨r₂, hr₂, rfl⟩ | rfl) | ⟨r₂, hr₂, rfl⟩ <;>
      fin_cases s <;>
      simp only [sectorBits, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at hs1 hs2
    all_goals rcases hs1 with ⟨a₁, ha₁, rfl⟩; rcases hs2 with ⟨a₂, ha₂, rfl⟩
    all_goals refine bitsDivergeLt_of_bitsLt_cons hlt fun hEq hr ↦ ?_
    all_goals cases hEq
    · exact type1ChildFaces_bitsDivergeLt false t2 1 hr₁ hr₂ ha₁ ha₂ hr
    · exact type1ChildFaces_bitsDivergeLt false t2 0 hr₁ hr₂ ha₁ ha₂ hr
    · subst ha₁; subst ha₂; exact (bitsLt_irrefl _ hr).elim
    · subst ha₁; subst ha₂; exact (bitsLt_irrefl _ hr).elim
    · exact type1ChildFaces_bitsDivergeLt true t0 0 hr₁ hr₂ ha₁ ha₂ hr
    · exact type1ChildFaces_bitsDivergeLt true t0 1 hr₁ hr₂ ha₁ ha₂ hr
  | false, .node t0 t1 t2, s, q₁, q₂, b₁, b₂, h1, h2, hs1, hs2, hlt => by
    simp only [type1ChildFaces, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
      List.mem_singleton] at h1 h2
    rcases h1 with (⟨r₁, hr₁, rfl⟩ | rfl) | ⟨r₁, hr₁, rfl⟩ <;>
      rcases h2 with (⟨r₂, hr₂, rfl⟩ | rfl) | ⟨r₂, hr₂, rfl⟩ <;>
      fin_cases s <;>
      simp only [sectorBits, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at hs1 hs2
    all_goals rcases hs1 with ⟨a₁, ha₁, rfl⟩; rcases hs2 with ⟨a₂, ha₂, rfl⟩
    all_goals refine bitsDivergeLt_of_bitsLt_cons hlt fun hEq hr ↦ ?_
    all_goals cases hEq
    · exact type1ChildFaces_bitsDivergeLt false t0 0 hr₁ hr₂ ha₁ ha₂ hr
    · exact type1ChildFaces_bitsDivergeLt false t0 1 hr₁ hr₂ ha₁ ha₂ hr
    · subst ha₁; subst ha₂; exact (bitsLt_irrefl _ hr).elim
    · subst ha₁; subst ha₂; exact (bitsLt_irrefl _ hr).elim
    · exact type1ChildFaces_bitsDivergeLt true t1 0 hr₁ hr₂ ha₁ ha₂ hr
    · exact type1ChildFaces_bitsDivergeLt true t1 1 hr₁ hr₂ ha₁ ha₂ hr

private lemma type2ChildFaces_bitsDivergeLt :
    ∀ (t : StackTree) (s : Fin 3) {q₁ q₂ : FacePos t} {b₁ b₂ : List Bool},
      q₁ ∈ type2ChildFaces t → q₂ ∈ type2ChildFaces t →
      sectorBits s q₁ = some b₁ → sectorBits s q₂ = some b₂ →
      bitsLt b₁ b₂ → bitsDivergeLt b₁ b₂
  | .leaf, _, _, _, _, _, h1, _, _, _, _ => by simp [type2ChildFaces] at h1
  | .node t0 t1 t2, s, q₁, q₂, b₁, b₂, h1, h2, hs1, hs2, hlt => by
    simp only [type2ChildFaces, List.mem_append, List.mem_map] at h1 h2
    rcases h1 with (⟨r₁, hr₁, rfl⟩ | ⟨r₁, hr₁, rfl⟩) | ⟨r₁, hr₁, rfl⟩ <;>
      rcases h2 with (⟨r₂, hr₂, rfl⟩ | ⟨r₂, hr₂, rfl⟩) | ⟨r₂, hr₂, rfl⟩ <;>
      fin_cases s <;>
      simp only [sectorBits, Option.map_eq_some_iff, reduceCtorEq] at hs1 hs2
    all_goals rcases hs1 with ⟨a₁, ha₁, rfl⟩; rcases hs2 with ⟨a₂, ha₂, rfl⟩
    all_goals refine bitsDivergeLt_of_bitsLt_cons hlt fun hEq hr ↦ ?_
    all_goals cases hEq
    · exact type1ChildFaces_bitsDivergeLt false t2 1 hr₁ hr₂ ha₁ ha₂ hr
    · exact type1ChildFaces_bitsDivergeLt false t2 0 hr₁ hr₂ ha₁ ha₂ hr
    · exact type2ChildFaces_bitsDivergeLt t0 0 hr₁ hr₂ ha₁ ha₂ hr
    · exact type2ChildFaces_bitsDivergeLt t0 1 hr₁ hr₂ ha₁ ha₂ hr
    · exact type1ChildFaces_bitsDivergeLt true t1 0 hr₁ hr₂ ha₁ ha₂ hr
    · exact type1ChildFaces_bitsDivergeLt true t1 1 hr₁ hr₂ ha₁ ha₂ hr

private lemma type1ChildFaces_sectorKey_bitsDivergeLt :
    ∀ (slot0 : Bool) (t : StackTree) (u : StackNode t) (s : Fin 3)
      {q₁ q₂ : FacePos t} {b₁ b₂ : List Bool},
      q₁ ∈ type1ChildFaces slot0 t → q₂ ∈ type1ChildFaces slot0 t →
      sectorKeyAtNode u q₁ = some (s, b₁) → sectorKeyAtNode u q₂ = some (s, b₂) →
      bitsLt b₁ b₂ → bitsDivergeLt b₁ b₂
  | _, .leaf, u, _, _, _, _, _, _, _, _, _, _ => nomatch u
  | true, .node t0 t1 t2, u, s, q₁, q₂, b₁, b₂, h1, h2, hk1, hk2, hlt => by
    simp only [type1ChildFaces, ↓reduceIte, List.mem_append, List.mem_map,
      List.mem_singleton] at h1 h2
    cases u with
    | root =>
      rcases h1 with (⟨r₁, hr₁, rfl⟩ | rfl) | ⟨r₁, hr₁, rfl⟩ <;>
        rcases h2 with (⟨r₂, hr₂, rfl⟩ | rfl) | ⟨r₂, hr₂, rfl⟩ <;>
        simp only [sectorKeyAtNode, Option.map_eq_some_iff, Prod.mk.injEq] at hk1 hk2
      all_goals rcases hk1 with ⟨a₁, ha₁, hs1, rfl⟩; rcases hk2 with ⟨a₂, ha₂, hs2, rfl⟩
      all_goals try (rw [← hs1] at hs2; exact absurd hs2 (by decide))
      · exact type1ChildFaces_bitsDivergeLt false t2 2 hr₁ hr₂ ha₁ ha₂ hlt
      · simp only [sectorBits, Option.some.injEq] at ha₁ ha₂; subst ha₁; subst ha₂
        exact (bitsLt_irrefl _ hlt).elim
      · exact type1ChildFaces_bitsDivergeLt true t0 2 hr₁ hr₂ ha₁ ha₂ hlt
    | child0 u0 =>
      rcases h1 with (⟨_, _, rfl⟩ | rfl) | ⟨r₁, hr₁, rfl⟩ <;>
        rcases h2 with (⟨_, _, rfl⟩ | rfl) | ⟨r₂, hr₂, rfl⟩ <;>
        simp only [sectorKeyAtNode, reduceCtorEq] at hk1 hk2
      exact type1ChildFaces_sectorKey_bitsDivergeLt true t0 u0 s hr₁ hr₂ hk1 hk2 hlt
    | child1 u1 =>
      rcases h1 with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;>
        simp only [sectorKeyAtNode, reduceCtorEq] at hk1
      cases u1 <;> simp [sectorKeyAtNode] at hk1
    | child2 u2 =>
      rcases h1 with (⟨r₁, hr₁, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;>
        rcases h2 with (⟨r₂, hr₂, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;>
        simp only [sectorKeyAtNode, reduceCtorEq] at hk1 hk2
      exact type1ChildFaces_sectorKey_bitsDivergeLt false t2 u2 s hr₁ hr₂ hk1 hk2 hlt
  | false, .node t0 t1 t2, u, s, q₁, q₂, b₁, b₂, h1, h2, hk1, hk2, hlt => by
    simp only [type1ChildFaces, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map,
      List.mem_singleton] at h1 h2
    cases u with
    | root =>
      rcases h1 with (⟨r₁, hr₁, rfl⟩ | rfl) | ⟨r₁, hr₁, rfl⟩ <;>
        rcases h2 with (⟨r₂, hr₂, rfl⟩ | rfl) | ⟨r₂, hr₂, rfl⟩ <;>
        simp only [sectorKeyAtNode, Option.map_eq_some_iff, Prod.mk.injEq] at hk1 hk2
      all_goals rcases hk1 with ⟨a₁, ha₁, hs1, rfl⟩; rcases hk2 with ⟨a₂, ha₂, hs2, rfl⟩
      all_goals try (rw [← hs1] at hs2; exact absurd hs2 (by decide))
      · exact type1ChildFaces_bitsDivergeLt false t0 2 hr₁ hr₂ ha₁ ha₂ hlt
      · simp only [sectorBits, Option.some.injEq] at ha₁ ha₂; subst ha₁; subst ha₂
        exact (bitsLt_irrefl _ hlt).elim
      · exact type1ChildFaces_bitsDivergeLt true t1 2 hr₁ hr₂ ha₁ ha₂ hlt
    | child0 u0 =>
      rcases h1 with (⟨r₁, hr₁, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;>
        rcases h2 with (⟨r₂, hr₂, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;>
        simp only [sectorKeyAtNode, reduceCtorEq] at hk1 hk2
      exact type1ChildFaces_sectorKey_bitsDivergeLt false t0 u0 s hr₁ hr₂ hk1 hk2 hlt
    | child1 u1 =>
      rcases h1 with (⟨_, _, rfl⟩ | rfl) | ⟨r₁, hr₁, rfl⟩ <;>
        rcases h2 with (⟨_, _, rfl⟩ | rfl) | ⟨r₂, hr₂, rfl⟩ <;>
        simp only [sectorKeyAtNode, reduceCtorEq] at hk1 hk2
      exact type1ChildFaces_sectorKey_bitsDivergeLt true t1 u1 s hr₁ hr₂ hk1 hk2 hlt
    | child2 u2 =>
      rcases h1 with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;>
        simp only [sectorKeyAtNode, reduceCtorEq] at hk1
      cases u2 <;> simp [sectorKeyAtNode] at hk1

private lemma type2ChildFaces_sectorKey_bitsDivergeLt :
    ∀ (t : StackTree) (u : StackNode t) (s : Fin 3) {q₁ q₂ : FacePos t} {b₁ b₂ : List Bool},
      q₁ ∈ type2ChildFaces t → q₂ ∈ type2ChildFaces t →
      sectorKeyAtNode u q₁ = some (s, b₁) → sectorKeyAtNode u q₂ = some (s, b₂) →
      bitsLt b₁ b₂ → bitsDivergeLt b₁ b₂
  | .leaf, u, _, _, _, _, _, _, _, _, _, _ => nomatch u
  | .node t0 t1 t2, u, s, q₁, q₂, b₁, b₂, h1, h2, hk1, hk2, hlt => by
    simp only [type2ChildFaces, List.mem_append, List.mem_map] at h1 h2
    cases u with
    | root =>
      rcases h1 with (⟨r₁, hr₁, rfl⟩ | ⟨r₁, hr₁, rfl⟩) | ⟨r₁, hr₁, rfl⟩ <;>
        rcases h2 with (⟨r₂, hr₂, rfl⟩ | ⟨r₂, hr₂, rfl⟩) | ⟨r₂, hr₂, rfl⟩ <;>
        simp only [sectorKeyAtNode, Option.map_eq_some_iff, Prod.mk.injEq] at hk1 hk2
      all_goals rcases hk1 with ⟨a₁, ha₁, hs1, rfl⟩; rcases hk2 with ⟨a₂, ha₂, hs2, rfl⟩
      all_goals try (rw [← hs1] at hs2; exact absurd hs2 (by decide))
      · exact type1ChildFaces_bitsDivergeLt false t2 2 hr₁ hr₂ ha₁ ha₂ hlt
      · exact type2ChildFaces_bitsDivergeLt t0 2 hr₁ hr₂ ha₁ ha₂ hlt
      · exact type1ChildFaces_bitsDivergeLt true t1 2 hr₁ hr₂ ha₁ ha₂ hlt
    | child0 u0 =>
      rcases h1 with (⟨_, _, rfl⟩ | ⟨r₁, hr₁, rfl⟩) | ⟨_, _, rfl⟩ <;>
        rcases h2 with (⟨_, _, rfl⟩ | ⟨r₂, hr₂, rfl⟩) | ⟨_, _, rfl⟩ <;>
        simp only [sectorKeyAtNode, reduceCtorEq] at hk1 hk2
      exact type2ChildFaces_sectorKey_bitsDivergeLt t0 u0 s hr₁ hr₂ hk1 hk2 hlt
    | child1 u1 =>
      rcases h1 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨r₁, hr₁, rfl⟩ <;>
        rcases h2 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨r₂, hr₂, rfl⟩ <;>
        simp only [sectorKeyAtNode, reduceCtorEq] at hk1 hk2
      exact type1ChildFaces_sectorKey_bitsDivergeLt true t1 u1 s hr₁ hr₂ hk1 hk2 hlt
    | child2 u2 =>
      rcases h1 with (⟨r₁, hr₁, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        rcases h2 with (⟨r₂, hr₂, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        simp only [sectorKeyAtNode, reduceCtorEq] at hk1 hk2
      exact type1ChildFaces_sectorKey_bitsDivergeLt false t2 u2 s hr₁ hr₂ hk1 hk2 hlt

/-- Any two Type-3 child faces in the same sector around `u` with `bitsLt b₁ b₂` diverge at a
`false` vs `true` bit (`bitsDivergeLt b₁ b₂`). -/
theorem type3ChildFaces_sectorKey_bitsDivergeLt (t : StackTree) (u : StackNode t) (s : Fin 3)
    {q₁ q₂ : FacePos t} {b₁ b₂ : List Bool}
    (h1 : q₁ ∈ type3ChildFaces t) (h2 : q₂ ∈ type3ChildFaces t)
    (hk1 : sectorKeyAtNode u q₁ = some (s, b₁)) (hk2 : sectorKeyAtNode u q₂ = some (s, b₂))
    (hlt : bitsLt b₁ b₂) : bitsDivergeLt b₁ b₂ := by
  cases t with
  | leaf => exact nomatch u
  | node t0 t1 t2 =>
    simp only [type3ChildFaces_node, List.mem_append, List.mem_map] at h1 h2
    cases u with
    | root =>
      rcases h1 with (⟨r₁, hr₁, rfl⟩ | ⟨r₁, hr₁, rfl⟩) | ⟨r₁, hr₁, rfl⟩ <;>
        rcases h2 with (⟨r₂, hr₂, rfl⟩ | ⟨r₂, hr₂, rfl⟩) | ⟨r₂, hr₂, rfl⟩ <;>
        simp only [sectorKeyAtNode_root_go0, sectorKeyAtNode_root_go1, sectorKeyAtNode_root_go2,
          Option.map_eq_some_iff, Prod.mk.injEq] at hk1 hk2
      all_goals rcases hk1 with ⟨a₁, ha₁, hs1, rfl⟩; rcases hk2 with ⟨a₂, ha₂, hs2, rfl⟩
      all_goals try (rw [← hs1] at hs2; exact absurd hs2 (by decide))
      · exact type2ChildFaces_bitsDivergeLt t0 2 hr₁ hr₂ ha₁ ha₂ hlt
      · exact type2ChildFaces_bitsDivergeLt t1 2 hr₁ hr₂ ha₁ ha₂ hlt
      · exact type2ChildFaces_bitsDivergeLt t2 2 hr₁ hr₂ ha₁ ha₂ hlt
    | child0 u0 =>
      rcases h1 with (⟨r₁, hr₁, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        rcases h2 with (⟨r₂, hr₂, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        simp only [sectorKeyAtNode_child0_go0, sectorKeyAtNode_child0_go1,
          sectorKeyAtNode_child0_go2, reduceCtorEq] at hk1 hk2
      exact type2ChildFaces_sectorKey_bitsDivergeLt t0 u0 s hr₁ hr₂ hk1 hk2 hlt
    | child1 u1 =>
      rcases h1 with (⟨_, _, rfl⟩ | ⟨r₁, hr₁, rfl⟩) | ⟨_, _, rfl⟩ <;>
        rcases h2 with (⟨_, _, rfl⟩ | ⟨r₂, hr₂, rfl⟩) | ⟨_, _, rfl⟩ <;>
        simp only [sectorKeyAtNode_child1_go0, sectorKeyAtNode_child1_go1,
          sectorKeyAtNode_child1_go2, reduceCtorEq] at hk1 hk2
      exact type2ChildFaces_sectorKey_bitsDivergeLt t1 u1 s hr₁ hr₂ hk1 hk2 hlt
    | child2 u2 =>
      rcases h1 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨r₁, hr₁, rfl⟩ <;>
        rcases h2 with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨r₂, hr₂, rfl⟩ <;>
        simp only [sectorKeyAtNode_child2_go0, sectorKeyAtNode_child2_go1,
          sectorKeyAtNode_child2_go2, reduceCtorEq] at hk1 hk2
      exact type2ChildFaces_sectorKey_bitsDivergeLt t2 u2 s hr₁ hr₂ hk1 hk2 hlt

/-- Lifting a node and child face through `par` preserves `sectorKeyAtNode`. -/
theorem sectorKeyAtNode_liftAt : ∀ {T : StackTree} (par : FacePos T)
    (u : StackNode (subtreeAt par)) (q : FacePos (subtreeAt par)),
    sectorKeyAtNode (liftNodeAt par u) (liftPosAt par q) = sectorKeyAtNode u q
  | _, .here, _, _ => rfl
  | .node _ _ _, .go0 par, u, q => sectorKeyAtNode_liftAt par u q
  | .node _ _ _, .go1 par, u, q => sectorKeyAtNode_liftAt par u q
  | .node _ _ _, .go2 par, u, q => sectorKeyAtNode_liftAt par u q

private lemma no_cover_pattern1 (B : (Fin 3 × List Bool) → Fin 3 → Prop)
    (hsupp : ∀ k b, B k b → b = k.1 ∨ b = k.1 + 1)
    (hmono : ∀ s b₁ b₂, bitsLt b₁ b₂ → ¬ (B (s, b₁) (s + 1) ∧ B (s, b₂) s))
    {k₁ k₂ k₃ k₄ : Fin 3 × List Bool}
    (h12 : sectorKeyLt k₁ k₂) (h23 : sectorKeyLt k₂ k₃) (h34 : sectorKeyLt k₃ k₄)
    (hA : ∀ b : Fin 3, B k₁ b ∨ B k₂ b) (hB : ∀ b : Fin 3, B k₃ b ∨ B k₄ b) : False := by
  have hle : ∀ {x y : Fin 3 × List Bool}, sectorKeyLt x y → x.1.val ≤ y.1.val := fun h ↦ by
    rcases h with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq (congrArg Fin.val h)
  have hne : ∀ {x y : Fin 3 × List Bool}, (∀ b, B x b ∨ B y b) → x.1 ≠ y.1 :=
      fun {x y} h heq ↦ by
    rcases h (x.1 + 2) with hx | hy
    · have := hsupp x (x.1 + 2) hx; revert this; generalize x.1 = s; fin_cases s <;> decide
    · have := hsupp y (x.1 + 2) hy; rw [← heq] at this
      revert this; generalize x.1 = s; fin_cases s <;> decide
  have h1 := hle h12; have h2 := hle h23; have h3 := hle h34
  have hne12 := hne hA; have hne34 := hne hB
  have hs1 : k₁.1 = 0 := Fin.ext (by have := k₁.1.isLt; have := k₄.1.isLt; omega)
  have hs2 : k₂.1 = 1 := Fin.ext (by have := k₁.1.isLt; have := k₄.1.isLt; omega)
  have hs3 : k₃.1 = 1 := Fin.ext (by have := k₁.1.isLt; have := k₄.1.isLt; omega)
  have hs4 : k₄.1 = 2 := Fin.ext (by have := k₁.1.isLt; have := k₄.1.isLt; omega)
  have h2_has2 : B k₂ 2 := by
    rcases hA 2 with h | h
    · exfalso; have := hsupp k₁ 2 h; rw [hs1] at this; exact absurd this (by decide)
    · exact h
  have h3_has1 : B k₃ 1 := by
    rcases hB 1 with h | h
    · exact h
    · exfalso; have := hsupp k₄ 1 h; rw [hs4] at this; exact absurd this (by decide)
  have hblt : bitsLt k₂.2 k₃.2 := by
    rcases h23 with h | ⟨_, h⟩
    · rw [hs2, hs3] at h; exact (lt_irrefl _ h).elim
    · exact h
  rcases k₂ with ⟨s2, b2⟩; rcases k₃ with ⟨s3, b3⟩
  dsimp only at hs2 hs3 hblt; subst hs2; subst hs3
  exact hmono 1 b2 b3 hblt ⟨h2_has2, h3_has1⟩

private lemma no_cover_pattern2 (B : (Fin 3 × List Bool) → Fin 3 → Prop)
    (hsupp : ∀ k b, B k b → b = k.1 ∨ b = k.1 + 1)
    (hmono : ∀ s b₁ b₂, bitsLt b₁ b₂ → ¬ (B (s, b₁) (s + 1) ∧ B (s, b₂) s))
    {k₁ k₂ k₃ k₄ : Fin 3 × List Bool}
    (h12 : sectorKeyLt k₁ k₂) (h23 : sectorKeyLt k₂ k₃) (h34 : sectorKeyLt k₃ k₄)
    (hMid : ∀ b : Fin 3, B k₂ b ∨ B k₃ b) (hOut : ∀ b : Fin 3, B k₁ b ∨ B k₄ b) : False := by
  have hle : ∀ {x y : Fin 3 × List Bool}, sectorKeyLt x y → x.1.val ≤ y.1.val := fun h ↦ by
    rcases h with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq (congrArg Fin.val h)
  have hne : ∀ {x y : Fin 3 × List Bool}, (∀ b, B x b ∨ B y b) → x.1 ≠ y.1 :=
      fun {x y} h heq ↦ by
    rcases h (x.1 + 2) with hx | hy
    · have := hsupp x (x.1 + 2) hx; revert this; generalize x.1 = s; fin_cases s <;> decide
    · have := hsupp y (x.1 + 2) hy; rw [← heq] at this
      revert this; generalize x.1 = s; fin_cases s <;> decide
  have h1 := hle h12; have h2 := hle h23; have h3 := hle h34
  have hne23 := hne hMid; have hne14 := hne hOut
  rcases k₁ with ⟨s1, b1⟩; rcases k₂ with ⟨s2, b2⟩
  rcases k₃ with ⟨s3, b3⟩; rcases k₄ with ⟨s4, b4⟩
  dsimp only at h1 h2 h3 hne23 hne14
  have hblt_eq : ∀ {s : Fin 3} {a b : List Bool}, sectorKeyLt (s, a) (s, b) → bitsLt a b := by
    intro s a b h
    rcases h with h | ⟨_, h⟩
    · exact (lt_irrefl _ h).elim
    · exact h
  have hsupp_false : ∀ {s b : Fin 3} {bs : List Bool},
      B (s, bs) b → ¬ (b = s ∨ b = s + 1) → False := fun h hnot ↦ hnot (hsupp _ _ h)
  fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;> fin_cases s4 <;> dsimp only at *
  all_goals try (exfalso; omega)
  · have hb12 := hblt_eq h12; have hb34 := hblt_eq h34
    have h2_0 : B (0, b2) 0 := by
      rcases hMid 0 with h | h
      · exact h
      · exact (hsupp_false h (by decide)).elim
    have h3_2 : B (1, b3) 2 := by
      rcases hMid 2 with h | h
      · exact (hsupp_false h (by decide)).elim
      · exact h
    rcases hOut 1 with h1_1 | h4_1
    · exact hmono 0 b1 b2 hb12 ⟨h1_1, h2_0⟩
    · exact hmono 1 b3 b4 hb34 ⟨h3_2, h4_1⟩
  · have hb12 := hblt_eq h12
    have h2_0 : B (0, b2) 0 := by
      rcases hMid 0 with h | h
      · exact h
      · exact (hsupp_false h (by decide)).elim
    have h1_1 : B (0, b1) 1 := by
      rcases hOut 1 with h | h
      · exact h
      · exact (hsupp_false h (by decide)).elim
    exact hmono 0 b1 b2 hb12 ⟨h1_1, h2_0⟩
  · have hb12 := hblt_eq h12; have hb34 := hblt_eq h34
    have h1_1 : B (0, b1) 1 := by
      rcases hOut 1 with h | h
      · exact h
      · exact (hsupp_false h (by decide)).elim
    have h4_2 : B (2, b4) 2 := by
      rcases hOut 2 with h | h
      · exact (hsupp_false h (by decide)).elim
      · exact h
    rcases hMid 0 with h2_0 | h3_0
    · exact hmono 0 b1 b2 hb12 ⟨h1_1, h2_0⟩
    · exact hmono 2 b3 b4 hb34 ⟨h3_0, h4_2⟩
  · have hb34 := hblt_eq h34
    have h3_0 : B (2, b3) 0 := by
      rcases hMid 0 with h | h
      · exact (hsupp_false h (by decide)).elim
      · exact h
    have h4_2 : B (2, b4) 2 := by
      rcases hOut 2 with h | h
      · exact (hsupp_false h (by decide)).elim
      · exact h
    exact hmono 2 b3 b4 hb34 ⟨h3_0, h4_2⟩
  · have hb12 := hblt_eq h12; have hb34 := hblt_eq h34
    have h2_1 : B (1, b2) 1 := by
      rcases hMid 1 with h | h
      · exact h
      · exact (hsupp_false h (by decide)).elim
    have h3_0 : B (2, b3) 0 := by
      rcases hMid 0 with h | h
      · exact (hsupp_false h (by decide)).elim
      · exact h
    rcases hOut 2 with h1_2 | h4_2
    · exact hmono 1 b1 b2 hb12 ⟨h1_2, h2_1⟩
    · exact hmono 2 b3 b4 hb34 ⟨h3_0, h4_2⟩

/-- **Abstract cyclic-separation theorem (`main.tex:580-587`)**: if a branch-incidence relation
`B : (Fin 3 × List Bool) → Fin 3 → Prop` satisfies sector support `(hsupp)` and within-sector
monotonicity `(hmono)`, then no two non-alternating pairs `{k_t1, k_t2}` and `{k_m1, k_m2}` in
shifted `sectorKeyLt` order can both cover all three branches `Fin 3`. -/
theorem no_simultaneous_full_branch_cover (shift : Fin 3)
    (B : (Fin 3 × List Bool) → Fin 3 → Prop)
    (hsupp : ∀ k b, B k b → b = k.1 ∨ b = k.1 + 1)
    (hmono : ∀ s b₁ b₂, bitsLt b₁ b₂ → ¬ (B (s, b₁) (s + 1) ∧ B (s, b₂) s))
    {k_t1 k_t2 k_m1 k_m2 : Fin 3 × List Bool}
    (hdisj : k_t1 ≠ k_m1 ∧ k_t1 ≠ k_m2 ∧ k_t2 ≠ k_m1 ∧ k_t2 ≠ k_m2)
    (ht_lt : sectorKeyLt (shiftSector shift k_t1) (shiftSector shift k_t2))
    (hm_lt : sectorKeyLt (shiftSector shift k_m1) (shiftSector shift k_m2))
    (hsep1 : ¬ (sectorKeyLt (shiftSector shift k_t1) (shiftSector shift k_m1) ∧
                sectorKeyLt (shiftSector shift k_m1) (shiftSector shift k_t2)))
    (hsep2 : ¬ (sectorKeyLt (shiftSector shift k_t1) (shiftSector shift k_m2) ∧
                sectorKeyLt (shiftSector shift k_m2) (shiftSector shift k_t2)))
    (ht_cov : ∀ b : Fin 3, B k_t1 b ∨ B k_t2 b)
    (hm_cov : ∀ b : Fin 3, B k_m1 b ∨ B k_m2 b) : False := by
  let B' : (Fin 3 × List Bool) → Fin 3 → Prop := fun k b ↦ B (k.1 + shift, k.2) (b + shift)
  have hsupp' : ∀ k b, B' k b → b = k.1 ∨ b = k.1 + 1 := fun k b h ↦ by
    rcases hsupp (k.1 + shift, k.2) (b + shift) h with heq | heq
    · left; exact add_right_cancel heq
    · right
      have : b + shift = (k.1 + 1) + shift := by
        simpa [add_assoc, add_comm, add_left_comm] using heq
      exact add_right_cancel this
  have hmono' : ∀ s b₁ b₂, bitsLt b₁ b₂ → ¬ (B' (s, b₁) (s + 1) ∧ B' (s, b₂) s) :=
    fun s b₁ b₂ hlt ⟨h1, h2⟩ ↦ by
      have h1' : B (s + shift, b₁) ((s + shift) + 1) := by
        simpa [B', add_assoc, add_comm, add_left_comm] using h1
      exact hmono (s + shift) b₁ b₂ hlt ⟨h1', h2⟩
  let t1 := shiftSector shift k_t1
  let t2 := shiftSector shift k_t2
  let m1 := shiftSector shift k_m1
  let m2 := shiftSector shift k_m2
  have hsh_inj : Function.Injective (shiftSector shift) := shiftSector_injective shift
  have hcov_t : ∀ b : Fin 3, B' t1 b ∨ B' t2 b := fun b ↦ by
    simpa [B', t1, t2, shiftSector_fst, shiftSector_snd] using ht_cov (b + shift)
  have hcov_m : ∀ b : Fin 3, B' m1 b ∨ B' m2 b := fun b ↦ by
    simpa [B', m1, m2, shiftSector_fst, shiftSector_snd] using hm_cov (b + shift)
  rcases sectorKeyLt_trichotomy m1 t1 with h_m1_t1 | heq | h_t1_m1
  · rcases sectorKeyLt_trichotomy m2 t1 with h_m2_t1 | heq2 | h_t1_m2
    · exact no_cover_pattern1 B' hsupp' hmono' hm_lt h_m2_t1 ht_lt hcov_m hcov_t
    · exact hdisj.2.1 (hsh_inj heq2.symm)
    · rcases sectorKeyLt_trichotomy t2 m2 with h_t2_m2 | heq3 | h_m2_t2
      · exact no_cover_pattern2 B' hsupp' hmono' h_m1_t1 ht_lt h_t2_m2 hcov_t hcov_m
      · exact hdisj.2.2.2 (hsh_inj heq3)
      · exact hsep2 ⟨h_t1_m2, h_m2_t2⟩
  · exact hdisj.1 (hsh_inj heq.symm)
  · rcases sectorKeyLt_trichotomy t2 m1 with h_t2_m1 | heq2 | h_m1_t2
    · exact no_cover_pattern1 B' hsupp' hmono' ht_lt h_t2_m1 hm_lt hcov_t hcov_m
    · exact hdisj.2.2.1 (hsh_inj heq2)
    · exact hsep1 ⟨h_t1_m1, h_m1_t2⟩

end SectorDivergence

/-! ### 2. Recursive Construction of `SubtreeDecomp` via `ChildDecomp` -/

section RecursiveConstruction

private lemma faceVertsAt_map {A B : Type*} (f : A → B) {t : StackTree}
    (embed : StackNode t → A) (a b c : A) (p : FacePos t) :
    let tr := faceVertsAt embed a b c p
    faceVertsAt (f ∘ embed) (f a) (f b) (f c) p = (f tr.1, f tr.2.1, f tr.2.2) := by
  induction p generalizing a b c with
  | here => rfl
  | go0 p ih => exact ih (embed ∘ .child0) a b (embed .root)
  | go1 p ih => exact ih (embed ∘ .child1) b c (embed .root)
  | go2 p ih => exact ih (embed ∘ .child2) c a (embed .root)

private lemma idxOf_drop_of_nodup {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (k : ℕ) {w : α} (hw : w ∈ L.drop k) :
    L.idxOf w = k + (L.drop k).idxOf w := by
  have hk : k < L.length := by
    by_contra hge
    have : L.drop k = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
    simp [this] at hw
  have hsp : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
  have hnd' := hsp ▸ hnd
  have hnot : w ∉ L.take k := fun hm ↦
    (List.nodup_append.mp hnd').2.2 w hm w hw rfl
  conv_lhs => rw [hsp]
  rw [List.idxOf_append_of_notMem hnot, List.length_take_of_le (le_of_lt hk)]

private lemma idxOf_take_of_nodup {α : Type*} [DecidableEq α] {L : List α}
    (k : ℕ) {w : α} (hw : w ∈ L.take k) :
    L.idxOf w = (L.take k).idxOf w ∧ L.idxOf w < k := by
  have hsp : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
  have h1 : L.idxOf w = (L.take k).idxOf w := by
    conv_lhs => rw [hsp]
    exact List.idxOf_append_of_mem hw
  refine ⟨h1, ?_⟩
  have hlt := List.idxOf_lt_length_iff.mpr hw
  rw [List.length_take] at hlt
  omega

/-- Recursive subtree decomposition of a `RegionState R` into a `StackTree` carrying all boundary
and interior invariants needed for the `HPartition` and Properties `(P.6)`, `(P.8)`, `(P.11)`,
`(P.12)`. -/
structure SubtreeDecomp {V : Type u} [DecidableEq V] {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} (R : RegionState hBFS) where
  /-- The recursive stack tree indexing interior tripods inside `R`. -/
  T : StackTree
  /-- Assignment of every interior vertex of `R` to its tripod node in `T`. -/
  part : ∀ v, v ∈ R.E.innerVerts → StackNode T
  /-- Vertical-path branch index (`0, 1, 2`) of every interior vertex within its tripod. -/
  branch : ∀ v, v ∈ R.E.innerVerts → Fin 3
  dist_inj : ∀ {u v : V} (hu : u ∈ R.E.innerVerts) (hv : v ∈ R.E.innerVerts),
    part u hu = part v hv → branch u hu = branch v hv → H.dist root u = H.dist root v → u = v
  no_crossing : ∀ (x : StackNode T) (s t : Fin 3), s ≠ t →
    ∀ {u_s v_s u_t v_t : V}
      (hus : u_s ∈ R.E.innerVerts) (hvs : v_s ∈ R.E.innerVerts)
      (hut : u_t ∈ R.E.innerVerts) (hvt : v_t ∈ R.E.innerVerts),
      part u_s hus = x → branch u_s hus = s →
      part v_s hvs = x → branch v_s hvs = s →
      part u_t hut = x → branch u_t hut = t →
      part v_t hvt = x → branch v_t hvt = t →
      H.dist root v_s = H.dist root u_s + 1 →
      H.dist root u_t = H.dist root u_s →
      H.dist root v_t = H.dist root u_s + 1 →
      ¬ (H.Adj u_s v_t ∧ H.Adj u_t v_s)
  adj_inner : ∀ {u v : V} (hu : u ∈ R.E.innerVerts) (hv : v ∈ R.E.innerVerts),
    H.Adj u v →
    part u hu = part v hv ∨ (stackGraph T).Adj (Sum.inr (part u hu)) (Sum.inr (part v hv))
  adj_outer : ∀ {v w : V} (hv : v ∈ R.E.innerVerts) (slot : Fin 3),
    w ∈ R.U slot → H.Adj v w → memTriple (Sum.inl slot) (parentTri T (part v hv))
  outer_sector_some : ∀ (slot : Fin 3) (q : FacePos T) {v w : V} (hv : v ∈ R.E.innerVerts),
    inSubFace q (part v hv) → w ∈ R.U slot → H.Adj v w → (sectorBits slot q).isSome
  outer_idx_mono : ∀ (slot : Fin 3) {q₁ q₂ : FacePos T} {b₁ b₂ : List Bool},
    sectorBits slot q₁ = some b₁ → sectorBits slot q₂ = some b₂ → bitsDivergeLt b₁ b₂ →
    ∀ {v₁ v₂ w₁ w₂ : V} (hv₁ : v₁ ∈ R.E.innerVerts) (hv₂ : v₂ ∈ R.E.innerVerts),
      inSubFace q₁ (part v₁ hv₁) → inSubFace q₂ (part v₂ hv₂) →
      w₁ ∈ R.U slot → w₂ ∈ R.U slot → H.Adj v₁ w₁ → H.Adj v₂ w₂ →
      (R.U slot).idxOf w₂ ≤ (R.U slot).idxOf w₁
  inner_sector_supp : ∀ (x : StackNode T) (q : FacePos T) (s : Fin 3) (bits : List Bool),
    sectorKeyAtNode x q = some (s, bits) →
    ∀ {v w : V} (hv : v ∈ R.E.innerVerts) (hw : w ∈ R.E.innerVerts),
      inSubFace q (part v hv) → part w hw = x → H.Adj v w →
      branch w hw = s ∨ branch w hw = s + 1
  inner_sector_mono : ∀ (x : StackNode T) {q₁ q₂ : FacePos T} {s : Fin 3} {b₁ b₂ : List Bool},
    sectorKeyAtNode x q₁ = some (s, b₁) → sectorKeyAtNode x q₂ = some (s, b₂) →
    bitsDivergeLt b₁ b₂ →
    ∀ {v₁ v₂ w₁ w₂ : V} (hv₁ : v₁ ∈ R.E.innerVerts) (hv₂ : v₂ ∈ R.E.innerVerts)
      (hw₁ : w₁ ∈ R.E.innerVerts) (hw₂ : w₂ ∈ R.E.innerVerts),
      inSubFace q₁ (part v₁ hv₁) → inSubFace q₂ (part v₂ hv₂) →
      part w₁ hw₁ = x → part w₂ hw₂ = x → H.Adj v₁ w₁ → H.Adj v₂ w₂ →
      ¬ (branch w₁ hw₁ = s + 1 ∧ branch w₂ hw₂ = s)

/-- Helper embeddings of child `StackVert`s into `StackVert (.node T₀ T₁ T₂)`. -/
private def liftChildVert0 {T₀ T₁ T₂ : StackTree} : StackVert T₀ → StackVert (.node T₀ T₁ T₂)
  | Sum.inl 0 => Sum.inl 0
  | Sum.inl 1 => Sum.inl 1
  | Sum.inl 2 => Sum.inr .root
  | Sum.inr y => Sum.inr (.child0 y)

private def liftChildVert1 {T₀ T₁ T₂ : StackTree} : StackVert T₁ → StackVert (.node T₀ T₁ T₂)
  | Sum.inl 0 => Sum.inl 1
  | Sum.inl 1 => Sum.inl 2
  | Sum.inl 2 => Sum.inr .root
  | Sum.inr y => Sum.inr (.child1 y)

private def liftChildVert2 {T₀ T₁ T₂ : StackTree} : StackVert T₂ → StackVert (.node T₀ T₁ T₂)
  | Sum.inl 0 => Sum.inl 2
  | Sum.inl 1 => Sum.inl 0
  | Sum.inl 2 => Sum.inr .root
  | Sum.inr y => Sum.inr (.child2 y)

private lemma parentTri_child0_mem {T₀ T₁ T₂ : StackTree} (y : StackNode T₀) {u : StackVert T₀}
    (hu : memTriple u (parentTri T₀ y)) :
    memTriple (liftChildVert0 (T₁ := T₁) (T₂ := T₂) u)
      (parentTri (.node T₀ T₁ T₂) (.child0 y)) := by
  have hm := faceVertsAt_map (liftChildVert0 (T₀ := T₀) (T₁ := T₁) (T₂ := T₂))
    Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (nodePos y)
  have heq : faceVerts (.node T₀ T₁ T₂) (.go0 (nodePos y)) =
      faceVertsAt (liftChildVert0 ∘ Sum.inr) (liftChildVert0 (Sum.inl 0))
        (liftChildVert0 (Sum.inl 1)) (liftChildVert0 (Sum.inl 2)) (nodePos y) := rfl
  change memTriple _ (faceVerts (.node T₀ T₁ T₂) (.go0 (nodePos y)))
  rw [heq, hm]
  rcases hu with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma parentTri_child1_mem {T₀ T₁ T₂ : StackTree} (y : StackNode T₁) {u : StackVert T₁}
    (hu : memTriple u (parentTri T₁ y)) :
    memTriple (liftChildVert1 (T₀ := T₀) (T₂ := T₂) u)
      (parentTri (.node T₀ T₁ T₂) (.child1 y)) := by
  have hm := faceVertsAt_map (liftChildVert1 (T₀ := T₀) (T₁ := T₁) (T₂ := T₂))
    Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (nodePos y)
  have heq : faceVerts (.node T₀ T₁ T₂) (.go1 (nodePos y)) =
      faceVertsAt (liftChildVert1 ∘ Sum.inr) (liftChildVert1 (Sum.inl 0))
        (liftChildVert1 (Sum.inl 1)) (liftChildVert1 (Sum.inl 2)) (nodePos y) := rfl
  change memTriple _ (faceVerts (.node T₀ T₁ T₂) (.go1 (nodePos y)))
  rw [heq, hm]
  rcases hu with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma parentTri_child2_mem {T₀ T₁ T₂ : StackTree} (y : StackNode T₂) {u : StackVert T₂}
    (hu : memTriple u (parentTri T₂ y)) :
    memTriple (liftChildVert2 (T₀ := T₀) (T₁ := T₁) u)
      (parentTri (.node T₀ T₁ T₂) (.child2 y)) := by
  have hm := faceVertsAt_map (liftChildVert2 (T₀ := T₀) (T₁ := T₁) (T₂ := T₂))
    Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (nodePos y)
  have heq : faceVerts (.node T₀ T₁ T₂) (.go2 (nodePos y)) =
      faceVertsAt (liftChildVert2 ∘ Sum.inr) (liftChildVert2 (Sum.inl 0))
        (liftChildVert2 (Sum.inl 1)) (liftChildVert2 (Sum.inl 2)) (nodePos y) := rfl
  change memTriple _ (faceVerts (.node T₀ T₁ T₂) (.go2 (nodePos y)))
  rw [heq, hm]
  rcases hu with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Indexed wrapper pairing an `Option (RegionState hBFS)` with its `SubtreeDecomp` (or `.leaf`),
eliminating all `Eq.rec` transports when merging the three child subtrees of a `TripodStepResult`.
-/
private inductive ChildDecomp {V : Type u} [DecidableEq V] {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} : Option (RegionState hBFS) → Type (u + 1)
  | none : ChildDecomp Option.none
  | some {R_c : RegionState hBFS} (D_c : SubtreeDecomp R_c) : ChildDecomp (Option.some R_c)

private def ChildDecomp.tree {V : Type u} [DecidableEq V] {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} : ∀ {o : Option (RegionState hBFS)}, ChildDecomp o → StackTree
  | Option.none, .none => .leaf
  | Option.some _, .some D => D.T

private def ChildDecomp.mem {V : Type u} [DecidableEq V] {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} : ∀ {o : Option (RegionState hBFS)}, ChildDecomp o → V → Prop
  | Option.none, .none, _ => False
  | Option.some R_c, .some _, v => v ∈ R_c.E.innerVerts

private def ChildDecomp.part {V : Type u} [DecidableEq V] {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} :
    ∀ {o : Option (RegionState hBFS)} (c : ChildDecomp o) (v : V), c.mem v → StackNode c.tree
  | Option.none, .none, _, h => h.elim
  | Option.some _, .some D, v, hv => D.part v hv

private def ChildDecomp.branch {V : Type u} [DecidableEq V] {H T_bfs : SimpleGraph V} {root : V}
    {hBFS : H.IsBFSTree T_bfs root} :
    ∀ {o : Option (RegionState hBFS)} (c : ChildDecomp o) (v : V), c.mem v → Fin 3
  | Option.none, .none, _, h => h.elim
  | Option.some _, .some D, v, hv => D.branch v hv

/-- Merge three `ChildDecomp`s for `res.child 0, 1, 2` into a `SubtreeDecomp R`. -/
private noncomputable def mergeSubtreeDecomp {V : Type u} [DecidableEq V]
    {H T_bfs : SimpleGraph V} {root : V} {hBFS : H.IsBFSTree T_bfs root} {R : RegionState hBFS}
    (res : TripodStepResult R) (o0 o1 o2 : Option (RegionState hBFS))
    (ho0 : res.child 0 = o0) (ho1 : res.child 1 = o1) (ho2 : res.child 2 = o2)
    (c0 : ChildDecomp o0) (c1 : ChildDecomp o1) (c2 : ChildDecomp o2) : SubtreeDecomp R := by
  classical
  let part' : ∀ v, v ∈ R.E.innerVerts → StackNode (.node c0.tree c1.tree c2.tree) := fun v _ ↦
    if _ : v ∈ res.paths 0 ∨ v ∈ res.paths 1 ∨ v ∈ res.paths 2 then .root
    else if h0 : c0.mem v then .child0 (c0.part v h0)
    else if h1 : c1.mem v then .child1 (c1.part v h1)
    else if h2 : c2.mem v then .child2 (c2.part v h2)
    else .root
  let branch' : ∀ v, v ∈ R.E.innerVerts → Fin 3 := fun v _ ↦
    if _ : v ∈ res.paths 0 then 0
    else if _ : v ∈ res.paths 1 then 1
    else if _ : v ∈ res.paths 2 then 2
    else if h0 : c0.mem v then c0.branch v h0
    else if h1 : c1.mem v then c1.branch v h1
    else if h2 : c2.mem v then c2.branch v h2
    else 0
  have hmem_of_c0 : ∀ {v}, c0.mem v → ∃ R0, res.child 0 = some R0 ∧ v ∈ R0.E.innerVerts := by
    intro v hv; cases c0 with | none => exact hv.elim | some D0 => exact ⟨_, ho0, hv⟩
  have hmem_of_c1 : ∀ {v}, c1.mem v → ∃ R1, res.child 1 = some R1 ∧ v ∈ R1.E.innerVerts := by
    intro v hv; cases c1 with | none => exact hv.elim | some D1 => exact ⟨_, ho1, hv⟩
  have hmem_of_c2 : ∀ {v}, c2.mem v → ∃ R2, res.child 2 = some R2 ∧ v ∈ R2.E.innerVerts := by
    intro v hv; cases c2 with | none => exact hv.elim | some D2 => exact ⟨_, ho2, hv⟩
  have hc0_disj_p : ∀ {v t}, c0.mem v → v ∉ res.paths t := fun hv ↦ by
    obtain ⟨R0, hc, hv0⟩ := hmem_of_c0 hv; exact res.child_inner_disj_paths 0 _ R0 hc _ hv0
  have hc1_disj_p : ∀ {v t}, c1.mem v → v ∉ res.paths t := fun hv ↦ by
    obtain ⟨R1, hc, hv1⟩ := hmem_of_c1 hv; exact res.child_inner_disj_paths 1 _ R1 hc _ hv1
  have hc2_disj_p : ∀ {v t}, c2.mem v → v ∉ res.paths t := fun hv ↦ by
    obtain ⟨R2, hc, hv2⟩ := hmem_of_c2 hv; exact res.child_inner_disj_paths 2 _ R2 hc _ hv2
  have hc01 : ∀ {v}, c0.mem v → ¬ c1.mem v := fun h0 h1 ↦ by
    obtain ⟨R0, hc0, hv0⟩ := hmem_of_c0 h0; obtain ⟨R1, hc1, hv1⟩ := hmem_of_c1 h1
    exact Set.disjoint_left.mp (res.child_inner_disj_child 0 1 R0 R1 (by decide) hc0 hc1) hv0 hv1
  have hc02 : ∀ {v}, c0.mem v → ¬ c2.mem v := fun h0 h2 ↦ by
    obtain ⟨R0, hc0, hv0⟩ := hmem_of_c0 h0; obtain ⟨R2, hc2, hv2⟩ := hmem_of_c2 h2
    exact Set.disjoint_left.mp (res.child_inner_disj_child 0 2 R0 R2 (by decide) hc0 hc2) hv0 hv2
  have hc12 : ∀ {v}, c1.mem v → ¬ c2.mem v := fun h1 h2 ↦ by
    obtain ⟨R1, hc1, hv1⟩ := hmem_of_c1 h1; obtain ⟨R2, hc2, hv2⟩ := hmem_of_c2 h2
    exact Set.disjoint_left.mp (res.child_inner_disj_child 1 2 R1 R2 (by decide) hc1 hc2) hv1 hv2
  have hpart_root : ∀ {v} (hv : v ∈ R.E.innerVerts) (s : Fin 3),
      v ∈ res.paths s → part' v hv = .root ∧ branch' v hv = s := fun {v} hv s hvs ↦ by
    have hor : v ∈ res.paths 0 ∨ v ∈ res.paths 1 ∨ v ∈ res.paths 2 := by
      fin_cases s
      · exact Or.inl hvs
      · exact Or.inr (Or.inl hvs)
      · exact Or.inr (Or.inr hvs)
    refine ⟨by simp only [part', hor, ↓reduceDIte], ?_⟩
    fin_cases s
    · change v ∈ res.paths 0 at hvs
      simp only [branch', hvs, ↓reduceDIte]; rfl
    · change v ∈ res.paths 1 at hvs
      have h0 : v ∉ res.paths 0 := fun h ↦ res.paths_disjoint 1 0 (by decide) v hvs h
      simp only [branch', h0, hvs, ↓reduceDIte]; rfl
    · change v ∈ res.paths 2 at hvs
      have h0 : v ∉ res.paths 0 := fun h ↦ res.paths_disjoint 2 0 (by decide) v hvs h
      have h1 : v ∉ res.paths 1 := fun h ↦ res.paths_disjoint 2 1 (by decide) v hvs h
      simp only [branch', h0, h1, hvs, ↓reduceDIte]; rfl
  have hpart_c0 : ∀ {v} (hv : v ∈ R.E.innerVerts) (h0 : c0.mem v),
      part' v hv = .child0 (c0.part v h0) ∧ branch' v hv = c0.branch v h0 := fun {v} hv h0 ↦ by
    have hor : ¬ (v ∈ res.paths 0 ∨ v ∈ res.paths 1 ∨ v ∈ res.paths 2) := by
      rintro (h | h | h) <;> exact hc0_disj_p h0 h
    refine ⟨by simp only [part', hor, h0, ↓reduceDIte], ?_⟩
    simp only [branch', hc0_disj_p h0 (t := 0), hc0_disj_p h0 (t := 1), hc0_disj_p h0 (t := 2),
      h0, ↓reduceDIte]
  have hpart_c1 : ∀ {v} (hv : v ∈ R.E.innerVerts) (h1 : c1.mem v),
      part' v hv = .child1 (c1.part v h1) ∧ branch' v hv = c1.branch v h1 := fun {v} hv h1 ↦ by
    have hor : ¬ (v ∈ res.paths 0 ∨ v ∈ res.paths 1 ∨ v ∈ res.paths 2) := by
      rintro (h | h | h) <;> exact hc1_disj_p h1 h
    have hn0 : ¬ c0.mem v := fun h0 ↦ hc01 h0 h1
    refine ⟨by simp only [part', hor, hn0, h1, ↓reduceDIte], ?_⟩
    simp only [branch', hc1_disj_p h1 (t := 0), hc1_disj_p h1 (t := 1), hc1_disj_p h1 (t := 2),
      hn0, h1, ↓reduceDIte]
  have hpart_c2 : ∀ {v} (hv : v ∈ R.E.innerVerts) (h2 : c2.mem v),
      part' v hv = .child2 (c2.part v h2) ∧ branch' v hv = c2.branch v h2 := fun {v} hv h2 ↦ by
    have hor : ¬ (v ∈ res.paths 0 ∨ v ∈ res.paths 1 ∨ v ∈ res.paths 2) := by
      rintro (h | h | h) <;> exact hc2_disj_p h2 h
    have hn0 : ¬ c0.mem v := fun h0 ↦ hc02 h0 h2
    have hn1 : ¬ c1.mem v := fun h1 ↦ hc12 h1 h2
    refine ⟨by simp only [part', hor, hn0, hn1, h2, ↓reduceDIte], ?_⟩
    simp only [branch', hc2_disj_p h2 (t := 0), hc2_disj_p h2 (t := 1), hc2_disj_p h2 (t := 2),
      hn0, hn1, h2, ↓reduceDIte]
  have hclass : ∀ {v}, v ∈ R.E.innerVerts →
      (∃ s : Fin 3, v ∈ res.paths s) ∨ c0.mem v ∨ c1.mem v ∨ c2.mem v := fun {v} hv ↦ by
    rcases res.inner_cover v hv with hp | ⟨s, R_s, hcs, hvs⟩
    · exact Or.inl hp
    · fin_cases s
      · right; left; change res.child 0 = some R_s at hcs
        cases c0 with
        | none => rw [hcs] at ho0; cases ho0
        | some D0 => rw [hcs] at ho0; cases Option.some.inj ho0; exact hvs
      · right; right; left; change res.child 1 = some R_s at hcs
        cases c1 with
        | none => rw [hcs] at ho1; cases ho1
        | some D1 => rw [hcs] at ho1; cases Option.some.inj ho1; exact hvs
      · right; right; right; change res.child 2 = some R_s at hcs
        cases c2 with
        | none => rw [hcs] at ho2; cases ho2
        | some D2 => rw [hcs] at ho2; cases Option.some.inj ho2; exact hvs
  have hpart_eq_root : ∀ {v} (hv : v ∈ R.E.innerVerts),
      part' v hv = .root → ∃ s, v ∈ res.paths s := fun {v} hv heq ↦ by
    rcases hclass hv with hp | h0 | h1 | h2
    · exact hp
    · rw [(hpart_c0 hv h0).1] at heq; cases heq
    · rw [(hpart_c1 hv h1).1] at heq; cases heq
    · rw [(hpart_c2 hv h2).1] at heq; cases heq
  have hpart_eq_c0 : ∀ {v} (hv : v ∈ R.E.innerVerts) {y : StackNode c0.tree},
      part' v hv = .child0 y →
      ∃ h0 : c0.mem v, c0.part v h0 = y ∧ branch' v hv = c0.branch v h0 := fun {v} hv y heq ↦ by
    rcases hclass hv with ⟨s, hs⟩ | h0 | h1 | h2
    · rw [(hpart_root hv s hs).1] at heq; cases heq
    · have hc := hpart_c0 hv h0; rw [hc.1] at heq
      exact ⟨h0, StackNode.child0.inj heq, hc.2⟩
    · rw [(hpart_c1 hv h1).1] at heq; cases heq
    · rw [(hpart_c2 hv h2).1] at heq; cases heq
  have hpart_eq_c1 : ∀ {v} (hv : v ∈ R.E.innerVerts) {y : StackNode c1.tree},
      part' v hv = .child1 y →
      ∃ h1 : c1.mem v, c1.part v h1 = y ∧ branch' v hv = c1.branch v h1 := fun {v} hv y heq ↦ by
    rcases hclass hv with ⟨s, hs⟩ | h0 | h1 | h2
    · rw [(hpart_root hv s hs).1] at heq; cases heq
    · rw [(hpart_c0 hv h0).1] at heq; cases heq
    · have hc := hpart_c1 hv h1; rw [hc.1] at heq
      exact ⟨h1, StackNode.child1.inj heq, hc.2⟩
    · rw [(hpart_c2 hv h2).1] at heq; cases heq
  have hpart_eq_c2 : ∀ {v} (hv : v ∈ R.E.innerVerts) {y : StackNode c2.tree},
      part' v hv = .child2 y →
      ∃ h2 : c2.mem v, c2.part v h2 = y ∧ branch' v hv = c2.branch v h2 := fun {v} hv y heq ↦ by
    rcases hclass hv with ⟨s, hs⟩ | h0 | h1 | h2
    · rw [(hpart_root hv s hs).1] at heq; cases heq
    · rw [(hpart_c0 hv h0).1] at heq; cases heq
    · rw [(hpart_c1 hv h1).1] at heq; cases heq
    · have hc := hpart_c2 hv h2; rw [hc.1] at heq
      exact ⟨h2, StackNode.child2.inj heq, hc.2⟩
  have hsub_go0 : ∀ {q0 : FacePos c0.tree} {v} (hv : v ∈ R.E.innerVerts),
      inSubFace (.go0 q0) (part' v hv) → ∃ h0 : c0.mem v, inSubFace q0 (c0.part v h0) := by
    intro q0 v hv hin
    cases hp : part' v hv with
    | root | child1 _ | child2 _ => rw [hp] at hin; exact hin.elim
    | child0 y =>
      rw [hp] at hin; obtain ⟨h0, rfl, _⟩ := hpart_eq_c0 hv hp; exact ⟨h0, hin⟩
  have hsub_go1 : ∀ {q1 : FacePos c1.tree} {v} (hv : v ∈ R.E.innerVerts),
      inSubFace (.go1 q1) (part' v hv) → ∃ h1 : c1.mem v, inSubFace q1 (c1.part v h1) := by
    intro q1 v hv hin
    cases hp : part' v hv with
    | root | child0 _ | child2 _ => rw [hp] at hin; exact hin.elim
    | child1 y =>
      rw [hp] at hin; obtain ⟨h1, rfl, _⟩ := hpart_eq_c1 hv hp; exact ⟨h1, hin⟩
  have hsub_go2 : ∀ {q2 : FacePos c2.tree} {v} (hv : v ∈ R.E.innerVerts),
      inSubFace (.go2 q2) (part' v hv) → ∃ h2 : c2.mem v, inSubFace q2 (c2.part v h2) := by
    intro q2 v hv hin
    cases hp : part' v hv with
    | root | child0 _ | child1 _ => rw [hp] at hin; exact hin.elim
    | child2 y =>
      rw [hp] at hin; obtain ⟨h2, rfl, _⟩ := hpart_eq_c2 hv hp; exact ⟨h2, hin⟩
  have hU_disj : ∀ s t : Fin 3, s ≠ t → ∀ w ∈ R.U s, w ∉ R.U t := fun s t hst w hs ht ↦ by
    have hnd := R.outer_nodup
    have h01 := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
    have h02 : ∀ a ∈ R.U 0, ∀ b ∈ R.U 2, a ≠ b := fun a ha b hb ↦
      (List.nodup_append.mp hnd).2.2 a (List.mem_append_left _ ha) b hb
    have h12 : ∀ a ∈ R.U 1, ∀ b ∈ R.U 2, a ≠ b := fun a ha b hb ↦
      (List.nodup_append.mp hnd).2.2 a (List.mem_append_right _ ha) b hb
    fin_cases s <;> fin_cases t
    · exact hst rfl
    · exact h01 w hs w ht rfl
    · exact h02 w hs w ht rfl
    · exact h01 w ht w hs rfl
    · exact hst rfl
    · exact h12 w hs w ht rfl
    · exact h02 w ht w hs rfl
    · exact h12 w ht w hs rfl
    · exact hst rfl
  have hU_nodup : ∀ s : Fin 3, (R.U s).Nodup := fun s ↦ by
    have hnd := R.outer_nodup
    fin_cases s
    · exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
    · exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
    · exact (List.nodup_append.mp hnd).2.1
  have hmem_outer : ∀ (a : Fin 3) {w : V}, w ∈ R.U a → w ∈ R.U 0 ++ R.U 1 ++ R.U 2 := by
    intro a w hw; fin_cases a <;> simp only [List.mem_append] <;> tauto
  have hchild_adj_U : ∀ (s : Fin 3) {R_s : RegionState hBFS}, res.child s = some R_s →
      ∀ {v w : V}, v ∈ R_s.E.innerVerts → H.Adj v w →
        (∀ slot : Fin 3, w ∈ R.U slot →
          (slot = s ∧ w ∈ R_s.U 0) ∨ (slot = s + 1 ∧ w ∈ R_s.U 1)) ∧
        ((∃ t, w ∈ res.paths t) → w ∈ R_s.U 2) := by
    intro s R_s hcs v w hvs hvw
    have hU0 := res.child_U0 s R_s hcs
    have hU1 := res.child_U1 s R_s hcs
    have hU2 := res.child_U2 s R_s hcs
    have hmem_or := R_s.adj_mem_inner_or_outer hvs hvw
    have hsub_in := res.child_inner_sub s R_s hcs
    constructor
    · intro slot hw
      have hw_out : w ∈ R.U 0 ++ R.U 1 ++ R.U 2 := hmem_outer slot hw
      have hw_nin : w ∉ R_s.E.innerVerts := fun h ↦ R.not_mem_inner_of_mem_outer hw_out (hsub_in h)
      rcases hmem_or with hin | hout
      · exact (hw_nin hin).elim
      · simp only [List.mem_append] at hout
        rcases hout with (h0 | h1) | h2
        · rw [hU0] at h0
          have hs_m : w ∈ R.U s := List.mem_of_mem_drop h0
          have heq : slot = s := by by_contra hne; exact hU_disj slot s hne w hw hs_m
          exact Or.inl ⟨heq, hU0 ▸ h0⟩
        · rw [hU1] at h1
          have hs1_m : w ∈ R.U (s + 1) := List.mem_of_mem_take h1
          have heq : slot = s + 1 := by by_contra hne; exact hU_disj slot (s + 1) hne w hw hs1_m
          exact Or.inr ⟨heq, hU1 ▸ h1⟩
        · rw [hU2, List.mem_append, List.mem_reverse] at h2
          have hwin : w ∈ R.E.innerVerts := by rcases h2 with h | h <;> exact res.paths_sub_in _ _ h
          exact (R.not_mem_inner_of_mem_outer hw_out hwin).elim
    · rintro ⟨t, hwt⟩
      have hwin : w ∈ R.E.innerVerts := res.paths_sub_in t w hwt
      have hw_nin : w ∉ R_s.E.innerVerts := fun h ↦ res.child_inner_disj_paths s t R_s hcs w h hwt
      rcases hmem_or with hin | hout
      · exact (hw_nin hin).elim
      · simp only [List.mem_append] at hout
        rcases hout with (h0 | h1) | h2
        · rw [hU0] at h0
          exact (R.not_mem_inner_of_mem_outer (hmem_outer s (List.mem_of_mem_drop h0)) hwin).elim
        · rw [hU1] at h1
          exact (R.not_mem_inner_of_mem_outer
            (hmem_outer (s + 1) (List.mem_of_mem_take h1)) hwin).elim
        · exact h2
  have hno_cross : ∀ {u v : V} (s t : Fin 3) {Rs Rt : RegionState hBFS},
      s ≠ t → res.child s = some Rs → res.child t = some Rt →
      u ∈ Rs.E.innerVerts → v ∈ Rt.E.innerVerts → ¬ H.Adj u v := by
    intro u v s t Rs Rt hst hcs hct hus hvt huv
    have hv : v ∈ R.E.innerVerts := res.child_inner_sub t Rt hct hvt
    rcases Rs.adj_mem_inner_or_outer hus huv with hin | hout
    · exact Set.disjoint_left.mp (res.child_inner_disj_child s t Rs Rt hst hcs hct) hin hvt
    · simp only [List.mem_append] at hout
      rcases hout with (h0 | h1) | h2
      · rw [res.child_U0 s Rs hcs] at h0
        exact R.not_mem_inner_of_mem_outer (hmem_outer s (List.mem_of_mem_drop h0)) hv
      · rw [res.child_U1 s Rs hcs] at h1
        exact R.not_mem_inner_of_mem_outer (hmem_outer (s + 1) (List.mem_of_mem_take h1)) hv
      · rw [res.child_U2 s Rs hcs, List.mem_append, List.mem_reverse] at h2
        rcases h2 with h | h <;> exact res.child_inner_disj_paths t _ Rt hct v hvt h
  exact
    { T := .node c0.tree c1.tree c2.tree
      part := part'
      branch := branch'
      dist_inj := fun {u v} hu hv hpeq hbeq hdeq ↦ by
        cases hp : part' u hu with
        | root =>
          obtain ⟨su, hsu⟩ := hpart_eq_root hu hp
          obtain ⟨sv, hsv⟩ := hpart_eq_root hv (hpeq.symm.trans hp)
          rw [(hpart_root hu su hsu).2, (hpart_root hv sv hsv).2] at hbeq; subst hbeq
          exact res.paths_dist_inj su hsu hsv hdeq
        | child0 y =>
          obtain ⟨hu0, hpu, hbu⟩ := hpart_eq_c0 hu hp
          obtain ⟨hv0, hpv, hbv⟩ := hpart_eq_c0 hv (hpeq.symm.trans hp)
          cases c0 with
          | none => exact hu0.elim
          | some D0 =>
            exact D0.dist_inj hu0 hv0 (hpu.trans hpv.symm) (hbu.symm.trans (hbeq.trans hbv)) hdeq
        | child1 y =>
          obtain ⟨hu1, hpu, hbu⟩ := hpart_eq_c1 hu hp
          obtain ⟨hv1, hpv, hbv⟩ := hpart_eq_c1 hv (hpeq.symm.trans hp)
          cases c1 with
          | none => exact hu1.elim
          | some D1 =>
            exact D1.dist_inj hu1 hv1 (hpu.trans hpv.symm) (hbu.symm.trans (hbeq.trans hbv)) hdeq
        | child2 y =>
          obtain ⟨hu2, hpu, hbu⟩ := hpart_eq_c2 hu hp
          obtain ⟨hv2, hpv, hbv⟩ := hpart_eq_c2 hv (hpeq.symm.trans hp)
          cases c2 with
          | none => exact hu2.elim
          | some D2 =>
            exact D2.dist_inj hu2 hv2 (hpu.trans hpv.symm) (hbu.symm.trans (hbeq.trans hbv)) hdeq
      no_crossing := fun x s t hst {u_s v_s u_t v_t} hus hvs hut hvt hpus hbus hpvs hbvs
          hput hbut hpvt hbvt hd1 hd2 hd3 ↦ by
        cases x with
        | root =>
          obtain ⟨s1, hs1⟩ := hpart_eq_root hus hpus
          obtain ⟨s2, hs2⟩ := hpart_eq_root hvs hpvs
          obtain ⟨t1, ht1⟩ := hpart_eq_root hut hput
          obtain ⟨t2, ht2⟩ := hpart_eq_root hvt hpvt
          rw [(hpart_root hus s1 hs1).2] at hbus; rw [hbus] at hs1
          rw [(hpart_root hvs s2 hs2).2] at hbvs; rw [hbvs] at hs2
          rw [(hpart_root hut t1 ht1).2] at hbut; rw [hbut] at ht1
          rw [(hpart_root hvt t2 ht2).2] at hbvt; rw [hbvt] at ht2
          exact res.no_crossing s t hst hs1 hs2 ht1 ht2 hd1 hd2 hd3
        | child0 y =>
          obtain ⟨h1, hp1, hb1⟩ := hpart_eq_c0 hus hpus
          obtain ⟨h2, hp2, hb2⟩ := hpart_eq_c0 hvs hpvs
          obtain ⟨h3, hp3, hb3⟩ := hpart_eq_c0 hut hput
          obtain ⟨h4, hp4, hb4⟩ := hpart_eq_c0 hvt hpvt
          cases c0 with
          | none => exact h1.elim
          | some D0 =>
            exact D0.no_crossing y s t hst h1 h2 h3 h4 hp1 (hb1.symm.trans hbus) hp2
              (hb2.symm.trans hbvs) hp3 (hb3.symm.trans hbut) hp4 (hb4.symm.trans hbvt) hd1 hd2 hd3
        | child1 y =>
          obtain ⟨h1, hp1, hb1⟩ := hpart_eq_c1 hus hpus
          obtain ⟨h2, hp2, hb2⟩ := hpart_eq_c1 hvs hpvs
          obtain ⟨h3, hp3, hb3⟩ := hpart_eq_c1 hut hput
          obtain ⟨h4, hp4, hb4⟩ := hpart_eq_c1 hvt hpvt
          cases c1 with
          | none => exact h1.elim
          | some D1 =>
            exact D1.no_crossing y s t hst h1 h2 h3 h4 hp1 (hb1.symm.trans hbus) hp2
              (hb2.symm.trans hbvs) hp3 (hb3.symm.trans hbut) hp4 (hb4.symm.trans hbvt) hd1 hd2 hd3
        | child2 y =>
          obtain ⟨h1, hp1, hb1⟩ := hpart_eq_c2 hus hpus
          obtain ⟨h2, hp2, hb2⟩ := hpart_eq_c2 hvs hpvs
          obtain ⟨h3, hp3, hb3⟩ := hpart_eq_c2 hut hput
          obtain ⟨h4, hp4, hb4⟩ := hpart_eq_c2 hvt hpvt
          cases c2 with
          | none => exact h1.elim
          | some D2 =>
            exact D2.no_crossing y s t hst h1 h2 h3 h4 hp1 (hb1.symm.trans hbus) hp2
              (hb2.symm.trans hbvs) hp3 (hb3.symm.trans hbut) hp4 (hb4.symm.trans hbvt) hd1 hd2 hd3
      adj_inner := fun {u v} hu hv huv ↦ by
        rcases hclass hu with ⟨su, hsu⟩ | hu0 | hu1 | hu2 <;>
          rcases hclass hv with ⟨sv, hsv⟩ | hv0 | hv1 | hv2
        · rw [(hpart_root hu su hsu).1, (hpart_root hv sv hsv).1]; exact Or.inl rfl
        · rw [(hpart_root hu su hsu).1, (hpart_c0 hv hv0).1]
          cases c0 with
          | none => exact hv0.elim
          | some D0 =>
            have hu_U2 := (hchild_adj_U 0 ho0 hv0 huv.symm).2 ⟨su, hsu⟩
            exact Or.inr (Or.inl (parentTri_child0_mem (T₁ := c1.tree) (T₂ := c2.tree)
              (D0.part v hv0) (D0.adj_outer hv0 2 hu_U2 huv.symm)))
        · rw [(hpart_root hu su hsu).1, (hpart_c1 hv hv1).1]
          cases c1 with
          | none => exact hv1.elim
          | some D1 =>
            have hu_U2 := (hchild_adj_U 1 ho1 hv1 huv.symm).2 ⟨su, hsu⟩
            exact Or.inr (Or.inl (parentTri_child1_mem (T₀ := c0.tree) (T₂ := c2.tree)
              (D1.part v hv1) (D1.adj_outer hv1 2 hu_U2 huv.symm)))
        · rw [(hpart_root hu su hsu).1, (hpart_c2 hv hv2).1]
          cases c2 with
          | none => exact hv2.elim
          | some D2 =>
            have hu_U2 := (hchild_adj_U 2 ho2 hv2 huv.symm).2 ⟨su, hsu⟩
            exact Or.inr (Or.inl (parentTri_child2_mem (T₀ := c0.tree) (T₁ := c1.tree)
              (D2.part v hv2) (D2.adj_outer hv2 2 hu_U2 huv.symm)))
        · rw [(hpart_c0 hu hu0).1, (hpart_root hv sv hsv).1]
          cases c0 with
          | none => exact hu0.elim
          | some D0 =>
            have hv_U2 := (hchild_adj_U 0 ho0 hu0 huv).2 ⟨sv, hsv⟩
            exact Or.inr (Or.inr (parentTri_child0_mem (T₁ := c1.tree) (T₂ := c2.tree)
              (D0.part u hu0) (D0.adj_outer hu0 2 hv_U2 huv)))
        · rw [(hpart_c0 hu hu0).1, (hpart_c0 hv hv0).1]
          cases c0 with
          | none => exact hu0.elim
          | some D0 =>
            rcases D0.adj_inner hu0 hv0 huv with heq | (h | h)
            · exact Or.inl (congrArg StackNode.child0 heq)
            · exact Or.inr (Or.inl (parentTri_child0_mem (T₁ := c1.tree) (T₂ := c2.tree) _ h))
            · exact Or.inr (Or.inr (parentTri_child0_mem (T₁ := c1.tree) (T₂ := c2.tree) _ h))
        · obtain ⟨R0, hc0, h0⟩ := hmem_of_c0 hu0; obtain ⟨R1, hc1, h1⟩ := hmem_of_c1 hv1
          exact (hno_cross 0 1 (by decide) hc0 hc1 h0 h1 huv).elim
        · obtain ⟨R0, hc0, h0⟩ := hmem_of_c0 hu0; obtain ⟨R2, hc2, h2⟩ := hmem_of_c2 hv2
          exact (hno_cross 0 2 (by decide) hc0 hc2 h0 h2 huv).elim
        · rw [(hpart_c1 hu hu1).1, (hpart_root hv sv hsv).1]
          cases c1 with
          | none => exact hu1.elim
          | some D1 =>
            have hv_U2 := (hchild_adj_U 1 ho1 hu1 huv).2 ⟨sv, hsv⟩
            exact Or.inr (Or.inr (parentTri_child1_mem (T₀ := c0.tree) (T₂ := c2.tree)
              (D1.part u hu1) (D1.adj_outer hu1 2 hv_U2 huv)))
        · obtain ⟨R1, hc1, h1⟩ := hmem_of_c1 hu1; obtain ⟨R0, hc0, h0⟩ := hmem_of_c0 hv0
          exact (hno_cross 1 0 (by decide) hc1 hc0 h1 h0 huv).elim
        · rw [(hpart_c1 hu hu1).1, (hpart_c1 hv hv1).1]
          cases c1 with
          | none => exact hu1.elim
          | some D1 =>
            rcases D1.adj_inner hu1 hv1 huv with heq | (h | h)
            · exact Or.inl (congrArg StackNode.child1 heq)
            · exact Or.inr (Or.inl (parentTri_child1_mem (T₀ := c0.tree) (T₂ := c2.tree) _ h))
            · exact Or.inr (Or.inr (parentTri_child1_mem (T₀ := c0.tree) (T₂ := c2.tree) _ h))
        · obtain ⟨R1, hc1, h1⟩ := hmem_of_c1 hu1; obtain ⟨R2, hc2, h2⟩ := hmem_of_c2 hv2
          exact (hno_cross 1 2 (by decide) hc1 hc2 h1 h2 huv).elim
        · rw [(hpart_c2 hu hu2).1, (hpart_root hv sv hsv).1]
          cases c2 with
          | none => exact hu2.elim
          | some D2 =>
            have hv_U2 := (hchild_adj_U 2 ho2 hu2 huv).2 ⟨sv, hsv⟩
            exact Or.inr (Or.inr (parentTri_child2_mem (T₀ := c0.tree) (T₁ := c1.tree)
              (D2.part u hu2) (D2.adj_outer hu2 2 hv_U2 huv)))
        · obtain ⟨R2, hc2, h2⟩ := hmem_of_c2 hu2; obtain ⟨R0, hc0, h0⟩ := hmem_of_c0 hv0
          exact (hno_cross 2 0 (by decide) hc2 hc0 h2 h0 huv).elim
        · obtain ⟨R2, hc2, h2⟩ := hmem_of_c2 hu2; obtain ⟨R1, hc1, h1⟩ := hmem_of_c1 hv1
          exact (hno_cross 2 1 (by decide) hc2 hc1 h2 h1 huv).elim
        · rw [(hpart_c2 hu hu2).1, (hpart_c2 hv hv2).1]
          cases c2 with
          | none => exact hu2.elim
          | some D2 =>
            rcases D2.adj_inner hu2 hv2 huv with heq | (h | h)
            · exact Or.inl (congrArg StackNode.child2 heq)
            · exact Or.inr (Or.inl (parentTri_child2_mem (T₀ := c0.tree) (T₁ := c1.tree) _ h))
            · exact Or.inr (Or.inr (parentTri_child2_mem (T₀ := c0.tree) (T₁ := c1.tree) _ h))
      adj_outer := fun {v w} hv slot hw hvw ↦ by
        rcases hclass hv with ⟨sv, hsv⟩ | hv0 | hv1 | hv2
        · rw [(hpart_root hv sv hsv).1]
          fin_cases slot <;> simp [parentTri_root, memTriple_mk]
        · rw [(hpart_c0 hv hv0).1]
          cases c0 with
          | none => exact hv0.elim
          | some D0 =>
            rcases (hchild_adj_U 0 ho0 hv0 hvw).1 slot hw with ⟨rfl, hw0⟩ | ⟨rfl, hw1⟩
            · exact parentTri_child0_mem (T₁ := c1.tree) (T₂ := c2.tree) _
                (D0.adj_outer hv0 0 hw0 hvw)
            · exact parentTri_child0_mem (T₁ := c1.tree) (T₂ := c2.tree) _
                (D0.adj_outer hv0 1 hw1 hvw)
        · rw [(hpart_c1 hv hv1).1]
          cases c1 with
          | none => exact hv1.elim
          | some D1 =>
            rcases (hchild_adj_U 1 ho1 hv1 hvw).1 slot hw with ⟨rfl, hw0⟩ | ⟨rfl, hw1⟩
            · exact parentTri_child1_mem (T₀ := c0.tree) (T₂ := c2.tree) _
                (D1.adj_outer hv1 0 hw0 hvw)
            · exact parentTri_child1_mem (T₀ := c0.tree) (T₂ := c2.tree) _
                (D1.adj_outer hv1 1 hw1 hvw)
        · rw [(hpart_c2 hv hv2).1]
          cases c2 with
          | none => exact hv2.elim
          | some D2 =>
            rcases (hchild_adj_U 2 ho2 hv2 hvw).1 slot hw with ⟨rfl, hw0⟩ | ⟨rfl, hw1⟩
            · exact parentTri_child2_mem (T₀ := c0.tree) (T₁ := c1.tree) _
                (D2.adj_outer hv2 0 hw0 hvw)
            · exact parentTri_child2_mem (T₀ := c0.tree) (T₁ := c1.tree) _
                (D2.adj_outer hv2 1 hw1 hvw)
      outer_sector_some := fun slot q {v w} hv hin hw hvw ↦ by
        cases q with
        | here => simp [sectorBits_here]
        | go0 q0 =>
          obtain ⟨hv0, hin0⟩ := hsub_go0 hv hin
          cases c0 with
          | none => exact hv0.elim
          | some D0 =>
            rcases (hchild_adj_U 0 ho0 hv0 hvw).1 slot hw with ⟨rfl, hw0⟩ | ⟨rfl, hw1⟩
            · simp only [sectorBits_zero_go0, Option.isSome_map]
              exact D0.outer_sector_some 0 q0 hv0 hin0 hw0 hvw
            · change (sectorBits 1 q0.go0).isSome = true
              simp only [sectorBits_one_go0, Option.isSome_map]
              exact D0.outer_sector_some 1 q0 hv0 hin0 hw1 hvw
        | go1 q1 =>
          obtain ⟨hv1, hin1⟩ := hsub_go1 hv hin
          cases c1 with
          | none => exact hv1.elim
          | some D1 =>
            rcases (hchild_adj_U 1 ho1 hv1 hvw).1 slot hw with ⟨rfl, hw0⟩ | ⟨rfl, hw1⟩
            · simp only [sectorBits_one_go1, Option.isSome_map]
              exact D1.outer_sector_some 0 q1 hv1 hin1 hw0 hvw
            · change (sectorBits 2 q1.go1).isSome = true
              simp only [sectorBits_two_go1, Option.isSome_map]
              exact D1.outer_sector_some 1 q1 hv1 hin1 hw1 hvw
        | go2 q2 =>
          obtain ⟨hv2, hin2⟩ := hsub_go2 hv hin
          cases c2 with
          | none => exact hv2.elim
          | some D2 =>
            rcases (hchild_adj_U 2 ho2 hv2 hvw).1 slot hw with ⟨rfl, hw0⟩ | ⟨rfl, hw1⟩
            · simp only [sectorBits_two_go2, Option.isSome_map]
              exact D2.outer_sector_some 0 q2 hv2 hin2 hw0 hvw
            · change (sectorBits 0 q2.go2).isSome = true
              simp only [sectorBits_zero_go2, Option.isSome_map]
              exact D2.outer_sector_some 1 q2 hv2 hin2 hw1 hvw
      outer_idx_mono := fun slot {q₁ q₂ b₁ b₂} hs1 hs2 hdiv {v₁ v₂ w₁ w₂} hv₁ hv₂ hin1 hin2
          hw1 hw2 hadj1 hadj2 ↦ by
        have hcross : ∀ (k : ℕ), w₁ ∈ (R.U slot).drop k → w₂ ∈ (R.U slot).take (k + 1) →
            (R.U slot).idxOf w₂ ≤ (R.U slot).idxOf w₁ := fun k h1 h2 ↦ by
          have hd := idxOf_drop_of_nodup (hU_nodup slot) k h1
          have ht := (idxOf_take_of_nodup (k + 1) h2).2
          omega
        cases q₁ <;> cases q₂ <;>
          rcases (show slot = 0 ∨ slot = 1 ∨ slot = 2 by fin_cases slot <;> simp) with
            rfl | rfl | rfl
        all_goals simp only [sectorBits_here, sectorBits_zero_go0, sectorBits_zero_go1,
          sectorBits_zero_go2, sectorBits_one_go0, sectorBits_one_go1, sectorBits_one_go2,
          sectorBits_two_go0, sectorBits_two_go1, sectorBits_two_go2, Option.map_eq_some_iff,
          Option.some.injEq, reduceCtorEq] at hs1 hs2
        all_goals try (subst hs1; simp [bitsDivergeLt] at hdiv)
        all_goals try (subst hs2; simp [bitsDivergeLt] at hdiv)
        all_goals rcases hs1 with ⟨a₁, ha₁, rfl⟩; rcases hs2 with ⟨a₂, ha₂, rfl⟩
        all_goals simp only [bitsDivergeLt, reduceCtorEq, false_and] at hdiv
        · -- `slot = 0`, `go0`, `go0` (`drop` / `drop`)
          obtain ⟨hv10, hin10⟩ := hsub_go0 hv₁ hin1; obtain ⟨hv20, hin20⟩ := hsub_go0 hv₂ hin2
          cases c0 with
          | none => exact hv10.elim
          | @some R0 D0 =>
            have h1_U0 : w₁ ∈ R0.U 0 := by
              rcases (hchild_adj_U 0 ho0 hv10 hadj1).1 0 hw1 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h (by decide)
            have h2_U0 : w₂ ∈ R0.U 0 := by
              rcases (hchild_adj_U 0 ho0 hv20 hadj2).1 0 hw2 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h (by decide)
            have hle := D0.outer_idx_mono 0 ha₁ ha₂ hdiv.2 hv10 hv20 hin10 hin20 h1_U0 h2_U0 hadj1
              hadj2
            rw [res.child_U0 0 R0 ho0] at hle h1_U0 h2_U0
            change (R.U 0).idxOf w₂ ≤ (R.U 0).idxOf w₁
            rw [idxOf_drop_of_nodup (hU_nodup 0) _ h1_U0, idxOf_drop_of_nodup (hU_nodup 0) _ h2_U0]
            omega
        · -- `slot = 1`, `go0`, `go0` (`take` / `take`)
          obtain ⟨hv10, hin10⟩ := hsub_go0 hv₁ hin1; obtain ⟨hv20, hin20⟩ := hsub_go0 hv₂ hin2
          cases c0 with
          | none => exact hv10.elim
          | @some R0 D0 =>
            have h1_U1 : w₁ ∈ R0.U 1 := by
              rcases (hchild_adj_U 0 ho0 hv10 hadj1).1 1 hw1 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h (by decide)
              · exact h
            have h2_U1 : w₂ ∈ R0.U 1 := by
              rcases (hchild_adj_U 0 ho0 hv20 hadj2).1 1 hw2 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h (by decide)
              · exact h
            have hle := D0.outer_idx_mono 1 ha₁ ha₂ hdiv.2 hv10 hv20 hin10 hin20 h1_U1 h2_U1 hadj1
              hadj2
            rw [res.child_U1 0 R0 ho0] at hle h1_U1 h2_U1
            change (R.U (0 + 1)).idxOf w₂ ≤ (R.U (0 + 1)).idxOf w₁
            rw [(idxOf_take_of_nodup _ h1_U1).1, (idxOf_take_of_nodup _ h2_U1).1]; exact hle
        · -- `slot = 0`, `go0` (`drop`) vs `go2` (`take`)
          obtain ⟨hv10, _⟩ := hsub_go0 hv₁ hin1; obtain ⟨hv22, _⟩ := hsub_go2 hv₂ hin2
          obtain ⟨R0, hc0, h10⟩ := hmem_of_c0 hv10; obtain ⟨R2, hc2, h22⟩ := hmem_of_c2 hv22
          have h1_U0 : w₁ ∈ (R.U 0).drop (res.splitIdx 0) := by
            rw [← res.child_U0 0 R0 hc0]
            rcases (hchild_adj_U 0 hc0 h10 hadj1).1 0 hw1 with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h (by decide)
          have h2_U1 : w₂ ∈ (R.U 0).take (res.splitIdx 0 + 1) := by
            have hU1 := res.child_U1 2 R2 hc2; simp only [show (2 : Fin 3) + 1 = 0 by decide] at hU1
            rw [← hU1]
            rcases (hchild_adj_U 2 hc2 h22 hadj2).1 0 hw2 with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h (by decide)
            · exact h
          exact hcross (res.splitIdx 0) h1_U0 h2_U1
        · -- `slot = 1`, `go1` (`drop`) vs `go0` (`take`)
          obtain ⟨hv11, _⟩ := hsub_go1 hv₁ hin1; obtain ⟨hv20, _⟩ := hsub_go0 hv₂ hin2
          obtain ⟨R1, hc1, h11⟩ := hmem_of_c1 hv11; obtain ⟨R0, hc0, h20⟩ := hmem_of_c0 hv20
          have h1_U0 : w₁ ∈ (R.U 1).drop (res.splitIdx 1) := by
            rw [← res.child_U0 1 R1 hc1]
            rcases (hchild_adj_U 1 hc1 h11 hadj1).1 1 hw1 with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h (by decide)
          have h2_U1 : w₂ ∈ (R.U 1).take (res.splitIdx 1 + 1) := by
            have hU1 := res.child_U1 0 R0 hc0; simp only [show (0 : Fin 3) + 1 = 1 by decide] at hU1
            rw [← hU1]
            rcases (hchild_adj_U 0 hc0 h20 hadj2).1 1 hw2 with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h (by decide)
            · exact h
          exact hcross (res.splitIdx 1) h1_U0 h2_U1
        · -- `slot = 1`, `go1`, `go1` (`drop` / `drop`)
          obtain ⟨hv11, hin11⟩ := hsub_go1 hv₁ hin1; obtain ⟨hv21, hin21⟩ := hsub_go1 hv₂ hin2
          cases c1 with
          | none => exact hv11.elim
          | @some R1 D1 =>
            have h1_U0 : w₁ ∈ R1.U 0 := by
              rcases (hchild_adj_U 1 ho1 hv11 hadj1).1 1 hw1 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h (by decide)
            have h2_U0 : w₂ ∈ R1.U 0 := by
              rcases (hchild_adj_U 1 ho1 hv21 hadj2).1 1 hw2 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h (by decide)
            have hle := D1.outer_idx_mono 0 ha₁ ha₂ hdiv.2 hv11 hv21 hin11 hin21 h1_U0 h2_U0 hadj1
              hadj2
            rw [res.child_U0 1 R1 ho1] at hle h1_U0 h2_U0
            change (R.U 1).idxOf w₂ ≤ (R.U 1).idxOf w₁
            rw [idxOf_drop_of_nodup (hU_nodup 1) _ h1_U0, idxOf_drop_of_nodup (hU_nodup 1) _ h2_U0]
            omega
        · -- `slot = 2`, `go1`, `go1` (`take` / `take`)
          obtain ⟨hv11, hin11⟩ := hsub_go1 hv₁ hin1; obtain ⟨hv21, hin21⟩ := hsub_go1 hv₂ hin2
          cases c1 with
          | none => exact hv11.elim
          | @some R1 D1 =>
            have h1_U1 : w₁ ∈ R1.U 1 := by
              rcases (hchild_adj_U 1 ho1 hv11 hadj1).1 2 hw1 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h (by decide)
              · exact h
            have h2_U1 : w₂ ∈ R1.U 1 := by
              rcases (hchild_adj_U 1 ho1 hv21 hadj2).1 2 hw2 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h (by decide)
              · exact h
            have hle := D1.outer_idx_mono 1 ha₁ ha₂ hdiv.2 hv11 hv21 hin11 hin21 h1_U1 h2_U1 hadj1
              hadj2
            rw [res.child_U1 1 R1 ho1] at hle h1_U1 h2_U1
            change (R.U (1 + 1)).idxOf w₂ ≤ (R.U (1 + 1)).idxOf w₁
            rw [(idxOf_take_of_nodup _ h1_U1).1, (idxOf_take_of_nodup _ h2_U1).1]; exact hle
        · -- `slot = 2`, `go2` (`drop`) vs `go1` (`take`)
          obtain ⟨hv12, _⟩ := hsub_go2 hv₁ hin1; obtain ⟨hv21, _⟩ := hsub_go1 hv₂ hin2
          obtain ⟨R2, hc2, h12⟩ := hmem_of_c2 hv12; obtain ⟨R1, hc1, h21⟩ := hmem_of_c1 hv21
          have h1_U0 : w₁ ∈ (R.U 2).drop (res.splitIdx 2) := by
            rw [← res.child_U0 2 R2 hc2]
            rcases (hchild_adj_U 2 hc2 h12 hadj1).1 2 hw1 with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h (by decide)
          have h2_U1 : w₂ ∈ (R.U 2).take (res.splitIdx 2 + 1) := by
            have hU1 := res.child_U1 1 R1 hc1; simp only [show (1 : Fin 3) + 1 = 2 by decide] at hU1
            rw [← hU1]
            rcases (hchild_adj_U 1 hc1 h21 hadj2).1 2 hw2 with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h (by decide)
            · exact h
          exact hcross (res.splitIdx 2) h1_U0 h2_U1
        · -- `slot = 0`, `go2`, `go2` (`take` / `take`)
          obtain ⟨hv12, hin12⟩ := hsub_go2 hv₁ hin1; obtain ⟨hv22, hin22⟩ := hsub_go2 hv₂ hin2
          cases c2 with
          | none => exact hv12.elim
          | @some R2 D2 =>
            have h1_U1 : w₁ ∈ R2.U 1 := by
              rcases (hchild_adj_U 2 ho2 hv12 hadj1).1 0 hw1 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h (by decide)
              · exact h
            have h2_U1 : w₂ ∈ R2.U 1 := by
              rcases (hchild_adj_U 2 ho2 hv22 hadj2).1 0 hw2 with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h (by decide)
              · exact h
            have hle := D2.outer_idx_mono 1 ha₁ ha₂ hdiv.2 hv12 hv22 hin12 hin22 h1_U1 h2_U1 hadj1
              hadj2
            rw [res.child_U1 2 R2 ho2] at hle h1_U1 h2_U1
            change (R.U (2 + 1)).idxOf w₂ ≤ (R.U (2 + 1)).idxOf w₁
            rw [(idxOf_take_of_nodup _ h1_U1).1, (idxOf_take_of_nodup _ h2_U1).1]; exact hle
        · -- `slot = 2`, `go2`, `go2` (`drop` / `drop`)
          obtain ⟨hv12, hin12⟩ := hsub_go2 hv₁ hin1; obtain ⟨hv22, hin22⟩ := hsub_go2 hv₂ hin2
          cases c2 with
          | none => exact hv12.elim
          | @some R2 D2 =>
            have h1_U0 : w₁ ∈ R2.U 0 := by
              rcases (hchild_adj_U 2 ho2 hv12 hadj1).1 2 hw1 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h (by decide)
            have h2_U0 : w₂ ∈ R2.U 0 := by
              rcases (hchild_adj_U 2 ho2 hv22 hadj2).1 2 hw2 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h (by decide)
            have hle := D2.outer_idx_mono 0 ha₁ ha₂ hdiv.2 hv12 hv22 hin12 hin22 h1_U0 h2_U0 hadj1
              hadj2
            rw [res.child_U0 2 R2 ho2] at hle h1_U0 h2_U0
            change (R.U 2).idxOf w₂ ≤ (R.U 2).idxOf w₁
            rw [idxOf_drop_of_nodup (hU_nodup 2) _ h1_U0, idxOf_drop_of_nodup (hU_nodup 2) _ h2_U0]
            omega
      inner_sector_supp := fun x q s bits hk {v w} hv hw hin hpw hadj ↦ by
        cases x with
        | root =>
          obtain ⟨t, hwt⟩ := hpart_eq_root hw hpw
          have hbr := (hpart_root hw t hwt).2
          cases q with
          | here => rw [sectorKeyAtNode_root_here] at hk; cases hk
          | go0 q0 =>
            simp only [sectorKeyAtNode_root_go0, Option.map_eq_some_iff, Prod.mk.injEq] at hk
            obtain ⟨_, _, rfl, _⟩ := hk
            obtain ⟨hv0, _⟩ := hsub_go0 hv hin; obtain ⟨R0, hc0, h0⟩ := hmem_of_c0 hv0
            have hwU2 := (hchild_adj_U 0 hc0 h0 hadj).2 ⟨t, hwt⟩
            rw [res.child_U2 0 R0 hc0, List.mem_append, List.mem_reverse] at hwU2
            rcases hwU2 with h1 | h0'
            · exact Or.inr (hbr.trans (by by_contra hne; exact res.paths_disjoint _ _ hne w hwt h1))
            · exact Or.inl (hbr.trans
                (by by_contra hne; exact res.paths_disjoint _ _ hne w hwt h0'))
          | go1 q1 =>
            simp only [sectorKeyAtNode_root_go1, Option.map_eq_some_iff, Prod.mk.injEq] at hk
            obtain ⟨_, _, rfl, _⟩ := hk
            obtain ⟨hv1, _⟩ := hsub_go1 hv hin; obtain ⟨R1, hc1, h1⟩ := hmem_of_c1 hv1
            have hwU2 := (hchild_adj_U 1 hc1 h1 hadj).2 ⟨t, hwt⟩
            rw [res.child_U2 1 R1 hc1, List.mem_append, List.mem_reverse] at hwU2
            rcases hwU2 with h2 | h1'
            · exact Or.inr (hbr.trans (by by_contra hne; exact res.paths_disjoint _ _ hne w hwt h2))
            · exact Or.inl (hbr.trans
                (by by_contra hne; exact res.paths_disjoint _ _ hne w hwt h1'))
          | go2 q2 =>
            simp only [sectorKeyAtNode_root_go2, Option.map_eq_some_iff, Prod.mk.injEq] at hk
            obtain ⟨_, _, rfl, _⟩ := hk
            obtain ⟨hv2, _⟩ := hsub_go2 hv hin; obtain ⟨R2, hc2, h2⟩ := hmem_of_c2 hv2
            have hwU2 := (hchild_adj_U 2 hc2 h2 hadj).2 ⟨t, hwt⟩
            rw [res.child_U2 2 R2 hc2, List.mem_append, List.mem_reverse] at hwU2
            rcases hwU2 with h0 | h2'
            · exact Or.inr (hbr.trans (by by_contra hne; exact res.paths_disjoint _ _ hne w hwt h0))
            · exact Or.inl (hbr.trans
                (by by_contra hne; exact res.paths_disjoint _ _ hne w hwt h2'))
        | child0 y =>
          cases q with
          | here => rw [sectorKeyAtNode_child0_here] at hk; cases hk
          | go1 _ => rw [sectorKeyAtNode_child0_go1] at hk; cases hk
          | go2 _ => rw [sectorKeyAtNode_child0_go2] at hk; cases hk
          | go0 q0 =>
            rw [sectorKeyAtNode_child0_go0] at hk
            obtain ⟨hv0, hin0⟩ := hsub_go0 hv hin; obtain ⟨hw0, hpy, hbw⟩ := hpart_eq_c0 hw hpw
            cases c0 with
            | none => exact hv0.elim
            | some D0 => rw [hbw]; exact D0.inner_sector_supp y q0 s bits hk hv0 hw0 hin0 hpy hadj
        | child1 y =>
          cases q with
          | here => rw [sectorKeyAtNode_child1_here] at hk; cases hk
          | go0 _ => rw [sectorKeyAtNode_child1_go0] at hk; cases hk
          | go2 _ => rw [sectorKeyAtNode_child1_go2] at hk; cases hk
          | go1 q1 =>
            rw [sectorKeyAtNode_child1_go1] at hk
            obtain ⟨hv1, hin1⟩ := hsub_go1 hv hin; obtain ⟨hw1, hpy, hbw⟩ := hpart_eq_c1 hw hpw
            cases c1 with
            | none => exact hv1.elim
            | some D1 => rw [hbw]; exact D1.inner_sector_supp y q1 s bits hk hv1 hw1 hin1 hpy hadj
        | child2 y =>
          cases q with
          | here => rw [sectorKeyAtNode_child2_here] at hk; cases hk
          | go0 _ => rw [sectorKeyAtNode_child2_go0] at hk; cases hk
          | go1 _ => rw [sectorKeyAtNode_child2_go1] at hk; cases hk
          | go2 q2 =>
            rw [sectorKeyAtNode_child2_go2] at hk
            obtain ⟨hv2, hin2⟩ := hsub_go2 hv hin; obtain ⟨hw2, hpy, hbw⟩ := hpart_eq_c2 hw hpw
            cases c2 with
            | none => exact hv2.elim
            | some D2 => rw [hbw]; exact D2.inner_sector_supp y q2 s bits hk hv2 hw2 hin2 hpy hadj
      inner_sector_mono := fun x {q₁ q₂ s b₁ b₂} hk1 hk2 hdiv {v₁ v₂ w₁ w₂} hv₁ hv₂ hw₁ hw₂
          hin1 hin2 hpw1 hpw2 hadj1 hadj2 ⟨hbw1, hbw2⟩ ↦ by
        have hidx_contra : ∀ (s : Fin 3) {w₁ w₂ : V},
            w₁ ∈ res.paths (s + 1) → w₂ ∈ res.paths s →
            ¬ ((res.paths (s + 1) ++ (res.paths s).reverse).idxOf w₂ ≤
               (res.paths (s + 1) ++ (res.paths s).reverse).idxOf w₁) := fun s w₁ w₂ h1 h2 hle ↦ by
          have hlt1 : (res.paths (s + 1) ++ (res.paths s).reverse).idxOf w₁ <
              (res.paths (s + 1)).length := by
            rw [List.idxOf_append_of_mem h1]; exact List.idxOf_lt_length_iff.mpr h1
          have hnot2 : w₂ ∉ res.paths (s + 1) :=
            res.paths_disjoint s (s + 1) (by fin_cases s <;> decide) w₂ h2
          have hge2 : (res.paths (s + 1)).length ≤
              (res.paths (s + 1) ++ (res.paths s).reverse).idxOf w₂ := by
            rw [List.idxOf_append_of_notMem hnot2]; omega
          omega
        cases x with
        | root =>
          obtain ⟨t1, hwt1⟩ := hpart_eq_root hw₁ hpw1
          obtain ⟨t2, hwt2⟩ := hpart_eq_root hw₂ hpw2
          rw [(hpart_root hw₁ t1 hwt1).2] at hbw1; subst hbw1
          rw [(hpart_root hw₂ t2 hwt2).2] at hbw2; subst hbw2
          cases q₁ <;> cases q₂
          all_goals simp only [sectorKeyAtNode_root_here, sectorKeyAtNode_root_go0,
            sectorKeyAtNode_root_go1, sectorKeyAtNode_root_go2, Option.map_eq_some_iff,
            Prod.mk.injEq, reduceCtorEq] at hk1 hk2
          all_goals rcases hk1 with ⟨a₁, ha₁, hs1, rfl⟩; rcases hk2 with ⟨a₂, ha₂, hs2, rfl⟩
          all_goals try (rw [← hs1] at hs2; exact absurd hs2 (by decide))
          · subst hs1
            obtain ⟨hv10, hin10⟩ := hsub_go0 hv₁ hin1; obtain ⟨hv20, hin20⟩ := hsub_go0 hv₂ hin2
            cases c0 with
            | none => exact hv10.elim
            | some D0 =>
              have hU2_1 := (hchild_adj_U 0 ho0 hv10 hadj1).2 ⟨_, hwt1⟩
              have hU2_2 := (hchild_adj_U 0 ho0 hv20 hadj2).2 ⟨_, hwt2⟩
              have hle := D0.outer_idx_mono 2 ha₁ ha₂ hdiv hv10 hv20 hin10 hin20 hU2_1 hU2_2 hadj1
                hadj2
              rw [res.child_U2 0 _ ho0] at hle; exact hidx_contra 0 hwt1 hwt2 hle
          · subst hs1
            obtain ⟨hv11, hin11⟩ := hsub_go1 hv₁ hin1; obtain ⟨hv21, hin21⟩ := hsub_go1 hv₂ hin2
            cases c1 with
            | none => exact hv11.elim
            | some D1 =>
              have hU2_1 := (hchild_adj_U 1 ho1 hv11 hadj1).2 ⟨_, hwt1⟩
              have hU2_2 := (hchild_adj_U 1 ho1 hv21 hadj2).2 ⟨_, hwt2⟩
              have hle := D1.outer_idx_mono 2 ha₁ ha₂ hdiv hv11 hv21 hin11 hin21 hU2_1 hU2_2 hadj1
                hadj2
              rw [res.child_U2 1 _ ho1] at hle; exact hidx_contra 1 hwt1 hwt2 hle
          · subst hs1
            obtain ⟨hv12, hin12⟩ := hsub_go2 hv₁ hin1; obtain ⟨hv22, hin22⟩ := hsub_go2 hv₂ hin2
            cases c2 with
            | none => exact hv12.elim
            | some D2 =>
              have hU2_1 := (hchild_adj_U 2 ho2 hv12 hadj1).2 ⟨_, hwt1⟩
              have hU2_2 := (hchild_adj_U 2 ho2 hv22 hadj2).2 ⟨_, hwt2⟩
              have hle := D2.outer_idx_mono 2 ha₁ ha₂ hdiv hv12 hv22 hin12 hin22 hU2_1 hU2_2 hadj1
                hadj2
              rw [res.child_U2 2 _ ho2] at hle; exact hidx_contra 2 hwt1 hwt2 hle
        | child0 y =>
          cases q₁ <;> cases q₂
          all_goals simp only [sectorKeyAtNode_child0_here, sectorKeyAtNode_child0_go0,
            sectorKeyAtNode_child0_go1, sectorKeyAtNode_child0_go2, reduceCtorEq] at hk1 hk2
          obtain ⟨hv10, hin10⟩ := hsub_go0 hv₁ hin1; obtain ⟨hv20, hin20⟩ := hsub_go0 hv₂ hin2
          obtain ⟨hw10, hp1, hb1⟩ := hpart_eq_c0 hw₁ hpw1
          obtain ⟨hw20, hp2, hb2⟩ := hpart_eq_c0 hw₂ hpw2
          cases c0 with
          | none => exact hv10.elim
          | some D0 =>
            exact D0.inner_sector_mono y hk1 hk2 hdiv hv10 hv20 hw10 hw20 hin10 hin20 hp1 hp2
              hadj1 hadj2 ⟨hb1.symm.trans hbw1, hb2.symm.trans hbw2⟩
        | child1 y =>
          cases q₁ <;> cases q₂
          all_goals simp only [sectorKeyAtNode_child1_here, sectorKeyAtNode_child1_go0,
            sectorKeyAtNode_child1_go1, sectorKeyAtNode_child1_go2, reduceCtorEq] at hk1 hk2
          obtain ⟨hv11, hin11⟩ := hsub_go1 hv₁ hin1; obtain ⟨hv21, hin21⟩ := hsub_go1 hv₂ hin2
          obtain ⟨hw11, hp1, hb1⟩ := hpart_eq_c1 hw₁ hpw1
          obtain ⟨hw21, hp2, hb2⟩ := hpart_eq_c1 hw₂ hpw2
          cases c1 with
          | none => exact hv11.elim
          | some D1 =>
            exact D1.inner_sector_mono y hk1 hk2 hdiv hv11 hv21 hw11 hw21 hin11 hin21 hp1 hp2
              hadj1 hadj2 ⟨hb1.symm.trans hbw1, hb2.symm.trans hbw2⟩
        | child2 y =>
          cases q₁ <;> cases q₂
          all_goals simp only [sectorKeyAtNode_child2_here, sectorKeyAtNode_child2_go0,
            sectorKeyAtNode_child2_go1, sectorKeyAtNode_child2_go2, reduceCtorEq] at hk1 hk2
          obtain ⟨hv12, hin12⟩ := hsub_go2 hv₁ hin1; obtain ⟨hv22, hin22⟩ := hsub_go2 hv₂ hin2
          obtain ⟨hw12, hp1, hb1⟩ := hpart_eq_c2 hw₁ hpw1
          obtain ⟨hw22, hp2, hb2⟩ := hpart_eq_c2 hw₂ hpw2
          cases c2 with
          | none => exact hv12.elim
          | some D2 =>
            exact D2.inner_sector_mono y hk1 hk2 hdiv hv12 hv22 hw12 hw22 hin12 hin22 hp1 hp2
              hadj1 hadj2 ⟨hb1.symm.trans hbw1, hb2.symm.trans hbw2⟩ }

/-- Build a `SubtreeDecomp R` for any `RegionState R` by strong induction on `innerDartCount`. -/
theorem exists_subtreeDecomp {V : Type u} [Finite V] [DecidableEq V]
    {H T_bfs : SimpleGraph V} {root : V} (hW : H.IsWagnerPlanar) {hBFS : H.IsBFSTree T_bfs root} :
    ∀ (n : ℕ) (R : RegionState hBFS),
      innerDartCount R.E.M R.E.d_out ≤ n → Nonempty (SubtreeDecomp R) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hn
    by_cases hEmp : R.E.innerVerts = ∅
    · refine ⟨{
        T := .leaf
        part := fun _ hv ↦ (by rw [hEmp] at hv; exact hv.elim)
        branch := fun _ hv ↦ (by rw [hEmp] at hv; exact hv.elim)
        dist_inj := fun hu _ _ _ _ ↦ (by rw [hEmp] at hu; exact hu.elim)
        no_crossing := fun x ↦ nomatch x
        adj_inner := fun hu _ _ ↦ (by rw [hEmp] at hu; exact hu.elim)
        adj_outer := fun hv _ _ _ ↦ (by rw [hEmp] at hv; exact hv.elim)
        outer_sector_some := fun _ _ _ _ hv _ _ _ ↦ (by rw [hEmp] at hv; exact hv.elim)
        outer_idx_mono := fun _ _ _ _ _ _ _ _ _ _ _ _ hv₁ _ _ _ _ _ _ _ ↦
          (by rw [hEmp] at hv₁; exact hv₁.elim)
        inner_sector_supp := fun x ↦ nomatch x
        inner_sector_mono := fun x ↦ nomatch x
      }⟩
    · obtain ⟨res⟩ := tripodStep hW R
      have mkChild : ∀ s : Fin 3, Nonempty (ChildDecomp (res.child s)) := fun s ↦ by
        cases hc : res.child s with
        | none => exact ⟨.none⟩
        | some R_s =>
          have hlt : innerDartCount R_s.E.M R_s.E.d_out < n := by
            have := res.child_dartCount s R_s hc; omega
          obtain ⟨D_s⟩ := ih _ hlt R_s le_rfl
          exact ⟨.some D_s⟩
      obtain ⟨c0⟩ := mkChild 0
      obtain ⟨c1⟩ := mkChild 1
      obtain ⟨c2⟩ := mkChild 2
      exact ⟨mergeSubtreeDecomp res _ _ _ rfl rfl rfl c0 c1 c2⟩

end RecursiveConstruction

end Papers.arxiv_2106_08003
