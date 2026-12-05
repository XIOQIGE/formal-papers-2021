/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Lukoťka, "Circular flow number of
   Goldberg snarks", arXiv:2109.02921, https://arxiv.org/abs/2109.02921, DOI:
   https://doi.org/10.1016/j.disc.2023.113792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02921.BalancedValuations

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Goldberg Snarks `G_{2k+1}` and Reduced Goldberg Graphs `H_{2k+1}`

This module formalizes the Goldberg snark `G_{2k+1}` (`goldbergSnark k`) and the reduced Goldberg
graph `H_{2k+1}` (`reducedGoldbergGraph k`) from Section 1 (`goldberg.tex:65-80`, `goldberg5.mps`,
`goldberg6.mps`), together with:

* Looplessness, vertex degrees (`3` everywhere in `G_{2k+1}`, `3` on block vertices and `2k+1` on
  `center` in `H_{2k+1}`), and connectedness of `H_{2k+1}`.
* The exact contraction isomorphism `H_{2k+1} ≃ G_{2k+1} / {h_i h_{i+1}}`
  (`reducedGoldbergGraphIsoContractEdges`).

## Source correspondence (`goldberg.tex`)

* `L65-80`, `goldberg5.mps`, `goldberg6.mps`: `BlockSlot`, `GoldbergVertex`, `GoldbergEdgeSlot`,
  `GoldbergEdge`, `goldbergSnark`, `ReducedVertex`, `ReducedEdgeSlot`, `ReducedEdge`,
  `reducedGoldbergGraph`, `reducedGoldbergGraphIsoContractEdges`.
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph Sym2

/-! ### Block Indexing, `G_{2k+1}`, and `H_{2k+1}` -/

/-- The seven block vertex slots `{a, b, c, d, e, f, g}` inside each Goldberg block. -/
inductive BlockSlot
  | a | b | c | d | e | f | g
  deriving DecidableEq, Repr

/-- Equivalence between `BlockSlot` and `Fin 7`. -/
@[expose] def blockSlotEquivFin : BlockSlot ≃ Fin 7 where
  toFun | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .f => 5 | .g => 6
  invFun | 0 => .a | 1 => .b | 2 => .c | 3 => .d | 4 => .e | 5 => .f | 6 => .g
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeBlockSlot : Fintype BlockSlot := Fintype.ofEquiv _ blockSlotEquivFin.symm

/-- Vertex type of the Goldberg snark `G_{2k+1}`: block vertices `s_i` and hub cycle `h_i`. -/
inductive GoldbergVertex (k : ℕ)
  | block (s : BlockSlot) (i : ZMod (2 * k + 1))
  | hub (i : ZMod (2 * k + 1))
  deriving DecidableEq, Repr

/-- Equivalence between `GoldbergVertex k` and `(BlockSlot × ZMod (2 * k + 1)) ⊕ ZMod (2 * k + 1)`.
-/
@[expose] def goldbergVertexEquiv (k : ℕ) :
    GoldbergVertex k ≃ (BlockSlot × ZMod (2 * k + 1)) ⊕ ZMod (2 * k + 1) where
  toFun | .block s i => .inl (s, i) | .hub i => .inr i
  invFun | .inl (s, i) => .block s i | .inr i => .hub i
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨s, i⟩ | i <;> rfl

instance instFintypeGoldbergVertex (k : ℕ) : Fintype (GoldbergVertex k) :=
  Fintype.ofEquiv _ (goldbergVertexEquiv k).symm

/-- The twelve edge slots per block `i` in `G_{2k+1}`. -/
inductive GoldbergEdgeSlot
  | ab | ba | ae | bc | cd | de | cf | eg | fg | gf | dh | hh
  deriving DecidableEq, Repr

/-- Equivalence between `GoldbergEdgeSlot` and `Fin 12`. -/
@[expose] def goldbergEdgeSlotEquivFin : GoldbergEdgeSlot ≃ Fin 12 where
  toFun
    | .ab => 0 | .ba => 1 | .ae => 2 | .bc => 3 | .cd => 4 | .de => 5
    | .cf => 6 | .eg => 7 | .fg => 8 | .gf => 9 | .dh => 10 | .hh => 11
  invFun
    | 0 => .ab | 1 => .ba | 2 => .ae | 3 => .bc | 4 => .cd | 5 => .de
    | 6 => .cf | 7 => .eg | 8 => .fg | 9 => .gf | 10 => .dh | 11 => .hh
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeGoldbergEdgeSlot : Fintype GoldbergEdgeSlot :=
  Fintype.ofEquiv _ goldbergEdgeSlotEquivFin.symm

/-- Edge type of `G_{2k+1}`. -/
abbrev GoldbergEdge (k : ℕ) := GoldbergEdgeSlot × ZMod (2 * k + 1)

/-- Vertex type of the reduced Goldberg graph `H_{2k+1}`: block vertices and central `center`. -/
inductive ReducedVertex (k : ℕ)
  | block (s : BlockSlot) (i : ZMod (2 * k + 1))
  | center
  deriving DecidableEq, Repr

/-- Equivalence between `ReducedVertex k` and `(BlockSlot × ZMod (2 * k + 1)) ⊕ Unit`. -/
@[expose] def reducedVertexEquiv (k : ℕ) :
    ReducedVertex k ≃ (BlockSlot × ZMod (2 * k + 1)) ⊕ Unit where
  toFun | .block s i => .inl (s, i) | .center => .inr ()
  invFun | .inl (s, i) => .block s i | .inr () => .center
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨s, i⟩ | ⟨⟩ <;> rfl

instance instFintypeReducedVertex (k : ℕ) : Fintype (ReducedVertex k) :=
  Fintype.ofEquiv _ (reducedVertexEquiv k).symm

/-- The eleven edge slots per block `i` in `H_{2k+1}`. -/
inductive ReducedEdgeSlot
  | ab | ba | ae | bc | cd | de | cf | eg | fg | gf | dh
  deriving DecidableEq, Repr

/-- Equivalence between `ReducedEdgeSlot` and `Fin 11`. -/
@[expose] def reducedEdgeSlotEquivFin : ReducedEdgeSlot ≃ Fin 11 where
  toFun
    | .ab => 0 | .ba => 1 | .ae => 2 | .bc => 3 | .cd => 4 | .de => 5
    | .cf => 6 | .eg => 7 | .fg => 8 | .gf => 9 | .dh => 10
  invFun
    | 0 => .ab | 1 => .ba | 2 => .ae | 3 => .bc | 4 => .cd | 5 => .de
    | 6 => .cf | 7 => .eg | 8 => .fg | 9 => .gf | 10 => .dh
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeReducedEdgeSlot : Fintype ReducedEdgeSlot :=
  Fintype.ofEquiv _ reducedEdgeSlotEquivFin.symm

/-- Edge type of `H_{2k+1}`. -/
abbrev ReducedEdge (k : ℕ) := ReducedEdgeSlot × ZMod (2 * k + 1)

/-- Ordered endpoints `(tail, head)` of edges in `G_{2k+1}`. -/
@[expose] def goldbergEnds {k : ℕ} : GoldbergEdge k → GoldbergVertex k × GoldbergVertex k
  | (.ab, i) => (.block .a i, .block .b i)
  | (.ba, i) => (.block .b i, .block .a (i + 1))
  | (.ae, i) => (.block .a i, .block .e i)
  | (.bc, i) => (.block .b i, .block .c i)
  | (.cd, i) => (.block .c i, .block .d i)
  | (.de, i) => (.block .d i, .block .e i)
  | (.cf, i) => (.block .c i, .block .f i)
  | (.eg, i) => (.block .e i, .block .g i)
  | (.fg, i) => (.block .f i, .block .g i)
  | (.gf, i) => (.block .g i, .block .f (i + 1))
  | (.dh, i) => (.block .d i, .hub i)
  | (.hh, i) => (.hub i, .hub (i + 1))

@[simp] theorem goldbergEnds_ab {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.ab, i) = (.block .a i, .block .b i) := rfl
@[simp] theorem goldbergEnds_ba {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.ba, i) = (.block .b i, .block .a (i + 1)) := rfl
@[simp] theorem goldbergEnds_ae {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.ae, i) = (.block .a i, .block .e i) := rfl
@[simp] theorem goldbergEnds_bc {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.bc, i) = (.block .b i, .block .c i) := rfl
@[simp] theorem goldbergEnds_cd {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.cd, i) = (.block .c i, .block .d i) := rfl
@[simp] theorem goldbergEnds_de {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.de, i) = (.block .d i, .block .e i) := rfl
@[simp] theorem goldbergEnds_cf {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.cf, i) = (.block .c i, .block .f i) := rfl
@[simp] theorem goldbergEnds_eg {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.eg, i) = (.block .e i, .block .g i) := rfl
@[simp] theorem goldbergEnds_fg {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.fg, i) = (.block .f i, .block .g i) := rfl
@[simp] theorem goldbergEnds_gf {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.gf, i) = (.block .g i, .block .f (i + 1)) := rfl
@[simp] theorem goldbergEnds_dh {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.dh, i) = (.block .d i, .hub i) := rfl
@[simp] theorem goldbergEnds_hh {k : ℕ} (i : ZMod (2 * k + 1)) :
    goldbergEnds (.hh, i) = (.hub i, .hub (i + 1)) := rfl

/-- Ordered endpoints `(tail, head)` of edges in `H_{2k+1}`. -/
@[expose] def reducedEnds {k : ℕ} : ReducedEdge k → ReducedVertex k × ReducedVertex k
  | (.ab, i) => (.block .a i, .block .b i)
  | (.ba, i) => (.block .b i, .block .a (i + 1))
  | (.ae, i) => (.block .a i, .block .e i)
  | (.bc, i) => (.block .b i, .block .c i)
  | (.cd, i) => (.block .c i, .block .d i)
  | (.de, i) => (.block .d i, .block .e i)
  | (.cf, i) => (.block .c i, .block .f i)
  | (.eg, i) => (.block .e i, .block .g i)
  | (.fg, i) => (.block .f i, .block .g i)
  | (.gf, i) => (.block .g i, .block .f (i + 1))
  | (.dh, i) => (.block .d i, .center)

@[simp] theorem reducedEnds_ab {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.ab, i) = (.block .a i, .block .b i) := rfl
@[simp] theorem reducedEnds_ba {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.ba, i) = (.block .b i, .block .a (i + 1)) := rfl
@[simp] theorem reducedEnds_ae {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.ae, i) = (.block .a i, .block .e i) := rfl
@[simp] theorem reducedEnds_bc {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.bc, i) = (.block .b i, .block .c i) := rfl
@[simp] theorem reducedEnds_cd {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.cd, i) = (.block .c i, .block .d i) := rfl
@[simp] theorem reducedEnds_de {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.de, i) = (.block .d i, .block .e i) := rfl
@[simp] theorem reducedEnds_cf {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.cf, i) = (.block .c i, .block .f i) := rfl
@[simp] theorem reducedEnds_eg {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.eg, i) = (.block .e i, .block .g i) := rfl
@[simp] theorem reducedEnds_fg {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.fg, i) = (.block .f i, .block .g i) := rfl
@[simp] theorem reducedEnds_gf {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.gf, i) = (.block .g i, .block .f (i + 1)) := rfl
@[simp] theorem reducedEnds_dh {k : ℕ} (i : ZMod (2 * k + 1)) :
    reducedEnds (.dh, i) = (.block .d i, .center) := rfl

private def graphOfEnds {α : Type*} {β : Type*} (ends : β → α × α) : Graph α β where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = s((ends e).1, (ends e).2)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.mp (h1.trans h2.symm)
    · exact .inl rfl
    · exact .inr rfl
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨_, _, rfl⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The Goldberg snark `G_{2k+1}` as a canonical `Graph`. -/
def goldbergSnark (k : ℕ) : Graph (GoldbergVertex k) (GoldbergEdge k) :=
  graphOfEnds goldbergEnds

/-- The reduced Goldberg graph `H_{2k+1}` as a canonical `Graph`. -/
def reducedGoldbergGraph (k : ℕ) : Graph (ReducedVertex k) (ReducedEdge k) :=
  graphOfEnds reducedEnds

@[simp]
theorem vertexSet_goldbergSnark (k : ℕ) : V(goldbergSnark k) = Set.univ := by
  unfold goldbergSnark graphOfEnds; rfl

@[simp]
theorem edgeSet_goldbergSnark (k : ℕ) : E(goldbergSnark k) = Set.univ := by
  unfold goldbergSnark graphOfEnds; rfl

@[simp]
theorem isLink_goldbergSnark_iff {k : ℕ} (e : GoldbergEdge k) (x y : GoldbergVertex k) :
    (goldbergSnark k).IsLink e x y ↔ s(x, y) = s((goldbergEnds e).1, (goldbergEnds e).2) := by
  unfold goldbergSnark graphOfEnds; rfl

@[simp]
theorem vertexSet_reducedGoldbergGraph (k : ℕ) : V(reducedGoldbergGraph k) = Set.univ := by
  unfold reducedGoldbergGraph graphOfEnds; rfl

@[simp]
theorem edgeSet_reducedGoldbergGraph (k : ℕ) : E(reducedGoldbergGraph k) = Set.univ := by
  unfold reducedGoldbergGraph graphOfEnds; rfl

@[simp]
theorem isLink_reducedGoldbergGraph_iff {k : ℕ} (e : ReducedEdge k) (x y : ReducedVertex k) :
    (reducedGoldbergGraph k).IsLink e x y ↔ s(x, y) = s((reducedEnds e).1, (reducedEnds e).2) := by
  unfold reducedGoldbergGraph graphOfEnds; rfl

theorem inc_reducedGoldbergGraph_iff {k : ℕ} (e : ReducedEdge k) (x : ReducedVertex k) :
    (reducedGoldbergGraph k).Inc e x ↔ x = (reducedEnds e).1 ∨ x = (reducedEnds e).2 := by
  change (∃ y, (reducedGoldbergGraph k).IsLink e x y) ↔ _
  simp only [isLink_reducedGoldbergGraph_iff]
  constructor
  · rintro ⟨y, hy⟩
    rcases Sym2.eq_iff.mp hy with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, rfl⟩
    · exact ⟨_, Sym2.eq_swap⟩

/-- Canonical orientation of `G_{2k+1}` along `goldbergEnds`. -/
def goldbergOrient (k : ℕ) : (goldbergSnark k).Orientation where
  tail e := ⟨(goldbergEnds e.1).1, by simp⟩
  head e := ⟨(goldbergEnds e.1).2, by simp⟩
  isLink _ := by simp

@[simp]
theorem goldbergOrient_tail (k : ℕ) (e : E(goldbergSnark k)) :
    ((goldbergOrient k).tail e).1 = (goldbergEnds e.1).1 := by
  unfold goldbergOrient; rfl

@[simp]
theorem goldbergOrient_head (k : ℕ) (e : E(goldbergSnark k)) :
    ((goldbergOrient k).head e).1 = (goldbergEnds e.1).2 := by
  unfold goldbergOrient; rfl

/-- Canonical orientation of `H_{2k+1}` along `reducedEnds`. -/
def reducedOrient (k : ℕ) : (reducedGoldbergGraph k).Orientation where
  tail e := ⟨(reducedEnds e.1).1, by simp⟩
  head e := ⟨(reducedEnds e.1).2, by simp⟩
  isLink _ := by simp

@[simp]
theorem reducedOrient_tail (k : ℕ) (e : E(reducedGoldbergGraph k)) :
    ((reducedOrient k).tail e).1 = (reducedEnds e.1).1 := by
  unfold reducedOrient; rfl

@[simp]
theorem reducedOrient_head (k : ℕ) (e : E(reducedGoldbergGraph k)) :
    ((reducedOrient k).head e).1 = (reducedEnds e.1).2 := by
  unfold reducedOrient; rfl

/-! ### Looplessness, Degrees, Connectivity, and Contraction Isomorphism -/

section StructureProperties

private theorem zmod_one_ne_zero {k : ℕ} (hk : 1 ≤ k) : (1 : ZMod (2 * k + 1)) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  change ((1 : ℕ) : ZMod (2 * k + 1)).val = (0 : ZMod (2 * k + 1)).val at hval
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

theorem loopless_goldbergSnark {k : ℕ} (hk : 1 ≤ k) : (goldbergSnark k).Loopless := by
  refine ⟨fun e x hx ↦ ?_⟩
  rw [← Graph.isLink_self_iff, isLink_goldbergSnark_iff] at hx
  have hne : (goldbergEnds e).1 ≠ (goldbergEnds e).2 := by
    rcases e with ⟨es, i⟩
    cases es <;> first
      | (simp [goldbergEnds]; done)
      | (simp only [goldbergEnds_hh, ne_eq, GoldbergVertex.hub.injEq, left_eq_add]
         exact fun heq ↦ zmod_one_ne_zero hk heq)
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hx
  · exact hne (h1.symm.trans h2)
  · exact hne (h2.symm.trans h1)

theorem loopless_reducedGoldbergGraph (k : ℕ) : (reducedGoldbergGraph k).Loopless := by
  refine ⟨fun e x hx ↦ ?_⟩
  rw [← Graph.isLink_self_iff, isLink_reducedGoldbergGraph_iff] at hx
  have hne : (reducedEnds e).1 ≠ (reducedEnds e).2 := by
    rcases e with ⟨es, i⟩
    cases es <;> simp [reducedEnds]
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.mp hx
  · exact hne (h1.symm.trans h2)
  · exact hne (h2.symm.trans h1)

instance instLooplessReducedGoldbergGraph (k : ℕ) : (reducedGoldbergGraph k).Loopless :=
  loopless_reducedGoldbergGraph k

private theorem pair_ne_of_fst_ne {γ δ : Type*} {a₁ a₂ : γ} {b₁ b₂ : δ} (h : a₁ ≠ a₂) :
    (a₁, b₁) ≠ (a₂, b₂) :=
  fun heq ↦ h (congrArg Prod.fst heq)

private theorem ncard_set_three {γ : Type*} {a b c : γ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set γ).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
    Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]

private theorem reduced_incidenceSet_block (k : ℕ) (s : BlockSlot) (i : ZMod (2 * k + 1)) :
    (reducedGoldbergGraph k).incidenceSet (.block s i) =
      match s with
      | .a => {(.ab, i), (.ba, i - 1), (.ae, i)}
      | .b => {(.ab, i), (.ba, i), (.bc, i)}
      | .c => {(.bc, i), (.cd, i), (.cf, i)}
      | .d => {(.cd, i), (.de, i), (.dh, i)}
      | .e => {(.ae, i), (.de, i), (.eg, i)}
      | .f => {(.cf, i), (.fg, i), (.gf, i - 1)}
      | .g => {(.eg, i), (.fg, i), (.gf, i)} := by
  ext ⟨es, j⟩
  rw [mem_incidenceSet, inc_reducedGoldbergGraph_iff]
  cases s <;> cases es <;>
    simp [reducedEnds, eq_sub_iff_add_eq, eq_comm]

theorem degree_reducedGoldbergGraph_block (k : ℕ) (s : BlockSlot) (i : ZMod (2 * k + 1)) :
    (reducedGoldbergGraph k).degree (.block s i) = 3 := by
  rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def, reduced_incidenceSet_block]
  cases s <;> exact ncard_set_three (pair_ne_of_fst_ne (by decide))
    (pair_ne_of_fst_ne (by decide)) (pair_ne_of_fst_ne (by decide))

theorem degree_reducedGoldbergGraph_center (k : ℕ) :
    (reducedGoldbergGraph k).degree .center = 2 * k + 1 := by
  rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def]
  have heq : (reducedGoldbergGraph k).incidenceSet .center =
      Set.range fun i : ZMod (2 * k + 1) ↦ (.dh, i) := by
    ext ⟨es, j⟩
    rw [mem_incidenceSet, inc_reducedGoldbergGraph_iff]
    cases es <;> simp [reducedEnds]
  rw [heq, Set.ncard_range_of_injective (fun i j h ↦ by simpa using h)]
  exact Nat.card_zmod (2 * k + 1)

private theorem goldberg_incidenceSet_block (k : ℕ) (s : BlockSlot) (i : ZMod (2 * k + 1)) :
    (goldbergSnark k).incidenceSet (.block s i) =
      match s with
      | .a => {(.ab, i), (.ba, i - 1), (.ae, i)}
      | .b => {(.ab, i), (.ba, i), (.bc, i)}
      | .c => {(.bc, i), (.cd, i), (.cf, i)}
      | .d => {(.cd, i), (.de, i), (.dh, i)}
      | .e => {(.ae, i), (.de, i), (.eg, i)}
      | .f => {(.cf, i), (.fg, i), (.gf, i - 1)}
      | .g => {(.eg, i), (.fg, i), (.gf, i)} := by
  ext ⟨es, j⟩
  rw [mem_incidenceSet]
  change (∃ y, (goldbergSnark k).IsLink (es, j) (.block s i) y) ↔ _
  simp only [isLink_goldbergSnark_iff, Sym2.eq_iff]
  cases s <;> cases es <;>
    simp [goldbergEnds, eq_sub_iff_add_eq, eq_comm]

theorem degree_goldbergSnark {k : ℕ} (hk : 1 ≤ k) (v : GoldbergVertex k) :
    (goldbergSnark k).degree v = 3 := by
  have : (goldbergSnark k).Loopless := loopless_goldbergSnark hk
  rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def]
  rcases v with ⟨s, i⟩ | i
  · rw [goldberg_incidenceSet_block]
    cases s <;> exact ncard_set_three (pair_ne_of_fst_ne (by decide))
      (pair_ne_of_fst_ne (by decide)) (pair_ne_of_fst_ne (by decide))
  · have hinc : (goldbergSnark k).incidenceSet (.hub i) = {(.dh, i), (.hh, i), (.hh, i - 1)} := by
      ext ⟨es, j⟩
      rw [mem_incidenceSet]
      change (∃ y, (goldbergSnark k).IsLink (es, j) (.hub i) y) ↔ _
      simp only [isLink_goldbergSnark_iff, Sym2.eq_iff]
      cases es <;> simp [goldbergEnds, eq_sub_iff_add_eq, eq_comm, exists_or]
    rw [hinc]
    refine ncard_set_three (pair_ne_of_fst_ne (by decide)) (pair_ne_of_fst_ne (by decide))
      fun h ↦ ?_
    have hji : i = i - 1 := by simpa using h
    have h1 : (1 : ZMod (2 * k + 1)) = 0 :=
      add_left_cancel (a := i) (by rw [add_zero]; exact (eq_add_of_sub_eq hji.symm).symm)
    exact zmod_one_ne_zero hk h1

theorem reducedGoldbergGraph_connected (k : ℕ) : (reducedGoldbergGraph k).Connected := by
  have htoCenter : ∀ v : ReducedVertex k, (reducedGoldbergGraph k).Reachable v .center := by
    rintro (⟨s, i⟩ | _)
    · have hdc : (reducedGoldbergGraph k).Reachable (.block .d i) .center :=
        IsLink.reachable (e := (.dh, i)) (by simp [reducedEnds])
      have hcd : (reducedGoldbergGraph k).Reachable (.block .c i) (.block .d i) :=
        IsLink.reachable (e := (.cd, i)) (by simp [reducedEnds])
      have hed : (reducedGoldbergGraph k).Reachable (.block .e i) (.block .d i) :=
        IsLink.reachable (e := (.de, i)) (by simp [reducedEnds, Sym2.eq_swap])
      cases s
      · exact (IsLink.reachable (e := (.ae, i)) (by simp [reducedEnds])).trans (hed.trans hdc)
      · exact (IsLink.reachable (e := (.bc, i)) (by simp [reducedEnds])).trans (hcd.trans hdc)
      · exact hcd.trans hdc
      · exact hdc
      · exact hed.trans hdc
      · exact (IsLink.reachable (e := (.cf, i))
          (by simp [reducedEnds, Sym2.eq_swap])).trans (hcd.trans hdc)
      · exact (IsLink.reachable (e := (.eg, i))
          (by simp [reducedEnds, Sym2.eq_swap])).trans (hed.trans hdc)
    · exact Reachable.refl (by simp)
  rw [connected_iff_forall_reachable]
  exact ⟨⟨.center, by simp⟩, fun u v _ _ ↦ (htoCenter u).trans (htoCenter v).symm⟩

/-- The set of hub cycle edges `{h_i h_{i+1} | i}` contracted to pass from `G_{2k+1}` to
`H_{2k+1}`. -/
def contractHubEdges (k : ℕ) : Set (GoldbergEdge k) :=
  {e | e.1 = .hh}

private def toReducedVertex {k : ℕ} : GoldbergVertex k → ReducedVertex k
  | .block s i => .block s i
  | .hub _ => .center

private def ofReducedVertex {k : ℕ} : ReducedVertex k → GoldbergVertex k
  | .block s i => .block s i
  | .center => .hub 0

private def slotToGoldberg : ReducedEdgeSlot → GoldbergEdgeSlot
  | .ab => .ab | .ba => .ba | .ae => .ae | .bc => .bc | .cd => .cd | .de => .de
  | .cf => .cf | .eg => .eg | .fg => .fg | .gf => .gf | .dh => .dh

private def slotOfGoldberg : (s : GoldbergEdgeSlot) → s ≠ .hh → ReducedEdgeSlot
  | .ab, _ => .ab | .ba, _ => .ba | .ae, _ => .ae | .bc, _ => .bc | .cd, _ => .cd
  | .de, _ => .de | .cf, _ => .cf | .eg, _ => .eg | .fg, _ => .fg | .gf, _ => .gf
  | .dh, _ => .dh | .hh, h => absurd rfl h

private theorem contractProj_hub_zero_eq {k : ℕ} (i : ZMod (2 * k + 1)) :
    (goldbergSnark k).contractProj (contractHubEdges k) (.hub 0) =
      (goldbergSnark k).contractProj (contractHubEdges k) (.hub i) := by
  have hstep : ∀ n : ℕ, (goldbergSnark k).contractProj (contractHubEdges k) (.hub 0) =
      (goldbergSnark k).contractProj (contractHubEdges k) (.hub (n : ZMod (2 * k + 1))) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      refine ih.trans ((goldbergSnark k).contractProj_eq_iff_reachable_restrict (by simp) |>.mpr ?_)
      refine IsLink.reachable (e := (.hh, (n : ZMod (2 * k + 1)))) ?_
      rw [Graph.restrict_isLink]
      exact ⟨rfl, by simp [goldbergEnds, Nat.cast_add]⟩
  have hval := hstep i.val
  rwa [ZMod.natCast_zmod_val] at hval

private theorem toReducedVertex_eq_of_contractProj_eq {k : ℕ} {x y : GoldbergVertex k}
    (h : (goldbergSnark k).contractProj (contractHubEdges k) x =
      (goldbergSnark k).contractProj (contractHubEdges k) y) :
    toReducedVertex x = toReducedVertex y := by
  have hreach := ((goldbergSnark k).contractProj_eq_iff_reachable_restrict (by simp)).mp h
  obtain ⟨-, ⟨w⟩⟩ := reachable_def.mp hreach
  clear hreach h
  induction w with
  | nil => rfl
  | @cons u m _ e he _ ih =>
    rw [Graph.restrict_isLink] at he
    obtain ⟨heC, hlink⟩ := he
    have hes : e.1 = .hh := heC
    rcases e with ⟨es, j⟩
    dsimp only at hes
    subst hes
    rw [isLink_goldbergSnark_iff] at hlink
    have hxy : toReducedVertex u = toReducedVertex m := by
      rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    exact hxy.trans ih

private noncomputable def contractVertexToReduced {k : ℕ}
    (u : V((goldbergSnark k).contractEdges (contractHubEdges k))) : ReducedVertex k :=
  toReducedVertex (Classical.choose (by simpa [Graph.vertexSet_contractEdges] using u.2))

private theorem contractVertexToReduced_eq_of {k : ℕ}
    {u : V((goldbergSnark k).contractEdges (contractHubEdges k))} {x : GoldbergVertex k}
    (hx : (goldbergSnark k).contractProj (contractHubEdges k) x = u.1) :
    contractVertexToReduced u = toReducedVertex x := by
  have hex : ∃ y, (goldbergSnark k).contractProj (contractHubEdges k) y = u.1 :=
    by simpa [Graph.vertexSet_contractEdges] using u.2
  exact toReducedVertex_eq_of_contractProj_eq (hex.choose_spec.trans hx.symm)

private theorem contractProj_ofReducedVertex_contractVertexToReduced {k : ℕ}
    (u : V((goldbergSnark k).contractEdges (contractHubEdges k))) :
    (goldbergSnark k).contractProj (contractHubEdges k)
        (ofReducedVertex (contractVertexToReduced u)) = u.1 := by
  have hex : ∃ y, (goldbergSnark k).contractProj (contractHubEdges k) y = u.1 :=
    by simpa [Graph.vertexSet_contractEdges] using u.2
  change (goldbergSnark k).contractProj (contractHubEdges k)
      (ofReducedVertex (toReducedVertex hex.choose)) = u.1
  cases hx : hex.choose with
  | block s i => simp [toReducedVertex, ofReducedVertex, ← hx, hex.choose_spec]
  | hub i =>
    simp only [toReducedVertex, ofReducedVertex]
    rw [contractProj_hub_zero_eq i, ← hx, hex.choose_spec]

/-- Exact multigraph isomorphism `G_{2k+1} / {h_i h_{i+1}} ≃ H_{2k+1}` (`goldberg.tex:80`). -/
noncomputable def reducedGoldbergGraphIsoContractEdges (k : ℕ) :
    ((goldbergSnark k).contractEdges (contractHubEdges k)).Iso (reducedGoldbergGraph k) where
  vertexEquiv :=
    { toFun := fun u ↦ ⟨contractVertexToReduced u, by simp⟩
      invFun := fun v ↦ ⟨(goldbergSnark k).contractProj (contractHubEdges k) (ofReducedVertex v.1),
        by simp⟩
      left_inv := fun u ↦ Subtype.ext (contractProj_ofReducedVertex_contractVertexToReduced u)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by
        dsimp only
        rw [contractVertexToReduced_eq_of (x := ofReducedVertex v) rfl]
        cases v <;> rfl) }
  edgeEquiv :=
    { toFun := fun ⟨⟨s, i⟩, hs⟩ ↦
        have hnot : s ≠ .hh := by
          rw [Graph.edgeSet_contractEdges] at hs
          exact hs.2
        ⟨(slotOfGoldberg s hnot, i), by simp⟩
      invFun := fun ⟨⟨s, i⟩, _⟩ ↦
        ⟨(slotToGoldberg s, i), by
          rw [Graph.edgeSet_contractEdges]
          refine ⟨by simp, ?_⟩
          change slotToGoldberg s ≠ .hh
          cases s <;> decide⟩
      left_inv := fun ⟨⟨s, i⟩, hs⟩ ↦ Subtype.ext (by
        cases s <;> try rfl
        rw [Graph.edgeSet_contractEdges] at hs
        exact absurd rfl hs.2)
      right_inv := fun ⟨⟨s, i⟩, _⟩ ↦ Subtype.ext (by cases s <;> rfl) }
  map_isLink_iff := fun ⟨⟨es, i⟩, hs⟩ u v ↦ by
    have hes : es ≠ .hh := by
      rw [Graph.edgeSet_contractEdges] at hs
      exact hs.2
    have he₁ : toReducedVertex (goldbergEnds (es, i)).1 =
        (reducedEnds (slotOfGoldberg es hes, i)).1 := by
      cases es <;> try rfl
      exact absurd rfl hes
    have he₂ : toReducedVertex (goldbergEnds (es, i)).2 =
        (reducedEnds (slotOfGoldberg es hes, i)).2 := by
      cases es <;> try rfl
      exact absurd rfl hes
    have hproj_end₁ : (goldbergSnark k).contractProj (contractHubEdges k)
        (ofReducedVertex (reducedEnds (slotOfGoldberg es hes, i)).1) =
        (goldbergSnark k).contractProj (contractHubEdges k) (goldbergEnds (es, i)).1 := by
      rw [← he₁]
      cases (goldbergEnds (es, i)).1 with
      | block s j => rfl
      | hub j => simp only [toReducedVertex, ofReducedVertex, contractProj_hub_zero_eq j]
    have hproj_end₂ : (goldbergSnark k).contractProj (contractHubEdges k)
        (ofReducedVertex (reducedEnds (slotOfGoldberg es hes, i)).2) =
        (goldbergSnark k).contractProj (contractHubEdges k) (goldbergEnds (es, i)).2 := by
      rw [← he₂]
      cases (goldbergEnds (es, i)).2 with
      | block s j => rfl
      | hub j => simp only [toReducedVertex, ofReducedVertex, contractProj_hub_zero_eq j]
    simp only [Graph.contractEdges_isLink, isLink_goldbergSnark_iff,
      isLink_reducedGoldbergGraph_iff, Equiv.coe_fn_mk]
    constructor
    · intro h
      change s(contractVertexToReduced u, contractVertexToReduced v) =
        s((reducedEnds (slotOfGoldberg es hes, i)).1,
          (reducedEnds (slotOfGoldberg es hes, i)).2) at h
      rcases Sym2.eq_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨(goldbergEnds (es, i)).1, (goldbergEnds (es, i)).2, rfl,
          by simpa [contractHubEdges] using hes, ?_, ?_⟩
        · rw [← contractProj_ofReducedVertex_contractVertexToReduced u, hu, hproj_end₁]
        · rw [← contractProj_ofReducedVertex_contractVertexToReduced v, hv, hproj_end₂]
      · refine ⟨(goldbergEnds (es, i)).2, (goldbergEnds (es, i)).1, Sym2.eq_swap,
          by simpa [contractHubEdges] using hes, ?_, ?_⟩
        · rw [← contractProj_ofReducedVertex_contractVertexToReduced u, hu, hproj_end₂]
        · rw [← contractProj_ofReducedVertex_contractVertexToReduced v, hv, hproj_end₁]
    · rintro ⟨x, y, hxy, -, hxu, hyv⟩
      change s(contractVertexToReduced u, contractVertexToReduced v) =
        s((reducedEnds (slotOfGoldberg es hes, i)).1,
          (reducedEnds (slotOfGoldberg es hes, i)).2)
      rw [contractVertexToReduced_eq_of hxu, contractVertexToReduced_eq_of hyv, ← he₁, ← he₂]
      rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]

end StructureProperties

end Papers.arxiv_2109_02921
