module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon,
   Boram Park, "Tight bound for independent domination of cubic graphs without $4$-cycles",
   arXiv:2112.11720, https://arxiv.org/abs/2112.11720, DOI: https://doi.org/10.1002/jgt.22968.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2112_11720.Defs

/-!
# Tightness Constructions for Independent Domination of $C_4$-Free Subcubic Graphs

Explicit graphs and infinite families achieving equality in the subcubic and cubic independent
domination bounds from Section 1 of Cho, Choi, Kwon, and Park (`arXiv:2112.11720`), proved under
standard Lean axioms:

## Main declarations

- **Simple tightness examples**:
  - Edgeless graph `(⊥ : SimpleGraph V)`: `Papers.arxiv_2112_11720.bot_isSubcubic`,
    `Papers.arxiv_2112_11720.bot_isC4Free`, `Papers.arxiv_2112_11720.bot_tightness_graphWeight`,
    `Papers.arxiv_2112_11720.bot_tightness_countDegree`.
  - $7$-cycle `cycleGraph 7`: `Papers.arxiv_2112_11720.cycleGraph_seven_connected`,
    `Papers.arxiv_2112_11720.cycleGraph_seven_isSubcubic`,
    `Papers.arxiv_2112_11720.cycleGraph_seven_isC4Free`,
    `Papers.arxiv_2112_11720.cycleGraph_seven_indepDominationNumber`,
    `Papers.arxiv_2112_11720.cycleGraph_seven_tightness`,
    `Papers.arxiv_2112_11720.cycleGraph_seven_tightness_countDegree`.
- **Infinite connected subcubic tightness family $T_{k,\ell}$** (`5 ≤ k + ℓ`):
  - `Papers.arxiv_2112_11720.TightVert`, `Papers.arxiv_2112_11720.tightSubcubicGraph`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_connected`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_isSubcubic`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_isC4Free`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_countDegree_zero`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_countDegree_one`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_countDegree_two`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_countDegree_three`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_dominationNumber`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_indepDominationNumber`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_tightness`,
    `Papers.arxiv_2112_11720.tightSubcubicGraph_tightness_countDegree`.
- **Connected $14$-vertex cubic girth-$5$ tightness graph**:
  - `Papers.arxiv_2112_11720.cubicFourteenChord`, `Papers.arxiv_2112_11720.cubicFourteenGraph`,
    `Papers.arxiv_2112_11720.cubicFourteenGraph_connected`,
    `Papers.arxiv_2112_11720.cubicFourteenGraph_isCubic`,
    `Papers.arxiv_2112_11720.cubicFourteenGraph_cliqueFree_three`,
    `Papers.arxiv_2112_11720.cubicFourteenGraph_isC4Free`,
    `Papers.arxiv_2112_11720.cubicFourteenGraph_girth`,
    `Papers.arxiv_2112_11720.cubicFourteenGraph_dominationNumber`,
    `Papers.arxiv_2112_11720.cubicFourteenGraph_indepDominationNumber`,
    `Papers.arxiv_2112_11720.cubicFourteenGraph_tightness`,
    `Papers.arxiv_2112_11720.cubicFourteenGraph_verstraete_girth_five_counterexample`,
    `Papers.arxiv_2112_11720.cubicFourteenGraph_joint_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.11720`), Section 1
(`\section{Introduction}`, lines 122–126, 153–163, and 180–202, including Figure 1 right graph and
Figure 2 family $T_{k,\ell}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

/-! ### 1. Simple Tightness Examples: Edgeless Graph and $7$-Cycle -/

section SimpleExamples

variable {V : Type*}

/-- The edgeless graph on any vertex type is subcubic. -/
theorem bot_isSubcubic [Fintype V] : IsSubcubic (⊥ : SimpleGraph V) := by
  rw [isSubcubic_def]
  intro v
  simp

/-- The edgeless graph on any vertex type is $C_4$-free. -/
theorem bot_isC4Free : IsC4Free (⊥ : SimpleGraph V) := by
  rintro ⟨c⟩
  have hadj : (cycleGraph 4).Adj 0 1 := by decide
  exact c.toHom.map_rel hadj

private lemma bot_isRegularOfDegree_zero [Fintype V] :
    (⊥ : SimpleGraph V).IsRegularOfDegree 0 :=
  fun v ↦ by simp

/-- The edgeless graph achieves exact equality $14 i(\bot) = w(\bot)$. -/
theorem bot_tightness_graphWeight [Fintype V] :
    14 * (⊥ : SimpleGraph V).indepDominationNumber = graphWeight (⊥ : SimpleGraph V) := by
  rw [indepDominationNumber_bot, Nat.card_eq_fintype_card,
    graphWeight_eq_sum_countDegree _ bot_isSubcubic,
    countDegree_eq_card_of_isRegularOfDegree bot_isRegularOfDegree_zero,
    countDegree_eq_zero_of_isRegularOfDegree_of_ne bot_isRegularOfDegree_zero (by omega : 1 ≠ 0),
    countDegree_eq_zero_of_isRegularOfDegree_of_ne bot_isRegularOfDegree_zero (by omega : 2 ≠ 0),
    countDegree_eq_zero_of_isRegularOfDegree_of_ne bot_isRegularOfDegree_zero (by omega : 3 ≠ 0)]
  ring

/-- The edgeless graph achieves exact equality in the degree-count subcubic bound. -/
theorem bot_tightness_countDegree [Fintype V] :
    14 * (⊥ : SimpleGraph V).indepDominationNumber =
      14 * (⊥ : SimpleGraph V).countDegree 0 + 9 * (⊥ : SimpleGraph V).countDegree 1 +
        6 * (⊥ : SimpleGraph V).countDegree 2 + 5 * (⊥ : SimpleGraph V).countDegree 3 := by
  rw [bot_tightness_graphWeight, graphWeight_eq_sum_countDegree _ bot_isSubcubic]

/-- General cardinality lower bound for dominating sets of bounded-degree finite graphs: if every
vertex has degree at most `d`, then `|V| ≤ (d + 1) * |S|` for every dominating finset `S`. -/
private lemma card_univ_le_mul_card_of_isDominatingSet [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d)
    {S : Finset V} (hdom : G.IsDominatingSet (S : Set V)) :
    Fintype.card V ≤ (d + 1) * S.card := by
  classical
  have huniv : G.finsetClosedNeighborFinset S = Finset.univ :=
    (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S).mp hdom
  have hcard : Fintype.card V = (S.biUnion G.closedNeighborFinset).card := by
    rw [← Finset.card_univ, ← huniv, finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  have hle1 : (S.biUnion G.closedNeighborFinset).card ≤
      ∑ v ∈ S, (G.closedNeighborFinset v).card := Finset.card_biUnion_le
  have hle2 : ∑ v ∈ S, (G.closedNeighborFinset v).card ≤ ∑ _v ∈ S, (d + 1) := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [closedNeighborFinset_def]
    have hdv := hdeg v
    exact (Finset.card_insert_le v (G.neighborFinset v)).trans
      (by rw [card_neighborFinset_eq_degree]; omega)
  rw [Finset.sum_const, smul_eq_mul] at hle2
  calc Fintype.card V = (S.biUnion G.closedNeighborFinset).card := hcard
    _ ≤ S.card * (d + 1) := hle1.trans hle2
    _ = (d + 1) * S.card := Nat.mul_comm _ _

/-- The $7$-cycle is connected. -/
theorem cycleGraph_seven_connected : (cycleGraph 7).Connected :=
  connected_cycleGraph_add_one (n := 6)

private lemma cycleGraph_seven_isRegularOfDegree_two :
    (cycleGraph 7).IsRegularOfDegree 2 :=
  fun v ↦ cycleGraph_degree_three_le (n := 4) (v := v)

/-- The $7$-cycle is subcubic. -/
theorem cycleGraph_seven_isSubcubic : IsSubcubic (cycleGraph 7) := by
  rw [isSubcubic_def]
  intro v
  rw [cycleGraph_seven_isRegularOfDegree_two.degree_eq v]
  omega

/-- The $7$-cycle is $C_4$-free. -/
theorem cycleGraph_seven_isC4Free : IsC4Free (cycleGraph 7) := by
  rw [isC4Free_iff_card_commonNeighbors_le_one]
  decide

/-- The domination number of the $7$-cycle is `3`. -/
theorem cycleGraph_seven_dominationNumber : (cycleGraph 7).dominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have hdom : (cycleGraph 7).IsDominatingSet (({0, 2, 4} : Finset (Fin 7)) : Set (Fin 7)) := by
      decide
    exact ((cycleGraph 7).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)
  · obtain ⟨S, hS, hcard⟩ := (cycleGraph 7).exists_isDominatingSet_card_eq_dominationNumber
    have hbound := card_univ_le_mul_card_of_isDominatingSet
      (fun v ↦ le_of_eq (cycleGraph_seven_isRegularOfDegree_two.degree_eq v)) hS
    simp only [Fintype.card_fin] at hbound
    omega

/-- The independent domination number of the $7$-cycle is `3`. -/
theorem cycleGraph_seven_indepDominationNumber : (cycleGraph 7).indepDominationNumber = 3 := by
  refine le_antisymm ?_ ?_
  · have hids :
        (cycleGraph 7).IsIndepDominatingSet (({0, 2, 4} : Finset (Fin 7)) : Set (Fin 7)) := by
      decide
    exact ((cycleGraph 7).indepDominationNumber_le_of_isIndepDominatingSet hids).trans_eq
      (by decide)
  · rw [← cycleGraph_seven_dominationNumber]
    exact (cycleGraph 7).dominationNumber_le_indepDominationNumber

/-- The total subcubic vertex weight of the $7$-cycle is `42`. -/
theorem cycleGraph_seven_graphWeight : graphWeight (cycleGraph 7) = 42 := by
  rw [graphWeight_eq_sum_countDegree _ cycleGraph_seven_isSubcubic,
    countDegree_eq_zero_of_isRegularOfDegree_of_ne cycleGraph_seven_isRegularOfDegree_two
      (by omega : 0 ≠ 2),
    countDegree_eq_zero_of_isRegularOfDegree_of_ne cycleGraph_seven_isRegularOfDegree_two
      (by omega : 1 ≠ 2),
    countDegree_eq_card_of_isRegularOfDegree cycleGraph_seven_isRegularOfDegree_two,
    countDegree_eq_zero_of_isRegularOfDegree_of_ne cycleGraph_seven_isRegularOfDegree_two
      (by omega : 3 ≠ 2)]
  simp

/-- The $7$-cycle achieves exact equality $14 i(C_7) = w(C_7) = 42$. -/
theorem cycleGraph_seven_tightness :
    14 * (cycleGraph 7).indepDominationNumber = graphWeight (cycleGraph 7) := by
  rw [cycleGraph_seven_indepDominationNumber, cycleGraph_seven_graphWeight]

/-- The $7$-cycle achieves exact equality in the degree-count subcubic bound. -/
theorem cycleGraph_seven_tightness_countDegree :
    14 * (cycleGraph 7).indepDominationNumber =
      14 * (cycleGraph 7).countDegree 0 + 9 * (cycleGraph 7).countDegree 1 +
        6 * (cycleGraph 7).countDegree 2 + 5 * (cycleGraph 7).countDegree 3 := by
  rw [cycleGraph_seven_tightness, graphWeight_eq_sum_countDegree _ cycleGraph_seven_isSubcubic]

end SimpleExamples

/-! ### 2. Infinite Connected Subcubic Tightness Family $T_{k,\ell}$ -/

section InfiniteFamily

/-- Vertex type of the tightness graph $T_{k,\ell}$:
- `Sum.inl x` (`x : Fin (k + 4 * ℓ)`): vertices of the base `(k + 4 * ℓ)`-cycle,
- `Sum.inr (Sum.inl p)` (`p : Fin k`): pendant vertices attached to the first `k` cycle vertices,
- `Sum.inr (Sum.inr b)` (`b : Fin ℓ`): degree-`2` bridge vertices joining cycle positions
  `k + 4 * b` and `k + 4 * b + 3`. -/
abbrev TightVert (k ℓ : ℕ) : Type :=
  Fin (k + 4 * ℓ) ⊕ Fin k ⊕ Fin ℓ

/-- The subcubic $C_4$-free tightness graph $T_{k,\ell}$ obtained from a `(k + 4 * ℓ)`-cycle by
attaching pendant vertices at the first `k` cycle vertices and adding `ℓ` degree-`2` bridge
vertices joining cycle indices `k + 4 * i` and `k + 4 * i + 3` for `0 ≤ i < ℓ`. -/
def tightSubcubicGraph (k ℓ : ℕ) : SimpleGraph (TightVert k ℓ) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => (cycleGraph (k + 4 * ℓ)).Adj x y
    | Sum.inl x, Sum.inr (Sum.inl p) => x.val = p.val
    | Sum.inr (Sum.inl p), Sum.inl x => x.val = p.val
    | Sum.inl x, Sum.inr (Sum.inr b) => x.val = k + 4 * b.val ∨ x.val = k + 4 * b.val + 3
    | Sum.inr (Sum.inr b), Sum.inl x => x.val = k + 4 * b.val ∨ x.val = k + 4 * b.val + 3
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with x | (p | b) <;> rcases v with y | (q | b')
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with x | (p | b)
    · exact (cycleGraph (k + 4 * ℓ)).loopless.irrefl x h
    · exact h
    · exact h⟩

lemma tightSubcubicGraph_def (k ℓ : ℕ) :
    tightSubcubicGraph k ℓ =
      { Adj := fun u v ↦
          match u, v with
          | Sum.inl x, Sum.inl y => (cycleGraph (k + 4 * ℓ)).Adj x y
          | Sum.inl x, Sum.inr (Sum.inl p) => x.val = p.val
          | Sum.inr (Sum.inl p), Sum.inl x => x.val = p.val
          | Sum.inl x, Sum.inr (Sum.inr b) =>
              x.val = k + 4 * b.val ∨ x.val = k + 4 * b.val + 3
          | Sum.inr (Sum.inr b), Sum.inl x =>
              x.val = k + 4 * b.val ∨ x.val = k + 4 * b.val + 3
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun u v h ↦ by
          rcases u with x | (p | b) <;> rcases v with y | (q | b')
          · exact h.symm
          · exact h
          · exact h
          · exact h
          · exact h
          · exact h
          · exact h
          · exact h
          · exact h⟩
        loopless := ⟨fun u h ↦ by
          rcases u with x | (p | b)
          · exact (cycleGraph (k + 4 * ℓ)).loopless.irrefl x h
          · exact h
          · exact h⟩ } := by rfl

instance instDecidableRelTightSubcubicGraphAdj (k ℓ : ℕ) :
    DecidableRel (tightSubcubicGraph k ℓ).Adj := fun u v ↦
  match u, v with
  | Sum.inl x, Sum.inl y => inferInstanceAs (Decidable ((cycleGraph (k + 4 * ℓ)).Adj x y))
  | Sum.inl x, Sum.inr (Sum.inl p) => inferInstanceAs (Decidable (x.val = p.val))
  | Sum.inr (Sum.inl p), Sum.inl x => inferInstanceAs (Decidable (x.val = p.val))
  | Sum.inl x, Sum.inr (Sum.inr b) =>
      inferInstanceAs (Decidable (x.val = k + 4 * b.val ∨ x.val = k + 4 * b.val + 3))
  | Sum.inr (Sum.inr b), Sum.inl x =>
      inferInstanceAs (Decidable (x.val = k + 4 * b.val ∨ x.val = k + 4 * b.val + 3))
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => isFalse fun h ↦ by cases h
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => isFalse fun h ↦ by cases h
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => isFalse fun h ↦ by cases h
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => isFalse fun h ↦ by cases h

@[simp, grind =]
lemma tightSubcubicGraph_adj_inl_inl {k ℓ : ℕ} (x y : Fin (k + 4 * ℓ)) :
    (tightSubcubicGraph k ℓ).Adj (Sum.inl x) (Sum.inl y) ↔ (cycleGraph (k + 4 * ℓ)).Adj x y :=
  Iff.rfl

@[simp, grind =]
lemma tightSubcubicGraph_adj_inl_pendant {k ℓ : ℕ} (x : Fin (k + 4 * ℓ)) (p : Fin k) :
    (tightSubcubicGraph k ℓ).Adj (Sum.inl x) (Sum.inr (Sum.inl p)) ↔ x.val = p.val :=
  Iff.rfl

@[simp, grind =]
lemma tightSubcubicGraph_adj_pendant_inl {k ℓ : ℕ} (p : Fin k) (x : Fin (k + 4 * ℓ)) :
    (tightSubcubicGraph k ℓ).Adj (Sum.inr (Sum.inl p)) (Sum.inl x) ↔ x.val = p.val :=
  Iff.rfl

@[simp, grind =]
lemma tightSubcubicGraph_adj_inl_bridge {k ℓ : ℕ} (x : Fin (k + 4 * ℓ)) (b : Fin ℓ) :
    (tightSubcubicGraph k ℓ).Adj (Sum.inl x) (Sum.inr (Sum.inr b)) ↔
      x.val = k + 4 * b.val ∨ x.val = k + 4 * b.val + 3 :=
  Iff.rfl

@[simp, grind =]
lemma tightSubcubicGraph_adj_bridge_inl {k ℓ : ℕ} (b : Fin ℓ) (x : Fin (k + 4 * ℓ)) :
    (tightSubcubicGraph k ℓ).Adj (Sum.inr (Sum.inr b)) (Sum.inl x) ↔
      x.val = k + 4 * b.val ∨ x.val = k + 4 * b.val + 3 :=
  Iff.rfl

@[simp]
lemma tightSubcubicGraph_adj_inr_inr {k ℓ : ℕ} (u v : Fin k ⊕ Fin ℓ) :
    ¬ (tightSubcubicGraph k ℓ).Adj (Sum.inr u) (Sum.inr v) := by
  intro h
  cases u <;> cases v <;> exact h

/-- Arithmetic characterization of adjacency in `cycleGraph m` for `3 ≤ m`. -/
private lemma cycleGraph_adj_val {m : ℕ} (hm : 3 ≤ m) {u v : Fin m} :
    (cycleGraph m).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val + 1 = m) ∨ (v.val = 0 ∧ u.val + 1 = m) := by
  rw [cycleGraph_adj']
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have h1 : (u - v).val = m + u.val - v.val := Fin.coe_sub_iff_lt.mpr huv
    have h2 : (v - u).val = v.val - u.val := Fin.sub_val_of_le (le_of_lt huv)
    rw [h1, h2]
    have hu := u.isLt
    have hv := v.isLt
    have huv' : u.val < v.val := huv
    omega
  · have h0 : (u - u).val = 0 := by
      have : NeZero m := ⟨by omega⟩
      rw [sub_self]
      rfl
    rw [h0]
    omega
  · have h1 : (u - v).val = u.val - v.val := Fin.sub_val_of_le (le_of_lt hvu)
    have h2 : (v - u).val = m + v.val - u.val := Fin.coe_sub_iff_lt.mpr hvu
    rw [h1, h2]
    have hu := u.isLt
    have hv := v.isLt
    have hvu' : v.val < u.val := hvu
    omega

private def prevCycleVert {m : ℕ} (hm : 3 ≤ m) (x : Fin m) : Fin m :=
  ⟨if x.val = 0 then m - 1 else x.val - 1, by have := x.isLt; split_ifs <;> omega⟩

private def nextCycleVert {m : ℕ} (hm : 3 ≤ m) (x : Fin m) : Fin m :=
  ⟨if x.val + 1 = m then 0 else x.val + 1, by have := x.isLt; split_ifs <;> omega⟩

private lemma prevCycleVert_ne_nextCycleVert {m : ℕ} (hm : 3 ≤ m) (x : Fin m) :
    prevCycleVert hm x ≠ nextCycleVert hm x := by
  simp only [ne_eq, Fin.ext_iff, prevCycleVert, nextCycleVert]
  have hx := x.isLt
  split_ifs <;> omega

private lemma cycleGraph_adj_iff_prev_or_next {m : ℕ} (hm : 3 ≤ m) (x y : Fin m) :
    (cycleGraph m).Adj x y ↔ y = prevCycleVert hm x ∨ y = nextCycleVert hm x := by
  rw [cycleGraph_adj_val hm]
  simp only [Fin.ext_iff, prevCycleVert, nextCycleVert]
  have hx := x.isLt
  have hy := y.isLt
  split_ifs <;> omega

/-- For `5 ≤ k + ℓ`, the tightness graph $T_{k,\ell}$ is connected. -/
theorem tightSubcubicGraph_connected {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    (tightSubcubicGraph k ℓ).Connected := by
  let z₀ : Fin (k + 4 * ℓ) := ⟨0, by omega⟩
  let v₀ : TightVert k ℓ := Sum.inl z₀
  let hhom : cycleGraph (k + 4 * ℓ) →g tightSubcubicGraph k ℓ :=
    { toFun := Sum.inl
      map_rel' := fun h ↦ h }
  have hreach_inl : ∀ x : Fin (k + 4 * ℓ), (tightSubcubicGraph k ℓ).Reachable v₀ (Sum.inl x) := by
    intro x
    obtain ⟨w⟩ := preconnected_cycleGraph z₀ x
    exact ⟨w.map hhom⟩
  have hreach : ∀ v : TightVert k ℓ, (tightSubcubicGraph k ℓ).Reachable v₀ v := by
    rintro (x | (p | b))
    · exact hreach_inl x
    · refine (hreach_inl ⟨p.val, by omega⟩).trans (Adj.reachable ?_)
      simp
    · refine (hreach_inl ⟨k + 4 * b.val, by omega⟩).trans (Adj.reachable ?_)
      simp
  have : Nonempty (TightVert k ℓ) := ⟨v₀⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- For `5 ≤ k + ℓ`, the tightness graph $T_{k,\ell}$ is $C_4$-free. -/
theorem tightSubcubicGraph_isC4Free {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    IsC4Free (tightSubcubicGraph k ℓ) := by
  have hm5 : 5 ≤ k + 4 * ℓ := by omega
  have hm3 : 3 ≤ k + 4 * ℓ := by omega
  rw [isC4Free_iff_card_commonNeighbors_le_one]
  intro u v huv
  by_contra hgt
  have htwo : 1 < ((tightSubcubicGraph k ℓ).neighborFinset u ∩
      (tightSubcubicGraph k ℓ).neighborFinset v).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
  simp only [Finset.mem_inter, mem_neighborFinset] at ha hb
  rcases ha with ⟨hua, hva⟩
  rcases hb with ⟨hub, hvb⟩
  rcases u with x | (p | i)
  · rcases v with y | (q | j)
    · have hxy : x.val ≠ y.val := fun h ↦ huv (congrArg Sum.inl (Fin.ext h))
      rcases a with z₁ | (pa | ia) <;> rcases b with z₂ | (pb | ib)
      · have hz : z₁.val ≠ z₂.val := fun h ↦ hab (congrArg Sum.inl (Fin.ext h))
        rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3] at hua hva hub hvb
        have := x.isLt; have := y.isLt; have := z₁.isLt; have := z₂.isLt
        omega
      · simp only [tightSubcubicGraph_adj_inl_pendant] at hub hvb
        omega
      · rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3] at hua hva
        simp only [tightSubcubicGraph_adj_inl_bridge] at hub hvb
        have := x.isLt; have := y.isLt; have := z₁.isLt; have := ib.isLt
        omega
      · simp only [tightSubcubicGraph_adj_inl_pendant] at hua hva
        omega
      · simp only [tightSubcubicGraph_adj_inl_pendant] at hua hva
        omega
      · simp only [tightSubcubicGraph_adj_inl_pendant] at hua hva
        omega
      · rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3] at hub hvb
        simp only [tightSubcubicGraph_adj_inl_bridge] at hua hva
        have := x.isLt; have := y.isLt; have := z₂.isLt; have := ia.isLt
        omega
      · simp only [tightSubcubicGraph_adj_inl_pendant] at hub hvb
        omega
      · have hij : ia.val ≠ ib.val :=
          fun h ↦ hab (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext h))
        simp only [tightSubcubicGraph_adj_inl_bridge] at hua hva hub hvb
        omega
    · rcases a with z₁ | _ <;> rcases b with z₂ | _
      · have hz : z₁.val ≠ z₂.val := fun h ↦ hab (congrArg Sum.inl (Fin.ext h))
        simp only [tightSubcubicGraph_adj_pendant_inl] at hva hvb
        omega
      · exact tightSubcubicGraph_adj_inr_inr _ _ hvb
      · exact tightSubcubicGraph_adj_inr_inr _ _ hva
      · exact tightSubcubicGraph_adj_inr_inr _ _ hva
    · rcases a with z₁ | _ <;> rcases b with z₂ | _
      · have hz : z₁.val ≠ z₂.val := fun h ↦ hab (congrArg Sum.inl (Fin.ext h))
        rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3] at hua hub
        simp only [tightSubcubicGraph_adj_bridge_inl] at hva hvb
        have := x.isLt; have := z₁.isLt; have := z₂.isLt; have := j.isLt
        omega
      · exact tightSubcubicGraph_adj_inr_inr _ _ hvb
      · exact tightSubcubicGraph_adj_inr_inr _ _ hva
      · exact tightSubcubicGraph_adj_inr_inr _ _ hva
  · rcases a with z₁ | _ <;> rcases b with z₂ | _
    · have hz : z₁.val ≠ z₂.val := fun h ↦ hab (congrArg Sum.inl (Fin.ext h))
      simp only [tightSubcubicGraph_adj_pendant_inl] at hua hub
      omega
    · exact tightSubcubicGraph_adj_inr_inr _ _ hub
    · exact tightSubcubicGraph_adj_inr_inr _ _ hua
    · exact tightSubcubicGraph_adj_inr_inr _ _ hua
  · rcases v with y | (q | j)
    · rcases a with z₁ | _ <;> rcases b with z₂ | _
      · have hz : z₁.val ≠ z₂.val := fun h ↦ hab (congrArg Sum.inl (Fin.ext h))
        rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3] at hva hvb
        simp only [tightSubcubicGraph_adj_bridge_inl] at hua hub
        have := y.isLt; have := z₁.isLt; have := z₂.isLt; have := i.isLt
        omega
      · exact tightSubcubicGraph_adj_inr_inr _ _ hub
      · exact tightSubcubicGraph_adj_inr_inr _ _ hua
      · exact tightSubcubicGraph_adj_inr_inr _ _ hua
    · rcases a with z₁ | _ <;> rcases b with z₂ | _
      · have hz : z₁.val ≠ z₂.val := fun h ↦ hab (congrArg Sum.inl (Fin.ext h))
        simp only [tightSubcubicGraph_adj_pendant_inl] at hva hvb
        omega
      · exact tightSubcubicGraph_adj_inr_inr _ _ hvb
      · exact tightSubcubicGraph_adj_inr_inr _ _ hva
      · exact tightSubcubicGraph_adj_inr_inr _ _ hva
    · have hij : i.val ≠ j.val :=
        fun h ↦ huv (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext h))
      rcases a with z₁ | _
      · simp only [tightSubcubicGraph_adj_bridge_inl] at hua hva
        omega
      · exact tightSubcubicGraph_adj_inr_inr _ _ hua

private lemma degree_tightSubcubicGraph_pendant {k ℓ : ℕ} (p : Fin k) :
    (tightSubcubicGraph k ℓ).degree (Sum.inr (Sum.inl p)) = 1 := by
  have heq : (tightSubcubicGraph k ℓ).neighborFinset (Sum.inr (Sum.inl p)) =
      {Sum.inl ⟨p.val, by omega⟩} := by
    ext v
    rcases v with x | (q | b) <;> simp [Fin.ext_iff]
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_singleton]

private lemma degree_tightSubcubicGraph_bridge {k ℓ : ℕ} (b : Fin ℓ) :
    (tightSubcubicGraph k ℓ).degree (Sum.inr (Sum.inr b)) = 2 := by
  have heq : (tightSubcubicGraph k ℓ).neighborFinset (Sum.inr (Sum.inr b)) =
      {Sum.inl ⟨k + 4 * b.val, by omega⟩, Sum.inl ⟨k + 4 * b.val + 3, by omega⟩} := by
    ext v
    rcases v with x | (q | b') <;> simp [Fin.ext_iff]
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_pair]
  simp [Fin.ext_iff]

private lemma degree_tightSubcubicGraph_cycle_lt {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ)
    {x : Fin (k + 4 * ℓ)} (hx : x.val < k) :
    (tightSubcubicGraph k ℓ).degree (Sum.inl x) = 3 := by
  have hm3 : 3 ≤ k + 4 * ℓ := by omega
  let u₁ : TightVert k ℓ := Sum.inl (prevCycleVert hm3 x)
  let u₂ : TightVert k ℓ := Sum.inl (nextCycleVert hm3 x)
  let u₃ : TightVert k ℓ := Sum.inr (Sum.inl ⟨x.val, hx⟩)
  have heq : (tightSubcubicGraph k ℓ).neighborFinset (Sum.inl x) = {u₁, u₂, u₃} := by
    ext v
    rcases v with y | (q | b)
    · simp [u₁, u₂, u₃, cycleGraph_adj_iff_prev_or_next hm3]
    · simp only [mem_neighborFinset, tightSubcubicGraph_adj_inl_pendant, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff, false_or,
        u₁, u₂, u₃]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    · simp only [mem_neighborFinset, tightSubcubicGraph_adj_inl_bridge, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or, iff_false, u₁, u₂, u₃]
      omega
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [u₂, u₃]
  · simp [u₁, u₂, u₃, prevCycleVert_ne_nextCycleVert hm3 x]

private lemma degree_tightSubcubicGraph_cycle_bridgeEnd {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ)
    {x : Fin (k + 4 * ℓ)} (hkx : k ≤ x.val)
    (hr : (x.val - k) % 4 = 0 ∨ (x.val - k) % 4 = 3) :
    (tightSubcubicGraph k ℓ).degree (Sum.inl x) = 3 := by
  have hm3 : 3 ≤ k + 4 * ℓ := by omega
  have hxlt := x.isLt
  let b : Fin ℓ := ⟨(x.val - k) / 4, by omega⟩
  let u₁ : TightVert k ℓ := Sum.inl (prevCycleVert hm3 x)
  let u₂ : TightVert k ℓ := Sum.inl (nextCycleVert hm3 x)
  let u₃ : TightVert k ℓ := Sum.inr (Sum.inr b)
  have heq : (tightSubcubicGraph k ℓ).neighborFinset (Sum.inl x) = {u₁, u₂, u₃} := by
    ext v
    rcases v with y | (q | b')
    · simp [u₁, u₂, u₃, cycleGraph_adj_iff_prev_or_next hm3]
    · simp only [mem_neighborFinset, tightSubcubicGraph_adj_inl_pendant, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or, iff_false, u₁, u₂, u₃]
      have := q.isLt
      omega
    · simp only [mem_neighborFinset, tightSubcubicGraph_adj_inl_bridge, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, Fin.ext_iff, false_or, u₁, u₂, u₃, b]
      omega
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [u₂, u₃]
  · simp [u₁, u₂, u₃, prevCycleVert_ne_nextCycleVert hm3 x]

private lemma degree_tightSubcubicGraph_cycle_bridgeMid {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ)
    {x : Fin (k + 4 * ℓ)} (hkx : k ≤ x.val)
    (hr : (x.val - k) % 4 = 1 ∨ (x.val - k) % 4 = 2) :
    (tightSubcubicGraph k ℓ).degree (Sum.inl x) = 2 := by
  have hm3 : 3 ≤ k + 4 * ℓ := by omega
  let u₁ : TightVert k ℓ := Sum.inl (prevCycleVert hm3 x)
  let u₂ : TightVert k ℓ := Sum.inl (nextCycleVert hm3 x)
  have heq : (tightSubcubicGraph k ℓ).neighborFinset (Sum.inl x) = {u₁, u₂} := by
    ext v
    rcases v with y | (q | b')
    · simp [u₁, u₂, cycleGraph_adj_iff_prev_or_next hm3]
    · simp only [mem_neighborFinset, tightSubcubicGraph_adj_inl_pendant, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, or_self, iff_false, u₁, u₂]
      have := q.isLt
      omega
    · simp only [mem_neighborFinset, tightSubcubicGraph_adj_inl_bridge, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, or_self, iff_false, u₁, u₂]
      omega
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_pair]
  simp [u₁, u₂, prevCycleVert_ne_nextCycleVert hm3 x]

private lemma degree_tightSubcubicGraph_pos_and_le_three {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ)
    (v : TightVert k ℓ) :
    1 ≤ (tightSubcubicGraph k ℓ).degree v ∧ (tightSubcubicGraph k ℓ).degree v ≤ 3 := by
  rcases v with x | (p | b)
  · by_cases hx : x.val < k
    · rw [degree_tightSubcubicGraph_cycle_lt hkℓ hx]; omega
    · push Not at hx
      rcases (by omega : ((x.val - k) % 4 = 0 ∨ (x.val - k) % 4 = 3) ∨
          ((x.val - k) % 4 = 1 ∨ (x.val - k) % 4 = 2)) with hr | hr
      · rw [degree_tightSubcubicGraph_cycle_bridgeEnd hkℓ hx hr]; omega
      · rw [degree_tightSubcubicGraph_cycle_bridgeMid hkℓ hx hr]; omega
  · rw [degree_tightSubcubicGraph_pendant]; omega
  · rw [degree_tightSubcubicGraph_bridge]; omega

/-- For `5 ≤ k + ℓ`, the tightness graph $T_{k,\ell}$ is subcubic. -/
theorem tightSubcubicGraph_isSubcubic {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    IsSubcubic (tightSubcubicGraph k ℓ) :=
  (isSubcubic_def _).mpr fun v ↦ (degree_tightSubcubicGraph_pos_and_le_three hkℓ v).2

/-- For `5 ≤ k + ℓ`, $n_0(T_{k,\ell}) = 0$. -/
theorem tightSubcubicGraph_countDegree_zero {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    (tightSubcubicGraph k ℓ).countDegree 0 = 0 := by
  rw [countDegree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_degreeEqFinset] at hv
  have := (degree_tightSubcubicGraph_pos_and_le_three hkℓ v).1
  omega

/-- For `5 ≤ k + ℓ`, $n_1(T_{k,\ell}) = k$. -/
theorem tightSubcubicGraph_countDegree_one {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    (tightSubcubicGraph k ℓ).countDegree 1 = k := by
  let emb : Fin k ↪ TightVert k ℓ :=
    ⟨fun p ↦ Sum.inr (Sum.inl p), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  have heq : (tightSubcubicGraph k ℓ).degreeEqFinset 1 = Finset.univ.map emb := by
    ext v
    simp only [mem_degreeEqFinset, Finset.mem_map, Finset.mem_univ, true_and]
    rcases v with x | (p | b)
    · constructor
      · intro hd
        by_cases hx : x.val < k
        · rw [degree_tightSubcubicGraph_cycle_lt hkℓ hx] at hd; omega
        · push Not at hx
          rcases (by omega : ((x.val - k) % 4 = 0 ∨ (x.val - k) % 4 = 3) ∨
              ((x.val - k) % 4 = 1 ∨ (x.val - k) % 4 = 2)) with hr | hr
          · rw [degree_tightSubcubicGraph_cycle_bridgeEnd hkℓ hx hr] at hd; omega
          · rw [degree_tightSubcubicGraph_cycle_bridgeMid hkℓ hx hr] at hd; omega
      · rintro ⟨_, h⟩; cases h
    · simp only [degree_tightSubcubicGraph_pendant, true_iff]
      exact ⟨p, rfl⟩
    · simp only [degree_tightSubcubicGraph_bridge, OfNat.ofNat_ne_one, false_iff]
      rintro ⟨_, h⟩
      cases h
  rw [countDegree_def, heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For `5 ≤ k + ℓ`, $n_2(T_{k,\ell}) = 3 \ell$. -/
theorem tightSubcubicGraph_countDegree_two {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    (tightSubcubicGraph k ℓ).countDegree 2 = 3 * ℓ := by
  let e₀ : Fin ℓ ↪ TightVert k ℓ :=
    ⟨fun b ↦ Sum.inr (Sum.inr b), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  let e₁ : Fin ℓ ↪ TightVert k ℓ :=
    ⟨fun b ↦ Sum.inl ⟨k + 4 * b.val + 1, by omega⟩, fun b₁ b₂ h ↦ by
      have := congrArg Fin.val (Sum.inl.inj h)
      dsimp only at this
      exact Fin.ext (by omega)⟩
  let e₂ : Fin ℓ ↪ TightVert k ℓ :=
    ⟨fun b ↦ Sum.inl ⟨k + 4 * b.val + 2, by omega⟩, fun b₁ b₂ h ↦ by
      have := congrArg Fin.val (Sum.inl.inj h)
      dsimp only at this
      exact Fin.ext (by omega)⟩
  let A₀ : Finset (TightVert k ℓ) := Finset.univ.map e₀
  let A₁ : Finset (TightVert k ℓ) := Finset.univ.map e₁
  let A₂ : Finset (TightVert k ℓ) := Finset.univ.map e₂
  have heq : (tightSubcubicGraph k ℓ).degreeEqFinset 2 = A₀ ∪ A₁ ∪ A₂ := by
    ext v
    simp only [mem_degreeEqFinset, A₀, A₁, A₂, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      true_and]
    rcases v with x | (p | b)
    · constructor
      · intro hd
        by_cases hx : x.val < k
        · rw [degree_tightSubcubicGraph_cycle_lt hkℓ hx] at hd; omega
        · push Not at hx
          have hxlt := x.isLt
          rcases (by omega : ((x.val - k) % 4 = 0 ∨ (x.val - k) % 4 = 3) ∨
              (x.val - k) % 4 = 1 ∨ (x.val - k) % 4 = 2) with hr | hr | hr
          · rw [degree_tightSubcubicGraph_cycle_bridgeEnd hkℓ hx hr] at hd; omega
          · refine Or.inl (Or.inr ⟨⟨(x.val - k) / 4, by omega⟩, ?_⟩)
            change Sum.inl ⟨k + 4 * ((x.val - k) / 4) + 1, _⟩ = Sum.inl x
            simp only [Sum.inl.injEq, Fin.ext_iff]; omega
          · refine Or.inr ⟨⟨(x.val - k) / 4, by omega⟩, ?_⟩
            change Sum.inl ⟨k + 4 * ((x.val - k) / 4) + 2, _⟩ = Sum.inl x
            simp only [Sum.inl.injEq, Fin.ext_iff]; omega
      · rintro ((⟨b, h⟩ | ⟨b, h⟩) | ⟨b, h⟩)
        · cases h
        · have hval : x.val = k + 4 * b.val + 1 := congrArg Fin.val (Sum.inl.inj h.symm)
          exact degree_tightSubcubicGraph_cycle_bridgeMid hkℓ (by omega) (Or.inl (by omega))
        · have hval : x.val = k + 4 * b.val + 2 := congrArg Fin.val (Sum.inl.inj h.symm)
          exact degree_tightSubcubicGraph_cycle_bridgeMid hkℓ (by omega) (Or.inr (by omega))
    · simp only [degree_tightSubcubicGraph_pendant]
      constructor
      · omega
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> cases h
    · simp only [degree_tightSubcubicGraph_bridge, true_iff]
      exact Or.inl (Or.inl ⟨b, rfl⟩)
  have hd01 : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro v hv₀ hv₁
    simp only [A₀, A₁, Finset.mem_map, Finset.mem_univ, true_and] at hv₀ hv₁
    rcases hv₀ with ⟨_, rfl⟩
    rcases hv₁ with ⟨_, h⟩
    cases h
  have hd012 : Disjoint (A₀ ∪ A₁) A₂ := by
    rw [Finset.disjoint_left]
    intro v hv01 hv₂
    simp only [Finset.mem_union, A₀, A₁, A₂, Finset.mem_map, Finset.mem_univ, true_and] at hv01 hv₂
    rcases hv₂ with ⟨b₂, rfl⟩
    rcases hv01 with ⟨_, h⟩ | ⟨b₁, h⟩
    · cases h
    · have := congrArg Fin.val (Sum.inl.inj h)
      dsimp only at this
      omega
  rw [countDegree_def, heq, Finset.card_union_of_disjoint hd012,
    Finset.card_union_of_disjoint hd01]
  simp [A₀, A₁, A₂]
  omega

/-- For `5 ≤ k + ℓ`, $n_3(T_{k,\ell}) = k + 2 \ell$. -/
theorem tightSubcubicGraph_countDegree_three {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    (tightSubcubicGraph k ℓ).countDegree 3 = k + 2 * ℓ := by
  have hsum := sum_countDegree_eq_card (tightSubcubicGraph k ℓ)
    ((isSubcubic_def _).mp (tightSubcubicGraph_isSubcubic hkℓ))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    tightSubcubicGraph_countDegree_zero hkℓ, tightSubcubicGraph_countDegree_one hkℓ,
    tightSubcubicGraph_countDegree_two hkℓ, Fintype.card_sum, Fintype.card_fin] at hsum
  omega

/-- Explicit independent dominating finset of cardinality `k + 2 * ℓ` in $T_{k,\ell}$, consisting
of all `k` pendant vertices, all `ℓ` bridge vertices, and the `ℓ` cycle vertices at positions
`k + 4 * i + 1`. -/
private def tightWitnessFinset (k ℓ : ℕ) : Finset (TightVert k ℓ) :=
  let ep : Fin k ↪ TightVert k ℓ :=
    ⟨fun p ↦ Sum.inr (Sum.inl p), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let eb : Fin ℓ ↪ TightVert k ℓ :=
    ⟨fun b ↦ Sum.inr (Sum.inr b), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  let ec : Fin ℓ ↪ TightVert k ℓ :=
    ⟨fun b ↦ Sum.inl ⟨k + 4 * b.val + 1, by omega⟩, fun _ _ h ↦ by
      have := congrArg Fin.val (Sum.inl.inj h)
      dsimp only at this
      exact Fin.ext (by omega)⟩
  Finset.univ.map ep ∪ Finset.univ.map eb ∪ Finset.univ.map ec

private lemma mem_tightWitnessFinset {k ℓ : ℕ} (v : TightVert k ℓ) :
    v ∈ tightWitnessFinset k ℓ ↔
      (∃ p : Fin k, v = Sum.inr (Sum.inl p)) ∨
        (∃ b : Fin ℓ, v = Sum.inr (Sum.inr b)) ∨
        (∃ b : Fin ℓ, v = Sum.inl ⟨k + 4 * b.val + 1, by omega⟩) := by
  unfold tightWitnessFinset
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨p, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩)
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr (Or.inl ⟨b, rfl⟩)
    · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · rintro (⟨p, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact Or.inl (Or.inl ⟨p, rfl⟩)
    · exact Or.inl (Or.inr ⟨b, rfl⟩)
    · exact Or.inr ⟨b, rfl⟩

private lemma card_tightWitnessFinset (k ℓ : ℕ) :
    (tightWitnessFinset k ℓ).card = k + 2 * ℓ := by
  dsimp only [tightWitnessFinset]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp; omega
  · rw [Finset.disjoint_left]
    intro v h₁ h₂
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at h₁ h₂
    rcases h₁ with ⟨_, rfl⟩
    rcases h₂ with ⟨_, h⟩
    cases h
  · rw [Finset.disjoint_left]
    intro v h₁₂ h₃
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and] at h₁₂ h₃
    rcases h₃ with ⟨_, rfl⟩
    rcases h₁₂ with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

private lemma isIndepDominatingSet_tightWitnessFinset {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    (tightSubcubicGraph k ℓ).IsIndepDominatingSet
      ((tightWitnessFinset k ℓ : Finset (TightVert k ℓ)) : Set (TightVert k ℓ)) := by
  have hm3 : 3 ≤ k + 4 * ℓ := by omega
  refine ⟨fun u hu v hv huv hadj ↦ ?_, fun u hu ↦ ?_⟩
  · rw [Finset.mem_coe, mem_tightWitnessFinset] at hu hv
    rcases hu with ⟨p₁, rfl⟩ | ⟨b₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
      rcases hv with ⟨p₂, rfl⟩ | ⟨b₂, rfl⟩ | ⟨b₂, rfl⟩
    · exact tightSubcubicGraph_adj_inr_inr _ _ hadj
    · exact tightSubcubicGraph_adj_inr_inr _ _ hadj
    · simp only [tightSubcubicGraph_adj_pendant_inl] at hadj
      have := p₁.isLt; omega
    · exact tightSubcubicGraph_adj_inr_inr _ _ hadj
    · exact tightSubcubicGraph_adj_inr_inr _ _ hadj
    · simp only [tightSubcubicGraph_adj_bridge_inl] at hadj
      omega
    · simp only [tightSubcubicGraph_adj_inl_pendant] at hadj
      have := p₂.isLt; omega
    · simp only [tightSubcubicGraph_adj_inl_bridge] at hadj
      omega
    · have hbne : b₁.val ≠ b₂.val :=
        fun h ↦ huv (by rw [Fin.ext h])
      rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3] at hadj
      dsimp only at hadj
      have := b₁.isLt; have := b₂.isLt
      omega
  · rw [Finset.mem_coe, mem_tightWitnessFinset] at hu
    rcases u with x | (p | b)
    · by_cases hx : x.val < k
      · refine ⟨Sum.inr (Sum.inl ⟨x.val, hx⟩), ?_, by simp⟩
        rw [Finset.mem_coe, mem_tightWitnessFinset]
        exact Or.inl ⟨⟨x.val, hx⟩, rfl⟩
      · push Not at hx
        have hxlt := x.isLt
        let b : Fin ℓ := ⟨(x.val - k) / 4, by omega⟩
        rcases (by omega : (x.val - k) % 4 = 0 ∨ (x.val - k) % 4 = 1 ∨
            (x.val - k) % 4 = 2 ∨ (x.val - k) % 4 = 3) with r0 | r1 | r2 | r3
        · refine ⟨Sum.inr (Sum.inr b), ?_, ?_⟩
          · rw [Finset.mem_coe, mem_tightWitnessFinset]
            exact Or.inr (Or.inl ⟨b, rfl⟩)
          · simp only [tightSubcubicGraph_adj_inl_bridge, b]; omega
        · exfalso
          apply hu
          refine Or.inr (Or.inr ⟨b, ?_⟩)
          simp only [Sum.inl.injEq, Fin.ext_iff, b]; omega
        · refine ⟨Sum.inl ⟨k + 4 * b.val + 1, by omega⟩, ?_, ?_⟩
          · rw [Finset.mem_coe, mem_tightWitnessFinset]
            exact Or.inr (Or.inr ⟨b, rfl⟩)
          · rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3]
            simp only [b]; omega
        · refine ⟨Sum.inr (Sum.inr b), ?_, ?_⟩
          · rw [Finset.mem_coe, mem_tightWitnessFinset]
            exact Or.inr (Or.inl ⟨b, rfl⟩)
          · simp only [tightSubcubicGraph_adj_inl_bridge, b]; omega
    · exact False.elim (hu (Or.inl ⟨p, rfl⟩))
    · exact False.elim (hu (Or.inr (Or.inl ⟨b, rfl⟩)))

private def tightPendantPair (k ℓ : ℕ) (p : Fin k) : Finset (TightVert k ℓ) :=
  {Sum.inl ⟨p.val, by omega⟩, Sum.inr (Sum.inl p)}

private def tightBridgeGadget (k ℓ : ℕ) (b : Fin ℓ) : Finset (TightVert k ℓ) :=
  {Sum.inl ⟨k + 4 * b.val, by omega⟩,
   Sum.inl ⟨k + 4 * b.val + 1, by omega⟩,
   Sum.inl ⟨k + 4 * b.val + 2, by omega⟩,
   Sum.inl ⟨k + 4 * b.val + 3, by omega⟩,
   Sum.inr (Sum.inr b)}

private lemma one_le_card_inter_pendantPair {k ℓ : ℕ} {S : Finset (TightVert k ℓ)}
    (hdom : (tightSubcubicGraph k ℓ).IsDominatingSet (S : Set (TightVert k ℓ))) (p : Fin k) :
    1 ≤ (S ∩ tightPendantPair k ℓ p).card := by
  refine Finset.card_pos.mpr ?_
  by_cases hp : Sum.inr (Sum.inl p) ∈ S
  · exact ⟨Sum.inr (Sum.inl p), Finset.mem_inter.mpr ⟨hp, by simp [tightPendantPair]⟩⟩
  · obtain ⟨v, hvS, hadj⟩ := hdom _ hp
    rcases v with x | _
    · simp only [tightSubcubicGraph_adj_pendant_inl] at hadj
      refine ⟨Sum.inl x, Finset.mem_inter.mpr ⟨hvS, ?_⟩⟩
      simp [tightPendantPair, Fin.ext_iff, hadj]
    · exact False.elim (tightSubcubicGraph_adj_inr_inr _ _ hadj)

private lemma mem_closedDom_in_gadget {k ℓ : ℕ} {S : Finset (TightVert k ℓ)}
    (hdom : (tightSubcubicGraph k ℓ).IsDominatingSet (S : Set (TightVert k ℓ)))
    (u : TightVert k ℓ) :
    ∃ w ∈ S, w = u ∨ (tightSubcubicGraph k ℓ).Adj u w := by
  by_cases hu : u ∈ S
  · exact ⟨u, hu, Or.inl rfl⟩
  · obtain ⟨w, hw, hadj⟩ := hdom u hu
    exact ⟨w, hw, Or.inr hadj⟩

private lemma two_le_card_inter_bridgeGadget {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ)
    {S : Finset (TightVert k ℓ)}
    (hdom : (tightSubcubicGraph k ℓ).IsDominatingSet (S : Set (TightVert k ℓ))) (b : Fin ℓ) :
    2 ≤ (S ∩ tightBridgeGadget k ℓ b).card := by
  have hm3 : 3 ≤ k + 4 * ℓ := by omega
  have hblt := b.isLt
  obtain ⟨w₀, hw₀S, hw₀rel⟩ := mem_closedDom_in_gadget hdom (Sum.inr (Sum.inr b))
  obtain ⟨w₁, hw₁S, hw₁rel⟩ :=
    mem_closedDom_in_gadget hdom (Sum.inl ⟨k + 4 * b.val + 1, by omega⟩)
  obtain ⟨w₂, hw₂S, hw₂rel⟩ :=
    mem_closedDom_in_gadget hdom (Sum.inl ⟨k + 4 * b.val + 2, by omega⟩)
  have hw₀G : w₀ ∈ tightBridgeGadget k ℓ b := by
    rcases hw₀rel with rfl | hadj
    · simp [tightBridgeGadget]
    · rcases w₀ with x | _
      · simp only [tightSubcubicGraph_adj_bridge_inl] at hadj
        simp only [tightBridgeGadget, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Fin.ext_iff, reduceCtorEq, or_false]
        omega
      · exact False.elim (tightSubcubicGraph_adj_inr_inr _ _ hadj)
  have hw₁G : w₁ ∈ tightBridgeGadget k ℓ b := by
    rcases hw₁rel with rfl | hadj
    · simp [tightBridgeGadget]
    · rcases w₁ with x | (q | b')
      · rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3] at hadj
        dsimp only at hadj
        simp only [tightBridgeGadget, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Fin.ext_iff, reduceCtorEq, or_false]
        have := x.isLt; omega
      · simp only [tightSubcubicGraph_adj_inl_pendant] at hadj
        have := q.isLt; omega
      · simp only [tightSubcubicGraph_adj_inl_bridge] at hadj
        omega
  have hw₂G : w₂ ∈ tightBridgeGadget k ℓ b := by
    rcases hw₂rel with rfl | hadj
    · simp [tightBridgeGadget]
    · rcases w₂ with x | (q | b')
      · rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3] at hadj
        dsimp only at hadj
        simp only [tightBridgeGadget, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Fin.ext_iff, reduceCtorEq, or_false]
        have := x.isLt; omega
      · simp only [tightSubcubicGraph_adj_inl_pendant] at hadj
        have := q.isLt; omega
      · simp only [tightSubcubicGraph_adj_inl_bridge] at hadj
        omega
  by_contra hlt
  have hle1 : (S ∩ tightBridgeGadget k ℓ b).card ≤ 1 := by omega
  have hmem₀ : w₀ ∈ S ∩ tightBridgeGadget k ℓ b := Finset.mem_inter.mpr ⟨hw₀S, hw₀G⟩
  have hmem₁ : w₁ ∈ S ∩ tightBridgeGadget k ℓ b := Finset.mem_inter.mpr ⟨hw₁S, hw₁G⟩
  have hmem₂ : w₂ ∈ S ∩ tightBridgeGadget k ℓ b := Finset.mem_inter.mpr ⟨hw₂S, hw₂G⟩
  have heq₁ : w₁ = w₀ := Finset.card_le_one.mp hle1 w₁ hmem₁ w₀ hmem₀
  have heq₂ : w₂ = w₀ := Finset.card_le_one.mp hle1 w₂ hmem₂ w₀ hmem₀
  rw [heq₁] at hw₁rel
  rw [heq₂] at hw₂rel
  rcases w₀ with x | (q | b')
  · have h₀ : x.val = k + 4 * b.val ∨ x.val = k + 4 * b.val + 3 := by
      rcases hw₀rel with h | hadj
      · exact absurd h (by simp)
      · exact hadj
    have h₁ : x.val = k + 4 * b.val ∨ x.val = k + 4 * b.val + 1 ∨ x.val = k + 4 * b.val + 2 := by
      rcases hw₁rel with h | hadj
      · have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
      · rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3] at hadj
        dsimp only at hadj; have := x.isLt; omega
    have h₂ : x.val = k + 4 * b.val + 1 ∨ x.val = k + 4 * b.val + 2 ∨
        x.val = k + 4 * b.val + 3 := by
      rcases hw₂rel with h | hadj
      · have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
      · rw [tightSubcubicGraph_adj_inl_inl, cycleGraph_adj_val hm3] at hadj
        dsimp only at hadj; have := x.isLt; omega
    omega
  · rcases hw₀rel with h | hadj
    · exact absurd h (by simp)
    · exact tightSubcubicGraph_adj_inr_inr _ _ hadj
  · rcases hw₁rel with h | hadj
    · exact absurd h (by simp)
    · simp only [tightSubcubicGraph_adj_inl_bridge] at hadj
      omega

private lemma card_ge_of_isDominatingSet_tightSubcubicGraph {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ)
    {S : Finset (TightVert k ℓ)}
    (hdom : (tightSubcubicGraph k ℓ).IsDominatingSet (S : Set (TightVert k ℓ))) :
    k + 2 * ℓ ≤ S.card := by
  let UP : Finset (TightVert k ℓ) :=
    Finset.univ.biUnion fun p : Fin k ↦ S ∩ tightPendantPair k ℓ p
  let UB : Finset (TightVert k ℓ) :=
    Finset.univ.biUnion fun b : Fin ℓ ↦ S ∩ tightBridgeGadget k ℓ b
  have hsub : UP ∪ UB ⊆ S := by
    intro v hv
    simp only [UP, UB, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_inter, true_and] at hv
    rcases hv with ⟨_, hvS, _⟩ | ⟨_, hvS, _⟩ <;> exact hvS
  have hdisjP : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun p ↦ S ∩ tightPendantPair k ℓ p) := by
    intro p₁ _ p₂ _ hp
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    have h₁ := (Finset.mem_inter.mp hv₁).2
    have h₂ := (Finset.mem_inter.mp hv₂).2
    simp only [tightPendantPair, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with h | h
    · simp only [Sum.inl.injEq, Fin.ext_iff] at h
      exact hp (Fin.ext h)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact hp (Sum.inl.inj (Sum.inr.inj h))
  have hdisjB : ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint
      (fun b ↦ S ∩ tightBridgeGadget k ℓ b) := by
    intro b₁ _ b₂ _ hb
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    have h₁ := (Finset.mem_inter.mp hv₁).2
    have h₂ := (Finset.mem_inter.mp hv₂).2
    have hbne : b₁.val ≠ b₂.val := fun h ↦ hb (Fin.ext h)
    rcases v with x | (p | b)
    · simp only [tightBridgeGadget, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Fin.ext_iff, reduceCtorEq, or_false] at h₁ h₂
      omega
    · simp [tightBridgeGadget] at h₁
    · simp only [tightBridgeGadget, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        Sum.inr.injEq, false_or] at h₁ h₂
      exact hb (h₁.symm.trans h₂)
  have hdisjPB : Disjoint UP UB := by
    rw [Finset.disjoint_left]
    intro v hvP hvB
    simp only [UP, UB, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and] at hvP hvB
    rcases hvP with ⟨p, _, hp⟩
    rcases hvB with ⟨b, _, hb⟩
    have hplt := p.isLt
    rcases v with x | (q | b')
    · simp only [tightPendantPair, tightBridgeGadget, Finset.mem_insert, Finset.mem_singleton,
        Sum.inl.injEq, Fin.ext_iff, reduceCtorEq, or_false] at hp hb
      omega
    · simp [tightBridgeGadget] at hb
    · simp [tightPendantPair] at hp
  have hcardP : k ≤ UP.card := by
    rw [Finset.card_biUnion hdisjP]
    have hle : ∑ _p : Fin k, 1 ≤ ∑ p : Fin k, (S ∩ tightPendantPair k ℓ p).card :=
      Finset.sum_le_sum fun p _ ↦ one_le_card_inter_pendantPair hdom p
    simpa using hle
  have hcardB : 2 * ℓ ≤ UB.card := by
    rw [Finset.card_biUnion hdisjB]
    have hle : ∑ _b : Fin ℓ, 2 ≤ ∑ b : Fin ℓ, (S ∩ tightBridgeGadget k ℓ b).card :=
      Finset.sum_le_sum fun b _ ↦ two_le_card_inter_bridgeGadget hkℓ hdom b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hcardU := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisjPB] at hcardU
  omega

/-- For `5 ≤ k + ℓ`, $\gamma(T_{k,\ell}) = k + 2 \ell$. -/
theorem tightSubcubicGraph_dominationNumber {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    (tightSubcubicGraph k ℓ).dominationNumber = k + 2 * ℓ := by
  refine le_antisymm ?_ ?_
  · exact ((tightSubcubicGraph k ℓ).dominationNumber_le_of_isDominatingSet
      (isIndepDominatingSet_tightWitnessFinset hkℓ).isDominatingSet).trans_eq
      (card_tightWitnessFinset k ℓ)
  · obtain ⟨S, hS, hcard⟩ :=
      (tightSubcubicGraph k ℓ).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    exact card_ge_of_isDominatingSet_tightSubcubicGraph hkℓ hS

/-- For `5 ≤ k + ℓ`, $i(T_{k,\ell}) = k + 2 \ell$. -/
theorem tightSubcubicGraph_indepDominationNumber {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    (tightSubcubicGraph k ℓ).indepDominationNumber = k + 2 * ℓ := by
  refine le_antisymm ?_ ?_
  · exact ((tightSubcubicGraph k ℓ).indepDominationNumber_le_of_isIndepDominatingSet
      (isIndepDominatingSet_tightWitnessFinset hkℓ)).trans_eq (card_tightWitnessFinset k ℓ)
  · rw [← tightSubcubicGraph_dominationNumber hkℓ]
    exact (tightSubcubicGraph k ℓ).dominationNumber_le_indepDominationNumber

/-- For `5 ≤ k + ℓ`, the total subcubic vertex weight of $T_{k,\ell}$ is `14 * (k + 2 * ℓ)`. -/
theorem tightSubcubicGraph_graphWeight {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    graphWeight (tightSubcubicGraph k ℓ) = 14 * (k + 2 * ℓ) := by
  rw [graphWeight_eq_sum_countDegree _ (tightSubcubicGraph_isSubcubic hkℓ),
    tightSubcubicGraph_countDegree_zero hkℓ, tightSubcubicGraph_countDegree_one hkℓ,
    tightSubcubicGraph_countDegree_two hkℓ, tightSubcubicGraph_countDegree_three hkℓ]
  ring

/-- For `5 ≤ k + ℓ`, $T_{k,\ell}$ achieves exact equality $14 i(T_{k,\ell}) = w(T_{k,\ell})$. -/
theorem tightSubcubicGraph_tightness {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    14 * (tightSubcubicGraph k ℓ).indepDominationNumber =
      graphWeight (tightSubcubicGraph k ℓ) := by
  rw [tightSubcubicGraph_indepDominationNumber hkℓ, tightSubcubicGraph_graphWeight hkℓ]

/-- For `5 ≤ k + ℓ`, $T_{k,\ell}$ achieves exact equality in the degree-count subcubic bound. -/
theorem tightSubcubicGraph_tightness_countDegree {k ℓ : ℕ} (hkℓ : 5 ≤ k + ℓ) :
    14 * (tightSubcubicGraph k ℓ).indepDominationNumber =
      14 * (tightSubcubicGraph k ℓ).countDegree 0 +
        9 * (tightSubcubicGraph k ℓ).countDegree 1 +
        6 * (tightSubcubicGraph k ℓ).countDegree 2 +
        5 * (tightSubcubicGraph k ℓ).countDegree 3 := by
  rw [tightSubcubicGraph_tightness hkℓ,
    graphWeight_eq_sum_countDegree _ (tightSubcubicGraph_isSubcubic hkℓ)]

end InfiniteFamily

/-! ### 3. Connected $14$-Vertex Cubic Girth-$5$ Tightness Graph -/

section CubicFourteen

/-- Symmetric $7$-chord matching on `Fin 14` given by the pairs
`{0, 4}`, `{1, 9}`, `{2, 11}`, `{3, 7}`, `{5, 12}`, `{6, 10}`, and `{8, 13}`. -/
def cubicFourteenChord (u v : Fin 14) : Prop :=
  (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
  (u = 1 ∧ v = 9) ∨ (u = 9 ∧ v = 1) ∨
  (u = 2 ∧ v = 11) ∨ (u = 11 ∧ v = 2) ∨
  (u = 3 ∧ v = 7) ∨ (u = 7 ∧ v = 3) ∨
  (u = 5 ∧ v = 12) ∨ (u = 12 ∧ v = 5) ∨
  (u = 6 ∧ v = 10) ∨ (u = 10 ∧ v = 6) ∨
  (u = 8 ∧ v = 13) ∨ (u = 13 ∧ v = 8)

lemma cubicFourteenChord_def (u v : Fin 14) :
    cubicFourteenChord u v ↔
      (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
      (u = 1 ∧ v = 9) ∨ (u = 9 ∧ v = 1) ∨
      (u = 2 ∧ v = 11) ∨ (u = 11 ∧ v = 2) ∨
      (u = 3 ∧ v = 7) ∨ (u = 7 ∧ v = 3) ∨
      (u = 5 ∧ v = 12) ∨ (u = 12 ∧ v = 5) ∨
      (u = 6 ∧ v = 10) ∨ (u = 10 ∧ v = 6) ∨
      (u = 8 ∧ v = 13) ∨ (u = 13 ∧ v = 8) := Iff.rfl

instance instDecidableRelCubicFourteenChord : DecidableRel cubicFourteenChord :=
  fun u v ↦ by rw [cubicFourteenChord_def]; infer_instance

private lemma cubicFourteenChord_symm {u v : Fin 14} (h : cubicFourteenChord u v) :
    cubicFourteenChord v u := by
  revert u v; decide

private lemma cubicFourteenChord_irrefl (u : Fin 14) : ¬ cubicFourteenChord u u := by
  revert u; decide

/-- The $14$-vertex connected cubic girth-$5$ tightness graph formed by uniting `cycleGraph 14`
with the $7$-chord perfect matching `cubicFourteenChord`. -/
def cubicFourteenGraph : SimpleGraph (Fin 14) where
  Adj u v := (cycleGraph 14).Adj u v ∨ cubicFourteenChord u v
  symm := ⟨fun _ _ h ↦ h.imp (fun hc ↦ hc.symm) fun hm ↦ cubicFourteenChord_symm hm⟩
  loopless := ⟨fun u h ↦ h.elim ((cycleGraph 14).loopless.irrefl u) (cubicFourteenChord_irrefl u)⟩

lemma cubicFourteenGraph_def :
    cubicFourteenGraph.Adj = fun u v ↦ (cycleGraph 14).Adj u v ∨ cubicFourteenChord u v := by
  rfl

@[simp, grind =]
lemma cubicFourteenGraph_adj (u v : Fin 14) :
    cubicFourteenGraph.Adj u v ↔ (cycleGraph 14).Adj u v ∨ cubicFourteenChord u v :=
  Iff.rfl

instance instDecidableRelCubicFourteenGraphAdj : DecidableRel cubicFourteenGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((cycleGraph 14).Adj u v ∨ cubicFourteenChord u v))

/-- `cubicFourteenGraph` is connected. -/
theorem cubicFourteenGraph_connected : cubicFourteenGraph.Connected :=
  (connected_cycleGraph_add_one (n := 13)).mono fun _ _ h ↦ Or.inl h

/-- `cubicFourteenGraph` is cubic ($3$-regular). -/
theorem cubicFourteenGraph_isCubic : IsCubic cubicFourteenGraph := by
  rw [isCubic_def]
  intro v
  rw [← card_neighborFinset_eq_degree]
  revert v
  decide

/-- `cubicFourteenGraph` is subcubic. -/
theorem cubicFourteenGraph_isSubcubic : IsSubcubic cubicFourteenGraph :=
  cubicFourteenGraph_isCubic.isSubcubic

private lemma cubicFourteenGraph_disjoint_neighborFinset_of_adj :
    ∀ u v : Fin 14, cubicFourteenGraph.Adj u v →
      Disjoint (cubicFourteenGraph.neighborFinset u) (cubicFourteenGraph.neighborFinset v) := by
  decide

/-- `cubicFourteenGraph` is triangle-free (`CliqueFree 3`). -/
theorem cubicFourteenGraph_cliqueFree_three : cubicFourteenGraph.CliqueFree 3 := by
  intro s hs
  rw [is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := hs
  exact Finset.disjoint_left.mp (cubicFourteenGraph_disjoint_neighborFinset_of_adj a b hab)
    ((mem_neighborFinset _ _ _).mpr hac) ((mem_neighborFinset _ _ _).mpr hbc)

/-- `cubicFourteenGraph` is $C_4$-free. -/
theorem cubicFourteenGraph_isC4Free : IsC4Free cubicFourteenGraph := by
  rw [isC4Free_iff_card_commonNeighbors_le_one]
  decide

/-- Explicit $5$-cycle `0 - 1 - 2 - 3 - 4 - 0` in `cubicFourteenGraph`. -/
private def cubicFourteenFiveCycle : cubicFourteenGraph.Walk 0 0 :=
  Walk.cons (by decide : cubicFourteenGraph.Adj 0 1)
    (Walk.cons (by decide : cubicFourteenGraph.Adj 1 2)
      (Walk.cons (by decide : cubicFourteenGraph.Adj 2 3)
        (Walk.cons (by decide : cubicFourteenGraph.Adj 3 4)
          (Walk.cons (by decide : cubicFourteenGraph.Adj 4 0) Walk.nil))))

private lemma isCycle_cubicFourteenFiveCycle : cubicFourteenFiveCycle.IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, by simp [cubicFourteenFiveCycle], ?_⟩
  · rw [Walk.isTrail_def]
    decide
  · decide

/-- `cubicFourteenGraph` has girth `5`. -/
theorem cubicFourteenGraph_girth : cubicFourteenGraph.girth = 5 := by
  have hle : cubicFourteenGraph.girth ≤ 5 := by
    have := isCycle_cubicFourteenFiveCycle.girth_le_length
    simpa [cubicFourteenFiveCycle] using this
  have hnot_acyc : ¬ cubicFourteenGraph.IsAcyclic :=
    fun h ↦ h _ isCycle_cubicFourteenFiveCycle
  obtain ⟨a, w, hw, hg⟩ := exists_girth_eq_length.mpr hnot_acyc
  have h3 : 3 ≤ w.length := hw.three_le_length
  refine le_antisymm hle ?_
  rw [hg]
  by_contra hlt
  have h34 : w.length = 3 ∨ w.length = 4 := by omega
  rcases h34 with hlen3 | hlen4
  · let u := w.getVert 0
    let v := w.getVert 1
    let z := w.getVert 2
    have huv : cubicFourteenGraph.Adj u v := w.adj_getVert_succ (by omega)
    have hvz : cubicFourteenGraph.Adj v z := w.adj_getVert_succ (by omega)
    have hzu : cubicFourteenGraph.Adj z u := by
      have hadj : cubicFourteenGraph.Adj (w.getVert 2) (w.getVert 3) :=
        w.adj_getVert_succ (by omega)
      have heq3 : w.getVert 3 = u := by
        rw [← hlen3, Walk.getVert_length]
        simp [u]
      rwa [heq3] at hadj
    exact Finset.disjoint_left.mp (cubicFourteenGraph_disjoint_neighborFinset_of_adj u v huv)
      ((mem_neighborFinset _ _ _).mpr hzu.symm) ((mem_neighborFinset _ _ _).mpr hvz)
  · let u := w.getVert 0
    let x := w.getVert 1
    let v := w.getVert 2
    let y := w.getVert 3
    have hinj := hw.getVert_injOn'
    have huv : u ≠ v := fun h ↦ by
      have := hinj (show 0 ≤ w.length - 1 by omega) (show 2 ≤ w.length - 1 by omega) h
      omega
    have hxy : x ≠ y := fun h ↦ by
      have := hinj (show 1 ≤ w.length - 1 by omega) (show 3 ≤ w.length - 1 by omega) h
      omega
    have hux : cubicFourteenGraph.Adj u x := w.adj_getVert_succ (by omega)
    have hxv : cubicFourteenGraph.Adj x v := w.adj_getVert_succ (by omega)
    have hvy : cubicFourteenGraph.Adj v y := w.adj_getVert_succ (by omega)
    have hyu : cubicFourteenGraph.Adj y u := by
      have hadj : cubicFourteenGraph.Adj (w.getVert 3) (w.getVert 4) :=
        w.adj_getVert_succ (by omega)
      have heq4 : w.getVert 4 = u := by
        rw [← hlen4, Walk.getVert_length]
        simp [u]
      rwa [heq4] at hadj
    exact not_two_common_neighbors_of_isC4Free cubicFourteenGraph_isC4Free
      huv hxy hux hxv.symm hyu.symm hvy

private lemma exists_mem_insert_neighborFinset_of_isDominatingSet {S : Finset (Fin 14)}
    (hdom : cubicFourteenGraph.IsDominatingSet (S : Set (Fin 14))) (v : Fin 14) :
    ∃ x ∈ S, x ∈ insert v (cubicFourteenGraph.neighborFinset v) := by
  by_cases hv : v ∈ S
  · exact ⟨v, hv, Finset.mem_insert_self v _⟩
  · obtain ⟨x, hxS, hadj⟩ := hdom v hv
    exact ⟨x, hxS, Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr hadj)⟩

private def c14Mask (u : Fin 14) : ℕ :=
  match u.val with
  | 0 => 8211
  | 1 => 519
  | 2 => 2062
  | 3 => 156
  | 4 => 57
  | 5 => 4208
  | 6 => 1248
  | 7 => 456
  | 8 => 9088
  | 9 => 1794
  | 10 => 3648
  | 11 => 7172
  | 12 => 14368
  | _ => 12545

private lemma c14Mask_testBit (u v : Fin 14) (h : v = u ∨ cubicFourteenGraph.Adj v u) :
    (c14Mask u).testBit v.val = true := by
  revert u v h
  decide

private lemma five_le_card_of_isDominatingSet_cubicFourteenGraph {S : Finset (Fin 14)}
    (hdom : cubicFourteenGraph.IsDominatingSet (S : Set (Fin 14))) :
    5 ≤ S.card := by
  by_contra hlt
  have hle4 : S.card ≤ 4 := by omega
  obtain ⟨x₀, hx₀S, hx₀⟩ := exists_mem_insert_neighborFinset_of_isDominatingSet hdom 0
  obtain ⟨x₁, hx₁S, hx₁⟩ := exists_mem_insert_neighborFinset_of_isDominatingSet hdom 7
  obtain ⟨x₂, hx₂S, hx₂⟩ := exists_mem_insert_neighborFinset_of_isDominatingSet hdom 11
  have hn₀ : insert (0 : Fin 14) (cubicFourteenGraph.neighborFinset 0) = {0, 1, 4, 13} := by
    decide
  have hn₇ : insert (7 : Fin 14) (cubicFourteenGraph.neighborFinset 7) = {3, 6, 7, 8} := by
    decide
  have hn₁₁ : insert (11 : Fin 14) (cubicFourteenGraph.neighborFinset 11) = {2, 10, 11, 12} := by
    decide
  rw [hn₀] at hx₀
  rw [hn₇] at hx₁
  rw [hn₁₁] at hx₂
  have hne01 : x₀ ≠ x₁ := by
    intro h; subst h
    exact Finset.disjoint_left.mp (by decide : Disjoint ({0, 1, 4, 13} : Finset (Fin 14))
      {3, 6, 7, 8}) hx₀ hx₁
  have hne02 : x₀ ≠ x₂ := by
    intro h; subst h
    exact Finset.disjoint_left.mp (by decide : Disjoint ({0, 1, 4, 13} : Finset (Fin 14))
      {2, 10, 11, 12}) hx₀ hx₂
  have hne12 : x₁ ≠ x₂ := by
    intro h; subst h
    exact Finset.disjoint_left.mp (by decide : Disjoint ({3, 6, 7, 8} : Finset (Fin 14))
      {2, 10, 11, 12}) hx₁ hx₂
  let T : Finset (Fin 14) := {x₀, x₁, x₂}
  have hTsub : T ⊆ S := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hTcard : T.card = 3 := by
    simp [T, hne01, hne02, hne12]
  have hsdiff : (S \ T).card ≤ 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, hTcard]
    omega
  obtain ⟨x₃, hx₃sub⟩ := Finset.card_le_one_iff_subset_singleton.mp hsdiff
  have hSsub : S ⊆ {x₀, x₁, x₂, x₃} := by
    intro z hz
    by_cases hzT : z ∈ T
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT ⊢
      rcases hzT with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hz3 := hx₃sub (Finset.mem_sdiff.mpr ⟨hz, hzT⟩)
      rw [Finset.mem_singleton] at hz3
      simp [hz3]
  have hdom4 : cubicFourteenGraph.IsDominatingSet
      (({x₀, x₁, x₂, x₃} : Finset (Fin 14)) : Set (Fin 14)) :=
    hdom.mono (Finset.coe_subset.mpr hSsub)
  have hbit : ∀ v : Fin 14,
      (c14Mask x₀ ||| c14Mask x₁ ||| c14Mask x₂ ||| c14Mask x₃).testBit v.val = true := by
    intro v
    simp only [Nat.testBit_or, Bool.or_eq_true]
    by_cases hv : v ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin 14))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (c14Mask_testBit _ _ (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inr (c14Mask_testBit _ _ (Or.inl rfl))))
      · exact Or.inl (Or.inr (c14Mask_testBit _ _ (Or.inl rfl)))
      · exact Or.inr (c14Mask_testBit _ _ (Or.inl rfl))
    · obtain ⟨u, hu, hadj⟩ := hdom4 v hv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (c14Mask_testBit _ _ (Or.inr hadj))))
      · exact Or.inl (Or.inl (Or.inr (c14Mask_testBit _ _ (Or.inr hadj))))
      · exact Or.inl (Or.inr (c14Mask_testBit _ _ (Or.inr hadj)))
      · exact Or.inr (c14Mask_testBit _ _ (Or.inr hadj))
  have hall : (c14Mask x₀ ||| c14Mask x₁ ||| c14Mask x₂ ||| c14Mask x₃) &&& 16383 = 16383 := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and]
    by_cases hi : i < 14
    · rw [hbit ⟨i, hi⟩, Bool.true_and]
    · have h16 : (16383 : ℕ).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 16383 < 2 ^ 14)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h16, Bool.and_false]
  have hnot : ∀ a ∈ ([0, 1, 4, 13] : List (Fin 14)),
      ∀ b ∈ ([3, 6, 7, 8] : List (Fin 14)),
      ∀ c ∈ ([2, 10, 11, 12] : List (Fin 14)),
      ∀ d : Fin 14,
        (c14Mask a ||| c14Mask b ||| c14Mask c ||| c14Mask d) &&& 16383 ≠ 16383 := by
    decide
  exact hnot x₀ (by simpa using hx₀) x₁ (by simpa using hx₁) x₂ (by simpa using hx₂) x₃ hall

/-- The domination number of `cubicFourteenGraph` is `5`. -/
theorem cubicFourteenGraph_dominationNumber : cubicFourteenGraph.dominationNumber = 5 := by
  refine le_antisymm ?_ ?_
  · have hdom : cubicFourteenGraph.IsDominatingSet
        (({0, 2, 5, 7, 9} : Finset (Fin 14)) : Set (Fin 14)) := by decide
    exact (cubicFourteenGraph.dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)
  · obtain ⟨S, hS, hcard⟩ := cubicFourteenGraph.exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    exact five_le_card_of_isDominatingSet_cubicFourteenGraph hS

/-- The independent domination number of `cubicFourteenGraph` is `5`. -/
theorem cubicFourteenGraph_indepDominationNumber :
    cubicFourteenGraph.indepDominationNumber = 5 := by
  refine le_antisymm ?_ ?_
  · have hids : cubicFourteenGraph.IsIndepDominatingSet
        (({0, 2, 5, 7, 9} : Finset (Fin 14)) : Set (Fin 14)) := by decide
    exact (cubicFourteenGraph.indepDominationNumber_le_of_isIndepDominatingSet hids).trans_eq
      (by decide)
  · rw [← cubicFourteenGraph_dominationNumber]
    exact cubicFourteenGraph.dominationNumber_le_indepDominationNumber

/-- The total subcubic vertex weight of `cubicFourteenGraph` is `70`. -/
theorem cubicFourteenGraph_graphWeight : graphWeight cubicFourteenGraph = 70 := by
  rw [graphWeight_eq_five_mul_card_of_isCubic _ cubicFourteenGraph_isCubic, Fintype.card_fin]

/-- `cubicFourteenGraph` achieves exact tightness $14 i(G) = 5 |V(G)| = 70$ for the cubic $C_4$-free
upper bound. -/
theorem cubicFourteenGraph_tightness :
    14 * cubicFourteenGraph.indepDominationNumber = 5 * Fintype.card (Fin 14) := by
  rw [cubicFourteenGraph_indepDominationNumber, Fintype.card_fin]

/-- `cubicFourteenGraph` shows that the girth-$6$ hypothesis in the $|V(G)| / 3$ cubic conjecture
cannot be weakened to girth `5`, since $|V(G)| = 14 < 15 = 3 i(G)$. -/
theorem cubicFourteenGraph_verstraete_girth_five_counterexample :
    cubicFourteenGraph.Connected ∧
      IsCubic cubicFourteenGraph ∧
      cubicFourteenGraph.girth = 5 ∧
      Fintype.card (Fin 14) < 3 * cubicFourteenGraph.indepDominationNumber :=
  ⟨cubicFourteenGraph_connected, cubicFourteenGraph_isCubic, cubicFourteenGraph_girth,
    by rw [Fintype.card_fin, cubicFourteenGraph_indepDominationNumber]; omega⟩

/-- `cubicFourteenGraph` jointly satisfies connectivity, cubicness, subcubicness, $C_4$-freeness,
and girth `5`, while achieving exact equality in the cubic and subcubic bounds and satisfying the
domination ratio bound $4 i(G) \le 5 \gamma(G)$. -/
theorem cubicFourteenGraph_joint_witness :
    cubicFourteenGraph.Connected ∧
      IsCubic cubicFourteenGraph ∧
      IsSubcubic cubicFourteenGraph ∧
      IsC4Free cubicFourteenGraph ∧
      cubicFourteenGraph.girth = 5 ∧
      14 * cubicFourteenGraph.indepDominationNumber = 5 * Fintype.card (Fin 14) ∧
      14 * cubicFourteenGraph.indepDominationNumber = graphWeight cubicFourteenGraph ∧
      4 * cubicFourteenGraph.indepDominationNumber ≤ 5 * cubicFourteenGraph.dominationNumber := by
  refine ⟨cubicFourteenGraph_connected, cubicFourteenGraph_isCubic,
    cubicFourteenGraph_isSubcubic, cubicFourteenGraph_isC4Free, cubicFourteenGraph_girth,
    cubicFourteenGraph_tightness, ?_, ?_⟩
  · rw [cubicFourteenGraph_indepDominationNumber, cubicFourteenGraph_graphWeight]
  · rw [cubicFourteenGraph_indepDominationNumber, cubicFourteenGraph_dominationNumber]
    omega

end CubicFourteen

end Papers.arxiv_2112_11720
