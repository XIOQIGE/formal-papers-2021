module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, A. C. Papazoglou, "An
   Algorithm for Limited Visibility Graph Searching", arXiv:2105.06150,
   https://arxiv.org/abs/2105.06150. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06150.Trees
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Non-Vacuity Witnesses (Examples 3.1, 3.2, 3.3 & Table 3 `D = 2`)

This module formalizes the three concrete worked examples of Section 3:
- Example 3.1 (``, Table 1, `main.tex:594–667`) and Table 3 (`D = 2, L = 1`),
- Example 3.2 (``, Table 2, `main.tex:707–802`),
- Example 3.3 (``, `main.tex:824–834`, exact `|V_I \ {init}| = 36`),
together with a joint non-vacuity witness exercising `lvgsAlgorithm` on the 7-vertex depth-`2`
complete binary tree.

## Main definitions

- `Papers.arxiv_2105_06150.example31VisMatrix`: the verbatim `7 × 7` distance-`1` visibility
  matrix of Example 3.1 (`main.tex:600–613`).
- `Papers.arxiv_2105_06150.example32Graph`, `example32VisMatrix`: the 12-vertex graph matching
  Table 2 and the verbatim `12 × 12` straight-line visibility matrix of Example 3.2
  (`main.tex:717–733`).

## Main results

- `Papers.arxiv_2105_06150.example31_visMatrix_eq`: `distanceVisibility (completeBinaryTree 2) 1`
  equals `example31VisMatrix`.
- `Papers.arxiv_2105_06150.example31_table1_clears`: the Table 1 schedule `1 → 2 → 1 → 3` clears
  the tree, with exact step-`3` contamination pattern (`{4, 5}` clear, `{6, 7}` dirty).
- `Papers.arxiv_2105_06150.example31_minClearingMoves`: exact optimal clearing move count `2`
  (Table 3, `D = 2, L = 1`).
- `Papers.arxiv_2105_06150.example31_infoState_card`: Example 3.3 state count
  `|V_I \ {init}| = 36` and `|V_I| = 37` (vs. `|Z| = 897`).
- `Papers.arxiv_2105_06150.example32_table2_clears`: the Table 2 schedule
  `1 → 2 → 3 → 4 → 9 → 4 → 5` clears `example32Graph` under `example32VisMatrix`.
- `Papers.arxiv_2105_06150.nonvacuity_lvgsAlgorithm_example31`: joint non-vacuity witness that
  `lvgsAlgorithm` returns an optimal length-`3` (`2`-move) clearing schedule on Example 3.1.
-/

public section

namespace Papers.arxiv_2105_06150

open SimpleGraph

/-! ### Examples 3.1 & 3.3 (``, Table 1, ``) & Table 3 (`D = 2`) -/

private def example31VisFn (i j : Fin 7) : Bool :=
  match i.val, j.val with
  | 0, 0 | 0, 1 | 0, 2 => true
  | 1, 0 | 1, 1 | 1, 3 | 1, 4 => true
  | 2, 0 | 2, 2 | 2, 5 | 2, 6 => true
  | 3, 1 | 3, 3 => true
  | 4, 1 | 4, 4 => true
  | 5, 2 | 5, 5 => true
  | 6, 2 | 6, 6 => true
  | _, _ => false

/-- Verbatim `7 × 7` distance-`1` visibility matrix `B` of Example 3.1 (`main.tex:600–613`). -/
def example31VisMatrix : Matrix (Fin 7) (Fin 7) Bool :=
  Matrix.of example31VisFn

private theorem example31VisMatrix_apply (i j : Fin 7) :
    example31VisMatrix i j = example31VisFn i j := by
  rfl

/-- The distance-`1` visibility matrix of `completeBinaryTree 2` matches `example31VisMatrix`
verbatim (`main.tex:600–613`). -/
theorem example31_visMatrix_eq :
    distanceVisibility (completeBinaryTree 2) 1 = example31VisMatrix := by
  ext i j
  rw [example31VisMatrix_apply]
  have hiff : distanceVisibility (completeBinaryTree 2) 1 i j = true ↔
      cbtDist i.val j.val ≤ 1 := by
    rw [distanceVisibility_apply_eq_true_iff, completeBinaryTree_edist]
    exact Nat.cast_le
  have hfn : ∀ a b : Fin 7, example31VisFn a b = true ↔ cbtDist a.val b.val ≤ 1 := by decide
  have hfn_ij := hfn i j
  cases hd : distanceVisibility (completeBinaryTree 2) 1 i j <;>
    cases hf : example31VisFn i j <;> simp_all
  omega

private theorem cbt2_L1_mem_compl_visibleSet_iff (x z : Fin 7) :
    z ∈ (visibleSet (distanceVisibility (completeBinaryTree 2 : SimpleGraph (Fin 7)) 1)
      (fun _ : Fin 1 ↦ x))ᶜ ↔ 1 < cbtDist x.val z.val := by
  rw [mem_compl_visibleSet_iff]
  constructor
  · intro h
    have h0 := h 0
    rw [distanceVisibility_apply_eq_false_iff, completeBinaryTree_edist] at h0
    exact Nat.cast_lt.1 h0
  · intro h k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rw [distanceVisibility_apply_eq_false_iff, completeBinaryTree_edist]
    exact Nat.cast_lt.2 h

private theorem cbt2_L1_root_invis_noedge :
    let G : SimpleGraph (Fin 7) := completeBinaryTree 2
    let B := distanceVisibility G 1
    let u₀ : ControlVec (Fin 7) 1 := fun _ ↦ 0
    ∀ a b : ↥((visibleSet B u₀)ᶜ), ¬ (G.induce (visibleSet B u₀)ᶜ).Adj a b := by
  dsimp only
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hadj
  have ha' := (cbt2_L1_mem_compl_visibleSet_iff 0 a).1 ha
  have hb' := (cbt2_L1_mem_compl_visibleSet_iff 0 b).1 hb
  rw [SimpleGraph.induce_adj, completeBinaryTree_adj_iff] at hadj
  dsimp only at hadj
  exact (by decide : ∀ x y : Fin 7, 1 < cbtDist 0 x.val → 1 < cbtDist 0 y.val →
    ¬ ((0 < y.val ∧ (y.val - 1) / 2 = x.val) ∨ (0 < x.val ∧ (x.val - 1) / 2 = y.val)))
    a b ha' hb' hadj

/-- **Example 3.1 Table 1 Verification (``, `main.tex:639–667`)**:
The Table 1 schedule `1 → 2 → 1 → 3` (0-indexed `[0, 1, 0, 2]`) on `completeBinaryTree 2` with
`L = 1` is a legal clearing schedule, and at `t = 3` (searcher back at root `1`), vertices `4, 5`
(0-indexed `3, 4`) are clear while `6, 7` (0-indexed `5, 6`) remain dirty. -/
theorem example31_table1_clears :
    let G : SimpleGraph (Fin 7) := completeBinaryTree 2
    let B := distanceVisibility G 1
    let u₀ : ControlVec (Fin 7) 1 := fun _ ↦ 0
    let u₁ : ControlVec (Fin 7) 1 := fun _ ↦ 1
    let u₂ : ControlVec (Fin 7) 1 := fun _ ↦ 2
    IsClearingSchedule G B [u₀, u₁, u₀, u₂] ∧
      (runScheduleInf G B .init [u₀, u₁, u₀]).dirtyVec 3 = false ∧
      (runScheduleInf G B .init [u₀, u₁, u₀]).dirtyVec 4 = false ∧
      (runScheduleInf G B .init [u₀, u₁, u₀]).dirtyVec 5 = true ∧
      (runScheduleInf G B .init [u₀, u₁, u₀]).dirtyVec 6 = true := by
  dsimp only
  let G : SimpleGraph (Fin 7) := completeBinaryTree 2
  let B := distanceVisibility G 1
  let u₀ : ControlVec (Fin 7) 1 := fun _ ↦ 0
  let u₁ : ControlVec (Fin 7) 1 := fun _ ↦ 1
  let u₂ : ControlVec (Fin 7) 1 := fun _ ↦ 2
  have hcompl_iff := cbt2_L1_mem_compl_visibleSet_iff
  let d₁ := evolveDirtyInf G B (allDirty (Fin 7)) u₀
  have hd₁ : ∀ y : Fin 7, d₁ y = true ↔ 3 ≤ y.val := by
    intro y
    rw [evolveDirtyInf_eq_true_iff]
    constructor
    · rintro ⟨hy, _, _, _, _⟩
      have hgt := (hcompl_iff 0 y).1 hy
      exact (by decide : ∀ v : Fin 7, 1 < cbtDist 0 v.val → 3 ≤ v.val) y hgt
    · intro hge
      have hy : y ∈ (visibleSet B u₀)ᶜ :=
        (hcompl_iff 0 y).2 ((by decide : ∀ v : Fin 7, 3 ≤ v.val → 1 < cbtDist 0 v.val) y hge)
      exact ⟨hy, y, hy, allDirty_apply y, .refl _⟩
  let d₂ := evolveDirtyInf G B d₁ u₁
  have hd₂ : ∀ y : Fin 7, d₂ y = true ↔ y = 2 ∨ y = 5 ∨ y = 6 := by
    intro y
    rw [evolveDirtyInf_eq_true_iff]
    constructor
    · rintro ⟨hy, _, _, _, _⟩
      have hgt := (hcompl_iff 1 y).1 hy
      exact (by decide : ∀ v : Fin 7, 1 < cbtDist 1 v.val → v = 2 ∨ v = 5 ∨ v = 6) y hgt
    · intro hmem
      have hy : y ∈ (visibleSet B u₁)ᶜ := (hcompl_iff 1 y).2 (by
        rcases hmem with rfl | rfl | rfl <;> decide)
      have h5c : (5 : Fin 7) ∈ (visibleSet B u₁)ᶜ := (hcompl_iff 1 5).2 (by decide)
      have h2c : (2 : Fin 7) ∈ (visibleSet B u₁)ᶜ := (hcompl_iff 1 2).2 (by decide)
      have h6c : (6 : Fin 7) ∈ (visibleSet B u₁)ᶜ := (hcompl_iff 1 6).2 (by decide)
      refine ⟨hy, 5, h5c, (hd₁ 5).2 (by decide), ?_⟩
      have h52 : (G.induce (visibleSet B u₁)ᶜ).Adj ⟨5, h5c⟩ ⟨2, h2c⟩ :=
        (completeBinaryTree_adj_iff 2 (5 : Fin 7) (2 : Fin 7)).2 (Or.inr ⟨by decide, by decide⟩)
      have h26 : (G.induce (visibleSet B u₁)ᶜ).Adj ⟨2, h2c⟩ ⟨6, h6c⟩ :=
        (completeBinaryTree_adj_iff 2 (2 : Fin 7) (6 : Fin 7)).2 (Or.inl ⟨by decide, by decide⟩)
      rcases hmem with rfl | rfl | rfl
      · exact h52.reachable
      · exact .refl _
      · exact h52.reachable.trans h26.reachable
  let d₃ := evolveDirtyInf G B d₂ u₀
  have hnoedge0 := cbt2_L1_root_invis_noedge
  have hd₃ : ∀ y : Fin 7, d₃ y = true ↔ y = 5 ∨ y = 6 := by
    intro y
    rw [evolveDirtyInf_eq_true_iff]
    constructor
    · rintro ⟨hy, x, hx, hdx, hreach⟩
      have heq : (⟨x, hx⟩ : ↥((visibleSet B u₀)ᶜ)) = ⟨y, hy⟩ := by
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => rfl
        | cons hadj _ => exact absurd hadj (hnoedge0 _ _)
      have hxy : x = y := congrArg Subtype.val heq
      subst hxy
      have hmem2 := (hd₂ x).1 hdx
      have hygt := (hcompl_iff 0 x).1 hy
      rcases hmem2 with rfl | rfl | rfl
      · exact absurd hygt (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hmem
      have hy : y ∈ (visibleSet B u₀)ᶜ := (hcompl_iff 0 y).2 (by
        rcases hmem with rfl | rfl <;> decide)
      exact ⟨hy, y, hy, (hd₂ y).2 (by rcases hmem with rfl | rfl <;> simp), .refl _⟩
  let d₄ := evolveDirtyInf G B d₃ u₂
  have hd₄ : ∀ y : Fin 7, d₄ y = false := by
    intro y
    cases h : d₄ y with
    | false => rfl
    | true =>
      exfalso
      rw [evolveDirtyInf_eq_true_iff] at h
      obtain ⟨_, x, hxc, hdx, _⟩ := h
      have hmem3 := (hd₃ x).1 hdx
      have hxgt := (hcompl_iff 2 x).1 hxc
      rcases hmem3 with rfl | rfl <;> exact absurd hxgt (by decide)
  have hrun3 : runScheduleInf G B .init [u₀, u₁, u₀] = .placed u₀ d₃ := by
    simp only [runScheduleInf_cons, runScheduleInf_nil, evolveStateInf_eq,
      SearchState.dirtyVec_init, SearchState.dirtyVec_placed]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isClearingSchedule_iff]
    refine ⟨?_, ?_⟩
    · rw [isLegalSchedule_cons_cons_iff, isLegalSchedule_cons_cons_iff,
        isLegalSchedule_cons_cons_iff]
      refine ⟨fun _ ↦ Or.inr ((completeBinaryTree_adj_iff 2 (0 : Fin 7) (1 : Fin 7)).2
          (Or.inl ⟨by decide, rfl⟩)),
        fun _ ↦ Or.inr ((completeBinaryTree_adj_iff 2 (1 : Fin 7) (0 : Fin 7)).2
          (Or.inr ⟨by decide, rfl⟩)),
        fun _ ↦ Or.inr ((completeBinaryTree_adj_iff 2 (0 : Fin 7) (2 : Fin 7)).2
          (Or.inl ⟨by decide, rfl⟩)),
        isLegalSchedule_singleton _ _⟩
    · rw [runScheduleInf_cons, runScheduleInf_cons, runScheduleInf_cons, runScheduleInf_cons,
        runScheduleInf_nil, evolveStateInf_eq, evolveStateInf_eq, evolveStateInf_eq,
        evolveStateInf_eq, SearchState.dirtyVec_init, SearchState.dirtyVec_placed,
        SearchState.dirtyVec_placed, SearchState.dirtyVec_placed, SearchState.isClear_placed_iff]
      exact hd₄
  · rw [hrun3, SearchState.dirtyVec_placed]
    cases h : d₃ 3 with
    | false => rfl
    | true => have := (hd₃ 3).1 h; simp at this
  · rw [hrun3, SearchState.dirtyVec_placed]
    cases h : d₃ 4 with
    | false => rfl
    | true => have := (hd₃ 4).1 h; simp at this
  · rw [hrun3, SearchState.dirtyVec_placed]
    exact (hd₃ 5).2 (Or.inl rfl)
  · rw [hrun3, SearchState.dirtyVec_placed]
    exact (hd₃ 6).2 (Or.inr rfl)

/-- **Table 3 (`D = 2, L = 1`, `main.tex:1011`)**:
The optimal clearing schedule on `completeBinaryTree 2` with `L = 1` takes `2` moves
(`2 → 1 → 3`, 0-indexed `[1, 0, 2]`), and no shorter schedule clears the tree. -/
theorem example31_minClearingMoves :
    minClearingMoves (completeBinaryTree 2)
      (distanceVisibility (completeBinaryTree 2) 1) 1 = 2 := by
  change minClearingMoves (completeBinaryTree 2)
    (distanceVisibility (completeBinaryTree 2) 1) 1 = ((2 : ℕ) : ℕ∞)
  rw [minClearingMoves_eq_coe_iff]
  let G : SimpleGraph (Fin 7) := completeBinaryTree 2
  let B := distanceVisibility G 1
  let u₁ : ControlVec (Fin 7) 1 := fun _ ↦ 1
  let u₀ : ControlVec (Fin 7) 1 := fun _ ↦ 0
  let u₂ : ControlVec (Fin 7) 1 := fun _ ↦ 2
  have hcompl_iff := cbt2_L1_mem_compl_visibleSet_iff
  constructor
  · refine ⟨[u₁, u₀, u₂], ?_, rfl⟩
    rw [isClearingSchedule_iff]
    constructor
    · rw [isLegalSchedule_cons_cons_iff, isLegalSchedule_cons_cons_iff]
      exact ⟨fun _ ↦ Or.inr ((completeBinaryTree_adj_iff 2 (1 : Fin 7) (0 : Fin 7)).2
          (Or.inr ⟨by decide, rfl⟩)),
        fun _ ↦ Or.inr ((completeBinaryTree_adj_iff 2 (0 : Fin 7) (2 : Fin 7)).2
          (Or.inl ⟨by decide, rfl⟩)),
        isLegalSchedule_singleton _ _⟩
    · rw [runScheduleInf_cons, runScheduleInf_cons, runScheduleInf_cons, runScheduleInf_nil,
        evolveStateInf_eq, evolveStateInf_eq, evolveStateInf_eq, SearchState.dirtyVec_init,
        SearchState.dirtyVec_placed, SearchState.dirtyVec_placed, SearchState.isClear_placed_iff]
      intro y
      cases h : evolveDirtyInf G B (evolveDirtyInf G B (evolveDirtyInf G B
          (allDirty (Fin 7)) u₁) u₀) u₂ y with
      | false => rfl
      | true =>
        exfalso
        rw [evolveDirtyInf_eq_true_iff] at h
        obtain ⟨_, x₂, hx₂c, hdx₂, _⟩ := h
        rw [evolveDirtyInf_eq_true_iff] at hdx₂
        obtain ⟨hx₂0, x₁, hx₁0, hdx₁, hreach0⟩ := hdx₂
        have hnoedge0 := cbt2_L1_root_invis_noedge
        have heq : (⟨x₁, hx₁0⟩ : ↥((visibleSet B u₀)ᶜ)) = ⟨x₂, hx₂0⟩ := by
          obtain ⟨p⟩ := hreach0
          cases p with
          | nil => rfl
          | cons hadj _ => exact absurd hadj (hnoedge0 _ _)
        have hx12 : x₁ = x₂ := congrArg Subtype.val heq
        subst hx12
        rw [evolveDirtyInf_eq_true_iff] at hdx₁
        obtain ⟨hx₁1, _, _, _, _⟩ := hdx₁
        have hgt1 := (hcompl_iff 1 x₁).1 hx₁1
        have hgt0 := (hcompl_iff 0 x₁).1 hx₁0
        have hgt2 := (hcompl_iff 2 x₁).1 hx₂c
        exact (by decide : ∀ x : Fin 7, 1 < cbtDist 1 x.val → 1 < cbtDist 0 x.val →
          1 < cbtDist 2 x.val → False) x₁ hgt1 hgt0 hgt2
  · intro u hu
    obtain ⟨w₃, hw₃_mem, hw₃_vis⟩ := exists_visible_of_isClearingSchedule hu (3 : Fin 7)
    obtain ⟨w₅, hw₅_mem, hw₅_vis⟩ := exists_visible_of_isClearingSchedule hu (5 : Fin 7)
    rw [mem_visibleSet_iff] at hw₃_vis hw₅_vis
    obtain ⟨k₃, hw₃_vis⟩ := hw₃_vis
    obtain ⟨k₅, hw₅_vis⟩ := hw₅_vis
    have hk₃ : k₃ = 0 := Subsingleton.elim k₃ 0
    have hk₅ : k₅ = 0 := Subsingleton.elim k₅ 0
    subst hk₃; subst hk₅
    rw [distanceVisibility_apply_eq_true_iff, completeBinaryTree_edist] at hw₃_vis hw₅_vis
    have hle3 : cbtDist (w₃ 0).val 3 ≤ 1 := Nat.cast_le.1 hw₃_vis
    have hle5 : cbtDist (w₅ 0).val 5 ≤ 1 := Nat.cast_le.1 hw₅_vis
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw₃_mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw₅_mem
    have hdist_ij :=
      completeBinaryTree_legalSchedule_dist_le ((isClearingSchedule_iff G B u).1 hu).1 hi hj
    have hge2 : 2 ≤ cbtDist (u[i] 0).val (u[j] 0).val := by
      have hcheck : ∀ vi vj : Fin 7, cbtDist vi.val 3 ≤ 1 → cbtDist vj.val 5 ≤ 1 →
          2 ≤ cbtDist vi.val vj.val := by decide
      exact hcheck (u[i] 0) (u[j] 0) hle3 hle5
    simp only [Nat.dist] at hdist_ij
    omega

private theorem example31_leaf_two_comps (x iso : Fin 7) (h0ne : (0 : Fin 7) ≠ iso)
    (h0 : 1 < cbtDist x.val 0) (hiso : 1 < cbtDist x.val iso.val)
    (hiso_noedge : ∀ b : Fin 7, 1 < cbtDist x.val b.val →
      ¬ (completeBinaryTree 2).Adj iso b)
    (hconn0 : ∀ v : ↥((visibleSet
        (distanceVisibility (completeBinaryTree 2 : SimpleGraph (Fin 7)) 1)
        (fun _ : Fin 1 ↦ x))ᶜ), v.1 ≠ iso →
      ((completeBinaryTree 2 : SimpleGraph (Fin 7)).induce
        (visibleSet (distanceVisibility (completeBinaryTree 2 : SimpleGraph (Fin 7)) 1)
          (fun _ : Fin 1 ↦ x))ᶜ).Reachable
        ⟨(0 : Fin 7), by
          rw [mem_compl_visibleSet_iff]
          intro k
          have hk : k = 0 := Subsingleton.elim k 0
          subst hk
          rw [distanceVisibility_apply_eq_false_iff, completeBinaryTree_edist]
          exact Nat.cast_lt.2 h0⟩ v) :
    @Fintype.card (InvisibleComp (completeBinaryTree 2 : SimpleGraph (Fin 7))
        (distanceVisibility (completeBinaryTree 2 : SimpleGraph (Fin 7)) 1) (fun _ : Fin 1 ↦ x))
      (fintypeInvisibleComp (completeBinaryTree 2 : SimpleGraph (Fin 7))
        (distanceVisibility (completeBinaryTree 2 : SimpleGraph (Fin 7)) 1)
        (fun _ : Fin 1 ↦ x)) = 2 := by
  let G : SimpleGraph (Fin 7) := completeBinaryTree 2
  let B := distanceVisibility G 1
  let _ := fintypeInvisibleComp G B (fun _ : Fin 1 ↦ x)
  have hcompl_iff := cbt2_L1_mem_compl_visibleSet_iff x
  have h0c : (0 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ x))ᶜ := (hcompl_iff 0).2 h0
  have hisoc : iso ∈ (visibleSet B (fun _ : Fin 1 ↦ x))ᶜ := (hcompl_iff iso).2 hiso
  have hiso_adj : ∀ b : ↥((visibleSet B (fun _ : Fin 1 ↦ x))ᶜ),
      ¬ (G.induce (visibleSet B (fun _ : Fin 1 ↦ x))ᶜ).Adj ⟨iso, hisoc⟩ b := by
    rintro ⟨b, hb⟩ hadj
    exact hiso_noedge b ((hcompl_iff b).1 hb) hadj
  let f : InvisibleComp G B (fun _ : Fin 1 ↦ x) → Fin 2 :=
    fun C ↦ C.lift (fun v ↦ if v.1 = iso then (0 : Fin 2) else 1) (fun a b p _ ↦ by
      by_cases ha : a.1 = iso
      · have ha' : a = ⟨iso, hisoc⟩ := Subtype.ext ha
        subst ha'
        cases p with
        | nil => simp
        | cons hadj _ => exact absurd hadj (hiso_adj _)
      · by_cases hb : b.1 = iso
        · have hb' : b = ⟨iso, hisoc⟩ := Subtype.ext hb
          subst hb'
          cases p.reverse with
          | nil => exact absurd rfl ha
          | cons hadj _ => exact absurd hadj (hiso_adj _)
        · simp [ha, hb])
  have hf_mk : ∀ v : ↥((visibleSet B (fun _ : Fin 1 ↦ x))ᶜ),
      f ((G.induce (visibleSet B (fun _ : Fin 1 ↦ x))ᶜ).connectedComponentMk v) =
        if v.1 = iso then (0 : Fin 2) else 1 := fun _ ↦ rfl
  let e : InvisibleComp G B (fun _ : Fin 1 ↦ x) ≃ Fin 2 :=
    Equiv.ofBijective f
      ⟨fun C₁ C₂ ↦ C₁.ind fun a ↦ C₂.ind fun b heq' ↦ by
        rw [hf_mk, hf_mk] at heq'
        by_cases ha : a.1 = iso <;> by_cases hb : b.1 = iso
        · have : a = b := Subtype.ext (ha.trans hb.symm)
          subst this; rfl
        · simp [ha, hb] at heq'
        · simp [ha, hb] at heq'
        · exact SimpleGraph.ConnectedComponent.sound ((hconn0 a ha).symm.trans (hconn0 b hb)),
      fun k ↦ by
        fin_cases k
        · refine ⟨(G.induce _).connectedComponentMk ⟨iso, hisoc⟩, ?_⟩
          rw [hf_mk]; simp
        · refine ⟨(G.induce _).connectedComponentMk ⟨0, h0c⟩, ?_⟩
          rw [hf_mk]; simp [h0ne]⟩
  simpa using Fintype.card_congr e

/-- **Example 3.3 (``, `main.tex:825–830`)**:
For the depth-`2` binary tree with `L = 1` visibility, the placed information graph has exactly
`|V_I \ {init}| = 16 + 2 + 2 + 4 + 4 + 4 + 4 = 36` vertices, and `|V_I| = 37` including `init`
(compared to `|Z| = 897`). -/
theorem example31_infoState_card :
    let G : SimpleGraph (Fin 7) := completeBinaryTree 2
    let B := distanceVisibility G 1
    Nat.card {z : InfoState G B 1 // z ≠ .init} = 36 ∧
      Nat.card (InfoState G B 1) = 37 := by
  classical
  dsimp only
  let G : SimpleGraph (Fin 7) := completeBinaryTree 2
  let B := distanceVisibility G 1
  let _ := InfoState.instFintype G B 1
  let hF : ∀ x : PositionVec (Fin 7) 1, Fintype (InvisibleComp G B x) :=
    fun x ↦ fintypeInvisibleComp G B x
  have hcompl_iff := cbt2_L1_mem_compl_visibleSet_iff
  have hcard_x : ∀ x : Fin 7,
      @Fintype.card (InvisibleComp G B (fun _ : Fin 1 ↦ x)) (hF (fun _ ↦ x)) =
        match x.val with
        | 0 => 4
        | 1 | 2 => 1
        | _ => 2 := by
    intro x
    fin_cases x
    · -- `x = 0`: invisible `{3, 4, 5, 6}`, edgeless → 4 components
      let _ := hF (fun _ ↦ 0)
      have hnoedge := cbt2_L1_root_invis_noedge
      let f0 : InvisibleComp G B (fun _ : Fin 1 ↦ 0) → Fin 4 :=
        fun C ↦ C.lift (fun v ↦ ⟨v.1.val - 3, by
            have hv := (hcompl_iff 0 v.1).1 v.2
            exact (by decide : ∀ x : Fin 7, 1 < cbtDist 0 x.val → x.val - 3 < 4) v.1 hv⟩)
            (fun a b p _ ↦ by
              cases p with
              | nil => rfl
              | cons hadj _ => exact absurd hadj (hnoedge _ _))
      have hf0_mk : ∀ v : ↥((visibleSet B (fun _ : Fin 1 ↦ 0))ᶜ),
          (f0 ((G.induce (visibleSet B (fun _ : Fin 1 ↦ 0))ᶜ).connectedComponentMk v)).val =
            v.1.val - 3 := fun _ ↦ rfl
      let e : InvisibleComp G B (fun _ : Fin 1 ↦ 0) ≃ Fin 4 :=
        Equiv.ofBijective f0
          ⟨fun C₁ C₂ ↦ C₁.ind fun a ↦ C₂.ind fun b heq' ↦ by
            have hval : a.1.val - 3 = b.1.val - 3 := by
              have := congrArg Fin.val heq'
              rwa [hf0_mk, hf0_mk] at this
            have ha := (hcompl_iff 0 a.1).1 a.2
            have hb := (hcompl_iff 0 b.1).1 b.2
            have hab : a = b := Subtype.ext
              ((by decide : ∀ x y : Fin 7, 1 < cbtDist 0 x.val → 1 < cbtDist 0 y.val →
                x.val - 3 = y.val - 3 → x = y) a.1 b.1 ha hb hval)
            subst hab; rfl,
          fun k ↦ by
            have hk : (⟨k.val + 3, by omega⟩ : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 0))ᶜ :=
              (hcompl_iff 0 _).2 (by fin_cases k <;> decide)
            refine ⟨(G.induce _).connectedComponentMk ⟨⟨k.val + 3, by omega⟩, hk⟩, ?_⟩
            apply Fin.ext
            rw [hf0_mk]
            dsimp; omega⟩
      simpa using Fintype.card_congr e
    · -- `x = 1`: invisible `{2, 5, 6}`, connected → 1 component
      let _ := hF (fun _ ↦ 1)
      have h2c : (2 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 1))ᶜ := (hcompl_iff 1 2).2 (by decide)
      have hconn1 : ∀ v : ↥((visibleSet B (fun _ : Fin 1 ↦ 1))ᶜ),
          (G.induce (visibleSet B (fun _ : Fin 1 ↦ 1))ᶜ).Reachable ⟨2, h2c⟩ v := by
        rintro ⟨v, hv⟩
        have hgt := (hcompl_iff 1 v).1 hv
        fin_cases v
        · exact absurd hgt (by decide)
        · exact absurd hgt (by decide)
        · exact .refl _
        · exact absurd hgt (by decide)
        · exact absurd hgt (by decide)
        · exact SimpleGraph.Adj.reachable
            ((completeBinaryTree_adj_iff 2 (2 : Fin 7) (5 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩))
        · exact SimpleGraph.Adj.reachable
            ((completeBinaryTree_adj_iff 2 (2 : Fin 7) (6 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩))
      let e : InvisibleComp G B (fun _ : Fin 1 ↦ 1) ≃ Fin 1 :=
        Equiv.ofBijective (fun _ ↦ 0)
          ⟨fun C₁ C₂ _ ↦ C₁.ind (fun a ↦ C₂.ind fun b ↦
            SimpleGraph.ConnectedComponent.sound ((hconn1 a).symm.trans (hconn1 b))),
          fun k ↦ ⟨(G.induce _).connectedComponentMk ⟨2, h2c⟩, Subsingleton.elim _ k⟩⟩
      simpa using Fintype.card_congr e
    · -- `x = 2`: invisible `{1, 3, 4}`, connected → 1 component
      let _ := hF (fun _ ↦ 2)
      have h1c : (1 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 2))ᶜ := (hcompl_iff 2 1).2 (by decide)
      have hconn2 : ∀ v : ↥((visibleSet B (fun _ : Fin 1 ↦ 2))ᶜ),
          (G.induce (visibleSet B (fun _ : Fin 1 ↦ 2))ᶜ).Reachable ⟨1, h1c⟩ v := by
        rintro ⟨v, hv⟩
        have hgt := (hcompl_iff 2 v).1 hv
        fin_cases v
        · exact absurd hgt (by decide)
        · exact .refl _
        · exact absurd hgt (by decide)
        · exact SimpleGraph.Adj.reachable
            ((completeBinaryTree_adj_iff 2 (1 : Fin 7) (3 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩))
        · exact SimpleGraph.Adj.reachable
            ((completeBinaryTree_adj_iff 2 (1 : Fin 7) (4 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩))
        · exact absurd hgt (by decide)
        · exact absurd hgt (by decide)
      let e : InvisibleComp G B (fun _ : Fin 1 ↦ 2) ≃ Fin 1 :=
        Equiv.ofBijective (fun _ ↦ 0)
          ⟨fun C₁ C₂ _ ↦ C₁.ind (fun a ↦ C₂.ind fun b ↦
            SimpleGraph.ConnectedComponent.sound ((hconn2 a).symm.trans (hconn2 b))),
          fun k ↦ ⟨(G.induce _).connectedComponentMk ⟨1, h1c⟩, Subsingleton.elim _ k⟩⟩
      simpa using Fintype.card_congr e
    · -- `x = 3`: invisible `{4}` and `{0, 2, 5, 6}` → 2 components
      dsimp only
      refine example31_leaf_two_comps 3 4 (by decide) (by decide) (by decide)
        (fun b hb hadj ↦ by rw [completeBinaryTree_adj_iff] at hadj; revert b hb hadj; decide)
        fun ⟨v, hv⟩ hne ↦ ?_
      have hgt := (hcompl_iff 3 v).1 hv
      have h0c : (0 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 3))ᶜ := (hcompl_iff 3 0).2 (by decide)
      have h2c : (2 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 3))ᶜ := (hcompl_iff 3 2).2 (by decide)
      have h02 : (G.induce (visibleSet B (fun _ : Fin 1 ↦ 3))ᶜ).Adj ⟨0, h0c⟩ ⟨2, h2c⟩ :=
        (completeBinaryTree_adj_iff 2 (0 : Fin 7) (2 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)
      fin_cases v
      · exact .refl _
      · exact absurd hgt (by decide)
      · exact h02.reachable
      · exact absurd hgt (by decide)
      · exact absurd rfl hne
      · exact h02.reachable.trans (SimpleGraph.Adj.reachable
          ((completeBinaryTree_adj_iff 2 (2 : Fin 7) (5 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)))
      · exact h02.reachable.trans (SimpleGraph.Adj.reachable
          ((completeBinaryTree_adj_iff 2 (2 : Fin 7) (6 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)))
    · -- `x = 4`: invisible `{3}` and `{0, 2, 5, 6}` → 2 components
      dsimp only
      refine example31_leaf_two_comps 4 3 (by decide) (by decide) (by decide)
        (fun b hb hadj ↦ by rw [completeBinaryTree_adj_iff] at hadj; revert b hb hadj; decide)
        fun ⟨v, hv⟩ hne ↦ ?_
      have hgt := (hcompl_iff 4 v).1 hv
      have h0c : (0 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 4))ᶜ := (hcompl_iff 4 0).2 (by decide)
      have h2c : (2 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 4))ᶜ := (hcompl_iff 4 2).2 (by decide)
      have h02 : (G.induce (visibleSet B (fun _ : Fin 1 ↦ 4))ᶜ).Adj ⟨0, h0c⟩ ⟨2, h2c⟩ :=
        (completeBinaryTree_adj_iff 2 (0 : Fin 7) (2 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)
      fin_cases v
      · exact .refl _
      · exact absurd hgt (by decide)
      · exact h02.reachable
      · exact absurd rfl hne
      · exact absurd hgt (by decide)
      · exact h02.reachable.trans (SimpleGraph.Adj.reachable
          ((completeBinaryTree_adj_iff 2 (2 : Fin 7) (5 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)))
      · exact h02.reachable.trans (SimpleGraph.Adj.reachable
          ((completeBinaryTree_adj_iff 2 (2 : Fin 7) (6 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)))
    · -- `x = 5`: invisible `{6}` and `{0, 1, 3, 4}` → 2 components
      dsimp only
      refine example31_leaf_two_comps 5 6 (by decide) (by decide) (by decide)
        (fun b hb hadj ↦ by rw [completeBinaryTree_adj_iff] at hadj; revert b hb hadj; decide)
        fun ⟨v, hv⟩ hne ↦ ?_
      have hgt := (hcompl_iff 5 v).1 hv
      have h0c : (0 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 5))ᶜ := (hcompl_iff 5 0).2 (by decide)
      have h1c : (1 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 5))ᶜ := (hcompl_iff 5 1).2 (by decide)
      have h01 : (G.induce (visibleSet B (fun _ : Fin 1 ↦ 5))ᶜ).Adj ⟨0, h0c⟩ ⟨1, h1c⟩ :=
        (completeBinaryTree_adj_iff 2 (0 : Fin 7) (1 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)
      fin_cases v
      · exact .refl _
      · exact h01.reachable
      · exact absurd hgt (by decide)
      · exact h01.reachable.trans (SimpleGraph.Adj.reachable
          ((completeBinaryTree_adj_iff 2 (1 : Fin 7) (3 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)))
      · exact h01.reachable.trans (SimpleGraph.Adj.reachable
          ((completeBinaryTree_adj_iff 2 (1 : Fin 7) (4 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)))
      · exact absurd hgt (by decide)
      · exact absurd rfl hne
    · -- `x = 6`: invisible `{5}` and `{0, 1, 3, 4}` → 2 components
      dsimp only
      refine example31_leaf_two_comps 6 5 (by decide) (by decide) (by decide)
        (fun b hb hadj ↦ by rw [completeBinaryTree_adj_iff] at hadj; revert b hb hadj; decide)
        fun ⟨v, hv⟩ hne ↦ ?_
      have hgt := (hcompl_iff 6 v).1 hv
      have h0c : (0 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 6))ᶜ := (hcompl_iff 6 0).2 (by decide)
      have h1c : (1 : Fin 7) ∈ (visibleSet B (fun _ : Fin 1 ↦ 6))ᶜ := (hcompl_iff 6 1).2 (by decide)
      have h01 : (G.induce (visibleSet B (fun _ : Fin 1 ↦ 6))ᶜ).Adj ⟨0, h0c⟩ ⟨1, h1c⟩ :=
        (completeBinaryTree_adj_iff 2 (0 : Fin 7) (1 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)
      fin_cases v
      · exact .refl _
      · exact h01.reachable
      · exact absurd hgt (by decide)
      · exact h01.reachable.trans (SimpleGraph.Adj.reachable
          ((completeBinaryTree_adj_iff 2 (1 : Fin 7) (3 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)))
      · exact h01.reachable.trans (SimpleGraph.Adj.reachable
          ((completeBinaryTree_adj_iff 2 (1 : Fin 7) (4 : Fin 7)).2 (Or.inl ⟨by decide, rfl⟩)))
      · exact absurd rfl hne
      · exact absurd hgt (by decide)
  have hsum_eq : (∑ x : PositionVec (Fin 7) 1,
      2 ^ @Fintype.card (InvisibleComp G B x) (hF x)) = 36 := by
    have h1 : (∑ x : PositionVec (Fin 7) 1,
        2 ^ @Fintype.card (InvisibleComp G B x) (hF x)) =
        ∑ v : Fin 7, 2 ^ (match v.val with | 0 => 4 | 1 | 2 => 1 | _ => 2) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 7)) _ _ fun x ↦ ?_
      have hx : x = fun _ : Fin 1 ↦ x 0 := funext fun k ↦ by
        have hk : k = 0 := Subsingleton.elim k 0
        subst hk; rfl
      rw [hx]
      exact congrArg (2 ^ ·) (hcard_x (x 0))
    rw [h1]
    decide
  constructor
  · rw [Nat.card_eq_fintype_card, card_placed_infoState G B 1 hF, hsum_eq]
  · rw [Nat.card_eq_fintype_card, card_infoState G B 1 hF, hsum_eq]

/-! ### Example 3.2 (``, Table 2, `main.tex:707–802`) -/

/-- Directed edge predicate defining the 12-vertex graph of Example 3.2. -/
@[expose] def example32Edge (i j : ℕ) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 3) ||
  (i == 3 && j == 4) || (i == 4 && j == 5) || (i == 3 && j == 6) ||
  (i == 6 && j == 7) || (i == 4 && j == 7) || (i == 3 && j == 8) ||
  (i == 8 && j == 9) || (i == 8 && j == 10) || (i == 10 && j == 11)

/-- The 12-vertex graph matching all 7 component partitions in Table 2 of Example 3.2
(`main.tex:768–795`; `fig0401a.pdf` is not bundled in the staged source). -/
def example32Graph : SimpleGraph (Fin 12) where
  Adj u v := example32Edge u.val v.val = true ∨ example32Edge v.val u.val = true
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [example32Edge] at h⟩

/-- Adjacency characterization of `example32Graph`. -/
theorem example32Graph_adj_iff (u v : Fin 12) :
    example32Graph.Adj u v ↔
      example32Edge u.val v.val = true ∨ example32Edge v.val u.val = true := by
  rfl

instance instDecidableRelExample32Graph : DecidableRel example32Graph.Adj := fun u v ↦
  decidable_of_iff _ (example32Graph_adj_iff u v).symm

private def example32VisFn (i j : Fin 12) : Bool :=
  match i.val with
  | 0 => j.val ∈ [0, 1]
  | 1 => j.val ∈ [0, 1, 2]
  | 2 => j.val ∈ [1, 2, 3, 8]
  | 3 => j.val ∈ [2, 3, 4, 6, 7, 8]
  | 4 => j.val ∈ [3, 4, 5, 6, 7]
  | 5 => j.val ∈ [4, 5]
  | 6 => j.val ∈ [3, 4, 6, 7]
  | 7 => j.val ∈ [4, 6, 7]
  | 8 => j.val ∈ [2, 3, 8, 9, 10, 11]
  | 9 => j.val ∈ [8, 9, 10, 11]
  | 10 => j.val ∈ [8, 9, 10, 11]
  | _ => j.val ∈ [8, 9, 10, 11]

/-- Verbatim `12 × 12` straight-line visibility matrix `B` from Example 3.2
(`main.tex:717–733`, 0-indexed). -/
def example32VisMatrix : Matrix (Fin 12) (Fin 12) Bool :=
  Matrix.of example32VisFn

private theorem example32VisMatrix_apply (i j : Fin 12) :
    example32VisMatrix i j = example32VisFn i j := by
  rfl

private theorem example32_step_sub (S₁ S₂ : Fin 12 → Bool) (x : Fin 12)
    (hstep : ∀ y : Fin 12,
      example32VisFn x y = false → S₂ y = false →
        S₁ y = false ∧ ∀ z : Fin 12, example32VisFn x z = false →
          (example32Edge y.val z.val = true ∨ example32Edge z.val y.val = true) →
          S₂ z = false)
    (d : ContaminationVec (Fin 12)) (hd : ∀ w : Fin 12, d w = true → S₁ w = true) :
    ∀ y : Fin 12,
      evolveDirtyInf example32Graph example32VisMatrix d (fun _ : Fin 1 ↦ x) y = true →
        S₂ y = true := by
  intro y hy
  by_contra hnot
  have hS2 : S₂ y = false := by cases h : S₂ y <;> simp_all
  rw [evolveDirtyInf_eq_true_iff] at hy
  obtain ⟨hyc, w, hwc, hdw, hreach⟩ := hy
  have hcompl : ∀ z : Fin 12,
      z ∈ (visibleSet example32VisMatrix (fun _ : Fin 1 ↦ x))ᶜ ↔
        example32VisFn x z = false := by
    intro z
    rw [mem_compl_visibleSet_iff]
    constructor
    · intro h; simpa [example32VisMatrix_apply] using h 0
    · intro h k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      simpa [example32VisMatrix_apply] using h
  have hclosed : ∀ {a b : ↥((visibleSet example32VisMatrix (fun _ : Fin 1 ↦ x))ᶜ)},
      (example32Graph.induce _).Walk a b → S₂ b.1 = false → S₂ a.1 = false := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons u v z hadj q ih =>
      intro hz
      have hv : S₂ v.1 = false := ih hz
      have hadj' := (example32Graph_adj_iff v.1 u.1).1 hadj.symm
      exact (hstep v.1 ((hcompl v.1).1 v.2) hv).2 u.1 ((hcompl u.1).1 u.2) hadj'
  obtain ⟨p⟩ := hreach
  have hwS2 : S₂ w = false := hclosed p hS2
  have hwS1 : S₁ w = false := (hstep w ((hcompl w).1 hwc) hwS2).1
  have hwT : S₁ w = true := hd w hdw
  simp [hwS1] at hwT

private def ex32S : Fin 8 → Fin 12 → Bool
  | 0, _ => true
  | 1, v => !(v.val ∈ [0, 1])
  | 2, v => !(v.val ∈ [0, 1, 2])
  | 3, v => !(v.val ∈ [0, 1, 2, 3, 8])
  | 4, v => !(v.val ∈ [0, 1, 2, 3, 4, 6, 7, 8])
  | 5, v => !(v.val ∈ [0, 1, 2, 3, 8, 9, 10, 11])
  | 6, v => v.val == 5
  | 7, _ => false

/-- **Example 3.2 Table 2 Verification (``, `main.tex:760–802`)**:
The Table 2 schedule `1 → 2 → 3 → 4 → 9 → 4 → 5` (0-indexed `[0, 1, 2, 3, 8, 3, 4]`) clears
`example32Graph` under `example32VisMatrix`. -/
theorem example32_table2_clears :
    let c : Fin 12 → ControlVec (Fin 12) 1 := fun v _ ↦ v
    IsClearingSchedule example32Graph example32VisMatrix
      [c 0, c 1, c 2, c 3, c 8, c 3, c 4] := by
  dsimp only
  let c : Fin 12 → ControlVec (Fin 12) 1 := fun v _ ↦ v
  rw [isClearingSchedule_iff]
  constructor
  · simp only [isLegalSchedule_cons_cons_iff, isLegalSchedule_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _; right; rw [example32Graph_adj_iff]; decide)
  · have h1 : ∀ y, evolveDirtyInf example32Graph example32VisMatrix
        (allDirty (Fin 12)) (c 0) y = true → ex32S 1 y = true :=
      example32_step_sub (ex32S 0) (ex32S 1) 0 (by decide) _ (fun _ _ ↦ rfl)
    have h2 := example32_step_sub (ex32S 1) (ex32S 2) 1 (by decide) _ h1
    have h3 := example32_step_sub (ex32S 2) (ex32S 3) 2 (by decide) _ h2
    have h4 := example32_step_sub (ex32S 3) (ex32S 4) 3 (by decide) _ h3
    have h5 := example32_step_sub (ex32S 4) (ex32S 5) 8 (by decide) _ h4
    have h6 := example32_step_sub (ex32S 5) (ex32S 6) 3 (by decide) _ h5
    have h7 := example32_step_sub (ex32S 6) (ex32S 7) 4 (by decide) _ h6
    simp only [runScheduleInf_cons, runScheduleInf_nil, evolveStateInf_eq,
      SearchState.dirtyVec_init, SearchState.dirtyVec_placed, SearchState.isClear_placed_iff]
    intro y
    cases hy : evolveDirtyInf example32Graph example32VisMatrix
        (evolveDirtyInf example32Graph example32VisMatrix
          (evolveDirtyInf example32Graph example32VisMatrix
            (evolveDirtyInf example32Graph example32VisMatrix
              (evolveDirtyInf example32Graph example32VisMatrix
                (evolveDirtyInf example32Graph example32VisMatrix
                  (evolveDirtyInf example32Graph example32VisMatrix
                    (allDirty (Fin 12)) (c 0)) (c 1)) (c 2)) (c 3)) (c 8)) (c 3)) (c 4) y with
    | false => rfl
    | true => exact absurd (h7 y hy) (by simp [ex32S])

/-! ### Non-Vacuity Witness for the LVGS Algorithm on a Non-Degenerate Intended-Domain Graph -/

/-- Joint non-vacuity witness showing that `lvgsAlgorithm` returns a concrete optimal clearing
schedule of total length `3` (`2` movement steps) on the 7-vertex depth-`2` complete binary tree
with `L = 1` visibility (Example 3.1 / Table 3). -/
theorem nonvacuity_lvgsAlgorithm_example31 :
    ∃ sched : List (ControlVec (Fin 7) 1),
      lvgsAlgorithm (completeBinaryTree 2) (distanceVisibility (completeBinaryTree 2) 1) 1 =
        some (3, sched) ∧
      IsClearingSchedule (completeBinaryTree 2)
        (distanceVisibility (completeBinaryTree 2) 1) sched ∧
      IsSpeedClearingSchedule (completeBinaryTree 2)
        (distanceVisibility (completeBinaryTree 2) 1) 7 sched := by
  let G : SimpleGraph (Fin 7) := completeBinaryTree 2
  let B := distanceVisibility G 1
  have hcl : IsClearable G B 1 := by
    rw [← minClearingMoves_ne_top_iff, example31_minClearingMoves]
    exact ENat.natCast_ne_top 2
  obtain ⟨⟨cost, sched⟩, halg⟩ :=
    Option.isSome_iff_exists.1 ((lvgsAlgorithm_isSome_iff G B 1).2 hcl)
  have hsound := lvgsAlgorithm_sound G B 1 halg
  have hopt := lvgsAlgorithm_optimal G B 1 halg
  have hmoves := hopt.2.1
  rw [example31_minClearingMoves] at hmoves
  have hpos : 0 < cost := hsound.2.2 ▸ length_pos_of_isClearingSchedule hsound.1
  have hc1 : cost - 1 = 2 := by exact_mod_cast hmoves.symm
  have hcost : cost = 3 := by omega
  subst hcost
  refine ⟨sched, halg, hsound.1, ?_⟩
  exact (isSpeedClearingSchedule_card_iff G B sched).2 hsound.1

end Papers.arxiv_2105_06150
