module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Slobodin, Gary MacGillivray, Wendy
   Myrvold, "Proving exact values for the $2$-limited broadcast domination number on grid
   graphs", arXiv:2110.08943, https://arxiv.org/abs/2110.08943, DOI:
   https://doi.org/10.46298/dmtcs.11478. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Broadcast
public import PaperLib.Combinatorics.VertexSpan.Metric

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Shared Definitions, Automaton Data Types, and Grid Window Embeddings

Shared foundations for the formalization of `arXiv:2110.08943`,
proved under standard Lean axioms inside `namespace Papers.arxiv_2110_08943`:
1. Modulo-`6` and modulo-`10` remainder functions appearing in exact formulas and upper bounds for
   $2$-limited broadcast domination numbers on four-row grids, cylinders, and tori.
2. Finite-state transfer-automaton data types (`Mask6`, `Perm6`, `ColMove`, `RawState`,
   `AutoState`, `StateTrie`) for certified column-transfer lower bounds on narrow strips and tori.
3. Column subsets (`gridColSet`, `gridCoreCols`, `gridInnerCols`), cyclic window embeddings
   (`stripEmbed`), and broadcast pushforwards (`stripPush`) between $G \mathbin{\square} P_k$ and
   $G \mathbin{\square} C_{n_0}$.

## Main declarations

- **Residue functions**: `Papers.arxiv_2110_08943.cycleFourRes`,
  `Papers.arxiv_2110_08943.pathCycleFourUpperRes`,
  `Papers.arxiv_2110_08943.pathFourCycleRes`,
  `Papers.arxiv_2110_08943.pathFourPathRes`.
- **Transfer-automaton data types**: `Papers.arxiv_2110_08943.Mask6`,
  `Papers.arxiv_2110_08943.Perm6`, `Papers.arxiv_2110_08943.ColMove`,
  `Papers.arxiv_2110_08943.RawState`, `Papers.arxiv_2110_08943.AutoState`,
  `Papers.arxiv_2110_08943.StateTrie`.
- **Grid window sets and cyclic strip embeddings**: `Papers.arxiv_2110_08943.gridColSet`,
  `Papers.arxiv_2110_08943.gridCoreCols`, `Papers.arxiv_2110_08943.gridInnerCols`,
  `Papers.arxiv_2110_08943.stripEmbed`, `Papers.arxiv_2110_08943.stripEmbed_injective`,
  `Papers.arxiv_2110_08943.edist_stripEmbed_le`,
  `Papers.arxiv_2110_08943.exists_stripEmbed_eq_and_edist_eq_of_edist_le_two`,
  `Papers.arxiv_2110_08943.stripPush`, `Papers.arxiv_2110_08943.stripPush_isLimitedBroadcast`,
  `Papers.arxiv_2110_08943.broadcastCost_stripPush`,
  `Papers.arxiv_2110_08943.broadcastRange_stripPush_eq_image`.

## Source correspondence

Corresponds to `computational_paper.tex` (`arXiv:2110.08943`):
- ``, ``, ``,
  ``, ``, ``:
  `cycleFourRes`, `pathCycleFourUpperRes`, `pathFourCycleRes`, `pathFourPathRes`.
- ``, ``: `gridColSet`, `gridCoreCols`,
  `gridInnerCols`, `stripEmbed`, `stripPush`, `broadcastCost_stripPush`,
  `broadcastRange_stripPush_eq_image`, plus finite-state transfer-automaton carriers `Mask6`,
  `Perm6`, `ColMove`, `RawState`, `AutoState`, `StateTrie`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 1. Modulo-`6` and Modulo-`10` Residue Functions -/

/-- Modulo-`6` remainder term for the `2`-limited broadcast domination number of
`cycleGraph 4 □ cycleGraph n`. -/
@[expose] def cycleFourRes (r : ℕ) : ℕ :=
  match r with
  | 0 => 0
  | 1 | 2 => 2
  | 3 | 4 => 3
  | _ => 4

lemma cycleFourRes_def (r : ℕ) :
    cycleFourRes r =
      if r = 0 then 0 else if r = 1 ∨ r = 2 then 2 else if r = 3 ∨ r = 4 then 3 else 4 := by
  rcases r with _ | _ | _ | _ | _ | r <;> rfl

@[simp] lemma cycleFourRes_zero : cycleFourRes 0 = 0 := rfl
@[simp] lemma cycleFourRes_one : cycleFourRes 1 = 2 := rfl
@[simp] lemma cycleFourRes_two : cycleFourRes 2 = 2 := rfl
@[simp] lemma cycleFourRes_three : cycleFourRes 3 = 3 := rfl
@[simp] lemma cycleFourRes_four : cycleFourRes 4 = 3 := rfl
@[simp] lemma cycleFourRes_five : cycleFourRes 5 = 4 := rfl
@[simp] lemma cycleFourRes_add_five (r : ℕ) : cycleFourRes (r + 5) = 4 := rfl
lemma cycleFourRes_of_five_le {r : ℕ} (hr : 5 ≤ r) : cycleFourRes r = 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 5 := ⟨r - 5, by omega⟩; rfl

/-- Modulo-`6` upper-bound remainder term for `pathGraph m □ cycleGraph 4`. -/
@[expose] def pathCycleFourUpperRes (r : ℕ) : ℕ :=
  match r with
  | 0 => 1
  | 1 | 2 => 2
  | 3 => 3
  | _ => 4

lemma pathCycleFourUpperRes_def (r : ℕ) :
    pathCycleFourUpperRes r =
      if r = 0 then 1 else if r = 1 ∨ r = 2 then 2 else if r = 3 then 3 else 4 := by
  rcases r with _ | _ | _ | _ | r <;> rfl

@[simp] lemma pathCycleFourUpperRes_zero : pathCycleFourUpperRes 0 = 1 := rfl
@[simp] lemma pathCycleFourUpperRes_one : pathCycleFourUpperRes 1 = 2 := rfl
@[simp] lemma pathCycleFourUpperRes_two : pathCycleFourUpperRes 2 = 2 := rfl
@[simp] lemma pathCycleFourUpperRes_three : pathCycleFourUpperRes 3 = 3 := rfl
@[simp] lemma pathCycleFourUpperRes_four : pathCycleFourUpperRes 4 = 4 := rfl
@[simp] lemma pathCycleFourUpperRes_five : pathCycleFourUpperRes 5 = 4 := rfl
@[simp] lemma pathCycleFourUpperRes_add_four (r : ℕ) : pathCycleFourUpperRes (r + 4) = 4 := rfl
lemma pathCycleFourUpperRes_of_four_le {r : ℕ} (hr : 4 ≤ r) : pathCycleFourUpperRes r = 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 4 := ⟨r - 4, by omega⟩; rfl

/-- Modulo-`10` remainder term for the `2`-limited broadcast domination number of
`pathGraph 4 □ cycleGraph n`. -/
@[expose] def pathFourCycleRes (r : ℕ) : ℕ :=
  match r with
  | 0 => 0
  | 1 | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 | 6 => 5
  | 7 => 6
  | 8 => 7
  | _ => 8

lemma pathFourCycleRes_def (r : ℕ) :
    pathFourCycleRes r =
      if r = 0 then 0 else if r = 1 ∨ r = 2 then 2 else if r = 3 then 3 else if r = 4 then 4
      else if r = 5 ∨ r = 6 then 5 else if r = 7 then 6 else if r = 8 then 7 else 8 := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;> rfl

@[simp] lemma pathFourCycleRes_zero : pathFourCycleRes 0 = 0 := rfl
@[simp] lemma pathFourCycleRes_one : pathFourCycleRes 1 = 2 := rfl
@[simp] lemma pathFourCycleRes_two : pathFourCycleRes 2 = 2 := rfl
@[simp] lemma pathFourCycleRes_three : pathFourCycleRes 3 = 3 := rfl
@[simp] lemma pathFourCycleRes_four : pathFourCycleRes 4 = 4 := rfl
@[simp] lemma pathFourCycleRes_five : pathFourCycleRes 5 = 5 := rfl
@[simp] lemma pathFourCycleRes_six : pathFourCycleRes 6 = 5 := rfl
@[simp] lemma pathFourCycleRes_seven : pathFourCycleRes 7 = 6 := rfl
@[simp] lemma pathFourCycleRes_eight : pathFourCycleRes 8 = 7 := rfl
@[simp] lemma pathFourCycleRes_nine : pathFourCycleRes 9 = 8 := rfl
@[simp] lemma pathFourCycleRes_add_nine (r : ℕ) : pathFourCycleRes (r + 9) = 8 := rfl
lemma pathFourCycleRes_of_nine_le {r : ℕ} (hr : 9 ≤ r) : pathFourCycleRes r = 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 9 := ⟨r - 9, by omega⟩; rfl

/-- Modulo-`10` upper-bound remainder term for `pathGraph 4 □ pathGraph n`. -/
@[expose] def pathFourPathRes (r : ℕ) : ℕ :=
  match r with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | _ => 8

lemma pathFourPathRes_def (r : ℕ) :
    pathFourPathRes r =
      if r = 0 then 1 else if r = 1 then 2 else if r = 2 then 3 else if r = 3 ∨ r = 4 then 4
      else if r = 5 then 5 else if r = 6 then 6 else if r = 7 then 7 else 8 := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> rfl

@[simp] lemma pathFourPathRes_zero : pathFourPathRes 0 = 1 := rfl
@[simp] lemma pathFourPathRes_one : pathFourPathRes 1 = 2 := rfl
@[simp] lemma pathFourPathRes_two : pathFourPathRes 2 = 3 := rfl
@[simp] lemma pathFourPathRes_three : pathFourPathRes 3 = 4 := rfl
@[simp] lemma pathFourPathRes_four : pathFourPathRes 4 = 4 := rfl
@[simp] lemma pathFourPathRes_five : pathFourPathRes 5 = 5 := rfl
@[simp] lemma pathFourPathRes_six : pathFourPathRes 6 = 6 := rfl
@[simp] lemma pathFourPathRes_seven : pathFourPathRes 7 = 7 := rfl
@[simp] lemma pathFourPathRes_eight : pathFourPathRes 8 = 8 := rfl
@[simp] lemma pathFourPathRes_nine : pathFourPathRes 9 = 8 := rfl
@[simp] lemma pathFourPathRes_add_eight (r : ℕ) : pathFourPathRes (r + 8) = 8 := rfl
lemma pathFourPathRes_of_eight_le {r : ℕ} (hr : 8 ≤ r) : pathFourPathRes r = 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 8 := ⟨r - 8, by omega⟩; rfl

end Papers.arxiv_2110_08943

end

@[expose] public section

namespace Papers.arxiv_2110_08943

/-! ### 2. Transfer-Automaton Data Types -/

/-- Six-bit boolean row-coverage mask for strips of height up to `6`. -/
@[ext]
structure Mask6 where
  /-- Bit `0`. -/
  b0 : Bool
  /-- Bit `1`. -/
  b1 : Bool
  /-- Bit `2`. -/
  b2 : Bool
  /-- Bit `3`. -/
  b3 : Bool
  /-- Bit `4`. -/
  b4 : Bool
  /-- Bit `5`. -/
  b5 : Bool
  deriving DecidableEq

/-- Six-entry row-index map representing a permutation of `{0, ..., m - 1}` fixing `{m, ..., 5}`. -/
@[ext]
structure Perm6 where
  /-- Image of `0`. -/
  p0 : Nat
  /-- Image of `1`. -/
  p1 : Nat
  /-- Image of `2`. -/
  p2 : Nat
  /-- Image of `3`. -/
  p3 : Nat
  /-- Image of `4`. -/
  p4 : Nat
  /-- Image of `5`. -/
  p5 : Nat
  deriving DecidableEq

/-- Summary of a single column's broadcast contribution at horizontal distances `0`, `1`, `2`,
together with its column broadcast cost. -/
@[ext]
structure ColMove where
  /-- Rows covered in the same column (horizontal distance `0`). -/
  c0 : Mask6
  /-- Rows covered in adjacent columns (horizontal distance `1`). -/
  c1 : Mask6
  /-- Rows covered at horizontal distance `2`. -/
  c2 : Mask6
  /-- Total broadcast strength in this column. -/
  cost : Nat
  deriving DecidableEq

/-- Uncanonicalized `4`-tuple row-mask state tracking coverage across a `4`-column boundary. -/
@[ext]
structure RawState where
  /-- Rows already covered in the incoming column. -/
  p1 : Mask6
  /-- Rows already covered one column after the incoming column. -/
  p2 : Mask6
  /-- Uncovered rows two columns back (must be covered by `mv.c2`). -/
  u2 : Mask6
  /-- Uncovered rows one column back. -/
  u1 : Mask6
  deriving DecidableEq

/-- Automaton state annotated with potential `phi`, SCC topological level `lvl`, and modular
phase `th`. -/
@[ext]
structure AutoState where
  /-- Underlying canonical `4`-tuple row-mask state. -/
  raw : RawState
  /-- Nonnegative integer potential for amortized cost charging. -/
  phi : Nat
  /-- Topological level for low-slack transitions (`v.lvl ≤ u.lvl`). -/
  lvl : Nat
  /-- Phase residue witness modulo `p` inside each strongly connected component. -/
  th : Nat
  deriving DecidableEq

/-- Binary decision trie over the `24` bits of `RawState` mapping canonical states to their
annotated `AutoState` certificates without hash collisions. -/
inductive StateTrie where
  /-- Leaf storing a single `AutoState` entry. -/
  | leaf : AutoState → StateTrie
  /-- Branch on `RawState.getBit x bit`: `false` goes left, `true` goes right. -/
  | branch : Nat → StateTrie → StateTrie → StateTrie
  deriving DecidableEq

end Papers.arxiv_2110_08943

end

public section

namespace Papers.arxiv_2110_08943

open SimpleGraph

/-! ### 3. Grid Columns, Window Embeddings, and Broadcast Pushforward -/

section GridWindow

/-- Vertices of `V × Fin k` lying in column `j`. -/
def gridColSet (V : Type*) {k : ℕ} (j : Fin k) : Set (V × Fin k) :=
  {x | x.2 = j}

lemma gridColSet_def (V : Type*) {k : ℕ} (j : Fin k) :
    gridColSet V j = {x | x.2 = j} := Eq.symm rfl

@[simp, grind =] lemma mem_gridColSet {V : Type*} {k : ℕ} {j : Fin k} {x : V × Fin k} :
    x ∈ gridColSet V j ↔ x.2 = j := Iff.rfl

/-- Core column region (`0`-indexed columns `4 .. k - 5`) of `V × Fin k`. -/
def gridCoreCols (V : Type*) (k : ℕ) : Set (V × Fin k) :=
  {x | 4 ≤ x.2.val ∧ x.2.val + 5 ≤ k}

lemma gridCoreCols_def (V : Type*) (k : ℕ) :
    gridCoreCols V k = {x | 4 ≤ x.2.val ∧ x.2.val + 5 ≤ k} := Eq.symm rfl

@[simp, grind =] lemma mem_gridCoreCols {V : Type*} {k : ℕ} {x : V × Fin k} :
    x ∈ gridCoreCols V k ↔ 4 ≤ x.2.val ∧ x.2.val + 5 ≤ k := Iff.rfl

/-- Interior column region (`0`-indexed columns `6 .. k - 7`) of `V × Fin k`. -/
def gridInnerCols (V : Type*) (k : ℕ) : Set (V × Fin k) :=
  {x | 6 ≤ x.2.val ∧ x.2.val + 7 ≤ k}

lemma gridInnerCols_def (V : Type*) (k : ℕ) :
    gridInnerCols V k = {x | 6 ≤ x.2.val ∧ x.2.val + 7 ≤ k} := Eq.symm rfl

@[simp, grind =] lemma mem_gridInnerCols {V : Type*} {k : ℕ} {x : V × Fin k} :
    x ∈ gridInnerCols V k ↔ 6 ≤ x.2.val ∧ x.2.val + 7 ≤ k := Iff.rfl

lemma gridInnerCols_subset_gridCoreCols (V : Type*) (k : ℕ) :
    gridInnerCols V k ⊆ gridCoreCols V k := by
  rintro x ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

/-- Cyclic column-window map embedding `V × Fin k` into `V × Fin n₀` starting at column offset
`j₀ : Fin n₀`. -/
@[expose] def stripEmbed (V : Type*) {k n₀ : ℕ} (j₀ : Fin n₀) (x : V × Fin k) : V × Fin n₀ :=
  have := j₀.neZero
  (x.1, j₀ + Fin.ofNat n₀ x.2.val)

lemma stripEmbed_def (V : Type*) {k n₀ : ℕ} (j₀ : Fin n₀) (x : V × Fin k) :
    stripEmbed V j₀ x = (have := j₀.neZero; (x.1, j₀ + Fin.ofNat n₀ x.2.val)) := rfl

@[simp, grind =] lemma stripEmbed_apply (V : Type*) {k n₀ : ℕ} [NeZero n₀] (j₀ : Fin n₀)
    (x : V × Fin k) :
    stripEmbed V j₀ x = (x.1, j₀ + Fin.ofNat n₀ x.2.val) := rfl

@[simp] lemma stripEmbed_fst (V : Type*) {k n₀ : ℕ} (j₀ : Fin n₀) (x : V × Fin k) :
    (stripEmbed V j₀ x).1 = x.1 := rfl

/-- When `k ≤ n₀`, the `k`-column window map `stripEmbed V j₀` is injective. -/
theorem stripEmbed_injective (V : Type*) {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀) :
    Function.Injective (stripEmbed V (k := k) j₀) := by
  have := j₀.neZero
  rintro ⟨v₁, a₁⟩ ⟨v₂, a₂⟩ hxy
  simp only [stripEmbed_apply, Prod.mk.injEq] at hxy
  have h3 : (Fin.ofNat n₀ a₁.val).val = (Fin.ofNat n₀ a₂.val).val :=
    congrArg Fin.val (add_left_cancel hxy.2)
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  exact Prod.ext hxy.1 (Fin.ext h3)

private lemma cycleDist_stripEmbed_snd_le {k n₀ : ℕ} (j₀ : Fin n₀) (a b : Fin k) :
    cycleDist n₀ (have := j₀.neZero; j₀ + Fin.ofNat n₀ a.val)
        (have := j₀.neZero; j₀ + Fin.ofNat n₀ b.val) ≤
      Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) := by
  have := j₀.neZero
  rcases le_total a.val b.val with hab | hba
  · have hsub : (j₀ + Fin.ofNat n₀ b.val) - (j₀ + Fin.ofNat n₀ a.val) =
        Fin.ofNat n₀ (b.val - a.val) := by
      have hadd : Fin.ofNat n₀ a.val + Fin.ofNat n₀ (b.val - a.val) = Fin.ofNat n₀ b.val := by
        ext
        simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
        rw [Nat.add_sub_of_le hab]
      rw [← hadd, add_sub_add_left_eq_sub, add_sub_cancel_left]
    rw [cycleDist_def, hsub, Fin.val_ofNat]
    exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  · have hsub : (j₀ + Fin.ofNat n₀ a.val) - (j₀ + Fin.ofNat n₀ b.val) =
        Fin.ofNat n₀ (a.val - b.val) := by
      have hadd : Fin.ofNat n₀ b.val + Fin.ofNat n₀ (a.val - b.val) = Fin.ofNat n₀ a.val := by
        ext
        simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
        rw [Nat.add_sub_of_le hba]
      rw [← hadd, add_sub_add_left_eq_sub, add_sub_cancel_left]
    rw [cycleDist_def, hsub, Fin.val_ofNat]
    exact (min_le_right _ _).trans ((Nat.mod_le _ _).trans (by omega))

/-- `stripEmbed V j₀` is distance-nonincreasing from `G □ pathGraph k` to `G □ cycleGraph n₀`. -/
theorem edist_stripEmbed_le {V : Type*} (G : SimpleGraph V) {k n₀ : ℕ} (j₀ : Fin n₀)
    (x y : V × Fin k) :
    (G □ cycleGraph n₀).edist (stripEmbed V j₀ x) (stripEmbed V j₀ y) ≤
      (G □ pathGraph k).edist x y := by
  rw [edist_boxProd, edist_boxProd, edist_cycleGraph, edist_pathGraph]
  exact add_le_add le_rfl (Nat.cast_le.mpr (cycleDist_stripEmbed_snd_le j₀ x.2 y.2))

/-- Local radius-`2` ball reflection: when `k ≤ n₀` and `x` lies in `0`-indexed columns
`2 .. k - 3`, any vertex `z` of `G □ cycleGraph n₀` within extended distance `2` of
`stripEmbed V j₀ x` is the image `stripEmbed V j₀ y` of a vertex `y` in `V × Fin k` at the exact
same extended distance from `x` in `G □ pathGraph k`. -/
theorem exists_stripEmbed_eq_and_edist_eq_of_edist_le_two {V : Type*} (G : SimpleGraph V)
    {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀) {x : V × Fin k}
    (hx : 2 ≤ x.2.val ∧ x.2.val + 3 ≤ k) {z : V × Fin n₀}
    (hz : (G □ cycleGraph n₀).edist (stripEmbed V j₀ x) z ≤ 2) :
    ∃ y : V × Fin k, stripEmbed V j₀ y = z ∧
      (G □ pathGraph k).edist x y = (G □ cycleGraph n₀).edist (stripEmbed V j₀ x) z := by
  have := j₀.neZero
  have hn5 : 5 ≤ n₀ := by omega
  have hcd_enat : (cycleDist n₀ (j₀ + Fin.ofNat n₀ x.2.val) z.2 : ℕ∞) ≤ 2 := by
    have hbox := hz
    rw [stripEmbed_apply, edist_boxProd, edist_cycleGraph] at hbox
    exact le_add_self.trans hbox
  have hcd : cycleDist n₀ (j₀ + Fin.ofNat n₀ x.2.val) z.2 ≤ 2 := by exact_mod_cast hcd_enat
  rw [cycleDist_def] at hcd
  rcases min_choice (z.2 - (j₀ + Fin.ofNat n₀ x.2.val)).val
      ((j₀ + Fin.ofNat n₀ x.2.val) - z.2).val with hmin | hmin
  · set δ := (z.2 - (j₀ + Fin.ofNat n₀ x.2.val)).val
    have hδ : δ ≤ 2 := hmin ▸ hcd
    let y : V × Fin k := (z.1, ⟨x.2.val + δ, by omega⟩)
    have hy_emb : stripEmbed V j₀ y = z := by
      ext
      · rfl
      · simp only [stripEmbed_apply, y]
        have hadd : Fin.ofNat n₀ x.2.val + Fin.ofNat n₀ δ = Fin.ofNat n₀ (x.2.val + δ) := by
          ext; simp [Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]
        have hfin : Fin.ofNat n₀ δ = z.2 - (j₀ + Fin.ofNat n₀ x.2.val) := by
          ext; simp [δ]
        rw [← hadd, hfin, ← add_assoc, add_sub_cancel]
    refine ⟨y, hy_emb, le_antisymm ?_ (hy_emb ▸ edist_stripEmbed_le G j₀ x y)⟩
    rw [stripEmbed_apply, edist_boxProd, edist_boxProd, edist_pathGraph, edist_cycleGraph,
      cycleDist_def, hmin]
    refine add_le_add le_rfl (Nat.cast_le.mpr ?_)
    dsimp [y]; omega
  · set δ := ((j₀ + Fin.ofNat n₀ x.2.val) - z.2).val
    have hδ : δ ≤ 2 := hmin ▸ hcd
    let y : V × Fin k := (z.1, ⟨x.2.val - δ, by omega⟩)
    have hy_emb : stripEmbed V j₀ y = z := by
      ext
      · rfl
      · simp only [stripEmbed_apply, y]
        have hadd : Fin.ofNat n₀ (x.2.val - δ) + Fin.ofNat n₀ δ = Fin.ofNat n₀ x.2.val := by
          ext
          simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
          rw [Nat.sub_add_cancel (by omega)]
        have hfin : Fin.ofNat n₀ δ = (j₀ + Fin.ofNat n₀ x.2.val) - z.2 := by
          ext; simp [δ]
        have hsub : j₀ + Fin.ofNat n₀ (x.2.val - δ) =
            (j₀ + Fin.ofNat n₀ x.2.val) - Fin.ofNat n₀ δ := by
          rw [← hadd, ← add_assoc, add_sub_cancel_right]
        rw [hsub, hfin, sub_sub_cancel]
    refine ⟨y, hy_emb, le_antisymm ?_ (hy_emb ▸ edist_stripEmbed_le G j₀ x y)⟩
    rw [stripEmbed_apply, edist_boxProd, edist_boxProd, edist_pathGraph, edist_cycleGraph,
      cycleDist_def, hmin]
    refine add_le_add le_rfl (Nat.cast_le.mpr ?_)
    dsimp [y]; omega

/-- Pushforward of a strip broadcast `b : V × Fin k → ℕ` along `stripEmbed V j₀`, extending by `0`
outside the window image. -/
noncomputable def stripPush (V : Type*) {k n₀ : ℕ} (j₀ : Fin n₀)
    (b : V × Fin k → ℕ) (z : V × Fin n₀) : ℕ := by
  classical
  exact if h : ∃ x : V × Fin k, stripEmbed V j₀ x = z then b h.choose else 0

lemma stripPush_def (V : Type*) {k n₀ : ℕ} (j₀ : Fin n₀) (b : V × Fin k → ℕ) (z : V × Fin n₀) :
    stripPush V j₀ b z =
      (have := Classical.propDecidable;
        if h : ∃ x : V × Fin k, stripEmbed V j₀ x = z then b h.choose else 0) := Eq.symm rfl

@[simp] lemma stripPush_stripEmbed {V : Type*} {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀)
    (b : V × Fin k → ℕ) (x : V × Fin k) :
    stripPush V j₀ b (stripEmbed V j₀ x) = b x := by
  classical
  dsimp [stripPush]
  split_ifs with h
  · exact congrArg b (stripEmbed_injective V hk j₀ h.choose_spec)
  · exact (h ⟨x, rfl⟩).elim

lemma stripPush_of_forall_ne {V : Type*} {k n₀ : ℕ} (j₀ : Fin n₀) (b : V × Fin k → ℕ)
    {z : V × Fin n₀} (hz : ∀ x : V × Fin k, stripEmbed V j₀ x ≠ z) :
    stripPush V j₀ b z = 0 := by
  classical
  dsimp [stripPush]
  split_ifs with h
  · exact (hz h.choose h.choose_spec).elim
  · rfl

lemma stripPush_isLimitedBroadcast {V : Type*} {m k n₀ : ℕ} {b : V × Fin k → ℕ}
    (hb : IsLimitedBroadcast m b) (j₀ : Fin n₀) :
    IsLimitedBroadcast m (stripPush V j₀ b) := by
  classical
  rw [isLimitedBroadcast_iff] at hb ⊢
  intro z
  rw [stripPush_def]
  split_ifs with h
  · exact hb h.choose
  · exact Nat.zero_le m

lemma stripPush_eq_zero_or_eq {V : Type*} {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀)
    {f : V × Fin n₀ → ℕ} {g : V × Fin k → ℕ}
    (hg : ∀ x, g x = 0 ∨ g x = f (stripEmbed V j₀ x)) (z : V × Fin n₀) :
    stripPush V j₀ g z = 0 ∨ stripPush V j₀ g z = f z := by
  classical
  by_cases hz : ∃ x : V × Fin k, stripEmbed V j₀ x = z
  · obtain ⟨x, rfl⟩ := hz
    rw [stripPush_stripEmbed hk]
    exact hg x
  · push Not at hz
    exact Or.inl (stripPush_of_forall_ne j₀ g hz)

/-- When `k ≤ n₀`, pushing a broadcast forward along `stripEmbed V j₀` preserves `broadcastCost`. -/
theorem broadcastCost_stripPush {V : Type*} [Fintype V] {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀)
    (b : V × Fin k → ℕ) :
    broadcastCost (stripPush V j₀ b) = broadcastCost b := by
  classical
  rw [broadcastCost_def, broadcastCost_def]
  let img : Finset (V × Fin n₀) :=
    (Finset.univ : Finset (V × Fin k)).image (stripEmbed V (k := k) j₀)
  have hzero : ∀ z ∈ Finset.univ \ img, stripPush V j₀ b z = 0 := by
    intro z hz
    simp only [img, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
      not_exists] at hz
    exact stripPush_of_forall_ne j₀ b hz
  rw [← Finset.sum_sdiff (Finset.subset_univ img), Finset.sum_eq_zero hzero, zero_add,
    Finset.sum_image (fun x _ y _ hxy ↦ stripEmbed_injective V hk j₀ hxy)]
  exact Finset.sum_congr rfl fun x _ ↦ stripPush_stripEmbed hk j₀ b x

lemma image_broadcastRange_subset_stripPush {V : Type*} (G : SimpleGraph V) {k n₀ : ℕ}
    (hk : k ≤ n₀) (j₀ : Fin n₀) (b : V × Fin k → ℕ) :
    stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange b) ⊆
      (G □ cycleGraph n₀).broadcastRange (stripPush V j₀ b) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_broadcastRange] at hy ⊢
  obtain ⟨u, hu⟩ := hy
  rw [broadcastHears_iff] at hu
  refine ⟨stripEmbed V j₀ u, ?_⟩
  rw [broadcastHears_iff, stripPush_stripEmbed hk]
  exact ⟨hu.1, (edist_stripEmbed_le G j₀ u y).trans hu.2⟩

/-- Exact broadcast-range correspondence: if `g` is `2`-limited and supported in `0`-indexed
columns `2 .. k - 3` with `k ≤ n₀`, then the broadcast range of `stripPush V j₀ g` in
`G □ cycleGraph n₀` equals `stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange g)`. -/
theorem broadcastRange_stripPush_eq_image {V : Type*} (G : SimpleGraph V) {k n₀ : ℕ}
    (hk : k ≤ n₀) (j₀ : Fin n₀) {g : V × Fin k → ℕ} (hlim : IsLimitedBroadcast 2 g)
    (hsupp : ∀ x, 0 < g x → 2 ≤ x.2.val ∧ x.2.val + 3 ≤ k) :
    (G □ cycleGraph n₀).broadcastRange (stripPush V j₀ g) =
      stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange g) := by
  refine le_antisymm ?_ (image_broadcastRange_subset_stripPush G hk j₀ g)
  intro z hz
  rw [mem_broadcastRange] at hz
  obtain ⟨uz, huz⟩ := hz
  rw [broadcastHears_iff] at huz
  by_cases hex : ∃ u : V × Fin k, stripEmbed V j₀ u = uz
  · obtain ⟨u, rfl⟩ := hex
    rw [stripPush_stripEmbed hk] at huz
    have hu_le2 : g u ≤ 2 := isLimitedBroadcast_iff.mp hlim u
    have hdist2 : (G □ cycleGraph n₀).edist (stripEmbed V j₀ u) z ≤ 2 :=
      huz.2.trans (Nat.cast_le.mpr hu_le2)
    obtain ⟨y, rfl, hedist⟩ :=
      exists_stripEmbed_eq_and_edist_eq_of_edist_le_two G hk j₀ (hsupp u huz.1) hdist2
    refine ⟨y, ?_, rfl⟩
    rw [mem_broadcastRange]
    exact ⟨u, broadcastHears_iff.mpr ⟨huz.1, hedist.trans_le huz.2⟩⟩
  · push Not at hex
    rw [stripPush_of_forall_ne j₀ g hex] at huz
    exact (Nat.lt_irrefl 0 huz.1).elim

end GridWindow

end Papers.arxiv_2110_08943
