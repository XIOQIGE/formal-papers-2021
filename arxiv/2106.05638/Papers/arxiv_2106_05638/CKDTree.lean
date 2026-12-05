module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05638.CrossSafetyForest
public import Papers.arxiv_2106_05638.SelectMedian
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic `C`-kd-Trees (`thm:C-kd-tree`, `main.tex:571-598`)

Formalizes:
- Linear-time tight `PointBox` computation (`computePointBoxM`).
- Generic `C`-kd-trees (`CKDTree`) in both 2D alternating-axis and 1D fixed-axis modes.
- Total node-size entropy bounds `ckdTree_totalPts_le` (2D) and `ckdTree1D_totalPts_le` (1D).
- Theorem `thm:C-kd-tree` (`main.tex:571-598`): constructing a median-split kd-tree with hereditary
  box stopping condition `C` (plus linear extra work per node) in `O(n (H_C(S) + 1))` comparisons.
-/

namespace Papers.arxiv_2106_05638

open Cslib

public section

/-! ### Linear-time `PointBox` computation -/

/-- Finds an index in `xs` minimizing coordinate `ax` starting from accumulator `cur`. -/
@[expose] def minAxisListM {n : ℕ} (ax : Axis) : Fin n → List (Fin n) → FreeM (CompOp n) (Fin n)
  | cur, [] => pure cur
  | cur, x :: xs => do
      let le ← cmpAxisM ax x cur
      minAxisListM ax (if le then x else cur) xs

/-- Finds an index in `xs` maximizing coordinate `ax` starting from accumulator `cur`. -/
@[expose] def maxAxisListM {n : ℕ} (ax : Axis) : Fin n → List (Fin n) → FreeM (CompOp n) (Fin n)
  | cur, [] => pure cur
  | cur, x :: xs => do
      let le ← cmpAxisM ax cur x
      maxAxisListM ax (if le then x else cur) xs

/-- Computes a tight `PointBox` for `xs` (using default `d` only when `xs = []`) in at most
`4 * xs.length` comparisons. -/
@[expose] def computePointBoxM {n : ℕ} (xs : List (Fin n)) (d : Fin n) :
    FreeM (CompOp n) (PointBox n) :=
  match xs with
  | [] => pure ⟨d, d, d, d⟩
  | a :: rest => do
      let xMin ← minAxisListM .x a rest
      let xMax ← maxAxisListM .x a rest
      let yMin ← minAxisListM .y a rest
      let yMax ← maxAxisListM .y a rest
      pure ⟨xMin, xMax, yMin, yMax⟩

private theorem minAxisListM_spec {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) :
    ∀ (cur : Fin n) (xs : List (Fin n)),
      let m := (minAxisListM ax cur xs).eval (compOracle σ)
      m ∈ cur :: xs ∧ ∀ i ∈ cur :: xs, (σ m).coord ax ≤ (σ i).coord ax := by
  intro cur xs
  induction xs generalizing cur with
  | nil =>
    simp only [minAxisListM, FreeM.eval_pure]
    exact ⟨List.mem_cons_self, fun i hi ↦ by rw [List.mem_singleton.mp hi]⟩
  | cons x rest ih =>
    simp only [minAxisListM, FreeM.eval_bind, eval_cmpAxisM]
    by_cases hle : (σ x).coord ax ≤ (σ cur).coord ax
    · simp only [decide_eq_true hle, ↓reduceIte]
      obtain ⟨hmem, hmin⟩ := ih x
      refine ⟨?_, fun i hi ↦ ?_⟩
      · rcases List.mem_cons.mp hmem with heq | hrest
        · rw [heq]; exact List.mem_cons_of_mem cur List.mem_cons_self
        · exact List.mem_cons_of_mem cur (List.mem_cons_of_mem x hrest)
      · rcases List.mem_cons.mp hi with rfl | hi'
        · exact le_trans (hmin x List.mem_cons_self) hle
        · exact hmin i hi'
    · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
      have hlt : (σ cur).coord ax ≤ (σ x).coord ax := le_of_not_ge hle
      obtain ⟨hmem, hmin⟩ := ih cur
      refine ⟨?_, fun i hi ↦ ?_⟩
      · rcases List.mem_cons.mp hmem with heq | hrest
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem cur (List.mem_cons_of_mem x hrest)
      · rcases List.mem_cons.mp hi with heq | hi'
        · rw [heq]; exact hmin cur List.mem_cons_self
        · rcases List.mem_cons.mp hi' with heq2 | hrest
          · rw [heq2]; exact le_trans (hmin cur List.mem_cons_self) hlt
          · exact hmin i (List.mem_cons_of_mem cur hrest)

private theorem maxAxisListM_spec {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) :
    ∀ (cur : Fin n) (xs : List (Fin n)),
      let m := (maxAxisListM ax cur xs).eval (compOracle σ)
      m ∈ cur :: xs ∧ ∀ i ∈ cur :: xs, (σ i).coord ax ≤ (σ m).coord ax := by
  intro cur xs
  induction xs generalizing cur with
  | nil =>
    simp only [maxAxisListM, FreeM.eval_pure]
    exact ⟨List.mem_cons_self, fun i hi ↦ by rw [List.mem_singleton.mp hi]⟩
  | cons x rest ih =>
    simp only [maxAxisListM, FreeM.eval_bind, eval_cmpAxisM]
    by_cases hle : (σ cur).coord ax ≤ (σ x).coord ax
    · simp only [decide_eq_true hle, ↓reduceIte]
      obtain ⟨hmem, hmax⟩ := ih x
      refine ⟨?_, fun i hi ↦ ?_⟩
      · rcases List.mem_cons.mp hmem with heq | hrest
        · rw [heq]; exact List.mem_cons_of_mem cur List.mem_cons_self
        · exact List.mem_cons_of_mem cur (List.mem_cons_of_mem x hrest)
      · rcases List.mem_cons.mp hi with rfl | hi'
        · exact le_trans hle (hmax x List.mem_cons_self)
        · exact hmax i hi'
    · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
      have hlt : (σ x).coord ax ≤ (σ cur).coord ax := le_of_not_ge hle
      obtain ⟨hmem, hmax⟩ := ih cur
      refine ⟨?_, fun i hi ↦ ?_⟩
      · rcases List.mem_cons.mp hmem with heq | hrest
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem cur (List.mem_cons_of_mem x hrest)
      · rcases List.mem_cons.mp hi with heq | hi'
        · rw [heq]; exact hmax cur List.mem_cons_self
        · rcases List.mem_cons.mp hi' with heq2 | hrest
          · rw [heq2]; exact le_trans hlt (hmax cur List.mem_cons_self)
          · exact hmax i (List.mem_cons_of_mem cur hrest)

private theorem minAxisListM_countQueries {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) :
    ∀ (cur : Fin n) (xs : List (Fin n)),
      (minAxisListM ax cur xs).countQueries (compOracle σ) = xs.length := by
  intro cur xs
  induction xs generalizing cur with
  | nil => simp [minAxisListM]
  | cons x rest ih =>
    simp only [minAxisListM, FreeM.countQueries_bind, countQueries_cmpAxisM, ih, List.length_cons]
    omega

private theorem maxAxisListM_countQueries {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) :
    ∀ (cur : Fin n) (xs : List (Fin n)),
      (maxAxisListM ax cur xs).countQueries (compOracle σ) = xs.length := by
  intro cur xs
  induction xs generalizing cur with
  | nil => simp [maxAxisListM]
  | cons x rest ih =>
    simp only [maxAxisListM, FreeM.countQueries_bind, countQueries_cmpAxisM, ih, List.length_cons]
    omega

/-- `computePointBoxM` returns a tight bounding box for any nonempty list `xs`. -/
theorem computePointBoxM_spec {n : ℕ} (σ : Fin n → ColoredPoint) {xs : List (Fin n)}
    (hne : xs ≠ []) (d : Fin n) :
    ((computePointBoxM xs d).eval (compOracle σ)).IsTightFor σ xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [computePointBoxM, FreeM.eval_bind, FreeM.eval_pure]
    have hx1 := minAxisListM_spec .x σ a rest
    have hx2 := maxAxisListM_spec .x σ a rest
    have hy1 := minAxisListM_spec .y σ a rest
    have hy2 := maxAxisListM_spec .y σ a rest
    exact ⟨hx1.1, hx2.1, hy1.1, hy2.1, fun i hi ↦ ⟨hx1.2 i hi, hx2.2 i hi, hy1.2 i hi, hy2.2 i hi⟩⟩

/-- `computePointBoxM` performs at most `4 * xs.length` comparisons. -/
theorem computePointBoxM_countQueries_le {n : ℕ} (σ : Fin n → ColoredPoint) (xs : List (Fin n))
    (d : Fin n) : (computePointBoxM xs d).countQueries (compOracle σ) ≤ 4 * xs.length := by
  cases xs with
  | nil => simp [computePointBoxM]
  | cons a rest =>
    simp only [computePointBoxM, FreeM.countQueries_bind, FreeM.countQueries_pure,
      minAxisListM_countQueries, maxAxisListM_countQueries, List.length_cons]
    omega

/-! ### Generic `C`-kd-tree (`thm:C-kd-tree`, `main.tex:571-598`) -/

/-- A `C`-kd-tree on `Fin n`: every node stores its point list and tight bounding box; leaves
stop once `pts.length ≤ 1` or the hereditary box property `C` holds. -/
inductive CKDTree (n : ℕ) : Type
  | leaf (pts : List (Fin n)) (bbox : PointBox n)
  | node (pts : List (Fin n)) (bbox : PointBox n) (spAx : Axis) (sp : Fin n)
      (left right : CKDTree n)

/-- Point list stored at a node of a `CKDTree`. -/
@[expose] def CKDTree.pts {n : ℕ} : CKDTree n → List (Fin n)
  | .leaf pts _ => pts
  | .node pts _ _ _ _ _ => pts

/-- Tight bounding box stored at a node of a `CKDTree`. -/
@[expose] def CKDTree.bbox {n : ℕ} : CKDTree n → PointBox n
  | .leaf _ bb => bb
  | .node _ bb _ _ _ _ => bb

/-- Sum of `|v.pts|` over all nodes `v` of a `CKDTree` (total linear per-node work). -/
@[expose] def CKDTree.totalPts {n : ℕ} : CKDTree n → ℕ
  | .leaf pts _ => pts.length
  | .node pts _ _ _ l r => pts.length + l.totalPts + r.totalPts

/-- Height of a `CKDTree` (leaves have height `0`). -/
@[expose] def CKDTree.height {n : ℕ} : CKDTree n → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ _ l r => max l.height r.height + 1

/-- Left-to-right list of leaf point lists of a `CKDTree`. -/
@[expose] def CKDTree.leaves {n : ℕ} : CKDTree n → List (List (Fin n))
  | .leaf pts _ => [pts]
  | .node _ _ _ _ l r => l.leaves ++ r.leaves

/-- Well-formedness of a `C`-kd-tree (`alt = true` for 2D alternating axes, `alt = false` for 1D
fixed axis `nextAxis`). -/
@[expose] def CKDTree.WellFormed {n : ℕ} (alt : Bool) (σ : Fin n → ColoredPoint)
    (C : Box → Prop) (cell : KDCell) (nextAxis : Axis) : CKDTree n → Prop
  | .leaf pts bb =>
      pts.Nodup ∧ pts ≠ [] ∧
      (∀ i : Fin n, i ∈ pts ↔ cell.mem (σ i)) ∧
      bb.IsTightFor σ pts ∧
      (pts.length ≤ 1 ∨ C (bb.toBox σ))
  | .node pts bb ax sp l r =>
      pts.Nodup ∧ pts ≠ [] ∧
      (∀ i : Fin n, i ∈ pts ↔ cell.mem (σ i)) ∧
      bb.IsTightFor σ pts ∧
      ax = nextAxis ∧
      ¬C (bb.toBox σ) ∧
      l.pts.length ≤ (pts.length + 1) / 2 ∧
      r.pts.length ≤ (pts.length + 1) / 2 ∧
      l.WellFormed alt σ C (cell.splitLeft ax ((σ sp).coord ax)) (if alt then ax.flip else ax) ∧
      r.WellFormed alt σ C (cell.splitRight ax ((σ sp).coord ax)) (if alt then ax.flip else ax)

theorem CKDTree.WellFormed.nodup {n : ℕ} {alt : Bool} {σ : Fin n → ColoredPoint} {C : Box → Prop}
    {cell : KDCell} {ax : Axis} {t : CKDTree n} (hwf : t.WellFormed alt σ C cell ax) :
    t.pts.Nodup := by cases t <;> exact hwf.1

theorem CKDTree.WellFormed.ne_nil {n : ℕ} {alt : Bool} {σ : Fin n → ColoredPoint} {C : Box → Prop}
    {cell : KDCell} {ax : Axis} {t : CKDTree n} (hwf : t.WellFormed alt σ C cell ax) :
    t.pts ≠ [] := by cases t <;> exact hwf.2.1

theorem CKDTree.WellFormed.mem_pts_iff {n : ℕ} {alt : Bool} {σ : Fin n → ColoredPoint}
    {C : Box → Prop} {cell : KDCell} {ax : Axis} {t : CKDTree n}
    (hwf : t.WellFormed alt σ C cell ax) (i : Fin n) : i ∈ t.pts ↔ cell.mem (σ i) := by
  cases t <;> exact hwf.2.2.1 i

theorem CKDTree.WellFormed.bbox_tight {n : ℕ} {alt : Bool} {σ : Fin n → ColoredPoint}
    {C : Box → Prop} {cell : KDCell} {ax : Axis} {t : CKDTree n}
    (hwf : t.WellFormed alt σ C cell ax) : t.bbox.IsTightFor σ t.pts := by
  cases t <;> exact hwf.2.2.2.1

private theorem ckdTree_pts_split {n : ℕ} {alt : Bool} {σ : Fin n → ColoredPoint}
    {C : Box → Prop} {cell : KDCell} {ax : Axis}
    {pts : List (Fin n)} {bb : PointBox n} {spAx : Axis} {sp : Fin n} {l r : CKDTree n}
    (hwf : (CKDTree.node pts bb spAx sp l r).WellFormed alt σ C cell ax) :
    l.pts.length + r.pts.length = pts.length := by
  classical
  have hl := hwf.2.2.2.2.2.2.2.2.1
  have hr := hwf.2.2.2.2.2.2.2.2.2
  have hdisj : Disjoint l.pts.toFinset r.pts.toFinset := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    have h1 := ((KDCell.mem_splitLeft cell spAx _ _).mp
      ((hl.mem_pts_iff i).mp (List.mem_toFinset.mp hiL))).2
    have h2 := ((KDCell.mem_splitRight cell spAx _ _).mp
      ((hr.mem_pts_iff i).mp (List.mem_toFinset.mp hiR))).2
    linarith
  have hunion : l.pts.toFinset ∪ r.pts.toFinset = pts.toFinset := by
    ext i
    simp only [Finset.mem_union, List.mem_toFinset, hl.mem_pts_iff, hr.mem_pts_iff,
      KDCell.mem_splitLeft, KDCell.mem_splitRight, hwf.2.2.1 i]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_ge ((σ i).coord spAx) ((σ sp).coord spAx) with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hge⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, List.toFinset_card_of_nodup hl.nodup, List.toFinset_card_of_nodup hr.nodup,
    List.toFinset_card_of_nodup hwf.1] at hcard
  exact hcard.symm

private theorem ckdTree_height_le_clog {n : ℕ} {alt : Bool} {σ : Fin n → ColoredPoint}
    {C : Box → Prop} :
    ∀ {cell : KDCell} {ax : Axis} {t : CKDTree n},
      t.WellFormed alt σ C cell ax → t.height ≤ Nat.clog 2 t.pts.length := by
  intro cell ax t hwf
  induction t generalizing cell ax with
  | leaf => exact Nat.zero_le _
  | node pts bb spAx sp l r ihl ihr =>
    have hl := hwf.2.2.2.2.2.2.2.2.1
    have hr := hwf.2.2.2.2.2.2.2.2.2
    have hll := hwf.2.2.2.2.2.2.1
    have hrl := hwf.2.2.2.2.2.2.2.1
    have hsplit := ckdTree_pts_split hwf
    have hlpos := List.length_pos_of_ne_nil hl.ne_nil
    have hrpos := List.length_pos_of_ne_nil hr.ne_nil
    have hlen2 : 2 ≤ pts.length := by omega
    have hhalf_clog : Nat.clog 2 ((pts.length + 1) / 2) + 1 ≤ Nat.clog 2 pts.length := by
      have hpos : 0 < Nat.clog 2 pts.length := Nat.clog_pos (by norm_num) (by omega)
      have hpow : pts.length ≤ 2 ^ Nat.clog 2 pts.length := Nat.le_pow_clog (by norm_num) _
      have hpow' : (pts.length + 1) / 2 ≤ 2 ^ (Nat.clog 2 pts.length - 1) := by
        have h2 : 2 * 2 ^ (Nat.clog 2 pts.length - 1) = 2 ^ Nat.clog 2 pts.length := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        omega
      have hle := Nat.clog_le_of_le_pow hpow'
      omega
    have h1 := le_trans (ihl hl) (Nat.clog_mono_right 2 hll)
    have h2 := le_trans (ihr hr) (Nat.clog_mono_right 2 hrl)
    simp only [CKDTree.height, CKDTree.pts]
    omega

/-! ### Level-by-level double-sum entropy bound (`thm:C-kd-tree`) -/

private def levelTotalPts {n : ℕ} : ℕ → CKDTree n → ℕ
  | 0, t => t.pts.length
  | _ + 1, .leaf _ _ => 0
  | d + 1, .node _ _ _ _ l r => levelTotalPts d l + levelTotalPts d r

private noncomputable def levelPtsIn {n : ℕ} (σ : Fin n → ColoredPoint) (A : Finset ColoredPoint) :
    ℕ → CKDTree n → ℕ
  | 0, t => by classical exact (t.pts.filter (fun i ↦ decide (σ i ∈ A))).length
  | _ + 1, .leaf _ _ => 0
  | d + 1, .node _ _ _ _ l r => levelPtsIn σ A d l + levelPtsIn σ A d r

private def boxCrossesLine {n : ℕ} (ax : Axis) (c : ℝ) (σ : Fin n → ColoredPoint)
    (bb : PointBox n) : Prop :=
  match ax with
  | .x => (σ bb.xMinIdx).x ≤ c ∧ c ≤ (σ bb.xMaxIdx).x
  | .y => (σ bb.yMinIdx).y ≤ c ∧ c ≤ (σ bb.yMaxIdx).y

private noncomputable def levelLineCross {n : ℕ} (ax0 : Axis) (c : ℝ) (σ : Fin n → ColoredPoint) :
    ℕ → CKDTree n → ℕ
  | 0, t => by classical exact if boxCrossesLine ax0 c σ t.bbox then 1 else 0
  | _ + 1, .leaf _ _ => 0
  | d + 1, .node _ _ _ _ l r => levelLineCross ax0 c σ d l + levelLineCross ax0 c σ d r

private noncomputable def levelBoxBoundaryCross {n : ℕ} (B : Box) (σ : Fin n → ColoredPoint) :
    ℕ → CKDTree n → ℕ
  | 0, .leaf _ _ => 0
  | 0, .node _ bb _ _ _ _ => by
      classical
      exact if boxCrossesLine .x B.xMin σ bb ∨ boxCrossesLine .x B.xMax σ bb ∨
          boxCrossesLine .y B.yMin σ bb ∨ boxCrossesLine .y B.yMax σ bb then 1 else 0
  | _ + 1, .leaf _ _ => 0
  | d + 1, .node _ _ _ _ l r =>
      levelBoxBoundaryCross B σ d l + levelBoxBoundaryCross B σ d r

private theorem totalPts_eq_sum_levelTotalPts {n : ℕ} (t : CKDTree n) :
    ∀ D, t.height ≤ D → t.totalPts = ∑ j ∈ Finset.range (D + 1), levelTotalPts j t := by
  induction t with
  | leaf pts bb =>
    intro D _
    rw [Finset.sum_range_succ']
    simp [CKDTree.totalPts, levelTotalPts, CKDTree.pts]
  | node pts bb spAx sp l r ihl ihr =>
    intro D hD
    cases D with
    | zero => simp [CKDTree.height] at hD
    | succ D' =>
      have hlD : l.height ≤ D' := by simp [CKDTree.height] at hD; omega
      have hrD : r.height ≤ D' := by simp [CKDTree.height] at hD; omega
      rw [Finset.sum_range_succ']
      simp only [levelTotalPts, CKDTree.pts, CKDTree.totalPts, Finset.sum_add_distrib]
      rw [← ihl D' hlD, ← ihr D' hrD]
      omega

private theorem list_length_eq_sum_partition {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S)
    {P : Finset (Finset ColoredPoint)} (hP : IsPartitionOf P S) (xs : List (Fin n)) :
    xs.length = ∑ A ∈ P, (xs.filter (fun i ↦ by classical exact decide (σ i ∈ A))).length := by
  classical
  induction xs with
  | nil => simp
  | cons x rest ihx =>
    have hmemS : σ x ∈ S := hperm.mem x
    rw [← hP.2.2, Finset.mem_biUnion] at hmemS
    obtain ⟨A0, hA0, hxA0⟩ := hmemS
    dsimp only [id] at hxA0
    have hsum1 : (∑ A ∈ P, if σ x ∈ A then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single A0]
      · simp [hxA0]
      · intro B hB hne
        have hdisj : Disjoint B A0 := hP.2.1 hB hA0 hne
        simp [Finset.disjoint_left.mp hdisj.symm hxA0]
      · intro h; exact absurd hA0 h
    simp only [List.length_cons, List.filter_cons, ihx]
    have hstep : ∀ A ∈ P,
        (if decide (σ x ∈ A) = true then x :: rest.filter (fun i ↦ decide (σ i ∈ A))
          else rest.filter (fun i ↦ decide (σ i ∈ A))).length =
        (if σ x ∈ A then 1 else 0) + (rest.filter (fun i ↦ decide (σ i ∈ A))).length := by
      intro A _
      by_cases h : σ x ∈ A
      · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hsum1]
    omega

private theorem levelTotalPts_eq_sum_partition {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S)
    {P : Finset (Finset ColoredPoint)} (hP : IsPartitionOf P S) :
    ∀ (j : ℕ) (t : CKDTree n), levelTotalPts j t = ∑ A ∈ P, levelPtsIn σ A j t := by
  intro j t
  induction t generalizing j with
  | leaf pts bb =>
    cases j with
    | zero => exact list_length_eq_sum_partition hperm hP pts
    | succ d => simp [levelTotalPts, levelPtsIn]
  | node pts bb spAx sp l r ihl ihr =>
    cases j with
    | zero => exact list_length_eq_sum_partition hperm hP pts
    | succ d =>
      simp only [levelTotalPts, levelPtsIn, ihl d, ihr d, Finset.sum_add_distrib]

private theorem levelPtsIn_le_card_cell {n : ℕ} {alt : Bool} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S) {C : Box → Prop}
    (A : Finset ColoredPoint) :
    ∀ (j : ℕ) {cell : KDCell} {ax : Axis} {t : CKDTree n},
      t.WellFormed alt σ C cell ax →
      levelPtsIn σ A j t ≤ by classical exact (A.filter (fun p ↦ cell.mem p)).card := by
  classical
  intro j
  induction j with
  | zero =>
    intro cell ax t hwf
    simp only [levelPtsIn]
    have hnd : (t.pts.filter (fun i ↦ decide (σ i ∈ A))).Nodup := hwf.nodup.filter _
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_image_of_injective _ hperm.1]
    refine Finset.card_le_card fun p hp ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    rw [List.mem_toFinset, List.mem_filter] at hi
    exact Finset.mem_filter.mpr ⟨of_decide_eq_true hi.2, (hwf.mem_pts_iff i).mp hi.1⟩
  | succ d ih =>
    intro cell ax t hwf
    cases t with
    | leaf => exact Nat.zero_le _
    | node pts bb spAx sp l r =>
      have hl := hwf.2.2.2.2.2.2.2.2.1
      have hr := hwf.2.2.2.2.2.2.2.2.2
      simp only [levelPtsIn]
      have h1 := ih hl
      have h2 := ih hr
      have hdisj : Disjoint (A.filter (fun p ↦ (cell.splitLeft spAx ((σ sp).coord spAx)).mem p))
          (A.filter (fun p ↦ (cell.splitRight spAx ((σ sp).coord spAx)).mem p)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hlt := ((KDCell.mem_splitLeft cell spAx _ _).mp (Finset.mem_filter.mp hp1).2).2
        have hge := ((KDCell.mem_splitRight cell spAx _ _).mp (Finset.mem_filter.mp hp2).2).2
        linarith
      have hsub : A.filter (fun p ↦ (cell.splitLeft spAx ((σ sp).coord spAx)).mem p) ∪
          A.filter (fun p ↦ (cell.splitRight spAx ((σ sp).coord spAx)).mem p) ⊆
          A.filter (fun p ↦ cell.mem p) := by
        intro p hp
        rcases Finset.mem_union.mp hp with hpL | hpR
        · exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hpL).1,
              ((KDCell.mem_splitLeft cell spAx _ _).mp (Finset.mem_filter.mp hpL).2).1⟩
        · exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hpR).1,
              ((KDCell.mem_splitRight cell spAx _ _).mp (Finset.mem_filter.mp hpR).2).1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      omega

private theorem levelPtsIn_le_card {n : ℕ} {alt : Bool} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S) {C : Box → Prop}
    (A : Finset ColoredPoint) (j : ℕ) {cell : KDCell} {ax : Axis} {t : CKDTree n}
    (hwf : t.WellFormed alt σ C cell ax) : levelPtsIn σ A j t ≤ A.card := by
  classical
  exact le_trans (levelPtsIn_le_card_cell hperm A j hwf) (Finset.card_filter_le _ _)

private theorem box_crosses_boundary_of_not_subbox {U B : Box} {p : ColoredPoint}
    (hpU : U.mem p) (hpB : B.mem p) (hnotSub : ¬U.Subbox B) :
    (U.xMin ≤ B.xMin ∧ B.xMin ≤ U.xMax) ∨ (U.xMin ≤ B.xMax ∧ B.xMax ≤ U.xMax) ∨
    (U.yMin ≤ B.yMin ∧ B.yMin ≤ U.yMax) ∨ (U.yMin ≤ B.yMax ∧ B.yMax ≤ U.yMax) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  apply hnotSub
  have hx1 : B.xMin ≤ U.xMin := by
    by_contra hlt; push Not at hlt; exact absurd (le_trans hpB.1 hpU.2.1) (not_le.mpr (h1 hlt.le))
  have hx2 : U.xMax ≤ B.xMax := by
    by_contra hlt; push Not at hlt; exact absurd (le_trans hpU.1 hpB.2.1) (not_le.mpr (by
      have := h2 (le_trans hpU.1 hpB.2.1); linarith))
  have hy1 : B.yMin ≤ U.yMin := by
    by_contra hlt; push Not at hlt
    exact absurd (le_trans hpB.2.2.1 hpU.2.2.2) (not_le.mpr (h3 hlt.le))
  have hy2 : U.yMax ≤ B.yMax := by
    by_contra hlt; push Not at hlt
    exact absurd (le_trans hpU.2.2.1 hpB.2.2.2) (not_le.mpr (by
      have := h4 (le_trans hpU.2.2.1 hpB.2.2.2); linarith))
  exact ⟨hx1, hx2, hy1, hy2⟩

private theorem levelPtsIn_succ_le_boundary {n : ℕ} {alt : Bool} {σ : Fin n → ColoredPoint}
    {C : Box → Prop} (hHer : ∀ B₁ B₂ : Box, B₂.Subbox B₁ → C B₁ → C B₂)
    {A : Finset ColoredPoint} {B : Box} (hAB : ∀ p ∈ A, B.mem p) (hCB : C B) :
    ∀ (d M : ℕ) {cell : KDCell} {ax : Axis} {t : CKDTree n},
      1 ≤ M → t.pts.length ≤ M → t.WellFormed alt σ C cell ax →
      levelPtsIn σ A (d + 1) t ≤ levelBoxBoundaryCross B σ d t * ((M - 1) / 2 ^ d + 1) := by
  classical
  intro d
  induction d with
  | zero =>
    intro M cell ax t hM hlen hwf
    cases t with
    | leaf => simp [levelPtsIn]
    | node pts bb spAx sp l r =>
      have hsplit := ckdTree_pts_split hwf
      have hbt : bb.IsTightFor σ pts := hwf.2.2.2.1
      have hnotC : ¬C (bb.toBox σ) := hwf.2.2.2.2.2.1
      by_cases hpos : 0 < levelPtsIn σ A 1 (.node pts bb spAx sp l r)
      · have hex : ∃ i ∈ pts, σ i ∈ A := by
          simp only [levelPtsIn] at hpos
          have hl := hwf.2.2.2.2.2.2.2.2.1
          have hr := hwf.2.2.2.2.2.2.2.2.2
          by_cases h1 : 0 < (l.pts.filter (fun i ↦ decide (σ i ∈ A))).length
          · obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos h1
            rw [List.mem_filter] at hi
            have hm := ((KDCell.mem_splitLeft cell spAx _ _).mp ((hl.mem_pts_iff i).mp hi.1)).1
            exact ⟨i, (hwf.2.2.1 i).mpr hm, of_decide_eq_true hi.2⟩
          · have h2 : 0 < (r.pts.filter (fun i ↦ decide (σ i ∈ A))).length := by omega
            obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos h2
            rw [List.mem_filter] at hi
            have hm := ((KDCell.mem_splitRight cell spAx _ _).mp ((hr.mem_pts_iff i).mp hi.1)).1
            exact ⟨i, (hwf.2.2.1 i).mpr hm, of_decide_eq_true hi.2⟩
        obtain ⟨i, hi, hiA⟩ := hex
        have hmemU : (bb.toBox σ).mem (σ i) :=
          (PointBox.mem_toBox_iff hbt (σ i)).mpr (hbt.2.2.2.2 i hi)
        have hnotSub : ¬(bb.toBox σ).Subbox B := fun hsub ↦ hnotC (hHer B _ hsub hCB)
        have hcross := box_crosses_boundary_of_not_subbox hmemU (hAB (σ i) hiA) hnotSub
        obtain ⟨hx1, hx2, hy1, hy2⟩ := PointBox.toBox_coords hbt
        rw [hx1, hx2, hy1, hy2] at hcross
        have hcross1 : levelBoxBoundaryCross B σ 0 (.node pts bb spAx sp l r) = 1 := by
          simp only [levelBoxBoundaryCross, boxCrossesLine, hcross, ↓reduceIte]
        rw [hcross1, one_mul, pow_zero, Nat.div_one]
        have hle1 : levelPtsIn σ A 1 (.node pts bb spAx sp l r) ≤ pts.length := by
          simp only [levelPtsIn]
          have h1 := List.length_filter_le (fun i ↦ decide (σ i ∈ A)) l.pts
          have h2 := List.length_filter_le (fun i ↦ decide (σ i ∈ A)) r.pts
          omega
        simp only [CKDTree.pts] at hlen
        change levelPtsIn σ A 1 (.node pts bb spAx sp l r) ≤ M - 1 + 1
        omega
      · have hz : levelPtsIn σ A 1 (.node pts bb spAx sp l r) = 0 := by omega
        rw [hz]; exact Nat.zero_le _
  | succ d ih =>
    intro M cell ax t hM hlen hwf
    cases t with
    | leaf => simp [levelPtsIn]
    | node pts bb spAx sp l r =>
      have hl := hwf.2.2.2.2.2.2.2.2.1
      have hr := hwf.2.2.2.2.2.2.2.2.2
      have hll := hwf.2.2.2.2.2.2.1
      have hrl := hwf.2.2.2.2.2.2.2.1
      simp only [CKDTree.pts] at hlen
      set M' := (M + 1) / 2
      have hM'1 : 1 ≤ M' := by omega
      have hll' : l.pts.length ≤ M' := le_trans hll (Nat.div_le_div_right (by omega))
      have hrl' : r.pts.length ≤ M' := le_trans hrl (Nat.div_le_div_right (by omega))
      have h1 := ih M' hM'1 hll' hl
      have h2 := ih M' hM'1 hrl' hr
      have hdiv : (M' - 1) / 2 ^ d = (M - 1) / 2 ^ (d + 1) := by
        have hsub : M' - 1 = (M - 1) / 2 := by omega
        rw [hsub, Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hdiv] at h1 h2
      simp only [levelPtsIn, levelBoxBoundaryCross, add_mul]
      omega

private theorem levelBoxBoundaryCross_le {n : ℕ} (B : Box) (σ : Fin n → ColoredPoint) :
    ∀ (d : ℕ) (t : CKDTree n),
      levelBoxBoundaryCross B σ d t ≤
        levelLineCross .x B.xMin σ d t + levelLineCross .x B.xMax σ d t +
        levelLineCross .y B.yMin σ d t + levelLineCross .y B.yMax σ d t := by
  classical
  intro d t
  induction t generalizing d with
  | leaf => cases d <;> simp [levelBoxBoundaryCross]
  | node pts bb spAx sp l r ihl ihr =>
    cases d with
    | zero =>
      simp only [levelBoxBoundaryCross, levelLineCross, CKDTree.bbox]
      by_cases h1 : boxCrossesLine .x B.xMin σ bb <;>
        by_cases h2 : boxCrossesLine .x B.xMax σ bb <;>
        by_cases h3 : boxCrossesLine .y B.yMin σ bb <;>
        by_cases h4 : boxCrossesLine .y B.yMax σ bb <;>
        simp [h1, h2, h3, h4]
    | succ d' =>
      simp only [levelBoxBoundaryCross, levelLineCross]
      have h1 := ihl d'
      have h2 := ihr d'
      omega

private theorem levelLineCross_le_pow {n : ℕ} (alt : Bool) (ax0 : Axis) (c : ℝ)
    (σ : Fin n → ColoredPoint) (C : Box → Prop) :
    ∀ (d : ℕ) {cell : KDCell} {ax : Axis} {t : CKDTree n},
      (alt = true ∨ ax = ax0) →
      t.WellFormed alt σ C cell ax →
      levelLineCross ax0 c σ d t ≤ if ax = ax0 then 2 ^ (d / 2) else 2 ^ ((d + 1) / 2) := by
  classical
  intro d
  induction d with
  | zero =>
    intro cell ax t _ _
    simp only [levelLineCross, Nat.zero_div, pow_zero]
    split_ifs <;> omega
  | succ d ih =>
    intro cell ax t hmode hwf
    cases t with
    | leaf => simp [levelLineCross]
    | node pts bb spAx sp l r =>
      have hsp : spAx = ax := hwf.2.2.2.2.1
      subst spAx
      have hl := hwf.2.2.2.2.2.2.2.2.1
      have hr := hwf.2.2.2.2.2.2.2.2.2
      simp only [levelLineCross]
      by_cases hax : ax = ax0
      · subst hax
        have hnotBoth : ¬boxCrossesLine ax c σ l.bbox ∨ ¬boxCrossesLine ax c σ r.bbox := by
          cases ax with
          | x =>
            have hLmax := ((KDCell.mem_splitLeft cell .x _ _).mp
              ((hl.mem_pts_iff l.bbox.xMaxIdx).mp hl.bbox_tight.2.1)).2
            have hRmin := ((KDCell.mem_splitRight cell .x _ _).mp
              ((hr.mem_pts_iff r.bbox.xMinIdx).mp hr.bbox_tight.1)).2
            rcases lt_or_ge c (σ sp).x with hlt | hge
            · right; intro h; simp only [boxCrossesLine, ColoredPoint.coord_x]
              at h hRmin; linarith
            · left; intro h; simp only [boxCrossesLine, ColoredPoint.coord_x]
              at h hLmax; linarith
          | y =>
            have hLmax := ((KDCell.mem_splitLeft cell .y _ _).mp
              ((hl.mem_pts_iff l.bbox.yMaxIdx).mp hl.bbox_tight.2.2.2.1)).2
            have hRmin := ((KDCell.mem_splitRight cell .y _ _).mp
              ((hr.mem_pts_iff r.bbox.yMinIdx).mp hr.bbox_tight.2.2.1)).2
            rcases lt_or_ge c (σ sp).y with hlt | hge
            · right; intro h; simp only [boxCrossesLine, ColoredPoint.coord_y]
              at h hRmin; linarith
            · left; intro h; simp only [boxCrossesLine, ColoredPoint.coord_y]
              at h hLmax; linarith
        have hzero_of_not : ∀ (k : ℕ) (u : CKDTree n) (uCell : KDCell) (uAx : Axis),
            u.WellFormed alt σ C uCell uAx → ¬boxCrossesLine ax c σ u.bbox →
            levelLineCross ax c σ k u = 0 := by
          intro k
          induction k with
          | zero => intro u uCell uAx _ hnot; simp [levelLineCross, hnot]
          | succ k ihk =>
            intro u uCell uAx hu hnot
            cases u with
            | leaf => rfl
            | node upts ubb uspAx usp ul ur =>
              have hul := hu.2.2.2.2.2.2.2.2.1
              have hur := hu.2.2.2.2.2.2.2.2.2
              have hsubL : ∀ i ∈ ul.pts, i ∈ upts := fun i hi ↦
                (hu.2.2.1 i).mpr ((KDCell.mem_splitLeft uCell uspAx _ _).mp
                  ((hul.mem_pts_iff i).mp hi)).1
              have hsubR : ∀ i ∈ ur.pts, i ∈ upts := fun i hi ↦
                (hu.2.2.1 i).mpr ((KDCell.mem_splitRight uCell uspAx _ _).mp
                  ((hur.mem_pts_iff i).mp hi)).1
              have hnotL : ¬boxCrossesLine ax c σ ul.bbox := fun h ↦ hnot (by
                cases ax with
                | x =>
                  exact ⟨le_trans (hu.2.2.2.1.2.2.2.2 ul.bbox.xMinIdx
                    (hsubL _ hul.bbox_tight.1)).1 h.1,
                    le_trans h.2 (hu.2.2.2.1.2.2.2.2 ul.bbox.xMaxIdx
                      (hsubL _ hul.bbox_tight.2.1)).2.1⟩
                | y =>
                  exact ⟨le_trans (hu.2.2.2.1.2.2.2.2 ul.bbox.yMinIdx
                    (hsubL _ hul.bbox_tight.2.2.1)).2.2.1 h.1,
                    le_trans h.2 (hu.2.2.2.1.2.2.2.2 ul.bbox.yMaxIdx
                      (hsubL _ hul.bbox_tight.2.2.2.1)).2.2.2⟩)
              have hnotR : ¬boxCrossesLine ax c σ ur.bbox := fun h ↦ hnot (by
                cases ax with
                | x =>
                  exact ⟨le_trans (hu.2.2.2.1.2.2.2.2 ur.bbox.xMinIdx
                    (hsubR _ hur.bbox_tight.1)).1 h.1,
                    le_trans h.2 (hu.2.2.2.1.2.2.2.2 ur.bbox.xMaxIdx
                      (hsubR _ hur.bbox_tight.2.1)).2.1⟩
                | y =>
                  exact ⟨le_trans (hu.2.2.2.1.2.2.2.2 ur.bbox.yMinIdx
                    (hsubR _ hur.bbox_tight.2.2.1)).2.2.1 h.1,
                    le_trans h.2 (hu.2.2.2.1.2.2.2.2 ur.bbox.yMaxIdx
                      (hsubR _ hur.bbox_tight.2.2.2.1)).2.2.2⟩)
              simp only [levelLineCross, ihk ul _ _ hul hnotL, ihk ur _ _ hur hnotR]
        have hch_bound : ∀ (ch : CKDTree n) (chCell : KDCell),
            ch.WellFormed alt σ C chCell (if alt then ax.flip else ax) →
            levelLineCross ax c σ d ch ≤ 2 ^ ((d + 1) / 2) := by
          intro ch chCell hch
          have hmode' : alt = true ∨ (if alt then ax.flip else ax) = ax := by
            cases alt <;> simp
          have h1 := ih hmode' hch
          split_ifs at h1 <;>
            first | exact h1 | exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
        simp only [↓reduceIte]
        rcases hnotBoth with hnL | hnR
        · rw [hzero_of_not d l _ _ hl hnL, zero_add]; exact hch_bound r _ hr
        · rw [hzero_of_not d r _ _ hr hnR, add_zero]; exact hch_bound l _ hl
      · simp only [hax, ↓reduceIte]
        cases alt with
        | true =>
          have hflip : ax.flip = ax0 := by cases ax <;> cases ax0 <;> simp_all
          simp only [↓reduceIte, hflip] at hl hr
          have h1 := ih (Or.inl rfl) hl
          have h2 := ih (Or.inl rfl) hr
          simp only [↓reduceIte] at h1 h2
          have hpow : 2 ^ (d / 2) + 2 ^ (d / 2) = 2 ^ ((d + 1 + 1) / 2) := by
            have hdiv : (d + 1 + 1) / 2 = d / 2 + 1 := by omega
            rw [hdiv, pow_succ]; omega
          omega
        | false => exact absurd hmode (by simp [hax])

private theorem ckdTree_geom_sum_half (M : ℕ) :
    ∑ m ∈ Finset.range M, ((1 / 2 : ℝ) ^ m) ≤ 2 := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ']
    have hmul : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    rw [hmul, pow_zero]
    linarith

private theorem sum_range_two_mul_div_two (f : ℕ → ℝ) (R : ℕ) :
    ∑ r ∈ Finset.range (2 * R), f (r / 2) = 2 * ∑ m ∈ Finset.range R, f m := by
  induction R with
  | zero => simp
  | succ R ih =>
    have h1 : 2 * (R + 1) = 2 * R + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hd1 : (2 * R) / 2 = R := by omega
    have hd2 : (2 * R + 1) / 2 = R := by omega
    rw [hd1, hd2]
    ring

private theorem nat_clog_two_le_logb_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      have hne : ¬(Nat.clog 2 n ≤ Nat.clog 2 n - 1) := by omega
      by_contra hge
      push Not at hge
      exact hne (Nat.clog_le_of_le_pow hge)
    have hltR : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hlt
    have hlog : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.logb 2 (n : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hltR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

private theorem ckdTree_part_sum_le {n a D : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n)
    (hD : D = Nat.clog 2 n) (f : ℕ → ℕ)
    (hle_a : ∀ j, f j ≤ a)
    (hle_cross : ∀ d < D,
      (f (d + 1) : ℝ) ≤ 4 * (2 : ℝ) ^ ((d + 1) / 2) * (((n - 1) / 2 ^ d + 1 : ℕ) : ℝ)) :
    ∑ j ∈ Finset.range (D + 1), (f j : ℝ) ≤
      (a : ℝ) * (2 * Real.logb 2 ((n : ℝ) / (a : ℝ)) + 66) := by
  have haPos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans ha1 han)
  have hna1 : (1 : ℝ) ≤ (n : ℝ) / (a : ℝ) := (one_le_div haPos).mpr (by exact_mod_cast han)
  have hlog0 : 0 ≤ Real.logb 2 ((n : ℝ) / (a : ℝ)) := Real.logb_nonneg (by norm_num) hna1
  set k0 : ℕ := Nat.ceil (Real.logb 2 ((n : ℝ) / (a : ℝ)))
  have hk0_ge : Real.logb 2 ((n : ℝ) / (a : ℝ)) ≤ (k0 : ℝ) := Nat.le_ceil _
  have hk0_lt : (k0 : ℝ) < Real.logb 2 ((n : ℝ) / (a : ℝ)) + 1 := Nat.ceil_lt_add_one hlog0
  have hn_div_k0 : (n : ℝ) / (2 : ℝ) ^ k0 ≤ (a : ℝ) := by
    have hpow : (n : ℝ) / (a : ℝ) ≤ (2 : ℝ) ^ k0 := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) / (a : ℝ))) ≤ (2 : ℝ) ^ (k0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hk0_ge
      rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hnPos haPos),
        Real.rpow_natCast] at h1
      exact h1
    rw [div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ haPos).mp hpow
    linarith
  have hstep : ∀ j ∈ Finset.range (D + 1),
      (f j : ℝ) ≤ (if j < 2 * k0 then (a : ℝ) else 0) +
        (if 2 * k0 ≤ j then 16 * (n : ℝ) / (2 : ℝ) ^ (j / 2) else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hlt : j < 2 * k0
    · simp only [hlt, ↓reduceIte, not_le.mpr hlt, add_zero]
      exact_mod_cast hle_a j
    · have hge : 2 * k0 ≤ j := le_of_not_gt hlt
      simp only [hlt, ↓reduceIte, hge, zero_add]
      cases j with
      | zero =>
        simp only [Nat.zero_div, pow_zero, div_one]
        have h1 : (f 0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle_a 0
        have h2 : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
        linarith
      | succ d =>
        have hdD : d < D := by omega
        have hpow_lt : 2 ^ d < n := by
          rw [hD] at hdD
          by_contra hge'
          push Not at hge'
          have := Nat.clog_le_of_le_pow (b := 2) hge'
          omega
        have hdiv_le : (((n - 1) / 2 ^ d + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (2 : ℝ) ^ d := by
          have h1 : ((n - 1) / 2 ^ d : ℕ) * 2 ^ d ≤ n :=
            le_trans (Nat.div_mul_le_self (n - 1) (2 ^ d)) (Nat.sub_le n 1)
          have h1R : (((n - 1) / 2 ^ d : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ d :=
            (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h1)
          have h2R : (1 : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ d :=
            (one_le_div (by positivity)).mpr (by exact_mod_cast hpow_lt.le)
          have h2eq : 2 * (n : ℝ) / (2 : ℝ) ^ d =
              (n : ℝ) / (2 : ℝ) ^ d + (n : ℝ) / (2 : ℝ) ^ d := by ring
          push_cast; linarith
        have hc := hle_cross d hdD
        have h1 : (f (d + 1) : ℝ) ≤
            4 * (2 : ℝ) ^ ((d + 1) / 2) * (2 * (n : ℝ) / (2 : ℝ) ^ d) :=
          le_trans hc (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
        have hpow_half : (2 : ℝ) ^ ((d + 1) / 2) * (2 : ℝ) ^ ((d + 1) / 2) ≤ (2 : ℝ) ^ (d + 1) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : 4 * (2 : ℝ) ^ ((d + 1) / 2) * (2 * (n : ℝ) / (2 : ℝ) ^ d) ≤
            16 * (n : ℝ) / (2 : ℝ) ^ ((d + 1) / 2) := by
          rw [le_div_iff₀ (by positivity)]
          have heq : 4 * (2 : ℝ) ^ ((d + 1) / 2) * (2 * (n : ℝ) / (2 : ℝ) ^ d) *
              (2 : ℝ) ^ ((d + 1) / 2) =
              16 * (n : ℝ) * (((2 : ℝ) ^ ((d + 1) / 2) * (2 : ℝ) ^ ((d + 1) / 2)) /
                (2 : ℝ) ^ (d + 1)) := by
            rw [pow_succ]; ring
          rw [heq]
          have hfrac : ((2 : ℝ) ^ ((d + 1) / 2) * (2 : ℝ) ^ ((d + 1) / 2)) /
              (2 : ℝ) ^ (d + 1) ≤ 1 := (div_le_one (by positivity)).mpr hpow_half
          nlinarith
        exact le_trans h1 h2
  have hsum1 : ∑ j ∈ Finset.range (D + 1), (if j < 2 * k0 then (a : ℝ) else 0) ≤
      (2 * k0 : ℝ) * (a : ℝ) := by
    calc ∑ j ∈ Finset.range (D + 1), (if j < 2 * k0 then (a : ℝ) else 0)
        ≤ ∑ j ∈ Finset.range (D + 1 + 2 * k0), (if j < 2 * k0 then (a : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ ↦ by split_ifs <;> positivity)
      _ = ∑ j ∈ Finset.range (2 * k0), (a : ℝ) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (D + 1 + 2 * k0)).filter (fun j ↦ j < 2 * k0) =
              Finset.range (2 * k0) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
      _ = (2 * k0 : ℝ) * (a : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ j ∈ Finset.range (D + 1),
      (if 2 * k0 ≤ j then 16 * (n : ℝ) / (2 : ℝ) ^ (j / 2) else 0) ≤ 64 * (a : ℝ) := by
    have hshift : ∑ j ∈ Finset.range (D + 1),
        (if 2 * k0 ≤ j then 16 * (n : ℝ) / (2 : ℝ) ^ (j / 2) else 0) ≤
        ∑ r ∈ Finset.range (2 * (D + 1)), 16 * (n : ℝ) / (2 : ℝ) ^ (k0 + r / 2) := by
      have hsub : (Finset.range (D + 1)).filter (fun j ↦ 2 * k0 ≤ j) ⊆
          (Finset.range (2 * (D + 1))).image (fun r ↦ 2 * k0 + r) := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact Finset.mem_image.mpr ⟨j - 2 * k0, Finset.mem_range.mpr (by omega), by omega⟩
      rw [← Finset.sum_filter]
      calc ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ 2 * k0 ≤ j),
              16 * (n : ℝ) / (2 : ℝ) ^ (j / 2)
          ≤ ∑ j ∈ (Finset.range (2 * (D + 1))).image (fun r ↦ 2 * k0 + r),
              16 * (n : ℝ) / (2 : ℝ) ^ (j / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        _ = ∑ r ∈ Finset.range (2 * (D + 1)),
              16 * (n : ℝ) / (2 : ℝ) ^ ((2 * k0 + r) / 2) := by
            rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
        _ = ∑ r ∈ Finset.range (2 * (D + 1)), 16 * (n : ℝ) / (2 : ℝ) ^ (k0 + r / 2) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hd : (2 * k0 + r) / 2 = k0 + r / 2 := by omega
            rw [hd]
    have hpair := sum_range_two_mul_div_two
      (fun m ↦ 16 * (n : ℝ) / (2 : ℝ) ^ (k0 + m)) (D + 1)
    have hfact : 2 * ∑ m ∈ Finset.range (D + 1), 16 * (n : ℝ) / (2 : ℝ) ^ (k0 + m) =
        32 * ((n : ℝ) / (2 : ℝ) ^ k0) * ∑ m ∈ Finset.range (D + 1), (1 / 2 : ℝ) ^ m := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_add, one_div_pow]
      ring
    have hgeom := ckdTree_geom_sum_half (D + 1)
    calc ∑ j ∈ Finset.range (D + 1),
            (if 2 * k0 ≤ j then 16 * (n : ℝ) / (2 : ℝ) ^ (j / 2) else 0)
        ≤ 32 * ((n : ℝ) / (2 : ℝ) ^ k0) * ∑ m ∈ Finset.range (D + 1), (1 / 2 : ℝ) ^ m := by
          rw [← hfact, ← hpair]; exact hshift
      _ ≤ 32 * (a : ℝ) * 2 := by
          have h1 : 32 * ((n : ℝ) / (2 : ℝ) ^ k0) ≤ 32 * (a : ℝ) := by linarith
          have h2 : 0 ≤ ∑ m ∈ Finset.range (D + 1), (1 / 2 : ℝ) ^ m :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          nlinarith
      _ = 64 * (a : ℝ) := by ring
  calc ∑ j ∈ Finset.range (D + 1), (f j : ℝ)
      ≤ ∑ j ∈ Finset.range (D + 1), ((if j < 2 * k0 then (a : ℝ) else 0) +
          (if 2 * k0 ≤ j then 16 * (n : ℝ) / (2 : ℝ) ^ (j / 2) else 0)) :=
        Finset.sum_le_sum hstep
    _ = ∑ j ∈ Finset.range (D + 1), (if j < 2 * k0 then (a : ℝ) else 0) +
          ∑ j ∈ Finset.range (D + 1),
            (if 2 * k0 ≤ j then 16 * (n : ℝ) / (2 : ℝ) ^ (j / 2) else 0) :=
        Finset.sum_add_distrib
    _ ≤ (2 * k0 : ℝ) * (a : ℝ) + 64 * (a : ℝ) := by linarith
    _ ≤ (a : ℝ) * (2 * Real.logb 2 ((n : ℝ) / (a : ℝ)) + 66) := by nlinarith

private theorem sum_entropy_mul_card {n : ℕ} (hnPos : (0 : ℝ) < (n : ℝ))
    {S : Finset ColoredPoint} (hS_card : S.card = n)
    {P : Finset (Finset ColoredPoint)} (hP : IsPartitionOf P S) :
    (n : ℝ) * (2 * (∑ A ∈ P, ((A.card : ℝ) / (n : ℝ)) *
        Real.logb 2 ((n : ℝ) / (A.card : ℝ))) + 66) =
      ∑ A ∈ P, (A.card : ℝ) * (2 * Real.logb 2 ((n : ℝ) / (A.card : ℝ)) + 66) := by
  classical
  have hcard_sum : ∑ A ∈ P, (A.card : ℝ) = (n : ℝ) := by
    have h1 : ∑ A ∈ P, A.card = S.card := by
      rw [← hP.2.2, Finset.card_biUnion hP.2.1]; rfl
    exact_mod_cast h1.trans hS_card
  have hterm : ∑ A ∈ P, (n : ℝ) * (((A.card : ℝ) / (n : ℝ)) *
      Real.logb 2 ((n : ℝ) / (A.card : ℝ))) =
      ∑ A ∈ P, (A.card : ℝ) * Real.logb 2 ((n : ℝ) / (A.card : ℝ)) := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnPos
    field_simp
  calc (n : ℝ) * (2 * (∑ A ∈ P, ((A.card : ℝ) / (n : ℝ)) *
          Real.logb 2 ((n : ℝ) / (A.card : ℝ))) + 66)
      = 2 * ((n : ℝ) * ∑ A ∈ P, ((A.card : ℝ) / (n : ℝ)) *
          Real.logb 2 ((n : ℝ) / (A.card : ℝ))) + 66 * (n : ℝ) := by ring
    _ = 2 * (∑ A ∈ P, (A.card : ℝ) * Real.logb 2 ((n : ℝ) / (A.card : ℝ))) +
          66 * ∑ A ∈ P, (A.card : ℝ) := by rw [Finset.mul_sum, hterm, hcard_sum]
    _ = ∑ A ∈ P, (A.card : ℝ) * (2 * Real.logb 2 ((n : ℝ) / (A.card : ℝ)) + 66) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ ↦ by ring

/-- Total node-size sum bound for a 2D alternating-axis `C`-kd-tree (`main.tex:585-597`):
`∑_{v ∈ T} |v.pts| ≤ n * (2 * H_C(S) + 66)`. -/
theorem ckdTree_totalPts_le {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hperm : IsPermutationOf σ S) {C : Box → Prop}
    (hHer : ∀ B₁ B₂ : Box, B₂.Subbox B₁ → C B₁ → C B₂)
    {ax : Axis} {t : CKDTree n} (hwf : t.WellFormed true σ C .univ ax) :
    (t.totalPts : ℝ) ≤ (n : ℝ) * (2 * cStructuralEntropy C S + 66) := by
  classical
  have hn_eq : t.pts.length = n := by
    have hfin : t.pts.toFinset = Finset.univ := by
      ext i; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact (hwf.mem_pts_iff i).mpr ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h),
        (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
    have := List.toFinset_card_of_nodup hwf.nodup
    rw [hfin, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hS_card : S.card = n := hperm.card_eq.symm
  have hn1 : 1 ≤ n := by have := List.length_pos_of_ne_nil hwf.ne_nil; omega
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨P, hP, hEnt⟩ := exists_isCRespectfulPartition_eq_cStructuralEntropy C S
  set D := Nat.clog 2 n
  have hD : t.height ≤ D := by simpa only [hn_eq] using ckdTree_height_le_clog hwf
  have htot : (t.totalPts : ℝ) = ∑ A ∈ P, ∑ j ∈ Finset.range (D + 1), (levelPtsIn σ A j t : ℝ) := by
    rw [totalPts_eq_sum_levelTotalPts t D hD, Nat.cast_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [levelTotalPts_eq_sum_partition hperm hP.1 j t, Nat.cast_sum]
  rw [htot, hEnt, partitionEntropy_eq_sum, hS_card, sum_entropy_mul_card hnPos hS_card hP.1]
  refine Finset.sum_le_sum fun A hA ↦ ?_
  have hA_sub : A ⊆ S := fun p hp ↦ by
    rw [← hP.1.2.2]; exact Finset.mem_biUnion.mpr ⟨A, hA, hp⟩
  have ha1 : 1 ≤ A.card := (hP.1.1 A hA).card_pos
  have han : A.card ≤ n := hS_card ▸ Finset.card_le_card hA_sub
  rcases hP.2 A hA with hcard1 | ⟨B, hAB, hCB⟩
  · have hsum_s : ∑ j ∈ Finset.range (D + 1), (levelPtsIn σ A j t : ℝ) ≤ (D : ℝ) + 1 := by
      calc ∑ j ∈ Finset.range (D + 1), (levelPtsIn σ A j t : ℝ)
          ≤ ∑ _j ∈ Finset.range (D + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have := levelPtsIn_le_card hperm A j hwf; rw [hcard1] at this; exact_mod_cast this
        _ = (D : ℝ) + 1 := by simp [Finset.sum_const]
    have hclog := nat_clog_two_le_logb_add_one hn1
    have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
    rw [hcard1]; simp only [Nat.cast_one, div_one, one_mul]
    linarith
  · refine ckdTree_part_sum_le ha1 han rfl (fun j ↦ levelPtsIn σ A j t)
      (fun j ↦ levelPtsIn_le_card hperm A j hwf) (fun d _ ↦ ?_)
    have h1 := levelPtsIn_succ_le_boundary hHer hAB hCB d n hn1 hn_eq.le hwf
    have h2 := levelBoxBoundaryCross_le B σ d t
    have hx1 := levelLineCross_le_pow true .x B.xMin σ C d (Or.inl rfl) hwf
    have hx2 := levelLineCross_le_pow true .x B.xMax σ C d (Or.inl rfl) hwf
    have hy1 := levelLineCross_le_pow true .y B.yMin σ C d (Or.inl rfl) hwf
    have hy2 := levelLineCross_le_pow true .y B.yMax σ C d (Or.inl rfl) hwf
    have hpow_le : ∀ (u : ℕ), (if ax = .x then 2 ^ (d / 2) else 2 ^ ((d + 1) / 2)) ≤
        2 ^ ((d + 1) / 2) := fun _ ↦ by
      split_ifs
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · exact le_rfl
    have hpow_le_y : (if ax = .y then 2 ^ (d / 2) else 2 ^ ((d + 1) / 2)) ≤ 2 ^ ((d + 1) / 2) := by
      split_ifs
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · exact le_rfl
    have hbc : levelBoxBoundaryCross B σ d t ≤ 4 * 2 ^ ((d + 1) / 2) := by
      have := hpow_le 0; omega
    have hmul := le_trans h1 (Nat.mul_le_mul_right _ hbc)
    exact_mod_cast hmul

/-! ### 1D fixed-axis total node-size bound (`main.tex:600`) -/

private noncomputable def levelAxisBoundaryCross {n : ℕ} (ax : Axis) (B : Box)
    (σ : Fin n → ColoredPoint) : ℕ → CKDTree n → ℕ
  | 0, .leaf _ _ => 0
  | 0, .node _ bb _ _ _ _ => by
      classical
      exact match ax with
        | .x => if boxCrossesLine .x B.xMin σ bb ∨ boxCrossesLine .x B.xMax σ bb then 1 else 0
        | .y => if boxCrossesLine .y B.yMin σ bb ∨ boxCrossesLine .y B.yMax σ bb then 1 else 0
  | _ + 1, .leaf _ _ => 0
  | d + 1, .node _ _ _ _ l r =>
      levelAxisBoundaryCross ax B σ d l + levelAxisBoundaryCross ax B σ d r

private theorem levelPtsIn_succ_le_axisBoundary {n : ℕ} (ax0 : Axis) {σ : Fin n → ColoredPoint}
    {C : Box → Prop}
    (hHer1D : ∀ B₁ B₂ : Box,
      (match ax0 with
        | .x => B₁.xMin ≤ B₂.xMin ∧ B₂.xMax ≤ B₁.xMax
        | .y => B₁.yMin ≤ B₂.yMin ∧ B₂.yMax ≤ B₁.yMax) → C B₁ → C B₂)
    {A : Finset ColoredPoint} {B : Box} (hAB : ∀ p ∈ A, B.mem p) (hCB : C B) :
    ∀ (d M : ℕ) {cell : KDCell} {t : CKDTree n},
      1 ≤ M → t.pts.length ≤ M → t.WellFormed false σ C cell ax0 →
      levelPtsIn σ A (d + 1) t ≤ levelAxisBoundaryCross ax0 B σ d t * ((M - 1) / 2 ^ d + 1) := by
  classical
  intro d
  induction d with
  | zero =>
    intro M cell t hM hlen hwf
    cases t with
    | leaf => simp [levelPtsIn]
    | node pts bb spAx sp l r =>
      have hsplit := ckdTree_pts_split hwf
      have hbt : bb.IsTightFor σ pts := hwf.2.2.2.1
      have hnotC : ¬C (bb.toBox σ) := hwf.2.2.2.2.2.1
      by_cases hpos : 0 < levelPtsIn σ A 1 (.node pts bb spAx sp l r)
      · have hex : ∃ i ∈ pts, σ i ∈ A := by
          simp only [levelPtsIn] at hpos
          have hl := hwf.2.2.2.2.2.2.2.2.1
          have hr := hwf.2.2.2.2.2.2.2.2.2
          by_cases h1 : 0 < (l.pts.filter (fun i ↦ decide (σ i ∈ A))).length
          · obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos h1
            rw [List.mem_filter] at hi
            have hm := ((KDCell.mem_splitLeft cell spAx _ _).mp ((hl.mem_pts_iff i).mp hi.1)).1
            exact ⟨i, (hwf.2.2.1 i).mpr hm, of_decide_eq_true hi.2⟩
          · have h2 : 0 < (r.pts.filter (fun i ↦ decide (σ i ∈ A))).length := by omega
            obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos h2
            rw [List.mem_filter] at hi
            have hm := ((KDCell.mem_splitRight cell spAx _ _).mp ((hr.mem_pts_iff i).mp hi.1)).1
            exact ⟨i, (hwf.2.2.1 i).mpr hm, of_decide_eq_true hi.2⟩
        obtain ⟨i, hi, hiA⟩ := hex
        have hmemU : (bb.toBox σ).mem (σ i) :=
          (PointBox.mem_toBox_iff hbt (σ i)).mpr (hbt.2.2.2.2 i hi)
        have hmemB := hAB (σ i) hiA
        obtain ⟨hx1, hx2, hy1, hy2⟩ := PointBox.toBox_coords hbt
        have hcross1 : levelAxisBoundaryCross ax0 B σ 0 (.node pts bb spAx sp l r) = 1 := by
          cases ax0 with
          | x =>
            have hnotSub : ¬(B.xMin ≤ (bb.toBox σ).xMin ∧ (bb.toBox σ).xMax ≤ B.xMax) :=
              fun hs ↦ hnotC (hHer1D B _ hs hCB)
            have hcr : boxCrossesLine .x B.xMin σ bb ∨ boxCrossesLine .x B.xMax σ bb := by
              by_contra hc
              simp only [boxCrossesLine] at hc
              push Not at hc
              apply hnotSub; constructor
              · by_contra hlt; push Not at hlt
                have := hc.1 (by linarith [hx1])
                linarith [hmemB.1, hmemU.2.1, hx2]
              · by_contra hlt; push Not at hlt
                have := hc.2 (by linarith [hmemU.1, hmemB.2.1, hx1])
                linarith [hx2]
            simp only [levelAxisBoundaryCross, hcr, ↓reduceIte]
          | y =>
            have hnotSub : ¬(B.yMin ≤ (bb.toBox σ).yMin ∧ (bb.toBox σ).yMax ≤ B.yMax) :=
              fun hs ↦ hnotC (hHer1D B _ hs hCB)
            have hcr : boxCrossesLine .y B.yMin σ bb ∨ boxCrossesLine .y B.yMax σ bb := by
              by_contra hc
              simp only [boxCrossesLine] at hc
              push Not at hc
              apply hnotSub; constructor
              · by_contra hlt; push Not at hlt
                have := hc.1 (by linarith [hy1])
                linarith [hmemB.2.2.1, hmemU.2.2.2, hy2]
              · by_contra hlt; push Not at hlt
                have := hc.2 (by linarith [hmemU.2.2.1, hmemB.2.2.2, hy1])
                linarith [hy2]
            simp only [levelAxisBoundaryCross, hcr, ↓reduceIte]
        rw [hcross1, one_mul, pow_zero, Nat.div_one]
        have hle1 : levelPtsIn σ A 1 (.node pts bb spAx sp l r) ≤ pts.length := by
          simp only [levelPtsIn]
          have h1 := List.length_filter_le (fun i ↦ decide (σ i ∈ A)) l.pts
          have h2 := List.length_filter_le (fun i ↦ decide (σ i ∈ A)) r.pts
          omega
        simp only [CKDTree.pts] at hlen
        change levelPtsIn σ A 1 (.node pts bb spAx sp l r) ≤ M - 1 + 1
        omega
      · have hz : levelPtsIn σ A 1 (.node pts bb spAx sp l r) = 0 := by omega
        rw [hz]; exact Nat.zero_le _
  | succ d ih =>
    intro M cell t hM hlen hwf
    cases t with
    | leaf => simp [levelPtsIn]
    | node pts bb spAx sp l r =>
      have hsp : spAx = ax0 := hwf.2.2.2.2.1
      subst spAx
      have hl := hwf.2.2.2.2.2.2.2.2.1
      have hr := hwf.2.2.2.2.2.2.2.2.2
      simp only [Bool.false_eq_true, ↓reduceIte] at hl hr
      have hll := hwf.2.2.2.2.2.2.1
      have hrl := hwf.2.2.2.2.2.2.2.1
      simp only [CKDTree.pts] at hlen
      set M' := (M + 1) / 2
      have hM'1 : 1 ≤ M' := by omega
      have h1 := ih M' hM'1 (le_trans hll (Nat.div_le_div_right (by omega))) hl
      have h2 := ih M' hM'1 (le_trans hrl (Nat.div_le_div_right (by omega))) hr
      have hdiv : (M' - 1) / 2 ^ d = (M - 1) / 2 ^ (d + 1) := by
        have hsub : M' - 1 = (M - 1) / 2 := by omega
        rw [hsub, Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hdiv] at h1 h2
      simp only [levelPtsIn, levelAxisBoundaryCross, add_mul]
      omega

private theorem levelAxisBoundaryCross_le {n : ℕ} (ax0 : Axis) (B : Box)
    (σ : Fin n → ColoredPoint) :
    ∀ (d : ℕ) (t : CKDTree n),
      levelAxisBoundaryCross ax0 B σ d t ≤
        match ax0 with
        | .x => levelLineCross .x B.xMin σ d t + levelLineCross .x B.xMax σ d t
        | .y => levelLineCross .y B.yMin σ d t + levelLineCross .y B.yMax σ d t := by
  classical
  intro d t
  induction t generalizing d with
  | leaf => cases d <;> cases ax0 <;> simp [levelAxisBoundaryCross]
  | node pts bb spAx sp l r ihl ihr =>
    cases d with
    | zero =>
      cases ax0 with
      | x =>
        simp only [levelAxisBoundaryCross, levelLineCross, CKDTree.bbox]
        by_cases h1 : boxCrossesLine .x B.xMin σ bb <;>
          by_cases h2 : boxCrossesLine .x B.xMax σ bb <;>
          simp [h1, h2]
      | y =>
        simp only [levelAxisBoundaryCross, levelLineCross, CKDTree.bbox]
        by_cases h1 : boxCrossesLine .y B.yMin σ bb <;>
          by_cases h2 : boxCrossesLine .y B.yMax σ bb <;>
          simp [h1, h2]
    | succ d' =>
      have h1 := ihl d'
      have h2 := ihr d'
      cases ax0 <;> simp only [levelAxisBoundaryCross, levelLineCross] at h1 h2 ⊢ <;> omega

/-- Total node-size sum bound for a 1D fixed-axis `C`-kd-tree (`main.tex:600,617`). -/
theorem ckdTree1D_totalPts_le {n : ℕ} (ax0 : Axis) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S) {C : Box → Prop}
    (hHer1D : ∀ B₁ B₂ : Box,
      (match ax0 with
        | .x => B₁.xMin ≤ B₂.xMin ∧ B₂.xMax ≤ B₁.xMax
        | .y => B₁.yMin ≤ B₂.yMin ∧ B₂.yMax ≤ B₁.yMax) → C B₁ → C B₂)
    {t : CKDTree n} (hwf : t.WellFormed false σ C .univ ax0) :
    (t.totalPts : ℝ) ≤ (n : ℝ) * (2 * cStructuralEntropy C S + 66) := by
  classical
  have hn_eq : t.pts.length = n := by
    have hfin : t.pts.toFinset = Finset.univ := by
      ext i; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact (hwf.mem_pts_iff i).mpr ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h),
        (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
    have := List.toFinset_card_of_nodup hwf.nodup
    rw [hfin, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hS_card : S.card = n := hperm.card_eq.symm
  have hn1 : 1 ≤ n := by have := List.length_pos_of_ne_nil hwf.ne_nil; omega
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨P, hP, hEnt⟩ := exists_isCRespectfulPartition_eq_cStructuralEntropy C S
  set D := Nat.clog 2 n
  have hD : t.height ≤ D := by simpa only [hn_eq] using ckdTree_height_le_clog hwf
  have htot : (t.totalPts : ℝ) = ∑ A ∈ P, ∑ j ∈ Finset.range (D + 1), (levelPtsIn σ A j t : ℝ) := by
    rw [totalPts_eq_sum_levelTotalPts t D hD, Nat.cast_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [levelTotalPts_eq_sum_partition hperm hP.1 j t, Nat.cast_sum]
  rw [htot, hEnt, partitionEntropy_eq_sum, hS_card, sum_entropy_mul_card hnPos hS_card hP.1]
  refine Finset.sum_le_sum fun A hA ↦ ?_
  have hA_sub : A ⊆ S := fun p hp ↦ by
    rw [← hP.1.2.2]; exact Finset.mem_biUnion.mpr ⟨A, hA, hp⟩
  have ha1 : 1 ≤ A.card := (hP.1.1 A hA).card_pos
  have han : A.card ≤ n := hS_card ▸ Finset.card_le_card hA_sub
  rcases hP.2 A hA with hcard1 | ⟨B, hAB, hCB⟩
  · have hsum_s : ∑ j ∈ Finset.range (D + 1), (levelPtsIn σ A j t : ℝ) ≤ (D : ℝ) + 1 := by
      calc ∑ j ∈ Finset.range (D + 1), (levelPtsIn σ A j t : ℝ)
          ≤ ∑ _j ∈ Finset.range (D + 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have := levelPtsIn_le_card hperm A j hwf; rw [hcard1] at this; exact_mod_cast this
        _ = (D : ℝ) + 1 := by simp [Finset.sum_const]
    have hclog := nat_clog_two_le_logb_add_one hn1
    have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
    rw [hcard1]; simp only [Nat.cast_one, div_one, one_mul]
    linarith
  · refine ckdTree_part_sum_le ha1 han rfl (fun j ↦ levelPtsIn σ A j t)
      (fun j ↦ levelPtsIn_le_card hperm A j hwf) (fun d _ ↦ ?_)
    have h1 := levelPtsIn_succ_le_axisBoundary ax0 hHer1D hAB hCB d n hn1 hn_eq.le hwf
    have h2 := levelAxisBoundaryCross_le ax0 B σ d t
    have hbc : levelAxisBoundaryCross ax0 B σ d t ≤ 4 * 2 ^ ((d + 1) / 2) := by
      cases ax0 with
      | x =>
        dsimp only at h2
        have hx1 := levelLineCross_le_pow false .x B.xMin σ C d (Or.inr rfl) hwf
        have hx2 := levelLineCross_le_pow false .x B.xMax σ C d (Or.inr rfl) hwf
        simp only [↓reduceIte] at hx1 hx2
        have hmono : 2 ^ (d / 2) ≤ 2 ^ ((d + 1) / 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      | y =>
        dsimp only at h2
        have hy1 := levelLineCross_le_pow false .y B.yMin σ C d (Or.inr rfl) hwf
        have hy2 := levelLineCross_le_pow false .y B.yMax σ C d (Or.inr rfl) hwf
        simp only [↓reduceIte] at hy1 hy2
        have hmono : 2 ^ (d / 2) ≤ 2 ^ ((d + 1) / 2) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    have hmul := le_trans h1 (Nat.mul_le_mul_right _ hbc)
    exact_mod_cast hmul

/-! ### `buildCKDTreeM` and Theorem `thm:C-kd-tree` (`main.tex:571-598`) -/

/-- Recursive comparison-based builder for a `C`-kd-tree (`alt = true` for 2D alternating axes,
`alt = false` for 1D fixed axis), running stopping test `testC` and optional per-node extra work
`extraWork` at every node. -/
@[expose] def buildCKDTreeM {n : ℕ} (alt : Bool) (testC : List (Fin n) → FreeM (CompOp n) Bool)
    (extraWork : List (Fin n) → FreeM (CompOp n) PUnit) (d : Fin n) :
    ℕ → Axis → List (Fin n) → FreeM (CompOp n) (CKDTree n)
  | 0, _, xs => do
      let bb ← computePointBoxM xs d
      let _ ← extraWork xs
      pure (.leaf xs bb)
  | fuel + 1, ax, xs => do
      let bb ← computePointBoxM xs d
      let _ ← extraWork xs
      if xs.length ≤ 1 then
        pure (.leaf xs bb)
      else
        let stop ← testC xs
        if stop then
          pure (.leaf xs bb)
        else
          let (sp, lPts, rPts) ← partitionMedianM ax xs d
          let nextAx := if alt then ax.flip else ax
          let l ← buildCKDTreeM alt testC extraWork d fuel nextAx lPts
          let r ← buildCKDTreeM alt testC extraWork d fuel nextAx rPts
          pure (.node xs bb ax sp l r)

/-- Well-formedness specification of `buildCKDTreeM`. -/
theorem buildCKDTreeM_spec {n : ℕ} (alt : Bool) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {C : Box → Prop} {testC : List (Fin n) → FreeM (CompOp n) Bool}
    {extraWork : List (Fin n) → FreeM (CompOp n) PUnit} (d : Fin n)
    (htestC : ∀ (cell : KDCell) (xs : List (Fin n)) (bb : PointBox n),
      xs.Nodup → xs ≠ [] → (∀ i : Fin n, i ∈ xs ↔ cell.mem (σ i)) →
      bb.IsTightFor σ xs →
      ((testC xs).eval (compOracle σ) = true ↔ C (bb.toBox σ))) :
    ∀ (fuel : ℕ) (ax : Axis) (cell : KDCell) (xs : List (Fin n)),
      xs.Nodup → xs ≠ [] → xs.length ≤ fuel + 1 →
      (∀ i : Fin n, i ∈ xs ↔ cell.mem (σ i)) →
      ((buildCKDTreeM alt testC extraWork d fuel ax xs).eval (compOracle σ)).WellFormed
        alt σ C cell ax := by
  intro fuel
  induction fuel with
  | zero =>
    intro ax cell xs hnd hne hlen hmem
    simp only [buildCKDTreeM, FreeM.eval_bind, FreeM.eval_pure, CKDTree.WellFormed]
    exact ⟨hnd, hne, hmem, computePointBoxM_spec σ hne d, Or.inl (by omega)⟩
  | succ fuel ih =>
    intro ax cell xs hnd hne hlen hmem
    simp only [buildCKDTreeM, FreeM.eval_bind]
    have hbt := computePointBoxM_spec σ hne d
    by_cases hle1 : xs.length ≤ 1
    · simp only [hle1, ↓reduceIte, FreeM.eval_pure, CKDTree.WellFormed]
      exact ⟨hnd, hne, hmem, hbt, Or.inl trivial⟩
    · simp only [hle1, ↓reduceIte, FreeM.eval_bind]
      have hlen2 : 2 ≤ xs.length := by omega
      cases hstop : (testC xs).eval (compOracle σ) with
      | true =>
        simp only [↓reduceIte, FreeM.eval_pure, CKDTree.WellFormed]
        exact ⟨hnd, hne, hmem, hbt, Or.inr ((htestC cell xs _ hnd hne hmem hbt).mp hstop)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
        have hnotC : ¬C (((computePointBoxM xs d).eval (compOracle σ)).toBox σ) := fun hC ↦
          Bool.false_ne_true (hstop.symm.trans ((htestC cell xs _ hnd hne hmem hbt).mpr hC))
        have hpm := partitionMedianM_spec ax hgp hperm hne hnd d
        set res := (partitionMedianM ax xs d).eval (compOracle σ)
        have hnd_app : (res.2.1 ++ res.2.2).Nodup := hpm.2.1.nodup_iff.mpr hnd
        have hndL : res.2.1.Nodup := (List.nodup_append.mp hnd_app).1
        have hndR : res.2.2.Nodup := (List.nodup_append.mp hnd_app).2.1
        have hneL : res.2.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hneR : res.2.2 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hmemL : ∀ i : Fin n, i ∈ res.2.1 ↔
            (cell.splitLeft ax ((σ res.1).coord ax)).mem (σ i) := fun i ↦ by
          rw [KDCell.mem_splitLeft, ← hmem i]
          constructor
          · intro hi
            exact ⟨hpm.2.1.subset (List.mem_append_left _ hi), hpm.2.2.2.2.1 i hi⟩
          · rintro ⟨hi, hlt⟩
            rcases List.mem_append.mp (hpm.2.1.symm.subset hi) with hiL | hiR
            · exact hiL
            · exact absurd (hpm.2.2.2.2.2.1 i hiR) (not_le.mpr hlt)
        have hmemR : ∀ i : Fin n, i ∈ res.2.2 ↔
            (cell.splitRight ax ((σ res.1).coord ax)).mem (σ i) := fun i ↦ by
          rw [KDCell.mem_splitRight, ← hmem i]
          constructor
          · intro hi
            exact ⟨hpm.2.1.subset (List.mem_append_right _ hi), hpm.2.2.2.2.2.1 i hi⟩
          · rintro ⟨hi, hge⟩
            rcases List.mem_append.mp (hpm.2.1.symm.subset hi) with hiL | hiR
            · exact absurd (hpm.2.2.2.2.1 i hiL) (not_lt.mpr hge)
            · exact hiR
        have hlWF := ih (if alt then ax.flip else ax) _ res.2.1 hndL hneL (by omega) hmemL
        have hrWF := ih (if alt then ax.flip else ax) _ res.2.2 hndR hneR (by omega) hmemR
        have hpts_eq : ∀ (xs' : List (Fin n)) (ax' : Axis),
            ((buildCKDTreeM alt testC extraWork d fuel ax' xs').eval (compOracle σ)).pts = xs' := by
          intro xs' ax'
          cases fuel with
          | zero => simp [buildCKDTreeM, CKDTree.pts]
          | succ f' =>
            simp only [buildCKDTreeM, FreeM.eval_bind]
            by_cases h1 : xs'.length ≤ 1
            · simp [h1, CKDTree.pts]
            · simp only [h1, ↓reduceIte, FreeM.eval_bind]
              cases (testC xs').eval (compOracle σ) <;> simp [CKDTree.pts]
        have hlPts := hpts_eq res.2.1 (if alt then ax.flip else ax)
        have hrPts := hpts_eq res.2.2 (if alt then ax.flip else ax)
        refine ⟨hnd, hne, hmem, hbt, rfl, hnotC, ?_, ?_, hlWF, hrWF⟩
        · rw [hlPts]; omega
        · rw [hrPts]; omega

/-- Query complexity of `buildCKDTreeM` is bounded linearly by `totalPts` of the built tree. -/
theorem buildCKDTreeM_countQueries_le {n : ℕ} (alt : Bool) (σ : Fin n → ColoredPoint)
    {testC : List (Fin n) → FreeM (CompOp n) Bool}
    {extraWork : List (Fin n) → FreeM (CompOp n) PUnit} (cTest cExtra : ℕ)
    (htestQ : ∀ xs, (testC xs).countQueries (compOracle σ) ≤ cTest * xs.length)
    (hextraQ : ∀ xs, (extraWork xs).countQueries (compOracle σ) ≤ cExtra * xs.length)
    (d : Fin n) :
    ∀ (fuel : ℕ) (ax : Axis) (xs : List (Fin n)),
      (buildCKDTreeM alt testC extraWork d fuel ax xs).countQueries (compOracle σ) ≤
        (126 + cTest + cExtra) *
          ((buildCKDTreeM alt testC extraWork d fuel ax xs).eval (compOracle σ)).totalPts := by
  intro fuel
  induction fuel with
  | zero =>
    intro ax xs
    simp only [buildCKDTreeM, FreeM.countQueries_bind, FreeM.countQueries_pure,
      FreeM.eval_bind, FreeM.eval_pure, CKDTree.totalPts, add_zero]
    have h1 := computePointBoxM_countQueries_le σ xs d
    have h2 := hextraQ xs
    have hmul : (4 + cExtra) * xs.length ≤ (126 + cTest + cExtra) * xs.length :=
      Nat.mul_le_mul_right xs.length (by omega)
    have hadd : (4 + cExtra) * xs.length = 4 * xs.length + cExtra * xs.length := by ring
    omega
  | succ fuel ih =>
    intro ax xs
    simp only [buildCKDTreeM, FreeM.countQueries_bind, FreeM.eval_bind]
    have h1 := computePointBoxM_countQueries_le σ xs d
    have h2 := hextraQ xs
    by_cases hle1 : xs.length ≤ 1
    · simp only [hle1, ↓reduceIte, FreeM.countQueries_pure, FreeM.eval_pure, CKDTree.totalPts,
        add_zero]
      have hmul : (4 + cExtra) * xs.length ≤ (126 + cTest + cExtra) * xs.length :=
        Nat.mul_le_mul_right xs.length (by omega)
      have hadd : (4 + cExtra) * xs.length = 4 * xs.length + cExtra * xs.length := by ring
      omega
    · simp only [hle1, ↓reduceIte, FreeM.countQueries_bind, FreeM.eval_bind]
      have h3 := htestQ xs
      cases hstop : (testC xs).eval (compOracle σ) with
      | true =>
        simp only [↓reduceIte, FreeM.countQueries_pure, FreeM.eval_pure, CKDTree.totalPts, add_zero]
        have hmul : (4 + cTest + cExtra) * xs.length ≤ (126 + cTest + cExtra) * xs.length :=
          Nat.mul_le_mul_right xs.length (by omega)
        have hadd : (4 + cTest + cExtra) * xs.length =
            4 * xs.length + cTest * xs.length + cExtra * xs.length := by ring
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_bind, FreeM.countQueries_pure,
          FreeM.eval_bind, FreeM.eval_pure, CKDTree.totalPts, add_zero]
        have h4 := partitionMedianM_countQueries_le ax σ xs d
        have h5 := ih (if alt then ax.flip else ax)
          ((partitionMedianM ax xs d).eval (compOracle σ)).2.1
        have h6 := ih (if alt then ax.flip else ax)
          ((partitionMedianM ax xs d).eval (compOracle σ)).2.2
        have hstep : ∀ (q1 q2 q3 q4 q5 q6 t1 t2 : ℕ),
            q1 ≤ 4 * xs.length → q2 ≤ cExtra * xs.length → q3 ≤ cTest * xs.length →
            q4 ≤ 122 * xs.length → q5 ≤ (126 + cTest + cExtra) * t1 →
            q6 ≤ (126 + cTest + cExtra) * t2 →
            q1 + (q2 + (q3 + (q4 + (q5 + q6)))) ≤
              (126 + cTest + cExtra) * (xs.length + t1 + t2) := by
          intro q1 q2 q3 q4 q5 q6 t1 t2 hq1 hq2 hq3 hq4 hq5 hq6
          have heq : (126 + cTest + cExtra) * (xs.length + t1 + t2) =
              (4 * xs.length + cExtra * xs.length + cTest * xs.length + 122 * xs.length) +
              (126 + cTest + cExtra) * t1 + (126 + cTest + cExtra) * t2 := by ring
          omega
        exact hstep _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6

/-- **Theorem `thm:C-kd-tree`** (`main.tex:571-598`): For any hereditary box property `C` testable
in `O(|S ∩ B|)` comparisons and any linear per-node extra work, a well-formed 2D `C`-kd-tree on `S`
is constructed in `O(n (H_C(S) + 1))` comparisons. -/
theorem theorem_c_kd_tree {n : ℕ} (hn : 0 < n) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {C : Box → Prop} (hHer : ∀ B₁ B₂ : Box, B₂.Subbox B₁ → C B₁ → C B₂)
    {testC : List (Fin n) → FreeM (CompOp n) Bool}
    {extraWork : List (Fin n) → FreeM (CompOp n) PUnit} (cTest cExtra : ℕ)
    (htestC : ∀ (cell : KDCell) (xs : List (Fin n)) (bb : PointBox n),
      xs.Nodup → xs ≠ [] → (∀ i : Fin n, i ∈ xs ↔ cell.mem (σ i)) →
      bb.IsTightFor σ xs →
      ((testC xs).eval (compOracle σ) = true ↔ C (bb.toBox σ)))
    (htestQ : ∀ xs, (testC xs).countQueries (compOracle σ) ≤ cTest * xs.length)
    (hextraQ : ∀ xs, (extraWork xs).countQueries (compOracle σ) ≤ cExtra * xs.length) :
    let prog := buildCKDTreeM true testC extraWork ⟨0, hn⟩ n .x (List.finRange n)
    (prog.eval (compOracle σ)).WellFormed true σ C .univ .x ∧
    (prog.countQueries (compOracle σ) : ℝ) ≤
      ((126 + cTest + cExtra : ℕ) : ℝ) * ((n : ℝ) * (2 * cStructuralEntropy C S + 66)) := by
  have hne : List.finRange n ≠ [] := List.ne_nil_of_length_pos (by simp [hn])
  have hmem : ∀ i : Fin n, i ∈ List.finRange n ↔ KDCell.univ.mem (σ i) := fun i ↦ by
    simp [KDCell.mem_iff]
  have hwf := buildCKDTreeM_spec true hgp hperm (extraWork := extraWork) ⟨0, hn⟩ htestC n .x .univ
    (List.finRange n) (List.nodup_finRange n) hne (by simp) hmem
  have hq := buildCKDTreeM_countQueries_le true σ cTest cExtra htestQ hextraQ ⟨0, hn⟩
    n .x (List.finRange n)
  have htot := ckdTree_totalPts_le hperm hHer hwf
  refine ⟨hwf, ?_⟩
  have hqR : ((buildCKDTreeM true testC extraWork ⟨0, hn⟩ n .x (List.finRange n)).countQueries
      (compOracle σ) : ℝ) ≤
      ((126 + cTest + cExtra : ℕ) : ℝ) *
        (((buildCKDTreeM true testC extraWork ⟨0, hn⟩ n .x (List.finRange n)).eval
          (compOracle σ)).totalPts : ℝ) := by
    exact_mod_cast hq
  exact le_trans hqR (mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _))

@[simp] theorem CKDTree.pts_leaf {n : ℕ} (pts : List (Fin n)) (bb : PointBox n) :
    (CKDTree.leaf pts bb).pts = pts := rfl
@[simp] theorem CKDTree.pts_node {n : ℕ} (pts : List (Fin n)) (bb : PointBox n) (ax : Axis)
    (sp : Fin n) (l r : CKDTree n) : (CKDTree.node pts bb ax sp l r).pts = pts := rfl
@[simp] theorem CKDTree.totalPts_leaf {n : ℕ} (pts : List (Fin n)) (bb : PointBox n) :
    (CKDTree.leaf pts bb).totalPts = pts.length := rfl
@[simp] theorem CKDTree.totalPts_node {n : ℕ} (pts : List (Fin n)) (bb : PointBox n) (ax : Axis)
    (sp : Fin n) (l r : CKDTree n) :
    (CKDTree.node pts bb ax sp l r).totalPts = pts.length + l.totalPts + r.totalPts := rfl
@[simp] theorem CKDTree.leaves_leaf {n : ℕ} (pts : List (Fin n)) (bb : PointBox n) :
    (CKDTree.leaf pts bb).leaves = [pts] := rfl
@[simp] theorem CKDTree.leaves_node {n : ℕ} (pts : List (Fin n)) (bb : PointBox n) (ax : Axis)
    (sp : Fin n) (l r : CKDTree n) :
    (CKDTree.node pts bb ax sp l r).leaves = l.leaves ++ r.leaves := rfl
theorem CKDTree.wellFormed_leaf_iff {n : ℕ} (alt : Bool) (σ : Fin n → ColoredPoint)
    (C : Box → Prop) (cell : KDCell) (nextAxis : Axis) (pts : List (Fin n)) (bb : PointBox n) :
    (CKDTree.leaf pts bb).WellFormed alt σ C cell nextAxis ↔
      pts.Nodup ∧ pts ≠ [] ∧ (∀ i : Fin n, i ∈ pts ↔ cell.mem (σ i)) ∧ bb.IsTightFor σ pts ∧
      (pts.length ≤ 1 ∨ C (bb.toBox σ)) := Iff.rfl
theorem buildCKDTreeM_zero {n : ℕ} (alt : Bool) (testC : List (Fin n) → FreeM (CompOp n) Bool)
    (extraWork : List (Fin n) → FreeM (CompOp n) PUnit) (d : Fin n) (ax : Axis)
    (xs : List (Fin n)) : buildCKDTreeM alt testC extraWork d 0 ax xs =
      (do let bb ← computePointBoxM xs d; let _ ← extraWork xs; pure (.leaf xs bb)) := rfl
theorem buildCKDTreeM_succ {n : ℕ} (alt : Bool) (testC : List (Fin n) → FreeM (CompOp n) Bool)
    (extraWork : List (Fin n) → FreeM (CompOp n) PUnit) (d : Fin n) (fuel : ℕ) (ax : Axis)
    (xs : List (Fin n)) : buildCKDTreeM alt testC extraWork d (fuel + 1) ax xs = (do
      let bb ← computePointBoxM xs d; let _ ← extraWork xs
      if xs.length ≤ 1 then pure (.leaf xs bb) else
        let stop ← testC xs
        if stop then pure (.leaf xs bb) else
          let (sp, lPts, rPts) ← partitionMedianM ax xs d
          let nextAx := if alt then ax.flip else ax
          let l ← buildCKDTreeM alt testC extraWork d fuel nextAx lPts
          let r ← buildCKDTreeM alt testC extraWork d fuel nextAx rPts
          pure (.node xs bb ax sp l r)) := rfl

end

end Papers.arxiv_2106_05638
