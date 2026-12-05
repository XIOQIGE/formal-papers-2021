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

public import Papers.arxiv_2106_05638.CrossSafetyQuery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_05638.Geometry

/-!
# Cross-Safety Tree Query Complexity, Conformance, and 8-Orientation Forest (`main.tex:539-563`)

Formalizes:
- The `O(√n log n)` comparison query bound for querying a cross-safety tree
  (`Theorem @ main.tex:539-541`).
- Corollary `cor:ne-safety-test` (`main.tex:545-553`) and Lemma
  `lemma:cross-safety-tree-conform` (`main.tex:556-563`), showing that range-emptiness tests on
  `S` can be replaced by tests on any conforming subset `S' ⊆ S` with `S' ∩ B ≠ ∅`.
- The 8-orientation `CrossSafetyForest` wrapper emitting exactly `32` orthogonal range-emptiness
  queries per box for full `IsSafe` testing in Algorithm 1.

## Main definitions

- `neCrossQueries`, `neSafetyPhase1M`, `neSafetyPhase2M`
- `CrossSafetyForest`, `CrossSafetyForest.WellFormed`, `PointBox.reflect`, `allOrientations`
- `boxSafePhase1M`, `boxSafePhase2M`

## Main results

- `theorem_query_cross_safety_tree`
- `lemma_cross_safety_tree_conform`, `cor_ne_safety_test`
- `boxSafe_spec`, `boxSafePhase1M_length`, `boxSafePhase1M_countQueries_le`,
  `boxSafePhase2M_countQueries_le`
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib Cslib.Query

/-! ### `O(√n log n)` query complexity (`Theorem @ main.tex:539-541`) -/

private def lineHits {n : ℕ} (ax : Axis) (c : ℝ) (σ : Fin n → ColoredPoint)
    (t : CrossSafetyTree n) : Prop :=
  match ax with
  | .x => (σ t.bbox.xMinIdx).x ≤ c ∧ c ≤ (σ t.bbox.xMaxIdx).x
  | .y => (σ t.bbox.yMinIdx).y ≤ c ∧ c ≤ (σ t.bbox.yMaxIdx).y

private noncomputable def crossCount {n : ℕ} (ax : Axis) (c : ℝ)
    (σ : Fin n → ColoredPoint) : CrossSafetyTree n → ℕ
  | t@(.leaf _ _ _ _) => by classical exact if lineHits ax c σ t then 1 else 0
  | t@(.node _ _ _ _ _ _ _ l r) => by
      classical
      exact if lineHits ax c σ t then 1 + crossCount ax c σ l + crossCount ax c σ r else 0

private theorem lineHits_of_child {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    {cell : KDCell} {ax spAx : Axis} {pts : List (Fin n)} {bb : PointBox n} {sp : Fin n}
    {rx ry : Option (Fin n)} {arr : Array (Fin n)} {l r : CrossSafetyTree n}
    (hwf : (CrossSafetyTree.node pts bb spAx sp rx ry arr l r).WellFormed σ S cell ax)
    (ax0 : Axis) (c : ℝ) :
    (lineHits ax0 c σ l → lineHits ax0 c σ (.node pts bb spAx sp rx ry arr l r)) ∧
    (lineHits ax0 c σ r → lineHits ax0 c σ (.node pts bb spAx sp rx ry arr l r)) := by
  have hbt := hwf.bbox_tight
  have hl := hwf.2.2.2.2.2.2.2.1
  have hr := hwf.2.2.2.2.2.2.2.2.1
  have hLsub : ∀ i ∈ l.pts, i ∈ pts := fun i hi ↦ (hwf.mem_pts_iff i).mpr
    ((KDCell.mem_splitLeft cell spAx _ _).mp ((hl.mem_pts_iff i).mp hi)).1
  have hRsub : ∀ i ∈ r.pts, i ∈ pts := fun i hi ↦ (hwf.mem_pts_iff i).mpr
    ((KDCell.mem_splitRight cell spAx _ _).mp ((hr.mem_pts_iff i).mp hi)).1
  cases ax0 <;> constructor <;> intro h
  · exact ⟨le_trans (hbt.2.2.2.2 l.bbox.xMinIdx (hLsub _ hl.bbox_tight.1)).1 h.1,
      le_trans h.2 (hbt.2.2.2.2 l.bbox.xMaxIdx (hLsub _ hl.bbox_tight.2.1)).2.1⟩
  · exact ⟨le_trans (hbt.2.2.2.2 r.bbox.xMinIdx (hRsub _ hr.bbox_tight.1)).1 h.1,
      le_trans h.2 (hbt.2.2.2.2 r.bbox.xMaxIdx (hRsub _ hr.bbox_tight.2.1)).2.1⟩
  · exact ⟨le_trans (hbt.2.2.2.2 l.bbox.yMinIdx (hLsub _ hl.bbox_tight.2.2.1)).2.2.1 h.1,
      le_trans h.2 (hbt.2.2.2.2 l.bbox.yMaxIdx (hLsub _ hl.bbox_tight.2.2.2.1)).2.2.2⟩
  · exact ⟨le_trans (hbt.2.2.2.2 r.bbox.yMinIdx (hRsub _ hr.bbox_tight.2.2.1)).2.2.1 h.1,
      le_trans h.2 (hbt.2.2.2.2 r.bbox.yMaxIdx (hRsub _ hr.bbox_tight.2.2.2.1)).2.2.2⟩

private theorem crossCount_eq_zero_of_not_hits {n : ℕ} (ax : Axis) (c : ℝ)
    (σ : Fin n → ColoredPoint) (t : CrossSafetyTree n) (h : ¬lineHits ax c σ t) :
    crossCount ax c σ t = 0 := by
  classical cases t <;> simp [crossCount, h]

private theorem pts_length_split {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    {cell : KDCell} {ax spAx : Axis} {pts : List (Fin n)} {bb : PointBox n} {sp : Fin n}
    {rx ry : Option (Fin n)} {arr : Array (Fin n)} {l r : CrossSafetyTree n}
    (hwf : (CrossSafetyTree.node pts bb spAx sp rx ry arr l r).WellFormed σ S cell ax) :
    l.pts.length + r.pts.length = pts.length := by
  classical
  have hl := hwf.2.2.2.2.2.2.2.1
  have hr := hwf.2.2.2.2.2.2.2.2.1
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
      KDCell.mem_splitLeft, KDCell.mem_splitRight]
    have hm := hwf.mem_pts_iff i
    simp only [CrossSafetyTree.pts_node] at hm
    rw [hm]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_ge ((σ i).coord spAx) ((σ sp).coord spAx) with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  have hnd : pts.Nodup := hwf.nodup
  rw [hunion, List.toFinset_card_of_nodup hl.nodup, List.toFinset_card_of_nodup hr.nodup,
    List.toFinset_card_of_nodup hnd] at hcard
  exact hcard.symm

private theorem sqrt_succ_sub_le (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ) ≤ 1 / 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
  have hs2 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) :=
    le_trans hs1 (Real.sqrt_le_sqrt (by linarith))
  have hsq1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by linarith)
  nlinarith

private theorem sqrt_add_sqrt_le {a b : ℕ} :
    Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≤ Real.sqrt (2 * ((a : ℝ) + (b : ℝ))) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) ^ 2 ≤ 2 * ((a : ℝ) + (b : ℝ)) := by
    nlinarith [sq_nonneg (Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)),
      Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt h1

private theorem crossCount_same_axis_le {n : ℕ} (ax : Axis) (c : ℝ) (σ : Fin n → ColoredPoint)
    (S : Finset ColoredPoint) :
    ∀ (m : ℕ) (t : CrossSafetyTree n) (cell : KDCell),
      t.pts.length = m → t.WellFormed σ S cell ax →
      (crossCount ax c σ t : ℝ) ≤ 6 * Real.sqrt (m : ℝ) - 5 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t cell hlen hwf
    have hm1 : 1 ≤ m := by
      have := List.length_pos_of_ne_nil hwf.ne_nil; omega
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
    cases t with
    | leaf pts bb lc arr =>
      simp only [crossCount]
      split_ifs <;> simp <;> linarith
    | node pts bb spAx sp rx ry arr l r =>
      have hspEq : spAx = ax := hwf.2.2.2.2.1
      subst spAx
      by_cases hhit : lineHits ax c σ (.node pts bb ax sp rx ry arr l r)
      · simp only [crossCount, hhit, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hl := hwf.2.2.2.2.2.2.2.1
        have hr := hwf.2.2.2.2.2.2.2.2.1
        have hll := hwf.2.2.2.2.2.1
        have hrl := hwf.2.2.2.2.2.2.1
        have hsplit := pts_length_split hwf
        have hpts_len : pts.length = m := hlen
        have hm2 : 2 ≤ m := by
          have := List.length_pos_of_ne_nil hl.ne_nil
          have := List.length_pos_of_ne_nil hr.ne_nil; omega
        have hnotBoth : ¬lineHits ax c σ l ∨ ¬lineHits ax c σ r := by
          cases ax
          · have hLmax := ((KDCell.mem_splitLeft cell .x _ _).mp
              ((hl.mem_pts_iff l.bbox.xMaxIdx).mp hl.bbox_tight.2.1)).2
            have hRmin := ((KDCell.mem_splitRight cell .x _ _).mp
              ((hr.mem_pts_iff r.bbox.xMinIdx).mp hr.bbox_tight.1)).2
            rcases lt_or_ge c ((σ sp).x) with hlt | hge
            · right; intro h; simp only [lineHits, ColoredPoint.coord_x]
              at h hRmin; linarith
            · left; intro h; simp only [lineHits, ColoredPoint.coord_x]
              at h hLmax; linarith
          · have hLmax := ((KDCell.mem_splitLeft cell .y _ _).mp
              ((hl.mem_pts_iff l.bbox.yMaxIdx).mp hl.bbox_tight.2.2.2.1)).2
            have hRmin := ((KDCell.mem_splitRight cell .y _ _).mp
              ((hr.mem_pts_iff r.bbox.yMinIdx).mp hr.bbox_tight.2.2.1)).2
            rcases lt_or_ge c ((σ sp).y) with hlt | hge
            · right; intro h; simp only [lineHits, ColoredPoint.coord_y]
              at h hRmin; linarith
            · left; intro h; simp only [lineHits, ColoredPoint.coord_y]
              at h hLmax; linarith
        have hchild_bound : ∀ (ch : CrossSafetyTree n) (chCell : KDCell),
            ch.WellFormed σ S chCell ax.flip → ch.pts.length ≤ (m + 1) / 2 →
            ch.pts.length < m →
            (crossCount ax c σ ch : ℝ) ≤ 6 * Real.sqrt (m : ℝ) - 6 := by
          intro ch chCell hch hchLe hchLt
          cases ch with
          | leaf =>
            have hsq2 : (2 : ℝ) ≤ Real.sqrt (m : ℝ) ^ 2 := by
              rw [Real.sq_sqrt (Nat.cast_nonneg m)]; exact_mod_cast hm2
            have h6 : (8 : ℝ) ≤ 6 * Real.sqrt (m : ℝ) := by nlinarith [Real.sqrt_nonneg (m : ℝ)]
            simp only [crossCount]
            split_ifs <;> simp <;> linarith
          | node pts1 bb1 spAx1 sp1 rx1 ry1 arr1 g1 g2 =>
            have hg1 := hch.2.2.2.2.2.2.2.1
            have hg2 := hch.2.2.2.2.2.2.2.2.1
            have hsp1 : spAx1 = ax.flip := hch.2.2.2.2.1
            have hflip2 : spAx1.flip = ax := by rw [hsp1]; cases ax <;> rfl
            rw [hflip2] at hg1 hg2
            have hgsplit := pts_length_split hch
            have hch_len : pts1.length ≤ (m + 1) / 2 := hchLe
            have hch_lt : pts1.length < m := hchLt
            have hg1pos := List.length_pos_of_ne_nil hg1.ne_nil
            have hg2pos := List.length_pos_of_ne_nil hg2.ne_nil
            have hb1 := ih g1.pts.length (by omega) g1 _ rfl hg1
            have hb2 := ih g2.pts.length (by omega) g2 _ rfl hg2
            have h2ch : 2 * (g1.pts.length + g2.pts.length) ≤ m + 1 := by omega
            have hsum_sq : Real.sqrt (g1.pts.length : ℝ) + Real.sqrt (g2.pts.length : ℝ) ≤
                Real.sqrt ((m : ℝ) + 1) := by
              calc Real.sqrt (g1.pts.length : ℝ) + Real.sqrt (g2.pts.length : ℝ)
                  ≤ Real.sqrt (2 * ((g1.pts.length : ℝ) + (g2.pts.length : ℝ))) := sqrt_add_sqrt_le
                _ ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt (by exact_mod_cast h2ch)
            have hdiff := sqrt_succ_sub_le m hm1
            simp only [crossCount]
            split_ifs
            · push_cast; linarith
            · have hsq2 : (2 : ℝ) ≤ Real.sqrt (m : ℝ) ^ 2 := by
                rw [Real.sq_sqrt (Nat.cast_nonneg m)]; exact_mod_cast hm2
              have h6 : (8 : ℝ) ≤ 6 * Real.sqrt (m : ℝ) := by nlinarith [Real.sqrt_nonneg (m : ℝ)]
              simp; linarith
        have hl_lt : l.pts.length < m := by
          have := List.length_pos_of_ne_nil hr.ne_nil; omega
        have hr_lt : r.pts.length < m := by
          have := List.length_pos_of_ne_nil hl.ne_nil; omega
        rcases hnotBoth with hnL | hnR
        · rw [crossCount_eq_zero_of_not_hits ax c σ l hnL, Nat.cast_zero, add_zero]
          have := hchild_bound r _ hr (by rw [← hpts_len]; exact hrl) hr_lt
          linarith
        · rw [crossCount_eq_zero_of_not_hits ax c σ r hnR, Nat.cast_zero, add_zero]
          have := hchild_bound l _ hl (by rw [← hpts_len]; exact hll) hl_lt
          linarith
      · rw [crossCount_eq_zero_of_not_hits ax c σ _ hhit, Nat.cast_zero]; linarith

private theorem crossCount_flip_axis_le {n : ℕ} (ax : Axis) (c : ℝ) (σ : Fin n → ColoredPoint)
    {S : Finset ColoredPoint} {cell : KDCell} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax.flip) :
    (crossCount ax c σ t : ℝ) ≤ 9 * Real.sqrt (t.pts.length : ℝ) := by
  classical
  have hm1 : 1 ≤ t.pts.length := List.length_pos_of_ne_nil hwf.ne_nil
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (t.pts.length : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
  cases t with
  | leaf =>
    simp only [crossCount]
    split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> linarith
  | node pts bb spAx sp rx ry arr l r =>
    have hsp : spAx = ax.flip := hwf.2.2.2.2.1
    have hflip2 : spAx.flip = ax := by rw [hsp]; cases ax <;> rfl
    have hl := hwf.2.2.2.2.2.2.2.1; rw [hflip2] at hl
    have hr := hwf.2.2.2.2.2.2.2.2.1; rw [hflip2] at hr
    have hb1 := crossCount_same_axis_le ax c σ S l.pts.length l _ rfl hl
    have hb2 := crossCount_same_axis_le ax c σ S r.pts.length r _ rfl hr
    have hsplit := pts_length_split hwf
    have hsum : Real.sqrt (l.pts.length : ℝ) + Real.sqrt (r.pts.length : ℝ) ≤
        Real.sqrt (2 * (pts.length : ℝ)) := by
      calc Real.sqrt (l.pts.length : ℝ) + Real.sqrt (r.pts.length : ℝ)
          ≤ Real.sqrt (2 * ((l.pts.length : ℝ) + (r.pts.length : ℝ))) := sqrt_add_sqrt_le
        _ = Real.sqrt (2 * (pts.length : ℝ)) := by congr 1; exact_mod_cast congrArg (2 * ·) hsplit
    have hrt2 : Real.sqrt (2 * (pts.length : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt (pts.length : ℝ) := by
      have hsq : Real.sqrt (2 * (pts.length : ℝ)) ^ 2 ≤
          ((3 / 2 : ℝ) * Real.sqrt (pts.length : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        nlinarith [Nat.cast_nonneg (α := ℝ) pts.length]
      nlinarith [Real.sqrt_nonneg (2 * (pts.length : ℝ)), Real.sqrt_nonneg (pts.length : ℝ)]
    simp only [crossCount, CrossSafetyTree.pts_node]
    split_ifs
    · push_cast; linarith
    · simp only [Nat.cast_zero]; positivity

private theorem queryCrossSafetyTreeM_countQueries_by_cross {n : ℕ}
    {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n} (hwf : t.WellFormed σ S cell ax)
    (xL yL : Fin n) (xU yU : Option (Fin n)) (cornerNonempty : Bool) :
    (queryCrossSafetyTreeM xL yL xU yU cornerNonempty t).countQueries (compOracle σ) ≤
      (1 + 2 * (crossCount .x (σ xL).x σ t + crossCount .y (σ yL).y σ t)) *
        (2 * Nat.log 2 n + 10) := by
  classical
  set K := 2 * Nat.log 2 n + 10
  have hK9 : 9 ≤ K := by omega
  induction t generalizing cell ax xU yU with
  | leaf pts bb lc arr =>
    rw [queryCrossSafetyTreeM_eq]
    simp only [CrossSafetyTree.bbox_leaf, FreeM.countQueries_bind, countQueries_cmpAxisM]
    cases hb1 : (FreeM.eval (fun {ι} ↦ compOracle σ) (cmpAxisM .x bb.xMaxIdx xL) ||
        FreeM.eval (fun {ι} ↦ compOracle σ) (cmpAxisM .y bb.yMaxIdx yL))
    · simp only [Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_bind, countQueries_cmpAxisM]
      cases hb2 : (!FreeM.eval (fun {ι} ↦ compOracle σ) (cmpAxisM .x bb.xMinIdx xL) &&
          !FreeM.eval (fun {ι} ↦ compOracle σ) (cmpAxisM .y bb.yMinIdx yL))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;>
        · simp only [FreeM.countQueries_pure]
          exact le_trans (by omega : 1 + (1 + (1 + (1 + 0))) ≤ K)
            (Nat.le_mul_of_pos_left K (by omega))
      · simp only [↓reduceIte]
        have hin := queryInsideM_countQueries_le σ xU yU (.leaf pts bb lc arr)
        have hsz := hwf.relBlueMin_size_le
        have hlog := Nat.log_mono_right (b := 2) hsz
        have : 1 + (1 + (1 + (1 + (queryInsideM xU yU (.leaf pts bb lc arr)).countQueries
            (compOracle σ)))) ≤ K := by omega
        exact le_trans this (Nat.le_mul_of_pos_left K (by omega))
    · simp only [↓reduceIte, FreeM.countQueries_pure]
      exact le_trans (by omega : 1 + (1 + 0) ≤ K) (Nat.le_mul_of_pos_left K (by omega))
  | node pts bb spAx sp rx ry arr l r ihl ihr =>
    have hl := hwf.2.2.2.2.2.2.2.1
    have hr := hwf.2.2.2.2.2.2.2.2.1
    rw [queryCrossSafetyTreeM_eq]
    simp only [CrossSafetyTree.bbox_node, FreeM.countQueries_bind, countQueries_cmpAxisM]
    split_ifs with h1
    · simp only [FreeM.countQueries_pure]
      exact le_trans (by omega : 1 + (1 + 0) ≤ K) (Nat.le_mul_of_pos_left K (by omega))
    · simp only [FreeM.countQueries_bind, countQueries_cmpAxisM]
      split_ifs with h2
      · have hin := queryInsideM_countQueries_le σ xU yU (.node pts bb spAx sp rx ry arr l r)
        have hsz := hwf.relBlueMin_size_le
        have hlog := Nat.log_mono_right (b := 2) hsz
        have : 1 + (1 + (1 + (1 + (queryInsideM xU yU
            (.node pts bb spAx sp rx ry arr l r)).countQueries (compOracle σ)))) ≤ K := by omega
        exact le_trans this (Nat.le_mul_of_pos_left K (by omega))
      · rw [eval_cmpAxisM_x, eval_cmpAxisM_y] at h1 h2
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not, not_or, not_and_or,
          not_le, not_lt] at h1 h2
        have hhit : lineHits .x (σ xL).x σ (.node pts bb spAx sp rx ry arr l r) ∨
            lineHits .y (σ yL).y σ (.node pts bb spAx sp rx ry arr l r) := by
          rcases h2 with hx | hy
          · exact Or.inl ⟨hx, h1.1.le⟩
          · exact Or.inr ⟨hy, h1.2.le⟩
        have hcross_step :
            1 + (crossCount .x (σ xL).x σ l + crossCount .y (σ yL).y σ l) +
                (crossCount .x (σ xL).x σ r + crossCount .y (σ yL).y σ r) ≤
            crossCount .x (σ xL).x σ (.node pts bb spAx sp rx ry arr l r) +
            crossCount .y (σ yL).y σ (.node pts bb spAx sp rx ry arr l r) := by
          have hchildX := lineHits_of_child hwf .x (σ xL).x
          have hchildY := lineHits_of_child hwf .y (σ yL).y
          by_cases hX : lineHits .x (σ xL).x σ (.node pts bb spAx sp rx ry arr l r) <;>
            by_cases hY : lineHits .y (σ yL).y σ (.node pts bb spAx sp rx ry arr l r)
          · simp only [crossCount, hX, hY, ↓reduceIte]; omega
          · have hYl : crossCount .y (σ yL).y σ l = 0 :=
              crossCount_eq_zero_of_not_hits _ _ _ _ (fun h ↦ hY (hchildY.1 h))
            have hYr : crossCount .y (σ yL).y σ r = 0 :=
              crossCount_eq_zero_of_not_hits _ _ _ _ (fun h ↦ hY (hchildY.2 h))
            simp only [crossCount, hX, hY, ↓reduceIte, hYl, hYr]; omega
          · have hXl : crossCount .x (σ xL).x σ l = 0 :=
              crossCount_eq_zero_of_not_hits _ _ _ _ (fun h ↦ hX (hchildX.1 h))
            have hXr : crossCount .x (σ xL).x σ r = 0 :=
              crossCount_eq_zero_of_not_hits _ _ _ _ (fun h ↦ hX (hchildX.2 h))
            simp only [crossCount, hX, hY, ↓reduceIte, hXl, hXr]; omega
          · rcases hhit with h | h <;> contradiction
        have hL_q := ihl hl xU yU
        have hstep_bound : ∀ (a b c d e f g : ℕ),
            a ≤ (1 + 2 * (crossCount .x (σ xL).x σ l + crossCount .y (σ yL).y σ l)) * K →
            b ≤ 1 →
            c ≤ (1 + 2 * (crossCount .x (σ xL).x σ r + crossCount .y (σ yL).y σ r)) * K →
            d ≤ 1 → e ≤ 1 → f ≤ 1 → g ≤ 1 →
            1 + (1 + (1 + (1 + (a + (b + (c + (d + (e + (f + g))))))))) ≤
              (1 + 2 * (crossCount .x (σ xL).x σ (.node pts bb spAx sp rx ry arr l r) +
                crossCount .y (σ yL).y σ (.node pts bb spAx sp rx ry arr l r))) * K := by
          intro a b c d e f g ha hb hc hd he hf hg
          calc 1 + (1 + (1 + (1 + (a + (b + (c + (d + (e + (f + g)))))))))
              ≤ 9 + (1 + 2 * (crossCount .x (σ xL).x σ l + crossCount .y (σ yL).y σ l)) * K +
                  (1 + 2 * (crossCount .x (σ xL).x σ r + crossCount .y (σ yL).y σ r)) * K := by
                omega
            _ ≤ K + (1 + 2 * (crossCount .x (σ xL).x σ l + crossCount .y (σ yL).y σ l)) * K +
                  (1 + 2 * (crossCount .x (σ xL).x σ r + crossCount .y (σ yL).y σ r)) * K := by
                omega
            _ = (1 + 2 * (1 + (crossCount .x (σ xL).x σ l + crossCount .y (σ yL).y σ l) +
                  (crossCount .x (σ xL).x σ r + crossCount .y (σ yL).y σ r))) * K := by ring
            _ ≤ (1 + 2 * (crossCount .x (σ xL).x σ (.node pts bb spAx sp rx ry arr l r) +
                  crossCount .y (σ yL).y σ (.node pts bb spAx sp rx ry arr l r))) * K :=
                Nat.mul_le_mul_right K (by omega)
        cases spAx <;>
        · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero, zero_add]
          refine hstep_bound _ _ _ _ _ _ _ hL_q
            (countQueries_minOptAxisM_le _ σ _ _) (ihr hr _ _)
            (countQueries_minOptAxisM_le .x σ _ _) (countQueries_minOptAxisM_le .y σ _ _)
            (countQueries_minOptAxisM_le .x σ _ _) (countQueries_minOptAxisM_le .y σ _ _)

/-- **Theorem (`main.tex:539-541`)**: Querying the root of a well-formed cross-safety tree `t`
on `n` points uses at most `O(√n log(n + 2))` comparisons (specifically,
`≤ 31 * √n * (2 * Nat.log 2 n + 10)` in Phase 2 plus `≤ Nat.clog 2 n + 4` in Phase 1) and at
most `1` orthogonal range-emptiness test. -/
theorem theorem_query_cross_safety_tree {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {t : CrossSafetyTree n} (hwf : t.WellFormed σ S .univ .x)
    (xL yL : Fin n) (xU yU : Option (Fin n)) (cornerNonempty : Bool) :
    ((queryCrossSafetyTreeM xL yL xU yU cornerNonempty t).countQueries (compOracle σ) : ℝ) ≤
      31 * Real.sqrt (n : ℝ) * (2 * (Nat.log 2 n : ℝ) + 10) ∧
    (findCornerLeafM xL yL t).countQueries (compOracle σ) ≤ Nat.clog 2 n + 4 := by
  have hpt : t.pts.length ≤ n := hwf.pts_length_le
  have h1 := queryCrossSafetyTreeM_countQueries_by_cross hwf xL yL xU yU cornerNonempty
  have hcX := crossCount_same_axis_le .x (σ xL).x σ S t.pts.length t .univ rfl hwf
  have hcY := crossCount_flip_axis_le .y (σ yL).y σ (by simpa using hwf)
  have hsq_le : Real.sqrt (t.pts.length : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hpt)
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hpos : 1 ≤ n := le_trans (List.length_pos_of_ne_nil hwf.ne_nil) hpt
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hpos)
  refine ⟨?_, le_trans (findCornerLeafM_countQueries_le σ xL yL t)
    (Nat.add_le_add_right (le_trans hwf.height_le_clog (Nat.clog_mono_right 2 hpt)) 4)⟩
  have h1R : ((queryCrossSafetyTreeM xL yL xU yU cornerNonempty t).countQueries
      (compOracle σ) : ℝ) ≤
      (1 + 2 * ((crossCount .x (σ xL).x σ t : ℝ) + (crossCount .y (σ yL).y σ t : ℝ))) *
        (2 * (Nat.log 2 n : ℝ) + 10) := by exact_mod_cast h1
  have hfac : 1 + 2 * ((crossCount .x (σ xL).x σ t : ℝ) + (crossCount .y (σ yL).y σ t : ℝ)) ≤
      31 * Real.sqrt (n : ℝ) := by linarith
  have hKpos : (0 : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) + 10 := by positivity
  exact le_trans h1R (mul_le_mul_of_nonneg_right hfac hKpos)

/-! ### Corollary `cor:ne-safety-test` and Lemma `lemma:cross-safety-tree-conform` -/

/-- The three orthogonal range-emptiness queries testing red-cross-safety of `b`
(`cor:ne-safety-test`, `main.tex:549`). -/
@[expose] def neCrossQueries {n : ℕ} (b : PointBox n) :
    CompBoxQuery n × CompBoxQuery n × CompBoxQuery n :=
  ( { color := some .red
      xLo := some ⟨b.xMinIdx, false⟩, xHi := some ⟨b.xMaxIdx, false⟩
      yLo := some ⟨b.yMinIdx, false⟩, yHi := some ⟨b.yMaxIdx, false⟩ },
    { color := some .blue
      xLo := some ⟨b.xMinIdx, false⟩, xHi := some ⟨b.xMaxIdx, false⟩
      yLo := none, yHi := none },
    { color := some .blue
      xLo := none, xHi := none
      yLo := some ⟨b.yMinIdx, false⟩, yHi := some ⟨b.yMaxIdx, false⟩ } )

/-- Phase 1 of the red-`NE` safety test: emits the 3 cross-safety queries plus the corner query
(defaulting to the first query when no corner leaf exists, so every test emits 4 queries). -/
@[expose] def neSafetyPhase1M {n : ℕ} (t : CrossSafetyTree n) (b : PointBox n) :
    FreeM (CompOp n) (CompBoxQuery n × CompBoxQuery n × CompBoxQuery n × CompBoxQuery n) := do
  let (q1, q2, q3) := neCrossQueries b
  let q4Opt ← findCornerLeafM b.xMaxIdx b.yMaxIdx t
  pure (q1, q2, q3, q4Opt.getD q1)

/-- Phase 2 of the red-`NE` safety test given the four range-emptiness query answers
`(hasRedInB, hasBlueV, hasBlueH, cornerNonempty)`. -/
@[expose] def neSafetyPhase2M {n : ℕ} (t : CrossSafetyTree n) (b : PointBox n)
    (hasRedInB hasBlueV hasBlueH cornerNonempty : Bool) : FreeM (CompOp n) Bool :=
  if hasRedInB && !hasBlueV && !hasBlueH then do
    let res ← queryCrossSafetyTreeM b.xMaxIdx b.yMaxIdx none none cornerNonempty t
    pure res.bx.isNone
  else
    pure false

private theorem isColorCrossSafe_iff_conforms {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S' S) {B : Box}
    (hBne : ∃ p ∈ S', B.mem p) :
    ((∃ r ∈ S', B.mem r ∧ r.color = .red) ∧ IsColorCrossSafe S' .red B) ↔
      IsColorCrossSafe S .red B := by
  constructor
  · rintro ⟨⟨r, hrS', hrB, hrRed⟩, hcs'⟩ p hpS hpCross
    cases hpc : p.color with
    | red => rfl
    | blue =>
      exfalso
      obtain ⟨a, haS, b', hb'S, haCol, hb'Col, _, _, _, _, hbx1, hbx2, hby1, hby2, hvis⟩ :=
        exists_visible_opposite_in_spanBox hgp (hconf.1 hrS') hpS
          (by rw [hrRed, hpc]; decide)
      have hb'S' : b' ∈ S' := hconf.2 b' ⟨hb'S, a, haS,
        by rw [haCol, hb'Col, hrRed, hpc]; decide, hvis.symm⟩
      have hb'Cross : B.cross b' := by
        rcases hpCross with ⟨hpx1, hpx2⟩ | ⟨hpy1, hpy2⟩
        · left
          exact ⟨le_trans (le_min hrB.1 hpx1) hbx1, le_trans hbx2 (max_le hrB.2.1 hpx2)⟩
        · right
          exact ⟨le_trans (le_min hrB.2.2.1 hpy1) hby1, le_trans hby2 (max_le hrB.2.2.2 hpy2)⟩
      have := hcs' b' hb'S' hb'Cross
      rw [hb'Col, hpc] at this; exact Color.noConfusion this
  · intro hcs
    obtain ⟨p, hpS', hpB⟩ := hBne
    exact ⟨⟨p, hpS', hpB, hcs p (hconf.1 hpS') (Box.mem_implies_cross hpB)⟩,
      fun q hqS' hqC ↦ hcs q (hconf.1 hqS') hqC⟩

private theorem isColorQuadSafe_ne_iff_conforms {S S'' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hconf : ConformsWith S'' S) {B : Box}
    (hBne : ∃ p ∈ S'', B.mem p) (hcs : IsColorCrossSafe S .red B) :
    IsColorQuadSafe S'' .red .ne B ↔ IsColorQuadSafe S .red .ne B := by
  classical
  constructor
  · intro hq'' b hbMin
    have hbIn := (mem_quadMinimalSet_iff .ne _ b).mp hbMin
    have hbS : b ∈ S := (Finset.mem_filter.mp hbIn.1).1
    have hbQ : B.quadrant .ne b := (Finset.mem_filter.mp hbIn.1).2
    cases hbc : b.color with
    | red => rfl
    | blue =>
      exfalso
      obtain ⟨r, hrS'', hrB⟩ := hBne
      have hrRed : r.color = .red := hcs r (hconf.1 hrS'') (Box.mem_implies_cross hrB)
      obtain ⟨a, haS, b', hb'S, haCol, hb'Col, _, _, _, _, hbx1, hbx2, hby1, hby2, hvis⟩ :=
        exists_visible_opposite_in_spanBox hgp (hconf.1 hrS'') hbS (by rw [hrRed, hbc]; decide)
      have hb'S'' : b' ∈ S'' := hconf.2 b' ⟨hb'S, a, haS,
        by rw [haCol, hb'Col, hrRed, hbc]; decide, hvis.symm⟩
      have hb'Blue : b'.color = .blue := hb'Col.trans hbc
      have hb'notC : ¬B.cross b' := fun hc ↦ by
        have := hcs b' hb'S hc; rw [hb'Blue] at this; exact Color.noConfusion this
      have hb'Q : B.quadrant .ne b' := by
        have hx1 : B.xMin ≤ b'.x :=
          le_trans (le_min hrB.1 (le_trans B.xMin_le_xMax hbQ.1.le)) hbx1
        have hy1 : B.yMin ≤ b'.y :=
          le_trans (le_min hrB.2.2.1 (le_trans B.yMin_le_yMax hbQ.2.le)) hby1
        exact ⟨lt_of_not_ge fun hx2 ↦ hb'notC (Or.inl ⟨hx1, hx2⟩),
          lt_of_not_ge fun hy2 ↦ hb'notC (Or.inr ⟨hy1, hy2⟩)⟩
      have hb'x_le : b'.x ≤ b.x := le_trans hbx2 (max_le (le_trans hrB.2.1 hbQ.1.le) le_rfl)
      have hb'y_le : b'.y ≤ b.y := le_trans hby2 (max_le (le_trans hrB.2.2.2 hbQ.2.le) le_rfl)
      have hbeq : b' = b := by
        by_contra hne
        exact hbIn.2 b' (Finset.mem_filter.mpr ⟨hb'S, hb'Q⟩)
          ((Quad.dominates_ne_iff b b').mpr ⟨Ne.symm hne, hb'x_le, hb'y_le⟩)
      subst hbeq
      have hbMin'' : b' ∈ quadMinimalSet .ne (S''.filter (B.quadrant .ne)) :=
        (mem_quadMinimalSet_iff .ne _ b').mpr ⟨Finset.mem_filter.mpr ⟨hb'S'', hb'Q⟩,
          fun q hq ↦ hbIn.2 q (Finset.mem_filter.mpr
            ⟨hconf.1 (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩)⟩
      have := hq'' b' hbMin''
      rw [hb'Blue] at this; exact Color.noConfusion this
  · intro hqS b hbMin''
    have hbIn := (mem_quadMinimalSet_iff .ne _ b).mp hbMin''
    have hbS'' : b ∈ S'' := (Finset.mem_filter.mp hbIn.1).1
    have hbQ : B.quadrant .ne b := (Finset.mem_filter.mp hbIn.1).2
    cases hbc : b.color with
    | red => rfl
    | blue =>
      exfalso
      have hgpF : IsGeneralPosition (S.filter (B.quadrant .ne)) := fun x hx y hy ↦
        hgp x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      obtain ⟨m, hmMin, hmb⟩ := exists_quadMinimal_le hgpF .ne
        (Finset.mem_filter.mpr ⟨hconf.1 hbS'', hbQ⟩)
      have hmRed : m.color = .red := hqS m hmMin
      have hmS : m ∈ S := (Finset.mem_filter.mp ((mem_quadMinimalSet_iff .ne _ m).mp hmMin).1).1
      have hmQ : B.quadrant .ne m :=
        (Finset.mem_filter.mp ((mem_quadMinimalSet_iff .ne _ m).mp hmMin).1).2
      rcases hmb with rfl | hdom
      · rw [hmRed] at hbc; exact Color.noConfusion hbc
      · have hdom' : Dominates b m := (Quad.dominates_ne_iff b m).mp hdom
        obtain ⟨a, haS, b', hb'S, haCol, hb'Col, hax1, hax2, hay1, hay2, _, _, _, _, hvis⟩ :=
          exists_visible_opposite_in_spanBox hgp hmS (hconf.1 hbS'') (by rw [hmRed, hbc]; decide)
        have haS'' : a ∈ S'' := hconf.2 a ⟨haS, b', hb'S,
          by rw [hb'Col, haCol, hmRed, hbc]; decide, hvis⟩
        have haQ : B.quadrant .ne a :=
          ⟨lt_of_lt_of_le (lt_min hmQ.1 hbQ.1) hax1, lt_of_lt_of_le (lt_min hmQ.2 hbQ.2) hay1⟩
        have hax_le : a.x ≤ b.x := le_trans hax2 (max_le hdom'.2.1 le_rfl)
        have hay_le : a.y ≤ b.y := le_trans hay2 (max_le hdom'.2.2 le_rfl)
        have hab_ne : b ≠ a := fun h ↦ by
          rw [h, haCol, hmRed] at hbc; exact Color.noConfusion hbc
        exact hbIn.2 a (Finset.mem_filter.mpr ⟨haS'', haQ⟩)
          ((Quad.dominates_ne_iff b a).mpr ⟨hab_ne, hax_le, hay_le⟩)

/-- Exact specification of `findCornerLeafM`: locates the unique corner-straddling leaf (which
is necessarily red) and returns the exact range-emptiness query for `C ∩ R_L`. -/
theorem findCornerLeafM_spec {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hperm : IsPermutationOf σ S) {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n}
    (hwf : t.WellFormed σ S cell ax) {xL yL : Fin n} (hxL : (σ xL).color = .red) :
    match (findCornerLeafM xL yL t).eval (compOracle σ) with
    | none => ∀ i C b c, t.InLeaf i C b c → ¬CornerBox σ xL yL b
    | some q =>
        ∃ C b, (∃ i, t.InLeaf i C b .red) ∧ CornerBox σ xL yL b ∧
          (∀ i' C' b' c', t.InLeaf i' C' b' c' → CornerBox σ xL yL b' →
            C' = C ∧ b' = b ∧ c' = .red) ∧
          (∀ i : Fin n, q.contains σ i ↔ i ∈ C ∧ InLowerRange σ xL yL (σ i)) := by
  classical
  induction t generalizing cell ax with
  | leaf pts bb lc arr =>
    have hbt : bb.IsTightFor σ pts := hwf.2.2.2.1
    have hcs := hwf.2.2.2.2.1
    simp only [findCornerLeafM_leaf, FreeM.eval_bind, eval_cmpAxisM_x, eval_cmpAxisM_y]
    by_cases hc : CornerBox σ xL yL bb
    · have hcond :
          (decide ((σ bb.xMinIdx).x ≤ (σ xL).x) && !decide ((σ bb.xMaxIdx).x ≤ (σ xL).x) &&
           decide ((σ bb.yMinIdx).y ≤ (σ yL).y) &&
           !decide ((σ bb.yMaxIdx).y ≤ (σ yL).y)) = true := by
        simp [hc.1, not_le.mpr hc.2.1, hc.2.2.1, not_le.mpr hc.2.2.2]
      simp only [hcond, ↓reduceIte, FreeM.eval_pure]
      have hlc : lc = .red := by
        cases lc with
        | red => rfl
        | blue =>
          exfalso
          have hlt := obs_line_through_point (hperm.mem xL) hxL (by simpa using hcs)
          obtain ⟨hx1, hx2, _, _⟩ := PointBox.toBox_coords hbt
          exact hlt.1 ⟨by linarith [hc.1], by linarith [hc.2.1]⟩
      subst hlc
      refine ⟨pts, bb, ⟨bb.xMinIdx, hbt.1, rfl, rfl, rfl⟩, hc, ?_, fun i ↦ ?_⟩
      · intro i' C' b' c' hL _; rcases hL with ⟨_, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
      · simp only [CompBoxQuery.contains_iff, Option.some.injEq, forall_eq', Bool.false_eq_true,
        ↓reduceIte, inLowerRange_iff]
        constructor
        · rintro ⟨_, hx1, hx2, hy1, hy2⟩
          have hmemB : (bb.toBox σ).mem (σ i) :=
            (PointBox.mem_toBox_iff hbt (σ i)).mpr
              ⟨le_trans hc.1 hx1.le, hx2, le_trans hc.2.2.1 hy1.le, hy2⟩
          have hcell := PointBox.subset_kdCell hbt
            (fun j hj ↦ (hwf.mem_pts_iff j).mp hj) hmemB
          exact ⟨(hwf.mem_pts_iff i).mpr hcell, hx1, hy1⟩
        · rintro ⟨hi, hx1, hy1⟩
          have hmemB : (bb.toBox σ).mem (σ i) :=
            (PointBox.mem_toBox_iff hbt (σ i)).mpr (hbt.2.2.2.2 i hi)
          exact ⟨hcs (σ i) (hperm.mem i) (Box.mem_implies_cross hmemB),
            hx1, (hbt.2.2.2.2 i hi).2.1, hy1, (hbt.2.2.2.2 i hi).2.2.2⟩
    · have hcond :
          (decide ((σ bb.xMinIdx).x ≤ (σ xL).x) && !decide ((σ bb.xMaxIdx).x ≤ (σ xL).x) &&
           decide ((σ bb.yMinIdx).y ≤ (σ yL).y) &&
           !decide ((σ bb.yMaxIdx).y ≤ (σ yL).y)) = false := by
        by_contra hne
        have htrue := Bool.eq_true_of_not_eq_false hne
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, not_le] at htrue
        exact hc ⟨htrue.1.1.1, htrue.1.1.2, htrue.1.2, htrue.2⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      intro i C b c hL
      rcases hL with ⟨_, rfl, rfl, rfl⟩
      exact hc
  | node pts bb spAx sp rx ry arr l r ihl ihr =>
    have hl := hwf.2.2.2.2.2.2.2.1
    have hr := hwf.2.2.2.2.2.2.2.2.1
    simp only [findCornerLeafM_node, FreeM.eval_bind]
    cases spAx with
    | x =>
      simp only [eval_cmpAxisM_x]
      have hL_no : (σ xL).x < (σ sp).x → ∀ i C b c, r.InLeaf i C b c → ¬CornerBox σ xL yL b := by
        intro hlt i C b c hR hc
        have hbt := (hr.inLeaf_props hperm hR).2.2.1
        have hsub := (hr.inLeaf_props hperm hR).2.1
        have hge := ((KDCell.mem_splitRight cell .x _ _).mp
          ((hr.mem_pts_iff b.xMinIdx).mp (hsub b.xMinIdx hbt.1))).2
        simp only [ColoredPoint.coord_x] at hge; linarith [hc.1]
      have hR_no : (σ sp).x ≤ (σ xL).x → ∀ i C b c, l.InLeaf i C b c → ¬CornerBox σ xL yL b := by
        intro hge i C b c hL hc
        have hbt := (hl.inLeaf_props hperm hL).2.2.1
        have hsub := (hl.inLeaf_props hperm hL).2.1
        have hlt := ((KDCell.mem_splitLeft cell .x _ _).mp
          ((hl.mem_pts_iff b.xMaxIdx).mp (hsub b.xMaxIdx hbt.2.1))).2
        simp only [ColoredPoint.coord_x] at hlt; linarith [hc.2.1]
      by_cases hlt : (σ xL).x < (σ sp).x
      · have hf : decide ((σ sp).x ≤ (σ xL).x) = false := decide_eq_false (not_le.mpr hlt)
        simp only [hf, Bool.not_false, ↓reduceIte]
        have hspecL := ihl hl
        cases hev : (findCornerLeafM xL yL l).eval (compOracle σ) with
        | none =>
          rw [hev] at hspecL
          intro i C b c hleaf
          rcases hleaf with hL | hR
          · exact hspecL i C b c hL
          · exact hL_no hlt i C b c hR
        | some q =>
          rw [hev] at hspecL
          obtain ⟨C, b, ⟨i0, hi0⟩, hc, huniq, hcont⟩ := hspecL
          refine ⟨C, b, ⟨i0, Or.inl hi0⟩, hc, fun i' C' b' c' hleaf hc' ↦ ?_, hcont⟩
          rcases hleaf with hL | hR
          · exact huniq i' C' b' c' hL hc'
          · exact absurd hc' (hL_no hlt i' C' b' c' hR)
      · have hge : (σ sp).x ≤ (σ xL).x := le_of_not_gt hlt
        have ht : decide ((σ sp).x ≤ (σ xL).x) = true := decide_eq_true hge
        simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hspecR := ihr hr
        cases hev : (findCornerLeafM xL yL r).eval (compOracle σ) with
        | none =>
          rw [hev] at hspecR
          intro i C b c hleaf
          rcases hleaf with hL | hR
          · exact hR_no hge i C b c hL
          · exact hspecR i C b c hR
        | some q =>
          rw [hev] at hspecR
          obtain ⟨C, b, ⟨i0, hi0⟩, hc, huniq, hcont⟩ := hspecR
          refine ⟨C, b, ⟨i0, Or.inr hi0⟩, hc, fun i' C' b' c' hleaf hc' ↦ ?_, hcont⟩
          rcases hleaf with hL | hR
          · exact absurd hc' (hR_no hge i' C' b' c' hL)
          · exact huniq i' C' b' c' hR hc'
    | y =>
      simp only [eval_cmpAxisM_y]
      have hL_no : (σ yL).y < (σ sp).y → ∀ i C b c, r.InLeaf i C b c → ¬CornerBox σ xL yL b := by
        intro hlt i C b c hR hc
        have hbt := (hr.inLeaf_props hperm hR).2.2.1
        have hsub := (hr.inLeaf_props hperm hR).2.1
        have hge := ((KDCell.mem_splitRight cell .y _ _).mp
          ((hr.mem_pts_iff b.yMinIdx).mp (hsub b.yMinIdx hbt.2.2.1))).2
        simp only [ColoredPoint.coord_y] at hge; linarith [hc.2.2.1]
      have hR_no : (σ sp).y ≤ (σ yL).y → ∀ i C b c, l.InLeaf i C b c → ¬CornerBox σ xL yL b := by
        intro hge i C b c hL hc
        have hbt := (hl.inLeaf_props hperm hL).2.2.1
        have hsub := (hl.inLeaf_props hperm hL).2.1
        have hlt := ((KDCell.mem_splitLeft cell .y _ _).mp
          ((hl.mem_pts_iff b.yMaxIdx).mp (hsub b.yMaxIdx hbt.2.2.2.1))).2
        simp only [ColoredPoint.coord_y] at hlt; linarith [hc.2.2.2]
      by_cases hlt : (σ yL).y < (σ sp).y
      · have hf : decide ((σ sp).y ≤ (σ yL).y) = false := decide_eq_false (not_le.mpr hlt)
        simp only [hf, Bool.not_false, ↓reduceIte]
        have hspecL := ihl hl
        cases hev : (findCornerLeafM xL yL l).eval (compOracle σ) with
        | none =>
          rw [hev] at hspecL
          intro i C b c hleaf
          rcases hleaf with hL | hR
          · exact hspecL i C b c hL
          · exact hL_no hlt i C b c hR
        | some q =>
          rw [hev] at hspecL
          obtain ⟨C, b, ⟨i0, hi0⟩, hc, huniq, hcont⟩ := hspecL
          refine ⟨C, b, ⟨i0, Or.inl hi0⟩, hc, fun i' C' b' c' hleaf hc' ↦ ?_, hcont⟩
          rcases hleaf with hL | hR
          · exact huniq i' C' b' c' hL hc'
          · exact absurd hc' (hL_no hlt i' C' b' c' hR)
      · have hge : (σ sp).y ≤ (σ yL).y := le_of_not_gt hlt
        have ht : decide ((σ sp).y ≤ (σ yL).y) = true := decide_eq_true hge
        simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hspecR := ihr hr
        cases hev : (findCornerLeafM xL yL r).eval (compOracle σ) with
        | none =>
          rw [hev] at hspecR
          intro i C b c hleaf
          rcases hleaf with hL | hR
          · exact hR_no hge i C b c hL
          · exact hspecR i C b c hR
        | some q =>
          rw [hev] at hspecR
          obtain ⟨C, b, ⟨i0, hi0⟩, hc, huniq, hcont⟩ := hspecR
          refine ⟨C, b, ⟨i0, Or.inr hi0⟩, hc, fun i' C' b' c' hleaf hc' ↦ ?_, hcont⟩
          rcases hleaf with hL | hR
          · exact absurd hc' (hR_no hge i' C' b' c' hL)
          · exact huniq i' C' b' c' hR hc'

private theorem inLeaf_of_mem_same_leaf {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint}
    {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n} (hwf : t.WellFormed σ S cell ax)
    {i₀ i : Fin n} {C : List (Fin n)} {b : PointBox n} {c : Color}
    (h0 : t.InLeaf i₀ C b c) (hiC : i ∈ C) : t.InLeaf i C b c := by
  induction t generalizing cell ax with
  | leaf pts bb lc arr =>
    rcases h0 with ⟨_, rfl, rfl, rfl⟩
    exact ⟨hiC, rfl, rfl, rfl⟩
  | node pts bb spAx sp rx ry arr l r ihl ihr =>
    rcases h0 with hL | hR
    · exact Or.inl (ihl hwf.2.2.2.2.2.2.2.1 hL)
    · exact Or.inr (ihr hwf.2.2.2.2.2.2.2.2.1 hR)

/-- **Lemma `lemma:cross-safety-tree-conform`** (`main.tex:556-563`):
Given a cross-safety tree `t` on `S`, any conforming subset `S' ⊆ S`, and any valid `PointBox`
`b` with `S' ∩ B ≠ ∅`, running the red-`NE` safety test on `t` with all four orthogonal
range-emptiness queries answered on `S'` decides `IsColorCrossSafe S .red B ∧ IsColorQuadSafe S
.red .ne B` exactly! -/
theorem lemma_cross_safety_tree_conform {n : ℕ} {σ : Fin n → ColoredPoint}
    {S S' : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    (hconf : ConformsWith S' S) {t : CrossSafetyTree n} (hwf : t.WellFormed σ S .univ .x)
    {b : PointBox n}
    (hbValid : (σ b.xMinIdx).x ≤ (σ b.xMaxIdx).x ∧ (σ b.yMinIdx).y ≤ (σ b.yMaxIdx).y)
    (hBne : ∃ p ∈ S', (b.toBox σ).mem p) :
    let qs := (neSafetyPhase1M t b).eval (compOracle σ)
    let ans (q : CompBoxQuery n) : Bool := by
      classical exact decide (∃ i : Fin n, σ i ∈ S' ∧ q.contains σ i)
    (neSafetyPhase2M t b (ans qs.1) (ans qs.2.1) (ans qs.2.2.1) (ans qs.2.2.2)).eval
        (compOracle σ) = true ↔
      IsColorCrossSafe S .red (b.toBox σ) ∧ IsColorQuadSafe S .red .ne (b.toBox σ) := by
  classical
  dsimp only
  have hcoords : (b.toBox σ).xMin = (σ b.xMinIdx).x ∧ (b.toBox σ).xMax = (σ b.xMaxIdx).x ∧
      (b.toBox σ).yMin = (σ b.yMinIdx).y ∧ (b.toBox σ).yMax = (σ b.yMaxIdx).y := by
    simp [min_eq_left hbValid.1, max_eq_right hbValid.1, min_eq_left hbValid.2,
      max_eq_right hbValid.2]
  have hmem_S' : ∀ p, p ∈ S' ↔ ∃ i : Fin n, σ i ∈ S' ∧ σ i = p := fun p ↦
    ⟨fun hp ↦ by
      have hpR : p ∈ Set.range σ := by rw [hperm.2]; exact Finset.mem_coe.mpr (hconf.1 hp)
      obtain ⟨i, hi⟩ := hpR; exact ⟨i, hi ▸ hp, hi⟩,
     fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi⟩
  set qs := (neSafetyPhase1M t b).eval (compOracle σ)
  have hqs1 : qs.1 = (neCrossQueries b).1 := by simp [qs, neSafetyPhase1M]
  have hqs2 : qs.2.1 = (neCrossQueries b).2.1 := by simp [qs, neSafetyPhase1M]
  have hqs3 : qs.2.2.1 = (neCrossQueries b).2.2 := by simp [qs, neSafetyPhase1M]
  have hq1 : (∃ i, σ i ∈ S' ∧ qs.1.contains σ i) ↔
      ∃ r ∈ S', (b.toBox σ).mem r ∧ r.color = .red := by
    rw [hqs1]
    simp only [neCrossQueries, CompBoxQuery.contains_iff, Option.some.injEq, forall_eq',
      Bool.false_eq_true, ↓reduceIte, Box.mem_iff, hcoords]
    constructor
    · rintro ⟨i, hi, hc, hx1, hx2, hy1, hy2⟩; exact ⟨σ i, hi, ⟨hx1, hx2, hy1, hy2⟩, hc⟩
    · rintro ⟨r, hr, hB, hc⟩
      obtain ⟨i, hi, rfl⟩ := (hmem_S' r).mp hr
      exact ⟨i, hi, hc, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2⟩
  have hq23 : (¬(∃ i, σ i ∈ S' ∧ qs.2.1.contains σ i) ∧
      ¬(∃ i, σ i ∈ S' ∧ qs.2.2.1.contains σ i)) ↔ IsColorCrossSafe S' .red (b.toBox σ) := by
    rw [hqs2, hqs3]
    simp only [neCrossQueries, CompBoxQuery.contains_iff, Option.some.injEq, forall_eq',
      Bool.false_eq_true, ↓reduceIte, reduceCtorEq, IsEmpty.forall_iff, isColorCrossSafe_iff,
      Box.cross_iff, hcoords]
    constructor
    · rintro ⟨hV, hH⟩ p hp hc
      obtain ⟨i, hi, rfl⟩ := (hmem_S' p).mp hp
      cases hpc : (σ i).color with
      | red => rfl
      | blue =>
        rcases hc with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
        · exact absurd ⟨i, hi, hpc, hx1, hx2, fun _ ↦ trivial, fun _ ↦ trivial⟩ hV
        · exact absurd ⟨i, hi, hpc, fun _ ↦ trivial, fun _ ↦ trivial, hy1, hy2⟩ hH
    · intro hcs
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, hpc, hx1, hx2, _, _⟩
        have := hcs (σ i) hi (Or.inl ⟨hx1, hx2⟩); rw [hpc] at this; exact Color.noConfusion this
      · rintro ⟨i, hi, hpc, _, _, hy1, hy2⟩
        have := hcs (σ i) hi (Or.inr ⟨hy1, hy2⟩); rw [hpc] at this; exact Color.noConfusion this
  have hcross_test : (decide (∃ i, σ i ∈ S' ∧ qs.1.contains σ i) &&
      !decide (∃ i, σ i ∈ S' ∧ qs.2.1.contains σ i) &&
      !decide (∃ i, σ i ∈ S' ∧ qs.2.2.1.contains σ i)) = true ↔
      IsColorCrossSafe S .red (b.toBox σ) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      hq1, and_assoc, hq23]
    exact isColorCrossSafe_iff_conforms hgp hconf hBne
  unfold neSafetyPhase2M
  by_cases hcs : IsColorCrossSafe S .red (b.toBox σ)
  · have ht : (decide (∃ i, σ i ∈ S' ∧ qs.1.contains σ i) &&
        !decide (∃ i, σ i ∈ S' ∧ qs.2.1.contains σ i) &&
        !decide (∃ i, σ i ∈ S' ∧ qs.2.2.1.contains σ i)) = true := hcross_test.mpr hcs
    simp only [ht, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
    have hxL_red : (σ b.xMaxIdx).color = .red :=
      hcs (σ b.xMaxIdx) (hperm.mem b.xMaxIdx)
        (Or.inl ⟨by linarith [hcoords.1], by linarith [hcoords.2.1]⟩)
    have hyL_red : (σ b.yMaxIdx).color = .red :=
      hcs (σ b.yMaxIdx) (hperm.mem b.yMaxIdx)
        (Or.inr ⟨by linarith [hcoords.2.2.1], by linarith [hcoords.2.2.2]⟩)
    have hfl := findCornerLeafM_spec hperm hwf (yL := b.yMaxIdx) hxL_red
    let inEff (i : Fin n) : Prop :=
      σ i ∈ S' ∨ ¬(∃ C b' c', t.InLeaf i C b' c' ∧ CornerBox σ b.xMaxIdx b.yMaxIdx b' ∧
        InLowerRange σ b.xMaxIdx b.yMaxIdx (σ i))
    have hEff_nc : ∀ i C b' c', t.InLeaf i C b' c' →
        ¬CornerBox σ b.xMaxIdx b.yMaxIdx b' → inEff i := fun i C b' c' hL hnc ↦
      Or.inr fun ⟨C2, b2, c2, hL2, hc2, _⟩ ↦ by
        obtain ⟨_, rfl, _⟩ := hwf.inLeaf_unique hperm hL hL2; exact hnc hc2
    have hEff_c : ∀ C b' c', (∃ i, t.InLeaf i C b' c') →
        CornerBox σ b.xMaxIdx b.yMaxIdx b' →
        (decide (∃ i, σ i ∈ S' ∧ qs.2.2.2.contains σ i) = true ↔
          ∃ i ∈ C, inEff i ∧ InLowerRange σ b.xMaxIdx b.yMaxIdx (σ i)) := by
      intro C b' c' ⟨i0, hi0⟩ hc'
      simp only [decide_eq_true_eq]
      have hqs4 : qs.2.2.2 =
          ((findCornerLeafM b.xMaxIdx b.yMaxIdx t).eval (compOracle σ)).getD qs.1 := by
        simp [qs, neSafetyPhase1M]
      cases hfc : (findCornerLeafM b.xMaxIdx b.yMaxIdx t).eval (compOracle σ) with
      | none => rw [hfc] at hfl; exact absurd hc' (hfl i0 C b' c' hi0)
      | some q4 =>
        rw [hfc] at hfl hqs4; simp only [Option.getD_some] at hqs4
        obtain ⟨C0, b0, ⟨_, _⟩, _, huniq, hcont⟩ := hfl
        obtain ⟨rfl, rfl, rfl⟩ := huniq i0 C b' c' hi0 hc'
        rw [hqs4]
        constructor
        · rintro ⟨i, hiS', hqi⟩
          obtain ⟨hiC, hiRL⟩ := (hcont i).mp hqi
          exact ⟨i, hiC, Or.inl hiS', hiRL⟩
        · rintro ⟨i, hiC, hiE, hiRL⟩
          refine ⟨i, ?_, (hcont i).mpr ⟨hiC, hiRL⟩⟩
          rcases hiE with hiS' | hno
          · exact hiS'
          · exfalso
            exact hno ⟨C, b', .red, inLeaf_of_mem_same_leaf hwf hi0 hiC, hc', hiRL⟩
    have hqspec := queryCrossSafetyTreeM_spec hgp hperm hwf hxL_red hyL_red
      (xU := none) (yU := none) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) hEff_nc hEff_c
    set S'' : Finset ColoredPoint := S.filter (fun p ↦ ∃ i : Fin n, σ i = p ∧ inEff i)
    have hconf'' : ConformsWith S'' S := by
      refine ⟨Finset.filter_subset _ _, fun p hp ↦ Finset.mem_filter.mpr ⟨hp.1, ?_⟩⟩
      obtain ⟨i, hiS', rfl⟩ := (hmem_S' p).mp (hconf.2 p hp)
      exact ⟨i, rfl, Or.inl hiS'⟩
    have hBne'' : ∃ p ∈ S'', (b.toBox σ).mem p := by
      obtain ⟨p, hpS', hpB⟩ := hBne
      obtain ⟨i, hiS', rfl⟩ := (hmem_S' p).mp hpS'
      exact ⟨σ i, Finset.mem_filter.mpr ⟨hconf.1 hiS', i, rfl, Or.inl hiS'⟩, hpB⟩
    have hP_eq : effPointSet σ t inEff b.xMaxIdx b.yMaxIdx none none =
        S''.filter ((b.toBox σ).quadrant .ne) := by
      ext q
      simp only [mem_effPointSet, Finset.mem_filter, S'', Box.quadrant_ne_iff, hcoords,
        inLowerRange_iff, inUpperRange_iff, reduceCtorEq, IsEmpty.forall_iff]
      constructor
      · rintro ⟨i, _, rfl, hiE, hRL, _, _⟩
        exact ⟨⟨hperm.mem i, i, rfl, hiE⟩, hRL⟩
      · rintro ⟨⟨_, i, rfl, hiE⟩, hRL⟩
        exact ⟨i, (hwf.mem_pts_iff i).mpr
          ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h),
           (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩,
          rfl, hiE, hRL, fun _ ↦ trivial, fun _ ↦ trivial⟩
    rw [Option.isNone_iff_eq_none, hqspec.2.2.2.2.1, hP_eq,
      ← isColorQuadSafe_ne_iff_conforms hgp hconf'' hBne'' hcs]
    simp only [hcs, true_and, isColorQuadSafe_iff, mem_quadMinimalSet_iff, isQuadMinimalIn_iff,
      Quad.dominates_ne_iff]
    constructor
    · intro h q hq; cases hc : q.color with
      | red => rfl
      | blue => exact absurd hc (h q hq.1 hq)
    · intro h q hq hm hblue; have := h q hm; rw [hblue] at this; exact Color.noConfusion this
  · have hf : (decide (∃ i, σ i ∈ S' ∧ qs.1.contains σ i) &&
        !decide (∃ i, σ i ∈ S' ∧ qs.2.1.contains σ i) &&
        !decide (∃ i, σ i ∈ S' ∧ qs.2.2.1.contains σ i)) = false :=
      Bool.eq_false_iff.mpr (fun ht ↦ hcs (hcross_test.mp ht))
    simp only [hf, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, hcs, false_and]

/-- **Corollary `cor:ne-safety-test`** (`main.tex:545-553`): testing red-`NE`-safety of a box `b`
containing a point of `S` via `neSafetyPhase1M` + `neSafetyPhase2M` on a cross-safety tree `t`,
using `O(√n log(n + 2))` comparisons and `4` orthogonal range-emptiness tests on `S`. -/
theorem cor_ne_safety_test {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {t : CrossSafetyTree n} (hwf : t.WellFormed σ S .univ .x)
    {b : PointBox n}
    (hbValid : (σ b.xMinIdx).x ≤ (σ b.xMaxIdx).x ∧ (σ b.yMinIdx).y ≤ (σ b.yMaxIdx).y)
    (hBne : ∃ p ∈ S, (b.toBox σ).mem p) :
    let qs := (neSafetyPhase1M t b).eval (compOracle σ)
    let ans (q : CompBoxQuery n) : Bool := by
      classical exact decide (∃ i : Fin n, q.contains σ i)
    ((neSafetyPhase2M t b (ans qs.1) (ans qs.2.1) (ans qs.2.2.1) (ans qs.2.2.2)).eval
        (compOracle σ) = true ↔
      IsColorCrossSafe S .red (b.toBox σ) ∧ IsColorQuadSafe S .red .ne (b.toBox σ)) ∧
    ((neSafetyPhase1M t b).countQueries (compOracle σ) : ℝ) +
      ((neSafetyPhase2M t b (ans qs.1) (ans qs.2.1) (ans qs.2.2.1) (ans qs.2.2.2)).countQueries
        (compOracle σ) : ℝ) ≤
      (Nat.clog 2 n : ℝ) + 4 + 31 * Real.sqrt (n : ℝ) * (2 * (Nat.log 2 n : ℝ) + 10) := by
  classical
  have hconf : ConformsWith S S := ⟨Finset.Subset.refl S, fun _ hp ↦ hp.1⟩
  have hspec := lemma_cross_safety_tree_conform hgp hperm hconf hwf hbValid hBne
  simp only [hperm.mem, true_and] at hspec
  refine ⟨hspec, ?_⟩
  dsimp only
  have h1 := (theorem_query_cross_safety_tree hwf b.xMaxIdx b.yMaxIdx none none false).2
  have h2 := (theorem_query_cross_safety_tree hwf b.xMaxIdx b.yMaxIdx none none
    (decide (∃ i, ((neSafetyPhase1M t b).eval (compOracle σ)).2.2.2.contains σ i))).1
  have hp1 : (neSafetyPhase1M t b).countQueries (compOracle σ) ≤ Nat.clog 2 n + 4 := by
    simpa [neSafetyPhase1M] using h1
  have hp2 : ∀ a1 a2 a3, ((neSafetyPhase2M t b a1 a2 a3
      (decide (∃ i, ((neSafetyPhase1M t b).eval (compOracle σ)).2.2.2.contains σ i))).countQueries
      (compOracle σ) : ℝ) ≤ 31 * Real.sqrt (n : ℝ) * (2 * (Nat.log 2 n : ℝ) + 10) := by
    intro a1 a2 a3
    unfold neSafetyPhase2M
    split_ifs
    · simpa using h2
    · simp only [FreeM.countQueries_pure, CharP.cast_eq_zero]; positivity
  have hp2' := hp2
    (decide (∃ i, ((neSafetyPhase1M t b).eval (compOracle σ)).1.contains σ i))
    (decide (∃ i, ((neSafetyPhase1M t b).eval (compOracle σ)).2.1.contains σ i))
    (decide (∃ i, ((neSafetyPhase1M t b).eval (compOracle σ)).2.2.1.contains σ i))
  have hp1R : ((neSafetyPhase1M t b).countQueries (compOracle σ) : ℝ) ≤ (Nat.clog 2 n : ℝ) + 4 := by
    exact_mod_cast hp1
  linarith

/-! ### 8-orientation `CrossSafetyForest` wrapper for full `IsSafe` testing -/

/-- Collection of all 8 cross-safety trees (4 quadrants × 2 colors) for full box safety testing. -/
@[ext] structure CrossSafetyForest (n : ℕ) : Type where
  /-- Cross-safety tree for `(qd, flipCol)` (`flipCol = false` tests red, `true` tests blue). -/
  trees : Quad → Bool → CrossSafetyTree n

/-- Well-formedness of all 8 cross-safety trees in a forest. -/
@[expose] def CrossSafetyForest.WellFormed {n : ℕ} (σ : Fin n → ColoredPoint)
    (S : Finset ColoredPoint) (f : CrossSafetyForest n) : Prop :=
  ∀ (qd : Quad) (flipCol : Bool),
    (f.trees qd flipCol).WellFormed (transformPt qd flipCol ∘ σ)
      (transformSet qd flipCol S) .univ .x

/-- Reflects a `PointBox` under quadrant `qd`. -/
@[expose] def PointBox.reflect {n : ℕ} (qd : Quad) (b : PointBox n) : PointBox n :=
  match qd with
  | .ne => b
  | .nw => ⟨b.xMaxIdx, b.xMinIdx, b.yMinIdx, b.yMaxIdx⟩
  | .se => ⟨b.xMinIdx, b.xMaxIdx, b.yMaxIdx, b.yMinIdx⟩
  | .sw => ⟨b.xMaxIdx, b.xMinIdx, b.yMaxIdx, b.yMinIdx⟩

theorem PointBox.toBox_reflect {n : ℕ} (qd : Quad) (flipCol : Bool) (σ : Fin n → ColoredPoint)
    (b : PointBox n)
    (hb : (σ b.xMinIdx).x ≤ (σ b.xMaxIdx).x ∧ (σ b.yMinIdx).y ≤ (σ b.yMaxIdx).y) :
    (b.reflect qd).toBox (transformPt qd flipCol ∘ σ) = (b.toBox σ).reflect qd ∧
    ((transformPt qd flipCol (σ (b.reflect qd).xMinIdx)).x ≤
      (transformPt qd flipCol (σ (b.reflect qd).xMaxIdx)).x ∧
     (transformPt qd flipCol (σ (b.reflect qd).yMinIdx)).y ≤
      (transformPt qd flipCol (σ (b.reflect qd).yMaxIdx)).y) := by
  have hx : -(σ b.xMaxIdx).x ≤ -(σ b.xMinIdx).x := neg_le_neg hb.1
  have hy : -(σ b.yMaxIdx).y ≤ -(σ b.yMinIdx).y := neg_le_neg hb.2
  cases qd
  · exact ⟨by ext <;> simp [PointBox.reflect], by simp [PointBox.reflect, hb.1, hb.2]⟩
  · exact ⟨by ext <;> simp [PointBox.reflect, min_eq_left hb.1, max_eq_right hb.1,
      min_eq_left hx, max_eq_right hx], by simp [PointBox.reflect, hb.1, hb.2]⟩
  · exact ⟨by ext <;> simp [PointBox.reflect, min_eq_left hb.2, max_eq_right hb.2,
      min_eq_left hy, max_eq_right hy], by simp [PointBox.reflect, hb.1, hb.2]⟩
  · exact ⟨by ext <;> simp [PointBox.reflect, min_eq_left hb.1, max_eq_right hb.1,
      min_eq_left hb.2, max_eq_right hb.2, min_eq_left hx, max_eq_right hx,
      min_eq_left hy, max_eq_right hy], by simp [PointBox.reflect, hb.1, hb.2]⟩

/-- Canonical list of the 8 `(Quad, Bool)` orientations. -/
@[expose] def allOrientations : List (Quad × Bool) :=
  [(.ne, false), (.nw, false), (.se, false), (.sw, false),
   (.ne, true),  (.nw, true),  (.se, true),  (.sw, true)]

/-- Phase 1 of testing full `IsSafe` on a `PointBox`: emits exactly `32` orthogonal
range-emptiness queries (`4` per orientation). -/
@[expose] def boxSafePhase1M {n : ℕ} (f : CrossSafetyForest n) (b : PointBox n) :
    FreeM (CompOp n) (List (CompBoxQuery n)) :=
  allOrientations.foldr (fun (qd, fc) accM ↦ do
    let qs ← transformCompM qd (neSafetyPhase1M (f.trees qd fc) (b.reflect qd))
    let rest ← accM
    pure ([transformBoxQuery qd fc qs.1, transformBoxQuery qd fc qs.2.1,
      transformBoxQuery qd fc qs.2.2.1, transformBoxQuery qd fc qs.2.2.2] ++ rest)) (pure [])

/-- Recursive Phase 2 evaluator for `boxSafePhase2M`, combining per-orientation query outcomes
into `(redSafe, blueSafe)`. -/
@[expose] def boxSafePhase2MGo {n : ℕ} (f : CrossSafetyForest n) (b : PointBox n) :
    List (Quad × Bool) → List Bool → FreeM (CompOp n) (Bool × Bool)
  | [], _ => pure (true, true)
  | (qd, fc) :: rest, a1 :: a2 :: a3 :: a4 :: arest => do
      let ok ← transformCompM qd
        (neSafetyPhase2M (f.trees qd fc) (b.reflect qd) a1 a2 a3 a4)
      let (redOk, blueOk) ← boxSafePhase2MGo f b rest arest
      pure (if fc then (redOk, blueOk && ok) else (redOk && ok, blueOk))
  | _ :: _, _ => pure (false, false)

/-- Phase 2 of testing full `IsSafe` on a `PointBox` given its `32` query answers. -/
@[expose] def boxSafePhase2M {n : ℕ} (f : CrossSafetyForest n) (b : PointBox n)
    (ans : List Bool) : FreeM (CompOp n) Bool := do
  let (redOk, blueOk) ← boxSafePhase2MGo f b allOrientations ans
  pure (redOk || blueOk)

theorem boxSafePhase1M_length {n : ℕ} (σ : Fin n → ColoredPoint) (f : CrossSafetyForest n)
    (b : PointBox n) :
    ((boxSafePhase1M f b).eval (compOracle σ)).length = 32 := by
  simp [boxSafePhase1M, allOrientations]

theorem boxSafePhase1M_countQueries_le {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {f : CrossSafetyForest n} (hf : f.WellFormed σ S)
    (b : PointBox n) :
    (boxSafePhase1M f b).countQueries (compOracle σ) ≤ 8 * (Nat.clog 2 n + 4) := by
  have h1 : ∀ qd fc,
      (transformCompM qd (neSafetyPhase1M (f.trees qd fc) (b.reflect qd))).countQueries
      (compOracle σ) ≤ Nat.clog 2 n + 4 := fun qd fc ↦ by
    rw [countQueries_transformCompM qd fc σ]
    have hwf := hf qd fc
    have h := (theorem_query_cross_safety_tree hwf
      (b.reflect qd).xMaxIdx (b.reflect qd).yMaxIdx none none false).2
    simpa [neSafetyPhase1M] using h
  simp only [boxSafePhase1M, allOrientations, List.foldr_cons, List.foldr_nil,
    FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have := h1 .ne false; have := h1 .nw false; have := h1 .se false; have := h1 .sw false
  have := h1 .ne true; have := h1 .nw true; have := h1 .se true; have := h1 .sw true
  omega

theorem boxSafePhase2M_countQueries_le {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} {f : CrossSafetyForest n} (hf : f.WellFormed σ S)
    (b : PointBox n) (ans : List Bool) :
    ((boxSafePhase2M f b ans).countQueries (compOracle σ) : ℝ) ≤
      248 * Real.sqrt (n : ℝ) * (2 * (Nat.log 2 n : ℝ) + 10) := by
  have h1 : ∀ qd fc a1 a2 a3 a4,
      ((transformCompM qd
        (neSafetyPhase2M (f.trees qd fc) (b.reflect qd) a1 a2 a3 a4)).countQueries
          (compOracle σ) : ℝ) ≤
        31 * Real.sqrt (n : ℝ) * (2 * (Nat.log 2 n : ℝ) + 10) := fun qd fc a1 a2 a3 a4 ↦ by
    rw [countQueries_transformCompM qd fc σ]
    unfold neSafetyPhase2M
    split_ifs
    · simpa using (theorem_query_cross_safety_tree (hf qd fc)
        (b.reflect qd).xMaxIdx (b.reflect qd).yMaxIdx none none a4).1
    · simp only [FreeM.countQueries_pure, CharP.cast_eq_zero]; positivity
  have hgo : ∀ (orients : List (Quad × Bool)) (as : List Bool),
      ((boxSafePhase2MGo f b orients as).countQueries (compOracle σ) : ℝ) ≤
        (orients.length : ℝ) * (31 * Real.sqrt (n : ℝ) * (2 * (Nat.log 2 n : ℝ) + 10)) := by
    intro orients
    induction orients with
    | nil => intro as; simp [boxSafePhase2MGo]
    | cons o rest ih =>
      intro as
      rcases o with ⟨qd, fc⟩
      match as with
      | a1 :: a2 :: a3 :: a4 :: arest =>
        simp only [boxSafePhase2MGo, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
          List.length_cons, Nat.cast_add, Nat.cast_one]
        have hhd := h1 qd fc a1 a2 a3 a4
        have htl := ih arest
        linarith
      | [] | [_] | [_, _] | [_, _, _] =>
        simp only [boxSafePhase2MGo, FreeM.countQueries_pure, Nat.cast_zero]
        positivity
  have hmain := hgo allOrientations ans
  simp only [boxSafePhase2M, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have hlen : (allOrientations.length : ℝ) = 8 := by norm_num [allOrientations]
  rw [hlen] at hmain
  linarith

/-- Full 8-orientation safety-test correctness on any conforming subset `S' ⊆ S` with
`S' ∩ B ≠ ∅`. -/
theorem boxSafe_spec {n : ℕ} {σ : Fin n → ColoredPoint} {S S' : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) (hconf : ConformsWith S' S)
    {f : CrossSafetyForest n} (hf : f.WellFormed σ S) {b : PointBox n}
    (hbValid : (σ b.xMinIdx).x ≤ (σ b.xMaxIdx).x ∧ (σ b.yMinIdx).y ≤ (σ b.yMaxIdx).y)
    (hBne : ∃ p ∈ S', (b.toBox σ).mem p) :
    let qs := (boxSafePhase1M f b).eval (compOracle σ)
    let ans := qs.map (fun q ↦ by classical exact decide (∃ i : Fin n, σ i ∈ S' ∧ q.contains σ i))
    (boxSafePhase2M f b ans).eval (compOracle σ) = true ↔ IsSafe S (b.toBox σ) := by
  classical
  dsimp only
  have horient : ∀ qd fc,
      let qs0 := (transformCompM qd (neSafetyPhase1M (f.trees qd fc) (b.reflect qd))).eval
        (compOracle σ)
      let a (q : CompBoxQuery n) : Bool :=
        decide (∃ i : Fin n, σ i ∈ S' ∧ (transformBoxQuery qd fc q).contains σ i)
      (transformCompM qd (neSafetyPhase2M (f.trees qd fc) (b.reflect qd)
        (a qs0.1) (a qs0.2.1) (a qs0.2.2.1) (a qs0.2.2.2))).eval (compOracle σ) = true ↔
      (IsColorCrossSafe S (if fc then .blue else .red) (b.toBox σ) ∧
       IsColorQuadSafe S (if fc then .blue else .red) qd (b.toBox σ)) := by
    intro qd fc
    dsimp only
    rw [eval_transformCompM qd fc σ, eval_transformCompM qd fc σ]
    have ha : ∀ q : CompBoxQuery n,
        (decide (∃ i : Fin n, σ i ∈ S' ∧ (transformBoxQuery qd fc q).contains σ i)) =
        (decide (∃ i : Fin n, (transformPt qd fc ∘ σ) i ∈ transformSet qd fc S' ∧
          q.contains (transformPt qd fc ∘ σ) i)) := fun q ↦ by
      congr 1; ext
      exact exists_congr fun i ↦ and_congr
        (by simp [mem_transformSet, transformPt_involutive])
        (contains_transformBoxQuery qd fc σ q i)
    rw [ha, ha, ha, ha]
    have htr := PointBox.toBox_reflect qd fc σ b hbValid
    have hBne' : ∃ p ∈ transformSet qd fc S',
        ((b.reflect qd).toBox (transformPt qd fc ∘ σ)).mem p := by
      obtain ⟨p, hpS', hpB⟩ := hBne
      exact ⟨transformPt qd fc p,
        mem_transformSet.mpr (by simpa only [transformPt_involutive] using hpS'),
        by rw [htr.1]; exact (transformPt_boxMem qd fc (b.toBox σ) p).mpr hpB⟩
    have hlem := lemma_cross_safety_tree_conform
      (transformPt_isGeneralPosition qd fc hgp)
      (transformPt_isPermutationOf qd fc hperm)
      (transformPt_conformsWith qd fc hconf)
      (hf qd fc) htr.2 hBne'
    dsimp only at hlem
    rw [hlem, htr.1, transformPt_isColorCrossSafe, transformPt_isColorQuadSafe]
  simp only [boxSafePhase1M, boxSafePhase2M, allOrientations, List.foldr_cons, List.foldr_nil,
    FreeM.eval_bind, FreeM.eval_pure, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, boxSafePhase2MGo, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true, horient]
  simp only [isSafe_iff, isColorSafe_iff]
  constructor
  · rintro (⟨⟨⟨hsw, hse⟩, hnw⟩, hne⟩ | ⟨⟨⟨hsw, hse⟩, hnw⟩, hne⟩)
    · left; refine ⟨hne.1, fun qd ↦ ?_⟩
      cases qd <;> [exact hne.2; exact hnw.2; exact hse.2; exact hsw.2]
    · right; refine ⟨hne.1, fun qd ↦ ?_⟩
      cases qd <;> [exact hne.2; exact hnw.2; exact hse.2; exact hsw.2]
  · rintro (⟨hc, hq⟩ | ⟨hc, hq⟩)
    · exact Or.inl ⟨⟨⟨⟨hc, hq .sw⟩, ⟨hc, hq .se⟩⟩, ⟨hc, hq .nw⟩⟩, ⟨hc, hq .ne⟩⟩
    · exact Or.inr ⟨⟨⟨⟨hc, hq .sw⟩, ⟨hc, hq .se⟩⟩, ⟨hc, hq .nw⟩⟩, ⟨hc, hq .ne⟩⟩

end Papers.arxiv_2106_05638
