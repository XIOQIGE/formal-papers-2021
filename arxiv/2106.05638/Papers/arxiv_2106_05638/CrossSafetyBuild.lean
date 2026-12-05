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

public import Papers.arxiv_2106_05638.CKDTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_05638.DirectSweep
import Papers.arxiv_2106_05638.Geometry

/-!
# Monochromatic Slab Preprocessing and Cross-Safety Tree Construction (`main.tex:602-619`)

Formalizes:
- Lemma (`main.tex:602-604`): 1D monochromatic slab preprocessing (`buildSlabIdM`) in
  `O(n (H(S) + 1))` comparisons, enabling `O(|S_k|)` (zero-comparison) vertical and horizontal
  monochromatic-slab tests.
- Theorem (`main.tex:613-615`): constructing a well-formed `CrossSafetyTree` in
  `O(n (H(S) + 1))` comparisons (`buildCrossSafetyTreeM`) via `CKDTree` + bottom-up decoration.
- Full 8-orientation `CrossSafetyForest` construction (`buildCrossSafetyForestM`) in
  `O(n (H(S) + 1))` comparisons.
-/

namespace Papers.arxiv_2106_05638

open Cslib

public section

/-! ### 1D monochromatic slab preprocessing (`Lemma @ main.tex:602-604`) -/

/-- Box `B` is monochromatic on the `ax`-slab spanning its `ax`-projection: every point of `S`
whose `ax`-coordinate lies in `[B.min ax, B.max ax]` has the same color. -/
@[expose] def IsAxisSlabMono (ax : Axis) (S : Finset ColoredPoint) (B : Box) : Prop :=
  ∃ c : Color, ∀ p ∈ S,
    (match ax with | .x => B.xMin ≤ p.x ∧ p.x ≤ B.xMax | .y => B.yMin ≤ p.y ∧ p.y ≤ B.yMax) →
    p.color = c

/-- Pure test checking whether all indices in `xs` share the same color. -/
@[expose] def isMonoList {n : ℕ} (colors : Fin n → Color) : List (Fin n) → Bool
  | [] => true
  | a :: rest => rest.all (fun i ↦ colors i == colors a)

/-- Recursive scan helper for `assignSlabIds`, assigning maximal monochromatic slab IDs across
an ordered list of monochromatic 1D leaves. -/
@[expose] def assignSlabIdsGo {n : ℕ} (colors : Fin n → Color) :
    List (List (Fin n)) → ℕ → Option Color → (Fin n → ℕ) → (Fin n → ℕ)
  | [], _, _, f => f
  | [] :: rest, cur, prev, f => assignSlabIdsGo colors rest cur prev f
  | (a :: xs) :: rest, cur, prev, f =>
      let c := colors a
      let cur' := if prev == some c then cur else cur + 1
      let f' := fun i ↦ if i ∈ (a :: xs) then cur' else f i
      assignSlabIdsGo colors rest cur' (some c) f'

/-- Assigns maximal monochromatic 1D slab IDs by a single left-to-right scan over the ordered
monochromatic leaves of a 1D `IsAxisSlabMono`-kd-tree. -/
@[expose] def assignSlabIds {n : ℕ} (colors : Fin n → Color) (leaves : List (List (Fin n))) :
    Fin n → ℕ :=
  assignSlabIdsGo colors leaves 0 none (fun _ ↦ 0)

/-- Comparison-based preprocessing building the maximal monochromatic slab ID map along axis `ax`
in `O(n (H(S) + 1))` comparisons (`main.tex:602-604`). -/
@[expose] def buildSlabIdM {n : ℕ} (hn : 0 < n) (ax : Axis) (colors : Fin n → Color) :
    FreeM (CompOp n) (Fin n → ℕ) := do
  let t ← buildCKDTreeM false (fun xs ↦ pure (isMonoList colors xs)) (fun _ ↦ pure ())
    ⟨0, hn⟩ n ax (List.finRange n)
  pure (assignSlabIds colors t.leaves)

private def KDCell.IsAxisOnly (ax : Axis) (cell : KDCell) : Prop :=
  match ax with
  | .x => cell.yLo = none ∧ cell.yHi = none
  | .y => cell.xLo = none ∧ cell.xHi = none

private theorem KDCell.isAxisOnly_splitLeft {ax : Axis} {cell : KDCell}
    (h : cell.IsAxisOnly ax) (c : ℝ) : (cell.splitLeft ax c).IsAxisOnly ax := by
  cases ax <;> simpa [KDCell.IsAxisOnly] using h

private theorem KDCell.isAxisOnly_splitRight {ax : Axis} {cell : KDCell}
    (h : cell.IsAxisOnly ax) (c : ℝ) : (cell.splitRight ax c).IsAxisOnly ax := by
  cases ax <;> simpa [KDCell.IsAxisOnly] using h

private theorem KDCell.mem_between_of_isAxisOnly {ax : Axis} {cell : KDCell}
    (h : cell.IsAxisOnly ax) {p₁ p₂ q : ColoredPoint}
    (h1 : cell.mem p₁) (h2 : cell.mem p₂)
    (hlo : p₁.coord ax ≤ q.coord ax) (hhi : q.coord ax ≤ p₂.coord ax) : cell.mem q := by
  cases ax with
  | x =>
    simp only [KDCell.IsAxisOnly] at h
    simp only [KDCell.mem_iff, ColoredPoint.coord_x] at h1 h2 hlo hhi ⊢
    exact ⟨fun a ha ↦ le_trans (h1.1 a ha) hlo, fun b hb ↦ lt_of_le_of_lt hhi (h2.2.1 b hb),
      (fun a ha ↦ by rw [h.1] at ha; exact nomatch ha),
      (fun b hb ↦ by rw [h.2] at hb; exact nomatch hb)⟩
  | y =>
    simp only [KDCell.IsAxisOnly] at h
    simp only [KDCell.mem_iff, ColoredPoint.coord_y] at h1 h2 hlo hhi ⊢
    exact ⟨(fun a ha ↦ by rw [h.1] at ha; exact nomatch ha),
      (fun b hb ↦ by rw [h.2] at hb; exact nomatch hb),
      fun a ha ↦ le_trans (h1.2.2.1 a ha) hlo, fun b hb ↦ lt_of_le_of_lt hhi (h2.2.2.2 b hb)⟩

private theorem isMonoList_iff_isAxisSlabMono {n : ℕ} (ax : Axis) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S) {cell : KDCell}
    (haxOnly : cell.IsAxisOnly ax) {xs : List (Fin n)} (hne : xs ≠ [])
    (hmem : ∀ i : Fin n, i ∈ xs ↔ cell.mem (σ i)) {bb : PointBox n} (hbt : bb.IsTightFor σ xs) :
    isMonoList (fun i ↦ (σ i).color) xs = true ↔ IsAxisSlabMono ax S (bb.toBox σ) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    obtain ⟨hx1, hx2, hy1, hy2⟩ := PointBox.toBox_coords hbt
    simp only [isMonoList, List.all_eq_true, beq_iff_eq]
    constructor
    · intro hall
      refine ⟨(σ a).color, fun p hp hslab ↦ ?_⟩
      have hpR : p ∈ Set.range σ := by rw [hperm.2]; exact Finset.mem_coe.mpr hp
      obtain ⟨k, rfl⟩ := hpR
      have hk_mem : k ∈ a :: rest := by
        rw [hmem k]
        cases ax with
        | x =>
          rw [hx1, hx2] at hslab
          exact KDCell.mem_between_of_isAxisOnly haxOnly
            ((hmem _).mp hbt.1) ((hmem _).mp hbt.2.1) hslab.1 hslab.2
        | y =>
          rw [hy1, hy2] at hslab
          exact KDCell.mem_between_of_isAxisOnly haxOnly
            ((hmem _).mp hbt.2.2.1) ((hmem _).mp hbt.2.2.2.1) hslab.1 hslab.2
      rcases List.mem_cons.mp hk_mem with rfl | hk_rest
      · rfl
      · exact hall k hk_rest
    · rintro ⟨c, hc⟩ i hi
      have h1 : (σ a).color = c := hc (σ a) (hperm.mem a) (by
        have hba := hbt.2.2.2.2 a List.mem_cons_self
        cases ax <;> [exact ⟨hx1 ▸ hba.1, hx2 ▸ hba.2.1⟩;
          exact ⟨hy1 ▸ hba.2.2.1, hy2 ▸ hba.2.2.2⟩])
      have h2 : (σ i).color = c := hc (σ i) (hperm.mem i) (by
        have hbi := hbt.2.2.2.2 i (List.mem_cons_of_mem a hi)
        cases ax <;> [exact ⟨hx1 ▸ hbi.1, hx2 ▸ hbi.2.1⟩;
          exact ⟨hy1 ▸ hbi.2.2.1, hy2 ▸ hbi.2.2.2⟩])
      rw [h1, h2]

private theorem buildCKDTreeM_1d_spec {n : ℕ} (ax : Axis) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    (d : Fin n) :
    ∀ (fuel : ℕ) (cell : KDCell) (xs : List (Fin n)),
      cell.IsAxisOnly ax → xs.Nodup → xs ≠ [] → xs.length ≤ fuel + 1 →
      (∀ i : Fin n, i ∈ xs ↔ cell.mem (σ i)) →
      ((buildCKDTreeM false (fun ys ↦ pure (isMonoList (fun i ↦ (σ i).color) ys))
        (fun _ ↦ pure ()) d fuel ax xs).eval (compOracle σ)).WellFormed
        false σ (IsAxisSlabMono ax S) cell ax := by
  intro fuel
  induction fuel with
  | zero =>
    intro cell xs _ hnd hne hlen hmem
    simp only [buildCKDTreeM_zero, FreeM.eval_bind, FreeM.eval_pure, CKDTree.wellFormed_leaf_iff]
    exact ⟨hnd, hne, hmem, computePointBoxM_spec σ hne d, Or.inl (by omega)⟩
  | succ fuel ih =>
    intro cell xs haxOnly hnd hne hlen hmem
    simp only [buildCKDTreeM_succ, FreeM.eval_bind]
    have hbt := computePointBoxM_spec σ hne d
    by_cases hle1 : xs.length ≤ 1
    · simp only [hle1, ↓reduceIte, FreeM.eval_pure, CKDTree.wellFormed_leaf_iff]
      exact ⟨hnd, hne, hmem, hbt, Or.inl trivial⟩
    · simp only [hle1, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
      have hlen2 : 2 ≤ xs.length := by omega
      cases hstop : isMonoList (fun i ↦ (σ i).color) xs with
      | true =>
        simp only [↓reduceIte, FreeM.eval_pure, CKDTree.wellFormed_leaf_iff]
        exact ⟨hnd, hne, hmem, hbt,
          Or.inr ((isMonoList_iff_isAxisSlabMono ax hperm haxOnly hne hmem hbt).mp hstop)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
        have hnotC : ¬IsAxisSlabMono ax S (((computePointBoxM xs d).eval (compOracle σ)).toBox σ) :=
          fun hC ↦ Bool.false_ne_true
            (hstop.symm.trans
              ((isMonoList_iff_isAxisSlabMono ax hperm haxOnly hne hmem hbt).mpr hC))
        have hpm := partitionMedianM_spec ax hgp hperm hne hnd d
        dsimp only at hpm
        set res := (partitionMedianM ax xs d).eval (compOracle σ)
        have hlenL : res.2.1.length = xs.length / 2 := hpm.2.2.1
        have hlenR : res.2.2.length = xs.length - xs.length / 2 := hpm.2.2.2.1
        have hnd_app : (res.2.1 ++ res.2.2).Nodup := hpm.2.1.nodup_iff.mpr hnd
        have hndL : res.2.1.Nodup := (List.nodup_append.mp hnd_app).1
        have hndR : res.2.2.Nodup := (List.nodup_append.mp hnd_app).2.1
        have hneL : res.2.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hneR : res.2.2 ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hmemL : ∀ i : Fin n, i ∈ res.2.1 ↔
            (cell.splitLeft ax ((σ res.1).coord ax)).mem (σ i) := fun i ↦ by
          rw [KDCell.mem_splitLeft, ← hmem i]
          constructor
          · intro hi; exact ⟨hpm.2.1.subset (List.mem_append_left _ hi), hpm.2.2.2.2.1 i hi⟩
          · rintro ⟨hi, hlt⟩
            rcases List.mem_append.mp (hpm.2.1.symm.subset hi) with hiL | hiR
            · exact hiL
            · exact absurd (hpm.2.2.2.2.2.1 i hiR) (not_le.mpr hlt)
        have hmemR : ∀ i : Fin n, i ∈ res.2.2 ↔
            (cell.splitRight ax ((σ res.1).coord ax)).mem (σ i) := fun i ↦ by
          rw [KDCell.mem_splitRight, ← hmem i]
          constructor
          · intro hi; exact ⟨hpm.2.1.subset (List.mem_append_right _ hi), hpm.2.2.2.2.2.1 i hi⟩
          · rintro ⟨hi, hge⟩
            rcases List.mem_append.mp (hpm.2.1.symm.subset hi) with hiL | hiR
            · exact absurd (hpm.2.2.2.2.1 i hiL) (not_lt.mpr hge)
            · exact hiR
        have hlWF := ih _ res.2.1 (KDCell.isAxisOnly_splitLeft haxOnly _)
          hndL hneL (by omega) hmemL
        have hrWF := ih _ res.2.2 (KDCell.isAxisOnly_splitRight haxOnly _)
          hndR hneR (by omega) hmemR
        have hpts_eq : ∀ (xs' : List (Fin n)),
            ((buildCKDTreeM false (fun ys ↦ pure (isMonoList (fun i ↦ (σ i).color) ys))
              (fun _ ↦ pure ()) d fuel ax xs').eval (compOracle σ)).pts = xs' := by
          intro xs'
          cases fuel with
          | zero => simp [buildCKDTreeM_zero]
          | succ f' =>
            simp only [buildCKDTreeM_succ, FreeM.eval_bind]
            by_cases h1 : xs'.length ≤ 1
            · simp [h1]
            · simp only [h1, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
              cases isMonoList (fun i ↦ (σ i).color) xs' <;> simp
        refine ⟨hnd, hne, hmem, hbt, rfl, hnotC, ?_, ?_, hlWF, hrWF⟩
        · rw [hpts_eq, hlenL]; omega
        · rw [hpts_eq, hlenR]; omega

private theorem leaves_1d_props {n : ℕ} (ax : Axis) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S) :
    ∀ {cell : KDCell} {t : CKDTree n},
      t.WellFormed false σ (IsAxisSlabMono ax S) cell ax →
      (∀ L ∈ t.leaves, L ≠ [] ∧ ∃ c : Color, ∀ i ∈ L, (σ i).color = c) ∧
      (∀ i : Fin n, i ∈ t.pts ↔ ∃ L ∈ t.leaves, i ∈ L) ∧
      (∀ a b (ha : a < t.leaves.length) (hb : b < t.leaves.length), a < b →
        ∀ i ∈ t.leaves[a], ∀ j ∈ t.leaves[b], (σ i).coord ax < (σ j).coord ax) := by
  intro cell t hwf
  induction t generalizing cell with
  | leaf pts bb =>
    have hne := hwf.2.1
    have hbt := hwf.2.2.2.1
    have hstop := hwf.2.2.2.2
    refine ⟨fun L hL ↦ ?_, fun i ↦ by simp,
      fun a b ha hb hab ↦ by simp at ha hb; omega⟩
    rw [CKDTree.leaves_leaf, List.mem_singleton] at hL
    subst hL
    refine ⟨hne, ?_⟩
    rcases hstop with hle1 | ⟨c, hc⟩
    · cases L with
      | nil => exact absurd rfl hne
      | cons a rest =>
        have hr : rest = [] := by
          simp only [List.length_cons] at hle1
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hr
        exact ⟨(σ a).color, fun i hi ↦ by rw [List.mem_singleton.mp hi]⟩
    · obtain ⟨hx1, hx2, hy1, hy2⟩ := PointBox.toBox_coords hbt
      refine ⟨c, fun i hi ↦ hc (σ i) (hperm.mem i) ?_⟩
      have hbi := hbt.2.2.2.2 i hi
      cases ax <;> [exact ⟨hx1 ▸ hbi.1, hx2 ▸ hbi.2.1⟩; exact ⟨hy1 ▸ hbi.2.2.1, hy2 ▸ hbi.2.2.2⟩]
  | node pts bb spAx sp l r ihl ihr =>
    have hsp : spAx = ax := hwf.2.2.2.2.1
    subst spAx
    have hl := hwf.2.2.2.2.2.2.2.2.1
    have hr := hwf.2.2.2.2.2.2.2.2.2
    simp only [Bool.false_eq_true, ↓reduceIte] at hl hr
    obtain ⟨hl1, hl2, hl3⟩ := ihl hl
    obtain ⟨hr1, hr2, hr3⟩ := ihr hr
    refine ⟨fun L hL ↦ ?_, fun i ↦ ?_, fun a b ha hb hab i hi j hj ↦ ?_⟩
    · rcases List.mem_append.mp hL with h | h
      · exact hl1 L h
      · exact hr1 L h
    · simp only [CKDTree.leaves_node, List.mem_append, or_and_right, exists_or, ← hl2, ← hr2]
      rw [CKDTree.pts_node, hwf.2.2.1 i, hl.mem_pts_iff i, hr.mem_pts_iff i, KDCell.mem_splitLeft,
        KDCell.mem_splitRight]
      constructor
      · intro h
        rcases lt_or_ge ((σ i).coord ax) ((σ sp).coord ax) with hlt | hge
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hge⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · simp only [CKDTree.leaves_node, List.length_append] at ha hb
      by_cases haL : a < l.leaves.length
      · simp only [CKDTree.leaves_node, List.getElem_append_left haL] at hi
        by_cases hbL : b < l.leaves.length
        · simp only [CKDTree.leaves_node, List.getElem_append_left hbL] at hj
          exact hl3 a b haL hbL hab i hi j hj
        · simp only [CKDTree.leaves_node, List.getElem_append_right (le_of_not_gt hbL)] at hj
          have hiL : i ∈ l.pts := (hl2 i).mpr ⟨l.leaves[a], List.getElem_mem haL, hi⟩
          have hjR : j ∈ r.pts := (hr2 j).mpr ⟨r.leaves[b - l.leaves.length],
            List.getElem_mem (by omega), hj⟩
          have h1 := ((KDCell.mem_splitLeft cell ax _ _).mp ((hl.mem_pts_iff i).mp hiL)).2
          have h2 := ((KDCell.mem_splitRight cell ax _ _).mp ((hr.mem_pts_iff j).mp hjR)).2
          linarith
      · simp only [CKDTree.leaves_node, List.getElem_append_right (le_of_not_gt haL)] at hi
        have hbR : l.leaves.length ≤ b := by omega
        simp only [CKDTree.leaves_node, List.getElem_append_right hbR] at hj
        exact hr3 (a - l.leaves.length) (b - l.leaves.length) (by omega) (by omega)
          (by omega) i hi j hj

private def blkCol {n : ℕ} (colors : Fin n → Color) (Ls : List (List (Fin n))) (m : ℕ) : Color :=
  match Ls[m]? with
  | some (a :: _) => colors a
  | _ => .red

private def runId {n : ℕ} (colors : Fin n → Color) (Ls : List (List (Fin n))) : ℕ → ℕ
  | 0 => 0
  | m + 1 => runId colors Ls m + if blkCol colors Ls (m + 1) == blkCol colors Ls m then 0 else 1

private theorem runId_mono {n : ℕ} (colors : Fin n → Color) (Ls : List (List (Fin n))) :
    ∀ a b, a ≤ b → runId colors Ls a ≤ runId colors Ls b := by
  intro a b hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega); simp only [runId]; omega

private theorem runId_eq_iff {n : ℕ} (colors : Fin n → Color) (Ls : List (List (Fin n))) :
    ∀ a b, a ≤ b →
      (runId colors Ls a = runId colors Ls b ↔
        ∀ m, a ≤ m → m ≤ b → blkCol colors Ls m = blkCol colors Ls a) := by
  intro a b hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact ⟨fun _ m h1 h2 ↦ by
      have hm0 : m = 0 := by omega
      rw [hm0], fun _ ↦ rfl⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨fun _ m h1 h2 ↦ by
        have hmb : m = b + 1 := by omega
        rw [hmb], fun _ ↦ rfl⟩
    · have hab' : a ≤ b := by omega
      have hmono := runId_mono colors Ls a b hab'
      simp only [runId]
      constructor
      · intro heq m h1 h2
        have hprev : runId colors Ls a = runId colors Ls b := by omega
        have hstep0 : (if (blkCol colors Ls (b + 1) == blkCol colors Ls b) = true then 0 else 1) =
            0 := by omega
        have hcolEq : blkCol colors Ls (b + 1) = blkCol colors Ls b := by
          by_contra hne
          simp [hne] at hstep0
        have hall := (ih hab').mp hprev
        rcases eq_or_lt_of_le h2 with rfl | hltm
        · exact hcolEq.trans (hall b hab' le_rfl)
        · exact hall m h1 (by omega)
      · intro hall
        have hprev := (ih hab').mpr fun m h1 h2 ↦ hall m h1 (by omega)
        have hcolEq : blkCol colors Ls (b + 1) = blkCol colors Ls b :=
          (hall (b + 1) (by omega) le_rfl).trans (hall b hab' (Nat.le_succ b)).symm
        simp [hprev, hcolEq]

private theorem runId_cons_succ {n : ℕ} (colors : Fin n → Color) (L : List (Fin n))
    (rest : List (List (Fin n))) (k : ℕ) :
    runId colors (L :: rest) (k + 1) =
      (if blkCol colors (L :: rest) 1 == blkCol colors (L :: rest) 0 then 0 else 1) +
        runId colors rest k := by
  induction k with
  | zero => simp [runId]
  | succ k ih =>
    have h1 : blkCol colors (L :: rest) (k + 2) = blkCol colors rest (k + 1) := rfl
    have h2 : blkCol colors (L :: rest) (k + 1) = blkCol colors rest k := rfl
    change runId colors (L :: rest) (k + 1) +
        (if blkCol colors (L :: rest) (k + 2) == blkCol colors (L :: rest) (k + 1) then 0 else 1) =
      (if blkCol colors (L :: rest) 1 == blkCol colors (L :: rest) 0 then 0 else 1) +
        (runId colors rest k +
          if blkCol colors rest (k + 1) == blkCol colors rest k then 0 else 1)
    rw [ih, h1, h2]
    omega

private theorem assignSlabIds_go_closed {n : ℕ} (colors : Fin n → Color) :
    ∀ (Ls : List (List (Fin n))) (cur : ℕ) (prev : Option Color) (f : Fin n → ℕ),
      (∀ L ∈ Ls, L ≠ []) →
      (∀ a b (ha : a < Ls.length) (hb : b < Ls.length), a ≠ b → ∀ i ∈ Ls[a], i ∉ Ls[b]) →
      (∀ i, (∀ L ∈ Ls, i ∉ L) → assignSlabIdsGo colors Ls cur prev f i = f i) ∧
      (∀ m (hm : m < Ls.length) i, i ∈ Ls[m] →
        assignSlabIdsGo colors Ls cur prev f i =
          (if prev == some (blkCol colors Ls 0) then cur else cur + 1) + runId colors Ls m) := by
  intro Ls
  induction Ls with
  | nil =>
    intro cur prev f _ _
    exact ⟨fun _ _ ↦ rfl, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩
  | cons L rest ih =>
    intro cur prev f hne hdisj
    have hLne : L ≠ [] := hne L List.mem_cons_self
    cases L with
    | nil => exact absurd rfl hLne
    | cons a xs =>
      set cur' := if prev == some (colors a) then cur else cur + 1
      set f' := fun i ↦ if i ∈ a :: xs then cur' else f i
      have hneR : ∀ L' ∈ rest, L' ≠ [] := fun L' hL' ↦ hne L' (List.mem_cons_of_mem _ hL')
      have hdisjR : ∀ a' b' (ha' : a' < rest.length) (hb' : b' < rest.length), a' ≠ b' →
          ∀ i ∈ rest[a'], i ∉ rest[b'] := fun a' b' ha' hb' hne' ↦
        hdisj (a' + 1) (b' + 1) (by simp [ha']) (by simp [hb']) (by omega)
      obtain ⟨ih_out, ih_in⟩ := ih cur' (some (colors a)) f' hneR hdisjR
      have hgo : assignSlabIdsGo colors ((a :: xs) :: rest) cur prev f =
          assignSlabIdsGo colors rest cur' (some (colors a)) f' := rfl
      refine ⟨fun i hout ↦ ?_, fun m hm i hi ↦ ?_⟩
      · rw [hgo, ih_out i (fun L' hL' ↦ hout L' (List.mem_cons_of_mem _ hL'))]
        have hnot0 : i ∉ a :: xs := hout (a :: xs) List.mem_cons_self
        simp only [f', hnot0, ↓reduceIte]
      · rw [hgo]
        cases m with
        | zero =>
          simp only [List.getElem_cons_zero] at hi
          have hout : ∀ L' ∈ rest, i ∉ L' := fun L' hL' ↦ by
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hL'
            exact hdisj 0 (idx + 1) (by simp) (by simp [hidx]) (by omega) i hi
          rw [ih_out i hout]
          simp only [f', hi, ↓reduceIte, cur', blkCol, List.getElem?_cons_zero, runId, add_zero]
          rfl
        | succ k =>
          have hk : k < rest.length := by simp at hm; omega
          simp only [List.getElem_cons_succ] at hi
          rw [ih_in k hk i hi, runId_cons_succ]
          have hblk0 : blkCol colors ((a :: xs) :: rest) 0 = colors a := rfl
          have hblk1 : blkCol colors ((a :: xs) :: rest) 1 = blkCol colors rest 0 := rfl
          rw [hblk0, hblk1]
          cases hcmp : (blkCol colors rest 0 == colors a) with
          | true =>
            have heq : blkCol colors rest 0 = colors a := beq_iff_eq.mp hcmp
            simp [cur', heq]
          | false =>
            have hne' : colors a ≠ blkCol colors rest 0 := fun h ↦
              Bool.false_ne_true (hcmp.symm.trans (beq_iff_eq.mpr h.symm))
            have hbeq : (some (colors a) == some (blkCol colors rest 0)) = false := by
              simp [hne']
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, cur']
            omega

private theorem isAxisSlabMono_her1D (ax : Axis) (S : Finset ColoredPoint) :
    ∀ B₁ B₂ : Box,
      (match ax with
        | .x => B₁.xMin ≤ B₂.xMin ∧ B₂.xMax ≤ B₁.xMax
        | .y => B₁.yMin ≤ B₂.yMin ∧ B₂.yMax ≤ B₁.yMax) →
      IsAxisSlabMono ax S B₁ → IsAxisSlabMono ax S B₂ := by
  rintro B₁ B₂ hsub ⟨c, hc⟩
  refine ⟨c, fun p hp h2 ↦ hc p hp ?_⟩
  cases ax <;> exact ⟨le_trans hsub.1 h2.1, le_trans h2.2 hsub.2⟩

/-- **Lemma (`main.tex:602-604`)**: A point set `S` can be preprocessed in `O(n (H(S) + 1))`
comparisons to produce a maximal monochromatic slab ID map along axis `ax` such that for any
nonempty subset `xs`, all points of `xs` lie in a common monochromatic `ax`-slab of `S` iff
all points of `xs` have the same slab ID (testable in `O(|xs|)` steps and `0` comparisons). -/
theorem lemma_slab_preprocess {n : ℕ} (hn : 0 < n) (ax : Axis) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) :
    let prog := buildSlabIdM hn ax (fun i ↦ (σ i).color)
    let sid := prog.eval (compOracle σ)
    ((∀ i j : Fin n, sid i = sid j ↔
      ∀ k : Fin n,
        min ((σ i).coord ax) ((σ j).coord ax) ≤ (σ k).coord ax →
        (σ k).coord ax ≤ max ((σ i).coord ax) ((σ j).coord ax) →
        (σ k).color = (σ i).color) ∧
    (∀ (xs : List (Fin n)) (bb : PointBox n), xs ≠ [] → bb.IsTightFor σ xs →
      ((∀ i ∈ xs, ∀ j ∈ xs, sid i = sid j) ↔ IsAxisSlabMono ax S (bb.toBox σ)))) ∧
    (prog.countQueries (compOracle σ) : ℝ) ≤ 126 * ((n : ℝ) * (2 * structuralEntropy S + 66)) := by
  have hne0 : List.finRange n ≠ [] := List.ne_nil_of_length_pos (by simp [hn])
  have hmem0 : ∀ i : Fin n, i ∈ List.finRange n ↔ KDCell.univ.mem (σ i) := fun i ↦ by
    simp
  have haxOnly0 : KDCell.univ.IsAxisOnly ax := by cases ax <;> exact ⟨rfl, rfl⟩
  set t := (buildCKDTreeM false (fun ys ↦ pure (isMonoList (fun i ↦ (σ i).color) ys))
    (fun _ ↦ pure ()) ⟨0, hn⟩ n ax (List.finRange n)).eval (compOracle σ)
  have hwf : t.WellFormed false σ (IsAxisSlabMono ax S) .univ ax :=
    buildCKDTreeM_1d_spec ax hgp hperm ⟨0, hn⟩ n .univ (List.finRange n) haxOnly0
      (List.nodup_finRange n) hne0 (by simp) hmem0
  obtain ⟨hLmono, hLcov, hLord⟩ := leaves_1d_props ax hperm hwf
  have hLdisj : ∀ a b (ha : a < t.leaves.length) (hb : b < t.leaves.length), a ≠ b →
      ∀ i ∈ t.leaves[a], i ∉ t.leaves[b] := fun a b ha hb hne i hi hj ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl _ (hLord a b ha hb hlt i hi i hj)
    · exact lt_irrefl _ (hLord b a hb ha hgt i hj i hi)
  have hclosed := (assignSlabIds_go_closed (fun i ↦ (σ i).color) t.leaves 0 none (fun _ ↦ 0)
    (fun L hL ↦ (hLmono L hL).1) hLdisj).2
  have hblk_col : ∀ m (hm : m < t.leaves.length) k, k ∈ t.leaves[m] →
      (σ k).color = blkCol (fun i ↦ (σ i).color) t.leaves m := fun m hm k hk ↦ by
    have hLne := (hLmono _ (List.getElem_mem hm)).1
    obtain ⟨c, hc⟩ := (hLmono _ (List.getElem_mem hm)).2
    have hget : t.leaves[m]? = some t.leaves[m] := List.getElem?_eq_getElem hm
    simp only [blkCol, hget]
    match hmL : t.leaves[m] with
    | [] => exact absurd hmL hLne
    | a :: rest =>
      have ha : a ∈ t.leaves[m] := by rw [hmL]; exact List.mem_cons_self
      exact (hc k hk).trans (hc a ha).symm
  have hmem_t : ∀ i : Fin n, ∃ m, ∃ hm : m < t.leaves.length, i ∈ t.leaves[m] := fun i ↦ by
    have hi : i ∈ t.pts := (hwf.mem_pts_iff i).mpr ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h),
      (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
    obtain ⟨L, hL, hiL⟩ := (hLcov i).mp hi
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hL
    exact ⟨m, hm, hiL⟩
  have hsid_eq : ∀ i j : Fin n,
      (assignSlabIds (fun k ↦ (σ k).color) t.leaves) i =
        (assignSlabIds (fun k ↦ (σ k).color) t.leaves) j ↔
      ∀ k : Fin n,
        min ((σ i).coord ax) ((σ j).coord ax) ≤ (σ k).coord ax →
        (σ k).coord ax ≤ max ((σ i).coord ax) ((σ j).coord ax) →
        (σ k).color = (σ i).color := by
    intro i j
    obtain ⟨a, ha, hia⟩ := hmem_t i
    obtain ⟨b, hb, hjb⟩ := hmem_t j
    have hga := hclosed a ha i hia
    have hgb := hclosed b hb j hjb
    simp only [assignSlabIds, hga, hgb, Nat.add_left_cancel_iff]
    have hrun_symm : ∀ x y (hx : x < t.leaves.length) (hy : y < t.leaves.length),
        x ≤ y → ∀ u ∈ t.leaves[x], ∀ v ∈ t.leaves[y],
        (runId (fun k ↦ (σ k).color) t.leaves x = runId (fun k ↦ (σ k).color) t.leaves y ↔
          ∀ k : Fin n, (σ u).coord ax ≤ (σ k).coord ax → (σ k).coord ax ≤ (σ v).coord ax →
            (σ k).color = (σ u).color) := by
      intro x y hx hy hxy u hu v hv
      rw [runId_eq_iff _ _ x y hxy]
      constructor
      · intro hall k hlo hhi
        obtain ⟨m, hm, hkm⟩ := hmem_t k
        have hxm : x ≤ m := by
          by_contra hlt; push Not at hlt
          linarith [hLord m x hm hx hlt k hkm u hu]
        have hmy : m ≤ y := by
          by_contra hgt; push Not at hgt
          linarith [hLord y m hy hm hgt v hv k hkm]
        rw [hblk_col m hm k hkm, hall m hxm hmy, ← hblk_col x hx u hu]
      · intro hall m hxm hmy
        have hm : m < t.leaves.length := by omega
        obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ (hLmono _ (List.getElem_mem hm)).1
        rw [← hblk_col m hm k hk, ← hblk_col x hx u hu]
        rcases eq_or_lt_of_le hxm with rfl | hlt1
        · rw [hblk_col x hx k hk, hblk_col x hx u hu]
        · rcases eq_or_lt_of_le hmy with rfl | hlt2
          · exact (hblk_col m hy k hk).trans ((hblk_col m hy v hv).symm.trans
              (hall v (le_of_lt (hLord x m hx hy hlt1 u hu v hv)) le_rfl))
          · exact hall k (le_of_lt (hLord x m hx hm hlt1 u hu k hk))
              (le_of_lt (hLord m y hm hy hlt2 k hk v hv))
    rcases le_total a b with hab | hba
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · have hci := hblk_col a ha i hia
        have hcj := hblk_col a ha j hjb
        simp only [true_iff]
        intro k hlo hhi
        obtain ⟨m, hm, hkm⟩ := hmem_t k
        have hma : m = a := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h2
          · have hki := hLord m a hm ha h1 k hkm i hia
            have hkj := hLord m a hm ha h1 k hkm j hjb
            linarith [lt_min hki hkj]
          · have hik := hLord a m ha hm h2 i hia k hkm
            have hjk := hLord a m ha hm h2 j hjb k hkm
            linarith [max_lt hik hjk]
        subst hma
        rw [hblk_col m hm k hkm, ← hci]
      · have hij : (σ i).coord ax < (σ j).coord ax := hLord a b ha hb hlt i hia j hjb
        rw [min_eq_left hij.le, max_eq_right hij.le]
        exact hrun_symm a b ha hb hab i hia j hjb
    · rcases eq_or_lt_of_le hba with rfl | hlt
      · have hci := hblk_col b ha i hia
        simp only [true_iff]
        intro k hlo hhi
        obtain ⟨m, hm, hkm⟩ := hmem_t k
        have hmb : m = b := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h2
          · have hki := hLord m b hm ha h1 k hkm i hia
            have hkj := hLord m b hm ha h1 k hkm j hjb
            linarith [lt_min hki hkj]
          · have hik := hLord b m ha hm h2 i hia k hkm
            have hjk := hLord b m ha hm h2 j hjb k hkm
            linarith [max_lt hik hjk]
        subst hmb
        rw [hblk_col m hm k hkm, ← hci]
      · have hji : (σ j).coord ax < (σ i).coord ax := hLord b a hb ha hlt j hjb i hia
        rw [min_eq_right hji.le, max_eq_left hji.le, eq_comm, hrun_symm b a hb ha hba j hjb i hia]
        constructor
        · intro h k hlo hhi
          exact (h k hlo hhi).trans (h i hji.le le_rfl).symm
        · intro h k hlo hhi
          exact (h k hlo hhi).trans (h j le_rfl hji.le).symm
  have hxs_iff : ∀ (xs : List (Fin n)) (bb : PointBox n), xs ≠ [] → bb.IsTightFor σ xs →
      ((∀ i ∈ xs, ∀ j ∈ xs,
          assignSlabIds (fun k ↦ (σ k).color) t.leaves i =
            assignSlabIds (fun k ↦ (σ k).color) t.leaves j) ↔
        IsAxisSlabMono ax S (bb.toBox σ)) := by
    intro xs bb hne hbt
    obtain ⟨hx1, hx2, hy1, hy2⟩ := PointBox.toBox_coords hbt
    constructor
    · intro hall
      cases ax with
      | x =>
        have h1 := (hsid_eq bb.xMinIdx bb.xMaxIdx).mp (hall _ hbt.1 _ hbt.2.1)
        refine ⟨(σ bb.xMinIdx).color, fun p hp hslab ↦ ?_⟩
        have hpR : p ∈ Set.range σ := by rw [hperm.2]; exact Finset.mem_coe.mpr hp
        obtain ⟨k, rfl⟩ := hpR
        have hle : (σ bb.xMinIdx).x ≤ (σ bb.xMaxIdx).x := (hbt.2.2.2.2 bb.xMinIdx hbt.1).2.1
        rw [hx1, hx2] at hslab
        exact h1 k (by simpa [min_eq_left hle] using hslab.1)
          (by simpa [max_eq_right hle] using hslab.2)
      | y =>
        have h1 := (hsid_eq bb.yMinIdx bb.yMaxIdx).mp (hall _ hbt.2.2.1 _ hbt.2.2.2.1)
        refine ⟨(σ bb.yMinIdx).color, fun p hp hslab ↦ ?_⟩
        have hpR : p ∈ Set.range σ := by rw [hperm.2]; exact Finset.mem_coe.mpr hp
        obtain ⟨k, rfl⟩ := hpR
        have hle : (σ bb.yMinIdx).y ≤ (σ bb.yMaxIdx).y := (hbt.2.2.2.2 bb.yMinIdx hbt.2.2.1).2.2.2
        rw [hy1, hy2] at hslab
        exact h1 k (by simpa [min_eq_left hle] using hslab.1)
          (by simpa [max_eq_right hle] using hslab.2)
    · rintro ⟨c, hc⟩ i hi j hj
      rw [hsid_eq]
      intro k hlo hhi
      have hbi := hbt.2.2.2.2 i hi
      have hbj := hbt.2.2.2.2 j hj
      cases ax with
      | x =>
        simp only [ColoredPoint.coord_x] at hlo hhi
        have hk1 : (bb.toBox σ).xMin ≤ (σ k).x := le_trans (hx1 ▸ le_min hbi.1 hbj.1) hlo
        have hk2 : (σ k).x ≤ (bb.toBox σ).xMax := le_trans hhi (hx2 ▸ max_le hbi.2.1 hbj.2.1)
        have hi1 : (bb.toBox σ).xMin ≤ (σ i).x := hx1 ▸ hbi.1
        have hi2 : (σ i).x ≤ (bb.toBox σ).xMax := hx2 ▸ hbi.2.1
        rw [hc (σ k) (hperm.mem k) ⟨hk1, hk2⟩, hc (σ i) (hperm.mem i) ⟨hi1, hi2⟩]
      | y =>
        simp only [ColoredPoint.coord_y] at hlo hhi
        have hk1 : (bb.toBox σ).yMin ≤ (σ k).y := le_trans (hy1 ▸ le_min hbi.2.2.1 hbj.2.2.1) hlo
        have hk2 : (σ k).y ≤ (bb.toBox σ).yMax := le_trans hhi (hy2 ▸ max_le hbi.2.2.2 hbj.2.2.2)
        have hi1 : (bb.toBox σ).yMin ≤ (σ i).y := hy1 ▸ hbi.2.2.1
        have hi2 : (σ i).y ≤ (bb.toBox σ).yMax := hy2 ▸ hbi.2.2.2
        rw [hc (σ k) (hperm.mem k) ⟨hk1, hk2⟩, hc (σ i) (hperm.mem i) ⟨hi1, hi2⟩]
  have hEntLe : cStructuralEntropy (IsAxisSlabMono ax S) S ≤ structuralEntropy S := by
    refine cStructuralEntropy_le_structuralEntropy fun B hsafe ↦ ?_
    rcases hsafe with ⟨hcr, _⟩ | ⟨hcr, _⟩
    · refine ⟨.red, fun p hp hslab ↦ hcr p hp ?_⟩
      cases ax <;> [exact Or.inl hslab; exact Or.inr hslab]
    · refine ⟨.blue, fun p hp hslab ↦ hcr p hp ?_⟩
      cases ax <;> [exact Or.inl hslab; exact Or.inr hslab]
  have htot := ckdTree1D_totalPts_le ax hperm (isAxisSlabMono_her1D ax S) hwf
  have hq := buildCKDTreeM_countQueries_le false σ 0 0
    (testC := fun xs ↦ pure (isMonoList (fun i ↦ (σ i).color) xs))
    (extraWork := fun _ ↦ pure ())
    (fun _ ↦ by simp [FreeM.countQueries_pure]) (fun _ ↦ by simp [FreeM.countQueries_pure])
    ⟨0, hn⟩ n ax (List.finRange n)
  dsimp only
  simp only [buildSlabIdM, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
    FreeM.countQueries_pure, add_zero]
  refine ⟨⟨hsid_eq, hxs_iff⟩, ?_⟩
  have hqR : ((buildCKDTreeM false (fun xs ↦ pure (isMonoList (fun i ↦ (σ i).color) xs))
      (fun _ ↦ pure ()) ⟨0, hn⟩ n ax (List.finRange n)).countQueries (compOracle σ) : ℝ) ≤
      126 * (t.totalPts : ℝ) := by
    have : (126 + 0 + 0 : ℕ) = 126 := rfl
    rw [this] at hq
    exact_mod_cast hq
  calc _ ≤ 126 * (t.totalPts : ℝ) := hqR
    _ ≤ 126 * ((n : ℝ) * (2 * cStructuralEntropy (IsAxisSlabMono ax S) S + 66)) :=
        mul_le_mul_of_nonneg_left htot (by norm_num)
    _ ≤ 126 * ((n : ℝ) * (2 * structuralEntropy S + 66)) := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith

/-! ### Bottom-up `CrossSafetyTree` decoration and `O(n (H(S) + 1))` build (`main.tex:613-615`) -/

/-- Filters `xs` to keep indices `i` with `(σ i).coord ax < (σ bound).coord ax` in `xs.length`
comparisons. -/
@[expose] def filterLtAxisM {n : ℕ} (ax : Axis) (bound : Fin n) :
    List (Fin n) → FreeM (CompOp n) (List (Fin n))
  | [] => pure []
  | x :: xs => do
      let le ← cmpAxisM ax bound x
      let rest ← filterLtAxisM ax bound xs
      pure (if le then rest else x :: rest)

private theorem filterLtAxisM_spec {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint) (bound : Fin n) :
    ∀ xs : List (Fin n),
      (filterLtAxisM ax bound xs).eval (compOracle σ) =
        xs.filter (fun x ↦ by classical exact decide ((σ x).coord ax < (σ bound).coord ax)) := by
  classical
  intro xs
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [filterLtAxisM, FreeM.eval_bind, FreeM.eval_pure, eval_cmpAxisM, ih, List.filter_cons]
    by_cases hlt : (σ x).coord ax < (σ bound).coord ax
    · have hnotle : ¬((σ bound).coord ax ≤ (σ x).coord ax) := not_le.mpr hlt
      simp [hlt, hnotle]
    · have hle : (σ bound).coord ax ≤ (σ x).coord ax := le_of_not_gt hlt
      simp [hlt, hle]

private theorem filterLtAxisM_countQueries {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (bound : Fin n) :
    ∀ xs : List (Fin n), (filterLtAxisM ax bound xs).countQueries (compOracle σ) = xs.length := by
  intro xs
  induction xs with
  | nil => simp [filterLtAxisM]
  | cons x rest ih =>
    simp only [filterLtAxisM, FreeM.countQueries_bind, FreeM.countQueries_pure,
      countQueries_cmpAxisM, ih, List.length_cons, add_zero]
    omega

/-- Bottom-up decoration turning a cross-safe `CKDTree` into a well-formed `CrossSafetyTree` in
at most `3 * t.totalPts` comparisons. -/
@[expose] def decorateCSTM {n : ℕ} (colors : Fin n → Color) :
    CKDTree n → FreeM (CompOp n) (CrossSafetyTree n)
  | .leaf pts bb =>
      let lc := colors bb.xMinIdx
      let arr := match lc with
        | .red => #[]
        | .blue => if bb.xMinIdx == bb.yMinIdx then #[bb.xMinIdx] else #[bb.xMinIdx, bb.yMinIdx]
      pure (.leaf pts bb lc arr)
  | .node pts bb spAx sp l r => do
      let lt ← decorateCSTM colors l
      let rt ← decorateCSTM colors r
      let rx ← minOptAxisM .x lt.redMinBoxX rt.redMinBoxX
      let ry ← minOptAxisM .y lt.redMinBoxY rt.redMinBoxY
      let arrList ← match spAx with
        | .x => do
            let rf ← filterLtAxisM .y lt.bbox.yMinIdx rt.relBlueMin.toList
            pure (lt.relBlueMin.toList ++ rf)
        | .y => do
            let rf ← filterLtAxisM .x lt.bbox.xMinIdx rt.relBlueMin.toList
            pure (rf ++ lt.relBlueMin.toList)
      pure (.node pts bb spAx sp rx ry arrList.toArray lt rt)

/-- Pure zero-comparison cross-safety test using precomputed vertical and horizontal slab IDs. -/
@[expose] def isCrossSafeBySlabs {n : ℕ} (xSlab ySlab : Fin n → ℕ) : List (Fin n) → Bool
  | [] => true
  | a :: rest => rest.all (fun i ↦ xSlab i == xSlab a && ySlab i == ySlab a)

/-- Constructs a `CrossSafetyTree` on `S` in `O(n (H(S) + 1))` comparisons
(`Theorem @ main.tex:613-615`). -/
@[expose] def buildCrossSafetyTreeM {n : ℕ} (hn : 0 < n) (colors : Fin n → Color) :
    FreeM (CompOp n) (CrossSafetyTree n) := do
  let xSlab ← buildSlabIdM hn .x colors
  let ySlab ← buildSlabIdM hn .y colors
  let tBase ← buildCKDTreeM true (fun xs ↦ pure (isCrossSafeBySlabs xSlab ySlab xs))
    (fun _ ↦ pure ()) ⟨0, hn⟩ n .x (List.finRange n)
  decorateCSTM colors tBase

private theorem isCrossSafe_iff_axisSlabs {S : Finset ColoredPoint} {B : Box}
    (hBne : ∃ p ∈ S, B.mem p) :
    IsCrossSafe S B ↔ IsAxisSlabMono .x S B ∧ IsAxisSlabMono .y S B := by
  constructor
  · rintro (hr | hb)
    · exact ⟨⟨.red, fun p hp h ↦ hr p hp (Or.inl h)⟩, ⟨.red, fun p hp h ↦ hr p hp (Or.inr h)⟩⟩
    · exact ⟨⟨.blue, fun p hp h ↦ hb p hp (Or.inl h)⟩, ⟨.blue, fun p hp h ↦ hb p hp (Or.inr h)⟩⟩
  · rintro ⟨⟨cx, hcx⟩, ⟨cy, hcy⟩⟩
    obtain ⟨p0, hp0S, hp0B⟩ := hBne
    have hce : cx = cy := (hcx p0 hp0S ⟨hp0B.1, hp0B.2.1⟩).symm.trans
      (hcy p0 hp0S ⟨hp0B.2.2.1, hp0B.2.2.2⟩)
    subst hce
    cases cx with
    | red =>
      left; intro p hp hc; rcases hc with hx | hy <;> [exact hcx p hp hx; exact hcy p hp hy]
    | blue =>
      right; intro p hp hc; rcases hc with hx | hy <;> [exact hcx p hp hx; exact hcy p hp hy]

private theorem singleton_isColorCrossSafe {S : Finset ColoredPoint} (hgp : IsGeneralPosition S)
    {p : ColoredPoint} (hpS : p ∈ S) {B : Box}
    (hx1 : B.xMin = p.x) (hx2 : B.xMax = p.x) (hy1 : B.yMin = p.y) (hy2 : B.yMax = p.y) :
    IsColorCrossSafe S p.color B := by
  intro q hq hc
  have hqeq : q = p := by
    by_contra hne
    have hxy := hgp q hq p hpS hne
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hxy.1 (by linarith)
    · exact hxy.2 (by linarith)
  rw [hqeq]

private theorem list_sorted_filter {α : Type*} {R : α → α → Prop} {p : α → Bool} :
    ∀ (l : List α),
      (∀ a b (ha : a < l.length) (hb : b < l.length), a < b → R l[a] l[b]) →
      ∀ a b (ha : a < (l.filter p).length) (hb : b < (l.filter p).length), a < b →
        R (l.filter p)[a] (l.filter p)[b] := by
  intro l
  induction l with
  | nil => intro _ a _ ha; exact absurd ha (Nat.not_lt_zero _)
  | cons x rest ih =>
    intro hsorted
    have hrest : ∀ a b (ha : a < rest.length) (hb : b < rest.length), a < b → R rest[a] rest[b] :=
      fun a b ha hb hab ↦ hsorted (a + 1) (b + 1) (by simp [ha]) (by simp [hb]) (by omega)
    have hhead : ∀ y ∈ rest, R x y := fun y hy ↦ by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy
      exact hsorted 0 (idx + 1) (by simp) (by simp [hidx]) (by omega)
    simp only [List.filter_cons]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte]
      intro a b ha hb hab
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          have hb' : b' < (rest.filter p).length := by simp at hb; omega
          have hmem : (rest.filter p)[b'] ∈ rest :=
            (List.mem_filter.mp (List.getElem_mem hb')).1
          exact hhead _ hmem
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          exact ih hrest a' b' (by simp at ha; omega) (by simp at hb; omega) (by omega)
    · simp only [hpx]
      exact ih hrest

private theorem list_sorted_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h1 : ∀ a b (ha : a < l₁.length) (hb : b < l₁.length), a < b → R l₁[a] l₁[b])
    (h2 : ∀ a b (ha : a < l₂.length) (hb : b < l₂.length), a < b → R l₂[a] l₂[b])
    (h12 : ∀ x ∈ l₁, ∀ y ∈ l₂, R x y) :
    ∀ a b (ha : a < (l₁ ++ l₂).length) (hb : b < (l₁ ++ l₂).length), a < b →
      R (l₁ ++ l₂)[a] (l₁ ++ l₂)[b] := by
  intro a b ha hb hab
  simp only [List.length_append] at ha hb
  by_cases ha1 : a < l₁.length
  · rw [List.getElem_append_left ha1]
    by_cases hb1 : b < l₁.length
    · rw [List.getElem_append_left hb1]; exact h1 a b ha1 hb1 hab
    · rw [List.getElem_append_right (le_of_not_gt hb1)]
      exact h12 _ (List.getElem_mem ha1) _ (List.getElem_mem (by omega))
  · rw [List.getElem_append_right (le_of_not_gt ha1), List.getElem_append_right (by omega)]
    exact h2 (a - l₁.length) (b - l₁.length) (by omega) (by omega) (by omega)

private theorem decorateCSTM_spec {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) :
    ∀ {cell : KDCell} {ax : Axis} {t : CKDTree n},
      t.WellFormed true σ (IsCrossSafe S) cell ax →
      let ct := (decorateCSTM (fun i ↦ (σ i).color) t).eval (compOracle σ)
      ct.WellFormed σ S cell ax ∧ ct.pts = t.pts ∧ ct.bbox = t.bbox := by
  classical
  intro cell ax t hwf
  induction t generalizing cell ax with
  | leaf pts bb =>
    have hnd := hwf.1
    have hne := hwf.2.1
    have hmem := hwf.2.2.1
    have hbt : bb.IsTightFor σ pts := hwf.2.2.2.1
    have hstop := hwf.2.2.2.2
    have hcs : IsColorCrossSafe S (σ bb.xMinIdx).color (bb.toBox σ) := by
      rcases hstop with hle1 | hcs'
      · cases pts with
        | nil => exact absurd rfl hne
        | cons a rest =>
          have hr : rest = [] := by
            simp only [List.length_cons] at hle1
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hr
          have hxMin : bb.xMinIdx = a := List.mem_singleton.mp hbt.1
          have hxMax : bb.xMaxIdx = a := List.mem_singleton.mp hbt.2.1
          have hyMin : bb.yMinIdx = a := List.mem_singleton.mp hbt.2.2.1
          have hyMax : bb.yMaxIdx = a := List.mem_singleton.mp hbt.2.2.2.1
          obtain ⟨hx1, hx2, hy1, hy2⟩ := PointBox.toBox_coords hbt
          rw [hxMin] at hx1 ⊢
          rw [hxMax] at hx2
          rw [hyMin] at hy1
          rw [hyMax] at hy2
          exact singleton_isColorCrossSafe hgp (hperm.mem a) hx1 hx2 hy1 hy2
      · have hmemB : (bb.toBox σ).mem (σ bb.xMinIdx) :=
          (PointBox.mem_toBox_iff hbt _).mpr (hbt.2.2.2.2 bb.xMinIdx hbt.1)
        rcases hcs' with hr | hb
        · rw [hr _ (hperm.mem _) (Box.mem_implies_cross hmemB)]; exact hr
        · rw [hb _ (hperm.mem _) (Box.mem_implies_cross hmemB)]; exact hb
    have hcolAll : ∀ i ∈ pts, (σ i).color = (σ bb.xMinIdx).color := fun i hi ↦
      hcs (σ i) (hperm.mem i)
        (Box.mem_implies_cross ((PointBox.mem_toBox_iff hbt _).mpr (hbt.2.2.2.2 i hi)))
    have hmin_xMin : IsMinimalIn (listPts σ pts) (σ bb.xMinIdx) := by
      refine ⟨(mem_listPts σ pts _).mpr ⟨bb.xMinIdx, hbt.1, rfl⟩, fun q hq hdom ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := (mem_listPts σ pts _).mp hq
      have hxle := (hbt.2.2.2.2 j hj).1
      have hxeq : (σ j).x = (σ bb.xMinIdx).x := le_antisymm hdom.2.1 hxle
      exact (hgp _ (hperm.mem j) _ (hperm.mem bb.xMinIdx) hdom.1.symm).1 hxeq
    have hmin_yMin : IsMinimalIn (listPts σ pts) (σ bb.yMinIdx) := by
      refine ⟨(mem_listPts σ pts _).mpr ⟨bb.yMinIdx, hbt.2.2.1, rfl⟩, fun q hq hdom ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := (mem_listPts σ pts _).mp hq
      have hyle := (hbt.2.2.2.2 j hj).2.2.1
      have hyeq : (σ j).y = (σ bb.yMinIdx).y := le_antisymm hdom.2.2 hyle
      exact (hgp _ (hperm.mem j) _ (hperm.mem bb.yMinIdx) hdom.1.symm).2 hyeq
    dsimp only
    simp only [decorateCSTM, FreeM.eval_pure, CrossSafetyTree.wellFormed_leaf_iff,
      CrossSafetyTree.pts_leaf, CrossSafetyTree.bbox_leaf]
    refine ⟨⟨hnd, hne, hmem, hbt, hcs, ?_, ?_⟩, rfl, rfl⟩
    · cases hc : (σ bb.xMinIdx).color with
      | red => intro a b ha; simp at ha
      | blue =>
        by_cases heq : bb.xMinIdx = bb.yMinIdx
        · simp only [heq, beq_self_eq_true, ↓reduceIte]
          intro a b ha hb hab; simp at ha hb; omega
        · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
          intro a b ha hb hab
          have ha0 : a = 0 := by simp at ha hb; omega
          have hb1 : b = 1 := by simp at ha hb; omega
          subst ha0 hb1
          have hσne : σ bb.xMinIdx ≠ σ bb.yMinIdx := fun h ↦ heq (hperm.1 h)
          have hgp2 := hgp _ (hperm.mem bb.xMinIdx) _ (hperm.mem bb.yMinIdx) hσne
          have hxle := (hbt.2.2.2.2 bb.yMinIdx hbt.2.2.1).1
          have hyle := (hbt.2.2.2.2 bb.xMinIdx hbt.1).2.2.1
          exact ⟨lt_of_le_of_ne hxle hgp2.1, lt_of_le_of_ne hyle hgp2.2.symm⟩
    · intro i
      cases hc : (σ bb.xMinIdx).color with
      | red =>
        change i ∈ ([] : List (Fin n)) ↔ _
        simp only [List.not_mem_nil, false_iff, not_and]
        intro hi hbi; rw [hcolAll i hi, hc] at hbi; exact Color.noConfusion hbi
      | blue =>
        by_cases heq : bb.xMinIdx = bb.yMinIdx
        · simp only [heq, beq_self_eq_true, ↓reduceIte]
          simp only [List.mem_singleton, CrossSafetyTree.isRelevant_iff,
            CrossSafetyTree.inLeaf_leaf_iff]
          constructor
          · rintro rfl
            exact ⟨hbt.2.2.1, (hcolAll _ hbt.2.2.1).trans hc,
              ⟨pts, bb, .blue, ⟨hbt.2.2.1, rfl, rfl, rfl⟩, Or.inr rfl⟩, hmin_yMin⟩
          · rintro ⟨_, _, ⟨_, _, _, ⟨_, rfl, rfl, _⟩, rfl | rfl⟩, _⟩
            · exact heq
            · rfl
        · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
          simp only [List.mem_cons, List.not_mem_nil, or_false, CrossSafetyTree.isRelevant_iff,
            CrossSafetyTree.inLeaf_leaf_iff]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨hbt.1, (hcolAll _ hbt.1).trans hc,
                ⟨pts, bb, .blue, ⟨hbt.1, rfl, rfl, rfl⟩, Or.inl rfl⟩, hmin_xMin⟩
            · exact ⟨hbt.2.2.1, (hcolAll _ hbt.2.2.1).trans hc,
                ⟨pts, bb, .blue, ⟨hbt.2.2.1, rfl, rfl, rfl⟩, Or.inr rfl⟩, hmin_yMin⟩
          · rintro ⟨_, _, ⟨_, _, _, ⟨_, rfl, rfl, _⟩, hrel⟩, _⟩
            exact hrel
  | node pts bb spAx sp l r ihl ihr =>
    have hnd := hwf.1
    have hne := hwf.2.1
    have hmem := hwf.2.2.1
    have hbt := hwf.2.2.2.1
    have hspEq : spAx = ax := hwf.2.2.2.2.1
    have hll := hwf.2.2.2.2.2.2.1
    have hrl := hwf.2.2.2.2.2.2.2.1
    have hlBase := hwf.2.2.2.2.2.2.2.2.1
    have hrBase := hwf.2.2.2.2.2.2.2.2.2
    simp only [↓reduceIte] at hlBase hrBase
    obtain ⟨hlWF, hlPts, hlBB⟩ := ihl hlBase
    obtain ⟨hrWF, hrPts, hrBB⟩ := ihr hrBase
    dsimp only
    simp only [decorateCSTM, FreeM.eval_bind]
    set lt := (decorateCSTM (fun i ↦ (σ i).color) l).eval (compOracle σ)
    set rt := (decorateCSTM (fun i ↦ (σ i).color) r).eval (compOracle σ)
    have hmem_part : ∀ i : Fin n, i ∈ pts ↔ i ∈ lt.pts ∨ i ∈ rt.pts := fun i ↦ by
      rw [hmem i, hlWF.mem_pts_iff i, hrWF.mem_pts_iff i, KDCell.mem_splitLeft,
        KDCell.mem_splitRight]
      constructor
      · intro h; rcases lt_or_ge ((σ i).coord spAx) ((σ sp).coord spAx) with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hsep : ∀ a ∈ lt.pts, ∀ b ∈ rt.pts, (σ a).coord spAx < (σ b).coord spAx :=
      fun a ha b hb ↦ by
      have h1 := ((KDCell.mem_splitLeft cell spAx _ _).mp ((hlWF.mem_pts_iff a).mp ha)).2
      have h2 := ((KDCell.mem_splitRight cell spAx _ _).mp ((hrWF.mem_pts_iff b).mp hb)).2
      linarith
    have hrxL := hlWF.redMinBoxX_spec hperm
    have hrxR := hrWF.redMinBoxX_spec hperm
    have hryL := hlWF.redMinBoxY_spec hperm
    have hryR := hrWF.redMinBoxY_spec hperm
    have hrx_comb :
        let rx := (minOptAxisM .x lt.redMinBoxX rt.redMinBoxX).eval (compOracle σ)
        (rx = none ↔ ∀ i ∈ pts, (σ i).color ≠ .red) ∧
        (∀ rx0, rx = some rx0 →
          (∃ i C b, i ∈ pts ∧ (σ i).color = .red ∧ (lt.InLeaf i C b .red ∨ rt.InLeaf i C b .red) ∧
            rx0 = b.xMaxIdx) ∧
          (∀ i C b, i ∈ pts → (σ i).color = .red → (lt.InLeaf i C b .red ∨ rt.InLeaf i C b .red) →
            (σ rx0).x ≤ (σ b.xMaxIdx).x)) := by
      dsimp only; rw [eval_minOptAxisM]
      cases h1 : lt.redMinBoxX with
      | none =>
        have hnoL := hrxL.1.mp h1
        cases h2 : rt.redMinBoxX with
        | none =>
          have hnoR := hrxR.1.mp h2
          exact ⟨⟨fun _ i hi ↦ (hmem_part i).mp hi |>.elim (hnoL i) (hnoR i), fun _ ↦ rfl⟩,
            fun _ h ↦ nomatch h⟩
        | some r0 =>
          obtain ⟨⟨i0, C0, b0, hi0, hcol0, hL0, hEq0⟩, hminR⟩ := hrxR.2 r0 h2
          refine ⟨⟨(fun h ↦ nomatch h),
              fun h ↦ absurd hcol0 (h i0 ((hmem_part i0).mpr (Or.inr hi0)))⟩,
            fun rx0 hrx ↦ by
              injection hrx with h; subst h
              refine ⟨⟨i0, C0, b0, (hmem_part i0).mpr (Or.inr hi0), hcol0, Or.inr hL0, hEq0⟩,
                fun i C b _ hcol hL ↦ ?_⟩
              rcases hL with hLL | hLR
              · exact absurd hcol (hnoL i ((hlWF.inLeaf_props hperm hLL).2.1 i
                  (hlWF.inLeaf_props hperm hLL).1))
              · exact hminR i C b ((hrWF.inLeaf_props hperm hLR).2.1 i
                  (hrWF.inLeaf_props hperm hLR).1) hcol hLR⟩
      | some l0 =>
        obtain ⟨⟨i0, C0, b0, hi0, hcol0, hL0, hEq0⟩, hminL⟩ := hrxL.2 l0 h1
        cases h2 : rt.redMinBoxX with
        | none =>
          have hnoR := hrxR.1.mp h2
          refine ⟨⟨(fun h ↦ nomatch h),
              fun h ↦ absurd hcol0 (h i0 ((hmem_part i0).mpr (Or.inl hi0)))⟩,
            fun rx0 hrx ↦ by
              injection hrx with h; subst h
              refine ⟨⟨i0, C0, b0, (hmem_part i0).mpr (Or.inl hi0), hcol0, Or.inl hL0, hEq0⟩,
                fun i C b _ hcol hL ↦ ?_⟩
              rcases hL with hLL | hLR
              · exact hminL i C b ((hlWF.inLeaf_props hperm hLL).2.1 i
                  (hlWF.inLeaf_props hperm hLL).1) hcol hLL
              · exact absurd hcol (hnoR i ((hrWF.inLeaf_props hperm hLR).2.1 i
                  (hrWF.inLeaf_props hperm hLR).1))⟩
        | some r0 =>
          obtain ⟨⟨i1, C1, b1, hi1, hcol1, hL1, hEq1⟩, hminR⟩ := hrxR.2 r0 h2
          by_cases hle : (σ l0).coord .x ≤ (σ r0).coord .x
          · simp only [hle, ↓reduceIte]
            refine ⟨⟨(fun h ↦ nomatch h),
                fun h ↦ absurd hcol0 (h i0 ((hmem_part i0).mpr (Or.inl hi0)))⟩,
              fun rx0 hrx ↦ by
                injection hrx with h; subst h
                refine ⟨⟨i0, C0, b0, (hmem_part i0).mpr (Or.inl hi0), hcol0, Or.inl hL0, hEq0⟩,
                  fun i C b _ hcol hL ↦ ?_⟩
                rcases hL with hLL | hLR
                · exact hminL i C b ((hlWF.inLeaf_props hperm hLL).2.1 i
                    (hlWF.inLeaf_props hperm hLL).1) hcol hLL
                · exact le_trans hle (hminR i C b ((hrWF.inLeaf_props hperm hLR).2.1 i
                    (hrWF.inLeaf_props hperm hLR).1) hcol hLR)⟩
          · simp only [hle, ↓reduceIte]
            have hlt : (σ r0).x ≤ (σ l0).x := le_of_not_ge hle
            refine ⟨⟨(fun h ↦ nomatch h),
                fun h ↦ absurd hcol1 (h i1 ((hmem_part i1).mpr (Or.inr hi1)))⟩,
              fun rx0 hrx ↦ by
                injection hrx with h; subst h
                refine ⟨⟨i1, C1, b1, (hmem_part i1).mpr (Or.inr hi1), hcol1, Or.inr hL1, hEq1⟩,
                  fun i C b _ hcol hL ↦ ?_⟩
                rcases hL with hLL | hLR
                · exact le_trans hlt (hminL i C b ((hlWF.inLeaf_props hperm hLL).2.1 i
                    (hlWF.inLeaf_props hperm hLL).1) hcol hLL)
                · exact hminR i C b ((hrWF.inLeaf_props hperm hLR).2.1 i
                    (hrWF.inLeaf_props hperm hLR).1) hcol hLR⟩
    have hry_comb :
        let ry := (minOptAxisM .y lt.redMinBoxY rt.redMinBoxY).eval (compOracle σ)
        (ry = none ↔ ∀ i ∈ pts, (σ i).color ≠ .red) ∧
        (∀ ry0, ry = some ry0 →
          (∃ i C b, i ∈ pts ∧ (σ i).color = .red ∧ (lt.InLeaf i C b .red ∨ rt.InLeaf i C b .red) ∧
            ry0 = b.yMaxIdx) ∧
          (∀ i C b, i ∈ pts → (σ i).color = .red → (lt.InLeaf i C b .red ∨ rt.InLeaf i C b .red) →
            (σ ry0).y ≤ (σ b.yMaxIdx).y)) := by
      dsimp only; rw [eval_minOptAxisM]
      cases h1 : lt.redMinBoxY with
      | none =>
        have hnoL := hryL.1.mp h1
        cases h2 : rt.redMinBoxY with
        | none =>
          have hnoR := hryR.1.mp h2
          exact ⟨⟨fun _ i hi ↦ (hmem_part i).mp hi |>.elim (hnoL i) (hnoR i), fun _ ↦ rfl⟩,
            fun _ h ↦ nomatch h⟩
        | some r0 =>
          obtain ⟨⟨i0, C0, b0, hi0, hcol0, hL0, hEq0⟩, hminR⟩ := hryR.2 r0 h2
          refine ⟨⟨(fun h ↦ nomatch h),
              fun h ↦ absurd hcol0 (h i0 ((hmem_part i0).mpr (Or.inr hi0)))⟩,
            fun ry0 hry ↦ by
              injection hry with h; subst h
              refine ⟨⟨i0, C0, b0, (hmem_part i0).mpr (Or.inr hi0), hcol0, Or.inr hL0, hEq0⟩,
                fun i C b _ hcol hL ↦ ?_⟩
              rcases hL with hLL | hLR
              · exact absurd hcol (hnoL i ((hlWF.inLeaf_props hperm hLL).2.1 i
                  (hlWF.inLeaf_props hperm hLL).1))
              · exact hminR i C b ((hrWF.inLeaf_props hperm hLR).2.1 i
                  (hrWF.inLeaf_props hperm hLR).1) hcol hLR⟩
      | some l0 =>
        obtain ⟨⟨i0, C0, b0, hi0, hcol0, hL0, hEq0⟩, hminL⟩ := hryL.2 l0 h1
        cases h2 : rt.redMinBoxY with
        | none =>
          have hnoR := hryR.1.mp h2
          refine ⟨⟨(fun h ↦ nomatch h),
              fun h ↦ absurd hcol0 (h i0 ((hmem_part i0).mpr (Or.inl hi0)))⟩,
            fun ry0 hry ↦ by
              injection hry with h; subst h
              refine ⟨⟨i0, C0, b0, (hmem_part i0).mpr (Or.inl hi0), hcol0, Or.inl hL0, hEq0⟩,
                fun i C b _ hcol hL ↦ ?_⟩
              rcases hL with hLL | hLR
              · exact hminL i C b ((hlWF.inLeaf_props hperm hLL).2.1 i
                  (hlWF.inLeaf_props hperm hLL).1) hcol hLL
              · exact absurd hcol (hnoR i ((hrWF.inLeaf_props hperm hLR).2.1 i
                  (hrWF.inLeaf_props hperm hLR).1))⟩
        | some r0 =>
          obtain ⟨⟨i1, C1, b1, hi1, hcol1, hL1, hEq1⟩, hminR⟩ := hryR.2 r0 h2
          by_cases hle : (σ l0).coord .y ≤ (σ r0).coord .y
          · simp only [hle, ↓reduceIte]
            refine ⟨⟨(fun h ↦ nomatch h),
                fun h ↦ absurd hcol0 (h i0 ((hmem_part i0).mpr (Or.inl hi0)))⟩,
              fun ry0 hry ↦ by
                injection hry with h; subst h
                refine ⟨⟨i0, C0, b0, (hmem_part i0).mpr (Or.inl hi0), hcol0, Or.inl hL0, hEq0⟩,
                  fun i C b _ hcol hL ↦ ?_⟩
                rcases hL with hLL | hLR
                · exact hminL i C b ((hlWF.inLeaf_props hperm hLL).2.1 i
                    (hlWF.inLeaf_props hperm hLL).1) hcol hLL
                · exact le_trans hle (hminR i C b ((hrWF.inLeaf_props hperm hLR).2.1 i
                    (hrWF.inLeaf_props hperm hLR).1) hcol hLR)⟩
          · simp only [hle, ↓reduceIte]
            have hlt : (σ r0).y ≤ (σ l0).y := le_of_not_ge hle
            refine ⟨⟨(fun h ↦ nomatch h),
                fun h ↦ absurd hcol1 (h i1 ((hmem_part i1).mpr (Or.inr hi1)))⟩,
              fun ry0 hry ↦ by
                injection hry with h; subst h
                refine ⟨⟨i1, C1, b1, (hmem_part i1).mpr (Or.inr hi1), hcol1, Or.inr hL1, hEq1⟩,
                  fun i C b _ hcol hL ↦ ?_⟩
                rcases hL with hLL | hLR
                · exact le_trans hlt (hminL i C b ((hlWF.inLeaf_props hperm hLL).2.1 i
                    (hlWF.inLeaf_props hperm hLL).1) hcol hLL)
                · exact hminR i C b ((hrWF.inLeaf_props hperm hLR).2.1 i
                    (hrWF.inLeaf_props hperm hLR).1) hcol hLR⟩
    have hmin_L_iff : ∀ i ∈ lt.pts,
        IsMinimalIn (listPts σ pts) (σ i) ↔ IsMinimalIn (listPts σ lt.pts) (σ i) := fun i hi ↦ by
      constructor
      · intro hm
        refine ⟨(mem_listPts σ lt.pts _).mpr ⟨i, hi, rfl⟩, fun q hq hdom ↦ ?_⟩
        obtain ⟨j, hj, rfl⟩ := (mem_listPts σ lt.pts _).mp hq
        exact hm.2 _ ((mem_listPts σ pts _).mpr ⟨j, (hmem_part j).mpr (Or.inl hj), rfl⟩) hdom
      · intro hm
        refine ⟨(mem_listPts σ pts _).mpr ⟨i, (hmem_part i).mpr (Or.inl hi), rfl⟩,
          fun q hq hdom ↦ ?_⟩
        obtain ⟨j, hj, rfl⟩ := (mem_listPts σ pts _).mp hq
        rcases (hmem_part j).mp hj with hjL | hjR
        · exact hm.2 _ ((mem_listPts σ lt.pts _).mpr ⟨j, hjL, rfl⟩) hdom
        · have hs := hsep i hi j hjR
          cases spAx <;> simp only [ColoredPoint.coord_x, ColoredPoint.coord_y]
            at hs <;> linarith [hdom.2.1, hdom.2.2]
    have hArr_sorted_L : ∀ a b (ha : a < lt.relBlueMin.toList.length)
        (hb : b < lt.relBlueMin.toList.length), a < b →
        (σ lt.relBlueMin.toList[a]).x < (σ lt.relBlueMin.toList[b]).x ∧
        (σ lt.relBlueMin.toList[b]).y < (σ lt.relBlueMin.toList[a]).y := fun a b ha hb hab ↦
      hlWF.relBlueMin_sorted a b (Array.length_toList ▸ ha) (Array.length_toList ▸ hb) hab
    have hArr_sorted_R : ∀ a b (ha : a < rt.relBlueMin.toList.length)
        (hb : b < rt.relBlueMin.toList.length), a < b →
        (σ rt.relBlueMin.toList[a]).x < (σ rt.relBlueMin.toList[b]).x ∧
        (σ rt.relBlueMin.toList[b]).y < (σ rt.relBlueMin.toList[a]).y := fun a b ha hb hab ↦
      hrWF.relBlueMin_sorted a b (Array.length_toList ▸ ha) (Array.length_toList ▸ hb) hab
    have hdisj_LR : ∀ i ∈ lt.pts, i ∉ rt.pts := fun i hiL hiR ↦ lt_irrefl _ (hsep i hiL i hiR)
    have hrel_iff : ∀ rx' ry' arr' i,
        ((CrossSafetyTree.node pts bb spAx sp rx' ry' arr' lt rt).IsRelevant i ↔
          lt.IsRelevant i ∨ rt.IsRelevant i) := fun rx' ry' arr' i ↦ by
      simp only [CrossSafetyTree.isRelevant_iff, CrossSafetyTree.inLeaf_node_iff]
      constructor
      · rintro ⟨C, b, c, hL | hR, hmin⟩
        · exact Or.inl ⟨C, b, c, hL, hmin⟩
        · exact Or.inr ⟨C, b, c, hR, hmin⟩
      · rintro (⟨C, b, c, hL, hmin⟩ | ⟨C, b, c, hR, hmin⟩)
        · exact ⟨C, b, c, Or.inl hL, hmin⟩
        · exact ⟨C, b, c, Or.inr hR, hmin⟩
    have hrel_mem_L : ∀ i, lt.IsRelevant i → i ∈ lt.pts := fun i ⟨C, b, c, hL, _⟩ ↦
      (hlWF.inLeaf_props hperm hL).2.1 i (hlWF.inLeaf_props hperm hL).1
    have hrel_mem_R : ∀ i, rt.IsRelevant i → i ∈ rt.pts := fun i ⟨C, b, c, hR, _⟩ ↦
      (hrWF.inLeaf_props hperm hR).2.1 i (hrWF.inLeaf_props hperm hR).1
    cases spAx with
    | x =>
      have hmin_R_x : ∀ i ∈ rt.pts,
          IsMinimalIn (listPts σ pts) (σ i) ↔
            IsMinimalIn (listPts σ rt.pts) (σ i) ∧ (σ i).y < (σ lt.bbox.yMinIdx).y := fun i hi ↦ by
        have hlbt := hlWF.bbox_tight
        constructor
        · intro hm
          refine ⟨⟨(mem_listPts σ rt.pts _).mpr ⟨i, hi, rfl⟩, fun q hq hdom ↦ ?_⟩, ?_⟩
          · obtain ⟨j, hj, rfl⟩ := (mem_listPts σ rt.pts _).mp hq
            exact hm.2 _ ((mem_listPts σ pts _).mpr ⟨j, (hmem_part j).mpr (Or.inr hj), rfl⟩) hdom
          · by_contra hge; push Not at hge
            have hs := hsep lt.bbox.yMinIdx hlbt.2.2.1 i hi
            simp only [ColoredPoint.coord_x] at hs
            have hne' : σ i ≠ σ lt.bbox.yMinIdx := fun h ↦ by linarith [congrArg ColoredPoint.x h]
            exact hm.2 (σ lt.bbox.yMinIdx)
              ((mem_listPts σ pts _).mpr
                ⟨lt.bbox.yMinIdx, (hmem_part _).mpr (Or.inl hlbt.2.2.1), rfl⟩)
              ⟨hne', hs.le, hge⟩
        · rintro ⟨hm, hlt⟩
          refine ⟨(mem_listPts σ pts _).mpr ⟨i, (hmem_part i).mpr (Or.inr hi), rfl⟩,
            fun q hq hdom ↦ ?_⟩
          obtain ⟨j, hj, rfl⟩ := (mem_listPts σ pts _).mp hq
          rcases (hmem_part j).mp hj with hjL | hjR
          · linarith [(hlbt.2.2.2.2 j hjL).2.2.1, hdom.2.2]
          · exact hm.2 _ ((mem_listPts σ rt.pts _).mpr ⟨j, hjR, rfl⟩) hdom
      simp only [FreeM.eval_bind, FreeM.eval_pure, filterLtAxisM_spec,
        CrossSafetyTree.wellFormed_node_iff]
      refine ⟨⟨hnd, hne, hmem, hbt, hspEq, by rw [hlPts]; exact hll, by rw [hrPts]; exact hrl,
          hlWF, hrWF, hrx_comb.1, hrx_comb.2, hry_comb.1, hry_comb.2, ?_, ?_⟩, rfl, rfl⟩
      · intro a b ha hb hab
        simp only [List.getElem_toArray]
        refine list_sorted_append (R := fun x y ↦ (σ x).x < (σ y).x ∧ (σ y).y < (σ x).y)
          hArr_sorted_L (list_sorted_filter (R := fun x y ↦ (σ x).x < (σ y).x ∧ (σ y).y < (σ x).y)
            _ hArr_sorted_R) (fun x hx y hy ↦ ?_) a b
          (by simpa only [List.size_toArray] using ha)
          (by simpa only [List.size_toArray] using hb) hab
        have hxL : x ∈ lt.pts := (hlWF.relBlueMin_mem x).mp hx |>.1
        rw [List.mem_filter] at hy
        have hyR : y ∈ rt.pts := (hrWF.relBlueMin_mem y).mp hy.1 |>.1
        have hs := hsep x hxL y hyR
        have hyLt : (σ y).y < (σ lt.bbox.yMinIdx).y := of_decide_eq_true hy.2
        exact ⟨hs, lt_of_lt_of_le hyLt (hlWF.bbox_tight.2.2.2.2 x hxL).2.2.1⟩
      · intro i
        rw [hrel_iff]
        simp only [List.mem_append, List.mem_filter,
          hlWF.relBlueMin_mem i, hrWF.relBlueMin_mem i]
        constructor
        · rintro (⟨hiL, hcol, hrel, hmin⟩ | ⟨⟨hiR, hcol, hrel, hmin⟩, hlt⟩)
          · exact ⟨(hmem_part i).mpr (Or.inl hiL), hcol, Or.inl hrel, (hmin_L_iff i hiL).mpr hmin⟩
          · exact ⟨(hmem_part i).mpr (Or.inr hiR), hcol, Or.inr hrel,
              (hmin_R_x i hiR).mpr ⟨hmin, of_decide_eq_true hlt⟩⟩
        · rintro ⟨hi, hcol, hrel, hmin⟩
          rcases (hmem_part i).mp hi with hiL | hiR
          · rcases hrel with hrelL | hrelR
            · exact Or.inl ⟨hiL, hcol, hrelL, (hmin_L_iff i hiL).mp hmin⟩
            · exact absurd (hrel_mem_R i hrelR) (hdisj_LR i hiL)
          · rcases hrel with hrelL | hrelR
            · exact absurd hiR (hdisj_LR i (hrel_mem_L i hrelL))
            · obtain ⟨hminR, hlt⟩ := (hmin_R_x i hiR).mp hmin
              exact Or.inr ⟨⟨hiR, hcol, hrelR, hminR⟩, decide_eq_true hlt⟩
    | y =>
      have hmin_R_y : ∀ i ∈ rt.pts,
          IsMinimalIn (listPts σ pts) (σ i) ↔
            IsMinimalIn (listPts σ rt.pts) (σ i) ∧ (σ i).x < (σ lt.bbox.xMinIdx).x := fun i hi ↦ by
        have hlbt := hlWF.bbox_tight
        constructor
        · intro hm
          refine ⟨⟨(mem_listPts σ rt.pts _).mpr ⟨i, hi, rfl⟩, fun q hq hdom ↦ ?_⟩, ?_⟩
          · obtain ⟨j, hj, rfl⟩ := (mem_listPts σ rt.pts _).mp hq
            exact hm.2 _ ((mem_listPts σ pts _).mpr ⟨j, (hmem_part j).mpr (Or.inr hj), rfl⟩) hdom
          · by_contra hge; push Not at hge
            have hs := hsep lt.bbox.xMinIdx hlbt.1 i hi
            simp only [ColoredPoint.coord_y] at hs
            have hne' : σ i ≠ σ lt.bbox.xMinIdx := fun h ↦ by linarith [congrArg ColoredPoint.y h]
            exact hm.2 (σ lt.bbox.xMinIdx)
              ((mem_listPts σ pts _).mpr ⟨lt.bbox.xMinIdx, (hmem_part _).mpr (Or.inl hlbt.1), rfl⟩)
              ⟨hne', hge, hs.le⟩
        · rintro ⟨hm, hlt⟩
          refine ⟨(mem_listPts σ pts _).mpr ⟨i, (hmem_part i).mpr (Or.inr hi), rfl⟩,
            fun q hq hdom ↦ ?_⟩
          obtain ⟨j, hj, rfl⟩ := (mem_listPts σ pts _).mp hq
          rcases (hmem_part j).mp hj with hjL | hjR
          · linarith [(hlbt.2.2.2.2 j hjL).1, hdom.2.1]
          · exact hm.2 _ ((mem_listPts σ rt.pts _).mpr ⟨j, hjR, rfl⟩) hdom
      simp only [FreeM.eval_bind, FreeM.eval_pure, filterLtAxisM_spec,
        CrossSafetyTree.wellFormed_node_iff]
      refine ⟨⟨hnd, hne, hmem, hbt, hspEq, by rw [hlPts]; exact hll, by rw [hrPts]; exact hrl,
          hlWF, hrWF, hrx_comb.1, hrx_comb.2, hry_comb.1, hry_comb.2, ?_, ?_⟩, rfl, rfl⟩
      · intro a b ha hb hab
        simp only [List.getElem_toArray]
        refine list_sorted_append (R := fun x y ↦ (σ x).x < (σ y).x ∧ (σ y).y < (σ x).y)
          (list_sorted_filter (R := fun x y ↦ (σ x).x < (σ y).x ∧ (σ y).y < (σ x).y)
            _ hArr_sorted_R) hArr_sorted_L (fun x hx y hy ↦ ?_) a b
          (by simpa only [List.size_toArray] using ha)
          (by simpa only [List.size_toArray] using hb) hab
        rw [List.mem_filter] at hx
        have hxR : x ∈ rt.pts := (hrWF.relBlueMin_mem x).mp hx.1 |>.1
        have hyL : y ∈ lt.pts := (hlWF.relBlueMin_mem y).mp hy |>.1
        have hs := hsep y hyL x hxR
        have hxLt : (σ x).x < (σ lt.bbox.xMinIdx).x := of_decide_eq_true hx.2
        exact ⟨lt_of_lt_of_le hxLt (hlWF.bbox_tight.2.2.2.2 y hyL).1, hs⟩
      · intro i
        rw [hrel_iff]
        simp only [List.mem_append, List.mem_filter,
          hlWF.relBlueMin_mem i, hrWF.relBlueMin_mem i]
        constructor
        · rintro (⟨⟨hiR, hcol, hrel, hmin⟩, hlt⟩ | ⟨hiL, hcol, hrel, hmin⟩)
          · exact ⟨(hmem_part i).mpr (Or.inr hiR), hcol, Or.inr hrel,
              (hmin_R_y i hiR).mpr ⟨hmin, of_decide_eq_true hlt⟩⟩
          · exact ⟨(hmem_part i).mpr (Or.inl hiL), hcol, Or.inl hrel, (hmin_L_iff i hiL).mpr hmin⟩
        · rintro ⟨hi, hcol, hrel, hmin⟩
          rcases (hmem_part i).mp hi with hiL | hiR
          · rcases hrel with hrelL | hrelR
            · exact Or.inr ⟨hiL, hcol, hrelL, (hmin_L_iff i hiL).mp hmin⟩
            · exact absurd (hrel_mem_R i hrelR) (hdisj_LR i hiL)
          · rcases hrel with hrelL | hrelR
            · exact absurd hiR (hdisj_LR i (hrel_mem_L i hrelL))
            · obtain ⟨hminR, hlt⟩ := (hmin_R_y i hiR).mp hmin
              exact Or.inl ⟨⟨hiR, hcol, hrelR, hminR⟩, decide_eq_true hlt⟩

private theorem decorateCSTM_countQueries_le {n : ℕ} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) :
    ∀ {cell : KDCell} {ax : Axis} {t : CKDTree n},
      t.WellFormed true σ (IsCrossSafe S) cell ax →
      (decorateCSTM (fun i ↦ (σ i).color) t).countQueries (compOracle σ) ≤ 3 * t.totalPts := by
  intro cell ax t hwf
  induction t generalizing cell ax with
  | leaf => simp [decorateCSTM]
  | node pts bb spAx sp l r ihl ihr =>
    have hlBase := hwf.2.2.2.2.2.2.2.2.1
    have hrBase := hwf.2.2.2.2.2.2.2.2.2
    simp only [↓reduceIte] at hlBase hrBase
    have hqL := ihl hlBase
    have hqR := ihr hrBase
    obtain ⟨hrWF, hrPts, _⟩ := decorateCSTM_spec hgp hperm hrBase
    have hszR : ((decorateCSTM (fun i ↦ (σ i).color) r).eval (compOracle σ)).relBlueMin.size ≤
        r.pts.length := by
      have hnd :
          ((decorateCSTM (fun i ↦ (σ i).color) r).eval (compOracle σ)).relBlueMin.toList.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hEq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hs := hrWF.relBlueMin_sorted a b (Array.length_toList ▸ a.2)
            (Array.length_toList ▸ b.2) hlt
          simp only [Array.getElem_toList] at hEq
          rw [hEq] at hs; exact lt_irrefl _ hs.1
        · have hs := hrWF.relBlueMin_sorted b a (Array.length_toList ▸ b.2)
            (Array.length_toList ▸ a.2) hgt
          simp only [Array.getElem_toList] at hEq
          rw [hEq] at hs; exact lt_irrefl _ hs.1
      have hsub : ((decorateCSTM (fun i ↦ (σ i).color) r).eval (compOracle σ)).relBlueMin.toList ⊆
          r.pts := fun i hi ↦ hrPts ▸ (hrWF.relBlueMin_mem i).mp hi |>.1
      classical
      have hle2 := Finset.card_le_card
        (fun i hi ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hi)))
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hrBase.nodup] at hle2
      simpa only [Array.length_toList] using hle2
    have hlen_pos : 1 ≤ pts.length := List.length_pos_of_ne_nil hwf.2.1
    have hrl := hwf.2.2.2.2.2.2.2.1
    simp only [decorateCSTM, FreeM.countQueries_bind, CKDTree.totalPts_node]
    have h1 := countQueries_minOptAxisM_le .x σ
      ((decorateCSTM (fun i ↦ (σ i).color) l).eval (compOracle σ)).redMinBoxX
      ((decorateCSTM (fun i ↦ (σ i).color) r).eval (compOracle σ)).redMinBoxX
    have h2 := countQueries_minOptAxisM_le .y σ
      ((decorateCSTM (fun i ↦ (σ i).color) l).eval (compOracle σ)).redMinBoxY
      ((decorateCSTM (fun i ↦ (σ i).color) r).eval (compOracle σ)).redMinBoxY
    cases spAx <;>
    · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, filterLtAxisM_countQueries,
        Array.length_toList, add_zero]
      omega

/-- **Theorem (`main.tex:613-615`)**: A well-formed cross-safety tree `T_S` on `S` is constructed
in `O(n (H(S) + 1))` comparisons (specifically `≤ 381 * n * (2 * H(S) + 66)`). -/
theorem theorem_build_cross_safety_tree {n : ℕ} (hn : 0 < n) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) :
    let prog := buildCrossSafetyTreeM hn (fun i ↦ (σ i).color)
    (prog.eval (compOracle σ)).WellFormed σ S .univ .x ∧
    (prog.countQueries (compOracle σ) : ℝ) ≤ 381 * ((n : ℝ) * (2 * structuralEntropy S + 66)) := by
  have hx := lemma_slab_preprocess hn .x hgp hperm
  have hy := lemma_slab_preprocess hn .y hgp hperm
  dsimp only at hx hy
  set xSlab := (buildSlabIdM hn .x (fun i ↦ (σ i).color)).eval (compOracle σ)
  set ySlab := (buildSlabIdM hn .y (fun i ↦ (σ i).color)).eval (compOracle σ)
  have hHer : ∀ B₁ B₂ : Box, B₂.Subbox B₁ → IsCrossSafe S B₁ → IsCrossSafe S B₂ := by
    rintro B₁ B₂ hsub (hr | hb)
    · exact Or.inl (fun p hp hc ↦ hr p hp (by
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨le_trans hsub.1 h1, le_trans h2 hsub.2.1⟩
        · exact Or.inr ⟨le_trans hsub.2.2.1 h1, le_trans h2 hsub.2.2.2⟩))
    · exact Or.inr (fun p hp hc ↦ hb p hp (by
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨le_trans hsub.1 h1, le_trans h2 hsub.2.1⟩
        · exact Or.inr ⟨le_trans hsub.2.2.1 h1, le_trans h2 hsub.2.2.2⟩))
  have htestC : ∀ (cell : KDCell) (xs : List (Fin n)) (bb : PointBox n),
      xs.Nodup → xs ≠ [] → (∀ i : Fin n, i ∈ xs ↔ cell.mem (σ i)) → bb.IsTightFor σ xs →
      ((pure (isCrossSafeBySlabs xSlab ySlab xs) : FreeM (CompOp n) Bool).eval (compOracle σ) =
        true ↔ IsCrossSafe S (bb.toBox σ)) := by
    intro cell xs bb _ hne _ hbt
    have hBne : ∃ p ∈ S, (bb.toBox σ).mem p := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil xs hne
      exact ⟨σ a, hperm.mem a, (PointBox.mem_toBox_iff hbt _).mpr (hbt.2.2.2.2 a ha)⟩
    rw [FreeM.eval_pure, isCrossSafe_iff_axisSlabs hBne, ← hx.1.2 xs bb hne hbt,
      ← hy.1.2 xs bb hne hbt]
    cases xs with
    | nil => exact absurd rfl hne
    | cons a rest =>
      simp only [isCrossSafeBySlabs, List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · intro h
        refine ⟨fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
        · have hi' : xSlab i = xSlab a := by
            rcases List.mem_cons.mp hi with rfl | h1
            · rfl
            · exact (h i h1).1
          have hj' : xSlab j = xSlab a := by
            rcases List.mem_cons.mp hj with rfl | h1
            · rfl
            · exact (h j h1).1
          exact hi'.trans hj'.symm
        · have hi' : ySlab i = ySlab a := by
            rcases List.mem_cons.mp hi with rfl | h1
            · rfl
            · exact (h i h1).2
          have hj' : ySlab j = ySlab a := by
            rcases List.mem_cons.mp hj with rfl | h1
            · rfl
            · exact (h j h1).2
          exact hi'.trans hj'.symm
      · rintro ⟨hxAll, hyAll⟩ i hi
        exact ⟨hxAll i (List.mem_cons_of_mem a hi) a List.mem_cons_self,
          hyAll i (List.mem_cons_of_mem a hi) a List.mem_cons_self⟩
  have hBase := theorem_c_kd_tree hn hgp hperm hHer 0 0 (extraWork := fun _ ↦ pure ())
    htestC (fun _ ↦ by simp) (fun _ ↦ by simp)
  dsimp only at hBase
  set tBase := (buildCKDTreeM true (fun xs ↦ pure (isCrossSafeBySlabs xSlab ySlab xs))
    (fun _ ↦ pure ()) ⟨0, hn⟩ n .x (List.finRange n)).eval (compOracle σ)
  have hDec := decorateCSTM_spec hgp hperm hBase.1
  have hDecQ := decorateCSTM_countQueries_le hgp hperm hBase.1
  have hEntLe : cStructuralEntropy (IsCrossSafe S) S ≤ structuralEntropy S :=
    cStructuralEntropy_le_structuralEntropy fun B hsafe ↦ by
      rcases hsafe with ⟨hcr, _⟩ | ⟨hcr, _⟩
      · exact Or.inl hcr
      · exact Or.inr hcr
  have htot := ckdTree_totalPts_le hperm hHer hBase.1
  dsimp only
  simp only [buildCrossSafetyTreeM, FreeM.eval_bind, FreeM.countQueries_bind]
  refine ⟨hDec.1, ?_⟩
  have hDecQR : ((decorateCSTM (fun i ↦ (σ i).color) tBase).countQueries (compOracle σ) : ℝ) ≤
      3 * ((n : ℝ) * (2 * structuralEntropy S + 66)) := by
    have h1 : ((decorateCSTM (fun i ↦ (σ i).color) tBase).countQueries (compOracle σ) : ℝ) ≤
        3 * (tBase.totalPts : ℝ) := by exact_mod_cast hDecQ
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc _ ≤ 3 * (tBase.totalPts : ℝ) := h1
      _ ≤ 3 * ((n : ℝ) * (2 * cStructuralEntropy (IsCrossSafe S) S + 66)) := by linarith
      _ ≤ 3 * ((n : ℝ) * (2 * structuralEntropy S + 66)) := by nlinarith
  have hBaseQR : ((buildCKDTreeM true (fun xs ↦ pure (isCrossSafeBySlabs xSlab ySlab xs))
      (fun _ ↦ pure ()) ⟨0, hn⟩ n .x (List.finRange n)).countQueries (compOracle σ) : ℝ) ≤
      126 * ((n : ℝ) * (2 * structuralEntropy S + 66)) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 := hBase.2
    norm_num at h1
    nlinarith
  push_cast
  linarith [hx.2, hy.2, hBaseQR, hDecQR]

/-! ### 8-orientation `CrossSafetyForest` construction in `O(n (H(S) + 1))` -/

/-- Builds all 8 oriented cross-safety trees (`CrossSafetyForest`) in `O(n (H(S) + 1))`
comparisons. -/
@[expose] def buildCrossSafetyForestM {n : ℕ} (hn : 0 < n) (colors : Fin n → Color) :
    FreeM (CompOp n) (CrossSafetyForest n) := do
  let tNEr ← transformCompM .ne (buildCrossSafetyTreeM hn colors)
  let tNWr ← transformCompM .nw (buildCrossSafetyTreeM hn colors)
  let tSEr ← transformCompM .se (buildCrossSafetyTreeM hn colors)
  let tSWr ← transformCompM .sw (buildCrossSafetyTreeM hn colors)
  let fcolors := fun i ↦ (colors i).flip
  let tNEb ← transformCompM .ne (buildCrossSafetyTreeM hn fcolors)
  let tNWb ← transformCompM .nw (buildCrossSafetyTreeM hn fcolors)
  let tSEb ← transformCompM .se (buildCrossSafetyTreeM hn fcolors)
  let tSWb ← transformCompM .sw (buildCrossSafetyTreeM hn fcolors)
  pure ⟨fun qd fc ↦
    match qd, fc with
    | .ne, false => tNEr | .nw, false => tNWr | .se, false => tSEr | .sw, false => tSWr
    | .ne, true  => tNEb | .nw, true  => tNWb | .se, true  => tSEb | .sw, true  => tSWb⟩

/-- Correctness and `O(n (H(S) + 1))` comparison bound for `buildCrossSafetyForestM`. -/
theorem buildCrossSafetyForestM_spec {n : ℕ} (hn : 0 < n) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) :
    let prog := buildCrossSafetyForestM hn (fun i ↦ (σ i).color)
    (prog.eval (compOracle σ)).WellFormed σ S ∧
    (prog.countQueries (compOracle σ) : ℝ) ≤
      3048 * ((n : ℝ) * (2 * structuralEntropy S + 66)) := by
  have hone : ∀ (qd : Quad) (fc : Bool) (cols : Fin n → Color),
      (∀ i, cols i = ((transformPt qd fc ∘ σ) i).color) →
      ((transformCompM qd (buildCrossSafetyTreeM hn cols)).eval (compOracle σ)).WellFormed
        (transformPt qd fc ∘ σ) (transformSet qd fc S) .univ .x ∧
      ((transformCompM qd (buildCrossSafetyTreeM hn cols)).countQueries
          (compOracle σ) : ℝ) ≤
        381 * ((n : ℝ) * (2 * structuralEntropy S + 66)) := by
    intro qd fc cols hcol
    have hcol' : cols = (fun i ↦ ((transformPt qd fc ∘ σ) i).color) := funext hcol
    rw [hcol', eval_transformCompM qd fc σ, countQueries_transformCompM qd fc σ]
    have ht := theorem_build_cross_safety_tree hn (transformPt_isGeneralPosition qd fc hgp)
      (transformPt_isPermutationOf qd fc hperm)
    dsimp only at ht
    rw [structuralEntropy_transformPt] at ht
    exact ht
  dsimp only
  simp only [buildCrossSafetyForestM, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
    FreeM.countQueries_pure, add_zero]
  refine ⟨fun qd fc ↦ ?_, ?_⟩
  · cases qd <;> cases fc <;> exact (hone _ _ _ fun _ ↦ rfl).1
  · have h1 := (hone .ne false (fun i ↦ (σ i).color) fun _ ↦ rfl).2
    have h2 := (hone .nw false (fun i ↦ (σ i).color) fun _ ↦ rfl).2
    have h3 := (hone .se false (fun i ↦ (σ i).color) fun _ ↦ rfl).2
    have h4 := (hone .sw false (fun i ↦ (σ i).color) fun _ ↦ rfl).2
    have h5 := (hone .ne true (fun i ↦ (σ i).color.flip) fun _ ↦ rfl).2
    have h6 := (hone .nw true (fun i ↦ (σ i).color.flip) fun _ ↦ rfl).2
    have h7 := (hone .se true (fun i ↦ (σ i).color.flip) fun _ ↦ rfl).2
    have h8 := (hone .sw true (fun i ↦ (σ i).color.flip) fun _ ↦ rfl).2
    push_cast
    linarith

end

end Papers.arxiv_2106_05638
