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

public import Papers.arxiv_2106_05638.CompPrimitives
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Papers.arxiv_2106_05638.Geometry

/-!
# Monotone-Stack Sweep Primitives for Direct Visibility Solvers

Shared geometric lemmas, monotone-stack primitives, and exact cross-visibility invariants used
by the `O(m log m)` participating-point solver (`DirectPart`) and the `O(m log m + h)`
visible-pair solver (`DirectAlgs`).

## Main definitions

- `listPts`: point set `Finset ColoredPoint` represented by an index list `Q : List (Fin n)`.
- `yLtDir`, `yAboveOpt`, `cmpYLeDirM`, `popWhileXLeM`, `popWhileXGeM`, `popWhileYAboveM`,
  `collectPairsYAboveM`
- `ColorStackLInv`, `StackRInv`, `IsCrossVis`

## Main results

- `visibleIn_participatingPoints_iff`
- `colorStackLInv_push`, `stackRInv_pop_head`, `isCrossVis_iff_stacks`
- `visible_split_left`, `visible_split_right`, `dc_clog_bound`
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib Cslib.Query
open scoped List

/-- The finite set of points represented by a list of indices `Q : List (Fin n)`. -/
@[expose] noncomputable def listPts {n : ℕ} (σ : Fin n → ColoredPoint) (Q : List (Fin n)) :
    Finset ColoredPoint := by
  classical exact Q.toFinset.image σ

/-- Membership characterization of `listPts`. -/
theorem mem_listPts {n : ℕ} (σ : Fin n → ColoredPoint) (Q : List (Fin n)) (p : ColoredPoint) :
    p ∈ listPts σ Q ↔ ∃ i ∈ Q, σ i = p := by
  classical
  simp [listPts]

/-- Permutation invariance of `listPts`. -/
theorem listPts_perm {n : ℕ} (σ : Fin n → ColoredPoint) {Q₁ Q₂ : List (Fin n)} (h : Q₁ ~ Q₂) :
    listPts σ Q₁ = listPts σ Q₂ := by
  ext p
  simp only [mem_listPts]
  exact exists_congr fun i ↦ and_congr_left' h.mem_iff

/-! ### Visibility preservation on participating points -/

/-- Opposite-colored points in `participatingPoints S` are visible in `participatingPoints S`
if and only if they are visible in `S`. -/
theorem visibleIn_participatingPoints_iff {S : Finset ColoredPoint} (hgp : IsGeneralPosition S)
    {p q : ColoredPoint} (hp : p ∈ participatingPoints S) (hq : q ∈ participatingPoints S)
    (hcol : p.color ≠ q.color) :
    VisibleIn (participatingPoints S) p q ↔ VisibleIn S p q := by
  have hpS : p ∈ S := ((mem_participatingPoints_iff S p).mp hp).1
  have hqS : q ∈ S := ((mem_participatingPoints_iff S q).mp hq).1
  have hpq_ne : p ≠ q := fun h ↦ hcol (congrArg ColoredPoint.color h)
  constructor
  · intro hvis
    refine ⟨hpS, hqS, hpq_ne, fun r hrS hrBox ↦ ?_⟩
    simp only [openSpanBox_iff] at hrBox
    by_cases hrc : r.color ≠ p.color
    · obtain ⟨a, haS, b, hbS, haCol, hbCol, _, _, _, _, hbx1, hbx2, hby1, hby2, hvis_ab⟩ :=
        exists_visible_opposite_in_spanBox hgp hpS hrS hrc.symm
      have hbp_ne : b ≠ p := fun h ↦ hrc (hbCol.symm.trans (congrArg ColoredPoint.color h))
      have hbp_xy := hgp b hbS p hpS hbp_ne
      have hb_in : OpenSpanBox p q b := by
        simp only [openSpanBox_iff]
        have hx1 : min p.x q.x ≤ b.x :=
          le_trans (le_min (min_le_left _ _) (le_of_lt hrBox.1)) hbx1
        have hx2 : b.x ≤ max p.x q.x :=
          le_trans hbx2 (max_le (le_max_left _ _) (le_of_lt hrBox.2.1))
        have hy1 : min p.y q.y ≤ b.y :=
          le_trans (le_min (min_le_left _ _) (le_of_lt hrBox.2.2.1)) hby1
        have hy2 : b.y ≤ max p.y q.y :=
          le_trans hby2 (max_le (le_max_left _ _) (le_of_lt hrBox.2.2.2))
        have hbq_ne : b ≠ q := by
          intro h
          rcases lt_or_gt_of_ne (hgp p hpS q hqS hpq_ne).1 with hlt | hgt
          · rw [max_eq_right (le_of_lt hlt)] at hrBox
            have : max p.x r.x < q.x := max_lt hlt hrBox.2.1
            rw [h] at hbx2; linarith
          · rw [min_eq_right (le_of_lt hgt)] at hrBox
            have : q.x < min p.x r.x := lt_min hgt hrBox.1
            rw [h] at hbx1; linarith
        have hbq_xy := hgp b hbS q hqS hbq_ne
        refine ⟨lt_of_le_of_ne hx1 ?_, lt_of_le_of_ne hx2 ?_,
          lt_of_le_of_ne hy1 ?_, lt_of_le_of_ne hy2 ?_⟩
        · intro heq; rcases min_choice p.x q.x with h | h <;> rw [h] at heq
          · exact hbp_xy.1 heq.symm
          · exact hbq_xy.1 heq.symm
        · intro heq; rcases max_choice p.x q.x with h | h <;> rw [h] at heq
          · exact hbp_xy.1 heq
          · exact hbq_xy.1 heq
        · intro heq; rcases min_choice p.y q.y with h | h <;> rw [h] at heq
          · exact hbp_xy.2 heq.symm
          · exact hbq_xy.2 heq.symm
        · intro heq; rcases max_choice p.y q.y with h | h <;> rw [h] at heq
          · exact hbp_xy.2 heq
          · exact hbq_xy.2 heq
      have hb_part : b ∈ participatingPoints S :=
        (mem_participatingPoints_iff S b).mpr
          ⟨hbS, a, haS, by rw [hbCol, haCol]; exact hrc.symm, VisibleIn.symm hvis_ab⟩
      exact hvis.2.2.2 b hb_part hb_in
    · push Not at hrc
      have hrcq : q.color ≠ r.color := by rw [hrc]; exact hcol.symm
      obtain ⟨a, haS, b, hbS, haCol, hbCol, _, _, _, _, hbx1, hbx2, hby1, hby2, hvis_ab⟩ :=
        exists_visible_opposite_in_spanBox hgp hqS hrS hrcq
      have hbq_ne : b ≠ q := fun h ↦ hrcq ((congrArg ColoredPoint.color h).symm.trans hbCol)
      have hbq_xy := hgp b hbS q hqS hbq_ne
      have hb_in : OpenSpanBox p q b := by
        simp only [openSpanBox_iff]
        have hx1 : min p.x q.x ≤ b.x :=
          le_trans (le_min (min_le_right _ _) (le_of_lt hrBox.1)) hbx1
        have hx2 : b.x ≤ max p.x q.x :=
          le_trans hbx2 (max_le (le_max_right _ _) (le_of_lt hrBox.2.1))
        have hy1 : min p.y q.y ≤ b.y :=
          le_trans (le_min (min_le_right _ _) (le_of_lt hrBox.2.2.1)) hby1
        have hy2 : b.y ≤ max p.y q.y :=
          le_trans hby2 (max_le (le_max_right _ _) (le_of_lt hrBox.2.2.2))
        have hbp_ne : b ≠ p := by
          intro h
          rcases lt_or_gt_of_ne (hgp p hpS q hqS hpq_ne).1 with hlt | hgt
          · rw [min_eq_left (le_of_lt hlt)] at hrBox
            have : p.x < min q.x r.x := lt_min hlt hrBox.1
            rw [h] at hbx1; linarith
          · rw [max_eq_left (le_of_lt hgt)] at hrBox
            have : max q.x r.x < p.x := max_lt hgt hrBox.2.1
            rw [h] at hbx2; linarith
        have hbp_xy := hgp b hbS p hpS hbp_ne
        refine ⟨lt_of_le_of_ne hx1 ?_, lt_of_le_of_ne hx2 ?_,
          lt_of_le_of_ne hy1 ?_, lt_of_le_of_ne hy2 ?_⟩
        · intro heq; rcases min_choice p.x q.x with h | h <;> rw [h] at heq
          · exact hbp_xy.1 heq.symm
          · exact hbq_xy.1 heq.symm
        · intro heq; rcases max_choice p.x q.x with h | h <;> rw [h] at heq
          · exact hbp_xy.1 heq
          · exact hbq_xy.1 heq
        · intro heq; rcases min_choice p.y q.y with h | h <;> rw [h] at heq
          · exact hbp_xy.2 heq.symm
          · exact hbq_xy.2 heq.symm
        · intro heq; rcases max_choice p.y q.y with h | h <;> rw [h] at heq
          · exact hbp_xy.2 heq
          · exact hbq_xy.2 heq
      have hb_part : b ∈ participatingPoints S :=
        (mem_participatingPoints_iff S b).mpr
          ⟨hbS, a, haS, by rw [hbCol, haCol]; exact hrcq, VisibleIn.symm hvis_ab⟩
      exact hvis.2.2.2 b hb_part hb_in
  · intro hvis
    exact ⟨hp, hq, hpq_ne, fun r hrP hrBox ↦
      hvis.2.2.2 r ((mem_participatingPoints_iff S r).mp hrP).1 hrBox⟩

/-! ### Directional `y`-order and monotone-stack operations -/

/-- Strict directional `y`-comparison (`<` if `rev = false`, `>` if `rev = true`). -/
@[expose] def yLtDir {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint) (i j : Fin n) : Prop :=
  if rev then (σ j).y < (σ i).y else (σ i).y < (σ j).y

/-- Transitivity of `yLtDir`. -/
theorem yLtDir_trans {n : ℕ} {rev : Bool} {σ : Fin n → ColoredPoint} {a b c : Fin n}
    (h1 : yLtDir rev σ a b) (h2 : yLtDir rev σ b c) : yLtDir rev σ a c := by
  cases rev <;> simp only [yLtDir, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> linarith

/-- Asymmetry of `yLtDir`. -/
theorem yLtDir_asymm {n : ℕ} {rev : Bool} {σ : Fin n → ColoredPoint} {a b : Fin n}
    (h : yLtDir rev σ a b) : ¬ yLtDir rev σ b a := by
  cases rev <;> simp only [yLtDir, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith

/-- Trichotomy of `yLtDir` under general position. -/
theorem yLtDir_trich {n : ℕ} {rev : Bool} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {a b : Fin n} (hne : a ≠ b) : yLtDir rev σ a b ∨ yLtDir rev σ b a := by
  have hne_y : (σ a).y ≠ (σ b).y :=
    (hgp (σ a) (hperm.mem a) (σ b) (hperm.mem b) (fun h ↦ hne (hperm.1 h))).2
  cases rev <;> simp only [yLtDir, Bool.false_eq_true, ↓reduceIte]
  · exact lt_or_gt_of_ne hne_y
  · exact lt_or_gt_of_ne hne_y.symm

/-- Predicate checking that `i` lies strictly beyond an optional `y`-barrier `b?`. -/
@[expose] def yAboveOpt {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint)
    (b? : Option (Fin n)) (i : Fin n) : Prop :=
  match b? with
  | none => True
  | some b => yLtDir rev σ b i

/-- Comparison-model directional `y`-comparison (`i ≤ j` in `rev` order). -/
@[expose] def cmpYLeDirM {n : ℕ} (rev : Bool) (i j : Fin n) : FreeM (CompOp n) Bool :=
  if rev then cmpAxisM .y j i else cmpAxisM .y i j

/-- Evaluation of `cmpYLeDirM`. -/
@[simp] theorem eval_cmpYLeDirM {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (cmpYLeDirM rev i j).eval (compOracle σ) =
      (by classical exact decide (if rev then (σ j).y ≤ (σ i).y else (σ i).y ≤ (σ j).y)) := by
  classical
  cases rev <;> simp only [cmpYLeDirM, Bool.false_eq_true, ↓reduceIte, eval_cmpAxisM,
    ColoredPoint.coord_y]
  · by_cases h : (σ i).y ≤ (σ j).y <;> simp [h]
  · by_cases h : (σ j).y ≤ (σ i).y <;> simp [h]

/-- Query count of `cmpYLeDirM`. -/
@[simp] theorem countQueries_cmpYLeDirM {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint)
    (i j : Fin n) :
    (cmpYLeDirM rev i j).countQueries (compOracle σ) = 1 := by
  cases rev <;> simp [cmpYLeDirM]

/-- Pop from `st` while `top.x ≤ p.x`. -/
@[expose] def popWhileXLeM {n : ℕ} (p : Fin n) :
    List (Fin n) → FreeM (CompOp n) (List (Fin n))
  | [] => pure []
  | h :: t => do
      let le ← cmpAxisM .x h p
      if le then popWhileXLeM p t else pure (h :: t)

/-- Pop from `st` while `q.x ≤ top.x`. -/
@[expose] def popWhileXGeM {n : ℕ} (q : Fin n) :
    List (Fin n) → FreeM (CompOp n) (List (Fin n))
  | [] => pure []
  | h :: t => do
      let ge ← cmpAxisM .x q h
      if ge then popWhileXGeM q t else pure (h :: t)

/-- Pop from `st` while `yAboveOpt rev σ b? top`, returning `(popped, remaining)`. -/
@[expose] def popWhileYAboveM {n : ℕ} (rev : Bool) (b? : Option (Fin n)) :
    List (Fin n) → FreeM (CompOp n) (List (Fin n) × List (Fin n))
  | [] => pure ([], [])
  | h :: t =>
      match b? with
      | none => do
          let _ ← tickM
          let (popped, rem) ← popWhileYAboveM rev none t
          pure (h :: popped, rem)
      | some b => do
          let le ← cmpYLeDirM rev h b
          if !le then do
            let (popped, rem) ← popWhileYAboveM rev (some b) t
            pure (h :: popped, rem)
          else
            pure ([], h :: t)

/-- Collect `(redIdx, blueIdx)` pairs for all `p` in the prefix of `st` satisfying
`yAboveOpt rev σ b? p`. -/
@[expose] def collectPairsYAboveM {n : ℕ} (rev : Bool) (q : Fin n) (qColor : Color)
    (b? : Option (Fin n)) :
    List (Fin n) → FreeM (CompOp n) (List (Fin n × Fin n))
  | [] => pure []
  | h :: t =>
      let pair := if qColor = .blue then (h, q) else (q, h)
      match b? with
      | none => do
          let _ ← tickM
          let rest ← collectPairsYAboveM rev q qColor none t
          pure (pair :: rest)
      | some b => do
          let le ← cmpYLeDirM rev h b
          if !le then do
            let rest ← collectPairsYAboveM rev q qColor (some b) t
            pure (pair :: rest)
          else
            pure []

/-- Specification of `popWhileXLeM`. -/
theorem popWhileXLeM_spec {n : ℕ} (σ : Fin n → ColoredPoint) (p : Fin n)
    {st : List (Fin n)} (hinc : st.Pairwise (fun a b ↦ (σ a).x < (σ b).x)) :
    let res := (popWhileXLeM p st).eval (compOracle σ)
    res.Sublist st ∧
    res.Pairwise (fun a b ↦ (σ a).x < (σ b).x) ∧
    (∀ i, i ∈ res ↔ i ∈ st ∧ (σ p).x < (σ i).x) := by
  induction st with
  | nil =>
    exact ⟨List.Sublist.slnil, List.Pairwise.nil, by simp [popWhileXLeM]⟩
  | cons h t ih =>
    have hhd := (List.pairwise_cons.mp hinc).1
    have htl := (List.pairwise_cons.mp hinc).2
    obtain ⟨hsub, hpw, hmem⟩ := ih htl
    simp only [popWhileXLeM, FreeM.eval_bind]
    by_cases hle : (σ h).x ≤ (σ p).x
    · have hd : (cmpAxisM .x h p).eval (compOracle σ) = true := by
        classical rw [eval_cmpAxisM]; exact decide_eq_true hle
      simp only [hd, ↓reduceIte]
      refine ⟨hsub.cons _, hpw, fun i ↦ ?_⟩
      rw [hmem, List.mem_cons]
      constructor
      · rintro ⟨hi, hgt⟩; exact ⟨Or.inr hi, hgt⟩
      · rintro ⟨rfl | hi, hgt⟩
        · linarith
        · exact ⟨hi, hgt⟩
    · have hd : (cmpAxisM .x h p).eval (compOracle σ) = false := by
        classical rw [eval_cmpAxisM]; exact decide_eq_false hle
      have hgt_h : (σ p).x < (σ h).x := lt_of_not_ge hle
      simp only [hd, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      refine ⟨List.Sublist.refl _, hinc, fun i ↦ ?_⟩
      constructor
      · intro hi
        refine ⟨hi, ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hgt_h
        · exact lt_trans hgt_h (hhd i hi')
      · exact fun ⟨hi, _⟩ ↦ hi

/-- Specification of `popWhileXGeM`. -/
theorem popWhileXGeM_spec {n : ℕ} (σ : Fin n → ColoredPoint) (q : Fin n)
    {st : List (Fin n)} (hdec : st.Pairwise (fun a b ↦ (σ b).x < (σ a).x)) :
    let res := (popWhileXGeM q st).eval (compOracle σ)
    res.Sublist st ∧
    res.Pairwise (fun a b ↦ (σ b).x < (σ a).x) ∧
    (∀ i, i ∈ res ↔ i ∈ st ∧ (σ i).x < (σ q).x) := by
  induction st with
  | nil =>
    exact ⟨List.Sublist.slnil, List.Pairwise.nil, by simp [popWhileXGeM]⟩
  | cons h t ih =>
    have hhd := (List.pairwise_cons.mp hdec).1
    have htl := (List.pairwise_cons.mp hdec).2
    obtain ⟨hsub, hpw, hmem⟩ := ih htl
    simp only [popWhileXGeM, FreeM.eval_bind]
    by_cases hge : (σ q).x ≤ (σ h).x
    · have hd : (cmpAxisM .x q h).eval (compOracle σ) = true := by
        classical rw [eval_cmpAxisM]; exact decide_eq_true hge
      simp only [hd, ↓reduceIte]
      refine ⟨hsub.cons _, hpw, fun i ↦ ?_⟩
      rw [hmem, List.mem_cons]
      constructor
      · rintro ⟨hi, hlt⟩; exact ⟨Or.inr hi, hlt⟩
      · rintro ⟨rfl | hi, hlt⟩
        · linarith
        · exact ⟨hi, hlt⟩
    · have hd : (cmpAxisM .x q h).eval (compOracle σ) = false := by
        classical rw [eval_cmpAxisM]; exact decide_eq_false hge
      have hlt_h : (σ h).x < (σ q).x := lt_of_not_ge hge
      simp only [hd, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      refine ⟨List.Sublist.refl _, hdec, fun i ↦ ?_⟩
      constructor
      · intro hi
        refine ⟨hi, ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hlt_h
        · exact lt_trans (hhd i hi') hlt_h
      · exact fun ⟨hi, _⟩ ↦ hi

/-- Specification of `popWhileYAboveM`. -/
theorem popWhileYAboveM_spec {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint)
    (b? : Option (Fin n)) {st : List (Fin n)}
    (hdecY : st.Pairwise (fun a b ↦ yLtDir rev σ b a)) :
    let res := (popWhileYAboveM rev b? st).eval (compOracle σ)
    res.2.Sublist st ∧
    (∀ i, i ∈ res.1 ↔ i ∈ st ∧ yAboveOpt rev σ b? i) ∧
    (∀ i, i ∈ res.2 ↔ i ∈ st ∧ ¬ yAboveOpt rev σ b? i) := by
  induction st with
  | nil =>
    exact ⟨List.Sublist.slnil, by simp [popWhileYAboveM], by simp [popWhileYAboveM]⟩
  | cons h t ih =>
    have hhd := (List.pairwise_cons.mp hdecY).1
    have htl := (List.pairwise_cons.mp hdecY).2
    obtain ⟨hsub, hmem1, hmem2⟩ := ih htl
    cases b? with
    | none =>
      simp only [popWhileYAboveM, FreeM.eval_bind, FreeM.eval_pure, yAboveOpt]
      refine ⟨hsub.cons _, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [List.mem_cons, hmem1, List.mem_cons]; simp [yAboveOpt]
      · rw [hmem2]; simp [yAboveOpt]
    | some b =>
      simp only [popWhileYAboveM, FreeM.eval_bind]
      have hnot_iff : (¬ (if rev then (σ b).y ≤ (σ h).y else (σ h).y ≤ (σ b).y)) ↔
          yLtDir rev σ b h := by
        cases rev <;> simp [yLtDir]
      by_cases hle : if rev then (σ b).y ≤ (σ h).y else (σ h).y ≤ (σ b).y
      · have hd : (cmpYLeDirM rev h b).eval (compOracle σ) = true := by
          classical rw [eval_cmpYLeDirM]; exact decide_eq_true hle
        have hnot_h : ¬ yLtDir rev σ b h := fun hc ↦ hnot_iff.mpr hc hle
        simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
        refine ⟨List.Sublist.refl _, fun i ↦ ?_, fun i ↦ ?_⟩
        · simp only [List.not_mem_nil, false_iff, not_and]
          intro hi hya
          rcases List.mem_cons.mp hi with rfl | hi'
          · exact hnot_h hya
          · exact hnot_h (yLtDir_trans hya (hhd i hi'))
        · constructor
          · intro hi
            refine ⟨hi, fun hya ↦ ?_⟩
            rcases List.mem_cons.mp hi with rfl | hi'
            · exact hnot_h hya
            · exact hnot_h (yLtDir_trans hya (hhd i hi'))
          · exact fun ⟨hi, _⟩ ↦ hi
      · have hd : (cmpYLeDirM rev h b).eval (compOracle σ) = false := by
          classical rw [eval_cmpYLeDirM]; exact decide_eq_false hle
        have hy_h : yLtDir rev σ b h := hnot_iff.mp hle
        simp only [hd, Bool.not_false, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure]
        refine ⟨hsub.cons _, fun i ↦ ?_, fun i ↦ ?_⟩
        · rw [List.mem_cons, hmem1, List.mem_cons]
          constructor
          · rintro (rfl | ⟨hi, hya⟩)
            · exact ⟨Or.inl rfl, hy_h⟩
            · exact ⟨Or.inr hi, hya⟩
          · rintro ⟨rfl | hi, hya⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hi, hya⟩
        · rw [hmem2, List.mem_cons]
          constructor
          · rintro ⟨hi, hna⟩; exact ⟨Or.inr hi, hna⟩
          · rintro ⟨rfl | hi, hna⟩
            · exact absurd hy_h hna
            · exact ⟨hi, hna⟩

/-- Specification of `collectPairsYAboveM`. -/
theorem collectPairsYAboveM_spec {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint)
    (q : Fin n) (qColor : Color) (b? : Option (Fin n)) {st : List (Fin n)}
    (hdecY : st.Pairwise (fun a b ↦ yLtDir rev σ b a)) (hnd : st.Nodup) :
    let res := (collectPairsYAboveM rev q qColor b? st).eval (compOracle σ)
    res.Nodup ∧
    ∀ pair, pair ∈ res ↔
      ∃ p ∈ st, yAboveOpt rev σ b? p ∧
        pair = if qColor = .blue then (p, q) else (q, p) := by
  induction st with
  | nil => simp [collectPairsYAboveM]
  | cons h t ih =>
    have hhd := (List.pairwise_cons.mp hdecY).1
    have htl := (List.pairwise_cons.mp hdecY).2
    have hnd_h := (List.nodup_cons.mp hnd).1
    have hnd_t := (List.nodup_cons.mp hnd).2
    obtain ⟨hnd_r, hmem_r⟩ := ih htl hnd_t
    have hnot_mem : ∀ (pair : Fin n × Fin n),
        (if qColor = .blue then (h, q) else (q, h)) = pair →
        (∀ x, x ∈ (collectPairsYAboveM rev q qColor b? t).eval (compOracle σ) →
          ∃ p ∈ t, x = if qColor = .blue then (p, q) else (q, p)) →
        pair ∉ (collectPairsYAboveM rev q qColor b? t).eval (compOracle σ) := by
      intro pair hpeq hall hmem
      obtain ⟨p, hp, hxeq⟩ := hall pair hmem
      have h1 : (if qColor = .blue then (h, q) else (q, h)) =
          (if qColor = .blue then (p, q) else (q, p)) := hpeq.trans hxeq
      have hhp : h = p := by
        cases qColor <;> simp only [↓reduceIte, reduceCtorEq, Prod.mk.injEq] at h1
        · exact h1.2
        · exact h1.1
      exact hnd_h (hhp ▸ hp)
    cases b? with
    | none =>
      simp only [collectPairsYAboveM, FreeM.eval_bind, FreeM.eval_pure, List.nodup_cons]
      refine ⟨⟨hnot_mem _ rfl fun x hx ↦ by
          obtain ⟨p, hp, _, hxeq⟩ := (hmem_r x).mp hx; exact ⟨p, hp, hxeq⟩, hnd_r⟩, fun pair ↦ ?_⟩
      rw [List.mem_cons, hmem_r]
      constructor
      · rintro (rfl | ⟨p, hp, hya, rfl⟩)
        · exact ⟨h, List.mem_cons_self, trivial, rfl⟩
        · exact ⟨p, List.mem_cons_of_mem h hp, hya, rfl⟩
      · rintro ⟨p, hp, hya, rfl⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inl rfl
        · exact Or.inr ⟨p, hp', hya, rfl⟩
    | some b =>
      simp only [collectPairsYAboveM, FreeM.eval_bind]
      have hnot_iff : (¬ (if rev then (σ b).y ≤ (σ h).y else (σ h).y ≤ (σ b).y)) ↔
          yLtDir rev σ b h := by
        cases rev <;> simp [yLtDir]
      by_cases hle : if rev then (σ b).y ≤ (σ h).y else (σ h).y ≤ (σ b).y
      · have hd : (cmpYLeDirM rev h b).eval (compOracle σ) = true := by
          classical rw [eval_cmpYLeDirM]; exact decide_eq_true hle
        have hnot_h : ¬ yLtDir rev σ b h := fun hc ↦ hnot_iff.mpr hc hle
        simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
        refine ⟨List.nodup_nil, fun pair ↦ ?_⟩
        simp only [List.not_mem_nil, false_iff, not_exists, not_and]
        intro p hp hya _
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hnot_h hya
        · exact hnot_h (yLtDir_trans hya (hhd p hp'))
      · have hd : (cmpYLeDirM rev h b).eval (compOracle σ) = false := by
          classical rw [eval_cmpYLeDirM]; exact decide_eq_false hle
        have hy_h : yLtDir rev σ b h := hnot_iff.mp hle
        simp only [hd, Bool.not_false, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure,
          List.nodup_cons]
        refine ⟨⟨hnot_mem _ rfl fun x hx ↦ by
            obtain ⟨p, hp, _, hxeq⟩ := (hmem_r x).mp hx; exact ⟨p, hp, hxeq⟩, hnd_r⟩, fun pair ↦ ?_⟩
        rw [List.mem_cons, hmem_r]
        constructor
        · rintro (rfl | ⟨p, hp, hya, rfl⟩)
          · exact ⟨h, List.mem_cons_self, hy_h, rfl⟩
          · exact ⟨p, List.mem_cons_of_mem h hp, hya, rfl⟩
        · rintro ⟨p, hp, hya, rfl⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inl rfl
          · exact Or.inr ⟨p, hp', hya, rfl⟩

/-- Amortized query bound for `popWhileXLeM`. -/
theorem popWhileXLeM_cost {n : ℕ} (σ : Fin n → ColoredPoint) (a : Fin n) (st : List (Fin n)) :
    (popWhileXLeM a st).countQueries (compOracle σ) +
      ((popWhileXLeM a st).eval (compOracle σ)).length ≤ st.length + 1 := by
  induction st with
  | nil => simp [popWhileXLeM]
  | cons h t iht =>
    simp only [popWhileXLeM, FreeM.countQueries_bind, countQueries_cmpAxisM,
      FreeM.eval_bind, eval_cmpAxisM, List.length_cons]
    split_ifs
    · omega
    · simp only [FreeM.countQueries_pure, FreeM.eval_pure, List.length_cons]; omega

/-- Amortized query bound for `popWhileXGeM`. -/
theorem popWhileXGeM_cost {n : ℕ} (σ : Fin n → ColoredPoint) (a : Fin n) (st : List (Fin n)) :
    (popWhileXGeM a st).countQueries (compOracle σ) +
      ((popWhileXGeM a st).eval (compOracle σ)).length ≤ st.length + 1 := by
  induction st with
  | nil => simp [popWhileXGeM]
  | cons h t iht =>
    simp only [popWhileXGeM, FreeM.countQueries_bind, countQueries_cmpAxisM,
      FreeM.eval_bind, eval_cmpAxisM, List.length_cons]
    split_ifs
    · omega
    · simp only [FreeM.countQueries_pure, FreeM.eval_pure, List.length_cons]; omega

/-- Amortized query bound for `popWhileYAboveM`. -/
theorem popWhileYAboveM_cost {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint)
    (b? : Option (Fin n)) (st : List (Fin n)) :
    (popWhileYAboveM rev b? st).countQueries (compOracle σ) +
      ((popWhileYAboveM rev b? st).eval (compOracle σ)).2.length ≤ st.length + 1 := by
  induction st with
  | nil => simp [popWhileYAboveM]
  | cons h t iht =>
    cases b? with
    | none =>
      simp only [popWhileYAboveM, FreeM.countQueries_bind, countQueries_tickM,
        FreeM.countQueries_pure, add_zero, FreeM.eval_bind, FreeM.eval_pure, List.length_cons]
      omega
    | some b =>
      simp only [popWhileYAboveM, FreeM.countQueries_bind, countQueries_cmpYLeDirM,
        FreeM.eval_bind, List.length_cons]
      split_ifs
      · simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
          FreeM.eval_bind, FreeM.eval_pure]
        omega
      · simp only [FreeM.countQueries_pure, FreeM.eval_pure, List.length_cons]; omega

/-- Output-sensitive query bound for `collectPairsYAboveM`. -/
theorem collectPairsYAboveM_cost {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint)
    (q : Fin n) (qColor : Color) (b? : Option (Fin n)) (st : List (Fin n)) :
    (collectPairsYAboveM rev q qColor b? st).countQueries (compOracle σ) ≤
      ((collectPairsYAboveM rev q qColor b? st).eval (compOracle σ)).length + 1 := by
  induction st with
  | nil => simp [collectPairsYAboveM]
  | cons h t iht =>
    cases b? with
    | none =>
      simp only [collectPairsYAboveM, FreeM.countQueries_bind, countQueries_tickM,
        FreeM.countQueries_pure, add_zero, FreeM.eval_bind, FreeM.eval_pure, List.length_cons]
      omega
    | some b =>
      simp only [collectPairsYAboveM, FreeM.countQueries_bind, countQueries_cmpYLeDirM,
        FreeM.eval_bind]
      by_cases hcond : (!(cmpYLeDirM rev h b).eval (compOracle σ)) = true
      · simp only [hcond, ↓reduceIte, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
          FreeM.eval_bind, FreeM.eval_pure, List.length_cons]
        omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_pure,
          FreeM.eval_pure, List.length_nil]
        omega

/-! ### Stack invariants and exact cross-visibility characterization -/

/-- Monotone-stack invariant for `L`-points of color `c`. -/
@[expose] def ColorStackLInv {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint) (c : Color)
    (seenL st : List (Fin n)) : Prop :=
  st.Pairwise (fun a b ↦ yLtDir rev σ b a) ∧
  st.Pairwise (fun a b ↦ (σ a).x < (σ b).x) ∧
  st.Nodup ∧
  ∀ p, p ∈ st ↔
    p ∈ seenL ∧ (σ p).color = c ∧ ∀ p' ∈ seenL, yLtDir rev σ p p' → (σ p').x < (σ p).x

/-- Monotone-stack invariant for `R`-points. -/
@[expose] def StackRInv {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint)
    (seenR st : List (Fin n)) : Prop :=
  st.Pairwise (fun a b ↦ yLtDir rev σ b a) ∧
  st.Pairwise (fun a b ↦ (σ b).x < (σ a).x) ∧
  ∀ q', q' ∈ st ↔
    q' ∈ seenR ∧ ∀ q'' ∈ seenR, yLtDir rev σ q' q'' → (σ q').x < (σ q'').x

/-- Cross-visibility predicate between `p ∈ L` and `q ∈ R` in direction `rev`. -/
@[expose] def IsCrossVis {n : ℕ} (rev : Bool) (σ : Fin n → ColoredPoint) (L R : List (Fin n))
    (p q : Fin n) : Prop :=
  p ∈ L ∧ q ∈ R ∧ (σ p).color ≠ (σ q).color ∧ yLtDir rev σ p q ∧
    VisibleIn (listPts σ (L ++ R)) (σ p) (σ q)

/-- Updating `ColorStackLInv` when a new `L`-point `p` arrives. -/
theorem colorStackLInv_push {n : ℕ} {rev : Bool} {σ : Fin n → ColoredPoint}
    {c : Color} {seenL st : List (Fin n)} {p : Fin n}
    (hinv : ColorStackLInv rev σ c seenL st)
    (hfresh : ∀ p' ∈ seenL, yLtDir rev σ p' p) :
    let st' := (popWhileXLeM p st).eval (compOracle σ)
    let st'' := if (σ p).color = c then p :: st' else st'
    ColorStackLInv rev σ c (p :: seenL) st'' := by
  obtain ⟨hdecY, hincX, hnd, hmem⟩ := hinv
  obtain ⟨hsub, hincX', hmem'⟩ := popWhileXLeM_spec σ p hincX
  set st' := (popWhileXLeM p st).eval (compOracle σ)
  have hdecY' : st'.Pairwise (fun a b ↦ yLtDir rev σ b a) := hdecY.sublist hsub
  have hnd' : st'.Nodup := hnd.sublist hsub
  have hnot_in : p ∉ st' := fun hp ↦ by
    have h1 := (hmem p).mp (hsub.subset hp)
    exact yLtDir_asymm (hfresh p h1.1) (hfresh p h1.1)
  have hchar : ∀ a, a ∈ st' ↔
      a ∈ seenL ∧ (σ a).color = c ∧
        ∀ p' ∈ p :: seenL, yLtDir rev σ a p' → (σ p').x < (σ a).x := by
    intro a
    rw [hmem', hmem]
    constructor
    · rintro ⟨⟨haL, hac, hall⟩, hpx⟩
      refine ⟨haL, hac, fun p' hp' hy ↦ ?_⟩
      rcases List.mem_cons.mp hp' with rfl | hp''
      · exact hpx
      · exact hall p' hp'' hy
    · rintro ⟨haL, hac, hall⟩
      refine ⟨⟨haL, hac, fun p' hp' hy ↦ hall p' (List.mem_cons_of_mem p hp') hy⟩,
        hall p List.mem_cons_self (hfresh a haL)⟩
  by_cases hpc : (σ p).color = c
  · simp only [hpc, ↓reduceIte]
    refine ⟨List.pairwise_cons.mpr ⟨fun a ha ↦ hfresh a ((hchar a).mp ha).1, hdecY'⟩,
      List.pairwise_cons.mpr ⟨fun a ha ↦ ((hmem' a).mp ha).2, hincX'⟩,
      List.nodup_cons.mpr ⟨hnot_in, hnd'⟩, fun a ↦ ?_⟩
    rw [List.mem_cons, hchar]
    constructor
    · rintro (rfl | ⟨haL, hac, hall⟩)
      · refine ⟨List.mem_cons_self, hpc, fun p' hp' hy ↦ ?_⟩
        rcases List.mem_cons.mp hp' with rfl | hp''
        · exact absurd hy (yLtDir_asymm hy)
        · exact absurd hy (yLtDir_asymm (hfresh p' hp''))
      · exact ⟨List.mem_cons_of_mem p haL, hac, hall⟩
    · rintro ⟨ha, hac, hall⟩
      rcases List.mem_cons.mp ha with rfl | haL
      · exact Or.inl rfl
      · exact Or.inr ⟨haL, hac, hall⟩
  · simp only [hpc, ↓reduceIte]
    refine ⟨hdecY', hincX', hnd', fun a ↦ ?_⟩
    rw [hchar]
    constructor
    · rintro ⟨haL, hac, hall⟩; exact ⟨List.mem_cons_of_mem p haL, hac, hall⟩
    · rintro ⟨ha, hac, hall⟩
      rcases List.mem_cons.mp ha with rfl | haL
      · exact absurd hac hpc
      · exact ⟨haL, hac, hall⟩

/-- Updating `StackRInv` and characterizing the `y`-barrier `st'.head?` when `q ∈ R` arrives. -/
theorem stackRInv_pop_head {n : ℕ} {rev : Bool} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {seenR st : List (Fin n)} {q : Fin n}
    (hinv : StackRInv rev σ seenR st)
    (hfresh : ∀ q' ∈ seenR, yLtDir rev σ q' q) :
    let st' := (popWhileXGeM q st).eval (compOracle σ)
    StackRInv rev σ (q :: seenR) (q :: st') ∧
    ∀ p : Fin n,
      (yAboveOpt rev σ st'.head? p ↔
        ∀ q' ∈ seenR, (σ q').x < (σ q).x → yLtDir rev σ q' p) := by
  obtain ⟨hdecY, hdecX, hmem⟩ := hinv
  obtain ⟨hsub, hdecX', hmem'⟩ := popWhileXGeM_spec σ q hdecX
  set st' := (popWhileXGeM q st).eval (compOracle σ)
  have hdecY' : st'.Pairwise (fun a b ↦ yLtDir rev σ b a) := hdecY.sublist hsub
  have hchar : ∀ a, a ∈ st' ↔
      a ∈ seenR ∧ ∀ q'' ∈ q :: seenR, yLtDir rev σ a q'' → (σ a).x < (σ q'').x := by
    intro a
    rw [hmem', hmem]
    constructor
    · rintro ⟨⟨haR, hall⟩, haq⟩
      refine ⟨haR, fun q'' hq'' hy ↦ ?_⟩
      rcases List.mem_cons.mp hq'' with rfl | hq'''
      · exact haq
      · exact hall q'' hq''' hy
    · rintro ⟨haR, hall⟩
      refine ⟨⟨haR, fun q'' hq'' hy ↦ hall q'' (List.mem_cons_of_mem q hq'') hy⟩,
        hall q List.mem_cons_self (hfresh a haR)⟩
  constructor
  · refine ⟨List.pairwise_cons.mpr ⟨fun a ha ↦ hfresh a ((hchar a).mp ha).1, hdecY'⟩,
      List.pairwise_cons.mpr ⟨fun a ha ↦ ((hmem' a).mp ha).2, hdecX'⟩, fun a ↦ ?_⟩
    rw [List.mem_cons, hchar]
    constructor
    · rintro (rfl | ⟨haR, hall⟩)
      · refine ⟨List.mem_cons_self, fun q'' hq'' hy ↦ ?_⟩
        rcases List.mem_cons.mp hq'' with rfl | hq'''
        · exact absurd hy (yLtDir_asymm hy)
        · exact absurd hy (yLtDir_asymm (hfresh q'' hq'''))
      · exact ⟨List.mem_cons_of_mem q haR, hall⟩
    · rintro ⟨ha, hall⟩
      rcases List.mem_cons.mp ha with rfl | haR
      · exact Or.inl rfl
      · exact Or.inr ⟨haR, hall⟩
  · have hex_max : ∀ (T : Finset (Fin n)), T.Nonempty →
        ∃ m ∈ T, ∀ x ∈ T, x ≠ m → yLtDir rev σ x m := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => exact absurd hT Finset.not_nonempty_empty
      | insert a s ha ih =>
        rcases s.eq_empty_or_nonempty with rfl | hs
        · exact ⟨a, Finset.mem_singleton_self a, fun x hx hxa ↦
            absurd (Finset.mem_singleton.mp hx) hxa⟩
        · obtain ⟨m, hm, hmall⟩ := ih hs
          have ham : a ≠ m := fun h ↦ ha (h ▸ hm)
          rcases yLtDir_trich hgp hperm ham with hlt | hgt
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact hlt
            · exact hmall x hxs hxm
          · refine ⟨a, Finset.mem_insert_self a s, fun x hx hxa ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact absurd rfl hxa
            · by_cases hxm : x = m
              · subst hxm; exact hgt
              · exact yLtDir_trans (hmall x hxs hxm) hgt
    intro p
    cases hst' : st' with
    | nil =>
      simp only [List.head?_nil, yAboveOpt, true_iff]
      intro q' hq' hq'x
      exfalso
      classical
      let T : Finset (Fin n) := seenR.toFinset.filter (fun x ↦ (σ x).x < (σ q).x)
      have hTne : T.Nonempty := ⟨q', Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq', hq'x⟩⟩
      obtain ⟨m, hmT, hmmax⟩ := hex_max T hTne
      have hmR : m ∈ seenR := List.mem_toFinset.mp (Finset.mem_filter.mp hmT).1
      have hmx : (σ m).x < (σ q).x := (Finset.mem_filter.mp hmT).2
      have hm_in_st' : m ∈ st' := by
        rw [hchar]
        refine ⟨hmR, fun q'' hq'' hmy ↦ ?_⟩
        rcases List.mem_cons.mp hq'' with rfl | hq''R
        · exact hmx
        · by_contra hnot
          have hne : q'' ≠ m := fun h ↦ by subst h; exact yLtDir_asymm hmy hmy
          have hne_x := (hgp (σ q'') (hperm.mem q'') (σ m) (hperm.mem m)
            (fun h ↦ hne (hperm.1 h))).1
          have hq''x : (σ q'').x < (σ m).x := lt_of_le_of_ne (le_of_not_gt hnot) hne_x
          have hq''T : q'' ∈ T :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq''R, lt_trans hq''x hmx⟩
          exact yLtDir_asymm hmy (hmmax q'' hq''T hne)
      rw [hst'] at hm_in_st'
      cases hm_in_st'
    | cons b tl =>
      simp only [List.head?_cons, yAboveOpt]
      have hb_in : b ∈ st' := by rw [hst']; exact List.mem_cons_self
      have hbR : b ∈ seenR := ((hchar b).mp hb_in).1
      have hbx : (σ b).x < (σ q).x := ((hchar b).mp hb_in).2 q List.mem_cons_self (hfresh b hbR)
      constructor
      · intro hbp q' hq' hq'x
        by_cases hq'b : q' = b
        · subst hq'b; exact hbp
        · have hq'ltb : yLtDir rev σ q' b := by
            by_contra hnot
            have hbq' : yLtDir rev σ b q' :=
              (yLtDir_trich hgp hperm hq'b).resolve_left hnot
            classical
            let T : Finset (Fin n) := seenR.toFinset.filter (fun x ↦ (σ x).x < (σ q).x)
            have hTne : T.Nonempty :=
              ⟨q', Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq', hq'x⟩⟩
            obtain ⟨m, hmT, hmmax⟩ := hex_max T hTne
            have hmR : m ∈ seenR := List.mem_toFinset.mp (Finset.mem_filter.mp hmT).1
            have hmx : (σ m).x < (σ q).x := (Finset.mem_filter.mp hmT).2
            have hm_in_st' : m ∈ st' := by
              rw [hchar]
              refine ⟨hmR, fun q'' hq'' hmy ↦ ?_⟩
              rcases List.mem_cons.mp hq'' with rfl | hq''R
              · exact hmx
              · by_contra hnot'
                have hne : q'' ≠ m := fun h ↦ by subst h; exact yLtDir_asymm hmy hmy
                have hne_x := (hgp (σ q'') (hperm.mem q'') (σ m) (hperm.mem m)
                  (fun h ↦ hne (hperm.1 h))).1
                have hq''x : (σ q'').x < (σ m).x := lt_of_le_of_ne (le_of_not_gt hnot') hne_x
                have hq''T : q'' ∈ T :=
                  Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq''R, lt_trans hq''x hmx⟩
                exact yLtDir_asymm hmy (hmmax q'' hq''T hne)
            have hbm : yLtDir rev σ b m := by
              by_cases hq'm : q' = m
              · subst hq'm; exact hbq'
              · exact yLtDir_trans hbq' (hmmax q'
                  (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq', hq'x⟩) hq'm)
            rw [hst'] at hm_in_st' hdecY'
            rcases List.mem_cons.mp hm_in_st' with rfl | hm_tl
            · exact yLtDir_asymm hbm hbm
            · exact yLtDir_asymm hbm ((List.pairwise_cons.mp hdecY').1 m hm_tl)
          exact yLtDir_trans hq'ltb hbp
      · intro hall
        exact hall b hbR hbx

/-- Exact cross-visibility characterization in `listPts σ (L ++ R)`. -/
theorem visible_cross_iff {n : ℕ} {rev : Bool} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {L R : List (Fin n)}
    (hsep : ∀ a ∈ L, ∀ b ∈ R, (σ a).x < (σ b).x)
    {p q : Fin n} (hpL : p ∈ L) (hqR : q ∈ R) (hypq : yLtDir rev σ p q) :
    VisibleIn (listPts σ (L ++ R)) (σ p) (σ q) ↔
      (∀ p' ∈ L, yLtDir rev σ p' q → yLtDir rev σ p p' → (σ p').x < (σ p).x) ∧
      (∀ q' ∈ R, yLtDir rev σ q' q → (σ q').x < (σ q).x → yLtDir rev σ q' p) := by
  have hpqx : (σ p).x < (σ q).x := hsep p hpL q hqR
  have hpq_ne : σ p ≠ σ q := fun h ↦ by
    have := congrArg ColoredPoint.x h; linarith
  have hp_mem : σ p ∈ listPts σ (L ++ R) :=
    (mem_listPts σ (L ++ R) (σ p)).mpr ⟨p, List.mem_append_left R hpL, rfl⟩
  have hq_mem : σ q ∈ listPts σ (L ++ R) :=
    (mem_listPts σ (L ++ R) (σ q)).mpr ⟨q, List.mem_append_right L hqR, rfl⟩
  have hbox_iff : ∀ r : Fin n,
      OpenSpanBox (σ p) (σ q) (σ r) ↔
        (σ p).x < (σ r).x ∧ (σ r).x < (σ q).x ∧
          yLtDir rev σ p r ∧ yLtDir rev σ r q := by
    intro r
    simp only [openSpanBox_iff, min_eq_left (le_of_lt hpqx), max_eq_right (le_of_lt hpqx)]
    cases rev <;> simp only [yLtDir, Bool.false_eq_true, ↓reduceIte] at hypq ⊢
    · rw [min_eq_left (le_of_lt hypq), max_eq_right (le_of_lt hypq)]
    · rw [min_eq_right (le_of_lt hypq), max_eq_left (le_of_lt hypq)]
      tauto
  constructor
  · intro hvis
    constructor
    · intro p' hp'L hp'q hpp'
      have hnot : ¬ OpenSpanBox (σ p) (σ q) (σ p') :=
        hvis.2.2.2 (σ p') ((mem_listPts σ (L ++ R) (σ p')).mpr
          ⟨p', List.mem_append_left R hp'L, rfl⟩)
      rw [hbox_iff] at hnot
      have hp'qx : (σ p').x < (σ q).x := hsep p' hp'L q hqR
      have hne : p' ≠ p := fun h ↦ by subst h; exact yLtDir_asymm hpp' hpp'
      have hne_x := (hgp (σ p') (hperm.mem p') (σ p) (hperm.mem p) (fun h ↦ hne (hperm.1 h))).1
      have hle : (σ p').x ≤ (σ p).x := by
        by_contra h; exact hnot ⟨lt_of_not_ge h, hp'qx, hpp', hp'q⟩
      exact lt_of_le_of_ne hle hne_x
    · intro q' hq'R hq'q hq'x
      have hnot : ¬ OpenSpanBox (σ p) (σ q) (σ q') :=
        hvis.2.2.2 (σ q') ((mem_listPts σ (L ++ R) (σ q')).mpr
          ⟨q', List.mem_append_right L hq'R, rfl⟩)
      rw [hbox_iff] at hnot
      have hpq'x : (σ p).x < (σ q').x := hsep p hpL q' hq'R
      have hne : q' ≠ p := fun h ↦ by subst h; linarith
      rcases yLtDir_trich hgp hperm hne with hlt | hgt
      · exact hlt
      · exact absurd ⟨hpq'x, hq'x, hgt, hq'q⟩ hnot
  · rintro ⟨hL_ok, hR_ok⟩
    refine ⟨hp_mem, hq_mem, hpq_ne, fun w hw hbox ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := (mem_listPts σ (L ++ R) w).mp hw
    rw [hbox_iff] at hbox
    rcases List.mem_append.mp hr with hrL | hrR
    · have := hL_ok r hrL hbox.2.2.2 hbox.2.2.1; linarith
    · exact yLtDir_asymm hbox.2.2.1 (hR_ok r hrR hbox.2.2.2 hbox.2.1)

/-- Exact characterization of `IsCrossVis` at the moment `q ∈ R` is processed. -/
theorem isCrossVis_iff_stacks {n : ℕ} {rev : Bool} {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {L R seenL seenR yL yR oppL stackR : List (Fin n)} {q : Fin n}
    (hsep : ∀ a ∈ L, ∀ b ∈ R, (σ a).x < (σ b).x)
    (hL_perm : seenL ++ yL ~ L) (hR_perm : seenR ++ q :: yR ~ R)
    (hseenL_lt : ∀ a ∈ seenL, yLtDir rev σ a q)
    (hyL_gt : ∀ a ∈ yL, yLtDir rev σ q a)
    (hseenR_lt : ∀ b ∈ seenR, yLtDir rev σ b q)
    (hyR_gt : ∀ b ∈ yR, yLtDir rev σ q b)
    (hOpp : ColorStackLInv rev σ (σ q).color.flip seenL oppL)
    (hStackR : StackRInv rev σ seenR stackR) :
    let stackR' := (popWhileXGeM q stackR).eval (compOracle σ)
    ∀ p : Fin n, IsCrossVis rev σ L R p q ↔ p ∈ oppL ∧ yAboveOpt rev σ stackR'.head? p := by
  have hqR : q ∈ R := hR_perm.mem_iff.mp (List.mem_append_right seenR List.mem_cons_self)
  have hseenL_sub : ∀ a ∈ seenL, a ∈ L := fun a ha ↦
    hL_perm.mem_iff.mp (List.mem_append_left yL ha)
  have hR_pop := (stackRInv_pop_head hgp hperm hStackR hseenR_lt).2
  dsimp only
  intro p
  rw [hOpp.2.2.2 p, hR_pop p]
  constructor
  · rintro ⟨hpL, _, hcol, hypq, hvis⟩
    have hp_seenL : p ∈ seenL := by
      rcases List.mem_append.mp (hL_perm.mem_iff.mpr hpL) with h1 | h2
      · exact h1
      · exact absurd hypq (yLtDir_asymm (hyL_gt p h2))
    obtain ⟨hL_ok, hR_ok⟩ := (visible_cross_iff hgp hperm hsep hpL hqR hypq).mp hvis
    refine ⟨⟨hp_seenL, ?_, fun p' hp' hpp' ↦
        hL_ok p' (hseenL_sub p' hp') (hseenL_lt p' hp') hpp'⟩,
      fun q' hq' hq'x ↦ hR_ok q' (hR_perm.mem_iff.mp (List.mem_append_left (q :: yR) hq'))
        (hseenR_lt q' hq') hq'x⟩
    cases hcq : (σ q).color <;> cases hcp : (σ p).color <;> simp_all
  · rintro ⟨⟨hp_seenL, hpc, hallL⟩, hallR⟩
    have hpL : p ∈ L := hseenL_sub p hp_seenL
    have hypq : yLtDir rev σ p q := hseenL_lt p hp_seenL
    have hcol : (σ p).color ≠ (σ q).color := by
      rw [hpc]; exact Color.flip_ne_self _
    refine ⟨hpL, hqR, hcol, hypq, (visible_cross_iff hgp hperm hsep hpL hqR hypq).mpr ⟨?_, ?_⟩⟩
    · intro p' hp'L hp'q hpp'
      have hp'_seen : p' ∈ seenL := by
        rcases List.mem_append.mp (hL_perm.mem_iff.mpr hp'L) with h1 | h2
        · exact h1
        · exact absurd hp'q (yLtDir_asymm (hyL_gt p' h2))
      exact hallL p' hp'_seen hpp'
    · intro q' hq'R hq'q hq'x
      have hq'_seen : q' ∈ seenR := by
        rcases List.mem_append.mp (hR_perm.mem_iff.mpr hq'R) with h1 | h2
        · exact h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact absurd hq'q (yLtDir_asymm hq'q)
          · exact absurd hq'q (yLtDir_asymm (hyR_gt q' h3))
      exact hallR q' hq'_seen hq'x

/-! ### Divide-and-conquer split and recurrence helpers -/

/-- Visibility between two points in the left half `L` is unaffected by `R`. -/
theorem visible_split_left {n : ℕ} {σ : Fin n → ColoredPoint} {L R : List (Fin n)}
    (hsep : ∀ a ∈ L, ∀ b ∈ R, (σ a).x < (σ b).x)
    {u v : Fin n} (hu : u ∈ L) (hv : v ∈ L) :
    VisibleIn (listPts σ (L ++ R)) (σ u) (σ v) ↔ VisibleIn (listPts σ L) (σ u) (σ v) := by
  have huL : σ u ∈ listPts σ L := (mem_listPts σ L _).mpr ⟨u, hu, rfl⟩
  have hvL : σ v ∈ listPts σ L := (mem_listPts σ L _).mpr ⟨v, hv, rfl⟩
  have huLR : σ u ∈ listPts σ (L ++ R) :=
    (mem_listPts σ (L ++ R) _).mpr ⟨u, List.mem_append_left R hu, rfl⟩
  have hvLR : σ v ∈ listPts σ (L ++ R) :=
    (mem_listPts σ (L ++ R) _).mpr ⟨v, List.mem_append_left R hv, rfl⟩
  constructor
  · intro h
    refine ⟨huL, hvL, h.2.2.1, fun r hr hrBox ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := (mem_listPts σ L r).mp hr
    exact h.2.2.2 (σ w) ((mem_listPts σ (L ++ R) _).mpr ⟨w, List.mem_append_left R hw, rfl⟩) hrBox
  · intro h
    refine ⟨huLR, hvLR, h.2.2.1, fun r hr hrBox ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := (mem_listPts σ (L ++ R) r).mp hr
    rcases List.mem_append.mp hw with hwL | hwR
    · exact h.2.2.2 (σ w) ((mem_listPts σ L _).mpr ⟨w, hwL, rfl⟩) hrBox
    · have h1 := hrBox.2.1
      have h2 := hsep u hu w hwR
      have h3 := hsep v hv w hwR
      linarith [max_lt h2 h3]

/-- Visibility between two points in the right half `R` is unaffected by `L`. -/
theorem visible_split_right {n : ℕ} {σ : Fin n → ColoredPoint} {L R : List (Fin n)}
    (hsep : ∀ a ∈ L, ∀ b ∈ R, (σ a).x < (σ b).x)
    {u v : Fin n} (hu : u ∈ R) (hv : v ∈ R) :
    VisibleIn (listPts σ (L ++ R)) (σ u) (σ v) ↔ VisibleIn (listPts σ R) (σ u) (σ v) := by
  have huR : σ u ∈ listPts σ R := (mem_listPts σ R _).mpr ⟨u, hu, rfl⟩
  have hvR : σ v ∈ listPts σ R := (mem_listPts σ R _).mpr ⟨v, hv, rfl⟩
  have huLR : σ u ∈ listPts σ (L ++ R) :=
    (mem_listPts σ (L ++ R) _).mpr ⟨u, List.mem_append_right L hu, rfl⟩
  have hvLR : σ v ∈ listPts σ (L ++ R) :=
    (mem_listPts σ (L ++ R) _).mpr ⟨v, List.mem_append_right L hv, rfl⟩
  constructor
  · intro h
    refine ⟨huR, hvR, h.2.2.1, fun r hr hrBox ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := (mem_listPts σ R r).mp hr
    exact h.2.2.2 (σ w) ((mem_listPts σ (L ++ R) _).mpr ⟨w, List.mem_append_right L hw, rfl⟩) hrBox
  · intro h
    refine ⟨huLR, hvLR, h.2.2.1, fun r hr hrBox ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := (mem_listPts σ (L ++ R) r).mp hr
    rcases List.mem_append.mp hw with hwL | hwR
    · have h1 := hrBox.1
      have h2 := hsep w hwL u hu
      have h3 := hsep w hwL v hv
      linarith [lt_min h2 h3]
    · exact h.2.2.2 (σ w) ((mem_listPts σ R _).mpr ⟨w, hwR, rfl⟩) hrBox

/-- Reversing an ascending `y`-sorted list yields a descending `y`-sorted list. -/
theorem pairwise_reverse_yLtDir {n : ℕ} {σ : Fin n → ColoredPoint} {ys : List (Fin n)}
    (h : ys.Pairwise (yLtDir false σ)) : ys.reverse.Pairwise (yLtDir true σ) := by
  rw [List.pairwise_reverse]
  exact h.imp fun {a b} hab ↦ by simpa [yLtDir] using hab

/-- Standard divide-and-conquer recurrence inequality for `m * ⌈log₂ m⌉`. -/
theorem dc_clog_bound (m : ℕ) (hm : 2 ≤ m) :
    m / 2 * Nat.clog 2 (m / 2) + (m - m / 2) * Nat.clog 2 (m - m / 2) + m ≤ m * Nat.clog 2 m := by
  have hclog := Nat.clog_of_one_lt (by omega : 1 < 2) hm
  have hceil : Nat.clog 2 (m - m / 2) + 1 ≤ Nat.clog 2 m := by
    have heq : m - m / 2 = (m + 1) / 2 := by omega
    rw [heq]; exact le_of_eq hclog.symm
  have hfloor : Nat.clog 2 (m / 2) + 1 ≤ Nat.clog 2 m :=
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1).trans hceil
  have h1 := Nat.mul_le_mul_left (m / 2) hfloor
  have h2 := Nat.mul_le_mul_left (m - m / 2) hceil
  rw [Nat.mul_succ] at h1 h2
  have hsum : m / 2 + (m - m / 2) = m := by omega
  calc _ = (m / 2 * Nat.clog 2 (m / 2) + m / 2) +
           ((m - m / 2) * Nat.clog 2 (m - m / 2) + (m - m / 2)) := by omega
    _ ≤ m / 2 * Nat.clog 2 m + (m - m / 2) * Nat.clog 2 m := Nat.add_le_add h1 h2
    _ = (m / 2 + (m - m / 2)) * Nat.clog 2 m := (Nat.add_mul ..).symm
    _ = m * Nat.clog 2 m := by rw [hsum]

@[simp] theorem yLtDir_false_iff {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    yLtDir false σ i j ↔ (σ i).y < (σ j).y := by simp [yLtDir]
@[simp] theorem yLtDir_true_iff {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    yLtDir true σ i j ↔ (σ j).y < (σ i).y := by simp [yLtDir]
@[simp] theorem popWhileXLeM_nil {n : ℕ} (p : Fin n) :
    popWhileXLeM p [] = pure [] := rfl
@[simp] theorem popWhileXLeM_cons {n : ℕ} (p h : Fin n) (t : List (Fin n)) :
    popWhileXLeM p (h :: t) = (do
      let le ← cmpAxisM .x h p
      if le then popWhileXLeM p t else pure (h :: t)) := rfl

end Papers.arxiv_2106_05638
