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

public import Papers.arxiv_2106_05638.DirectPart
public import Papers.arxiv_2106_05638.SelectMedian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Query Family `D` and Rank-Specialized Algorithms `A_r` (`main.tex:687-699`)

Constructs the slope-`+1` instance family `D` (`IsInDWitness`), proves that every point of an
instance in `D` other than `p` participates, and builds the family of linear-query algorithms
`linAlgForRank r ∈ \mathcal{A}` (`main.tex:690-699`) that are correct on all general-position
inputs and run in order-oblivious linear time `O(|S|)` on every "Yes" instance of `D` whose
visible witness for `p` has `x`-rank `r`.

## Main definitions

- `diagVal`: diagonal coordinate `x(q) - y(q)`, constant along lines of slope `+1`.
- `IsInDWitness`: structural witness certifying membership in the slope-`+1` family `D`.
- `linAlgForRank`: linear-query algorithm `A_r ∈ \mathcal{A}` specialized to rank `r`.

## Main results

- `participates_of_isInD`: every point of `S ∈ D` other than `p` participates in `S`.
- `linAlgForRank_isCorrect`: `linAlgForRank r` is correct for Problem 1 on all general-position
  inputs.
- `linAlgForRank_linear_on_D`: on any general-position `S ∈ D` with blue witness `q₀` of `x`-rank
  `r` visible from `p`, `(linAlgForRank r).maxRuntimeParticipating S ≤ 134 * S.card + 16`.
-/

namespace Papers.arxiv_2106_05638

open Cslib Cslib.Query

public section

/-- Diagonal coordinate `x(q) - y(q)`, constant along lines of slope `+1`. -/
@[expose] def diagVal (q : ColoredPoint) : ℝ := q.x - q.y

/-- Structural witness of the slope-`+1` configuration family `D` (`main.tex:687-689`, reflected
across the `x`-axis so the linear query `x(p) - x(q) ≥ y(p) - y(q)` tests the three parallel
lines `L₃ < L₂ < L₁`). -/
structure IsInDWitness (S : Finset ColoredPoint) (p : ColoredPoint) : Type where
  /-- Sentinel blue point on `L₃`. -/
  b0 : ColoredPoint
  /-- Sentinel red point on `L₃`. -/
  r0 : ColoredPoint
  /-- Diagonal value of line `L₃`. -/
  d3 : ℝ
  /-- Diagonal value of line `L₂` (blue points). -/
  d2 : ℝ
  /-- Diagonal value of line `L₁` (red points). -/
  d1 : ℝ
  /-- Diagonal value of bottom-right red point `p`. -/
  dp : ℝ
  /-- Membership of `p` in `S`. -/
  hp_mem : p ∈ S
  /-- Membership of `b0` in `S`. -/
  hb0_mem : b0 ∈ S
  /-- Membership of `r0` in `S`. -/
  hr0_mem : r0 ∈ S
  /-- Color of `p` is red. -/
  hp_red : p.color = .red
  /-- Color of `b0` is blue. -/
  hb0_blue : b0.color = .blue
  /-- Color of `r0` is red. -/
  hr0_red : r0.color = .red
  /-- Strict ordering `d3 < d2 < d1 < dp` of the four diagonal values. -/
  hd_order : d3 < d2 ∧ d2 < d1 ∧ d1 < dp
  /-- `b0` lies on `L₃`. -/
  hdiag_b0 : diagVal b0 = d3
  /-- `r0` lies on `L₃`. -/
  hdiag_r0 : diagVal r0 = d3
  /-- `p` has diagonal value `dp`. -/
  hdiag_p : diagVal p = dp
  /-- Coordinate ordering `b0.x < r0.x` and `b0.y < r0.y`. -/
  hsep_b0_r0 : b0.x < r0.x ∧ b0.y < r0.y
  /-- Separation `r0.x < p.x` and `p.y < b0.y`. -/
  hsep_p : r0.x < p.x ∧ p.y < b0.y
  /-- Every interior point lies strictly in `(r0.x, p.x) × (p.y, b0.y)` on `L₁` (if red) or `L₂`
  (if blue). -/
  hmid : ∀ q ∈ S, q ≠ b0 → q ≠ r0 → q ≠ p →
    r0.x < q.x ∧ q.x < p.x ∧ p.y < q.y ∧ q.y < b0.y ∧
    (q.color = .red → diagVal q = d1) ∧
    (q.color = .blue → diagVal q = d2)

private theorem perm_surj {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (h : IsPermutationOf σ S) {w : ColoredPoint} (hw : w ∈ S) : ∃ i, σ i = w := by
  have : w ∈ Set.range σ := h.2.symm ▸ hw
  exact this

/-! ### Linear-query primitives -/

private def linCmpX {n : ℕ} (i j : Fin n) : FreeM (LinCompOp n) Bool :=
  FreeM.lift (.cmpX i j)

private def linCmpY {n : ℕ} (i j : Fin n) : FreeM (LinCompOp n) Bool :=
  FreeM.lift (.cmpY i j)

private def linCmpDiag {n : ℕ} (i j : Fin n) : FreeM (LinCompOp n) Bool :=
  FreeM.lift (.cmpDiag i j)

private theorem linCmpX_cost {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linCmpX i j).countQueries (linCompOracle σ) = 1 := by simp [linCmpX]

private theorem linCmpY_cost {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linCmpY i j).countQueries (linCompOracle σ) = 1 := by simp [linCmpY]

private theorem linCmpDiag_cost {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linCmpDiag i j).countQueries (linCompOracle σ) = 1 := by simp [linCmpDiag]

private def linXLt {n : ℕ} (i j : Fin n) : FreeM (LinCompOp n) Bool := do
  let b ← linCmpX j i
  pure (!b)

private def linYLt {n : ℕ} (i j : Fin n) : FreeM (LinCompOp n) Bool := do
  let b ← linCmpY j i
  pure (!b)

private def linDiagEq {n : ℕ} (i j : Fin n) : FreeM (LinCompOp n) Bool := do
  let a ← linCmpDiag i j
  let b ← linCmpDiag j i
  pure (a && b)

private def linDiagLt {n : ℕ} (i j : Fin n) : FreeM (LinCompOp n) Bool := do
  let a ← linCmpDiag j i
  let b ← linCmpDiag i j
  pure (a && !b)

private theorem linXLt_eval {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linXLt i j).eval (linCompOracle σ) = true ↔ (σ i).x < (σ j).x := by
  classical
  simp [linXLt, linCmpX]

private theorem linYLt_eval {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linYLt i j).eval (linCompOracle σ) = true ↔ (σ i).y < (σ j).y := by
  classical
  simp [linYLt, linCmpY]

private theorem linDiagEq_eval {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linDiagEq i j).eval (linCompOracle σ) = true ↔ diagVal (σ i) = diagVal (σ j) := by
  classical
  simp only [linDiagEq, linCmpDiag, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure,
    linCompOracle_cmpDiag, Bool.and_eq_true, decide_eq_true_eq, diagVal]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; constructor <;> linarith

private theorem linDiagLt_eval {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linDiagLt i j).eval (linCompOracle σ) = true ↔ diagVal (σ i) < diagVal (σ j) := by
  classical
  simp only [linDiagLt, linCmpDiag, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure,
    linCompOracle_cmpDiag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, diagVal]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; constructor <;> linarith

private theorem linXLt_cost {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linXLt i j).countQueries (linCompOracle σ) = 1 := by
  simp [linXLt, linCmpX_cost]

private theorem linYLt_cost {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linYLt i j).countQueries (linCompOracle σ) = 1 := by
  simp [linYLt, linCmpY_cost]

private theorem linDiagEq_cost {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linDiagEq i j).countQueries (linCompOracle σ) = 2 := by
  simp [linDiagEq, linCmpDiag_cost]

private theorem linDiagLt_cost {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (linDiagLt i j).countQueries (linCompOracle σ) = 2 := by
  simp [linDiagLt, linCmpDiag_cost]

private def linMinXM {n : ℕ} (cur : Fin n) : List (Fin n) → FreeM (LinCompOp n) (Fin n)
  | [] => pure cur
  | a :: rest => do
      let b ← linCmpX a cur
      linMinXM (if b then a else cur) rest

private def linMaxXM {n : ℕ} (cur : Fin n) : List (Fin n) → FreeM (LinCompOp n) (Fin n)
  | [] => pure cur
  | a :: rest => do
      let b ← linCmpX cur a
      linMaxXM (if b then a else cur) rest

private theorem linMinXM_cost {n : ℕ} (σ : Fin n → ColoredPoint) :
    ∀ (cur : Fin n) (xs : List (Fin n)),
      (linMinXM cur xs).countQueries (linCompOracle σ) = xs.length
  | _, [] => rfl
  | cur, a :: rest => by
      simp only [linMinXM, FreeM.countQueries_bind, linCmpX_cost, List.length_cons]
      rw [linMinXM_cost σ]; omega

private theorem linMaxXM_cost {n : ℕ} (σ : Fin n → ColoredPoint) :
    ∀ (cur : Fin n) (xs : List (Fin n)),
      (linMaxXM cur xs).countQueries (linCompOracle σ) = xs.length
  | _, [] => rfl
  | cur, a :: rest => by
      simp only [linMaxXM, FreeM.countQueries_bind, linCmpX_cost, List.length_cons]
      rw [linMaxXM_cost σ]; omega

private theorem linMinXM_spec {n : ℕ} (σ : Fin n → ColoredPoint) :
    ∀ (cur : Fin n) (xs : List (Fin n)),
      let r := (linMinXM cur xs).eval (linCompOracle σ)
      r ∈ cur :: xs ∧ ∀ j ∈ cur :: xs, (σ r).x ≤ (σ j).x
  | cur, [] => ⟨List.mem_cons_self, fun j hj ↦ by
      simp only [List.mem_singleton] at hj; subst hj; exact le_rfl⟩
  | cur, a :: rest => by
      classical
      have hstep : (linMinXM cur (a :: rest)).eval (linCompOracle σ) =
          (linMinXM (if (linCmpX a cur).eval (linCompOracle σ) then a else cur) rest).eval
            (linCompOracle σ) := rfl
      dsimp only
      rw [hstep]
      cases hb : (linCmpX a cur).eval (linCompOracle σ)
      · have hgt : (σ cur).x ≤ (σ a).x := by
          simp only [linCmpX, FreeM.eval_lift, linCompOracle_cmpX, decide_eq_false_iff_not, not_le]
            at hb
          exact hb.le
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hmem, hle⟩ := linMinXM_spec σ cur rest
        refine ⟨?_, fun j hj ↦ ?_⟩
        · rcases List.mem_cons.mp hmem with hEq | hrest
          · rw [hEq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)
        · rcases List.mem_cons.mp hj with rfl | hj'
          · exact hle j List.mem_cons_self
          · rcases List.mem_cons.mp hj' with rfl | hj''
            · exact le_trans (hle cur List.mem_cons_self) hgt
            · exact hle j (List.mem_cons_of_mem _ hj'')
      · have hle_ac : (σ a).x ≤ (σ cur).x := by
          simpa [linCmpX] using hb
        simp only [↓reduceIte]
        have ⟨hmem, hle⟩ := linMinXM_spec σ a rest
        refine ⟨?_, fun j hj ↦ ?_⟩
        · rcases List.mem_cons.mp hmem with hEq | hrest
          · rw [hEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)
        · rcases List.mem_cons.mp hj with rfl | hj'
          · exact le_trans (hle a List.mem_cons_self) hle_ac
          · rcases List.mem_cons.mp hj' with rfl | hj''
            · exact hle j List.mem_cons_self
            · exact hle j (List.mem_cons_of_mem _ hj'')

private theorem linMaxXM_spec {n : ℕ} (σ : Fin n → ColoredPoint) :
    ∀ (cur : Fin n) (xs : List (Fin n)),
      let r := (linMaxXM cur xs).eval (linCompOracle σ)
      r ∈ cur :: xs ∧ ∀ j ∈ cur :: xs, (σ j).x ≤ (σ r).x
  | cur, [] => ⟨List.mem_cons_self, fun j hj ↦ by
      simp only [List.mem_singleton] at hj; subst hj; exact le_rfl⟩
  | cur, a :: rest => by
      classical
      have hstep : (linMaxXM cur (a :: rest)).eval (linCompOracle σ) =
          (linMaxXM (if (linCmpX cur a).eval (linCompOracle σ) then a else cur) rest).eval
            (linCompOracle σ) := rfl
      dsimp only
      rw [hstep]
      cases hb : (linCmpX cur a).eval (linCompOracle σ)
      · have hge : (σ a).x ≤ (σ cur).x := by
          simp only [linCmpX, FreeM.eval_lift, linCompOracle_cmpX, decide_eq_false_iff_not, not_le]
            at hb
          exact hb.le
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hmem, hmax⟩ := linMaxXM_spec σ cur rest
        refine ⟨?_, fun j hj ↦ ?_⟩
        · rcases List.mem_cons.mp hmem with hEq | hrest
          · rw [hEq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)
        · rcases List.mem_cons.mp hj with rfl | hj'
          · exact hmax j List.mem_cons_self
          · rcases List.mem_cons.mp hj' with rfl | hj''
            · exact le_trans hge (hmax cur List.mem_cons_self)
            · exact hmax j (List.mem_cons_of_mem _ hj'')
      · have hle_ca : (σ cur).x ≤ (σ a).x := by
          simpa [linCmpX] using hb
        simp only [↓reduceIte]
        have ⟨hmem, hmax⟩ := linMaxXM_spec σ a rest
        refine ⟨?_, fun j hj ↦ ?_⟩
        · rcases List.mem_cons.mp hmem with hEq | hrest
          · rw [hEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)
        · rcases List.mem_cons.mp hj with rfl | hj'
          · exact le_trans hle_ca (hmax a List.mem_cons_self)
          · rcases List.mem_cons.mp hj' with rfl | hj''
            · exact hmax j List.mem_cons_self
            · exact hmax j (List.mem_cons_of_mem _ hj'')

private def linAllM {n : ℕ} (f : Fin n → FreeM (LinCompOp n) Bool) :
    List (Fin n) → FreeM (LinCompOp n) Bool
  | [] => pure true
  | a :: rest => do
      let b ← f a
      if b then linAllM f rest else pure false

private theorem linAllM_eval {n : ℕ} (σ : Fin n → ColoredPoint)
    (f : Fin n → FreeM (LinCompOp n) Bool) :
    ∀ xs : List (Fin n),
      (linAllM f xs).eval (linCompOracle σ) = true ↔
        ∀ a ∈ xs, (f a).eval (linCompOracle σ) = true
  | [] => by simp [linAllM]
  | a :: rest => by
      simp only [linAllM, FreeM.eval_bind, List.mem_cons, forall_eq_or_imp]
      cases hf : (f a).eval (linCompOracle σ)
      · simp
      · simpa using linAllM_eval σ f rest

private theorem linAllM_cost {n : ℕ} (σ : Fin n → ColoredPoint)
    (f : Fin n → FreeM (LinCompOp n) Bool) (c : ℕ)
    (hc : ∀ a, (f a).countQueries (linCompOracle σ) ≤ c) :
    ∀ xs : List (Fin n),
      (linAllM f xs).countQueries (linCompOracle σ) ≤ c * xs.length
  | [] => by simp [linAllM]
  | a :: rest => by
      simp only [linAllM, FreeM.countQueries_bind, List.length_cons]
      have h1 := hc a
      cases (f a).eval (linCompOracle σ)
      · simp only [Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_pure]; nlinarith
      · simp only [↓reduceIte]
        have h2 := linAllM_cost σ f c hc rest; nlinarith

/-! ### Participation in `D` and linear-time detection -/

/-- Every point of an instance `S ∈ D` other than `p` participates in `S` (`main.tex:690`). -/
theorem participates_of_isInD {S : Finset ColoredPoint} {p : ColoredPoint}
    (hD : IsInDWitness S p) {q : ColoredPoint} (hqS : q ∈ S) (hqp : q ≠ p) :
    ParticipatesIn S q := by
  classical
  have hb0_ne_r0 : hD.b0 ≠ hD.r0 := fun h ↦ by linarith [hD.hsep_b0_r0.1, congrArg ColoredPoint.x h]
  have hvis_b0_r0 : VisibleIn S hD.b0 hD.r0 := by
    refine ⟨hD.hb0_mem, hD.hr0_mem, hb0_ne_r0, fun w hwS hwBox ↦ ?_⟩
    simp only [openSpanBox_iff, min_eq_left hD.hsep_b0_r0.1.le, max_eq_right hD.hsep_b0_r0.1.le,
      min_eq_left hD.hsep_b0_r0.2.le, max_eq_right hD.hsep_b0_r0.2.le] at hwBox
    by_cases h1 : w = hD.b0
    · subst h1; linarith
    by_cases h2 : w = hD.r0
    · subst h2; linarith
    by_cases h3 : w = p
    · subst h3; linarith [hD.hsep_p.1]
    have hm := hD.hmid w hwS h1 h2 h3
    linarith [hm.1]
  by_cases hqb0 : q = hD.b0
  · subst hqb0
    exact ⟨hD.hb0_mem, hD.r0, hD.hr0_mem, by rw [hD.hb0_blue, hD.hr0_red]; decide, hvis_b0_r0⟩
  by_cases hqr0 : q = hD.r0
  · subst hqr0
    exact ⟨hD.hr0_mem, hD.b0, hD.hb0_mem, by rw [hD.hr0_red, hD.hb0_blue]; decide,
      VisibleIn.symm hvis_b0_r0⟩
  have hqm := hD.hmid q hqS hqb0 hqr0 hqp
  cases hqc : q.color
  · have hdiagq : diagVal q = hD.d1 := hqm.2.2.2.2.1 hqc
    have hb0x : hD.b0.x < q.x := lt_trans hD.hsep_b0_r0.1 hqm.1
    have hqy : q.y < hD.b0.y := hqm.2.2.2.1
    let Bin : Finset ColoredPoint := S.filter fun w ↦ OpenSpanBox hD.b0 q w
    have hBin_blue : ∀ w ∈ Bin, w.color = .blue := by
      intro w hw
      have ⟨hwS, hwBox⟩ := Finset.mem_filter.mp hw
      simp only [openSpanBox_iff, min_eq_left hb0x.le, max_eq_right hb0x.le, min_eq_right hqy.le,
        max_eq_left hqy.le] at hwBox
      have hw_ne_b0 : w ≠ hD.b0 := fun h ↦ by subst h; linarith
      have hw_ne_r0 : w ≠ hD.r0 := fun h ↦ by subst h; linarith [hD.hsep_b0_r0.2]
      have hw_ne_p : w ≠ p := fun h ↦ by subst h; linarith [hqm.2.1]
      have hwm := hD.hmid w hwS hw_ne_b0 hw_ne_r0 hw_ne_p
      cases hwc : w.color
      · have hdw : diagVal w = hD.d1 := hwm.2.2.2.2.1 hwc
        simp only [diagVal] at hdw hdiagq
        linarith
      · rfl
    by_cases hne : Bin.Nonempty
    · obtain ⟨b, hbBin, hbMax⟩ := Finset.exists_max_image Bin (fun w ↦ w.x) hne
      have ⟨hbS, hbBox⟩ := Finset.mem_filter.mp hbBin
      simp only [openSpanBox_iff, min_eq_left hb0x.le, max_eq_right hb0x.le, min_eq_right hqy.le,
        max_eq_left hqy.le] at hbBox
      have hbq_ne : b ≠ q := fun h ↦ by subst h; linarith
      refine ⟨hqS, b, hbS, by rw [hqc, hBin_blue b hbBin]; decide,
        VisibleIn.symm ⟨hbS, hqS, hbq_ne, fun w hwS hwBox ↦ ?_⟩⟩
      simp only [openSpanBox_iff, min_eq_left hbBox.2.1.le, max_eq_right hbBox.2.1.le,
        min_eq_right hbBox.2.2.1.le, max_eq_left hbBox.2.2.1.le] at hwBox
      have hwBin : w ∈ Bin := by
        refine Finset.mem_filter.mpr ⟨hwS, ?_⟩
        simp only [openSpanBox_iff, min_eq_left hb0x.le, max_eq_right hb0x.le, min_eq_right hqy.le,
          max_eq_left hqy.le]
        exact ⟨lt_trans hbBox.1 hwBox.1, hwBox.2.1, hwBox.2.2.1, lt_trans hwBox.2.2.2 hbBox.2.2.2⟩
      linarith [hbMax w hwBin]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨hqS, hD.b0, hD.hb0_mem, by rw [hqc, hD.hb0_blue]; decide,
        VisibleIn.symm ⟨hD.hb0_mem, hqS, Ne.symm hqb0, fun w hwS hwBox ↦ ?_⟩⟩
      have : w ∈ Bin := Finset.mem_filter.mpr ⟨hwS, hwBox⟩
      rw [hne] at this; exact Finset.notMem_empty w this
  · have hdiagq : diagVal q = hD.d2 := hqm.2.2.2.2.2 hqc
    have hqx : q.x < p.x := hqm.2.1
    have hpy : p.y < q.y := hqm.2.2.1
    let Rin : Finset ColoredPoint := S.filter fun w ↦ OpenSpanBox q p w
    have hRin_red : ∀ w ∈ Rin, w.color = .red := by
      intro w hw
      have ⟨hwS, hwBox⟩ := Finset.mem_filter.mp hw
      simp only [openSpanBox_iff, min_eq_left hqx.le, max_eq_right hqx.le, min_eq_right hpy.le,
        max_eq_left hpy.le] at hwBox
      have hw_ne_b0 : w ≠ hD.b0 := fun h ↦ by subst h; linarith [hD.hsep_b0_r0.1, hqm.1]
      have hw_ne_r0 : w ≠ hD.r0 := fun h ↦ by subst h; linarith [hqm.1]
      have hw_ne_p : w ≠ p := fun h ↦ by subst h; linarith
      have hwm := hD.hmid w hwS hw_ne_b0 hw_ne_r0 hw_ne_p
      cases hwc : w.color
      · rfl
      · have hdw : diagVal w = hD.d2 := hwm.2.2.2.2.2 hwc
        simp only [diagVal] at hdw hdiagq
        linarith
    by_cases hne : Rin.Nonempty
    · obtain ⟨r, hrRin, hrMin⟩ := Finset.exists_min_image Rin (fun w ↦ w.x) hne
      have ⟨hrS, hrBox⟩ := Finset.mem_filter.mp hrRin
      simp only [openSpanBox_iff, min_eq_left hqx.le, max_eq_right hqx.le, min_eq_right hpy.le,
        max_eq_left hpy.le] at hrBox
      have hqr_ne : q ≠ r := fun h ↦ by subst h; linarith
      refine ⟨hqS, r, hrS, by rw [hqc, hRin_red r hrRin]; decide,
        ⟨hqS, hrS, hqr_ne, fun w hwS hwBox ↦ ?_⟩⟩
      simp only [openSpanBox_iff, min_eq_left hrBox.1.le, max_eq_right hrBox.1.le,
        min_eq_right hrBox.2.2.2.le, max_eq_left hrBox.2.2.2.le] at hwBox
      have hwRin : w ∈ Rin := by
        refine Finset.mem_filter.mpr ⟨hwS, ?_⟩
        simp only [openSpanBox_iff, min_eq_left hqx.le, max_eq_right hqx.le, min_eq_right hpy.le,
          max_eq_left hpy.le]
        exact ⟨hwBox.1, lt_trans hwBox.2.1 hrBox.2.1, lt_trans hrBox.2.2.1 hwBox.2.2.1, hwBox.2.2.2⟩
      linarith [hrMin w hwRin]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨hqS, p, hD.hp_mem, by rw [hqc, hD.hp_red]; decide,
        ⟨hqS, hD.hp_mem, hqp, fun w hwS hwBox ↦ ?_⟩⟩
      have : w ∈ Rin := Finset.mem_filter.mpr ⟨hwS, hwBox⟩
      rw [hne] at this; exact Finset.notMem_empty w this

private def checkMidPointM {n : ℕ} (r0 p b0 ref : Fin n) (i : Fin n) :
    FreeM (LinCompOp n) Bool := do
  let c1 ← linDiagEq i ref
  let c2 ← linXLt r0 i
  let c3 ← linXLt i p
  let c4 ← linYLt p i
  let c5 ← linYLt i b0
  pure (c1 && c2 && c3 && c4 && c5)

private theorem checkMidPointM_eval {n : ℕ} (σ : Fin n → ColoredPoint) (r0 p b0 ref i : Fin n) :
    (checkMidPointM r0 p b0 ref i).eval (linCompOracle σ) = true ↔
      diagVal (σ i) = diagVal (σ ref) ∧
      (σ r0).x < (σ i).x ∧ (σ i).x < (σ p).x ∧
      (σ p).y < (σ i).y ∧ (σ i).y < (σ b0).y := by
  simp only [checkMidPointM, FreeM.eval_bind, FreeM.eval_pure, Bool.and_eq_true,
    linDiagEq_eval, linXLt_eval, linYLt_eval]
  tauto

private theorem checkMidPointM_cost {n : ℕ} (σ : Fin n → ColoredPoint) (r0 p b0 ref i : Fin n) :
    (checkMidPointM r0 p b0 ref i).countQueries (linCompOracle σ) ≤ 6 := by
  simp only [checkMidPointM, FreeM.countQueries_bind, FreeM.countQueries_pure,
    linDiagEq_cost, linXLt_cost, linYLt_cost]
  omega

private def detectDMGo {n : ℕ} :
    List (Fin n) → List (Fin n) → FreeM (LinCompOp n) (Option (Fin n))
  | rHead :: rTail, bHead :: bTail => do
      let b0 ← linMinXM bHead bTail
      let p ← linMaxXM rHead rTail
      let r0 ← linMinXM rHead rTail
      let L1 := (rHead :: rTail).filter fun i ↦ i != r0 && i != p
      let L2 := (bHead :: bTail).filter fun i ↦ i != b0
      match L1, L2 with
      | r1 :: t1, b1 :: t2 =>
          let ok1 ← linXLt b0 r0
          let ok2 ← linYLt b0 r0
          let ok3 ← linDiagEq b0 r0
          let ok4 ← linDiagLt r0 b1
          let ok5 ← linDiagLt b1 r1
          let ok6 ← linDiagLt r1 p
          let ok7 ← linXLt r0 p
          let ok8 ← linYLt p b0
          let okL1 ← linAllM (checkMidPointM r0 p b0 r1) (r1 :: t1)
          let okL2 ← linAllM (checkMidPointM r0 p b0 b1) (b1 :: t2)
          if ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && okL1 && okL2 then
            pure (some p)
          else
            pure none
      | _, _ => pure none
  | _, _ => pure none

private def detectDM {n : ℕ} (colors : Fin n → Color) :
    FreeM (LinCompOp n) (Option (Fin n)) :=
  detectDMGo ((List.finRange n).filter fun i ↦ colors i == .red)
    ((List.finRange n).filter fun i ↦ colors i == .blue)

private theorem detectDMGo_cost {n : ℕ} (σ : Fin n → ColoredPoint)
    (reds blues : List (Fin n)) :
    (detectDMGo reds blues).countQueries (linCompOracle σ) ≤
      8 * (reds.length + blues.length) + 14 := by
  cases reds with
  | nil => simp [detectDMGo]
  | cons rHead rTail =>
    cases blues with
    | nil => simp [detectDMGo]
    | cons bHead bTail =>
      simp only [detectDMGo, FreeM.countQueries_bind, linMinXM_cost, linMaxXM_cost]
      set b0 := (linMinXM bHead bTail).eval (linCompOracle σ)
      set p := (linMaxXM rHead rTail).eval (linCompOracle σ)
      set r0 := (linMinXM rHead rTail).eval (linCompOracle σ)
      set L1 := (rHead :: rTail).filter fun i ↦ i != r0 && i != p
      set L2 := (bHead :: bTail).filter fun i ↦ i != b0
      have hL1 : L1.length ≤ rTail.length + 1 := List.length_filter_le _ _
      have hL2 : L2.length ≤ bTail.length + 1 := List.length_filter_le _ _
      rcases h1 : L1 with _ | ⟨r1, t1⟩
      · simp only [FreeM.countQueries_pure, List.length_cons]; omega
      rcases h2 : L2 with _ | ⟨b1, t2⟩
      · simp only [FreeM.countQueries_pure, List.length_cons]; omega
      simp only [FreeM.countQueries_bind, linXLt_cost, linYLt_cost, linDiagEq_cost, linDiagLt_cost,
        List.length_cons]
      have hA1 := linAllM_cost σ (checkMidPointM r0 p b0 r1) 6 (checkMidPointM_cost σ r0 p b0 r1)
        (r1 :: t1)
      have hA2 := linAllM_cost σ (checkMidPointM r0 p b0 b1) 6 (checkMidPointM_cost σ r0 p b0 b1)
        (b1 :: t2)
      rw [h1] at hL1; rw [h2] at hL2
      split_ifs <;> simp only [FreeM.countQueries_pure] <;> omega

private theorem length_filter_add_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun a ↦ !p a).length = l.length
  | [] => rfl
  | a :: rest => by
      have ih := length_filter_add_not p rest
      cases hpa : p a <;> simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem detectDM_cost {n : ℕ} (colors : Fin n → Color) (σ : Fin n → ColoredPoint) :
    (detectDM colors).countQueries (linCompOracle σ) ≤ 8 * n + 14 := by
  have hsum : ((List.finRange n).filter fun i ↦ colors i == .red).length +
      ((List.finRange n).filter fun i ↦ colors i == .blue).length = n := by
    have hsplit := length_filter_add_not (fun i ↦ colors i == .red) (List.finRange n)
    have hbl : ((List.finRange n).filter fun i ↦ colors i == .blue) =
        (List.finRange n).filter fun i ↦ !(colors i == .red) := by
      congr 1; funext i; cases colors i <;> rfl
    rw [hbl]; simpa [List.length_finRange] using hsplit
  have h := detectDMGo_cost σ ((List.finRange n).filter fun i ↦ colors i == .red)
    ((List.finRange n).filter fun i ↦ colors i == .blue)
  rw [hsum] at h
  exact h

private theorem detectDM_sound {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hperm : IsPermutationOf σ S) {p : Fin n}
    (hdet : (detectDM (fun i ↦ (σ i).color)).eval (linCompOracle σ) = some p) :
    Nonempty (IsInDWitness S (σ p)) := by
  unfold detectDM at hdet
  generalize hR : ((List.finRange n).filter fun i ↦ (σ i).color == .red) = reds at hdet
  generalize hB : ((List.finRange n).filter fun i ↦ (σ i).color == .blue) = blues at hdet
  cases reds with
  | nil => simp [detectDMGo] at hdet
  | cons rHead rTail =>
    cases blues with
    | nil => simp [detectDMGo] at hdet
    | cons bHead bTail =>
      simp only [detectDMGo, FreeM.eval_bind] at hdet
      set b0 := (linMinXM bHead bTail).eval (linCompOracle σ)
      set p' := (linMaxXM rHead rTail).eval (linCompOracle σ)
      set r0 := (linMinXM rHead rTail).eval (linCompOracle σ)
      set L1 := (rHead :: rTail).filter fun i ↦ i != r0 && i != p'
      set L2 := (bHead :: bTail).filter fun i ↦ i != b0
      rcases h1 : L1 with _ | ⟨r1, t1⟩
      · rw [h1] at hdet; simp at hdet
      rcases h2 : L2 with _ | ⟨b1, t2⟩
      · rw [h1, h2] at hdet; simp at hdet
      rw [h1, h2] at hdet
      simp only [FreeM.eval_bind] at hdet
      split_ifs at hdet with hcond
      · simp only [FreeM.eval_pure, Option.some.injEq] at hdet
        subst hdet
        simp only [Bool.and_eq_true, linXLt_eval, linYLt_eval, linDiagEq_eval, linDiagLt_eval,
          linAllM_eval, checkMidPointM_eval] at hcond
        rcases hcond with
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨hok1, hok2⟩, hok3⟩, hok4⟩, hok5⟩, hok6⟩, hok7⟩, hok8⟩, hokL1⟩, hokL2⟩
        have hb0_in : b0 ∈ (List.finRange n).filter fun i ↦ (σ i).color == .blue := by
          rw [hB]; exact (linMinXM_spec σ bHead bTail).1
        have hp'_in : p' ∈ (List.finRange n).filter fun i ↦ (σ i).color == .red := by
          rw [hR]; exact (linMaxXM_spec σ rHead rTail).1
        have hr0_in : r0 ∈ (List.finRange n).filter fun i ↦ (σ i).color == .red := by
          rw [hR]; exact (linMinXM_spec σ rHead rTail).1
        have hb0_blue : (σ b0).color = .blue := by simpa using (List.mem_filter.mp hb0_in).2
        have hp'_red : (σ p').color = .red := by simpa using (List.mem_filter.mp hp'_in).2
        have hr0_red : (σ r0).color = .red := by simpa using (List.mem_filter.mp hr0_in).2
        refine ⟨⟨σ b0, σ r0, diagVal (σ r0), diagVal (σ b1), diagVal (σ r1), diagVal (σ p'),
          hperm.mem p', hperm.mem b0, hperm.mem r0, hp'_red, hb0_blue, hr0_red,
          ⟨hok4, hok5, hok6⟩, hok3, rfl, rfl, ⟨hok1, hok2⟩, ⟨hok7, hok8⟩, ?_⟩⟩
        intro q hqS hqb0 hqr0 hqp
        obtain ⟨i, rfl⟩ := perm_surj hperm hqS
        have hi_ne_b0 : i ≠ b0 := fun h ↦ hqb0 (congrArg σ h)
        have hi_ne_r0 : i ≠ r0 := fun h ↦ hqr0 (congrArg σ h)
        have hi_ne_p' : i ≠ p' := fun h ↦ hqp (congrArg σ h)
        cases hic : (σ i).color
        · have hiR : i ∈ rHead :: rTail := by
            rw [← hR]; exact List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hic]⟩
          have hiL1 : i ∈ r1 :: t1 := by
            rw [← h1]; exact List.mem_filter.mpr ⟨hiR, by simp [hi_ne_r0, hi_ne_p']⟩
          have hm := hokL1 i hiL1
          exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, fun _ ↦ hm.1, fun h ↦ by cases h⟩
        · have hiB : i ∈ bHead :: bTail := by
            rw [← hB]; exact List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hic]⟩
          have hiL2 : i ∈ b1 :: t2 := by
            rw [← h2]; exact List.mem_filter.mpr ⟨hiB, by simp [hi_ne_b0]⟩
          have hm := hokL2 i hiL2
          exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, (fun h ↦ by cases h), fun _ ↦ hm.1⟩
      · simp at hdet

private theorem detectDM_complete {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hperm : IsPermutationOf σ S) {p : Fin n} (hD : IsInDWitness S (σ p))
    (hL1ne : ∃ q ∈ S, q ≠ hD.b0 ∧ q ≠ hD.r0 ∧ q ≠ σ p ∧ q.color = .red)
    (hL2ne : ∃ q ∈ S, q ≠ hD.b0 ∧ q ≠ hD.r0 ∧ q ≠ σ p ∧ q.color = .blue) :
    (detectDM (fun i ↦ (σ i).color)).eval (linCompOracle σ) = some p := by
  unfold detectDM
  generalize hR : ((List.finRange n).filter fun i ↦ (σ i).color == .red) = reds
  generalize hB : ((List.finRange n).filter fun i ↦ (σ i).color == .blue) = blues
  obtain ⟨b0i, hb0_eq⟩ := perm_surj hperm hD.hb0_mem
  obtain ⟨r0i, hr0_eq⟩ := perm_surj hperm hD.hr0_mem
  obtain ⟨qr, hqrS, _, hqrr0, hqrp, hqr_red⟩ := hL1ne
  obtain ⟨qb, hqbS, hqbb0, _, _, hqb_blue⟩ := hL2ne
  obtain ⟨r1i, hr1_eq⟩ := perm_surj hperm hqrS
  obtain ⟨b1i, hb1_eq⟩ := perm_surj hperm hqbS
  have hp_in_R : p ∈ reds := by
    rw [← hR]; exact List.mem_filter.mpr ⟨List.mem_finRange p, by simp [hD.hp_red]⟩
  have hb0_in_B : b0i ∈ blues := by
    rw [← hB]; exact List.mem_filter.mpr ⟨List.mem_finRange b0i, by simp [hb0_eq, hD.hb0_blue]⟩
  cases reds with
  | nil => cases hp_in_R
  | cons rHead rTail =>
    cases blues with
    | nil => cases hb0_in_B
    | cons bHead bTail =>
      simp only [detectDMGo, FreeM.eval_bind]
      set b0' := (linMinXM bHead bTail).eval (linCompOracle σ)
      set p' := (linMaxXM rHead rTail).eval (linCompOracle σ)
      set r0' := (linMinXM rHead rTail).eval (linCompOracle σ)
      have hb0_eq' : b0' = b0i := by
        have ⟨hmem, hmin⟩ := linMinXM_spec σ bHead bTail
        have hle1 : (σ b0').x ≤ (σ b0i).x := hmin b0i hb0_in_B
        have hb0'_blue : (σ b0').color = .blue := by
          have : b0' ∈ (List.finRange n).filter fun i ↦ (σ i).color == .blue := hB ▸ hmem
          simpa using (List.mem_filter.mp this).2
        by_cases heq : σ b0' = hD.b0
        · exact hperm.1 (heq.trans hb0_eq.symm)
        · have hner0 : σ b0' ≠ hD.r0 := fun h ↦ by rw [h, hD.hr0_red] at hb0'_blue; cases hb0'_blue
          have hnep : σ b0' ≠ σ p := fun h ↦ by rw [h, hD.hp_red] at hb0'_blue; cases hb0'_blue
          have hm := hD.hmid (σ b0') (hperm.mem b0') heq hner0 hnep
          rw [hb0_eq] at hle1; linarith [hD.hsep_b0_r0.1, hm.1]
      have hp_eq' : p' = p := by
        have ⟨hmem, hmax⟩ := linMaxXM_spec σ rHead rTail
        have hge1 : (σ p).x ≤ (σ p').x := hmax p hp_in_R
        have hp'_red : (σ p').color = .red := by
          have : p' ∈ (List.finRange n).filter fun i ↦ (σ i).color == .red := hR ▸ hmem
          simpa using (List.mem_filter.mp this).2
        by_cases heq : σ p' = σ p
        · exact hperm.1 heq
        · have hneb0 : σ p' ≠ hD.b0 := fun h ↦ by rw [h, hD.hb0_blue] at hp'_red; cases hp'_red
          by_cases hner0 : σ p' = hD.r0
          · rw [hner0] at hge1; linarith [hD.hsep_p.1]
          · have hm := hD.hmid (σ p') (hperm.mem p') hneb0 hner0 heq
            linarith [hm.2.1]
      have hr0_eq' : r0' = r0i := by
        have ⟨hmem, hmin⟩ := linMinXM_spec σ rHead rTail
        have hr0_in_R : r0i ∈ rHead :: rTail := by
          rw [← hR]; exact List.mem_filter.mpr ⟨List.mem_finRange r0i, by simp [hr0_eq, hD.hr0_red]⟩
        have hle1 : (σ r0').x ≤ (σ r0i).x := hmin r0i hr0_in_R
        have hr0'_red : (σ r0').color = .red := by
          have : r0' ∈ (List.finRange n).filter fun i ↦ (σ i).color == .red := hR ▸ hmem
          simpa using (List.mem_filter.mp this).2
        by_cases heq : σ r0' = hD.r0
        · exact hperm.1 (heq.trans hr0_eq.symm)
        · have hneb0 : σ r0' ≠ hD.b0 := fun h ↦ by rw [h, hD.hb0_blue] at hr0'_red; cases hr0'_red
          by_cases hnep : σ r0' = σ p
          · rw [hnep, hr0_eq] at hle1; linarith [hD.hsep_p.1]
          · have hm := hD.hmid (σ r0') (hperm.mem r0') hneb0 heq hnep
            rw [hr0_eq] at hle1; linarith [hm.1]
      have hr1_in_L1 : r1i ∈ (rHead :: rTail).filter fun i ↦ i != r0' && i != p' := by
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · rw [← hR]; exact List.mem_filter.mpr ⟨List.mem_finRange r1i, by simp [hr1_eq, hqr_red]⟩
        · have h1 : r1i ≠ r0' := fun h ↦ hqrr0 (by rw [← hr1_eq, h, hr0_eq', hr0_eq])
          have h2 : r1i ≠ p' := fun h ↦ hqrp (by rw [← hr1_eq, h, hp_eq'])
          simp [h1, h2]
      have hb1_in_L2 : b1i ∈ (bHead :: bTail).filter fun i ↦ i != b0' := by
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · rw [← hB]; exact List.mem_filter.mpr ⟨List.mem_finRange b1i, by simp [hb1_eq, hqb_blue]⟩
        · have h1 : b1i ≠ b0' := fun h ↦ hqbb0 (by rw [← hb1_eq, h, hb0_eq', hb0_eq])
          simp [h1]
      set L1 := (rHead :: rTail).filter fun i ↦ i != r0' && i != p'
      set L2 := (bHead :: bTail).filter fun i ↦ i != b0'
      rcases h1 : L1 with _ | ⟨r1, t1⟩
      · rw [h1] at hr1_in_L1; cases hr1_in_L1
      rcases h2 : L2 with _ | ⟨b1, t2⟩
      · rw [h2] at hb1_in_L2; cases hb1_in_L2
      have hL1_prop : ∀ i ∈ r1 :: t1,
          diagVal (σ i) = hD.d1 ∧ (σ r0').x < (σ i).x ∧ (σ i).x < (σ p').x ∧
          (σ p').y < (σ i).y ∧ (σ i).y < (σ b0').y := by
        intro i hi
        rw [← h1] at hi
        obtain ⟨hiR, hne⟩ := List.mem_filter.mp hi
        rw [← hR] at hiR
        have hi_red : (σ i).color = .red := by simpa using (List.mem_filter.mp hiR).2
        simp only [Bool.and_eq_true, bne_iff_ne] at hne
        have hneb0 : σ i ≠ hD.b0 := fun h ↦ by rw [h, hD.hb0_blue] at hi_red; cases hi_red
        have hner0 : σ i ≠ hD.r0 := fun h ↦
          hne.1 (by rw [hr0_eq']; exact hperm.1 (h.trans hr0_eq.symm))
        have hnep : σ i ≠ σ p := fun h ↦ hne.2 (by rw [hp_eq']; exact hperm.1 h)
        have hm := hD.hmid (σ i) (hperm.mem i) hneb0 hner0 hnep
        rw [hr0_eq', hr0_eq, hp_eq', hb0_eq', hb0_eq]
        exact ⟨hm.2.2.2.2.1 hi_red, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
      have hL2_prop : ∀ i ∈ b1 :: t2,
          diagVal (σ i) = hD.d2 ∧ (σ r0').x < (σ i).x ∧ (σ i).x < (σ p').x ∧
          (σ p').y < (σ i).y ∧ (σ i).y < (σ b0').y := by
        intro i hi
        rw [← h2] at hi
        obtain ⟨hiB, hne⟩ := List.mem_filter.mp hi
        rw [← hB] at hiB
        have hi_blue : (σ i).color = .blue := by simpa using (List.mem_filter.mp hiB).2
        simp only [bne_iff_ne] at hne
        have hneb0 : σ i ≠ hD.b0 := fun h ↦
          hne (by rw [hb0_eq']; exact hperm.1 (h.trans hb0_eq.symm))
        have hner0 : σ i ≠ hD.r0 := fun h ↦ by rw [h, hD.hr0_red] at hi_blue; cases hi_blue
        have hnep : σ i ≠ σ p := fun h ↦ by rw [h, hD.hp_red] at hi_blue; cases hi_blue
        have hm := hD.hmid (σ i) (hperm.mem i) hneb0 hner0 hnep
        rw [hr0_eq', hr0_eq, hp_eq', hb0_eq', hb0_eq]
        exact ⟨hm.2.2.2.2.2 hi_blue, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
      have hr1_d := (hL1_prop r1 List.mem_cons_self).1
      have hb1_d := (hL2_prop b1 List.mem_cons_self).1
      simp only [FreeM.eval_bind]
      have hcond_true :
          ((linXLt b0' r0').eval (linCompOracle σ) &&
          (linYLt b0' r0').eval (linCompOracle σ) &&
          (linDiagEq b0' r0').eval (linCompOracle σ) &&
          (linDiagLt r0' b1).eval (linCompOracle σ) &&
          (linDiagLt b1 r1).eval (linCompOracle σ) &&
          (linDiagLt r1 p').eval (linCompOracle σ) &&
          (linXLt r0' p').eval (linCompOracle σ) &&
          (linYLt p' b0').eval (linCompOracle σ) &&
          (linAllM (checkMidPointM r0' p' b0' r1) (r1 :: t1)).eval (linCompOracle σ) &&
          (linAllM (checkMidPointM r0' p' b0' b1) (b1 :: t2)).eval (linCompOracle σ)) = true := by
        simp only [Bool.and_eq_true, linXLt_eval, linYLt_eval, linDiagEq_eval, linDiagLt_eval,
          linAllM_eval, checkMidPointM_eval]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [hb0_eq', hb0_eq, hr0_eq', hr0_eq]; exact hD.hsep_b0_r0.1
        · rw [hb0_eq', hb0_eq, hr0_eq', hr0_eq]; exact hD.hsep_b0_r0.2
        · rw [hb0_eq', hb0_eq, hr0_eq', hr0_eq, hD.hdiag_b0, hD.hdiag_r0]
        · rw [hr0_eq', hr0_eq, hD.hdiag_r0, hb1_d]; exact hD.hd_order.1
        · rw [hb1_d, hr1_d]; exact hD.hd_order.2.1
        · rw [hr1_d, hp_eq', hD.hdiag_p]; exact hD.hd_order.2.2
        · rw [hr0_eq', hr0_eq, hp_eq']; exact hD.hsep_p.1
        · rw [hp_eq', hb0_eq', hb0_eq]; exact hD.hsep_p.2
        · intro i hi
          have hm := hL1_prop i hi
          exact ⟨hm.1.trans hr1_d.symm, hm.2⟩
        · intro i hi
          have hm := hL2_prop i hi
          exact ⟨hm.1.trans hb1_d.symm, hm.2⟩
      rw [hcond_true]; simp [hp_eq']

private def linNotInBoxNW_SE {n : ℕ} (q p k : Fin n) : FreeM (LinCompOp n) Bool := do
  let c1 ← linXLt q k
  let c2 ← linXLt k p
  let c3 ← linYLt p k
  let c4 ← linYLt k q
  pure (!(c1 && c2 && c3 && c4))

private def linCheckVisibleNW_SE {n : ℕ} (q p : Fin n) (xs : List (Fin n)) :
    FreeM (LinCompOp n) Bool := do
  let h1 ← linXLt q p
  let h2 ← linYLt p q
  if h1 && h2 then linAllM (linNotInBoxNW_SE q p) xs else pure false

private theorem linCheckVisibleNW_SE_cost {n : ℕ} (σ : Fin n → ColoredPoint) (q p : Fin n)
    (xs : List (Fin n)) :
    (linCheckVisibleNW_SE q p xs).countQueries (linCompOracle σ) ≤ 4 * xs.length + 2 := by
  simp only [linCheckVisibleNW_SE, FreeM.countQueries_bind, linXLt_cost, linYLt_cost]
  split_ifs
  · have hAll := linAllM_cost σ (linNotInBoxNW_SE q p) 4 (fun k ↦ by
      simp only [linNotInBoxNW_SE, FreeM.countQueries_bind, FreeM.countQueries_pure,
        linXLt_cost, linYLt_cost]
      omega) xs
    omega
  · simp only [FreeM.countQueries_pure]; omega

private theorem linCheckVisibleNW_SE_eval {n : ℕ} (σ : Fin n → ColoredPoint)
    {S : Finset ColoredPoint} (hperm : IsPermutationOf σ S) (q p : Fin n) :
    (linCheckVisibleNW_SE q p (List.finRange n)).eval (linCompOracle σ) = true ↔
      (σ q).x < (σ p).x ∧ (σ p).y < (σ q).y ∧ VisibleIn S (σ q) (σ p) := by
  simp only [linCheckVisibleNW_SE, FreeM.eval_bind]
  cases h1 : (linXLt q p).eval (linCompOracle σ) <;>
    cases h2 : (linYLt p q).eval (linCompOracle σ)
  · simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, false_iff, not_and]
    intro hqx _ _; rw [← linXLt_eval σ q p] at hqx; rw [h1] at hqx; cases hqx
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, false_iff, not_and]
    intro hqx _ _; rw [← linXLt_eval σ q p] at hqx; rw [h1] at hqx; cases hqx
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, false_iff, not_and]
    intro _ hpy _; rw [← linYLt_eval σ p q] at hpy; rw [h2] at hpy; cases hpy
  · have hqx : (σ q).x < (σ p).x := (linXLt_eval σ q p).mp h1
    have hpy : (σ p).y < (σ q).y := (linYLt_eval σ p q).mp h2
    have hqp_ne : σ q ≠ σ p := fun h ↦ by linarith [congrArg ColoredPoint.x h]
    simp only [Bool.and_self, ↓reduceIte, linAllM_eval, List.mem_finRange, true_implies]
    have hbox : ∀ k : Fin n,
        (linNotInBoxNW_SE q p k).eval (linCompOracle σ) = true ↔
          ¬OpenSpanBox (σ q) (σ p) (σ k) := fun k ↦ by
      simp only [linNotInBoxNW_SE, FreeM.eval_bind, FreeM.eval_pure, Bool.not_eq_true',
        Bool.eq_false_iff, openSpanBox_iff, min_eq_left hqx.le, max_eq_right hqx.le,
        min_eq_right hpy.le, max_eq_left hpy.le]
      refine not_congr ?_
      simp only [Bool.and_eq_true, linXLt_eval, linYLt_eval]
      tauto
    constructor
    · intro hall
      refine ⟨hqx, hpy, hperm.mem q, hperm.mem p, hqp_ne, fun w hwS hwBox ↦ ?_⟩
      obtain ⟨k, rfl⟩ := perm_surj hperm hwS
      exact (hbox k).mp (hall k) hwBox
    · rintro ⟨_, _, _, _, _, hvis⟩ k
      exact (hbox k).mpr (hvis (σ k) (hperm.mem k))

/-- Specialized linear-query algorithm `A_r ∈ \mathcal{A}` (`main.tex:690-699`) parameterized by a
fixed rank `r : ℕ`. Detects `D`, selects the rank-`r` point `q` by `x`-coordinate, verifies that
`q` is blue and visible from `p` (returning all points if so), and falls back to the exact
comparison-based algorithm `directParticipatingM` otherwise. -/
def linAlgForRank (r : ℕ) : LinCompAlg (fun n ↦ Finset (Fin n)) :=
  fun n colors ↦ do
    match ← detectDM colors with
    | none => liftCompToLin (directParticipatingM colors (List.finRange n))
    | some p =>
        if r < n then
          let q ← liftCompToLin (selectAxisM .x r (List.finRange n) p)
          if colors q == .blue then
            let vis ← linCheckVisibleNW_SE q p (List.finRange n)
            if vis then pure Finset.univ
            else liftCompToLin (directParticipatingM colors (List.finRange n))
          else liftCompToLin (directParticipatingM colors (List.finRange n))
        else liftCompToLin (directParticipatingM colors (List.finRange n))

private theorem listPts_finRange {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hperm : IsPermutationOf σ S) : listPts σ (List.finRange n) = S := by
  ext w
  rw [mem_listPts]
  constructor
  · rintro ⟨i, _, rfl⟩; exact hperm.mem i
  · intro hw; obtain ⟨i, rfl⟩ := perm_surj hperm hw; exact ⟨i, List.mem_finRange i, rfl⟩

/-- `linAlgForRank r` is correct for Problem 1 on every general-position input (`main.tex:699`). -/
theorem linAlgForRank_isCorrect (r : ℕ) : (linAlgForRank r).IsCorrectParticipating := by
  intro n σ S hgp hperm i
  have hfb : ∀ j : Fin n,
      j ∈ (liftCompToLin (directParticipatingM (fun k ↦ (σ k).color) (List.finRange n))).eval
        (linCompOracle σ) ↔ ParticipatesIn S (σ j) := by
    intro j
    rw [eval_liftCompToLin, directParticipatingM_spec hgp hperm (List.nodup_finRange n),
      listPts_finRange hperm]
    simp
  simp only [LinCompAlg.eval_eq, linAlgForRank, FreeM.eval_bind]
  cases hdet : (detectDM (fun k ↦ (σ k).color)).eval (linCompOracle σ) with
  | none => exact hfb i
  | some p =>
    dsimp only
    by_cases hr : r < n
    · simp only [hr, ↓reduceIte, FreeM.eval_bind]
      set q := (liftCompToLin (selectAxisM .x r (List.finRange n) p)).eval (linCompOracle σ)
      by_cases hblue : ((σ q).color == .blue) = true
      · simp only [hblue, ↓reduceIte, FreeM.eval_bind]
        by_cases hvis : (linCheckVisibleNW_SE q p (List.finRange n)).eval (linCompOracle σ) = true
        · simp only [hvis, ↓reduceIte, FreeM.eval_pure, Finset.mem_univ, true_iff]
          obtain ⟨hD⟩ := detectDM_sound hperm hdet
          by_cases hip : i = p
          · rw [hip]
            have hqblue : (σ q).color = .blue := by simpa using hblue
            have hvis' := ((linCheckVisibleNW_SE_eval σ hperm q p).mp hvis).2.2
            exact ⟨hD.hp_mem, σ q, hperm.mem q, by rw [hD.hp_red, hqblue]; decide,
              VisibleIn.symm hvis'⟩
          · exact participates_of_isInD hD (hperm.mem i) (fun h ↦ hip (hperm.1 h))
        · rw [ite_eq_right (fun h ↦ absurd h hvis)]; exact hfb i
      · rw [ite_eq_right (fun h ↦ absurd h hblue)]; exact hfb i
    · rw [ite_eq_right (fun h ↦ absurd h hr)]; exact hfb i

private theorem selectAxisM_eq_of_rank {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S) (d : Fin n) {q₀ : ColoredPoint}
    (hq₀ : q₀ ∈ S) :
    let r := (S.filter fun w ↦ by classical exact w.x < q₀.x).card
    σ ((selectAxisM .x r (List.finRange n) d).eval (compOracle σ)) = q₀ := by
  classical
  intro r
  have hcard : S.card = n := hperm.card_eq.symm
  have hr_lt : r < n := by
    rw [← hcard]
    refine Finset.card_lt_card ?_
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, fun hEq ↦ ?_⟩
    have : q₀ ∈ S.filter (fun w ↦ w.x < q₀.x) := hEq.symm ▸ hq₀
    exact lt_irrefl _ (Finset.mem_filter.mp this).2
  have hspec := selectAxisM_spec .x σ d n (List.finRange n) r (List.length_finRange)
    (by rw [List.length_finRange]; exact hr_lt)
  set idx := (selectAxisM .x r (List.finRange n) d).eval (compOracle σ)
  have hlt_eq : ((List.finRange n).filter fun i ↦ decide ((σ i).x < (σ idx).x)).length =
      (S.filter fun w ↦ w.x < (σ idx).x).card := by
    have hnd := (List.nodup_finRange n).filter (fun i ↦ decide ((σ i).x < (σ idx).x))
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ hperm.1 h) ?_
    · rw [List.mem_toFinset, List.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨hperm.mem i, of_decide_eq_true hi.2⟩
    · intro w hw
      obtain ⟨hwS, hwx⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, rfl⟩ := perm_surj hperm hwS
      exact ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange i,
        decide_eq_true hwx⟩), rfl⟩
  have hle_eq : ((List.finRange n).filter fun i ↦ decide ((σ i).x ≤ (σ idx).x)).length =
      (S.filter fun w ↦ w.x < (σ idx).x).card + 1 := by
    have hnd := (List.nodup_finRange n).filter (fun i ↦ decide ((σ i).x ≤ (σ idx).x))
    rw [← List.toFinset_card_of_nodup hnd]
    have hEqF : (S.filter fun w ↦ w.x ≤ (σ idx).x) =
        insert (σ idx) (S.filter fun w ↦ w.x < (σ idx).x) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hwS, hle⟩
        rcases eq_or_lt_of_le hle with hx | hlt
        · left
          by_contra hne
          exact (hgp w hwS (σ idx) (hperm.mem idx) hne).1 hx
        · exact Or.inr ⟨hwS, hlt⟩
      · rintro (rfl | ⟨hwS, hlt⟩)
        · exact ⟨hperm.mem idx, le_rfl⟩
        · exact ⟨hwS, hlt.le⟩
    have hnotmem : σ idx ∉ S.filter (fun w ↦ w.x < (σ idx).x) := fun h ↦
      lt_irrefl _ (Finset.mem_filter.mp h).2
    have hcard_le : (S.filter fun w ↦ w.x ≤ (σ idx).x).card =
        (S.filter fun w ↦ w.x < (σ idx).x).card + 1 := by
      rw [hEqF, Finset.card_insert_of_notMem hnotmem]
    rw [← hcard_le]
    refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ hperm.1 h) ?_
    · rw [List.mem_toFinset, List.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨hperm.mem i, of_decide_eq_true hi.2⟩
    · intro w hw
      obtain ⟨hwS, hwx⟩ := Finset.mem_filter.mp hw
      obtain ⟨i, rfl⟩ := perm_surj hperm hwS
      exact ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange i,
        decide_eq_true hwx⟩), rfl⟩
  have h1 : (S.filter fun w ↦ w.x < (σ idx).x).card ≤ r := by
    rw [← hlt_eq]; exact hspec.2.1
  have h2 : r < (S.filter fun w ↦ w.x < (σ idx).x).card + 1 := by
    rw [← hle_eq]; exact hspec.2.2
  have hcard_eq : (S.filter fun w ↦ w.x < (σ idx).x).card = r := by omega
  by_contra hne
  rcases lt_or_gt_of_ne (hgp (σ idx) (hperm.mem idx) q₀ hq₀ hne).1 with hlt | hgt
  · have hss : (S.filter fun w ↦ w.x < (σ idx).x) ⊂ (S.filter fun w ↦ w.x < q₀.x) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun hEq ↦ ?_⟩
      · obtain ⟨hwS, hwx⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hwS, lt_trans hwx hlt⟩
      · have : σ idx ∈ S.filter (fun w ↦ w.x < (σ idx).x) :=
          hEq.symm ▸ Finset.mem_filter.mpr ⟨hperm.mem idx, hlt⟩
        exact lt_irrefl _ (Finset.mem_filter.mp this).2
    have := Finset.card_lt_card hss; omega
  · have hss : (S.filter fun w ↦ w.x < q₀.x) ⊂ (S.filter fun w ↦ w.x < (σ idx).x) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun hEq ↦ ?_⟩
      · obtain ⟨hwS, hwx⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hwS, lt_trans hwx hgt⟩
      · have : q₀ ∈ S.filter (fun w ↦ w.x < q₀.x) :=
          hEq.symm ▸ Finset.mem_filter.mpr ⟨hq₀, hgt⟩
        exact lt_irrefl _ (Finset.mem_filter.mp this).2
    have := Finset.card_lt_card hss; omega

/-- On any general-position instance `S ∈ D` in which a blue point `q₀` of `x`-rank `r` is NW of
and visible from `p`, `linAlgForRank r` runs in order-oblivious linear time `≤ 134 * |S| + 16`
(`main.tex:699`). -/
theorem linAlgForRank_linear_on_D {S : Finset ColoredPoint} {p q₀ : ColoredPoint}
    (hgp : IsGeneralPosition S) (hD : IsInDWitness S p)
    (hL1ne : ∃ q ∈ S, q ≠ hD.b0 ∧ q ≠ hD.r0 ∧ q ≠ p ∧ q.color = .red)
    (hL2ne : ∃ q ∈ S, q ≠ hD.b0 ∧ q ≠ hD.r0 ∧ q ≠ p ∧ q.color = .blue)
    (hq₀S : q₀ ∈ S) (hq₀_blue : q₀.color = .blue)
    (hq₀_nw : q₀.x < p.x ∧ p.y < q₀.y) (hq₀_vis : VisibleIn S q₀ p) :
    let r := (S.filter fun w ↦ by classical exact w.x < q₀.x).card
    (linAlgForRank r).maxRuntimeParticipating S ≤ 134 * S.card + 16 := by
  classical
  intro r
  refine LinCompAlg.maxRuntimeParticipating_le _ fun σ hperm ↦ ?_
  obtain ⟨pIdx, hp_eq⟩ := perm_surj hperm hD.hp_mem
  have hdet : (detectDM (fun i ↦ (σ i).color)).eval (linCompOracle σ) = some pIdx := by
    subst hp_eq
    exact detectDM_complete hperm hD hL1ne hL2ne
  have hr_lt : r < S.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, ?_⟩)
    intro hEq
    have : q₀ ∈ S.filter (fun w ↦ w.x < q₀.x) := hEq.symm ▸ hq₀S
    exact lt_irrefl _ (Finset.mem_filter.mp this).2
  set qIdx := (selectAxisM .x r (List.finRange S.card) pIdx).eval (compOracle σ)
  have hq_eq : σ qIdx = q₀ := selectAxisM_eq_of_rank hgp hperm pIdx hq₀S
  have hq_blue : ((σ qIdx).color == .blue) = true := by simp [hq_eq, hq₀_blue]
  have hvis_true :
      (linCheckVisibleNW_SE qIdx pIdx (List.finRange S.card)).eval (linCompOracle σ) = true := by
    rw [linCheckVisibleNW_SE_eval σ hperm qIdx pIdx, hq_eq, hp_eq]
    exact ⟨hq₀_nw.1, hq₀_nw.2, hq₀_vis⟩
  have hq_blue' :
      ((σ ((selectAxisM .x r (List.finRange S.card) pIdx).eval (compOracle σ))).color == .blue) =
        true := hq_blue
  have hvis_true' :
      (linCheckVisibleNW_SE ((selectAxisM .x r (List.finRange S.card) pIdx).eval (compOracle σ))
        pIdx (List.finRange S.card)).eval (linCompOracle σ) = true := hvis_true
  simp only [LinCompAlg.runtimeParticipating_eq, linAlgForRank, FreeM.countQueries_bind, hdet,
    hr_lt, ↓reduceIte, eval_liftCompToLin, countQueries_liftCompToLin, hq_blue', hvis_true',
    FreeM.countQueries_pure]
  have hc1 := detectDM_cost (fun i ↦ (σ i).color) σ
  have hc2 := selectAxisM_countQueries_le .x σ pIdx S.card (List.finRange S.card) r
    List.length_finRange
  rw [List.length_finRange] at hc2
  have hc3 := linCheckVisibleNW_SE_cost σ
    ((selectAxisM .x r (List.finRange S.card) pIdx).eval (compOracle σ)) pIdx (List.finRange S.card)
  rw [List.length_finRange] at hc3
  omega

@[simp] theorem diagVal_mk (x y : ℝ) (c : Color) : diagVal ⟨x, y, c⟩ = x - y := rfl
theorem diagVal_eq_sub (q : ColoredPoint) : diagVal q = q.x - q.y := rfl

end

end Papers.arxiv_2106_05638
