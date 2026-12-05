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

public import Papers.arxiv_2106_05638.CrossSafetyTree
import Mathlib.Tactic.Linarith
import Papers.arxiv_2106_05638.Geometry

/-!
# Cross-Safety Tree Query Correctness (`main.tex:496-536`)

Formalizes exact correctness of both phases of querying a cross-safety tree `T_S`:
- Phase 1 (`findCornerLeafM_spec`): locates the unique corner-straddling leaf (necessarily red)
  and emits its exact orthogonal range-emptiness query `C ∩ R_L`.
- Phase 2 (`lemma_case_inside` and `queryCrossSafetyTreeM_spec`): proves Lemmas
  `lemma:case-inside`, `lemma:case-interior-node`, `lemma:case-leaf-side`, and
  `lemma:case-leaf-corner` under any effective point subset `inEff` agreeing with `S` outside the
  unique corner leaf.

## Main definitions

- `CornerBox`, `effPointSet`, `CSTResMatches`

## Main results

- `eval_cmpAxisM_x`, `eval_cmpAxisM_y`
- `findCornerLeafM_spec`
- `lemma_case_inside`
- `queryCrossSafetyTreeM_spec`
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib Cslib.Query

/-! ### Direct coordinate evaluation lemmas for `cmpAxisM` -/

/-- Evaluating `cmpAxisM .x` decides `(σ i).x ≤ (σ j).x` directly without unfolding `coord`. -/
theorem eval_cmpAxisM_x {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (cmpAxisM .x i j).eval (compOracle σ) = (by classical exact decide ((σ i).x ≤ (σ j).x)) :=
  rfl

/-- Evaluating `cmpAxisM .y` decides `(σ i).y ≤ (σ j).y` directly without unfolding `coord`. -/
theorem eval_cmpAxisM_y {n : ℕ} (σ : Fin n → ColoredPoint) (i j : Fin n) :
    (cmpAxisM .y i j).eval (compOracle σ) = (by classical exact decide ((σ i).y ≤ (σ j).y)) :=
  rfl

/-- Checks whether candidate point `cand` satisfies an optional upper coordinate bound `ub`. -/
@[expose] def checkCandAxisM {n : ℕ} (ax : Axis) (cand : Fin n) :
    Option (Fin n) → FreeM (CompOp n) (Option (Fin n))
  | none => pure (some cand)
  | some ub => do
      let ok ← cmpAxisM ax cand ub
      pure (if ok then some cand else none)

private theorem checkCandAxisM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (cand : Fin n) (ub : Option (Fin n)) :
    (checkCandAxisM ax cand ub).countQueries (compOracle σ) ≤ 1 := by
  cases ub <;> simp [checkCandAxisM]

/-- Binary-search helper computing `bx` for `queryInsideM`. -/
@[expose] def queryInsideBxM {n : ℕ} (arr : Array (Fin n)) (xU yU : Option (Fin n)) :
    FreeM (CompOp n) (Option (Fin n)) :=
  (match yU with | none => pure 0 | some yu => lowerBoundDescGtAxisM .y arr yu) >>= fun kY ↦
    if hk : kY < arr.size then checkCandAxisM .x arr[kY] xU else pure none

/-- Binary-search helper computing `by` for `queryInsideM`. -/
@[expose] def queryInsideByM {n : ℕ} (arr : Array (Fin n)) (xU yU : Option (Fin n)) :
    FreeM (CompOp n) (Option (Fin n)) :=
  (match xU with | none => pure arr.size | some xu => lowerBoundLeAxisM .x arr xu) >>= fun kX ↦
    if hk : 0 < kX ∧ kX - 1 < arr.size then checkCandAxisM .y (arr[kX - 1]'(hk.2)) yU
    else pure none

private theorem queryInsideBxM_countQueries_le {n : ℕ} (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (xU yU : Option (Fin n)) :
    (queryInsideBxM arr xU yU).countQueries (compOracle σ) ≤ Nat.log 2 arr.size + 2 := by
  unfold queryInsideBxM; rw [FreeM.countQueries_bind]
  have h1 : (match yU with
      | none => (pure 0 : FreeM (CompOp n) ℕ)
      | some yu => lowerBoundDescGtAxisM .y arr yu).countQueries (compOracle σ) ≤
      Nat.log 2 arr.size + 1 := by
    cases yU with
    | none => simp
    | some yu => exact lowerBoundDescGtAxisM_countQueries_le .y σ arr yu
  have h2 : ∀ kY, (if hk : kY < arr.size then checkCandAxisM .x arr[kY] xU
      else pure none).countQueries (compOracle σ) ≤ 1 := fun kY ↦ by
    split; · exact checkCandAxisM_countQueries_le .x σ _ xU
    · simp
  exact le_trans (Nat.add_le_add h1 (h2 _)) (by omega)

private theorem queryInsideByM_countQueries_le {n : ℕ} (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (xU yU : Option (Fin n)) :
    (queryInsideByM arr xU yU).countQueries (compOracle σ) ≤ Nat.log 2 arr.size + 2 := by
  unfold queryInsideByM; rw [FreeM.countQueries_bind]
  have h1 : (match xU with
      | none => (pure arr.size : FreeM (CompOp n) ℕ)
      | some xu => lowerBoundLeAxisM .x arr xu).countQueries (compOracle σ) ≤
      Nat.log 2 arr.size + 1 := by
    cases xU with | none => simp | some xu => exact lowerBoundLeAxisM_countQueries_le .x σ arr xu
  have h2 : ∀ kX, (if hk : 0 < kX ∧ kX - 1 < arr.size then
      checkCandAxisM .y (arr[kX - 1]'(hk.2)) yU else pure none).countQueries (compOracle σ) ≤ 1 :=
    fun kX ↦ by
      split; · exact checkCandAxisM_countQueries_le .y σ _ yU
      · simp
  exact le_trans (Nat.add_le_add h1 (h2 _)) (by omega)

/-- **Lemma `lemma:case-inside`** (`main.tex:496-507`): answers a cross-safety tree query at a
node `t` whose bounding box lies completely inside `R_L`, using two binary searches over
`t.relBlueMin`. -/
@[expose] def queryInsideM {n : ℕ} (xU yU : Option (Fin n)) (t : CrossSafetyTree n) :
    FreeM (CompOp n) (CSTQueryRes n) := do
  let bx ← queryInsideBxM t.relBlueMin xU yU
  let by_ ← queryInsideByM t.relBlueMin xU yU
  pure ⟨t.redMinBoxX, t.redMinBoxY, bx, by_⟩

/-- `queryInsideM` performs at most `2 * Nat.log 2 (t.relBlueMin.size) + 4` comparisons. -/
theorem queryInsideM_countQueries_le {n : ℕ} (σ : Fin n → ColoredPoint)
    (xU yU : Option (Fin n)) (t : CrossSafetyTree n) :
    (queryInsideM xU yU t).countQueries (compOracle σ) ≤ 2 * Nat.log 2 t.relBlueMin.size + 4 := by
  simp only [queryInsideM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have h1 := queryInsideBxM_countQueries_le σ t.relBlueMin xU yU
  have h2 := queryInsideByM_countQueries_le σ t.relBlueMin xU yU
  omega

/-- Phase 2 of querying a cross-safety tree `t` with lower range `R_L = (xL, +∞) × (yL, +∞)`,
upper range `R_U = (-∞, xU] × (-∞, yU]`, and precomputed range-emptiness answer `cornerNonempty`
for the unique corner leaf (if any) (`main.tex:496-541`). -/
@[expose] def queryCrossSafetyTreeM {n : ℕ} (xL yL : Fin n) (xU yU : Option (Fin n))
    (cornerNonempty : Bool) (t : CrossSafetyTree n) :
    FreeM (CompOp n) (CSTQueryRes n) := do
  let bb := t.bbox
  let xMaxLe ← cmpAxisM .x bb.xMaxIdx xL
  let yMaxLe ← cmpAxisM .y bb.yMaxIdx yL
  if xMaxLe || yMaxLe then pure ⟨none, none, none, none⟩ else
    let xMinLe ← cmpAxisM .x bb.xMinIdx xL
    let yMinLe ← cmpAxisM .y bb.yMinIdx yL
    if !xMinLe && !yMinLe then queryInsideM xU yU t else
      match t with
      | .leaf _ bbox _ _ =>
          if !xMinLe || !yMinLe then pure ⟨some bbox.xMaxIdx, some bbox.yMaxIdx, none, none⟩
          else if cornerNonempty then pure ⟨some bbox.xMaxIdx, some bbox.yMaxIdx, none, none⟩
          else pure ⟨none, none, none, none⟩
      | .node _ _ spAx _ _ _ _ l r => do
          let resL ← queryCrossSafetyTreeM xL yL xU yU cornerNonempty l
          let (xU', yU') ← match spAx with
            | .x => do let ny ← minOptAxisM .y yU resL.ry; pure (xU, ny)
            | .y => do let nx ← minOptAxisM .x xU resL.rx; pure (nx, yU)
          let resR ← queryCrossSafetyTreeM xL yL xU' yU' cornerNonempty r
          let rx ← minOptAxisM .x resL.rx resR.rx; let ry ← minOptAxisM .y resL.ry resR.ry
          let bx ← minOptAxisM .x resL.bx resR.bx; let by_ ← minOptAxisM .y resL.by_ resR.by_
          pure ⟨rx, ry, bx, by_⟩

theorem queryCrossSafetyTreeM_eq {n : ℕ} (xL yL : Fin n) (xU yU : Option (Fin n))
    (cne : Bool) (t : CrossSafetyTree n) : queryCrossSafetyTreeM xL yL xU yU cne t = (do
      let bb := t.bbox; let xMaxLe ← cmpAxisM .x bb.xMaxIdx xL
      let yMaxLe ← cmpAxisM .y bb.yMaxIdx yL
      if xMaxLe || yMaxLe then pure ⟨none, none, none, none⟩ else
        let xMinLe ← cmpAxisM .x bb.xMinIdx xL; let yMinLe ← cmpAxisM .y bb.yMinIdx yL
        if !xMinLe && !yMinLe then queryInsideM xU yU t else match t with
        | .leaf _ bbox _ _ =>
            if !xMinLe || !yMinLe then pure ⟨some bbox.xMaxIdx, some bbox.yMaxIdx, none, none⟩
            else if cne then pure ⟨some bbox.xMaxIdx, some bbox.yMaxIdx, none, none⟩
            else pure ⟨none, none, none, none⟩
        | .node _ _ spAx _ _ _ _ l r => do
            let resL ← queryCrossSafetyTreeM xL yL xU yU cne l
            let (xU', yU') ← match spAx with
              | .x => do let ny ← minOptAxisM .y yU resL.ry; pure (xU, ny)
              | .y => do let nx ← minOptAxisM .x xU resL.rx; pure (nx, yU)
            let resR ← queryCrossSafetyTreeM xL yL xU' yU' cne r
            let rx ← minOptAxisM .x resL.rx resR.rx; let ry ← minOptAxisM .y resL.ry resR.ry
            let bx ← minOptAxisM .x resL.bx resR.bx; let by_ ← minOptAxisM .y resL.by_ resR.by_
            pure ⟨rx, ry, bx, by_⟩) := by cases t <;> rfl

/-! ### Specification predicates for cross-safety tree queries -/

/-- Predicate stating that bounding box `b` straddles both the left and bottom boundaries of the
lower range `R_L = ((σ xL).x, +∞) × ((σ yL).y, +∞)`. -/
@[expose] def CornerBox {n : ℕ} (σ : Fin n → ColoredPoint) (xL yL : Fin n)
    (b : PointBox n) : Prop :=
  (σ b.xMinIdx).x ≤ (σ xL).x ∧ (σ xL).x < (σ b.xMaxIdx).x ∧
  (σ b.yMinIdx).y ≤ (σ yL).y ∧ (σ yL).y < (σ b.yMaxIdx).y

/-- Effective subset of points in `t.pts` belonging to `inEff ∩ R_L ∩ R_U`. -/
@[expose] noncomputable def effPointSet {n : ℕ} (σ : Fin n → ColoredPoint)
    (t : CrossSafetyTree n) (inEff : Fin n → Prop) (xL yL : Fin n)
    (xU yU : Option (Fin n)) : Finset ColoredPoint := by
  classical
  exact listPts σ (t.pts.filter (fun i ↦
    decide (inEff i ∧ InLowerRange σ xL yL (σ i) ∧ InUpperRange σ xU yU (σ i))))

theorem mem_effPointSet {n : ℕ} {σ : Fin n → ColoredPoint} {t : CrossSafetyTree n}
    {inEff : Fin n → Prop} {xL yL : Fin n} {xU yU : Option (Fin n)} {q : ColoredPoint} :
    q ∈ effPointSet σ t inEff xL yL xU yU ↔
      ∃ i ∈ t.pts, q = σ i ∧ inEff i ∧ InLowerRange σ xL yL q ∧ InUpperRange σ xU yU q := by
  classical
  simp only [effPointSet, mem_listPts, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨hi, h1, h2, h3⟩, rfl⟩; exact ⟨i, hi, rfl, h1, h2, h3⟩
  · rintro ⟨i, hi, rfl, h1, h2, h3⟩; exact ⟨i, ⟨hi, h1, h2, h3⟩, rfl⟩

/-- Exact postcondition of a cross-safety tree query on node `t` with effective subset `inEff`,
lower range `(xL, yL)`, and upper range `(xU, yU)` (`main.tex:466-470`). -/
@[expose] def CSTResMatches {n : ℕ} (σ : Fin n → ColoredPoint) (t : CrossSafetyTree n)
    (inEff : Fin n → Prop) (xL yL : Fin n) (xU yU : Option (Fin n))
    (res : CSTQueryRes n) : Prop :=
  (res.rx = none ↔ ∀ i ∈ t.pts, inEff i → InLowerRange σ xL yL (σ i) → (σ i).color ≠ .red) ∧
  (∀ rx0, res.rx = some rx0 →
    (∃ i C b, i ∈ t.pts ∧ inEff i ∧ InLowerRange σ xL yL (σ i) ∧
      (σ i).color = .red ∧ t.InLeaf i C b .red ∧ rx0 = b.xMaxIdx) ∧
    (∀ i C b, i ∈ t.pts → inEff i → InLowerRange σ xL yL (σ i) →
      (σ i).color = .red → t.InLeaf i C b .red → (σ rx0).x ≤ (σ b.xMaxIdx).x)) ∧
  (res.ry = none ↔ ∀ i ∈ t.pts, inEff i → InLowerRange σ xL yL (σ i) → (σ i).color ≠ .red) ∧
  (∀ ry0, res.ry = some ry0 →
    (∃ i C b, i ∈ t.pts ∧ inEff i ∧ InLowerRange σ xL yL (σ i) ∧
      (σ i).color = .red ∧ t.InLeaf i C b .red ∧ ry0 = b.yMaxIdx) ∧
    (∀ i C b, i ∈ t.pts → inEff i → InLowerRange σ xL yL (σ i) →
      (σ i).color = .red → t.InLeaf i C b .red → (σ ry0).y ≤ (σ b.yMaxIdx).y)) ∧
  (let P := effPointSet σ t inEff xL yL xU yU
   (res.bx = none ↔ ∀ q ∈ P, IsMinimalIn P q → q.color ≠ .blue) ∧
   (∀ bx0, res.bx = some bx0 →
     σ bx0 ∈ P ∧ (σ bx0).color = .blue ∧ IsMinimalIn P (σ bx0) ∧
     ∀ q ∈ P, q.color = .blue → IsMinimalIn P q → (σ bx0).x ≤ q.x) ∧
   (res.by_ = none ↔ ∀ q ∈ P, IsMinimalIn P q → q.color ≠ .blue) ∧
   (∀ by0, res.by_ = some by0 →
     σ by0 ∈ P ∧ (σ by0).color = .blue ∧ IsMinimalIn P (σ by0) ∧
     ∀ q ∈ P, q.color = .blue → IsMinimalIn P q → (σ by0).y ≤ q.y))

/-! ### Phase 2 correctness: inside, leaf, and interior-node lemmas -/

/-- **Lemma `lemma:case-inside`** (`main.tex:496-507`): correctness of `queryInsideM` when the
node's bounding box lies entirely inside `R_L`. -/
theorem lemma_case_inside {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n} (hwf : t.WellFormed σ S cell ax)
    {inEff : Fin n → Prop} {xL yL : Fin n} {xU yU : Option (Fin n)}
    (hxL : (σ xL).color = .red) (hyL : (σ yL).color = .red)
    (hxU : ∀ xu, xU = some xu → (σ xu).color = .red)
    (hyU : ∀ yu, yU = some yu → (σ yu).color = .red)
    (hInside : (σ xL).x < (σ t.bbox.xMinIdx).x ∧ (σ yL).y < (σ t.bbox.yMinIdx).y)
    (hEff_nonCorner : ∀ i C b c, t.InLeaf i C b c → ¬CornerBox σ xL yL b → inEff i) :
    CSTResMatches σ t inEff xL yL xU yU ((queryInsideM xU yU t).eval (compOracle σ)) := by
  classical
  have hbt := hwf.bbox_tight
  have hallRL : ∀ i ∈ t.pts, InLowerRange σ xL yL (σ i) := fun i hi ↦
    ⟨lt_of_lt_of_le hInside.1 (hbt.2.2.2.2 i hi).1,
     lt_of_lt_of_le hInside.2 (hbt.2.2.2.2 i hi).2.2.1⟩
  have hallEff : ∀ i ∈ t.pts, inEff i := fun i hi ↦ by
    obtain ⟨C, b, c, hleaf⟩ := hwf.exists_inLeaf hi
    have hprops := hwf.inLeaf_props hperm hleaf
    have hxMin_in := hprops.2.1 b.xMinIdx hprops.2.2.1.1
    refine hEff_nonCorner i C b c hleaf (fun hc ↦ ?_)
    linarith [hInside.1, (hbt.2.2.2.2 b.xMinIdx hxMin_in).1, hc.1]
  have hrx := hwf.redMinBoxX_spec hperm
  have hry := hwf.redMinBoxY_spec hperm
  set P := effPointSet σ t inEff xL yL xU yU
  have hP_char : ∀ q, q ∈ P ↔ ∃ i ∈ t.pts, q = σ i ∧ InLowerRange σ xL yL q ∧
      InUpperRange σ xU yU q := fun q ↦ by
    rw [mem_effPointSet]
    exact exists_congr fun i ↦ ⟨fun ⟨hi, hEq, _, h2, h3⟩ ↦ ⟨hi, hEq, h2, h3⟩,
      fun ⟨hi, hEq, h2, h3⟩ ↦ ⟨hi, hEq, hallEff i hi, h2, h3⟩⟩
  have hMin_iff : ∀ i ∈ t.pts, InUpperRange σ xU yU (σ i) →
      (IsMinimalIn P (σ i) ↔ IsMinimalIn (listPts σ t.pts) (σ i)) := by
    intro i hi hRU
    have hiP : σ i ∈ P := (hP_char (σ i)).mpr ⟨i, hi, rfl, hallRL i hi, hRU⟩
    have hiL : σ i ∈ listPts σ t.pts := (mem_listPts σ t.pts (σ i)).mpr ⟨i, hi, rfl⟩
    constructor
    · intro hmin
      refine ⟨hiL, fun r hr hdom ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := (mem_listPts σ t.pts r).mp hr
      have hjRU : InUpperRange σ xU yU (σ j) :=
        ⟨fun xu hxu ↦ le_trans hdom.2.1 (hRU.1 xu hxu),
         fun yu hyu ↦ le_trans hdom.2.2 (hRU.2 yu hyu)⟩
      exact hmin.2 (σ j) ((hP_char (σ j)).mpr ⟨j, hj, rfl, hallRL j hj, hjRU⟩) hdom
    · intro hmin
      refine ⟨hiP, fun r hr hdom ↦ ?_⟩
      obtain ⟨j, hj, rfl, _, _⟩ := (hP_char r).mp hr
      exact hmin.2 (σ j) ((mem_listPts σ t.pts (σ j)).mpr ⟨j, hj, rfl⟩) hdom
  set arr := t.relBlueMin
  have hArr_sorted := hwf.relBlueMin_sorted
  have hArr_mem : ∀ m (hm : m < arr.size), arr[m] ∈ t.pts ∧ (σ arr[m]).color = .blue ∧
      t.IsRelevant arr[m] ∧ IsMinimalIn (listPts σ t.pts) (σ arr[m]) := fun m hm ↦
    (hwf.relBlueMin_mem arr[m]).mp (Array.getElem_mem_toList hm)
  have hArr_inP : ∀ m (hm : m < arr.size), InUpperRange σ xU yU (σ arr[m]) →
      σ arr[m] ∈ P ∧ (σ arr[m]).color = .blue ∧ IsMinimalIn P (σ arr[m]) := fun m hm hRU ↦ by
    have hm' := hArr_mem m hm
    exact ⟨(hP_char _).mpr ⟨arr[m], hm'.1, rfl, hallRL _ hm'.1, hRU⟩, hm'.2.1,
      (hMin_iff _ hm'.1 hRU).mpr hm'.2.2.2⟩
  have hExist_min_x : ∀ q ∈ P, q.color = .blue → IsMinimalIn P q →
      ∃ m, ∃ hm : m < arr.size, InUpperRange σ xU yU (σ arr[m]) ∧ (σ arr[m]).x ≤ q.x := by
    intro q hqP hqBlue hqMin
    let B := P.filter (fun r ↦ r.color = .blue ∧ IsMinimalIn P r)
    have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hqP, hqBlue, hqMin⟩
    obtain ⟨p, hpB, hpMinX⟩ := Finset.exists_min_image B ColoredPoint.x ⟨q, hqB⟩
    have hpF := Finset.mem_filter.mp hpB
    obtain ⟨ip, hip, rfl, _, hpRU⟩ := (hP_char p).mp hpF.1
    have hrel : t.IsRelevant ip := lemma_relevant_points_suffice hgp hperm hwf hxL hyL hxU hyU
      hP_char hpF.2.1 hpF.2.2 (Or.inl fun r hrP hrBlue hrMin ↦
        hpMinX r (Finset.mem_filter.mpr ⟨hrP, hrBlue, hrMin⟩))
    have hinArr : ip ∈ arr.toList := (hwf.relBlueMin_mem ip).mpr
      ⟨hip, hpF.2.1, hrel, (hMin_iff ip hip hpRU).mp hpF.2.2⟩
    obtain ⟨m, hm, hEq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hinArr)
    refine ⟨m, hm, by rwa [hEq], ?_⟩
    rw [hEq]; exact hpMinX q hqB
  have hExist_min_y : ∀ q ∈ P, q.color = .blue → IsMinimalIn P q →
      ∃ m, ∃ hm : m < arr.size, InUpperRange σ xU yU (σ arr[m]) ∧ (σ arr[m]).y ≤ q.y := by
    intro q hqP hqBlue hqMin
    let B := P.filter (fun r ↦ r.color = .blue ∧ IsMinimalIn P r)
    have hqB : q ∈ B := Finset.mem_filter.mpr ⟨hqP, hqBlue, hqMin⟩
    obtain ⟨p, hpB, hpMinY⟩ := Finset.exists_min_image B ColoredPoint.y ⟨q, hqB⟩
    have hpF := Finset.mem_filter.mp hpB
    obtain ⟨ip, hip, rfl, _, hpRU⟩ := (hP_char p).mp hpF.1
    have hrel : t.IsRelevant ip := lemma_relevant_points_suffice hgp hperm hwf hxL hyL hxU hyU
      hP_char hpF.2.1 hpF.2.2 (Or.inr fun r hrP hrBlue hrMin ↦
        hpMinY r (Finset.mem_filter.mpr ⟨hrP, hrBlue, hrMin⟩))
    have hinArr : ip ∈ arr.toList := (hwf.relBlueMin_mem ip).mpr
      ⟨hip, hpF.2.1, hrel, (hMin_iff ip hip hpRU).mp hpF.2.2⟩
    obtain ⟨m, hm, hEq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hinArr)
    refine ⟨m, hm, by rwa [hEq], ?_⟩
    rw [hEq]; exact hpMinY q hqB
  have hBx_spec :
      let bx := (queryInsideBxM arr xU yU).eval (compOracle σ)
      (bx = none ↔ ∀ q ∈ P, IsMinimalIn P q → q.color ≠ .blue) ∧
      (∀ bx0, bx = some bx0 → σ bx0 ∈ P ∧ (σ bx0).color = .blue ∧ IsMinimalIn P (σ bx0) ∧
        ∀ q ∈ P, q.color = .blue → IsMinimalIn P q → (σ bx0).x ≤ q.x) := by
    dsimp only
    unfold queryInsideBxM
    rw [FreeM.eval_bind]
    have hcheck : ∀ cand,
        (checkCandAxisM .x cand xU).eval (compOracle σ) =
          if (∀ xu, xU = some xu → (σ cand).x ≤ (σ xu).x) then some cand else none := by
      intro cand
      cases xU with
      | none => simp [checkCandAxisM]
      | some xu =>
        by_cases hle : (σ cand).x ≤ (σ xu).x <;> simp [checkCandAxisM, hle]
    suffices hgen : ∀ (kY : ℕ),
        ((yU = none → kY = 0) ∧ kY ≤ arr.size ∧
          (∀ m, m < kY → ∃ hm : m < arr.size, ∀ yu, yU = some yu → (σ yu).y < (σ arr[m]).y) ∧
          (∀ m (hm : m < arr.size), kY ≤ m → ∀ yu, yU = some yu → (σ arr[m]).y ≤ (σ yu).y)) →
        ((if hk : kY < arr.size then checkCandAxisM .x arr[kY] xU else pure none).eval
            (compOracle σ) = none ↔ ∀ q ∈ P, IsMinimalIn P q → q.color ≠ .blue) ∧
        (∀ bx0, (if hk : kY < arr.size then checkCandAxisM .x arr[kY] xU else pure none).eval
            (compOracle σ) = some bx0 → σ bx0 ∈ P ∧ (σ bx0).color = .blue ∧
            IsMinimalIn P (σ bx0) ∧
            ∀ q ∈ P, q.color = .blue → IsMinimalIn P q → (σ bx0).x ≤ q.x) by
      apply hgen
      cases yU with
      | none =>
        refine ⟨fun _ ↦ rfl, Nat.zero_le _,
          fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ _ h ↦ nomatch h⟩
      | some yu =>
        have hdesc : ∀ a b (ha : a < arr.size) (hb : b < arr.size), a ≤ b →
            (σ arr[b]).coord .y ≤ (σ arr[a]).coord .y := fun a b ha hb hab ↦ by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hArr_sorted a b ha hb hlt).2
        obtain ⟨h1, h2, h3⟩ := lowerBoundDescGtAxisM_spec .y σ arr yu hdesc
        refine ⟨(fun h ↦ nomatch h), h1, fun m hm ↦ ?_, fun m hm hkm yu' hyu ↦ ?_⟩
        · obtain ⟨hm', hgt⟩ := h2 m hm
          exact ⟨hm', fun yu' hyu ↦ by injection hyu with h; subst h; exact hgt⟩
        · injection hyu with h; subst h; exact h3 m hm hkm
    rintro kY ⟨hkY0, hkY_le, hkY_lt, hkY_ge⟩
    split_ifs with hlt
    · rw [hcheck]
      by_cases hxok : ∀ xu, xU = some xu → (σ arr[kY]).x ≤ (σ xu).x
      · simp only [eq_true hxok, ↓reduceIte, reduceCtorEq, false_iff, not_forall, not_not,
          Option.some.injEq]
        have hRU_kY : InUpperRange σ xU yU (σ arr[kY]) := ⟨hxok, hkY_ge kY hlt le_rfl⟩
        have hinP := hArr_inP kY hlt hRU_kY
        refine ⟨⟨σ arr[kY], hinP.1, hinP.2.2, hinP.2.1⟩, fun bx0 hbx ↦ ?_⟩
        subst hbx
        refine ⟨hinP.1, hinP.2.1, hinP.2.2, fun q hqP hqBlue hqMin ↦ ?_⟩
        obtain ⟨m, hm, hmRU, hmx⟩ := hExist_min_x q hqP hqBlue hqMin
        have hkm : kY ≤ m := by
          by_contra hltm; push Not at hltm
          obtain ⟨_, hgt⟩ := hkY_lt m hltm
          cases yU with
          | none => have := hkY0 rfl; omega
          | some yu => linarith [hgt yu rfl, hmRU.2 yu rfl]
        rcases eq_or_lt_of_le hkm with rfl | hlt'
        · exact hmx
        · exact le_trans (hArr_sorted kY m hlt hm hlt').1.le hmx
      · simp only [hxok, ↓reduceIte, true_iff, reduceCtorEq, IsEmpty.forall_iff]
        refine ⟨fun q hqP hqMin hqBlue ↦ ?_, fun _ ↦ trivial⟩
        obtain ⟨m, hm, hmRU, _⟩ := hExist_min_x q hqP hqBlue hqMin
        have hkm : kY ≤ m := by
          by_contra hltm; push Not at hltm
          obtain ⟨_, hgt⟩ := hkY_lt m hltm
          cases yU with
          | none => have := hkY0 rfl; omega
          | some yu => linarith [hgt yu rfl, hmRU.2 yu rfl]
        apply hxok
        intro xu hxu
        rcases eq_or_lt_of_le hkm with rfl | hlt'
        · exact hmRU.1 xu hxu
        · exact le_trans (hArr_sorted kY m hlt hm hlt').1.le (hmRU.1 xu hxu)
    · simp only [FreeM.eval_pure, true_iff, reduceCtorEq, IsEmpty.forall_iff]
      refine ⟨fun q hqP hqMin hqBlue ↦ ?_, fun _ ↦ trivial⟩
      obtain ⟨m, hm, hmRU, _⟩ := hExist_min_x q hqP hqBlue hqMin
      have hmk : m < kY := by omega
      obtain ⟨_, hgt⟩ := hkY_lt m hmk
      cases yU with
      | none => have := hkY0 rfl; omega
      | some yu => linarith [hgt yu rfl, hmRU.2 yu rfl]
  have hBy_spec :
      let by_ := (queryInsideByM arr xU yU).eval (compOracle σ)
      (by_ = none ↔ ∀ q ∈ P, IsMinimalIn P q → q.color ≠ .blue) ∧
      (∀ by0, by_ = some by0 → σ by0 ∈ P ∧ (σ by0).color = .blue ∧ IsMinimalIn P (σ by0) ∧
        ∀ q ∈ P, q.color = .blue → IsMinimalIn P q → (σ by0).y ≤ q.y) := by
    dsimp only
    unfold queryInsideByM
    rw [FreeM.eval_bind]
    have hcheck : ∀ cand,
        (checkCandAxisM .y cand yU).eval (compOracle σ) =
          if (∀ yu, yU = some yu → (σ cand).y ≤ (σ yu).y) then some cand else none := by
      intro cand
      cases yU with
      | none => simp [checkCandAxisM]
      | some yu =>
        by_cases hle : (σ cand).y ≤ (σ yu).y <;> simp [checkCandAxisM, hle]
    suffices hgen : ∀ (kX : ℕ),
        ((xU = none → kX = arr.size) ∧ kX ≤ arr.size ∧
          (∀ m, m < kX → ∃ hm : m < arr.size, ∀ xu, xU = some xu → (σ arr[m]).x ≤ (σ xu).x) ∧
          (∀ m (hm : m < arr.size), kX ≤ m → ∀ xu, xU = some xu → (σ xu).x < (σ arr[m]).x)) →
        ((if hk : 0 < kX ∧ kX - 1 < arr.size then
            checkCandAxisM .y (arr[kX - 1]'(hk.2)) yU else pure none).eval
            (compOracle σ) = none ↔ ∀ q ∈ P, IsMinimalIn P q → q.color ≠ .blue) ∧
        (∀ by0, (if hk : 0 < kX ∧ kX - 1 < arr.size then
            checkCandAxisM .y (arr[kX - 1]'(hk.2)) yU else pure none).eval
            (compOracle σ) = some by0 → σ by0 ∈ P ∧ (σ by0).color = .blue ∧
            IsMinimalIn P (σ by0) ∧
            ∀ q ∈ P, q.color = .blue → IsMinimalIn P q → (σ by0).y ≤ q.y) by
      apply hgen
      cases xU with
      | none =>
        refine ⟨fun _ ↦ rfl, le_rfl,
          fun m hm ↦ ⟨hm, fun _ h ↦ nomatch h⟩, fun _ _ _ _ h ↦ nomatch h⟩
      | some xu =>
        have hasc : ∀ a b (ha : a < arr.size) (hb : b < arr.size), a ≤ b →
            (σ arr[a]).coord .x ≤ (σ arr[b]).coord .x := fun a b ha hb hab ↦ by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hArr_sorted a b ha hb hlt).1
        obtain ⟨h1, h2, h3⟩ := lowerBoundLeAxisM_spec .x σ arr xu hasc
        refine ⟨(fun h ↦ nomatch h), h1, fun m hm ↦ ?_, fun m hm hkm xu' hxu ↦ ?_⟩
        · obtain ⟨hm', hle⟩ := h2 m hm
          exact ⟨hm', fun xu' hxu ↦ by injection hxu with h; subst h; exact hle⟩
        · injection hxu with h; subst h; exact h3 m hm hkm
    rintro kX ⟨hkX0, hkX_le, hkX_lt, hkX_ge⟩
    split_ifs with hlt
    · set cand := arr[kX - 1]'(hlt.2)
      rw [hcheck]
      have hkm_lt : kX - 1 < kX := by omega
      by_cases hyok : ∀ yu, yU = some yu → (σ cand).y ≤ (σ yu).y
      · simp only [eq_true hyok, ↓reduceIte, reduceCtorEq, false_iff, not_forall, not_not,
          Option.some.injEq]
        have hRU_kX : InUpperRange σ xU yU (σ cand) :=
          ⟨(hkX_lt (kX - 1) hkm_lt).2, hyok⟩
        have hinP := hArr_inP (kX - 1) hlt.2 hRU_kX
        refine ⟨⟨σ cand, hinP.1, hinP.2.2, hinP.2.1⟩, fun by0 hby ↦ ?_⟩
        subst hby
        refine ⟨hinP.1, hinP.2.1, hinP.2.2, fun q hqP hqBlue hqMin ↦ ?_⟩
        obtain ⟨m, hm, hmRU, hmy⟩ := hExist_min_y q hqP hqBlue hqMin
        have hmk : m ≤ kX - 1 := by
          by_contra hgt; push Not at hgt
          have hle : kX ≤ m := by omega
          cases xU with
          | none => have := hkX0 rfl; omega
          | some xu => linarith [hkX_ge m hm hle xu rfl, hmRU.1 xu rfl]
        rcases eq_or_lt_of_le hmk with rfl | hlt'
        · exact hmy
        · exact le_trans (hArr_sorted m (kX - 1) hm hlt.2 hlt').2.le hmy
      · simp only [hyok, ↓reduceIte, true_iff, reduceCtorEq, IsEmpty.forall_iff]
        refine ⟨fun q hqP hqMin hqBlue ↦ ?_, fun _ ↦ trivial⟩
        obtain ⟨m, hm, hmRU, _⟩ := hExist_min_y q hqP hqBlue hqMin
        have hmk : m ≤ kX - 1 := by
          by_contra hgt; push Not at hgt
          have hle : kX ≤ m := by omega
          cases xU with
          | none => have := hkX0 rfl; omega
          | some xu => linarith [hkX_ge m hm hle xu rfl, hmRU.1 xu rfl]
        apply hyok
        intro yu hyu
        rcases eq_or_lt_of_le hmk with rfl | hlt'
        · exact hmRU.2 yu hyu
        · exact le_trans (hArr_sorted m (kX - 1) hm hlt.2 hlt').2.le (hmRU.2 yu hyu)
    · simp only [FreeM.eval_pure, true_iff, reduceCtorEq, IsEmpty.forall_iff]
      refine ⟨fun q hqP hqMin hqBlue ↦ ?_, fun _ ↦ trivial⟩
      obtain ⟨m, hm, hmRU, _⟩ := hExist_min_y q hqP hqBlue hqMin
      have hkz : kX = 0 := by omega
      have hkm : kX ≤ m := by omega
      cases xU with
      | none => have := hkX0 rfl; omega
      | some xu => linarith [hkX_ge m hm hkm xu rfl, hmRU.1 xu rfl]
  simp only [queryInsideM, FreeM.eval_bind, FreeM.eval_pure, CSTResMatches]
  refine ⟨?_, ?_, ?_, ?_, hBx_spec.1, hBx_spec.2, hBy_spec.1, hBy_spec.2⟩
  · rw [hrx.1]; exact ⟨fun h i hi _ _ ↦ h i hi, fun h i hi ↦ h i hi (hallEff i hi) (hallRL i hi)⟩
  · intro rx0 hrx0
    obtain ⟨⟨i, C, b, hi, hcol, hL, hEq⟩, hmin⟩ := hrx.2 rx0 hrx0
    exact ⟨⟨i, C, b, hi, hallEff i hi, hallRL i hi, hcol, hL, hEq⟩,
      fun i' C' b' hi' _ _ hcol' hL' ↦ hmin i' C' b' hi' hcol' hL'⟩
  · rw [hry.1]; exact ⟨fun h i hi _ _ ↦ h i hi, fun h i hi ↦ h i hi (hallEff i hi) (hallRL i hi)⟩
  · intro ry0 hry0
    obtain ⟨⟨i, C, b, hi, hcol, hL, hEq⟩, hmin⟩ := hry.2 ry0 hry0
    exact ⟨⟨i, C, b, hi, hallEff i hi, hallRL i hi, hcol, hL, hEq⟩,
      fun i' C' b' hi' _ _ hcol' hL' ↦ hmin i' C' b' hi' hcol' hL'⟩

/-- Main correctness theorem for `queryCrossSafetyTreeM`, combining Lemmas `lemma:case-inside`,
`lemma:case-interior-node`, `lemma:case-leaf-side`, and `lemma:case-leaf-corner`
(`main.tex:496-541`). -/
theorem queryCrossSafetyTreeM_spec {n : ℕ} {σ : Fin n → ColoredPoint} {S : Finset ColoredPoint}
    (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {cell : KDCell} {ax : Axis} {t : CrossSafetyTree n} (hwf : t.WellFormed σ S cell ax)
    {inEff : Fin n → Prop} {xL yL : Fin n} {xU yU : Option (Fin n)} {cornerNonempty : Bool}
    (hxL : (σ xL).color = .red) (hyL : (σ yL).color = .red)
    (hxU : ∀ xu, xU = some xu → (σ xu).color = .red)
    (hyU : ∀ yu, yU = some yu → (σ yu).color = .red)
    (hEff_nonCorner : ∀ i C b c, t.InLeaf i C b c → ¬CornerBox σ xL yL b → inEff i)
    (hEff_corner : ∀ C b c, (∃ i, t.InLeaf i C b c) → CornerBox σ xL yL b →
      (cornerNonempty = true ↔ ∃ i ∈ C, inEff i ∧ InLowerRange σ xL yL (σ i))) :
    CSTResMatches σ t inEff xL yL xU yU
      ((queryCrossSafetyTreeM xL yL xU yU cornerNonempty t).eval (compOracle σ)) := by
  classical
  induction t generalizing cell ax xU yU with
  | leaf pts bb lc arr =>
    have hbt : bb.IsTightFor σ pts := hwf.2.2.2.1
    have hcs := hwf.2.2.2.2.1
    have hcol : ∀ i ∈ pts, (σ i).color = lc := fun i hi ↦
      hcs (σ i) (hperm.mem i)
        (Box.mem_implies_cross ((PointBox.mem_toBox_iff hbt (σ i)).mpr (hbt.2.2.2.2 i hi)))
    unfold queryCrossSafetyTreeM
    simp only [CrossSafetyTree.bbox_leaf, FreeM.eval_bind, eval_cmpAxisM_x, eval_cmpAxisM_y]
    by_cases hdisj : (σ bb.xMaxIdx).x ≤ (σ xL).x ∨ (σ bb.yMaxIdx).y ≤ (σ yL).y
    · have hcond : (decide ((σ bb.xMaxIdx).x ≤ (σ xL).x) ||
          decide ((σ bb.yMaxIdx).y ≤ (σ yL).y)) = true := by
        rcases hdisj with h | h <;> simp [h]
      simp only [hcond, ↓reduceIte, FreeM.eval_pure, CSTResMatches]
      have hnone : ∀ i ∈ pts, ¬InLowerRange σ xL yL (σ i) := fun i hi hRL ↦ by
        rcases hdisj with hx | hy
        · linarith [hRL.1, (hbt.2.2.2.2 i hi).2.1]
        · linarith [hRL.2, (hbt.2.2.2.2 i hi).2.2.2]
      refine ⟨⟨fun _ i hi _ hRL _ ↦ absurd hRL (hnone i hi), fun _ ↦ trivial⟩,
        (fun _ h ↦ nomatch h),
        ⟨fun _ i hi _ hRL _ ↦ absurd hRL (hnone i hi), fun _ ↦ trivial⟩,
        (fun _ h ↦ nomatch h),
        ⟨fun _ q hq _ _ ↦ by
          obtain ⟨i, hi, rfl, _, hRL, _⟩ := mem_effPointSet.mp hq; exact absurd hRL (hnone i hi),
          fun _ ↦ trivial⟩,
        (fun _ h ↦ nomatch h),
        ⟨fun _ q hq _ _ ↦ by
          obtain ⟨i, hi, rfl, _, hRL, _⟩ := mem_effPointSet.mp hq; exact absurd hRL (hnone i hi),
          fun _ ↦ trivial⟩,
        (fun _ h ↦ nomatch h)⟩
    · push Not at hdisj
      have hcond : (decide ((σ bb.xMaxIdx).x ≤ (σ xL).x) ||
          decide ((σ bb.yMaxIdx).y ≤ (σ yL).y)) = false := by
        simp [not_le.mpr hdisj.1, not_le.mpr hdisj.2]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, eval_cmpAxisM_x,
        eval_cmpAxisM_y]
      by_cases hins : (σ xL).x < (σ bb.xMinIdx).x ∧ (σ yL).y < (σ bb.yMinIdx).y
      · have hcond2 : (!decide ((σ bb.xMinIdx).x ≤ (σ xL).x) &&
            !decide ((σ bb.yMinIdx).y ≤ (σ yL).y)) = true := by
          simp [not_le.mpr hins.1, not_le.mpr hins.2]
        simp only [hcond2, ↓reduceIte]
        exact lemma_case_inside hgp hperm hwf hxL hyL hxU hyU hins hEff_nonCorner
      · have hcond2 : (!decide ((σ bb.xMinIdx).x ≤ (σ xL).x) &&
            !decide ((σ bb.yMinIdx).y ≤ (σ yL).y)) = false := by
          by_contra hne
          have ht := Bool.eq_true_of_not_eq_false hne
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at ht
          exact hins ht
        simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
        have hlc : lc = .red := by
          cases lc with
          | red => rfl
          | blue =>
            exfalso
            obtain ⟨hx1, hx2, hy1, hy2⟩ := PointBox.toBox_coords hbt
            by_cases hx : (σ bb.xMinIdx).x ≤ (σ xL).x
            · exact (obs_line_through_point (hperm.mem xL) hxL
                (by simpa using hcs)).1 ⟨by linarith, by linarith [hdisj.1]⟩
            · have hy : (σ bb.yMinIdx).y ≤ (σ yL).y := by
                by_contra hy'; exact hins ⟨lt_of_not_ge hx, lt_of_not_ge hy'⟩
              exact (obs_line_through_point (hperm.mem yL) hyL
                (by simpa using hcs)).2 ⟨by linarith, by linarith [hdisj.2]⟩
        subst hlc
        have hnoBlue : ∀ q ∈ effPointSet σ (.leaf pts bb .red arr) inEff xL yL xU yU,
            IsMinimalIn (effPointSet σ (.leaf pts bb .red arr) inEff xL yL xU yU) q →
            q.color ≠ .blue := fun q hq _ ↦ by
          obtain ⟨i, hi, rfl, _, _, _⟩ := mem_effPointSet.mp hq
          rw [hcol i hi]; decide
        by_cases hside : (σ xL).x < (σ bb.xMinIdx).x ∨ (σ yL).y < (σ bb.yMinIdx).y
        · have hcond3 : (!decide ((σ bb.xMinIdx).x ≤ (σ xL).x) ||
              !decide ((σ bb.yMinIdx).y ≤ (σ yL).y)) = true := by
            rcases hside with h | h <;> simp [not_le.mpr h]
          simp only [hcond3, ↓reduceIte, FreeM.eval_pure, CSTResMatches]
          have hnotC : ¬CornerBox σ xL yL bb := fun hc ↦ by
            rcases hside with hx | hy <;> linarith [hc.1, hc.2.2.1]
          have hex : ∃ i ∈ pts, inEff i ∧ InLowerRange σ xL yL (σ i) := by
            rcases hside with hx | hy
            · refine ⟨bb.yMaxIdx, hbt.2.2.2.1,
                hEff_nonCorner bb.yMaxIdx pts bb .red ⟨hbt.2.2.2.1, rfl, rfl, rfl⟩ hnotC,
                lt_of_lt_of_le hx (hbt.2.2.2.2 bb.yMaxIdx hbt.2.2.2.1).1, hdisj.2⟩
            · refine ⟨bb.xMaxIdx, hbt.2.1,
                hEff_nonCorner bb.xMaxIdx pts bb .red ⟨hbt.2.1, rfl, rfl, rfl⟩ hnotC,
                hdisj.1, lt_of_lt_of_le hy (hbt.2.2.2.2 bb.xMaxIdx hbt.2.1).2.2.1⟩
          obtain ⟨i0, hi0, hi0E, hi0RL⟩ := hex
          refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd (hcol i0 hi0) (h i0 hi0 hi0E hi0RL)⟩,
            fun rx0 hrx ↦ by
              injection hrx with h; subst h
              exact ⟨⟨i0, pts, bb, hi0, hi0E, hi0RL, hcol i0 hi0, ⟨hi0, rfl, rfl, rfl⟩, rfl⟩,
                fun _ _ _ _ _ _ _ hL ↦ by rcases hL with ⟨_, rfl, rfl, _⟩; exact le_rfl⟩,
            ⟨(fun h ↦ nomatch h), fun h ↦ absurd (hcol i0 hi0) (h i0 hi0 hi0E hi0RL)⟩,
            fun ry0 hry ↦ by
              injection hry with h; subst h
              exact ⟨⟨i0, pts, bb, hi0, hi0E, hi0RL, hcol i0 hi0, ⟨hi0, rfl, rfl, rfl⟩, rfl⟩,
                fun _ _ _ _ _ _ _ hL ↦ by rcases hL with ⟨_, rfl, rfl, _⟩; exact le_rfl⟩,
            ⟨fun _ ↦ hnoBlue, fun _ ↦ trivial⟩, (fun _ h ↦ nomatch h),
            ⟨fun _ ↦ hnoBlue, fun _ ↦ trivial⟩, (fun _ h ↦ nomatch h)⟩
        · push Not at hside
          have hcond3 : (!decide ((σ bb.xMinIdx).x ≤ (σ xL).x) ||
              !decide ((σ bb.yMinIdx).y ≤ (σ yL).y)) = false := by
            simp [hside.1, hside.2]
          simp only [hcond3, Bool.false_eq_true, ↓reduceIte]
          have hcorn : CornerBox σ xL yL bb := ⟨hside.1, hdisj.1, hside.2, hdisj.2⟩
          have hce := hEff_corner pts bb .red ⟨bb.xMinIdx, hbt.1, rfl, rfl, rfl⟩ hcorn
          cases hcne : cornerNonempty
          · simp only [Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, CSTResMatches]
            have hnone : ∀ i ∈ pts, inEff i → ¬InLowerRange σ xL yL (σ i) := fun i hi hiE hRL ↦
              Bool.false_ne_true (hcne ▸ hce.mpr ⟨i, hi, hiE, hRL⟩)
            refine ⟨⟨fun _ i hi hiE hRL _ ↦ absurd hRL (hnone i hi hiE), fun _ ↦ trivial⟩,
              (fun _ h ↦ nomatch h),
              ⟨fun _ i hi hiE hRL _ ↦ absurd hRL (hnone i hi hiE), fun _ ↦ trivial⟩,
              (fun _ h ↦ nomatch h),
              ⟨fun _ ↦ hnoBlue, fun _ ↦ trivial⟩, (fun _ h ↦ nomatch h),
              ⟨fun _ ↦ hnoBlue, fun _ ↦ trivial⟩, (fun _ h ↦ nomatch h)⟩
          · simp only [↓reduceIte, FreeM.eval_pure, CSTResMatches]
            obtain ⟨i0, hi0, hi0E, hi0RL⟩ := hce.mp hcne
            refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd (hcol i0 hi0) (h i0 hi0 hi0E hi0RL)⟩,
              fun rx0 hrx ↦ by
                injection hrx with h; subst h
                exact ⟨⟨i0, pts, bb, hi0, hi0E, hi0RL, hcol i0 hi0, ⟨hi0, rfl, rfl, rfl⟩, rfl⟩,
                  fun _ _ _ _ _ _ _ hL ↦ by rcases hL with ⟨_, rfl, rfl, _⟩; exact le_rfl⟩,
              ⟨(fun h ↦ nomatch h), fun h ↦ absurd (hcol i0 hi0) (h i0 hi0 hi0E hi0RL)⟩,
              fun ry0 hry ↦ by
                injection hry with h; subst h
                exact ⟨⟨i0, pts, bb, hi0, hi0E, hi0RL, hcol i0 hi0, ⟨hi0, rfl, rfl, rfl⟩, rfl⟩,
                  fun _ _ _ _ _ _ _ hL ↦ by rcases hL with ⟨_, rfl, rfl, _⟩; exact le_rfl⟩,
              ⟨fun _ ↦ hnoBlue, fun _ ↦ trivial⟩, (fun _ h ↦ nomatch h),
              ⟨fun _ ↦ hnoBlue, fun _ ↦ trivial⟩, (fun _ h ↦ nomatch h)⟩
  | node pts bb spAx sp rx ry arr l r ihl ihr =>
    have hbt : bb.IsTightFor σ pts := hwf.2.2.2.1
    have hl := hwf.2.2.2.2.2.2.2.1
    have hr := hwf.2.2.2.2.2.2.2.2.1
    unfold queryCrossSafetyTreeM
    simp only [CrossSafetyTree.bbox_node, FreeM.eval_bind, eval_cmpAxisM_x, eval_cmpAxisM_y]
    by_cases hdisj : (σ bb.xMaxIdx).x ≤ (σ xL).x ∨ (σ bb.yMaxIdx).y ≤ (σ yL).y
    · have hcond : (decide ((σ bb.xMaxIdx).x ≤ (σ xL).x) ||
          decide ((σ bb.yMaxIdx).y ≤ (σ yL).y)) = true := by
        rcases hdisj with h | h <;> simp [h]
      simp only [hcond, ↓reduceIte, FreeM.eval_pure, CSTResMatches]
      have hnone : ∀ i ∈ pts, ¬InLowerRange σ xL yL (σ i) := fun i hi hRL ↦ by
        rcases hdisj with hx | hy
        · linarith [hRL.1, (hbt.2.2.2.2 i hi).2.1]
        · linarith [hRL.2, (hbt.2.2.2.2 i hi).2.2.2]
      refine ⟨⟨fun _ i hi _ hRL _ ↦ absurd hRL (hnone i hi), fun _ ↦ trivial⟩,
        (fun _ h ↦ nomatch h),
        ⟨fun _ i hi _ hRL _ ↦ absurd hRL (hnone i hi), fun _ ↦ trivial⟩,
        (fun _ h ↦ nomatch h),
        ⟨fun _ q hq _ _ ↦ by
          obtain ⟨i, hi, rfl, _, hRL, _⟩ := mem_effPointSet.mp hq; exact absurd hRL (hnone i hi),
          fun _ ↦ trivial⟩,
        (fun _ h ↦ nomatch h),
        ⟨fun _ q hq _ _ ↦ by
          obtain ⟨i, hi, rfl, _, hRL, _⟩ := mem_effPointSet.mp hq; exact absurd hRL (hnone i hi),
          fun _ ↦ trivial⟩,
        (fun _ h ↦ nomatch h)⟩
    · push Not at hdisj
      have hcond : (decide ((σ bb.xMaxIdx).x ≤ (σ xL).x) ||
          decide ((σ bb.yMaxIdx).y ≤ (σ yL).y)) = false := by
        simp [not_le.mpr hdisj.1, not_le.mpr hdisj.2]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, eval_cmpAxisM_x,
        eval_cmpAxisM_y]
      by_cases hins : (σ xL).x < (σ bb.xMinIdx).x ∧ (σ yL).y < (σ bb.yMinIdx).y
      · have hcond2 : (!decide ((σ bb.xMinIdx).x ≤ (σ xL).x) &&
            !decide ((σ bb.yMinIdx).y ≤ (σ yL).y)) = true := by
          simp [not_le.mpr hins.1, not_le.mpr hins.2]
        simp only [hcond2, ↓reduceIte]
        exact lemma_case_inside hgp hperm hwf hxL hyL hxU hyU hins hEff_nonCorner
      · have hcond2 : (!decide ((σ bb.xMinIdx).x ≤ (σ xL).x) &&
            !decide ((σ bb.yMinIdx).y ≤ (σ yL).y)) = false := by
          by_contra hne
          have ht := Bool.eq_true_of_not_eq_false hne
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at ht
          exact hins ht
        simp only [hcond2, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind]
        have hmem_part : ∀ i : Fin n, i ∈ pts ↔ i ∈ l.pts ∨ i ∈ r.pts := fun i ↦ by
          have hm := hwf.mem_pts_iff i
          simp only [CrossSafetyTree.pts_node] at hm
          rw [hm, hl.mem_pts_iff i, hr.mem_pts_iff i,
            KDCell.mem_splitLeft, KDCell.mem_splitRight]
          constructor
          · intro h; rcases lt_or_ge ((σ i).coord spAx) ((σ sp).coord spAx) with h1 | h2
            · exact Or.inl ⟨h, h1⟩
            · exact Or.inr ⟨h, h2⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hsep_lr : ∀ a ∈ l.pts, ∀ b ∈ r.pts, (σ a).coord spAx < (σ b).coord spAx := by
          intro a ha b hb
          have h1 := ((KDCell.mem_splitLeft cell spAx _ _).mp ((hl.mem_pts_iff a).mp ha)).2
          have h2 := ((KDCell.mem_splitRight cell spAx _ _).mp ((hr.mem_pts_iff b).mp hb)).2
          linarith
        have hdisj_lr : ∀ a ∈ l.pts, a ∉ r.pts := fun a ha har ↦
          lt_irrefl _ (hsep_lr a ha a har)
        set resL := (queryCrossSafetyTreeM xL yL xU yU cornerNonempty l).eval (compOracle σ)
        have hresL := ihl hl hxU hyU
          (fun i C b c hL ↦ hEff_nonCorner i C b c (Or.inl hL))
          (fun C b c ⟨i, hL⟩ ↦ hEff_corner C b c ⟨i, Or.inl hL⟩)
        set upd := (match spAx with
          | .x => do let ny ← minOptAxisM .y yU resL.ry; pure (xU, ny)
          | .y => do let nx ← minOptAxisM .x xU resL.rx; pure (nx, yU)).eval (compOracle σ)
        have hxU'_red : ∀ xu, upd.1 = some xu → (σ xu).color = .red := by
          intro xu hxu
          cases spAx with
          | x =>
            simp only [upd, FreeM.eval_bind, FreeM.eval_pure] at hxu
            exact hxU xu hxu
          | y =>
            simp only [upd, FreeM.eval_bind, FreeM.eval_pure, eval_minOptAxisM] at hxu
            cases hx0 : xU with
            | none =>
              rw [hx0] at hxu
              obtain ⟨⟨i, C, b, _, _, _, _, hL, hEq⟩, _⟩ := hresL.2.1 xu hxu
              have hprops := hl.inLeaf_props hperm hL
              rw [hEq]; exact hprops.2.2.2.2 b.xMaxIdx hprops.2.2.1.2.1
            | some x0 =>
              rw [hx0] at hxu
              cases hrx0 : resL.rx with
              | none =>
                rw [hrx0] at hxu; injection hxu with h; subst h; exact hxU x0 hx0
              | some rx0 =>
                rw [hrx0] at hxu
                by_cases hle : (σ x0).coord .x ≤ (σ rx0).coord .x
                · simp only [hle, ↓reduceIte, Option.some.injEq] at hxu; subst hxu; exact hxU x0 hx0
                · simp only [hle, ↓reduceIte, Option.some.injEq] at hxu; subst hxu
                  obtain ⟨⟨i, C, b, _, _, _, _, hL, hEq⟩, _⟩ := hresL.2.1 rx0 hrx0
                  have hprops := hl.inLeaf_props hperm hL
                  rw [hEq]; exact hprops.2.2.2.2 b.xMaxIdx hprops.2.2.1.2.1
        have hyU'_red : ∀ yu, upd.2 = some yu → (σ yu).color = .red := by
          intro yu hyu
          cases spAx with
          | x =>
            simp only [upd, FreeM.eval_bind, FreeM.eval_pure, eval_minOptAxisM] at hyu
            cases hy0 : yU with
            | none =>
              rw [hy0] at hyu
              obtain ⟨⟨i, C, b, _, _, _, _, hL, hEq⟩, _⟩ := hresL.2.2.2.1 yu hyu
              have hprops := hl.inLeaf_props hperm hL
              rw [hEq]; exact hprops.2.2.2.2 b.yMaxIdx hprops.2.2.1.2.2.2.1
            | some y0 =>
              rw [hy0] at hyu
              cases hry0 : resL.ry with
              | none =>
                rw [hry0] at hyu; injection hyu with h; subst h; exact hyU y0 hy0
              | some ry0 =>
                rw [hry0] at hyu
                by_cases hle : (σ y0).coord .y ≤ (σ ry0).coord .y
                · simp only [hle, ↓reduceIte, Option.some.injEq] at hyu; subst hyu; exact hyU y0 hy0
                · simp only [hle, ↓reduceIte, Option.some.injEq] at hyu; subst hyu
                  obtain ⟨⟨i, C, b, _, _, _, _, hL, hEq⟩, _⟩ := hresL.2.2.2.1 ry0 hry0
                  have hprops := hl.inLeaf_props hperm hL
                  rw [hEq]; exact hprops.2.2.2.2 b.yMaxIdx hprops.2.2.1.2.2.2.1
          | y =>
            simp only [upd, FreeM.eval_bind, FreeM.eval_pure] at hyu
            exact hyU yu hyu
        set resR := (queryCrossSafetyTreeM xL yL upd.1 upd.2 cornerNonempty r).eval (compOracle σ)
        have hresR := ihr hr hxU'_red hyU'_red
          (fun i C b c hR ↦ hEff_nonCorner i C b c (Or.inr hR))
          (fun C b c ⟨i, hR⟩ ↦ hEff_corner C b c ⟨i, Or.inr hR⟩)
        have hMin_opt_spec : ∀ (ax0 : Axis) (o1 o2 : Option (Fin n)) (Q1 Q2 : Fin n → Prop),
            (o1 = none ↔ ∀ i, ¬Q1 i) →
            (∀ x1, o1 = some x1 → Q1 x1 ∧ ∀ i, Q1 i → (σ x1).coord ax0 ≤ (σ i).coord ax0) →
            (o2 = none ↔ ∀ i, ¬Q2 i) →
            (∀ x2, o2 = some x2 → Q2 x2 ∧ ∀ i, Q2 i → (σ x2).coord ax0 ≤ (σ i).coord ax0) →
            let m := (minOptAxisM ax0 o1 o2).eval (compOracle σ)
            (m = none ↔ ∀ i, ¬(Q1 i ∨ Q2 i)) ∧
            (∀ x0, m = some x0 → (Q1 x0 ∨ Q2 x0) ∧
              ∀ i, (Q1 i ∨ Q2 i) → (σ x0).coord ax0 ≤ (σ i).coord ax0) := by
          intro ax0 o1 o2 Q1 Q2 h1n h1s h2n h2s
          dsimp only; rw [eval_minOptAxisM]
          cases o1 with
          | none =>
            have hQ1 : ∀ i, ¬Q1 i := h1n.mp rfl
            refine ⟨by rw [h2n]; simp [hQ1], fun x0 hx0 ↦ ?_⟩
            obtain ⟨hq2, hmin2⟩ := h2s x0 hx0
            exact ⟨Or.inr hq2, fun i hi ↦ hi.elim (fun h ↦ absurd h (hQ1 i)) (hmin2 i)⟩
          | some x1 =>
            obtain ⟨hq1, hmin1⟩ := h1s x1 rfl
            cases o2 with
            | none =>
              have hQ2 : ∀ i, ¬Q2 i := h2n.mp rfl
              refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd (Or.inl hq1) (h x1)⟩, fun x0 hx0 ↦ ?_⟩
              injection hx0 with h; subst h
              exact ⟨Or.inl hq1, fun i hi ↦ hi.elim (hmin1 i) (fun h ↦ absurd h (hQ2 i))⟩
            | some x2 =>
              obtain ⟨hq2, hmin2⟩ := h2s x2 rfl
              by_cases hle : (σ x1).coord ax0 ≤ (σ x2).coord ax0
              · simp only [hle, ↓reduceIte]
                refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd (Or.inl hq1) (h x1)⟩,
                  fun x0 hx0 ↦ ?_⟩
                injection hx0 with h; subst h
                exact ⟨Or.inl hq1, fun i hi ↦
                  hi.elim (hmin1 i) (fun h ↦ le_trans hle (hmin2 i h))⟩
              · simp only [hle, ↓reduceIte]
                refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd (Or.inr hq2) (h x2)⟩,
                  fun x0 hx0 ↦ ?_⟩
                injection hx0 with h; subst h
                exact ⟨Or.inr hq2, fun i hi ↦
                  hi.elim (fun h ↦ le_trans (le_of_not_ge hle) (hmin1 i h)) (hmin2 i)⟩
        have hrx_comb :
            let mx := (minOptAxisM .x resL.rx resR.rx).eval (compOracle σ)
            (mx = none ↔ ∀ i ∈ pts, inEff i → InLowerRange σ xL yL (σ i) → (σ i).color ≠ .red) ∧
            (∀ rx0, mx = some rx0 →
              (∃ i C b, i ∈ pts ∧ inEff i ∧ InLowerRange σ xL yL (σ i) ∧ (σ i).color = .red ∧
                (l.InLeaf i C b .red ∨ r.InLeaf i C b .red) ∧ rx0 = b.xMaxIdx) ∧
              (∀ i C b, i ∈ pts → inEff i → InLowerRange σ xL yL (σ i) → (σ i).color = .red →
                (l.InLeaf i C b .red ∨ r.InLeaf i C b .red) → (σ rx0).x ≤ (σ b.xMaxIdx).x)) := by
          let Q1 (idx : Fin n) : Prop :=
            ∃ i C b, i ∈ l.pts ∧ inEff i ∧ InLowerRange σ xL yL (σ i) ∧ (σ i).color = .red ∧
              l.InLeaf i C b .red ∧ idx = b.xMaxIdx
          let Q2 (idx : Fin n) : Prop :=
            ∃ i C b, i ∈ r.pts ∧ inEff i ∧ InLowerRange σ xL yL (σ i) ∧ (σ i).color = .red ∧
              r.InLeaf i C b .red ∧ idx = b.xMaxIdx
          have h1n : resL.rx = none ↔ ∀ idx, ¬Q1 idx := by
            rw [hresL.1]; constructor
            · intro h idx ⟨i, _, _, hi, hiE, hRL, hcol, _, _⟩; exact h i hi hiE hRL hcol
            · intro h i hi hiE hRL hcol
              obtain ⟨C, b, c, hL⟩ := hl.exists_inLeaf hi
              have hc : c = .red := ((hl.inLeaf_props hperm hL).2.2.2.2 i
                (hl.inLeaf_props hperm hL).1).symm.trans hcol
              subst hc; exact h b.xMaxIdx ⟨i, C, b, hi, hiE, hRL, hcol, hL, rfl⟩
          have h2n : resR.rx = none ↔ ∀ idx, ¬Q2 idx := by
            rw [hresR.1]; constructor
            · intro h idx ⟨i, _, _, hi, hiE, hRL, hcol, _, _⟩; exact h i hi hiE hRL hcol
            · intro h i hi hiE hRL hcol
              obtain ⟨C, b, c, hR⟩ := hr.exists_inLeaf hi
              have hc : c = .red := ((hr.inLeaf_props hperm hR).2.2.2.2 i
                (hr.inLeaf_props hperm hR).1).symm.trans hcol
              subst hc; exact h b.xMaxIdx ⟨i, C, b, hi, hiE, hRL, hcol, hR, rfl⟩
          have h1s : ∀ x1, resL.rx = some x1 → Q1 x1 ∧
              ∀ idx, Q1 idx → (σ x1).coord .x ≤ (σ idx).coord .x := fun x1 hx1 ↦ by
            obtain ⟨hA, hB⟩ := hresL.2.1 x1 hx1
            exact ⟨hA, fun idx ⟨i, C, b, hi, hiE, hRL, hcol, hL, hEq⟩ ↦
              hEq ▸ hB i C b hi hiE hRL hcol hL⟩
          have h2s : ∀ x2, resR.rx = some x2 → Q2 x2 ∧
              ∀ idx, Q2 idx → (σ x2).coord .x ≤ (σ idx).coord .x := fun x2 hx2 ↦ by
            obtain ⟨hA, hB⟩ := hresR.2.1 x2 hx2
            exact ⟨hA, fun idx ⟨i, C, b, hi, hiE, hRL, hcol, hR, hEq⟩ ↦
              hEq ▸ hB i C b hi hiE hRL hcol hR⟩
          obtain ⟨hmn, hms⟩ := hMin_opt_spec .x resL.rx resR.rx Q1 Q2 h1n h1s h2n h2s
          refine ⟨(by
            rw [hmn]; constructor
            · intro h i hi hiE hRL hcol
              rcases (hmem_part i).mp hi with hiL | hiR
              · obtain ⟨C, b, c, hL⟩ := hl.exists_inLeaf hiL
                have hc : c = .red := ((hl.inLeaf_props hperm hL).2.2.2.2 i
                  (hl.inLeaf_props hperm hL).1).symm.trans hcol
                subst hc; exact h b.xMaxIdx (Or.inl ⟨i, C, b, hiL, hiE, hRL, hcol, hL, rfl⟩)
              · obtain ⟨C, b, c, hR⟩ := hr.exists_inLeaf hiR
                have hc : c = .red := ((hr.inLeaf_props hperm hR).2.2.2.2 i
                  (hr.inLeaf_props hperm hR).1).symm.trans hcol
                subst hc; exact h b.xMaxIdx (Or.inr ⟨i, C, b, hiR, hiE, hRL, hcol, hR, rfl⟩)
            · rintro h idx
                (⟨i, _, _, hi, hiE, hRL, hcol, _, _⟩ | ⟨i, _, _, hi, hiE, hRL, hcol, _, _⟩)
              · exact h i ((hmem_part i).mpr (Or.inl hi)) hiE hRL hcol
              · exact h i ((hmem_part i).mpr (Or.inr hi)) hiE hRL hcol),
            fun rx0 hrx0 ↦ by
              obtain ⟨hq, hmin⟩ := hms rx0 hrx0
              refine ⟨?_, fun i C b hi hiE hRL hcol hleaf ↦ ?_⟩
              · rcases hq with ⟨i, C, b, hi, hiE, hRL, hcol, hL, hEq⟩ |
                  ⟨i, C, b, hi, hiE, hRL, hcol, hR, hEq⟩
                · exact ⟨i, C, b, (hmem_part i).mpr (Or.inl hi), hiE, hRL, hcol, Or.inl hL, hEq⟩
                · exact ⟨i, C, b, (hmem_part i).mpr (Or.inr hi), hiE, hRL, hcol, Or.inr hR, hEq⟩
              · rcases hleaf with hL | hR
                · have hiL := (hl.inLeaf_props hperm hL).2.1 i (hl.inLeaf_props hperm hL).1
                  exact hmin b.xMaxIdx (Or.inl ⟨i, C, b, hiL, hiE, hRL, hcol, hL, rfl⟩)
                · have hiR := (hr.inLeaf_props hperm hR).2.1 i (hr.inLeaf_props hperm hR).1
                  exact hmin b.xMaxIdx (Or.inr ⟨i, C, b, hiR, hiE, hRL, hcol, hR, rfl⟩)⟩
        have hry_comb :
            let my := (minOptAxisM .y resL.ry resR.ry).eval (compOracle σ)
            (my = none ↔ ∀ i ∈ pts, inEff i → InLowerRange σ xL yL (σ i) → (σ i).color ≠ .red) ∧
            (∀ ry0, my = some ry0 →
              (∃ i C b, i ∈ pts ∧ inEff i ∧ InLowerRange σ xL yL (σ i) ∧ (σ i).color = .red ∧
                (l.InLeaf i C b .red ∨ r.InLeaf i C b .red) ∧ ry0 = b.yMaxIdx) ∧
              (∀ i C b, i ∈ pts → inEff i → InLowerRange σ xL yL (σ i) → (σ i).color = .red →
                (l.InLeaf i C b .red ∨ r.InLeaf i C b .red) → (σ ry0).y ≤ (σ b.yMaxIdx).y)) := by
          let Q1 (idx : Fin n) : Prop :=
            ∃ i C b, i ∈ l.pts ∧ inEff i ∧ InLowerRange σ xL yL (σ i) ∧ (σ i).color = .red ∧
              l.InLeaf i C b .red ∧ idx = b.yMaxIdx
          let Q2 (idx : Fin n) : Prop :=
            ∃ i C b, i ∈ r.pts ∧ inEff i ∧ InLowerRange σ xL yL (σ i) ∧ (σ i).color = .red ∧
              r.InLeaf i C b .red ∧ idx = b.yMaxIdx
          have h1n : resL.ry = none ↔ ∀ idx, ¬Q1 idx := by
            rw [hresL.2.2.1]; constructor
            · intro h idx ⟨i, _, _, hi, hiE, hRL, hcol, _, _⟩; exact h i hi hiE hRL hcol
            · intro h i hi hiE hRL hcol
              obtain ⟨C, b, c, hL⟩ := hl.exists_inLeaf hi
              have hc : c = .red := ((hl.inLeaf_props hperm hL).2.2.2.2 i
                (hl.inLeaf_props hperm hL).1).symm.trans hcol
              subst hc; exact h b.yMaxIdx ⟨i, C, b, hi, hiE, hRL, hcol, hL, rfl⟩
          have h2n : resR.ry = none ↔ ∀ idx, ¬Q2 idx := by
            rw [hresR.2.2.1]; constructor
            · intro h idx ⟨i, _, _, hi, hiE, hRL, hcol, _, _⟩; exact h i hi hiE hRL hcol
            · intro h i hi hiE hRL hcol
              obtain ⟨C, b, c, hR⟩ := hr.exists_inLeaf hi
              have hc : c = .red := ((hr.inLeaf_props hperm hR).2.2.2.2 i
                (hr.inLeaf_props hperm hR).1).symm.trans hcol
              subst hc; exact h b.yMaxIdx ⟨i, C, b, hi, hiE, hRL, hcol, hR, rfl⟩
          have h1s : ∀ y1, resL.ry = some y1 → Q1 y1 ∧
              ∀ idx, Q1 idx → (σ y1).coord .y ≤ (σ idx).coord .y := fun y1 hy1 ↦ by
            obtain ⟨hA, hB⟩ := hresL.2.2.2.1 y1 hy1
            exact ⟨hA, fun idx ⟨i, C, b, hi, hiE, hRL, hcol, hL, hEq⟩ ↦
              hEq ▸ hB i C b hi hiE hRL hcol hL⟩
          have h2s : ∀ y2, resR.ry = some y2 → Q2 y2 ∧
              ∀ idx, Q2 idx → (σ y2).coord .y ≤ (σ idx).coord .y := fun y2 hy2 ↦ by
            obtain ⟨hA, hB⟩ := hresR.2.2.2.1 y2 hy2
            exact ⟨hA, fun idx ⟨i, C, b, hi, hiE, hRL, hcol, hR, hEq⟩ ↦
              hEq ▸ hB i C b hi hiE hRL hcol hR⟩
          obtain ⟨hmn, hms⟩ := hMin_opt_spec .y resL.ry resR.ry Q1 Q2 h1n h1s h2n h2s
          refine ⟨(by
            rw [hmn]; constructor
            · intro h i hi hiE hRL hcol
              rcases (hmem_part i).mp hi with hiL | hiR
              · obtain ⟨C, b, c, hL⟩ := hl.exists_inLeaf hiL
                have hc : c = .red := ((hl.inLeaf_props hperm hL).2.2.2.2 i
                  (hl.inLeaf_props hperm hL).1).symm.trans hcol
                subst hc; exact h b.yMaxIdx (Or.inl ⟨i, C, b, hiL, hiE, hRL, hcol, hL, rfl⟩)
              · obtain ⟨C, b, c, hR⟩ := hr.exists_inLeaf hiR
                have hc : c = .red := ((hr.inLeaf_props hperm hR).2.2.2.2 i
                  (hr.inLeaf_props hperm hR).1).symm.trans hcol
                subst hc; exact h b.yMaxIdx (Or.inr ⟨i, C, b, hiR, hiE, hRL, hcol, hR, rfl⟩)
            · rintro h idx
                (⟨i, _, _, hi, hiE, hRL, hcol, _, _⟩ | ⟨i, _, _, hi, hiE, hRL, hcol, _, _⟩)
              · exact h i ((hmem_part i).mpr (Or.inl hi)) hiE hRL hcol
              · exact h i ((hmem_part i).mpr (Or.inr hi)) hiE hRL hcol),
            fun ry0 hry0 ↦ by
              obtain ⟨hq, hmin⟩ := hms ry0 hry0
              refine ⟨?_, fun i C b hi hiE hRL hcol hleaf ↦ ?_⟩
              · rcases hq with ⟨i, C, b, hi, hiE, hRL, hcol, hL, hEq⟩ |
                  ⟨i, C, b, hi, hiE, hRL, hcol, hR, hEq⟩
                · exact ⟨i, C, b, (hmem_part i).mpr (Or.inl hi), hiE, hRL, hcol, Or.inl hL, hEq⟩
                · exact ⟨i, C, b, (hmem_part i).mpr (Or.inr hi), hiE, hRL, hcol, Or.inr hR, hEq⟩
              · rcases hleaf with hL | hR
                · have hiL := (hl.inLeaf_props hperm hL).2.1 i (hl.inLeaf_props hperm hL).1
                  exact hmin b.yMaxIdx (Or.inl ⟨i, C, b, hiL, hiE, hRL, hcol, hL, rfl⟩)
                · have hiR := (hr.inLeaf_props hperm hR).2.1 i (hr.inLeaf_props hperm hR).1
                  exact hmin b.yMaxIdx (Or.inr ⟨i, C, b, hiR, hiE, hRL, hcol, hR, rfl⟩)⟩
        set PU := effPointSet σ (.node pts bb spAx sp rx ry arr l r) inEff xL yL xU yU
        set PL := effPointSet σ l inEff xL yL xU yU
        set PR := effPointSet σ r inEff xL yL upd.1 upd.2
        have hPL_sub : ∀ q, q ∈ PL → q ∈ PU := fun q hq ↦ by
          obtain ⟨i, hi, rfl, hiE, hRL, hRU⟩ := mem_effPointSet.mp hq
          exact mem_effPointSet.mpr ⟨i, (hmem_part i).mpr (Or.inl hi), rfl, hiE, hRL, hRU⟩
        have hRU'_imp_RU : ∀ p, InUpperRange σ upd.1 upd.2 p → InUpperRange σ xU yU p := by
          intro p hp
          cases spAx with
          | x =>
            simp only [upd, FreeM.eval_bind, FreeM.eval_pure] at hp
            refine ⟨hp.1, fun yu hyu ↦ ?_⟩
            have h2 := hp.2
            rw [eval_minOptAxisM, hyu] at h2
            cases hrv : resL.ry with
            | none => exact h2 yu (by simp [hrv])
            | some ry0 =>
              rw [hrv] at h2
              by_cases hle : (σ yu).coord .y ≤ (σ ry0).coord .y
              · simp only [hle, ↓reduceIte] at h2; exact h2 yu rfl
              · simp only [hle, ↓reduceIte] at h2
                exact le_trans (h2 ry0 rfl) (le_of_not_ge hle)
          | y =>
            simp only [upd, FreeM.eval_bind, FreeM.eval_pure] at hp
            refine ⟨fun xu hxu ↦ ?_, hp.2⟩
            have h1 := hp.1
            rw [eval_minOptAxisM, hxu] at h1
            cases hrv : resL.rx with
            | none => exact h1 xu (by simp [hrv])
            | some rx0 =>
              rw [hrv] at h1
              by_cases hle : (σ xu).coord .x ≤ (σ rx0).coord .x
              · simp only [hle, ↓reduceIte] at h1; exact h1 xu rfl
              · simp only [hle, ↓reduceIte] at h1
                exact le_trans (h1 rx0 rfl) (le_of_not_ge hle)
        have hPR_sub : ∀ q, q ∈ PR → q ∈ PU := fun q hq ↦ by
          obtain ⟨i, hi, rfl, hiE, hRL, hRU'⟩ := mem_effPointSet.mp hq
          exact mem_effPointSet.mpr
            ⟨i, (hmem_part i).mpr (Or.inr hi), rfl, hiE, hRL, hRU'_imp_RU _ hRU'⟩
        have hMinL_iff : ∀ q ∈ PL, IsMinimalIn PU q ↔ IsMinimalIn PL q := by
          intro q hqL
          obtain ⟨iq, hiq, rfl, _, _, _⟩ := mem_effPointSet.mp hqL
          constructor
          · intro hm; exact ⟨hqL, fun a ha hdom ↦ hm.2 a (hPL_sub a ha) hdom⟩
          · intro hm
            refine ⟨hPL_sub _ hqL, fun a ha hdom ↦ ?_⟩
            obtain ⟨ia, hia, rfl, hiaE, hiaRL, hiaRU⟩ := mem_effPointSet.mp ha
            rcases (hmem_part ia).mp hia with hiaL | hiaR
            · exact hm.2 (σ ia) (mem_effPointSet.mpr ⟨ia, hiaL, rfl, hiaE, hiaRL, hiaRU⟩) hdom
            · have hsep := hsep_lr iq hiq ia hiaR
              cases spAx <;> simp only [ColoredPoint.coord_x, ColoredPoint.coord_y] at hsep <;>
                linarith [hdom.2.1, hdom.2.2]
        have hBlueR_in_PR : ∀ i ∈ r.pts, inEff i → InLowerRange σ xL yL (σ i) →
            InUpperRange σ xU yU (σ i) → (σ i).color = .blue →
            (σ i ∈ PR ↔ ∀ q ∈ PL, q.color = .red → ¬Dominates (σ i) q) := by
          intro i hiR hiE hiRL hiRU hblue
          have hred_dom_iff : (∀ q ∈ PL, q.color = .red → ¬Dominates (σ i) q) ↔
              (match spAx with
               | .x => ∀ ry0, resL.ry = some ry0 → (σ i).y ≤ (σ ry0).y
               | .y => ∀ rx0, resL.rx = some rx0 → (σ i).x ≤ (σ rx0).x) := by
            cases spAx with
            | x =>
              constructor
              · intro hno ry0 hry0
                obtain ⟨⟨j, C, b, hjL, hjE, hjRL, hjRed, hleaf, hEq⟩, _⟩ :=
                  hresL.2.2.2.1 ry0 hry0
                have hprops := hl.inLeaf_props hperm hleaf
                by_contra hgt; push Not at hgt
                have hjy : (σ j).y < (σ i).y := by
                  have h1 := (hprops.2.2.1.2.2.2.2 j hprops.1).2.2.2
                  rw [hEq] at hgt; linarith
                have hjx : (σ j).x < (σ i).x := hsep_lr j hjL i hiR
                have hjRU : InUpperRange σ xU yU (σ j) :=
                  ⟨fun xu hxu ↦ le_trans hjx.le (hiRU.1 xu hxu),
                   fun yu hyu ↦ le_trans hjy.le (hiRU.2 yu hyu)⟩
                exact hno (σ j) (mem_effPointSet.mpr ⟨j, hjL, rfl, hjE, hjRL, hjRU⟩) hjRed
                  ⟨fun heq ↦ by rw [heq, hjRed] at hblue; exact Color.noConfusion hblue,
                    hjx.le, hjy.le⟩
              · intro hle q hqL hqRed hdom
                obtain ⟨j, hjL, rfl, hjE, hjRL, _⟩ := mem_effPointSet.mp hqL
                obtain ⟨C, b, c, hleaf⟩ := hl.exists_inLeaf hjL
                have hprops := hl.inLeaf_props hperm hleaf
                have hc : c = .red := (hprops.2.2.2.2 j hprops.1).symm.trans hqRed
                subst hc
                have hne : resL.ry ≠ none := fun h ↦ hresL.2.2.1.mp h j hjL hjE hjRL hqRed
                obtain ⟨ry0, hry0⟩ := Option.ne_none_iff_exists'.mp hne
                have hminY := (hresL.2.2.2.1 ry0 hry0).2 j C b hjL hjE hjRL hqRed hleaf
                have hlt := obs_line_through_point (hperm.mem i) hblue
                  (by simpa using hprops.2.2.2.1)
                obtain ⟨_, _, hy1, hy2⟩ := PointBox.toBox_coords hprops.2.2.1
                have hj_lo := (hprops.2.2.1.2.2.2.2 j hprops.1).2.2.1
                have hi_le : (σ i).y ≤ (σ b.yMaxIdx).y := le_trans (hle ry0 hry0) hminY
                exact hlt.2 ⟨by linarith [hdom.2.2], by linarith⟩
            | y =>
              constructor
              · intro hno rx0 hrx0
                obtain ⟨⟨j, C, b, hjL, hjE, hjRL, hjRed, hleaf, hEq⟩, _⟩ := hresL.2.1 rx0 hrx0
                have hprops := hl.inLeaf_props hperm hleaf
                by_contra hgt; push Not at hgt
                have hjx : (σ j).x < (σ i).x := by
                  have h1 := (hprops.2.2.1.2.2.2.2 j hprops.1).2.1
                  rw [hEq] at hgt; linarith
                have hjy : (σ j).y < (σ i).y := hsep_lr j hjL i hiR
                have hjRU : InUpperRange σ xU yU (σ j) :=
                  ⟨fun xu hxu ↦ le_trans hjx.le (hiRU.1 xu hxu),
                   fun yu hyu ↦ le_trans hjy.le (hiRU.2 yu hyu)⟩
                exact hno (σ j) (mem_effPointSet.mpr ⟨j, hjL, rfl, hjE, hjRL, hjRU⟩) hjRed
                  ⟨fun heq ↦ by rw [heq, hjRed] at hblue; exact Color.noConfusion hblue,
                    hjx.le, hjy.le⟩
              · intro hle q hqL hqRed hdom
                obtain ⟨j, hjL, rfl, hjE, hjRL, _⟩ := mem_effPointSet.mp hqL
                obtain ⟨C, b, c, hleaf⟩ := hl.exists_inLeaf hjL
                have hprops := hl.inLeaf_props hperm hleaf
                have hc : c = .red := (hprops.2.2.2.2 j hprops.1).symm.trans hqRed
                subst hc
                have hne : resL.rx ≠ none := fun h ↦ hresL.1.mp h j hjL hjE hjRL hqRed
                obtain ⟨rx0, hrx0⟩ := Option.ne_none_iff_exists'.mp hne
                have hminX := (hresL.2.1 rx0 hrx0).2 j C b hjL hjE hjRL hqRed hleaf
                have hlt := obs_line_through_point (hperm.mem i) hblue
                  (by simpa using hprops.2.2.2.1)
                obtain ⟨hx1, hx2, _, _⟩ := PointBox.toBox_coords hprops.2.2.1
                have hj_lo := (hprops.2.2.1.2.2.2.2 j hprops.1).1
                have hi_le : (σ i).x ≤ (σ b.xMaxIdx).x := le_trans (hle rx0 hrx0) hminX
                exact hlt.1 ⟨by linarith [hdom.2.1], by linarith⟩
          rw [hred_dom_iff, mem_effPointSet]
          constructor
          · rintro ⟨i', hi'R, hEq, _, _, hRU'⟩
            have := hperm.1 hEq; subst this
            cases spAx with
            | x =>
              intro ry0 hry0
              have h2 := hRU'.2
              simp only [upd, FreeM.eval_bind, FreeM.eval_pure, eval_minOptAxisM, hry0] at h2
              cases hy0 : yU with
              | none => rw [hy0] at h2; exact h2 ry0 rfl
              | some y0 =>
                rw [hy0] at h2
                by_cases hle : (σ y0).coord .y ≤ (σ ry0).coord .y
                · simp only [hle, ↓reduceIte] at h2; exact le_trans (h2 y0 rfl) hle
                · simp only [hle, ↓reduceIte] at h2; exact h2 ry0 rfl
            | y =>
              intro rx0 hrx0
              have h1 := hRU'.1
              simp only [upd, FreeM.eval_bind, FreeM.eval_pure, eval_minOptAxisM, hrx0] at h1
              cases hx0 : xU with
              | none => rw [hx0] at h1; exact h1 rx0 rfl
              | some x0 =>
                rw [hx0] at h1
                by_cases hle : (σ x0).coord .x ≤ (σ rx0).coord .x
                · simp only [hle, ↓reduceIte] at h1; exact le_trans (h1 x0 rfl) hle
                · simp only [hle, ↓reduceIte] at h1; exact h1 rx0 rfl
          · intro hbd
            refine ⟨i, hiR, rfl, hiE, hiRL, ?_⟩
            cases spAx with
            | x =>
              simp only [inUpperRange_iff, upd, FreeM.eval_bind, FreeM.eval_pure, eval_minOptAxisM]
              refine ⟨hiRU.1, fun yu hyu ↦ ?_⟩
              cases hy0 : yU with
              | none => rw [hy0] at hyu; exact hbd yu hyu
              | some y0 =>
                rw [hy0] at hyu
                cases hry0 : resL.ry with
                | none => rw [hry0] at hyu; injection hyu with h; subst h; exact hiRU.2 y0 hy0
                | some ry0 =>
                  rw [hry0] at hyu
                  by_cases hle : (σ y0).coord .y ≤ (σ ry0).coord .y
                  · simp only [hle, ↓reduceIte, Option.some.injEq] at hyu; subst hyu
                    exact hiRU.2 y0 hy0
                  · simp only [hle, ↓reduceIte, Option.some.injEq] at hyu; subst hyu
                    exact hbd ry0 hry0
            | y =>
              simp only [inUpperRange_iff, upd, FreeM.eval_bind, FreeM.eval_pure, eval_minOptAxisM]
              refine ⟨fun xu hxu ↦ ?_, hiRU.2⟩
              cases hx0 : xU with
              | none => rw [hx0] at hxu; exact hbd xu hxu
              | some x0 =>
                rw [hx0] at hxu
                cases hrx0 : resL.rx with
                | none => rw [hrx0] at hxu; injection hxu with h; subst h; exact hiRU.1 x0 hx0
                | some rx0 =>
                  rw [hrx0] at hxu
                  by_cases hle : (σ x0).coord .x ≤ (σ rx0).coord .x
                  · simp only [hle, ↓reduceIte, Option.some.injEq] at hxu; subst hxu
                    exact hiRU.1 x0 hx0
                  · simp only [hle, ↓reduceIte, Option.some.injEq] at hxu; subst hxu
                    exact hbd rx0 hrx0
        have hBlueR_min_iff : ∀ q ∈ PR, q.color = .blue →
            (IsMinimalIn PU q ↔ IsMinimalIn PR q ∧
              (match spAx with
               | .x => ∀ by0, resL.by_ = some by0 → q.y ≤ (σ by0).y
               | .y => ∀ bx0, resL.bx = some bx0 → q.x ≤ (σ bx0).x)) := by
          intro q hqPR hqBlue
          obtain ⟨i, hiR, rfl, hiE, hiRL, hiRU'⟩ := mem_effPointSet.mp hqPR
          have hiRU := hRU'_imp_RU _ hiRU'
          have hnoRedL := (hBlueR_in_PR i hiR hiE hiRL hiRU hqBlue).mp hqPR
          have hgpPL : IsGeneralPosition PL := fun a ha b hb hab ↦ by
            obtain ⟨ia, _, rfl, _, _, _⟩ := mem_effPointSet.mp ha
            obtain ⟨ib, _, rfl, _, _, _⟩ := mem_effPointSet.mp hb
            exact hgp (σ ia) (hperm.mem ia) (σ ib) (hperm.mem ib) hab
          constructor
          · intro hmU
            refine ⟨⟨hqPR, fun a ha hdom ↦ hmU.2 a (hPR_sub a ha) hdom⟩, ?_⟩
            cases spAx with
            | x =>
              intro by0 hby0
              obtain ⟨hbyP, _, _, _⟩ := hresL.2.2.2.2.2.2.2 by0 hby0
              obtain ⟨jb, hjbL, hEq, _, _, _⟩ := mem_effPointSet.mp hbyP
              have hjx : (σ by0).x < (σ i).x := by
                have hjb : by0 = jb := hperm.1 hEq
                rw [hjb]; exact hsep_lr jb hjbL i hiR
              by_contra hgt; push Not at hgt
              exact hmU.2 (σ by0) (hPL_sub _ hbyP)
                ⟨fun h ↦ by linarith [congrArg ColoredPoint.x h], hjx.le, le_of_lt hgt⟩
            | y =>
              intro bx0 hbx0
              obtain ⟨hbxP, _, _, _⟩ := hresL.2.2.2.2.2.1 bx0 hbx0
              obtain ⟨jb, hjbL, hEq, _, _, _⟩ := mem_effPointSet.mp hbxP
              have hjy : (σ bx0).y < (σ i).y := by
                have hjb : bx0 = jb := hperm.1 hEq
                rw [hjb]; exact hsep_lr jb hjbL i hiR
              by_contra hgt; push Not at hgt
              exact hmU.2 (σ bx0) (hPL_sub _ hbxP)
                ⟨fun h ↦ by linarith [congrArg ColoredPoint.y h], le_of_lt hgt, hjy.le⟩
          · rintro ⟨hmR, hbdL⟩
            refine ⟨hPR_sub _ hqPR, fun a haU hdom ↦ ?_⟩
            obtain ⟨ia, hia, rfl, hiaE, hiaRL, hiaRU⟩ := mem_effPointSet.mp haU
            rcases (hmem_part ia).mp hia with hiaL | hiaR
            · have haPL : σ ia ∈ PL := mem_effPointSet.mpr ⟨ia, hiaL, rfl, hiaE, hiaRL, hiaRU⟩
              obtain ⟨m, hmMin, hma⟩ := exists_quadMinimal_le hgpPL .ne haPL
              have hmPL : m ∈ PL := ((mem_quadMinimalSet_iff .ne PL m).mp hmMin).1
              have hmIsMin : IsMinimalIn PL m := by
                have h1 := (mem_quadMinimalSet_iff .ne PL m).mp hmMin
                exact ⟨h1.1, fun r hr hd ↦ h1.2 r hr ((Quad.dominates_ne_iff m r).mpr hd)⟩
              have hdom_m : Dominates (σ i) m := by
                rcases hma with rfl | hdm
                · exact hdom
                · have hd' := (Quad.dominates_ne_iff (σ ia) m).mp hdm
                  exact ⟨fun h ↦ by
                    obtain ⟨jm, hjmL, hEq, _, _, _⟩ := mem_effPointSet.mp hmPL
                    have him : i = jm := hperm.1 (h.trans hEq)
                    exact hdisj_lr jm hjmL (him ▸ hiR),
                    le_trans hd'.2.1 hdom.2.1, le_trans hd'.2.2 hdom.2.2⟩
              cases hmc : m.color with
              | red => exact hnoRedL m hmPL hmc hdom_m
              | blue =>
                cases spAx with
                | x =>
                  have hne : resL.by_ ≠ none := fun h ↦
                    hresL.2.2.2.2.2.2.1.mp h m hmPL hmIsMin hmc
                  obtain ⟨by0, hby0⟩ := Option.ne_none_iff_exists'.mp hne
                  have hle1 := (hresL.2.2.2.2.2.2.2 by0 hby0).2.2.2 m hmPL hmc hmIsMin
                  have hle2 := hbdL by0 hby0
                  have hne' : (σ i).y ≠ m.y := by
                    obtain ⟨jm, hjmL, rfl, _, _, _⟩ := mem_effPointSet.mp hmPL
                    exact (hgp (σ i) (hperm.mem i) (σ jm) (hperm.mem jm)
                      (hperm.1.ne (fun h ↦ hdisj_lr jm hjmL (h ▸ hiR)))).2
                  exact hne' (by linarith [hdom_m.2.2, hle1, hle2])
                | y =>
                  have hne : resL.bx ≠ none := fun h ↦
                    hresL.2.2.2.2.1.mp h m hmPL hmIsMin hmc
                  obtain ⟨bx0, hbx0⟩ := Option.ne_none_iff_exists'.mp hne
                  have hle1 := (hresL.2.2.2.2.2.1 bx0 hbx0).2.2.2 m hmPL hmc hmIsMin
                  have hle2 := hbdL bx0 hbx0
                  have hne' : (σ i).x ≠ m.x := by
                    obtain ⟨jm, hjmL, rfl, _, _, _⟩ := mem_effPointSet.mp hmPL
                    exact (hgp (σ i) (hperm.mem i) (σ jm) (hperm.mem jm)
                      (hperm.1.ne (fun h ↦ hdisj_lr jm hjmL (h ▸ hiR)))).1
                  exact hne' (by linarith [hdom_m.2.1, hle1, hle2])
            · have haRU' : InUpperRange σ upd.1 upd.2 (σ ia) :=
                ⟨fun xu hxu ↦ le_trans hdom.2.1 (hiRU'.1 xu hxu),
                 fun yu hyu ↦ le_trans hdom.2.2 (hiRU'.2 yu hyu)⟩
              exact hmR.2 (σ ia) (mem_effPointSet.mpr ⟨ia, hiaR, rfl, hiaE, hiaRL, haRU'⟩) hdom
        have hbx_comb :
            let bx := (minOptAxisM .x resL.bx resR.bx).eval (compOracle σ)
            (bx = none ↔ ∀ q ∈ PU, IsMinimalIn PU q → q.color ≠ .blue) ∧
            (∀ bx0, bx = some bx0 → σ bx0 ∈ PU ∧ (σ bx0).color = .blue ∧ IsMinimalIn PU (σ bx0) ∧
              ∀ q ∈ PU, q.color = .blue → IsMinimalIn PU q → (σ bx0).x ≤ q.x) := by
          dsimp only; rw [eval_minOptAxisM]
          have hnoU_of_noLR : (∀ q ∈ PL, IsMinimalIn PL q → q.color ≠ .blue) →
              (∀ q ∈ PR, IsMinimalIn PR q → q.color ≠ .blue) →
              ∀ q ∈ PU, IsMinimalIn PU q → q.color ≠ .blue := by
            intro hnoL hnoR q hqU hqMin hqBlue
            obtain ⟨i, hi, rfl, hiE, hiRL, hiRU⟩ := mem_effPointSet.mp hqU
            rcases (hmem_part i).mp hi with hiL | hiR
            · have hqL : σ i ∈ PL := mem_effPointSet.mpr ⟨i, hiL, rfl, hiE, hiRL, hiRU⟩
              exact hnoL _ hqL ((hMinL_iff _ hqL).mp hqMin) hqBlue
            · have hqPR : σ i ∈ PR := (hBlueR_in_PR i hiR hiE hiRL hiRU hqBlue).mpr
                (fun r hrL _ hdom ↦ hqMin.2 r (hPL_sub r hrL) hdom)
              exact hnoR _ hqPR ((hBlueR_min_iff _ hqPR hqBlue).mp hqMin).1 hqBlue
          cases hbxL : resL.bx with
          | none =>
            have hnoL := hresL.2.2.2.2.1.mp hbxL
            have hbyL : resL.by_ = none := hresL.2.2.2.2.2.2.1.mpr hnoL
            cases hbxR : resR.bx with
            | none =>
              have hnoR := hresR.2.2.2.2.1.mp hbxR
              exact ⟨⟨fun _ ↦ hnoU_of_noLR hnoL hnoR, fun _ ↦ rfl⟩, fun _ h ↦ nomatch h⟩
            | some rx0 =>
              obtain ⟨hrxP, hrxB, hrxM, hrxMin⟩ := hresR.2.2.2.2.2.1 rx0 hbxR
              have hrxMU : IsMinimalIn PU (σ rx0) := (hBlueR_min_iff _ hrxP hrxB).mpr
                ⟨hrxM, by cases spAx <;> simp [hbxL, hbyL]⟩
              refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd hrxB (h _ (hPR_sub _ hrxP) hrxMU)⟩,
                fun bx0 hbx ↦ ?_⟩
              injection hbx with h; subst h
              refine ⟨hPR_sub _ hrxP, hrxB, hrxMU, fun q hqU hqB hqM ↦ ?_⟩
              obtain ⟨i, hi, rfl, hiE, hiRL, hiRU⟩ := mem_effPointSet.mp hqU
              rcases (hmem_part i).mp hi with hiL | hiR
              · have hqL : σ i ∈ PL := mem_effPointSet.mpr ⟨i, hiL, rfl, hiE, hiRL, hiRU⟩
                exact absurd hqB (hnoL _ hqL ((hMinL_iff _ hqL).mp hqM))
              · have hqPR : σ i ∈ PR := (hBlueR_in_PR i hiR hiE hiRL hiRU hqB).mpr
                  (fun r hrL _ hdom ↦ hqM.2 r (hPL_sub r hrL) hdom)
                exact hrxMin _ hqPR hqB ((hBlueR_min_iff _ hqPR hqB).mp hqM).1
          | some lx0 =>
            obtain ⟨hlxP, hlxB, hlxM, hlxMin⟩ := hresL.2.2.2.2.2.1 lx0 hbxL
            have hlxMU : IsMinimalIn PU (σ lx0) := (hMinL_iff _ hlxP).mpr hlxM
            cases hbxR : resR.bx with
            | none =>
              have hnoR := hresR.2.2.2.2.1.mp hbxR
              refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd hlxB (h _ (hPL_sub _ hlxP) hlxMU)⟩,
                fun bx0 hbx ↦ ?_⟩
              injection hbx with h; subst h
              refine ⟨hPL_sub _ hlxP, hlxB, hlxMU, fun q hqU hqB hqM ↦ ?_⟩
              obtain ⟨i, hi, rfl, hiE, hiRL, hiRU⟩ := mem_effPointSet.mp hqU
              rcases (hmem_part i).mp hi with hiL | hiR
              · have hqL : σ i ∈ PL := mem_effPointSet.mpr ⟨i, hiL, rfl, hiE, hiRL, hiRU⟩
                exact hlxMin _ hqL hqB ((hMinL_iff _ hqL).mp hqM)
              · have hqPR : σ i ∈ PR := (hBlueR_in_PR i hiR hiE hiRL hiRU hqB).mpr
                  (fun r hrL _ hdom ↦ hqM.2 r (hPL_sub r hrL) hdom)
                exact absurd hqB (hnoR _ hqPR ((hBlueR_min_iff _ hqPR hqB).mp hqM).1)
            | some rx0 =>
              obtain ⟨hrxP, hrxB, hrxM, hrxMin⟩ := hresR.2.2.2.2.2.1 rx0 hbxR
              by_cases hle : (σ lx0).coord .x ≤ (σ rx0).coord .x
              · simp only [hle, ↓reduceIte]
                refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd hlxB (h _ (hPL_sub _ hlxP) hlxMU)⟩,
                  fun bx0 hbx ↦ ?_⟩
                injection hbx with h; subst h
                refine ⟨hPL_sub _ hlxP, hlxB, hlxMU, fun q hqU hqB hqM ↦ ?_⟩
                obtain ⟨i, hi, rfl, hiE, hiRL, hiRU⟩ := mem_effPointSet.mp hqU
                rcases (hmem_part i).mp hi with hiL | hiR
                · have hqL : σ i ∈ PL := mem_effPointSet.mpr ⟨i, hiL, rfl, hiE, hiRL, hiRU⟩
                  exact hlxMin _ hqL hqB ((hMinL_iff _ hqL).mp hqM)
                · have hqPR : σ i ∈ PR := (hBlueR_in_PR i hiR hiE hiRL hiRU hqB).mpr
                    (fun r hrL _ hdom ↦ hqM.2 r (hPL_sub r hrL) hdom)
                  exact le_trans hle (hrxMin _ hqPR hqB ((hBlueR_min_iff _ hqPR hqB).mp hqM).1)
              · simp only [hle, ↓reduceIte]
                have hrx_lt : (σ rx0).x < (σ lx0).x := lt_of_not_ge hle
                have hspY : spAx = .y := by
                  cases spAx with
                  | y => rfl
                  | x =>
                    exfalso
                    obtain ⟨il, hilL, hEql, _, _, _⟩ := mem_effPointSet.mp hlxP
                    obtain ⟨ir, hirR, hEqr, _, _, _⟩ := mem_effPointSet.mp hrxP
                    have h1 : lx0 = il := hperm.1 hEql
                    have h2 : rx0 = ir := hperm.1 hEqr
                    rw [h1, h2] at hrx_lt
                    have hsep := hsep_lr il hilL ir hirR
                    simp only [ColoredPoint.coord_x] at hsep
                    linarith
                have hrxMU : IsMinimalIn PU (σ rx0) := (hBlueR_min_iff _ hrxP hrxB).mpr
                  ⟨hrxM, (by
                    subst hspY; intro bx0 hbx0; rw [hbxL] at hbx0; injection hbx0 with h
                    subst h; exact hrx_lt.le)⟩
                refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd hrxB (h _ (hPR_sub _ hrxP) hrxMU)⟩,
                  fun bx0 hbx ↦ ?_⟩
                injection hbx with h; subst h
                refine ⟨hPR_sub _ hrxP, hrxB, hrxMU, fun q hqU hqB hqM ↦ ?_⟩
                obtain ⟨i, hi, rfl, hiE, hiRL, hiRU⟩ := mem_effPointSet.mp hqU
                rcases (hmem_part i).mp hi with hiL | hiR
                · have hqL : σ i ∈ PL := mem_effPointSet.mpr ⟨i, hiL, rfl, hiE, hiRL, hiRU⟩
                  exact le_trans hrx_lt.le (hlxMin _ hqL hqB ((hMinL_iff _ hqL).mp hqM))
                · have hqPR : σ i ∈ PR := (hBlueR_in_PR i hiR hiE hiRL hiRU hqB).mpr
                    (fun r hrL _ hdom ↦ hqM.2 r (hPL_sub r hrL) hdom)
                  exact hrxMin _ hqPR hqB ((hBlueR_min_iff _ hqPR hqB).mp hqM).1
        have hby_comb :
            let by_ := (minOptAxisM .y resL.by_ resR.by_).eval (compOracle σ)
            (by_ = none ↔ ∀ q ∈ PU, IsMinimalIn PU q → q.color ≠ .blue) ∧
            (∀ by0, by_ = some by0 → σ by0 ∈ PU ∧ (σ by0).color = .blue ∧ IsMinimalIn PU (σ by0) ∧
              ∀ q ∈ PU, q.color = .blue → IsMinimalIn PU q → (σ by0).y ≤ q.y) := by
          dsimp only; rw [eval_minOptAxisM]
          have hnoU_of_noLR : (∀ q ∈ PL, IsMinimalIn PL q → q.color ≠ .blue) →
              (∀ q ∈ PR, IsMinimalIn PR q → q.color ≠ .blue) →
              ∀ q ∈ PU, IsMinimalIn PU q → q.color ≠ .blue := by
            intro hnoL hnoR q hqU hqMin hqBlue
            obtain ⟨i, hi, rfl, hiE, hiRL, hiRU⟩ := mem_effPointSet.mp hqU
            rcases (hmem_part i).mp hi with hiL | hiR
            · have hqL : σ i ∈ PL := mem_effPointSet.mpr ⟨i, hiL, rfl, hiE, hiRL, hiRU⟩
              exact hnoL _ hqL ((hMinL_iff _ hqL).mp hqMin) hqBlue
            · have hqPR : σ i ∈ PR := (hBlueR_in_PR i hiR hiE hiRL hiRU hqBlue).mpr
                (fun r hrL _ hdom ↦ hqMin.2 r (hPL_sub r hrL) hdom)
              exact hnoR _ hqPR ((hBlueR_min_iff _ hqPR hqBlue).mp hqMin).1 hqBlue
          cases hbyL : resL.by_ with
          | none =>
            have hnoL := hresL.2.2.2.2.2.2.1.mp hbyL
            have hbxL : resL.bx = none := hresL.2.2.2.2.1.mpr hnoL
            cases hbyR : resR.by_ with
            | none =>
              have hnoR := hresR.2.2.2.2.2.2.1.mp hbyR
              exact ⟨⟨fun _ ↦ hnoU_of_noLR hnoL hnoR, fun _ ↦ rfl⟩, fun _ h ↦ nomatch h⟩
            | some ry0 =>
              obtain ⟨hryP, hryB, hryM, hryMin⟩ := hresR.2.2.2.2.2.2.2 ry0 hbyR
              have hryMU : IsMinimalIn PU (σ ry0) := (hBlueR_min_iff _ hryP hryB).mpr
                ⟨hryM, by cases spAx <;> simp [hbxL, hbyL]⟩
              refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd hryB (h _ (hPR_sub _ hryP) hryMU)⟩,
                fun by0 hby ↦ ?_⟩
              injection hby with h; subst h
              refine ⟨hPR_sub _ hryP, hryB, hryMU, fun q hqU hqB hqM ↦ ?_⟩
              obtain ⟨i, hi, rfl, hiE, hiRL, hiRU⟩ := mem_effPointSet.mp hqU
              rcases (hmem_part i).mp hi with hiL | hiR
              · have hqL : σ i ∈ PL := mem_effPointSet.mpr ⟨i, hiL, rfl, hiE, hiRL, hiRU⟩
                exact absurd hqB (hnoL _ hqL ((hMinL_iff _ hqL).mp hqM))
              · have hqPR : σ i ∈ PR := (hBlueR_in_PR i hiR hiE hiRL hiRU hqB).mpr
                  (fun r hrL _ hdom ↦ hqM.2 r (hPL_sub r hrL) hdom)
                exact hryMin _ hqPR hqB ((hBlueR_min_iff _ hqPR hqB).mp hqM).1
          | some ly0 =>
            obtain ⟨hlyP, hlyB, hlyM, hlyMin⟩ := hresL.2.2.2.2.2.2.2 ly0 hbyL
            have hlyMU : IsMinimalIn PU (σ ly0) := (hMinL_iff _ hlyP).mpr hlyM
            cases hbyR : resR.by_ with
            | none =>
              have hnoR := hresR.2.2.2.2.2.2.1.mp hbyR
              refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd hlyB (h _ (hPL_sub _ hlyP) hlyMU)⟩,
                fun by0 hby ↦ ?_⟩
              injection hby with h; subst h
              refine ⟨hPL_sub _ hlyP, hlyB, hlyMU, fun q hqU hqB hqM ↦ ?_⟩
              obtain ⟨i, hi, rfl, hiE, hiRL, hiRU⟩ := mem_effPointSet.mp hqU
              rcases (hmem_part i).mp hi with hiL | hiR
              · have hqL : σ i ∈ PL := mem_effPointSet.mpr ⟨i, hiL, rfl, hiE, hiRL, hiRU⟩
                exact hlyMin _ hqL hqB ((hMinL_iff _ hqL).mp hqM)
              · have hqPR : σ i ∈ PR := (hBlueR_in_PR i hiR hiE hiRL hiRU hqB).mpr
                  (fun r hrL _ hdom ↦ hqM.2 r (hPL_sub r hrL) hdom)
                exact absurd hqB (hnoR _ hqPR ((hBlueR_min_iff _ hqPR hqB).mp hqM).1)
            | some ry0 =>
              obtain ⟨hryP, hryB, hryM, hryMin⟩ := hresR.2.2.2.2.2.2.2 ry0 hbyR
              by_cases hle : (σ ly0).coord .y ≤ (σ ry0).coord .y
              · simp only [hle, ↓reduceIte]
                refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd hlyB (h _ (hPL_sub _ hlyP) hlyMU)⟩,
                  fun by0 hby ↦ ?_⟩
                injection hby with h; subst h
                refine ⟨hPL_sub _ hlyP, hlyB, hlyMU, fun q hqU hqB hqM ↦ ?_⟩
                obtain ⟨i, hi, rfl, hiE, hiRL, hiRU⟩ := mem_effPointSet.mp hqU
                rcases (hmem_part i).mp hi with hiL | hiR
                · have hqL : σ i ∈ PL := mem_effPointSet.mpr ⟨i, hiL, rfl, hiE, hiRL, hiRU⟩
                  exact hlyMin _ hqL hqB ((hMinL_iff _ hqL).mp hqM)
                · have hqPR : σ i ∈ PR := (hBlueR_in_PR i hiR hiE hiRL hiRU hqB).mpr
                    (fun r hrL _ hdom ↦ hqM.2 r (hPL_sub r hrL) hdom)
                  exact le_trans hle (hryMin _ hqPR hqB ((hBlueR_min_iff _ hqPR hqB).mp hqM).1)
              · simp only [hle, ↓reduceIte]
                have hry_lt : (σ ry0).y < (σ ly0).y := lt_of_not_ge hle
                have hspX : spAx = .x := by
                  cases spAx with
                  | x => rfl
                  | y =>
                    exfalso
                    obtain ⟨il, hilL, hEql, _, _, _⟩ := mem_effPointSet.mp hlyP
                    obtain ⟨ir, hirR, hEqr, _, _, _⟩ := mem_effPointSet.mp hryP
                    have h1 : ly0 = il := hperm.1 hEql
                    have h2 : ry0 = ir := hperm.1 hEqr
                    rw [h1, h2] at hry_lt
                    have hsep := hsep_lr il hilL ir hirR
                    simp only [ColoredPoint.coord_y] at hsep
                    linarith
                have hryMU : IsMinimalIn PU (σ ry0) := (hBlueR_min_iff _ hryP hryB).mpr
                  ⟨hryM, (by
                    subst hspX; intro by0 hby0; rw [hbyL] at hby0; injection hby0 with h
                    subst h; exact hry_lt.le)⟩
                refine ⟨⟨(fun h ↦ nomatch h), fun h ↦ absurd hryB (h _ (hPR_sub _ hryP) hryMU)⟩,
                  fun by0 hby ↦ ?_⟩
                injection hby with h; subst h
                refine ⟨hPR_sub _ hryP, hryB, hryMU, fun q hqU hqB hqM ↦ ?_⟩
                obtain ⟨i, hi, rfl, hiE, hiRL, hiRU⟩ := mem_effPointSet.mp hqU
                rcases (hmem_part i).mp hi with hiL | hiR
                · have hqL : σ i ∈ PL := mem_effPointSet.mpr ⟨i, hiL, rfl, hiE, hiRL, hiRU⟩
                  exact le_trans hry_lt.le (hlyMin _ hqL hqB ((hMinL_iff _ hqL).mp hqM))
                · have hqPR : σ i ∈ PR := (hBlueR_in_PR i hiR hiE hiRL hiRU hqB).mpr
                    (fun r hrL _ hdom ↦ hqM.2 r (hPL_sub r hrL) hdom)
                  exact hryMin _ hqPR hqB ((hBlueR_min_iff _ hqPR hqB).mp hqM).1
        cases hsp : spAx with
        | x =>
          have hR : FreeM.eval (compOracle σ) (queryCrossSafetyTreeM xL yL xU
              (FreeM.eval (compOracle σ) (minOptAxisM .y yU resL.ry)) cornerNonempty r) =
              resR := by
            simp [resR, upd, hsp]
          simp only [FreeM.eval_bind, FreeM.eval_pure, hR, CSTResMatches]
          exact ⟨hrx_comb.1, hrx_comb.2, hry_comb.1, hry_comb.2,
            hbx_comb.1, hbx_comb.2, hby_comb.1, hby_comb.2⟩
        | y =>
          have hR : FreeM.eval (compOracle σ) (queryCrossSafetyTreeM xL yL
              (FreeM.eval (compOracle σ) (minOptAxisM .x xU resL.rx)) yU cornerNonempty r) =
              resR := by
            simp [resR, upd, hsp]
          simp only [FreeM.eval_bind, FreeM.eval_pure, hR, CSTResMatches]
          exact ⟨hrx_comb.1, hrx_comb.2, hry_comb.1, hry_comb.2,
            hbx_comb.1, hbx_comb.2, hby_comb.1, hby_comb.2⟩

end Papers.arxiv_2106_05638
